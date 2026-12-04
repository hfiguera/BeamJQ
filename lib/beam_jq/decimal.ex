defmodule BeamJQ.Decimal do
  @moduledoc false

  @type t :: {:decimal, String.t(), integer(), boolean(), number()}

  def new(source, value) do
    {negative?, source} = sign(source)
    [mantissa | power] = String.split(source, ~r/[eE]/, parts: 2)
    [whole | fraction] = String.split(mantissa, ".", parts: 2)
    fraction = List.first(fraction, "")
    exponent = String.to_integer(List.first(power, "0")) - byte_size(fraction)
    digits = String.trim_leading(whole <> fraction, "0")
    {:decimal, if(digits == "", do: "0", else: digits), exponent, negative?, value}
  end

  def from_float(value), do: new(:erlang.float_to_binary(value, [:short]), value)

  defp sign(<<"-", source::binary>>), do: {true, source}
  defp sign(source), do: {false, source}

  def negate({:decimal, "0", exponent, _negative?, value}),
    do: {:decimal, "0", exponent, false, abs(value)}

  def negate({:decimal, digits, exponent, negative?, value}),
    do: {:decimal, digits, exponent, not negative?, -value}

  def value({:decimal, _digits, _exponent, _negative?, value}), do: value

  def compare(left, right) do
    {left_sign, left_magnitude} = ordering_key(left)
    {right_sign, right_magnitude} = ordering_key(right)

    case order(left_sign, right_sign) do
      :eq when left_sign == -1 -> order(right_magnitude, left_magnitude)
      :eq -> order(left_magnitude, right_magnitude)
      result -> result
    end
  end

  defp ordering_key(value) when is_integer(value),
    do: ordering_key(new(Integer.to_string(value), 0.0))

  defp ordering_key(value) when is_float(value), do: ordering_key(from_float(value))
  defp ordering_key({:decimal, "0", _exponent, _negative?, _value}), do: {0, nil}

  defp ordering_key({:decimal, digits, exponent, negative?, _value}) do
    {if(negative?, do: -1, else: 1),
     {byte_size(digits) + exponent, String.trim_trailing(digits, "0")}}
  end

  defp order(value, value), do: :eq
  defp order(left, right) when left < right, do: :lt
  defp order(_left, _right), do: :gt

  def display({:decimal, digits, exponent, negative?, _value}) do
    point = byte_size(digits) + exponent
    prefix = if negative?, do: "-", else: ""

    prefix <> format(digits, point, exponent)
  end

  defp format(digits, point, exponent) when exponent > 0 or point < -5 do
    <<first::binary-size(1), fraction::binary>> = digits
    mantissa = if fraction == "", do: first, else: first <> "." <> fraction
    exponent = point - 1
    sign = if exponent >= 0, do: "+", else: ""
    mantissa <> "E" <> sign <> Integer.to_string(exponent)
  end

  defp format(digits, _point, 0), do: digits

  defp format(digits, point, _exponent) when point <= 0,
    do: "0." <> String.duplicate("0", -point) <> digits

  defp format(digits, point, _exponent) do
    <<whole::binary-size(^point), fraction::binary>> = digits
    whole <> "." <> fraction
  end
end
