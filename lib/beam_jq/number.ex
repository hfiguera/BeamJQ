defmodule BeamJQ.Number do
  @moduledoc false

  alias BeamJQ.Decimal

  @max_float 1.797_693_134_862_315_7e308
  @min_int64 -9_223_372_036_854_775_808
  @max_int64 9_223_372_036_854_775_807
  @infinities [:negative_infinity, :positive_infinity]

  defguard is_numeric(value)
           when is_number(value) or
                  (is_tuple(value) and
                     ((tuple_size(value) == 2 and elem(value, 0) == :number) or
                        (tuple_size(value) == 5 and elem(value, 0) == :decimal)))

  def binary(operator, left, right) do
    case calculate(operator, double(left), double(right)) do
      :zero_divisor -> {:error, :zero_divisor}
      result -> {:ok, {:number, result}}
    end
  end

  def negate({:number, _} = value), do: {:number, opposite(double(value))}
  def negate({:decimal, _, _, _, _} = value), do: Decimal.negate(value)
  def negate(value) when is_float(value) and value == 0.0, do: 0.0
  def negate(value), do: -value

  def absolute({:number, :negative_infinity}), do: {:number, :positive_infinity}
  def absolute({:number, value}) when is_number(value), do: {:number, abs(value)}
  def absolute({:number, _special} = value), do: value
  def absolute({:decimal, _, _, true, _} = value), do: Decimal.negate(value)
  def absolute({:decimal, _, _, false, _} = value), do: value
  def absolute(value), do: abs(value)

  def double({:number, value}) when is_integer(value), do: :erlang.float(value)
  def double({:number, value}), do: value
  def double({:decimal, _, _, _, _} = value), do: double(Decimal.arithmetic_value(value))
  def double(value) when value in @infinities, do: value
  def double(value) when is_float(value), do: value
  def double(value) when value > @max_float, do: :positive_infinity
  def double(value) when value < -@max_float, do: :negative_infinity
  def double(value), do: :erlang.float(value)

  def compare(left, right) when is_integer(left) and is_integer(right), do: order(left, right)
  def compare({:number, _} = left, right), do: order(double(left), double(right))
  def compare(left, {:number, _} = right), do: order(double(left), double(right))
  def compare(left, right), do: Decimal.compare(left, right)

  # The native jq range compares double bounds using IEEE >=, which is false for NaN.
  def double_gte?(left, right) do
    left = double(left)
    right = double(right)
    left != :nan and right != :nan and order(left, right) != :lt
  end

  defp order(:nan, _right), do: :lt
  defp order(_left, :nan), do: :gt
  defp order(left, right) when left == right, do: :eq
  defp order(:negative_infinity, _right), do: :lt
  defp order(_left, :negative_infinity), do: :gt
  defp order(:positive_infinity, _right), do: :gt
  defp order(_left, :positive_infinity), do: :lt
  defp order(left, right) when left < right, do: :lt
  defp order(_left, _right), do: :gt

  def to_value(:nan), do: nil
  def to_value(:positive_infinity), do: @max_float
  def to_value(:negative_infinity), do: -@max_float
  def to_value(value), do: value

  def display(:nan), do: "null"

  def display(value) when value in @infinities, do: display(to_value(value))
  def display(value) when is_integer(value), do: Integer.to_string(value)

  def display(value) do
    sign = if negative?(value), do: "-", else: ""
    short = :erlang.float_to_binary(abs(value), [:short])

    formatted =
      case String.split(short, "e") do
        [mantissa, exponent] -> scientific(mantissa, String.to_integer(exponent))
        [fixed] -> String.replace_suffix(fixed, ".0", "")
      end

    sign <> formatted
  end

  defp scientific(mantissa, exponent) do
    mantissa = String.replace_suffix(mantissa, ".0", "")
    digits = String.replace(mantissa, ".", "")
    point = exponent + 1

    if point > -4 and point <= byte_size(digits) + 15,
      do: fixed(digits, point),
      else: exponent_text(mantissa, exponent)
  end

  defp fixed(digits, point) do
    cond do
      point <= 0 ->
        "0." <> String.duplicate("0", -point) <> digits

      point >= byte_size(digits) ->
        digits <> String.duplicate("0", point - byte_size(digits))

      true ->
        <<integer::binary-size(^point), fractional::binary>> = digits
        integer <> "." <> fractional
    end
  end

  defp exponent_text(mantissa, exponent) do
    sign = if exponent < 0, do: "-", else: "+"
    digits = exponent |> abs() |> Integer.to_string() |> String.pad_leading(2, "0")
    mantissa <> "e" <> sign <> digits
  end

  defp calculate(:divide, _left, right) when right == 0.0, do: :zero_divisor
  defp calculate(_operator, :nan, _right), do: :nan
  defp calculate(_operator, _left, :nan), do: :nan

  defp calculate(:add, left, right), do: add(left, right)
  defp calculate(:subtract, left, right), do: add(left, opposite(right))

  defp calculate(:multiply, left, right)
       when (left in @infinities or right in @infinities) and (left == 0.0 or right == 0.0),
       do: :nan

  defp calculate(:multiply, left, right) when left in @infinities or right in @infinities,
    do: signed_infinity(left, right)

  defp calculate(:multiply, left, right),
    do: finite(fn -> left * right end, left, right)

  defp calculate(:divide, left, right) when left in @infinities and right in @infinities, do: :nan
  defp calculate(:divide, left, right) when left in @infinities, do: signed_infinity(left, right)

  defp calculate(:divide, left, right) when right in @infinities do
    if negative?(left) == negative?(right), do: 0.0, else: -0.0
  end

  defp calculate(:divide, left, right),
    do: finite(fn -> left / right end, left, right)

  defp calculate(:remainder, left, right) do
    case truncate_int64(right) do
      0 -> :zero_divisor
      divisor -> :erlang.float(rem(truncate_int64(left), divisor))
    end
  end

  defp add(left, right) when left in @infinities and right in @infinities and left != right,
    do: :nan

  defp add(left, _right) when left in @infinities, do: left
  defp add(_left, right) when right in @infinities, do: right
  defp add(left, right), do: finite(fn -> left + right end, left, 1)

  # Inspect sign bits only on overflow. Finite addition can overflow only
  # when the operands have the same sign, so the left sign alone suffices.
  @compile {:inline, finite: 3}
  defp finite(calculate, left, right) do
    calculate.()
  rescue
    ArithmeticError -> signed_infinity(left, right)
  end

  defp opposite(:positive_infinity), do: :negative_infinity
  defp opposite(:negative_infinity), do: :positive_infinity
  defp opposite(:nan), do: :nan
  defp opposite(value), do: -value

  defp signed_infinity(left, right) do
    if negative?(left) == negative?(right), do: :positive_infinity, else: :negative_infinity
  end

  def negative?(:negative_infinity), do: true

  def negative?(value) when is_float(value) do
    <<sign::1, _::63>> = <<value::float>>
    sign == 1
  end

  def negative?(value), do: is_number(value) and value < 0

  defp truncate_int64(:negative_infinity), do: @min_int64
  defp truncate_int64(:positive_infinity), do: @max_int64
  defp truncate_int64(value), do: value |> trunc() |> max(@min_int64) |> min(@max_int64)
end
