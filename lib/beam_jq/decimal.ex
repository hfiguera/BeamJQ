defmodule BeamJQ.Decimal do
  @moduledoc false

  import BeamJQ.Internal, only: [defverified: 2]

  alias BeamJQ.Number

  @max_adjusted_exponent 999_999_999
  @min_exponent -1_147_483_646
  @exponent_limit 1_999_999_998
  @binary_precision 17

  @type infinity :: :negative_infinity | :positive_infinity
  @type t :: {:decimal, String.t() | :infinity, integer(), boolean(), number() | infinity()}

  # Integer tokens need no separation of mantissa, fraction and exponent.
  # Use the same normalization and storage rules, including signed zero.
  def parse_literal(source) do
    {negative?, digits} = sign(source)

    if digits != "" and digit_tail(digits) == "" do
      {:ok, parsed_decimal({coefficient(digits), 0, negative?})}
    else
      parse(source)
    end
  end

  def parse(source) when is_binary(source) do
    if decimal_source?(source) do
      {:ok, parsed_decimal(parts(source))}
    else
      parse_special(source)
    end
  end

  defp parse_special(source) do
    {negative?, unsigned} = sign(source)

    case ascii_prefix(unsigned, "inf") do
      "" ->
        {:ok, infinity(negative?)}

      :error ->
        parse_nan(unsigned)

      rest ->
        case ascii_prefix(rest, "inity") do
          "" -> {:ok, infinity(negative?)}
          _ -> :error
        end
    end
  end

  defp parse_nan(<<marker, rest::binary>>) when marker in [?s, ?S], do: nan_payload(rest)
  defp parse_nan(source), do: nan_payload(source)

  defp nan_payload(source) do
    case ascii_prefix(source, "nan") do
      :error ->
        :error

      payload ->
        case drop_leading_zeros(payload) do
          "" -> {:ok, {:number, :nan}}
          _ -> :error
        end
    end
  end

  defp ascii_prefix(source, ""), do: source

  defp ascii_prefix(<<byte, rest::binary>>, <<lower, suffix::binary>>)
       when byte == lower or byte + 32 == lower,
       do: ascii_prefix(rest, suffix)

  defp ascii_prefix(_source, _pattern), do: :error

  defverified decimal_source?(source) do
    {_, unsigned} = sign(source)
    unsigned |> mantissa_tail() |> valid_power?()
  end

  defp mantissa_tail(<<?., rest::binary>>), do: required_digit_tail(rest)

  defp mantissa_tail(<<digit, rest::binary>>) when digit in ?0..?9 do
    case digit_tail(rest) do
      <<?., fraction::binary>> -> digit_tail(fraction)
      power -> power
    end
  end

  defp mantissa_tail(_source), do: :error

  defp valid_power?(""), do: true

  defp valid_power?(<<marker, rest::binary>>) when marker in [?e, ?E] do
    {_, unsigned} = sign(rest)
    match?("", required_digit_tail(unsigned))
  end

  defp valid_power?(_source), do: false

  defp required_digit_tail(<<digit, rest::binary>>) when digit in ?0..?9, do: digit_tail(rest)
  defp required_digit_tail(_source), do: :error

  defp digit_tail(<<digit, rest::binary>>) when digit in ?0..?9, do: digit_tail(rest)
  defp digit_tail(source), do: source

  def new(source, value) do
    {digits, exponent, negative?} = parts(source)
    {:decimal, digits, exponent, negative?, value}
  end

  defp parts(source) do
    {negative?, source} = sign(source)
    [mantissa | power] = :binary.split(source, ["e", "E"])
    [whole | fraction] = :binary.split(mantissa, ".")
    fraction = List.first(fraction, "")
    exponent = parse_exponent(List.first(power, "0")) - byte_size(fraction)
    {coefficient(whole <> fraction), exponent, negative?}
  end

  defverified parse_exponent(source) do
    {negative?, source} = sign(source)
    digits = drop_leading_zeros(source)

    magnitude =
      case digits do
        "" -> 0
        digits when byte_size(digits) > 10 -> @exponent_limit
        digits -> min(String.to_integer(digits), @exponent_limit)
      end

    if negative?, do: -magnitude, else: magnitude
  end

  defp drop_leading_zeros(<<"0", rest::binary>>), do: drop_leading_zeros(rest)
  defp drop_leading_zeros(source), do: source

  defverified coefficient(digits) do
    case drop_leading_zeros(digits) do
      "" -> "0"
      significant -> significant
    end
  end

  defverified parsed_decimal({"0", exponent, negative?}) do
    store_zero(exponent, negative?)
  end

  defverified parsed_decimal({digits, exponent, negative?})
              when exponent + byte_size(digits) - 1 > @max_adjusted_exponent,
              do: infinity(negative?)

  defverified parsed_decimal({digits, exponent, negative?}) when exponent < @min_exponent do
    keep = byte_size(digits) + exponent - @min_exponent
    parsed_decimal({round_coefficient(digits, keep), @min_exponent, negative?})
  end

  defverified parsed_decimal({digits, exponent, negative?}) do
    {:decimal, digits, exponent, negative?, storage_value(digits, exponent, negative?)}
  end

  defp store_zero(0, false), do: {:decimal, "0", 0, false, 0}

  defp store_zero(exponent, negative?) do
    exponent = max(@min_exponent, min(exponent, @max_adjusted_exponent))
    {:decimal, "0", exponent, negative?, signed_zero(negative?)}
  end

  defp round_coefficient(_digits, keep) when keep < 0, do: "0"
  defp round_coefficient(<<digit, _rest::binary>>, 0) when digit >= ?5, do: "1"
  defp round_coefficient(_digits, 0), do: "0"

  defp round_coefficient(digits, keep) do
    <<coefficient::binary-size(^keep), next, _rest::binary>> = digits

    if next >= ?5,
      do: coefficient |> String.to_integer() |> Kernel.+(1) |> Integer.to_string(),
      else: coefficient
  end

  defp storage_value(digits, 0, negative?),
    do: String.to_integer(sign_prefix(negative?) <> digits)

  defp storage_value(digits, exponent, negative?) do
    adjusted = byte_size(digits) + exponent - 1

    cond do
      adjusted > 308 -> infinity_value(negative?)
      adjusted < -324 -> signed_zero(negative?)
      true -> parse_double(digits, exponent, negative?)
    end
  end

  defp parse_double(digits, exponent, negative?) do
    :erlang.binary_to_float(
      sign_prefix(negative?) <> digits <> ".0e" <> Integer.to_string(exponent)
    )
  catch
    :error, :badarg -> infinity_value(negative?)
  end

  def from_float(value), do: new(:erlang.float_to_binary(value, [:short]), value)

  defp sign(<<"-", source::binary>>), do: {true, source}
  defp sign(<<"+", source::binary>>), do: {false, source}
  defp sign(source), do: {false, source}

  defp sign_prefix(true), do: "-"
  defp sign_prefix(false), do: ""

  defp signed_zero(true), do: -0.0
  defp signed_zero(false), do: 0.0

  defp infinity(negative?), do: {:decimal, :infinity, 0, negative?, infinity_value(negative?)}

  defp infinity_value(true), do: :negative_infinity
  defp infinity_value(false), do: :positive_infinity

  def negate({:decimal, :infinity, _, negative?, _}), do: infinity(not negative?)

  def negate({:decimal, digits, exponent, negative?, value})
      when value in [:negative_infinity, :positive_infinity],
      do: {:decimal, digits, exponent, not negative?, infinity_value(not negative?)}

  def negate({:decimal, "0", exponent, _negative?, value}),
    do: {:decimal, "0", exponent, false, abs(value)}

  def negate({:decimal, digits, exponent, negative?, value}),
    do: {:decimal, digits, exponent, not negative?, -value}

  def value({:decimal, _digits, _exponent, _negative?, value}), do: value

  def arithmetic_value({:decimal, digits, exponent, negative?, _value})
      when is_binary(digits) and byte_size(digits) > @binary_precision do
    # jq reduces exact decimals to 17 significant digits before converting to binary64.
    rounded_arithmetic_value(digits, exponent, negative?)
  end

  def arithmetic_value(decimal), do: value(decimal)

  defp rounded_arithmetic_value(digits, exponent, negative?) do
    <<coefficient::binary-size(@binary_precision), next, rest::binary>> = digits
    coefficient = String.to_integer(coefficient)
    rounded = round_arithmetic_coefficient(coefficient, next, rest)
    exponent = exponent + byte_size(digits) - @binary_precision
    storage_value(Integer.to_string(rounded), exponent, negative?)
  end

  def round_arithmetic_coefficient(coefficient, next, rest) do
    if round_up?(coefficient, next, rest), do: coefficient + 1, else: coefficient
  end

  defp round_up?(_coefficient, next, _rest) when next > ?5, do: true

  defp round_up?(coefficient, ?5, rest),
    do: rem(coefficient, 2) != 0 or trim_coefficient_zeros(rest) != ""

  defp round_up?(_coefficient, _next, _rest), do: false

  def compare(left, right) do
    {left_sign, left_magnitude} = ordering_key(left)
    {right_sign, right_magnitude} = ordering_key(right)

    case order(left_sign, right_sign) do
      :eq when left_sign == -1 -> order(right_magnitude, left_magnitude)
      :eq -> order(left_magnitude, right_magnitude)
      result -> result
    end
  end

  def ordering_key(value) when is_integer(value),
    do: ordering_key(new(Integer.to_string(value), 0.0))

  def ordering_key(value) when is_float(value), do: ordering_key(from_float(value))
  def ordering_key({:decimal, "0", _exponent, _negative?, _value}), do: {0, nil}

  def ordering_key({:decimal, :infinity, _, negative?, _}) do
    {if(negative?, do: -1, else: 1), {@max_adjusted_exponent + 2, ""}}
  end

  def ordering_key({:decimal, digits, exponent, negative?, _value}) do
    {if(negative?, do: -1, else: 1),
     {byte_size(digits) + exponent, trim_coefficient_zeros(digits)}}
  end

  defp trim_coefficient_zeros(digits) do
    size = byte_size(digits) - 1

    case digits do
      <<prefix::binary-size(^size), ?0>> -> trim_coefficient_zeros(prefix)
      _ -> digits
    end
  end

  defp order(value, value), do: :eq
  defp order(left, right) when left < right, do: :lt
  defp order(_left, _right), do: :gt

  def display({:decimal, :infinity, _, _, value}), do: Number.display(value)

  def display({:decimal, digits, exponent, negative?, _value}) do
    point = byte_size(digits) + exponent
    sign_prefix(negative?) <> format(digits, point, exponent)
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
