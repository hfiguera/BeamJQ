defmodule BeamJQ.Numeric do
  @moduledoc false

  import BeamJQ.Internal, only: [defverified: 2]

  import BeamJQ.Number, only: [is_numeric: 1]
  import Bitwise
  alias BeamJQ.{Bessel, Gamma, Number, RuntimeError}

  @libm ~w(acos acosh asin asinh atan atanh ceil cos cosh erf erfc exp floor
           log log10 log2 sin sinh sqrt tan tanh)a
  @gamma ~w(gamma lgamma lgamma_r tgamma)a
  @bessel ~w(j0 j1 y0 y1)a
  @unary @libm ++
           @gamma ++ @bessel ++ ~w(cbrt exp2 exp10 expm1 fabs frexp log1p logb modf nearbyint
                     rint round significand trunc)a
  @binary ~w(atan2 copysign drem fdim fmax fmin fmod hypot ldexp nextafter
             nexttoward pow remainder scalb scalbln jn yn)a
  @ternary [:fma]
  @operations Map.new(
                for {arity, names} <- [{0, @unary}, {2, @binary}, {3, @ternary}],
                    name <- names,
                    do: {{Atom.to_string(name), arity}, name}
              )
  @infinities [:negative_infinity, :positive_infinity]
  @max 1.797_693_134_862_315_7e308
  @min_normal 2.225_073_858_507_201_4e-308

  def fetch(signature) do
    case @operations do
      %{^signature => operation} -> {:numeric, operation}
      _ -> :error
    end
  end

  def predicate(:infinite, value) when is_numeric(value), do: Number.double(value) in @infinities
  def predicate(:nan, value) when is_numeric(value), do: Number.double(value) == :nan

  def predicate(:normal, value) when is_numeric(value) do
    case Number.double(value) do
      number when is_float(number) -> abs(number) >= @min_normal
      _ -> false
    end
  end

  def predicate(_predicate, _value), do: false

  def run(operation, values) do
    case Enum.find_index(values, &(not is_numeric(&1))) do
      nil -> {:ok, wrap(calculate(operation, Enum.map(values, &Number.double/1)))}
      index -> {:error, RuntimeError.invalid_type(Enum.at(values, index), "number required")}
    end
  end

  defp wrap(values) when is_list(values), do: {:array, Enum.map(values, &wrap/1)}
  defp wrap(value), do: {:number, value}

  defp calculate(:frexp, [x]) when is_float(x), do: frexp(x)
  defp calculate(:frexp, [x]), do: [x, 0]

  defp calculate(:modf, [x]) when is_float(x),
    do: [copy_sign(x - trunc(x), x), integral(x, :trunc)]

  defp calculate(:modf, [x]) when x in @infinities, do: [copy_sign(0.0, x), x]
  defp calculate(:modf, [:nan]), do: [:nan, :nan]
  defp calculate(:fabs, [x]), do: magnitude(x)
  defp calculate(:copysign, [x, y]), do: copy_sign(x, y)
  defp calculate(:fmax, [x, y]), do: extreme(x, y, :max)
  defp calculate(:fmin, [x, y]), do: extreme(x, y, :min)
  defp calculate(:hypot, [x, y]) when x in @infinities or y in @infinities, do: :positive_infinity
  defp calculate(:pow, [x, y]) when x == 1.0 or y == 0.0, do: 1.0
  defp calculate(operation, [x]) when operation in @gamma, do: Gamma.run(operation, x)
  defp calculate(operation, [x]) when operation in @bessel, do: Bessel.run(operation, x)
  defp calculate(operation, [n, x]) when operation in [:jn, :yn], do: Bessel.run(operation, n, x)
  defp calculate(_operation, [:nan | _]), do: :nan
  defp calculate(_operation, [_, :nan | _]), do: :nan
  defp calculate(_operation, [_, _, :nan]), do: :nan
  defp calculate(operation, [x]) when x in @infinities, do: unary_infinite(operation, x)
  defp calculate(operation, [x]) when operation in @unary, do: unary(operation, x)
  defp calculate(operation, [x, y]), do: binary(operation, x, y)

  defp calculate(:fma, [x, y, z]) when is_float(x) and is_float(y) and is_float(z),
    do: fused_multiply_add(x, y, z)

  defp calculate(:fma, [x, y, z]), do: operate(:add, operate(:multiply, x, y), z)

  defp unary(:trunc, x), do: integral(x, :trunc)
  defp unary(:round, x), do: integral(x, :round)
  defp unary(operation, x) when operation in [:rint, :nearbyint], do: nearest(x)
  defp unary(:logb, x) when x == 0.0, do: :negative_infinity
  defp unary(:logb, x), do: List.last(frexp(x)) - 1
  defp unary(:significand, x) when x == 0.0, do: x
  defp unary(:significand, x), do: 2 * hd(frexp(x))
  defp unary(:exp2, x), do: pow(2.0, x)
  defp unary(:exp10, x), do: pow(10.0, x)
  defp unary(:log1p, x) when x == -1.0, do: :negative_infinity
  defp unary(:log1p, x) when x < -1.0, do: :nan

  defp unary(:log1p, x) do
    sum = 1.0 + x
    if sum == 1.0, do: x, else: :math.log(sum) * (x / (sum - 1.0))
  end

  defp unary(:expm1, x) when abs(x) < 1.0e-5 do
    x * (1.0 + x * (0.5 + x * (1.0 / 6.0 + x / 24.0)))
  end

  defp unary(:expm1, x), do: operate(:subtract, unary(:exp, x), 1.0)
  defp unary(:cbrt, x) when x == 0.0, do: x

  defp unary(:cbrt, x) do
    root = :math.pow(abs(x), 1.0 / 3.0)
    copy_sign(root + (abs(x) / root / root - root) / 3.0, x)
  end

  defp unary(operation, x) when operation in [:log, :log2, :log10] and x == 0.0,
    do: :negative_infinity

  defp unary(:atanh, x) when x in [-1.0, 1.0], do: copy_sign(:positive_infinity, x)

  defp unary(operation, x) when operation in @libm do
    apply(:math, operation, [x])
  rescue
    ArithmeticError -> unary_domain(operation, x)
  end

  defp unary_domain(operation, x) when operation in [:cosh, :exp] and x >= 0.0,
    do: :positive_infinity

  defp unary_domain(:cosh, _x), do: :positive_infinity
  defp unary_domain(:sinh, x), do: copy_sign(:positive_infinity, x)
  defp unary_domain(_operation, _x), do: :nan

  defp unary_infinite(operation, x)
       when operation in [
              :asinh,
              :cbrt,
              :ceil,
              :floor,
              :nearbyint,
              :rint,
              :round,
              :trunc,
              :significand
            ],
       do: x

  defp unary_infinite(operation, _x) when operation in [:cosh, :logb], do: :positive_infinity
  defp unary_infinite(:sinh, x), do: x
  defp unary_infinite(:atan, x), do: copy_sign(:math.pi() / 2.0, x)
  defp unary_infinite(operation, x) when operation in [:erf, :tanh], do: copy_sign(1.0, x)
  defp unary_infinite(:erfc, :negative_infinity), do: 2.0
  defp unary_infinite(:erfc, :positive_infinity), do: 0.0

  defp unary_infinite(operation, :positive_infinity)
       when operation in [:acosh, :exp, :exp2, :exp10, :expm1, :log, :log10, :log1p, :log2, :sqrt],
       do: :positive_infinity

  defp unary_infinite(operation, :negative_infinity) when operation in [:exp, :exp2, :exp10],
    do: 0.0

  defp unary_infinite(:expm1, :negative_infinity), do: -1.0
  defp unary_infinite(_operation, _x), do: :nan

  defp binary(:pow, x, y), do: pow(x, y)
  defp binary(:atan2, x, y), do: atan2(x, y)
  defp binary(:fdim, x, y), do: if(less?(y, x), do: operate(:subtract, x, y), else: 0.0)
  defp binary(:fmod, x, y), do: modulus(x, y)
  defp binary(:hypot, x, y), do: hypot(x, y)
  defp binary(operation, x, y) when operation in [:nextafter, :nexttoward], do: next_float(x, y)
  defp binary(operation, x, y) when operation in [:drem, :remainder], do: remainder(x, y)

  defp binary(operation, x, y) when operation in [:ldexp, :scalb, :scalbln] and is_float(y) do
    if operation == :scalb and y != trunc(y), do: :nan, else: scale(x, trunc(y))
  end

  defp binary(operation, _x, _y) when operation in [:ldexp, :scalb, :scalbln], do: :nan

  defp pow(x, y) when x == 1.0 or y == 0.0, do: 1.0

  defp pow(x, y) when y in @infinities do
    case magnitude(x) do
      1.0 -> 1.0
      value when value > 1.0 and y == :positive_infinity -> :positive_infinity
      value when value < 1.0 and y == :negative_infinity -> :positive_infinity
      _ -> 0.0
    end
  end

  defp pow(x, y) when x in @infinities or x == 0.0 do
    magnitude = if x == 0.0 == y < 0.0, do: :positive_infinity, else: 0.0
    signed_power(magnitude, x, y)
  end

  defp pow(x, y) when x < 0.0 and y != trunc(y), do: :nan

  defp pow(x, y) do
    :math.pow(x, y)
  rescue
    ArithmeticError -> signed_power(:positive_infinity, x, y)
  end

  defp signed_power(value, x, y) do
    if y == trunc(y) and rem(trunc(y), 2) != 0, do: copy_sign(value, x), else: value
  end

  defp modulus(x, y) when x in @infinities or y == 0.0, do: :nan
  defp modulus(x, y) when y in @infinities, do: x
  defp modulus(x, y), do: :math.fmod(x, y)

  defp remainder(x, y) do
    case modulus(x, y) do
      :nan -> :nan
      value when y in @infinities -> value
      value -> nearest_remainder(value, x, abs(y))
    end
  end

  defp nearest_remainder(value, x, divisor) do
    distance = abs(value)
    difference = divisor - distance

    if distance > difference or
         (distance == difference and odd_quotient?(x, divisor)) do
      value - copy_sign(divisor, value)
    else
      value
    end
  end

  defp odd_quotient?(_x, divisor) when divisor > @max / 2, do: false
  defp odd_quotient?(x, divisor), do: abs(:math.fmod(x, 2 * divisor)) >= divisor

  defp hypot(x, y) do
    high = max(abs(x), abs(y))
    ratio = if high == 0.0, do: 0.0, else: min(abs(x), abs(y)) / high
    operate(:multiply, high, hypot_factor(ratio))
  end

  defverified hypot_factor(ratio), do: :math.sqrt(1.0 + ratio * ratio)

  defp scale(x, _exponent) when x in @infinities or x == 0.0, do: x
  defp scale(x, exponent) when exponent > 2098, do: copy_sign(:positive_infinity, x)
  defp scale(x, exponent) when exponent < -2098, do: copy_sign(0.0, x)

  defp scale(x, exponent) do
    {significand, power} = binary_components(x)
    rounded_float(significand, power + exponent)
  end

  defp fused_multiply_add(x, y, z) do
    {left, ex} = binary_components(x)
    {right, ey} = binary_components(y)
    {addend, ez} = binary_components(z)
    product_exponent = ex + ey
    power = min(product_exponent, ez)
    combined = ((left * right) <<< (product_exponent - power)) + (addend <<< (ez - power))

    if combined == 0,
      do: x * y + z,
      else: rounded_float(combined, power)
  end

  defp binary_components(value) do
    <<sign::1, exponent::11, fraction::52>> = <<value::float>>
    significand = if exponent == 0, do: fraction, else: fraction + (1 <<< 52)
    {if(sign == 1, do: -significand, else: significand), max(exponent, 1) - 1075}
  end

  # Round a signed integer times a power of two once, including subnormals.
  defp rounded_float(integer, power) do
    magnitude = abs(integer)
    significant_bits = precision(magnitude)
    drop = max(0, max(significant_bits - 53, -1074 - power))
    rounded = round_bits(magnitude, drop)
    encode_float(rounded, power + drop, if(integer < 0, do: 1, else: 0))
  end

  defp round_bits(integer, 0), do: integer

  defp round_bits(integer, drop) do
    keep = integer >>> drop
    remainder = integer - (keep <<< drop)
    half = 1 <<< (drop - 1)
    if remainder > half or (remainder == half and rem(keep, 2) == 1), do: keep + 1, else: keep
  end

  defp encode_float(0, _power, sign) do
    <<value::float>> = <<sign::1, 0::63>>
    value
  end

  defp encode_float(significand, power, sign) do
    bits = precision(significand)
    exponent = power + bits - 1

    cond do
      exponent > 1023 ->
        if sign == 1, do: :negative_infinity, else: :positive_infinity

      exponent < -1022 ->
        <<value::float>> = <<sign::1, 0::11, significand <<< (power + 1074)::52>>
        value

      true ->
        normalized = significand <<< (53 - bits)
        <<value::float>> = <<sign::1, exponent + 1023::11, normalized::52>>
        value
    end
  end

  defp precision(integer) do
    <<lead, rest::binary>> = :binary.encode_unsigned(integer)
    bit_size(rest) + lead_bits(lead)
  end

  defp lead_bits(0), do: 0
  defp lead_bits(byte), do: 1 + lead_bits(byte >>> 1)

  defp frexp(x) when x == 0.0, do: [x, 0]

  defp frexp(x) when abs(x) < @min_normal do
    [fraction, exponent] = frexp(x * 18_014_398_509_481_984.0)
    [fraction, exponent - 54]
  end

  defp frexp(x) do
    <<sign::1, exponent::11, fraction::52>> = <<x::float>>
    <<mantissa::float>> = <<sign::1, 1022::11, fraction::52>>
    [mantissa, exponent - 1022]
  end

  defp next_float(x, y) when x == y, do: y
  defp next_float(:positive_infinity, _y), do: @max
  defp next_float(:negative_infinity, _y), do: -@max
  defp next_float(@max, :positive_infinity), do: :positive_infinity
  defp next_float(x, :negative_infinity) when x == -@max, do: :negative_infinity

  defp next_float(x, y) when x == 0.0 do
    <<first::float>> = <<1::64>>
    copy_sign(first, y)
  end

  defp next_float(x, y) do
    <<bits::64>> = <<x::float>>
    delta = if less?(x, y) == x > 0.0, do: 1, else: -1
    <<value::float>> = <<bits + delta::64>>
    value
  end

  defp nearest(x) do
    integral = trunc(x)
    fraction = abs(x - integral)

    if fraction == 0.5 and rem(integral, 2) == 0,
      do: copy_sign(integral, x),
      else: integral(x, :round)
  end

  defp integral(x, :trunc), do: copy_sign(trunc(x), x)
  defp integral(x, :round), do: copy_sign(round(x), x)

  defverified extreme(:nan, y, _mode), do: y
  defverified extreme(x, :nan, _mode), do: x
  defverified extreme(x, y, :max), do: if(less?(x, y), do: y, else: x)
  defverified extreme(x, y, :min), do: if(less?(y, x), do: y, else: x)

  defp less?(x, y), do: Number.compare({:number, x}, {:number, y}) == :lt

  defp magnitude(x) when x in @infinities, do: :positive_infinity
  defp magnitude(:nan), do: :nan
  defp magnitude(x), do: abs(x)

  defp copy_sign(:nan, _), do: :nan

  defp copy_sign(value, sign) when value in @infinities do
    if Number.negative?(sign), do: :negative_infinity, else: :positive_infinity
  end

  defp copy_sign(value, sign) do
    magnitude = abs(:erlang.float(value))
    if Number.negative?(sign), do: -magnitude, else: magnitude
  end

  defp atan2(x, y) when x in @infinities and y in @infinities,
    do: :math.atan2(copy_sign(1.0, x), copy_sign(1.0, y))

  defp atan2(x, _y) when x in @infinities, do: copy_sign(:math.pi() / 2.0, x)
  defp atan2(x, :positive_infinity), do: copy_sign(0.0, x)
  defp atan2(x, :negative_infinity), do: copy_sign(:math.pi(), x)
  defp atan2(x, y), do: :math.atan2(x, y)

  defp operate(operation, x, y) do
    {:ok, {:number, result}} = Number.binary(operation, {:number, x}, {:number, y})
    result
  end
end
