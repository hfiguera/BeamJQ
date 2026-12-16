defmodule BeamJQ.Bessel do
  @moduledoc false

  import BeamJQ.Internal, only: [defverified: 2]

  import Bitwise
  alias BeamJQ.{Gamma, Number}

  @scale 1 <<< 160
  @euler 0.577_215_664_901_532_9

  def run(:j0, value), do: run(:jn, 0.0, value)
  def run(:j1, value), do: run(:jn, 1.0, value)
  def run(:y0, value), do: run(:yn, 0.0, value)
  def run(:y1, value), do: run(:yn, 1.0, value)

  def run(_kind, order, _value) when not is_float(order), do: :nan
  def run(_kind, _order, :nan), do: :nan

  def run(:jn, order, value) do
    order = trunc(order)
    n = abs(order)
    result = jn(n, magnitude(value))
    signed_order(result, n, order < 0 != Number.negative?(value))
  end

  def run(:yn, _order, value) when value < 0.0 or value == :negative_infinity, do: :nan

  def run(:yn, order, value) do
    order = trunc(order)
    n = abs(order)
    signed_order(yn(n, magnitude(value)), n, order < 0)
  end

  defverified jn(_n, :positive_infinity), do: 0.0
  defverified jn(0, x) when x == 0.0, do: 1.0
  defverified jn(_n, x) when x == 0.0, do: 0.0
  defverified jn(n, x) when x < 1.0e-8, do: leading_term(n, x)
  defverified jn(n, x) when n < 2, do: base(:j, n, x)
  defverified jn(n, x) when n <= x, do: climb(:j, n, x, 1, base(:j, 0, x), base(:j, 1, x))
  defverified jn(n, x) when n > 10 * x and n > 10_000, do: 0.0
  defverified jn(n, x), do: backward(n, x)

  defverified yn(_n, :positive_infinity), do: 0.0
  defverified yn(_n, x) when x == 0.0, do: :negative_infinity
  defverified yn(n, x) when n < 2, do: base(:y, n, x)
  defverified yn(n, x), do: climb(:y, n, x, 1, base(:y, 0, x), base(:y, 1, x))

  defp leading_term(0, _x), do: 1.0
  defp leading_term(1, x), do: x / 2.0

  defp leading_term(n, x) do
    :math.exp(n * (:math.log(x) - :math.log(2.0)) - Gamma.run(:lgamma, n + 1.0))
  end

  # For the base orders, use the power series with guard digits before switching
  # to the large-argument expansions. See NIST DLMF §§10.2, 10.8 and 10.17.
  defp base(kind, n, x) when x > 24.0, do: asymptotic(kind, n, x)
  defp base(:j, n, x) when x < 1.0e-8, do: leading_term(n, x)

  defp base(:y, 0, x) when x < 1.0e-18,
    do: 2.0 / :math.pi() * (:math.log(x) - :math.log(2.0) + @euler)

  defp base(:y, 1, x) when x < 1.0e-18 do
    -2.0 / :math.pi() / x
  rescue
    ArithmeticError -> :negative_infinity
  end

  defp base(kind, order, x) do
    half = trunc(x * (@scale / 2))
    argument = div(half * half, @scale)
    series_value(kind, order, x, argument, half)
  end

  defp series_value(:j, 0, _x, argument, _half),
    do: j_series(0, argument, 1, @scale, @scale) / @scale

  defp series_value(:j, 1, _x, argument, half),
    do: j_series(1, argument, 1, half, half) / @scale

  defp series_value(:y, order, x, argument, half) do
    j0 = series_value(:j, 0, x, argument, half)
    {sum, derivative} = y_series(argument, 1, @scale, 0, {0, 0})
    log = :math.log(x / 2.0) + @euler

    value =
      case order do
        0 -> log * j0 - sum / @scale
        1 -> log * series_value(:j, 1, x, argument, half) - j0 / x + derivative / @scale / x
      end

    2.0 / :math.pi() * value
  end

  defp j_series(_order, _argument, _index, 0, sum), do: sum

  defp j_series(order, argument, index, term, sum) do
    term = div(-term * argument, @scale * index * (order + index))
    j_series(order, argument, index + 1, term, sum + term)
  end

  defp y_series(_argument, _index, 0, _harmonic, sums), do: sums

  defp y_series(argument, index, term, harmonic, {sum, derivative}) do
    term = div(-term * argument, @scale * index * index)
    harmonic = harmonic + div(@scale, index)
    weighted = div(harmonic * term, @scale)

    y_series(
      argument,
      index + 1,
      term,
      harmonic,
      {sum + weighted, derivative + 2 * index * weighted}
    )
  end

  defp asymptotic(kind, order, x) do
    {p, q} = asymptotic_terms(4 * order * order, x, 1, 1.0, {1.0, 0.0})
    {cosine, sine} = phase(order, x)
    scale = :math.sqrt(1.0 / :math.pi()) / :math.sqrt(x)

    case kind do
      :j -> scale * (cosine * p - sine * q)
      :y -> scale * (sine * p + cosine * q)
    end
  end

  defp phase(order, x) do
    cosine = :math.cos(x)
    sine = :math.sin(x)
    if order == 0, do: {cosine + sine, sine - cosine}, else: {sine - cosine, -sine - cosine}
  end

  defp asymptotic_terms(mu, x, index, previous, {p, q} = sums) do
    odd = 2 * index - 1
    term = previous * ((mu - odd * odd) / (8 * index)) / x

    if abs(term) >= abs(previous) or abs(term) < 1.0e-19 do
      sums
    else
      signed = if rem(div(index, 2), 2) == 0, do: term, else: -term
      next = if rem(index, 2) == 0, do: {p + signed, q}, else: {p, q + signed}
      asymptotic_terms(mu, x, index + 1, term, next)
    end
  end

  defp climb(_kind, _n, _x, _index, _previous, current) when not is_float(current), do: current
  defp climb(_kind, n, _x, n, _previous, current), do: current

  defp climb(kind, n, x, index, previous, current) do
    next = 2 * index / x * current - previous
    climb(kind, n, x, index + 1, current, next)
  rescue
    ArithmeticError -> if current < 0.0, do: :negative_infinity, else: :positive_infinity
  end

  defp backward(n, x) do
    start = n + 24 + trunc(:math.sqrt(40 * n))
    {zero, one, target} = descend(start, n, x, {1.0, 0.0, 0.0})
    j0 = base(:j, 0, x)
    j1 = base(:j, 1, x)

    if abs(j0) > abs(j1),
      do: target / zero * j0,
      else: target / one * j1
  end

  defp descend(0, _n, _x, terms), do: terms

  defp descend(index, n, x, terms) do
    {current, next, target} = renormalize(terms)
    previous = 2 * index / x * current - next
    captured = if index == n, do: current, else: target
    descend(index - 1, n, x, {previous, current, captured})
  end

  defp renormalize({current, next, target}) when abs(current) > 1.0e180,
    do: {current * 1.0e-180, next * 1.0e-180, target * 1.0e-180}

  defp renormalize(values), do: values

  defp signed_order(result, n, true) when rem(n, 2) != 0,
    do: {:number, result} |> Number.negate() |> elem(1)

  defp signed_order(result, _n, _negative?), do: result
  defp magnitude(value) when is_float(value), do: abs(value)
  defp magnitude(_value), do: :positive_infinity
end
