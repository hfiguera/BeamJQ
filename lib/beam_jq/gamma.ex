defmodule BeamJQ.Gamma do
  @moduledoc false

  import BeamJQ.Internal, only: [defverified: 2]

  @coefficients [
    676.520_368_121_885_1,
    -1259.139_216_722_402_8,
    771.323_428_777_653_1,
    -176.615_029_162_140_6,
    12.507_343_278_686_905,
    -0.138_571_095_265_720_12,
    9.984_369_578_019_572e-6,
    1.505_632_735_149_311_6e-7
  ]
  @half_log_tau 0.918_938_533_204_672_7

  def run(:gamma, value), do: run(if(darwin?(), do: :tgamma, else: :lgamma), value)
  def run(:lgamma, value), do: elem(signed_log(value), 0)

  def run(:lgamma_r, value) do
    {log, sign} = signed_log(value)
    [log, sign]
  end

  def run(:tgamma, :positive_infinity), do: :positive_infinity
  def run(:tgamma, value) when value in [:nan, :negative_infinity], do: :nan
  def run(:tgamma, value) when value == 0.0, do: zero_pole(value)
  def run(:tgamma, value) when value < 0.0 and value == trunc(value), do: :nan

  def run(:tgamma, value) when value >= 1.0 and value <= 171.0 and value == trunc(value) do
    1..(trunc(value) - 1)//1
    |> Enum.reduce(1, &*/2)
    |> :erlang.float()
  end

  def run(:tgamma, value) do
    {log, sign} = signed_log(value)
    signed_exp(log, sign)
  end

  defp signed_log(:nan), do: {:nan, special_sign()}

  defp signed_log(value) when value in [:positive_infinity, :negative_infinity],
    do: {:positive_infinity, special_sign()}

  defp signed_log(value) when value <= 0.0 and value == trunc(value),
    do: {:positive_infinity, special_sign()}

  defp signed_log(value) when value < 0.5 do
    sine = sin_pi(value)
    reflected = :math.log(:math.pi()) - :math.log(abs(sine)) - log_positive(1.0 - value)
    {reflected, if(sine < 0.0, do: -1, else: 1)}
  end

  defp signed_log(value), do: {log_positive(value), 1}

  defp log_positive(value) when value == 1.0 or value == 2.0, do: 0.0
  defp log_positive(value) when value > 2.55e305, do: :positive_infinity

  defp log_positive(value) do
    shifted = value - 1.0
    series = lanczos(@coefficients, shifted, 1, 0.999_999_999_999_809_9)
    base = shifted + 7.5
    @half_log_tau + (shifted + 0.5) * :math.log(base) - base + :math.log(series)
  rescue
    ArithmeticError -> :positive_infinity
  end

  defp lanczos([], _value, _index, sum), do: sum

  defp lanczos([coefficient | rest], value, index, sum),
    do: lanczos(rest, value, index + 1, sum + coefficient / (value + index))

  defp sin_pi(value) do
    integer = round(value)
    part = :math.sin(:math.pi() * (value - integer))
    if rem(integer, 2) == 0, do: part, else: -part
  end

  defp signed_exp(:positive_infinity, sign), do: infinity(sign)

  defp signed_exp(log, sign) do
    sign * :math.exp(log)
  rescue
    ArithmeticError -> infinity(sign)
  end

  defp infinity(-1), do: :negative_infinity
  defp infinity(_sign), do: :positive_infinity

  defverified zero_pole(value) do
    <<sign::1, _::63>> = <<value::float>>
    infinity(1 - 2 * sign)
  end

  defp special_sign, do: if(darwin?(), do: 0, else: 1)
  defp darwin?, do: :os.type() == {:unix, :darwin}
end
