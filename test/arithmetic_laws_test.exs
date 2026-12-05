defmodule BeamJQ.ArithmeticLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.{Decimal, Number}

  laws "binary64 arithmetic edge cases" do
    postlude("arithmetic_laws")
    cutoff(&Decimal.rounded_arithmetic_value/3)
    termination_suffix(&Number.double/1, ~LEAN"partial_fixpoint")

    law(ordinary_finite_arithmetic(operation, left, right),
      requires:
        operation in [:add, :subtract, :multiply, :divide] and is_float(left) and
          is_float(right) and (operation != :divide or right != 0.0) and
          is_float(rounded_operation(operation, left, right)),
      expects:
        Number.binary(operation, {:number, left}, {:number, right}) ===
          {:ok, {:number, rounded_operation(operation, left, right)}},
      proof: ~LEAN"exact ordinary_finite_arithmetic_law operation left right requires"
    )

    law(infinity_arithmetic(),
      expects:
        Number.binary(:add, {:number, :positive_infinity}, {:number, :negative_infinity}) ===
          {:ok, {:number, :nan}} and
          Number.binary(:add, {:number, :negative_infinity}, {:number, :negative_infinity}) ===
            {:ok, {:number, :negative_infinity}} and
          Number.binary(:subtract, {:number, :positive_infinity}, {:number, :positive_infinity}) ===
            {:ok, {:number, :nan}} and
          Number.binary(:multiply, {:number, :positive_infinity}, {:number, -0.0}) ===
            {:ok, {:number, :nan}} and
          Number.binary(:multiply, {:number, :negative_infinity}, {:number, -2.0}) ===
            {:ok, {:number, :positive_infinity}} and
          Number.binary(:divide, {:number, :negative_infinity}, {:number, :positive_infinity}) ===
            {:ok, {:number, :nan}} and
          Number.binary(:divide, {:number, :positive_infinity}, {:number, -2.0}) ===
            {:ok, {:number, :negative_infinity}} and
          Number.binary(:divide, {:number, -2.0}, {:number, :positive_infinity}) ===
            {:ok, {:number, -0.0}},
      proof: ~LEAN"exact infinity_arithmetic_law"
    )

    law(dividing_by_either_zero(value),
      requires: is_float(value),
      expects:
        Number.binary(:divide, {:number, value}, {:number, 0.0}) === {:error, :zero_divisor} and
          Number.binary(:divide, {:number, value}, {:number, -0.0}) === {:error, :zero_divisor},
      proof: ~LEAN"exact dividing_by_either_zero_law value requires"
    )

    law(remainder_rejects_truncated_zero(left, right),
      requires: is_float(left) and is_float(right) and trunc(right) == 0,
      expects:
        Number.binary(:remainder, {:number, left}, {:number, right}) === {:error, :zero_divisor},
      proof: ~LEAN"exact remainder_rejects_truncated_zero_law left right requires"
    )

    law(remainder_with_nonfinite_values(),
      expects:
        Number.binary(:remainder, {:number, :positive_infinity}, {:number, 3.0}) ===
          {:ok, {:number, 1.0}} and
          Number.binary(:remainder, {:number, :negative_infinity}, {:number, 3.0}) ===
            {:ok, {:number, -2.0}} and
          Number.binary(:remainder, {:number, 5.0}, {:number, :positive_infinity}) ===
            {:ok, {:number, 5.0}} and
          Number.binary(:remainder, {:number, :nan}, {:number, 0.0}) === {:ok, {:number, :nan}},
      proof: ~LEAN"exact remainder_with_nonfinite_values_law"
    )
  end

  defp rounded_operation(:add, left, right), do: left + right
  defp rounded_operation(:subtract, left, right), do: left + -right
  defp rounded_operation(:multiply, left, right), do: left * right
  defp rounded_operation(:divide, left, right), do: left / right
end
