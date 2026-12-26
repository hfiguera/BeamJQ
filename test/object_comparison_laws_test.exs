defmodule BeamJQ.ObjectComparisonLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.{Comparison, Decimal, Number, Object}

  laws "object comparison" do
    postlude("object_comparison_laws")
    cutoff(&Decimal.new/2)
    cutoff(&Decimal.from_float/1)
    termination_suffix(&Decimal.ordering_key/1, ~LEAN"partial_fixpoint")
    termination_suffix(&Decimal.trim_coefficient_zeros/1, ~LEAN"partial_fixpoint")
    cutoff(&Decimal.rounded_arithmetic_value/3)
    cutoff(&:erts_debug.same/2)
    cutoff(&Enum.sort/2)
    termination_suffix(&Number.double/1, ~LEAN"partial_fixpoint")
    termination_suffix(&Comparison.compare/4, ~LEAN"partial_fixpoint", recur: true)

    law(nested_field_order(left, right),
      requires: is_integer(left) and is_integer(right),
      ensures:
        Comparison.compare_bounded([%{"k" => {:array, [left]}}], {:array, [%{"k" => [right]}]}) ===
          cond do
            left < right -> :lt
            left > right -> :gt
            true -> :eq
          end,
      proof: ~LEAN"exact nested_field_law left right requires"
    )

    law(object_keys_take_precedence_over_values(left, right),
      ensures:
        Comparison.compare_bounded(%{"a" => left}, %Object{
          fields: %{"é" => right},
          reverse_keys: ["é"]
        }) === :lt,
      proof: ~LEAN"exact compares_keys_first_law left right"
    )

    law(equal_keys_compare_their_values(left, right),
      requires: is_integer(left) and is_integer(right),
      ensures:
        Comparison.compare_bounded(%{"a" => left}, %Object{
          fields: %{"a" => right},
          reverse_keys: ["a"]
        }) ===
          cond do
            left < right -> :lt
            left > right -> :gt
            true -> :eq
          end,
      proof: ~LEAN"exact compares_matching_fields_law left right requires"
    )
  end
end
