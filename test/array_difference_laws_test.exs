defmodule BeamJQ.ArrayDifferenceLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.{ArrayDifference, Comparison, Decimal, Number, Operators, RuntimeError, Value}

  laws "indexed difference" do
    postlude("array_difference_laws")

    # Mixed numeric representations and containers use a separate index.
    cutoff(&ArrayDifference.mixed/2)

    # The remaining cutoffs are outside the list and direct scalar paths.
    cutoff(&Operators.merge_objects/3)
    cutoff(&Operators.repeat/2)
    cutoff(&Operators.arithmetic/4)
    cutoff(&Value.split/2)
    cutoff(&RuntimeError.invalid_arithmetic/3)
    cutoff(&RuntimeError.from_value/1)
    cutoff(&Enum.reduce/3)
    cutoff(&Enumerable.reduce/3)
    cutoff(&Comparison.compare_objects/4)
    cutoff(&Decimal.compare/2)
    cutoff(&Decimal.rounded_arithmetic_value/3)
    cutoff(&:erts_debug.same/2)

    termination_suffix(&Comparison.compare/4, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&Number.double/1, ~LEAN"partial_fixpoint")
    termination_suffix(&ArrayDifference.below?/4, ~LEAN"partial_fixpoint")
    termination_suffix(&ArrayDifference.above?/2, ~LEAN"partial_fixpoint")
    termination_suffix(&ArrayDifference.direct_keys?/1, ~LEAN"partial_fixpoint")
    termination_suffix(&ArrayDifference.reject_keys/2, ~LEAN"partial_fixpoint")

    # A singleton exclusion uses pairwise comparison. Repeating it activates
    # the index. The general proof covers all lengths and all direct keys.
    law(duplicate_exclusions_match_singleton(n),
      requires: is_integer(n),
      ensures:
        Operators.binary(:subtract, {:array, [false, n, n, false]}, [n, n]) ===
          Operators.binary(:subtract, [false, n, n, false], {:array, [n]}),
      proof: ~LEAN"""
      have integer : ∃ i, n = .integer i := by
        cases n <;> simp [«duplicate_exclusions_match_singleton:requires/1»,
          Erlang.erlang.«is_integer/1», Lynx.Term.true, Lynx.Term.false] at requires
        exact ⟨_, rfl⟩
      obtain ⟨i, rfl⟩ := integer
      refine ⟨1, fun depth positive => ?_⟩
      cases depth with
      | zero => omega
      | succ depth =>
        exact duplicate_law depth i
      """
    )
  end
end
