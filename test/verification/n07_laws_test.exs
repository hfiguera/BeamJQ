defmodule BeamJQ.Verification.N07LawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.{Decimal, Number, Path, RuntimeError}

  laws "path container validation" do
    law(path_validation_preserves_selectors_and_reports_wrong_shape(a, b),
      ensures:
        case {BeamJQ.Path.validate_path({:array, [a, b]}), BeamJQ.Path.validate_path([a, b]),
              BeamJQ.Path.validate_path(:bad)} do
          {{:ok, tagged}, {:ok, raw}, {:error, %BeamJQ.RuntimeError{message: message}}} ->
            {tagged, raw, message} === {[a, b], [a, b], "Path must be specified as an array"}
        end,
      proof: ~LEAN"""
      have allowed : (compare (2 : Int) 10000).isLE = true := by decide
      simp [«path_validation_preserves_selectors_and_reports_wrong_shape:ensures/2», Elixir.BeamJQ.Path.«validate_path/1», Elixir.BeamJQ.Path.«validate_depth/1», Elixir.BeamJQ.Path.«items/1», Elixir.BeamJQ.Path.«error/1», Erlang.erlang.«=:=/2», Erlang.erlang.«length/1», Erlang.erlang.«=</2», Erlang.erlang.«is_list/1», Erlang.erlang.«is_tuple/1», Erlang.erlang.«tuple_size/1», Erlang.erlang.«element/2», Erlang.erlang.«==/2», Lynx.Except.andAlso, Lynx.Except.orElse, Lynx.Term.getMapKeys, allowed]
      all_goals exact Lynx.Term.compareExact_self _
      """
    )
  end

  laws "path update index and selector diagnostics" do
    postlude("../path_diagnostic_laws")
    cutoff(&Decimal.arithmetic_value/1)
    termination_suffix(&Number.double/1, ~LEAN"partial_fixpoint")

    law(rejects_signed_and_nonfinite_write_boundaries(size),
      requires: size in [0, 1, 2, 3],
      ensures:
        {Path.write_index(-size - 1, size), Path.write_index(536_870_912, size),
         Path.write_index({:number, :nan}, size), Path.write_index(536_870_911, size),
         Path.write_index(-size, size)} ===
          {{:error, %RuntimeError{message: "Out of bounds negative array index"}},
           {:error, %RuntimeError{message: "Array index too large"}},
           {:error, %RuntimeError{message: "Cannot set array element at NaN index"}},
           {:ok, 536_870_911}, {:ok, 0}},
      proof: ~LEAN"""
      have choices : size = .integer 0 ∨ size = .integer 1 ∨ size = .integer 2 ∨ size = .integer 3 := by
        simp [«rejects_signed_and_nonfinite_write_boundaries:requires/1», Lynx.Term.true] at requires
        grind
      rcases choices with rfl | rfl | rfl | rfl <;> (set_option maxRecDepth 4096 in cbv)
      """
    )

    law(path_depth_validation_uses_the_exact_limit(path),
      requires: is_integer(length(path)),
      ensures:
        case Path.validate_depth(path) do
          {:ok, selectors} ->
            selectors === path and length(path) <= 10_000

          {:error, %RuntimeError{message: message}} ->
            message === "Path too deep" and length(path) > 10_000
        end,
      proof: ~LEAN"exact path_depth_diagnostic path requires"
    )

    law(forbidden_update_and_delete_diagnostics_use_the_operand_types(item, field),
      ensures:
        case {
          RuntimeError.invalid_path_update([item], [field]),
          RuntimeError.invalid_path_delete([item], %{"key" => field}),
          RuntimeError.invalid_path_delete(%{"key" => field}, [item]),
          RuntimeError.invalid_deletion_path(%{"key" => field})
        } do
          {%RuntimeError{message: write}, %RuntimeError{message: array},
           %RuntimeError{message: object}, %RuntimeError{message: malformed}} ->
            {write, array, object, malformed} ===
              {"Cannot update field at array index of array",
               "Cannot delete object element of array", "Cannot delete array field of object",
               "Path must be specified as array, not object"}
        end,
      proof: ~LEAN"exact selector_diagnostics item field"
    )
  end
end
