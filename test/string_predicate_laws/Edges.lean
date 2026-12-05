module

public import Elixir.BeamJQ.StringPredicateLawsTest

@[expose] public section

namespace Elixir.BeamJQ.StringPredicateLawsTest

open Lynx (Term)
open Erlang.erlang

private theorem binary_bytes (value : Term) (isBinary : «is_binary/1» value = .ok Term.true) :
    ∃ bytes : ByteArray, value = .bitstring bytes 0 (Term.Bitstring.valid_aligned bytes) := by
  cases value <;> simp [«is_binary/1», Term.true] at isBinary
  rename_i bytes bits valid
  obtain ⟨bits, bound⟩ := bits
  cases bits with
  | zero => exact ⟨bytes, rfl⟩
  | succ bits =>
    change (Except.ok (.atom "false") : Except Lynx.Exception Term) = .ok (.atom "true") at isBinary
    simp at isBinary

theorem string_edges_are_byte_slices_law (text part : Term)
    (requires : «string_edges_are_byte_slices:requires/2» text part = .ok Term.true) :
    «string_edges_are_byte_slices:ensures/2» text part = .ok Term.true := by
  simp only [«string_edges_are_byte_slices:requires/2», Term.true,
    Lynx.Except.andAlso_eq_true] at requires
  obtain ⟨textBinary, partBinary⟩ := requires
  obtain ⟨textBytes, rfl⟩ := binary_bytes text textBinary
  obtain ⟨partBytes, rfl⟩ := binary_bytes part partBinary
  unfold «string_edges_are_byte_slices:ensures/2» Elixir.BeamJQ.Value.«string_predicate/3»
    Elixir.String.«starts_with?/2» Elixir.String.«ends_with?/2»
  have partNonneg : (0 : Int) ≤ partBytes.size := by omega
  have partNonnegative : ¬ (partBytes.size : Int) < 0 := by omega
  by_cases fits : (partBytes.size : Int) ≤ (textBytes.size : Int)
  · have startLeStop : (textBytes.size : Int) - (partBytes.size : Int) ≤ (textBytes.size : Int) := by omega
    simp [«byte_size/1», «=</2», Int.isLE_compare, fits,
      «is_binary/1», «binary_part/3», «==/2»,
      «=:=/2», partNonneg, partNonnegative, startLeStop,
      Term.true, Term.false]
  · simp [«byte_size/1», «=</2», Int.isLE_compare, fits,
      «is_binary/1», «=:=/2», Term.true, Term.false]

end Elixir.BeamJQ.StringPredicateLawsTest
