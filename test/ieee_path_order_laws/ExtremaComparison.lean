module

public import MixedComparison
public import Selection
public import Erlang.program

@[expose] public section

namespace Elixir.BeamJQ.IEEEPathOrderLawsTest

open Lynx (Dispatcher Term)
open Elixir.BeamJQ.ExtremaLawsTest
open Elixir.BeamJQ.Evaluator.Extrema
open Elixir.BeamJQ.Comparison
open Erlang.erlang

def comparisonCallback : Term :=
  .function true "Elixir.BeamJQ.Comparison" "compare_bounded" 2 #[]

def comparisonDispatch (depth : Nat) : Dispatcher :=
  Dispatcher.ofTable Erlang.program.fun_table depth

private theorem callback_matches (depth : Nat) (model : NumericOrder Numeric)
    (left right : ArrayScalar Numeric) :
    (comparisonDispatch depth).pure comparisonCallback #[left.encode model.encode, right.encode model.encode] =
      .ok (comparisonTerm (referenceCompare model.compare left right 0)) := by
  unfold comparisonDispatch comparisonCallback
  rw [Erlang.program.«Elixir.BeamJQ.Comparison:compare_bounded/2».pure]
  exact nested_comparison_matches model left right 0

structure Candidate (Numeric : Type) where
  key : ArrayScalar Numeric
  value : Term

def referenceScan (model : NumericOrder Numeric) (mode : Mode) :
    Candidate Numeric → List (Candidate Numeric) → Term
  | best, [] => selected best.value
  | best, next :: rest =>
    match referenceCompare model.compare next.key best.key 0 with
    | none => .atom "too_deep"
    | some order =>
      let replace := match mode with
        | .minimum => order.isLT
        | .maximum => !order.isLT
      referenceScan model mode (if replace then next else best) rest

private theorem scan_matches (depth : Nat) (model : NumericOrder Numeric) (mode : Mode)
    (best : Candidate Numeric) (rest : List (Candidate Numeric)) :
    «scan/5» (comparisonDispatch depth) mode.encode
      (Term.list (rest.map Candidate.value))
      (Term.list (rest.map fun entry => entry.key.encode model.encode))
      comparisonCallback (.tuple #[best.key.encode model.encode, best.value]) =
      .ok (referenceScan model mode best rest) := by
  induction rest generalizing best with
  | nil => unfold «scan/5» referenceScan selected; rfl
  | cons next rest ih =>
    change «scan/5» (comparisonDispatch depth) mode.encode
      (.cons next.value (Term.list (rest.map Candidate.value)))
      (.cons (next.key.encode model.encode) (Term.list (rest.map fun entry => entry.key.encode model.encode)))
      comparisonCallback (.tuple #[best.key.encode model.encode, best.value]) = _
    conv => lhs; unfold «scan/5»
    change ((comparisonDispatch depth).pure comparisonCallback
      #[next.key.encode model.encode, best.key.encode model.encode] >>= _) = _
    rw [callback_matches, Lynx.Except.ok_bind, referenceScan]
    cases referenceCompare model.compare next.key best.key 0 with
    | none => rfl
    | some order =>
      cases mode <;> cases order <;> exact ih _

theorem production_extrema_match_scan (depth : Nat) (model : NumericOrder Numeric) (mode : Mode)
    (entries : List (Candidate Numeric)) :
    «select/4» (comparisonDispatch depth) mode.encode
      (Term.list (entries.map Candidate.value))
      (Term.list (entries.map fun entry => entry.key.encode model.encode))
      comparisonCallback =
      .ok (match entries with | [] => selected (.atom "nil") | first :: rest => referenceScan model mode first rest) := by
  cases entries with
  | nil => rfl
  | cons first rest => exact scan_matches depth model mode first rest

theorem production_extrema_keep_stable_ranks (depth : Nat) (model : NumericOrder Numeric) (mode : Mode)
    (first : Entry) (rest : List Entry) (key : Entry → ArrayScalar Numeric)
    (positions : (first :: rest).Pairwise (fun a b => a.position < b.position))
    (encoded : ∀ entry ∈ first :: rest, entry.key = (key entry).encode model.encode)
    (ranked : ∀ left ∈ first :: rest, ∀ right ∈ first :: rest,
      comparisonTerm (referenceCompare model.compare (key left) (key right) 0) = keyComparison left.rank right.rank) :
    ∃ winner ∈ first :: rest,
      «select/4» (comparisonDispatch depth) mode.encode (valuesOf (first :: rest)) (keysOf (first :: rest))
        comparisonCallback = .ok (selected winner.value) ∧
        ∀ entry ∈ first :: rest, dominates mode winner entry := by
  apply select_keeps_stable_extremum _ _ _ _ _ positions
  intro left leftMember right rightMember
  rw [encoded left leftMember, encoded right rightMember, callback_matches, ranked left leftMember right rightMember]

theorem production_extrema_ties_law (depth : Nat) (first last : Term) :
    Lynx.apply «production_extrema_keep_original_tied_values:ensures/2» Erlang.program.fun_table depth first last =
      .ok Term.true := by
  let raw : Candidate Int := ⟨.array false [.null, .number 1], first⟩
  let tagged : Candidate Int := ⟨.array true [.null, .number 1], last⟩
  let keys := Term.list [raw.key.encode integerOrder.encode, tagged.key.encode integerOrder.encode]
  have minimum : «select/4» (comparisonDispatch depth) Mode.minimum.encode (Term.list [first, last])
      keys comparisonCallback = .ok (selected first) :=
    production_extrema_match_scan depth integerOrder .minimum [raw, tagged]
  have maximum : «select/4» (comparisonDispatch depth) Mode.maximum.encode (Term.list [first, last])
      keys comparisonCallback = .ok (selected last) :=
    production_extrema_match_scan depth integerOrder .maximum [raw, tagged]
  unfold Lynx.apply «production_extrema_keep_original_tied_values:ensures/2»
  change («select/4» (comparisonDispatch depth) Mode.minimum.encode (Term.list [first, last])
    keys comparisonCallback >>= _) = _
  rw [minimum, Lynx.Except.ok_bind]
  simp [selected]
  change («select/4» (comparisonDispatch depth) Mode.maximum.encode (Term.list [first, last])
    keys comparisonCallback >>= _) = _
  rw [maximum]
  simp [selected, «=:=/2»]

theorem nonfinite_extrema_law (depth : Nat) (firstNaN low high finite lastNaN : Term) :
    Lynx.apply «production_extrema_scan_nonfinite_keys:ensures/5» Erlang.program.fun_table depth
      firstNaN low high finite lastNaN = .ok Term.true := by
  let entries : List (Candidate MixedNumber) :=
    [⟨nonfiniteKey .nan false, firstNaN⟩, ⟨nonfiniteKey .negativeInfinity false, low⟩,
      ⟨nonfiniteKey .positiveInfinity false, high⟩, ⟨nonfiniteKey wrappedZero false, finite⟩,
      ⟨nonfiniteKey .nan true, lastNaN⟩]
  let values := Term.list (entries.map Candidate.value)
  let keys := Term.list (entries.map fun entry => entry.key.encode mixedOrder.encode)
  have minimum : «select/4» (comparisonDispatch depth) Mode.minimum.encode values keys comparisonCallback =
      .ok (selected lastNaN) :=
    production_extrema_match_scan depth mixedOrder .minimum entries
  have maximum : «select/4» (comparisonDispatch depth) Mode.maximum.encode values keys comparisonCallback =
      .ok (selected high) :=
    production_extrema_match_scan depth mixedOrder .maximum entries
  unfold Lynx.apply «production_extrema_scan_nonfinite_keys:ensures/5»
  change («select/4» (comparisonDispatch depth) Mode.minimum.encode values keys comparisonCallback >>= _) = _
  rw [minimum, Lynx.Except.ok_bind]
  simp [selected]
  change («select/4» (comparisonDispatch depth) Mode.maximum.encode values keys comparisonCallback >>= _) = _
  rw [maximum]
  simp [selected, «=:=/2»]

end Elixir.BeamJQ.IEEEPathOrderLawsTest
