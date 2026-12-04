module

public import Elixir.BeamJQ.ExtremaLawsTest
public import Elixir.BeamJQ.Evaluator.Extrema
public import Erlang.program

@[expose] public section

namespace Elixir.BeamJQ.ExtremaLawsTest

open Lynx (Dispatcher Term)
open Elixir.BeamJQ.Evaluator.Extrema

inductive Mode where
  | minimum
  | maximum

def Mode.encode : Mode → Term
  | .minimum => .atom "min"
  | .maximum => .atom "max"

structure Entry where
  key : Term
  value : Term
  rank : Int
  position : Nat

def Entry.pair (entry : Entry) : Term := .tuple #[entry.key, entry.value]
def selected (value : Term) : Term := .tuple #[.atom "ok", value]

def keyComparison (left right : Int) : Term :=
  if left < right then .atom "lt" else if right < left then .atom "gt" else .atom "eq"

def choose (mode : Mode) (best next : Entry) : Entry :=
  if next.rank < best.rank then
    match mode with | .minimum => next | .maximum => best
  else
    match mode with | .minimum => best | .maximum => next

-- Positions break a tie only after comparing the keys.
def dominates (mode : Mode) (winner other : Entry) : Prop :=
  match mode with
  | .minimum => winner.rank < other.rank ∨ (winner.rank = other.rank ∧ winner.position ≤ other.position)
  | .maximum => other.rank < winner.rank ∨ (winner.rank = other.rank ∧ other.position ≤ winner.position)

private theorem dominates_self (mode : Mode) (entry : Entry) : dominates mode entry entry := by
  cases mode <;> simp [dominates]

private theorem dominates_trans (mode : Mode) (a b c : Entry)
    (left : dominates mode a b) (right : dominates mode b c) : dominates mode a c := by
  cases mode <;> simp only [dominates] at * <;> omega

private theorem choose_member (mode : Mode) (best next : Entry) :
    choose mode best next = best ∨ choose mode best next = next := by
  cases mode <;> by_cases smaller : next.rank < best.rank <;> simp [choose, smaller]

private theorem choose_dominates (mode : Mode) (best next : Entry) (later : best.position < next.position) :
    dominates mode (choose mode best next) best ∧ dominates mode (choose mode best next) next := by
  cases mode <;> by_cases smaller : next.rank < best.rank <;> simp [choose, smaller, dominates] <;> omega

theorem scan_cons (dispatch : Dispatcher) (mode : Mode) (compare values keys : Term) (best next : Entry)
    (observed : dispatch.pure compare #[next.key, best.key] = .ok (keyComparison next.rank best.rank)) :
    «scan/5» dispatch mode.encode (.cons next.value values) (.cons next.key keys) compare best.pair =
      «scan/5» dispatch mode.encode values keys compare (choose mode best next).pair := by
  conv => lhs; unfold «scan/5»
  simp only [Entry.pair, observed, Lynx.Except.ok_bind]
  cases mode <;> by_cases smaller : next.rank < best.rank <;> by_cases larger : best.rank < next.rank <;>
    simp [Mode.encode, keyComparison, choose, smaller, larger, «preferable?/2», Erlang.erlang.«==/2»,
      Erlang.erlang.«/=/2», Term.true, Term.false, Term.isMember]

theorem scan_stops_at_comparison_error (dispatch : Dispatcher) (mode values keys compare : Term)
    (best next : Entry) (failed : dispatch.pure compare #[next.key, best.key] = .ok (.atom "too_deep")) :
    «scan/5» dispatch mode (.cons next.value values) (.cons next.key keys) compare best.pair =
      .ok (.atom "too_deep") := by
  conv => lhs; unfold «scan/5»
  simp [Entry.pair, failed]

def valuesOf (entries : List Entry) : Term := Term.list (entries.map Entry.value)
def keysOf (entries : List Entry) : Term := Term.list (entries.map Entry.key)

def consistentOrder (dispatch : Dispatcher) (compare : Term) (entries : List Entry) : Prop :=
  ∀ left ∈ entries, ∀ right ∈ entries,
    dispatch.pure compare #[left.key, right.key] = .ok (keyComparison left.rank right.rank)

theorem scan_keeps_stable_extremum (dispatch : Dispatcher) (mode : Mode) (compare : Term)
    (best : Entry) (rest : List Entry)
    (ascendingPositions : (best :: rest).Pairwise (fun a b => a.position < b.position))
    (consistent : consistentOrder dispatch compare (best :: rest)) :
    ∃ winner ∈ best :: rest, «scan/5» dispatch mode.encode (valuesOf rest) (keysOf rest) compare best.pair =
      .ok (selected winner.value) ∧ ∀ entry ∈ best :: rest, dominates mode winner entry := by
  induction rest generalizing best with
  | nil =>
    refine ⟨best, List.mem_cons_self, ?_, ?_⟩
    · unfold «scan/5» valuesOf keysOf Entry.pair selected
      rfl
    · intro entry member
      simp at member
      subst entry
      exact dominates_self mode best
  | cons next rest ih =>
    obtain ⟨bestBefore, remainingOrder⟩ := List.pairwise_cons.mp ascendingPositions
    obtain ⟨nextBefore, restOrder⟩ := List.pairwise_cons.mp remainingOrder
    let chosen := choose mode best next
    have chosenAmong : chosen = best ∨ chosen = next := choose_member mode best next
    have preserved : ∀ entry ∈ chosen :: rest, entry ∈ best :: next :: rest := by
      intro entry member
      rcases List.mem_cons.mp member with rfl | member
      · rcases chosenAmong with chosenBest | chosenNext
        · rw [chosenBest]
          exact List.mem_cons_self
        · rw [chosenNext]
          exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ member)
    have chosenBefore : ∀ entry ∈ rest, chosen.position < entry.position := by
      intro entry member
      rcases chosenAmong with chosenBest | chosenNext
      · rw [chosenBest]
        exact bestBefore entry (List.mem_cons_of_mem _ member)
      · rw [chosenNext]
        exact nextBefore entry member
    obtain ⟨winner, winnerAmong, observed, dominatesRest⟩ := ih chosen
      (List.pairwise_cons.mpr ⟨chosenBefore, restOrder⟩)
      (fun left leftMember right rightMember => consistent left (preserved left leftMember)
        right (preserved right rightMember))
    refine ⟨winner, preserved winner winnerAmong, ?_, ?_⟩
    · change «scan/5» dispatch mode.encode (.cons next.value (valuesOf rest)) (.cons next.key (keysOf rest))
        compare best.pair = _
      rw [scan_cons _ _ _ _ _ _ _ (consistent next (List.mem_cons_of_mem _ List.mem_cons_self)
        best List.mem_cons_self)]
      exact observed
    · have winsChosen := dominatesRest chosen List.mem_cons_self
      obtain ⟨winsBest, winsNext⟩ := choose_dominates mode best next (bestBefore next List.mem_cons_self)
      intro entry member
      rcases List.mem_cons.mp member with isBest | member
      · rw [isBest]
        exact dominates_trans mode winner chosen best winsChosen winsBest
      · rcases List.mem_cons.mp member with isNext | member
        · rw [isNext]
          exact dominates_trans mode winner chosen next winsChosen winsNext
        · exact dominatesRest entry (List.mem_cons_of_mem _ member)

theorem select_keeps_stable_extremum (dispatch : Dispatcher) (mode : Mode) (compare : Term)
    (first : Entry) (rest : List Entry)
    (ascendingPositions : (first :: rest).Pairwise (fun a b => a.position < b.position))
    (consistent : consistentOrder dispatch compare (first :: rest)) :
    ∃ winner ∈ first :: rest,
      «select/4» dispatch mode.encode (valuesOf (first :: rest)) (keysOf (first :: rest)) compare =
        .ok (selected winner.value) ∧ ∀ entry ∈ first :: rest, dominates mode winner entry :=
  scan_keeps_stable_extremum dispatch mode compare first rest ascendingPositions consistent

theorem select_empty (dispatch : Dispatcher) (mode compare : Term) :
    «select/4» dispatch mode .nil .nil compare = .ok (selected (.atom "nil")) := rfl

private def tieDispatch (depth : Nat) : Dispatcher :=
  Dispatcher.ofTable Erlang.program.fun_table depth

private def tieFunction : Term := .function false "Elixir.BeamJQ.ExtremaLawsTest" "tie" 2 #[]

private theorem tied_scan (depth : Nat) (mode : Mode) (first second key : Term) :
    «select/4» (tieDispatch depth) mode.encode (Term.list [first, second]) (Term.list [key, key]) tieFunction =
      .ok (selected (match mode with | .minimum => first | .maximum => second)) := by
  let best : Entry := ⟨key, first, 0, 0⟩
  let next : Entry := ⟨key, second, 0, 1⟩
  have compared : (tieDispatch depth).pure tieFunction #[next.key, best.key] = .ok (keyComparison next.rank best.rank) := by
    unfold tieDispatch tieFunction
    rw [Erlang.program.«Elixir.BeamJQ.ExtremaLawsTest:tie/2».pure]
    rfl
  change «scan/5» (tieDispatch depth) mode.encode (.cons next.value .nil) (.cons next.key .nil)
    tieFunction best.pair = _
  rw [scan_cons _ _ _ _ _ _ _ compared]
  cases mode <;> unfold «scan/5» <;> rfl

theorem tied_minimum_law (depth : Nat) (first second key : Term) :
    Lynx.apply «tied_minimum_keeps_first:ensures/3» Erlang.program.fun_table depth first second key = .ok Term.true := by
  unfold Lynx.apply «tied_minimum_keeps_first:ensures/3»
  simp only [Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind]
  change («select/4» (tieDispatch depth) Mode.minimum.encode (Term.list [first, second])
    (Term.list [key, key]) tieFunction >>= _) = _
  rw [tied_scan, Lynx.Except.ok_bind]
  simp [selected, Erlang.erlang.«=:=/2»]

theorem tied_maximum_law (depth : Nat) (first second key : Term) :
    Lynx.apply «tied_maximum_keeps_last:ensures/3» Erlang.program.fun_table depth first second key = .ok Term.true := by
  unfold Lynx.apply «tied_maximum_keeps_last:ensures/3»
  simp only [Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind]
  change («select/4» (tieDispatch depth) Mode.maximum.encode (Term.list [first, second])
    (Term.list [key, key]) tieFunction >>= _) = _
  rw [tied_scan, Lynx.Except.ok_bind]
  simp [selected, Erlang.erlang.«=:=/2»]

end Elixir.BeamJQ.ExtremaLawsTest
