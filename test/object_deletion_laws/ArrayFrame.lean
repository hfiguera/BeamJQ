module

public import Observation

@[expose] public section

namespace Elixir.BeamJQ.ObjectDeletionLawsTest

open Lynx (Term Exception)
open Erlang.erlang
open Elixir.BeamJQ.ObjectDeletion

def fallback : Term := .atom "fallback"
def affected : Term := .atom "affected"

-- An unaffected observation may move to a lower index at each array ancestor.
def Frame (before after plan : Term) : Prop :=
  ∀ path mapped, «remap/3» before plan path = .ok (okTerm mapped) →
    «mixed_probe/2» after mapped = «mixed_probe/2» before path

def located (value edit : Term) (position : Int) : Term :=
  .tuple #[.atom "ok", value, edit, .integer position]

inductive Aligned (plan : Term) : Int → Int → List Term → List Term → Prop
  | empty (position fromEnd : Int) : Aligned plan position fromEnd [] []
  | drop {position fromEnd : Int} {item : Term} {before after : List Term}
      (selected : «slot_edit/3» plan (.integer position) (.integer fromEnd) = .ok remove)
      (tail : Aligned plan (position + 1) (fromEnd + 1) before after) :
      Aligned plan position fromEnd (item :: before) after
  | retain {position fromEnd : Int} {item updated edit : Term} {before after : List Term}
      (selected : «slot_edit/3» plan (.integer position) (.integer fromEnd) = .ok edit)
      (kept : edit ≠ remove) (supported : edit ≠ fallback)
      (unchanged : edit = nothing → updated = item)
      (frame : Frame item updated edit)
      (tail : Aligned plan (position + 1) (fromEnd + 1) before after) :
      Aligned plan position fromEnd (item :: before) (updated :: after)

theorem length_list (items : List Term) :
    «length/1» (Term.list items) = .ok (.integer items.length) := by
  induction items with
  | nil => rfl
  | cons head tail ih => simp [«length/1», ih]

theorem length_witness (source length : Term) (count : «length/1» source = .ok length) :
    ∃ items : List Term, source = Term.list items ∧ length = .integer items.length := by
  cases source with
  | nil => exact ⟨[], rfl, by simpa [«length/1»] using count.symm⟩
  | cons head tail =>
    simp only [«length/1»] at count
    obtain ⟨tailLength, tailCount, count⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp count
    obtain ⟨items, tailIs, lengthIs⟩ := length_witness tail tailLength tailCount
    subst tail tailLength
    exact ⟨head :: items, rfl, by simpa using count.symm⟩
  | _ => simp [«length/1»] at count
termination_by sizeOf source

theorem exact_atom_ne {value : Term} {name : String} (different : value ≠ .atom name) :
    «=/=/2» value (.atom name) = .ok Term.true := by
  have miss : ¬ Same value (.atom name) := fun h => different ((Term.compareExact_eq_atom _ _).mp h)
  simp only [«=/=/2», Term.equalExact_eq_decide, miss, decide_false, Bool.false_eq_true, ite_false]

private theorem exact_nil_false {value : Term} (present : value ≠ nothing) :
    «=:=/2» value (.atom "nil") = .ok Term.false := by
  have unequal : ¬ Same value (.atom "nil") := fun same =>
    present ((Term.compareExact_eq_atom value "nil").mp same)
  simp only [«=:=/2», Term.equalExact_eq_decide, unequal, decide_false, Bool.false_eq_true, ite_false]

private theorem requested_edit_eq (plan position fromEnd : Term) :
    «requested_edit/3» plan position fromEnd = «slot_edit/3» plan position fromEnd := by
  unfold «requested_edit/3» «slot_edit/3»
  generalize Elixir.Map.«get/2» plan position = positiveLookup
  generalize Elixir.Map.«get/2» plan fromEnd = negativeLookup
  cases positiveLookup <;> cases negativeLookup <;> try rfl
  simp only [Lynx.Except.ok_bind]
  rename_i positive negative
  by_cases positiveAbsent : positive = nothing <;> by_cases negativeAbsent : negative = nothing
  · subst positive negative
    rfl
  · subst positive
    rfl
  · subst negative
    simp only [exact_nil_false positiveAbsent, Lynx.Except.ok_bind, Term.false]
    split <;> first | rfl | contradiction
  · simp only [exact_nil_false positiveAbsent, exact_nil_false negativeAbsent,
      Lynx.Except.ok_bind, Term.false]
    split <;> first | rfl | contradiction

private theorem at_head (item : Term) (rest : List Term) :
    «at/2» (Term.list (item :: rest)) (.integer 0) = .ok (okTerm item) := by
  unfold «at/2»
  rfl

private theorem at_tail (item : Term) (rest : List Term) {index : Int} (positive : 0 < index) :
    «at/2» (Term.list (item :: rest)) (.integer index) =
      «at/2» (Term.list rest) (.integer (index - 1)) := by
  have nonzero : index ≠ 0 := by omega
  conv => lhs; unfold «at/2»
  split
  · rename_i impossible
    exact False.elim (nonzero (by simpa using impossible))
  · simp [positive, Term.true]

theorem frame_no_edit (value : Term) : Frame value value nothing := by
  intro path mapped mappedIs
  unfold «remap/3» nothing at mappedIs
  simp [okTerm] at mappedIs
  subst mapped
  rfl

theorem frame_removed (old new : Term) : Frame old new remove := by
  intro path mapped mappedIs
  unfold «remap/3» remove at mappedIs
  simp [okTerm] at mappedIs

theorem frame_empty (value : Term) : Frame value value (.map []) := by
  intro path mapped mappedIs
  unfold «remap/3» at mappedIs
  split at mappedIs <;>
    simp [«map_size/1», okTerm] at mappedIs <;>
    try (subst mapped; rfl)

theorem frame_null (plan : Term) : Frame nothing nothing plan := by
  intro path mapped mappedIs
  unfold «remap/3» nothing at mappedIs
  split at mappedIs <;> simp [okTerm] at mappedIs <;> try (subst mapped; rfl)
  all_goals first | contradiction | (rename_i impossible; exact False.elim (impossible rfl))

theorem aligned_empty_plan (items : List Term) (position fromEnd : Int) :
    Aligned (.map []) position fromEnd items items := by
  induction items generalizing position fromEnd with
  | nil => exact .empty _ _
  | cons item rest ih =>
    exact .retain rfl (by simp [remove]) (by simp [fallback])
      (fun _ => rfl) (frame_no_edit item) (ih _ _)

theorem Aligned.check {plan : Term} {position fromEnd : Int} {before after : List Term}
    (alignment : Aligned plan position fromEnd before after) :
    «slots_match?/5» (Term.list before) (Term.list after) plan (.integer position) (.integer fromEnd) =
      .ok Term.true := by
  induction alignment with
  | empty => unfold «slots_match?/5»; rfl
  | drop selected tail ih =>
    unfold «slots_match?/5»
    simp only [requested_edit_eq, selected, Lynx.Except.ok_bind, remove, «+/2_integers»]
    exact ih
  | @retain position fromEnd item updated edit before after selected kept supported unchanged frame tail ih =>
    unfold «slots_match?/5»
    simp only [Term.list, requested_edit_eq, selected, Lynx.Except.ok_bind, «+/2_integers»]
    split
    · exact False.elim (kept rfl)
    · by_cases noEdit : edit = nothing
      · subst edit
        have identity := unchanged rfl
        subst updated
        simpa [nothing, «=/=/2»] using ih
      · simp [exact_atom_ne (show edit ≠ .atom "nil" from noEdit), ih]


private theorem locate_head (item : Term) (rest : List Term) (plan edit : Term)
    (position fromEnd : Int)
    (selected : «slot_edit/3» plan (.integer position) (.integer fromEnd) = .ok edit)
    (kept : edit ≠ remove) (supported : edit ≠ fallback) :
    «locate/5» (Term.list (item :: rest)) plan (.integer 0) (.integer position) (.integer fromEnd) =
      .ok (located item edit 0) := by
  change «locate/5» (.cons item (Term.list rest)) plan (.integer 0) (.integer position)
    (.integer fromEnd) = _
  rw [«locate/5»]
  simp only [requested_edit_eq, selected, Lynx.Except.ok_bind, located]
  split <;> first | rfl | contradiction

private theorem locate_dropped_head (item : Term) (rest : List Term) (plan : Term)
    (position fromEnd : Int)
    (selected : «slot_edit/3» plan (.integer position) (.integer fromEnd) = .ok remove) :
    «locate/5» (Term.list (item :: rest)) plan (.integer 0) (.integer position) (.integer fromEnd) =
      .ok affected := by
  change «locate/5» (.cons item (Term.list rest)) plan (.integer 0) (.integer position)
    (.integer fromEnd) = _
  rw [«locate/5»]
  simp only [requested_edit_eq, selected, Lynx.Except.ok_bind, remove, affected]
  rfl

private theorem locate_tail (item : Term) (rest : List Term) (plan edit : Term)
    (source position fromEnd : Int) (nonzero : source ≠ 0)
    (selected : «slot_edit/3» plan (.integer position) (.integer fromEnd) = .ok edit)
    (supported : edit ≠ fallback) (keeps : Term)
    (decision : «=/=/2» edit remove = .ok keeps) :
    «locate/5» (Term.list (item :: rest)) plan (.integer source) (.integer position) (.integer fromEnd) =
      «locate_next/6» (Term.list rest) plan (.integer source) (.integer position) (.integer fromEnd)
        keeps := by
  change «locate/5» (.cons item (Term.list rest)) plan (.integer source) (.integer position)
    (.integer fromEnd) = _
  rw [«locate/5»]
  · simp only [requested_edit_eq, selected, Lynx.Except.ok_bind]
    split
    · exact False.elim (supported rfl)
    · unfold remove at decision
      rw [decision]
      rfl
  · intro impossible
    exact nonzero (by simpa using impossible)

theorem Aligned.located {plan : Term} {position fromEnd : Int} {before after : List Term}
    (alignment : Aligned plan position fromEnd before after)
    (source : Int) (value edit mapped : Term)
    (found : «locate/5» (Term.list before) plan (.integer source) (.integer position) (.integer fromEnd) =
      .ok (.tuple #[.atom "ok", value, edit, mapped])) :
    ∃ output, 0 ≤ source ∧
      «at/2» (Term.list before) (.integer source) = .ok (okTerm value) ∧
      «at/2» (Term.list after) mapped = .ok (okTerm output) ∧ Frame value output edit ∧
      ∃ index : Int, mapped = .integer index ∧ 0 ≤ index := by
  induction alignment generalizing source value edit mapped with
  | empty => unfold «locate/5» at found; simp at found
  | @drop position fromEnd item before after selected tail ih =>
    by_cases zero : source = 0
    · subst source
      rw [locate_dropped_head _ _ _ _ _ selected] at found
      simp [affected] at found
    · rw [locate_tail _ _ _ _ _ _ _ zero selected (by simp [remove, fallback])
        Term.false (by rfl)] at found
      unfold «locate_next/6» at found
      simp only [«-/2», «+/2_integers», Lynx.Except.ok_bind] at found
      obtain ⟨result, locatedTail, finished⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp found
      split at finished
      · rename_i child childEdit tailIndex
        simp [Term.isMember, Term.false] at finished
        obtain ⟨rfl, rfl, rfl⟩ := finished
        obtain ⟨output, sourceOk, getSource, getOutput, frame, index⟩ :=
          ih (source - 1) child childEdit tailIndex locatedTail
        refine ⟨output, by omega, ?_, getOutput, frame, index⟩
        rw [at_tail _ _ (by omega)]
        exact getSource
      · simp at finished
      · cases finished
  | @retain position fromEnd item updated chosen before after selected kept supported unchanged frame tail ih =>
    by_cases zero : source = 0
    · subst source
      rw [locate_head _ _ _ _ _ _ selected kept supported] at found
      simp at found
      obtain ⟨rfl, rfl, rfl⟩ := found
      exact ⟨updated, by omega, at_head _ _, at_head _ _, frame, 0, rfl, by omega⟩
    · have keptEdit := exact_atom_ne (show chosen ≠ .atom "remove" from kept)
      rw [locate_tail _ _ _ _ _ _ _ zero selected supported Term.true keptEdit] at found
      unfold «locate_next/6» at found
      simp only [«-/2», «+/2_integers», Lynx.Except.ok_bind] at found
      obtain ⟨result, locatedTail, finished⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp found
      split at finished
      · rename_i child childEdit tailIndex
        obtain ⟨output, sourceOk, getSource, getOutput, survives, next, rfl, nextOk⟩ :=
          ih (source - 1) child childEdit tailIndex locatedTail
        simp [Term.isMember, «+/2_integers», Term.true] at finished
        obtain ⟨rfl, rfl, rfl⟩ := finished
        refine ⟨output, by omega, ?_, ?_, survives, next + 1, rfl, by omega⟩
        · rw [at_tail _ _ (by omega)]
          exact getSource
        · rw [at_tail _ _ (by omega)]
          simpa using getOutput
      · simp at finished
      · cases finished

end Elixir.BeamJQ.ObjectDeletionLawsTest
