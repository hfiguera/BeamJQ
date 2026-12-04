module

public import Elixir.BeamJQ.ArrayDeletion

@[expose] public section

namespace Elixir.BeamJQ.IEEEPathOrderLawsTest

open Lynx (Term)
open Erlang.erlang
open Elixir.BeamJQ.ArrayDeletion

theorem array_length (items : List Term) :
    «length/1» (Term.list items) = .ok (.integer items.length) := by
  induction items with
  | nil => rfl
  | cons head tail ih => simp [«length/1», ih]

theorem decoded_array {source length : Term} (measured : «length/1» source = .ok length) :
    ∃ items, source = Term.list items ∧ length = .integer (items : List Term).length := by
  cases source with
  | nil => exact ⟨[], rfl, by simpa [«length/1»] using measured.symm⟩
  | cons head tail =>
    simp only [«length/1»] at measured
    obtain ⟨tailLength, tailCount, result⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp measured
    obtain ⟨items, rfl, rfl⟩ := decoded_array tailCount
    exact ⟨head :: items, rfl, by simpa using result.symm⟩
  | _ => simp [«length/1»] at measured
termination_by sizeOf source

theorem array_is_list (items : List Term) :
    «is_list/1» (Term.list items) = .ok Term.true := by cases items <;> rfl

private theorem sublist_worker_full (items : List Term) :
    Erlang.lists.«sublist_2/2» (Term.list items) (.integer items.length) = .ok (Term.list items) := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
    have positive : compare ((rest.length : Int) + 1) 0 = .gt := Int.compare_eq_gt.mpr (by omega)
    conv => lhs; unfold Erlang.lists.«sublist_2/2»
    simp [Term.list, «>/2», positive, Term.true, «-/2_integers», ih]

private theorem sublist_full (items : List Term) :
    Erlang.lists.«sublist/2» (Term.list items) (.integer items.length) = .ok (Term.list items) := by
  unfold Erlang.lists.«sublist/2»
  simp [array_is_list, Term.true, «and/2», sublist_worker_full]

private theorem nthtail_worker_full (head : Term) (rest : List Term) :
    Erlang.lists.«nthtail_1/2» (.integer ((head :: rest).length : Nat)) (Term.list (head :: rest)) =
      .ok Term.nil := by
  induction rest generalizing head with
  | nil => rfl
  | cons next tail ih =>
    unfold Erlang.lists.«nthtail_1/2»
    change («-/2» (.integer ((head :: next :: tail).length : Nat)) (.integer 1) >>= fun size =>
      Erlang.lists.«nthtail_1/2» size (Term.list (next :: tail))) = _
    simpa [«-/2_integers»] using ih next

private theorem nthtail_full (items : List Term) :
    Erlang.lists.«nthtail/2» (.integer items.length) (Term.list items) = .ok Term.nil := by
  cases items with
  | nil => rfl
  | cons head rest =>
    cases rest with
    | nil => rfl
    | cons next tail =>
      let size := Term.integer ((head :: next :: tail).length : Nat)
      have positive : «>/2» size (.integer 1) = .ok Term.true := by
        unfold size
        rw [«>/2_integers», ite_eq_left (by simp; omega)]
      unfold Erlang.lists.«nthtail/2»
      change Lynx.Except.guard
        («>/2» size (.integer 1) >>= fun test => «and/2» Term.true test)
        (fun _ => Erlang.lists.«nthtail_1/2» size (Term.list (head :: next :: tail))) _ = _
      rw [positive, Lynx.Except.ok_bind]
      exact nthtail_worker_full head (next :: tail)

private theorem append_empty (items : List Term) :
    «++/2» (Term.list items) .nil = .ok (Term.list items) := by
  induction items with
  | nil => rfl
  | cons item rest ih => simp [«++/2», ih]

theorem slice_full (items : List Term) :
    «slice/3» (Term.list items) (.integer 0) (.integer items.length) = .ok (Term.list items) := by
  have start : Erlang.lists.«nthtail/2» (.integer 0) (Term.list items) = .ok (Term.list items) := by
    cases items <;> rfl
  unfold «slice/3»
  simp [start, «-/2_integers», sublist_full]

theorem splice_full (items replacement : List Term) :
    «splice/4» (Term.list items) (.integer 0) (.integer items.length) (Term.list replacement) =
      .ok (Term.list replacement) := by
  have splitAtZero : Erlang.lists.«split/2» (.integer 0) (Term.list items) =
      .ok (.tuple #[.nil, Term.list items]) := by
    cases items <;> rfl
  unfold «splice/4»
  simp [splitAtZero, «-/2_integers», nthtail_full, append_empty, «++/2»]

def span (first last : Int) : Term := .tuple #[.integer first, .integer last]

private abbrev Entries := List (Term × Term)

private theorem mark_window (entries : Entries) (first last : Int) :
    ∃ marked, «mark/3» (.map entries) (.integer first) (.integer last) = .ok (.map marked) ∧
      ∀ position : Int, Term.mapLookup marked (.integer position) =
        if first ≤ position ∧ position < last then some Term.true
        else Term.mapLookup entries (.integer position) := by
  by_cases inside : first < last
  · have step : «mark/3» (.map entries) (.integer first) (.integer last) =
        «mark/3» (.map ((.integer first, Term.true) :: entries)) (.integer (first + 1)) (.integer last) := by
      conv => lhs; unfold «mark/3»
      simp [«</2_integers», inside, Term.true, Erlang.maps.«put/3», «+/2_integers»]
    rw [step]
    obtain ⟨marked, computed, queries⟩ :=
      mark_window ((.integer first, Term.true) :: entries) (first + 1) last
    refine ⟨marked, computed, fun position => ?_⟩
    rw [queries]
    by_cases equal : position = first
    · subst position
      simp [Term.mapLookup, inside]
    · have later : first + 1 ≤ position ↔ first ≤ position := by omega
      simp [Term.mapLookup, equal, later]
  · refine ⟨entries, ?_, fun position => ?_⟩
    · unfold «mark/3»
      simp [«</2_integers», inside, Term.false]
    · rw [ite_eq_right (by omega)]
termination_by (last - first).toNat
decreasing_by omega

private def survivors (first last position : Int) : List Term → List Term
  | [] => []
  | item :: rest =>
    if first ≤ position ∧ position < last then survivors first last (position + 1) rest
    else item :: survivors first last (position + 1) rest

private theorem discard_marked (items : List Term) (entries : Entries) (first last position : Int)
    (queries : ∀ index : Int, Term.mapLookup entries (.integer index) =
      if first ≤ index ∧ index < last then some Term.true else none) :
    «discard/3» (Term.list items) (.map entries) (.integer position) =
      .ok (Term.list (survivors first last position items)) := by
  induction items generalizing position with
  | nil => unfold «discard/3»; rfl
  | cons item rest ih =>
    have read : Elixir.Map.«get/2» (.map entries) (.integer position) =
        .ok (if first ≤ position ∧ position < last then Term.true else .atom "nil") := by
      by_cases inside : first ≤ position ∧ position < last <;>
        simp [Elixir.Map.«get/2», Elixir.Map.«get/3», Term.getMapKeys_single, queries, inside]
    conv => lhs; unfold «discard/3»
    by_cases inside : first ≤ position ∧ position < last <;>
      simp [read, inside, survivors, Term.true, Term.isMember, «+/2_integers», ih]

private theorem discard_window (items : List Term) (first last : Int) :
    «discard/2» (Term.list items) (Term.list [span first last]) =
      .ok (Term.list (survivors first last 0 items)) := by
  obtain ⟨marked, computed, queries⟩ := mark_window [] first last
  unfold «discard/2»
  have collected : «collect/2» (Term.list [span first last]) (.map []) = .ok (.map marked) := by
    change «collect/2» (.cons (span first last) .nil) (.map []) = _
    unfold «collect/2» span
    change («mark/3» (.map []) (.integer first) (.integer last) >>= fun marked => «collect/2» .nil marked) = _
    rw [computed, Lynx.Except.ok_bind]
    unfold «collect/2»
    rfl
  rw [collected, Lynx.Except.ok_bind]
  exact discard_marked items marked first last 0 queries

private theorem survivors_past (items : List Term) (first last position : Int)
    (past : last ≤ position) : survivors first last position items = items := by
  induction items generalizing position with
  | nil => rfl
  | cons item rest ih =>
    simp [survivors, Int.not_lt.mpr past, ih (position + 1) (by omega)]

private theorem survivors_erase (items : List Term) (position : Int) (index : Nat) :
    survivors (position + index) (position + index + 1) position items = items.eraseIdx index := by
  induction items generalizing position index with
  | nil => rfl
  | cons item rest ih =>
    cases index with
    | zero =>
      have less : position < position + 1 := by omega
      simp [survivors, less, survivors_past rest position (position + 1) (position + 1) (by omega)]
    | succ index =>
      have outside : ¬ (position + (↑(index + 1) : Int) ≤ position ∧
          position < position + (↑(index + 1) : Int) + 1) := by omega
      have step : position + (↑(index + 1) : Int) = position + 1 + (index : Int) := by omega
      rw [survivors, ite_eq_right outside, step, ih (position + 1) index, List.eraseIdx_cons_succ]

theorem discard_index (items : List Term) (index : Nat) :
    «discard/2» (Term.list items) (Term.list [span index (index + 1)]) =
      .ok (Term.list (items.eraseIdx index)) := by
  rw [discard_window]
  have erased := survivors_erase items 0 index
  simp only [Int.zero_add] at erased
  rw [erased]

private theorem survivors_empty (items : List Term) (position stop : Int)
    (start : 0 ≤ position) (finish : position + items.length ≤ stop) :
    survivors 0 stop position items = [] := by
  induction items generalizing position with
  | nil => rfl
  | cons item rest ih =>
    have inside : 0 ≤ position ∧ position < stop := ⟨start, by simp at finish; omega⟩
    have next : position + 1 + rest.length ≤ stop := by simp at finish; omega
    simp [survivors, inside, ih (position + 1) (by omega) next]

theorem discard_full_range (items : List Term) :
    «discard/2» (Term.list items) (Term.list [span 0 items.length]) = .ok Term.nil := by
  rw [discard_window, survivors_empty items 0 items.length (by omega) (by simp)]

end Elixir.BeamJQ.IEEEPathOrderLawsTest
