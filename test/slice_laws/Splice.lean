module

public import Elixir.BeamJQ.SliceLawsTest
public import Elixir.BeamJQ.ArrayDeletion
public import Erlang.lists

@[expose] public section

namespace Elixir.BeamJQ.SliceLawsTest

open Lynx (Term)
open Erlang.erlang Erlang.lists Elixir.BeamJQ.ArrayDeletion

private theorem reverse_list (left right : List Term) :
    «reverse/2» (.list left) (.list right) = .ok (.list (left.reverse ++ right)) := by
  induction left generalizing right with
  | nil => rfl
  | cons key rest ih =>
    rw [List.reverse_cons, List.append_assoc]
    exact ih (key :: right)

private theorem split_prefix_worker (first rest accumulator : List Term) :
    «split/3» (.integer first.length) (.list (first ++ rest)) (.list accumulator) =
      .ok (.tuple #[.list (accumulator.reverse ++ first), .list rest]) := by
  induction first generalizing accumulator with
  | nil =>
    unfold «split/3»
    have reversed : «reverse/2» (.list accumulator) .nil = .ok (.list accumulator.reverse) := by
      simpa using reverse_list accumulator []
    change («reverse/2» (.list accumulator) .nil >>= _) = _
    rw [reversed]
    simp only [List.append_nil, List.nil_append, Lynx.Except.ok_bind, Lynx.Except.pure_eq_ok]
  | cons head tail ih =>
    unfold «split/3»
    change («-/2» (.integer ((head :: tail).length : Nat)) (.integer 1) >>= _) = _
    simp only [«-/2_integers», List.length_cons, Int.natCast_succ, Int.add_sub_cancel, Lynx.Except.ok_bind]
    simpa [List.reverse_cons, List.append_assoc] using ih (head :: accumulator)

private theorem split_prefix (first rest : List Term) :
    «split/2» (.integer first.length) (.list (first ++ rest)) =
      .ok (.tuple #[.list first, .list rest]) := by
  have nonnegative : «>=/2» (.integer first.length) (.integer 0) = .ok Term.true := by
    simp [«>=/2_integers»]
  have proper : «is_list/1» (.list (first ++ rest)) = .ok Term.true := by
    cases first <;> cases rest <;> rfl
  unfold «split/2»
  have split : «split/3» (.integer first.length) (.list (first ++ rest)) .nil =
      .ok (.tuple #[.list first, .list rest]) := by
    simpa using split_prefix_worker first rest []
  simp [nonnegative, proper, «and/2», Term.true, split]

private theorem skip_worker (head : Term) (removed last : List Term) :
    «nthtail_1/2» (.integer ((head :: removed).length : Nat)) (.list ((head :: removed) ++ last)) =
      .ok (.list last) := by
  induction removed generalizing head with
  | nil => rfl
  | cons next rest ih =>
    unfold «nthtail_1/2»
    change («-/2» (.integer ((head :: next :: rest).length : Nat)) (.integer 1) >>= _) = _
    simpa [«-/2_integers»] using ih next

private theorem skip_removed (removed last : List Term) :
    «nthtail/2» (.integer removed.length) (.list (removed ++ last)) = .ok (.list last) := by
  cases removed with
  | nil => cases last <;> rfl
  | cons head rest =>
    cases rest with
    | nil => rfl
    | cons next tail =>
      let size := Term.integer ((head :: next :: tail).length : Nat)
      have positive : «>/2» size (.integer 1) = .ok Term.true := by
        unfold size
        rw [«>/2_integers», ite_eq_left (by simp; omega)]
      unfold «nthtail/2»
      change Lynx.Except.guard («>/2» size (.integer 1) >>= fun test => «and/2» Term.true test)
        (fun _ => «nthtail_1/2» size (.list ((head :: next :: tail) ++ last))) _ = _
      rw [positive, Lynx.Except.ok_bind]
      exact skip_worker head (next :: tail) last

private theorem append_terms (left right : List Term) :
    «++/2» (.list left) (.list right) = .ok (.list (left ++ right)) := by
  induction left with
  | nil => rfl
  | cons head rest ih => simp [Term.list, «++/2», ih]

private theorem span_length (first selected : List Term) :
    «-/2» (.integer (first.length + selected.length : Nat)) (.integer first.length) =
      .ok (.integer selected.length) := by
  simp [«-/2_integers»]
  omega

theorem splice_preserves_both_sides (first removed last replacement : List Term) :
    «splice/4» (.list (first ++ removed ++ last)) (.integer first.length)
      (.integer (first.length + removed.length : Nat)) (.list replacement) =
      .ok (.list (first ++ replacement ++ last)) := by
  rw [List.append_assoc first removed last]
  unfold «splice/4»
  rw [split_prefix, Lynx.Except.ok_bind]
  simp only [span_length, Lynx.Except.ok_bind, skip_removed, append_terms, List.append_assoc]

private theorem read_selected_worker (selected last : List Term) :
    «sublist_2/2» (.list (selected ++ last)) (.integer selected.length) = .ok (.list selected) := by
  induction selected with
  | nil => cases last <;> rfl
  | cons head rest ih =>
    have positive : «>/2» (.integer ((head :: rest).length : Nat)) (.integer 0) = .ok Term.true := by
      rw [«>/2_integers», ite_eq_left (by simp)]
    unfold «sublist_2/2»
    change Lynx.Except.guard («>/2» (.integer ((head :: rest).length : Nat)) (.integer 0)) _ _ = _
    rw [positive]
    simp [«-/2_integers», Term.true, ih, Term.list]

private theorem read_selected (selected last : List Term) :
    «sublist/2» (.list (selected ++ last)) (.integer selected.length) = .ok (.list selected) := by
  have proper : «is_list/1» (.list (selected ++ last)) = .ok Term.true := by
    cases selected <;> cases last <;> rfl
  unfold «sublist/2»
  simp [proper, «and/2», Term.true, read_selected_worker]

theorem slice_keeps_the_middle (first selected last : List Term) :
    «slice/3» (.list (first ++ selected ++ last)) (.integer first.length)
      (.integer (first.length + selected.length : Nat)) = .ok (.list selected) := by
  rw [List.append_assoc first selected last]
  unfold «slice/3»
  simp only [skip_removed, span_length, Lynx.Except.ok_bind, read_selected]

theorem splice_selected_law (first removed last replacement : Term) :
    «splice_replaces_the_selected_span:ensures/4» first removed last replacement = .ok Term.true := by
  unfold «splice_replaces_the_selected_span:ensures/4»
  change («splice/4» (.list ([first] ++ [removed] ++ [last])) (.integer [first].length)
    (.integer ([first].length + [removed].length : Nat)) (.list [replacement, replacement]) >>= _) = _
  rw [splice_preserves_both_sides, Lynx.Except.ok_bind]
  simp [«=:=/2», Term.list]

theorem slice_selected_law (first selected last : Term) :
    «slice_keeps_only_the_selected_span:ensures/3» first selected last = .ok Term.true := by
  unfold «slice_keeps_only_the_selected_span:ensures/3»
  change («slice/3» (.list ([first] ++ [selected] ++ [last])) (.integer [first].length)
    (.integer ([first].length + [selected].length : Nat)) >>= _) = _
  rw [slice_keeps_the_middle, Lynx.Except.ok_bind]
  simp [«=:=/2», Term.list]

end Elixir.BeamJQ.SliceLawsTest
