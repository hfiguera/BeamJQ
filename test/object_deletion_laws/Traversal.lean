module

public import Slices

@[expose] public section

namespace Elixir.BeamJQ.ObjectDeletionLawsTest

open Lynx (Term Exception)
open Erlang.erlang
open Elixir.BeamJQ.Path

def nilValue : Term := .atom "nil"
def okValue (value : Term) : Term := .tuple #[.atom "ok", value]
def flag (changed : Bool) : Term := if changed then Term.true else Term.false
def success (value : Term) (changed : Bool) : Term := .tuple #[.atom "ok", value, flag changed]
def array (items : Term) : Term := .tuple #[.atom "array", items]
def groupResult (children : List Term) (pending : Term) : Term := .tuple #[Term.list children, pending]

-- Matching is on the selector as written. An alias of the same array slot can
-- end this group and begin the next one.
inductive Prefix (key : Term) : Term → List Term → Term → Prop
  | last : Prefix key .nil [] .nil
  | stop {other path rest} (different : «same_deletion_group?/2» key other = .ok Term.false) :
      Prefix key (.cons (.cons other path) rest) [] (.cons (.cons other path) rest)
  | take {other path rest tails pending}
      (same : «same_deletion_group?/2» key other = .ok Term.true)
      (restMatches : Prefix key rest tails pending) :
      Prefix key (.cons (.cons other path) rest) (path :: tails) pending

theorem reverse_into (input tail : List Term) :
    Erlang.lists.«reverse/2» (Term.list input) (Term.list tail) =
      .ok (Term.list (input.reverse ++ tail)) := by
  induction input generalizing tail with
  | nil => rfl
  | cons value input ih =>
    simpa [Term.list, Erlang.lists.«reverse/2», List.reverse_cons, List.append_assoc] using ih (value :: tail)

@[simp] theorem reverse_list (input : List Term) :
    Erlang.lists.«reverse/2» (Term.list input) .nil = .ok (Term.list input.reverse) := by
  simpa using reverse_into input []

theorem Prefix.partition {key input pending : Term} {tails : List Term}
    (matched : Prefix key input tails pending) (acc : List Term) :
    «take_deletion_group/3» key input (Term.list acc) =
      .ok (groupResult (acc.reverse ++ tails) pending) := by
  induction matched generalizing acc with
  | last => unfold «take_deletion_group/3»; simp [groupResult]
  | stop different => unfold «take_deletion_group/3»; simp [different, groupResult, Term.false]
  | take same restMatches ih =>
    unfold «take_deletion_group/3»
    simp [same, Term.true]
    simpa [List.reverse_cons, List.append_assoc] using ih (_ :: acc)

-- Terminal keys accumulate until the descendant groups finish. A descendant
-- group takes its input from the most recent write at this level.
mutual
  inductive Walk : Term → Term → Term → Bool → Prop
    | unchanged (root) : Walk root .nil root false
    | removeRoot (root pending) : Walk root (.cons .nil pending) nilValue true
    | run {root key path pending output changed}
        (groups : Groups root (.cons (.cons key path) pending) [] false output changed) :
        Walk root (.cons (.cons key path) pending) output changed
  inductive Groups : Term → Term → List Term → Bool → Term → Bool → Prop
    | finish {root keys changed output}
        (removed : «delete_keys/2» root (Term.list keys.reverse) = .ok (okValue output)) :
        Groups root .nil keys changed output (changed || (!keys.isEmpty && !Term.equal (Term.fuel root nilValue) root nilValue))
    | defer {root key pending tails remaining keys changed output finalFlag}
        (matched : Prefix key pending tails remaining)
        (rest : Groups root remaining (key :: keys) changed output finalFlag) :
        Groups root (.cons (.cons key .nil) pending) keys changed output finalFlag
    | edit {root key path pending tails remaining keys changed updated written output finalFlag}
        (descendant : path ≠ .nil) (matched : Prefix key pending tails remaining)
        (child : Child root key (.cons path (Term.list tails)) updated written)
        (rest : Groups updated remaining keys (changed || written) output finalFlag) :
        Groups root (.cons (.cons key path) pending) keys changed output finalFlag
  inductive Child : Term → Term → Term → Term → Bool → Prop
    | skip {root key children} (read : «access/2» root key = .ok (okValue nilValue)) :
        Child root key children root false
    | replace {root key children old new updated changed}
        (read : «access/2» root key = .ok (okValue old)) (present : old ≠ nilValue)
        (descendant : Walk old children new changed)
        (write : «put/3» root key new = .ok (okValue updated)) :
        Child root key children updated true
end

private theorem flags_or (first second : Bool) :
    Lynx.Except.orElse (.ok (flag first)) (.ok (flag second)) true = .ok (flag (first || second)) := by
  cases first <;> cases second <;> rfl

private theorem flag_finish (root : Term) (keys : List Term) (changed : Bool) :
    Lynx.Except.orElse (pure (flag changed))
      (Lynx.Except.andAlso («/=/2» (Term.list keys) .nil) («/=/2» root nilValue)) true =
      .ok (flag (changed || (!keys.isEmpty && !Term.equal (Term.fuel root nilValue) root nilValue))) := by
  cases changed
  · cases keys with
    | nil => rfl
    | cons head rest =>
      simp [«/=/2», flag]
  · rfl

theorem replay {root paths output : Term} {changed : Bool} (walk : Walk root paths output changed) :
    «traverse_deletion/2» root paths = .ok (success output changed) := by
  induction walk using Walk.rec
    (motive_2 := fun root paths keys changed output finalFlag _ =>
      «delete_groups/4» root paths (Term.list keys) (flag changed) = .ok (success output finalFlag))
    (motive_3 := fun root key children updated written _ =>
      «delete_child/3» root key children = .ok (success updated written))
  · unfold «traverse_deletion/2»; rfl
  · unfold «traverse_deletion/2»; rfl
  · unfold «traverse_deletion/2»; assumption
  · rename_i root keys changed output removed
    unfold «delete_groups/4»
    simp only [reverse_list, Lynx.Except.ok_bind, removed, okValue]
    rw [← show nilValue = .atom "nil" from rfl, flag_finish]
    rfl
  · rename_i matched rest ih
    unfold «delete_groups/4»
    simpa [matched.partition [_], groupResult] using ih
  · rename_i descendant matched child rest childIH restIH
    unfold «delete_groups/4»
    simp only [matched.partition [_], groupResult, List.reverse_singleton, List.singleton_append,
      Term.list, Lynx.Except.ok_bind]
    simpa [childIH, descendant, success, flags_or] using restIH
  · rename_i read
    unfold «delete_child/3»
    simp [read, okValue, nilValue, success, flag, Term.false]
  · rename_i read present descendant write ih
    unfold «delete_child/3»
    simp only [read, okValue, Lynx.Except.ok_bind]
    split
    · rename_i equality
      exact (present (by simpa [nilValue] using equality)).elim
    · rename_i value _ equality
      simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true, true_and] at equality
      subst value
      simp [ih, write, success, okValue, flag, Term.true]
    · rename_i rejected
      exact (rejected _ rfl).elim

private theorem validated_lists (paths : List (List Term)) (acc : List Term)
    (within : ∀ path ∈ paths, path.length ≤ 10000) :
    «validate_paths/2» (Term.list (paths.map Term.list)) (Term.list acc) =
      .ok (okValue (Term.list (acc.reverse ++ paths.map Term.list))) := by
  induction paths generalizing acc with
  | nil => unfold «validate_paths/2»; simp [okValue]
  | cons path rest ih =>
    have bound := within path List.mem_cons_self
    have bounded : (path.length : Int) ≤ 10000 := by omega
    conv => lhs; unfold «validate_paths/2»
    have listShape : «is_list/1» (Term.list path) = .ok Term.true := by cases path <;> rfl
    have sameItems : «items/1» (Term.list path) = .ok (Term.list path) := by
      cases path <;> unfold «items/1» <;> rfl
    simp [listShape, sameItems, «validate_depth/1», length_list, «=</2_integers», bounded, Term.true]
    have tailBound : ∀ next ∈ rest, List.length next ≤ 10000 := fun next member => within next (by simp [member])
    simpa [List.reverse_cons, List.append_assoc] using ih (Term.list path :: acc) tailBound

theorem replay_sorted {root output : Term} {paths : List (List Term)} {changed : Bool}
    (within : ∀ path ∈ paths, path.length ≤ 10000)
    (walk : Walk root (Term.list (paths.map Term.list)) output changed) :
    «delete_sorted/2» root (Term.list (paths.map Term.list)) = .ok (success output changed) := by
  unfold «delete_sorted/2»
  have validated := validated_lists paths [] within
  simp [validated, okValue, replay walk]

end Elixir.BeamJQ.ObjectDeletionLawsTest
