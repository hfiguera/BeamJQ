module

public import Elixir.BeamJQ.CoreEvaluatorLawsTest
public import Elixir.BeamJQ.Evaluator.Navigation
public import Erlang.lists

@[expose] public section

namespace Elixir.BeamJQ.CoreEvaluatorLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Evaluator.Navigation
open Erlang.erlang

def cursor (reversed expected mode : Term) : Term := .tuple #[reversed, expected, mode]

theorem navigation_records_steps_law (keys previous mode key value pipeline : Term) :
    «navigation_records_steps_and_isolates_subexpressions:ensures/6» keys previous mode key value pipeline =
      .ok Term.true := by
  simp [«navigation_records_steps_and_isolates_subexpressions:ensures/6»,
    «append/3», «subexpression/2», «=:=/2»]

private theorem reverse_keys (extra : List Term) (tail : Term) :
    Erlang.lists.«reverse/2» (Term.list extra) tail = .ok (extra.reverse.foldr Term.cons tail) := by
  induction extra generalizing tail with
  | nil => rfl
  | cons key rest ih =>
    simpa only [Term.list, Erlang.lists.«reverse/2», List.reverse_cons, List.foldr_append, List.foldr_cons,
      List.foldr_nil] using ih (.cons key tail)

private theorem prepend_keys (first rest : List Term) :
    first.foldr Term.cons (Term.list rest) = Term.list (first ++ rest) := by
  induction first with
  | nil => rfl
  | cons key tail ih => simp only [List.foldr_cons, List.cons_append, Term.list, ih]

private theorem track_plain (keys : Term) (extra : List Term) (current value mode : Term) :
    «track/4» (cursor keys current mode) current (Term.list extra) value =
      (do
        let extended ← Erlang.lists.«reverse/2» (Term.list extra) keys
        pure (cursor extended value mode)) := by
  cases extra <;> unfold «track/4» <;> simp [cursor, Term.list, «=:=/2»]

theorem tracking_getpath_records_all_steps (prefixKeys keys : List Term) (current value mode : Term) :
    «track/4» (cursor (Term.list prefixKeys.reverse) current mode)
      current (.tuple #[.atom "array", Term.list keys]) value =
        .ok (cursor (Term.list (prefixKeys ++ keys).reverse) value mode) := by
  rw [«track/4»]
  change «track/4» (cursor (Term.list prefixKeys.reverse) current mode)
    current (Term.list keys) value = _
  rw [track_plain, reverse_keys, Lynx.Except.ok_bind, prepend_keys, List.reverse_append]
  rfl

theorem getpath_extends_location_law (keys current mode first second value : Term) :
    «getpath_extends_location:ensures/6» keys current mode first second value = .ok Term.true := by
  have tracked : «track/4» (cursor keys current mode) current
      (.tuple #[.atom "array", Term.list [first, second]]) value =
        .ok (cursor (.cons second (.cons first keys)) value mode) := by
    rw [«track/4»]
    change «track/4» (cursor keys current mode) current (Term.list [first, second]) value = _
    rw [track_plain, reverse_keys, Lynx.Except.ok_bind]
    rfl
  unfold «getpath_extends_location:ensures/6»
  change («track/4» (cursor keys current mode) current (.tuple #[.atom "array", Term.list [first, second]]) value >>= _) = _
  rw [tracked, Lynx.Except.ok_bind]
  simp [cursor, «=:=/2»]

private theorem common_head (key left right : Term) :
    «separate_locations?/2» (.cons key left) (.cons key right) = «separate_locations?/2» left right := by
  rw [«separate_locations?/2»]
  simp [«=:=/2», Term.true]

theorem locations_ignore_common_prefix (common left right : List Term) :
    «separate_locations?/2» (Term.list (common ++ left)) (Term.list (common ++ right)) =
      «separate_locations?/2» (Term.list left) (Term.list right) := by
  induction common with
  | nil => rfl
  | cons first rest ih =>
    change «separate_locations?/2» (.cons first (Term.list (rest ++ left)))
      (.cons first (Term.list (rest ++ right))) = _
    rw [common_head, ih]

theorem distinct_nonnegative_slots (left right : Int) (leftTail rightTail : Term)
    (leftNatural : 0 ≤ left) (rightNatural : 0 ≤ right) (different : left ≠ right) :
    «separate_locations?/2» (.cons (.integer left) leftTail) (.cons (.integer right) rightTail) =
      .ok Term.true := by
  unfold «separate_locations?/2»
  simp [«=:=/2», «>=/2_integers», «is_integer/1», «is_binary/1»,
    leftNatural, rightNatural, Ne.symm different, Term.false, Term.true]

theorem distinct_binary_fields (a b : ByteArray) (aValid : Term.Bitstring.Valid a 0)
    (bValid : Term.Bitstring.Valid b 0) (leftTail rightTail : Term)
    (different : Term.bitstring a 0 aValid ≠ Term.bitstring b 0 bValid) :
    «separate_locations?/2» (.cons (.bitstring a 0 aValid) leftTail)
      (.cons (.bitstring b 0 bValid) rightTail) = .ok Term.true := by
  unfold «separate_locations?/2»
  have bytesDiffer : b ≠ a := by
    intro equal
    subst b
    exact different rfl
  have unequal : Term.compareExact ((Term.bitstring b 0 bValid).fuel (.bitstring a 0 aValid))
      (.bitstring b 0 bValid) (.bitstring a 0 aValid) ≠ .eq :=
    fun equal => bytesDiffer ((Term.binary_compareExact_eq b a).mp equal)
  simp [unequal, «is_binary/1», «=:=/2», Term.false, Term.true]

theorem binding_location_law (id item : Term) :
    «equal_values_keep_distinct_array_locations:ensures/2» id item = .ok Term.true := by
  have apart : «separate_locations?/2» (Term.list [.integer 0]) (Term.list [.integer 1]) = .ok Term.true :=
    distinct_nonnegative_slots 0 1 .nil .nil (by decide) (by decide) (by decide)
  have same : «separate_locations?/2» (Term.list [.integer 0]) (Term.list [.integer 0]) = .ok Term.false := by
    rw [show Term.list [.integer 0] = .cons (.integer 0) .nil from rfl, common_head]
    unfold «separate_locations?/2»
    rfl
  simp [«equal_values_keep_distinct_array_locations:ensures/2», «binding_changes_path?/3»,
    apart, same, «=:=/2», «=/=/2», «and/2», Term.true, Term.false,
    «ordered_location/2», Elixir.BeamJQ.Path.«index/1», «is_number/1», «is_integer/1», «is_tuple/1»]

end Elixir.BeamJQ.CoreEvaluatorLawsTest
