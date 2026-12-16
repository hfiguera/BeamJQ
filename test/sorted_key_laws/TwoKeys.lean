module

public import Elixir.BeamJQ.ObjectLawsTest
public import Elixir.BeamJQ.Value
public import Lynx.Modules.Erlang.lists

@[expose] public section

namespace Elixir.BeamJQ.ObjectLawsTest

open Lynx (Term)
open Lynx.Term.Bitstring
open Erlang.erlang

def firstKey : Term := .bitstring ⟨#[97]⟩ 0 (valid_aligned _)
def secondKey : Term := .bitstring ⟨#[195, 169]⟩ 0 (valid_aligned _)

private theorem two_field_enumeration (first second : Term) :
    let fields := [(secondKey, first), (firstKey, second)]
    Term.mapEntries fields = fields ∨ Term.mapEntries fields = fields.reverse := by
  dsimp
  let p := (secondKey, first)
  let q := (firstKey, second)
  change Term.mapEntries [p, q] = [p, q] ∨ Term.mapEntries [p, q] = [q, p]
  have only : ∀ entry ∈ Term.mapEntries [p, q], entry = p ∨ entry = q := by
    intro entry member
    simpa using Term.mem_of_mem_mapEntries member
  have distinct := Term.mapEntries_distinct [p, q]
  have hasFirst : Term.mapLookup (Term.mapEntries [p, q]) firstKey = some second := by
    rw [Term.mapLookup_mapEntries]
    rfl
  have hasSecond : Term.mapLookup (Term.mapEntries [p, q]) secondKey = some first := by
    rw [Term.mapLookup_mapEntries]
    rfl
  generalize Term.mapEntries [p, q] = visible at only distinct hasFirst hasSecond ⊢
  rcases visible with _ | ⟨x, rest⟩
  · cases hasFirst
  rcases rest with _ | ⟨y, rest⟩
  · rcases only x (by simp) with rfl | rfl
    · cases hasFirst
    · cases hasSecond
  have xChoice := only x (by simp)
  have yChoice := only y (by simp)
  rcases xChoice with rfl | rfl <;> rcases yChoice with rfl | rfl
  · exact ((List.pairwise_cons.mp distinct).1 p (by simp) (Term.compareExact_self _)).elim
  · cases rest with
    | nil => exact Or.inl rfl
    | cons z tail =>
      rcases only z (by simp) with rfl | rfl
      · exact ((List.pairwise_cons.mp distinct).1 p (by simp) (Term.compareExact_self _)).elim
      · exact ((List.pairwise_cons.mp (List.pairwise_cons.mp distinct).2).1 q (by simp)
          (Term.compareExact_self _)).elim
  · cases rest with
    | nil => exact Or.inr rfl
    | cons z tail =>
      rcases only z (by simp) with rfl | rfl
      · exact ((List.pairwise_cons.mp (List.pairwise_cons.mp distinct).2).1 p (by simp)
          (Term.compareExact_self _)).elim
      · exact ((List.pairwise_cons.mp distinct).1 q (by simp) (Term.compareExact_self _)).elim
  · exact ((List.pairwise_cons.mp distinct).1 q (by simp) (Term.compareExact_self _)).elim

private theorem in_order :
    Erlang.lists.«sort/1» (.list [firstKey, secondKey]) = .ok (.list [firstKey, secondKey]) := by
  unfold Erlang.lists.«sort/1»
  rfl

private theorem reverse_order :
    Erlang.lists.«sort/1» (.list [secondKey, firstKey]) = .ok (.list [firstKey, secondKey]) := by
  unfold Erlang.lists.«sort/1»
  rfl

theorem sorted_key_law (first second : Term) :
    «object_keys_sort_text_independently_of_the_values:ensures/2» first second = .ok Term.true := by
  let fields := Term.map [(secondKey, first), (firstKey, second)]
  let object := Term.map [
    (.atom "__struct__", .atom "Elixir.BeamJQ.Object"),
    (.atom "fields", fields),
    (.atom "reverse_keys", .list [firstKey, secondKey])
  ]
  have sorted :
      Elixir.BeamJQ.Value.«keys/1» object =
        .ok (.tuple #[.atom "ok", .tuple #[.atom "array", .list [firstKey, secondKey]]]) := by
    have lookup : Elixir.BeamJQ.Object.«fields/1» object = .ok fields := by rfl
    have mapIsNotList : «is_list/1» object = .ok Term.false := by rfl
    unfold Elixir.BeamJQ.Value.«keys/1»
    simp only [mapIsNotList, Lynx.Except.guard_ok, Term.false]
    change (Elixir.BeamJQ.Object.«fields/1» object >>= _) = _
    rw [lookup, Lynx.Except.ok_bind]
    change (Erlang.maps.«keys/1» fields >>= _) = _
    change (Except.ok (Term.list ((Term.mapEntries [(secondKey, first), (firstKey, second)]).map Prod.fst)) >>= _) = _
    rcases two_field_enumeration first second with chosen | chosen <;>
      rw [chosen] <;>
      simp [Elixir.Enum.«sort/1», «is_list/1», Term.true]
    · rw [reverse_order]
      rfl
    · rw [in_order]
      rfl
  unfold «object_keys_sort_text_independently_of_the_values:ensures/2»
  change (Elixir.BeamJQ.Value.«keys/1» object >>= _) = _
  rw [sorted]
  simp [firstKey, secondKey, «=:=/2»]

end Elixir.BeamJQ.ObjectLawsTest
