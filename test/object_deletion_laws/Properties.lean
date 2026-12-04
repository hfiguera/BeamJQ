module

public import Deletion
public import Planning

@[expose] public section

namespace Elixir.BeamJQ.ObjectDeletionLawsTest

open Lynx (Term Exception)
open Erlang.erlang
open Elixir.BeamJQ.ObjectDeletion

private theorem ready {root paths : Term}
    (required : «object_deletion_succeeds?/2» root paths = .ok Term.true) :
    ∃ plan updated changed,
      «prepare/2» paths (.integer 10000) = .ok (okTerm plan) ∧
      «delete/2» root plan = .ok (deleted updated changed) := by
  unfold «object_deletion_succeeds?/2» at required
  obtain ⟨prepared, planEvaluated, required⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp required
  split at required
  · rename_i plan
    obtain ⟨result, deletion, required⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp required
    split at required
    · rename_i updated changed
      exact ⟨plan, updated, changed, planEvaluated, deletion⟩
    · simp [Term.true] at required
  · simp [Term.true] at required
  · cases required

private theorem delete_object_path {root paths plan : Term}
    (prepared : «prepare/2» paths (.integer 10000) = .ok (okTerm plan))
    {updated changed : Term} (removed : «delete/2» root plan = .ok (deleted updated changed)) :
    Elixir.BeamJQ.Path.«delete/2» root (taggedPath paths) = .ok (deleted updated changed) := by
  unfold Elixir.BeamJQ.Path.«delete/2» taggedPath
  simp [«is_list/1», «is_tuple/1», «tuple_size/1», «element/2», «==/2»,
    Elixir.BeamJQ.Path.«items/1», prepared, removed, okTerm, deleted]

private theorem relation_is {paths plan query : Term} {status : String}
    (prepared : «prepare/2» paths (.integer 10000) = .ok (okTerm plan))
    (relation : (do let result ← «relation/2» paths query; «=:=/2» result (.atom status)) = .ok Term.true) :
    project plan query = .atom status := by
  rw [prepared_status prepared] at relation
  simpa [«=:=/2», Term.equalExact_eq_decide, Term.true, Term.false] using relation

theorem removes_requested_law (root paths key rest : Term)
    (required : «removes_requested:requires/4» root paths key rest = .ok Term.true) :
    «removes_requested:ensures/4» root paths key rest = .ok Term.true := by
  simp only [«removes_requested:requires/4», Term.true, Lynx.Except.andAlso_eq_true] at required
  obtain ⟨eligible, relation⟩ := required
  obtain ⟨plan, updated, changed, prepared, removed⟩ := ready eligible
  have dispatch := delete_object_path prepared removed
  have effect := delete_effect_of_success.1 _ _ _ removed _ _ rfl
  have absent := (effect.1.2 key rest).2 (relation_is prepared relation)
  unfold taggedPath at dispatch
  simp [«removes_requested:ensures/4», «probe_deleted/3», dispatch, deleted, absent, missing]

theorem preserves_unrelated_law (root paths key rest observed : Term)
    (required : «preserves_unrelated:requires/5» root paths key rest observed = .ok Term.true) :
    «preserves_unrelated:ensures/5» root paths key rest observed = .ok Term.true := by
  simp only [«preserves_unrelated:requires/5», Term.true, Lynx.Except.andAlso_eq_true] at required
  obtain ⟨⟨eligible, relation⟩, oldValue⟩ := required
  obtain ⟨plan, updated, changed, prepared, removed⟩ := ready eligible
  have dispatch := delete_object_path prepared removed
  have effect := delete_effect_of_success.1 _ _ _ removed _ _ rfl
  have unchanged := (effect.1.2 key rest).1 (relation_is prepared relation)
  unfold taggedPath at dispatch
  simpa [«preserves_unrelated:ensures/5», «probe_deleted/3», dispatch, deleted, unchanged] using oldValue

theorem preserves_mixed_path_law (root paths observedPath observed : Term)
    (required : «preserves_mixed_path:requires/4» root paths observedPath observed = .ok Term.true) :
    «preserves_mixed_path:ensures/4» root paths observedPath observed = .ok Term.true := by
  simp only [«preserves_mixed_path:requires/4», Term.true, Lynx.Except.andAlso_eq_true] at required
  obtain ⟨⟨eligible, surviving⟩, value⟩ := required
  obtain ⟨plan, updated, changed, prepared, removed⟩ := ready eligible
  have dispatch := delete_object_path prepared removed
  have effect := delete_effect_of_success.1 _ _ _ removed _ _ rfl
  unfold «surviving_path?/3» at surviving
  simp only [prepared, Lynx.Except.ok_bind, okTerm] at surviving
  obtain ⟨result, remap, surviving⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp surviving
  split at surviving
  · rename_i next
    have same := effect.2.1 observedPath next remap
    unfold taggedPath at dispatch
    simp only [«preserves_mixed_path:ensures/4», «probe_survivor/3», prepared, okTerm,
      Lynx.Except.ok_bind, remap, dispatch, deleted, same]
    exact value
  · simp at surviving

theorem uses_original_indices_law (items paths originalLength : Term)
    (required : «uses_original_indices:requires/3» items paths originalLength = .ok Term.true) :
    «uses_original_indices:ensures/3» items paths originalLength = .ok Term.true := by
  unfold «uses_original_indices:requires/3» at required
  obtain ⟨size, sizeIs, eligible⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp required
  obtain ⟨before, rfl, rfl⟩ := length_witness items size sizeIs
  simp only [Term.true, Lynx.Except.andAlso_eq_true] at eligible
  obtain ⟨_, eligible⟩ := eligible
  unfold «array_deletion_succeeds?/2» at eligible
  obtain ⟨prepared, preparation, eligible⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp eligible
  split at eligible
  · rename_i entries
    obtain ⟨result, removed, eligible⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp eligible
    split at eligible
    · rename_i actual changed
      have dispatch := delete_object_path preparation (updated := taggedPath actual) (changed := changed) removed
      have effect := delete_effect_of_success.1 _ _ _ removed _ _ rfl
      obtain ⟨after, shape, align⟩ := effect.2.2 entries before rfl (.tagged before)
      have itemsAre : actual = Term.list after := by
        rcases array_shape shape with tagged | bare
        · simpa [taggedPath] using tagged
        · cases after <;> simp [Term.list] at bare
      subst actual
      have checked := align.check
      unfold taggedPath at dispatch
      simp [«uses_original_indices:ensures/3», «original_indices?/2», preparation,
        dispatch, deleted, length_list, «-/1», checked]
    · simp at eligible
  · simp at eligible

end Elixir.BeamJQ.ObjectDeletionLawsTest
