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
  have absent := (effect.2 key rest).2 (relation_is prepared relation)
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
  have unchanged := (effect.2 key rest).1 (relation_is prepared relation)
  unfold taggedPath at dispatch
  simpa [«preserves_unrelated:ensures/5», «probe_deleted/3», dispatch, deleted, unchanged] using oldValue

end Elixir.BeamJQ.ObjectDeletionLawsTest
