module

public import Properties

@[expose] public section

namespace Elixir.BeamJQ.ObjectDeletionLawsTest

open Lynx (Term)
open Erlang.erlang Elixir.BeamJQ.ObjectDeletion

private theorem planned_relation_agrees_with_projection (plan path : Term) :
    «planned_relation/2» plan path = .ok (project plan path) := by
  rw [«planned_relation/2».eq_def]
  cases plan <;> try (cases path <;> simp [project, keep, «map_size/1»] <;> done)
  case atom name =>
    by_cases terminal : name = "remove"
    · subst name; simp [project, remove]
    · cases path <;> simp [terminal, project, keep, «map_size/1»]
  case map entries =>
    cases path <;> try (simp [project, keep] <;> done)
    case nil =>
      cases entries <;> simp [project, keep, below, «map_size/1», List.eraseDupsBy_cons]
    case cons key rest =>
      rw [project_map_cons]
      cases found : lookup entries key with
      | none => simp [Erlang.maps.«find/2», found, keep]
      | some child =>
        simpa [Erlang.maps.«find/2», found] using planned_relation_agrees_with_projection child rest
termination_by sizeOf path

theorem direct_planner_law (paths query : Term)
    (required : «planner_matches_requested_prefixes:requires/2» paths query = .ok Term.true) :
    «planner_matches_requested_prefixes:ensures/2» paths query = .ok Term.true := by
  unfold «planner_matches_requested_prefixes:requires/2» at required
  obtain ⟨result, prepared, required⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp required
  split at required
  · rename_i plan
    have status := prepared_status (query := query) prepared
    simp [«planner_matches_requested_prefixes:ensures/2», prepared, status,
      planned_relation_agrees_with_projection, «=:=/2»]
  · simp [Term.true] at required

theorem direct_depth_fallback_law (key remaining : Term) :
    «planner_defers_nonempty_paths_when_the_depth_budget_is_zero:ensures/2» key remaining = .ok Term.true := by
  cbv

theorem direct_field_law (root plan key rest observed : Term)
    (required : «traversal_respects_object_field_removals:requires/5» root plan key rest observed =
      .ok Term.true) :
    «traversal_respects_object_field_removals:ensures/5» root plan key rest observed = .ok Term.true := by
  unfold «traversal_respects_object_field_removals:requires/5» at required
  obtain ⟨result, evaluated, before⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp required
  split at before
  · rename_i updated changed
    have effect := (delete_effect_of_success.1 _ _ _ evaluated updated changed rfl).1.2 key rest
    simp only [«traversal_respects_object_field_removals:ensures/5», evaluated,
      Lynx.Except.ok_bind, planned_relation_agrees_with_projection]
    split
    · rename_i retained
      simpa [effect.1 retained] using before
    · rename_i removed
      simp [effect.2 removed, missing, «=:=/2»]
    · rfl
  · simp [Term.true] at before

theorem direct_mixed_path_law (root plan path observed : Term)
    (required : «traversal_preserves_surviving_mixed_paths:requires/4» root plan path observed = .ok Term.true) :
    «traversal_preserves_surviving_mixed_paths:ensures/4» root plan path observed = .ok Term.true := by
  unfold «traversal_preserves_surviving_mixed_paths:requires/4» at required
  obtain ⟨result, evaluated, rest⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp required
  obtain ⟨position, remapped, before⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp rest
  split at before
  · rename_i updated changed mapped
    have preserved := (delete_effect_of_success.1 _ _ _ evaluated updated changed rfl).2.1
      path mapped remapped
    simpa [«traversal_preserves_surviving_mixed_paths:ensures/4», evaluated, remapped, preserved]
      using before
  · simp [Term.true] at before

theorem direct_array_slots_law (items plan size : Term)
    (required : «traversal_uses_original_array_slots:requires/3» items plan size = .ok Term.true) :
    «traversal_uses_original_array_slots:ensures/3» items plan size = .ok Term.true := by
  unfold «traversal_uses_original_array_slots:requires/3» at required
  obtain ⟨count, counted, required⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp required
  obtain ⟨before, rfl, rfl⟩ := length_witness items count counted
  simp only [Term.true, Lynx.Except.andAlso_eq_true] at required
  obtain ⟨⟨lengthIs, isMap⟩, success⟩ := required
  have sizeIs : size = .integer before.length := by
    cases size <;> simp [«=:=/2», Term.true, Term.false] at lengthIs ⊢
    exact lengthIs.symm
  subst size
  cases plan <;> simp [«is_map/1», Term.true, Term.false] at isMap
  case map entries =>
    obtain ⟨result, evaluated, success⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp success
    split at success
    · rename_i actual changed
      have effect := delete_effect_of_success.1 _ _ _ evaluated (taggedPath actual) changed rfl
      obtain ⟨after, shape, aligned⟩ := effect.2.2 entries before rfl (.tagged before)
      have actualItems : actual = Term.list after := by
        rcases array_shape shape with tagged | bare
        · simpa [taggedPath] using tagged
        · cases after <;> simp [taggedPath, Term.list] at bare
      subst actual
      simpa [«traversal_uses_original_array_slots:ensures/3», evaluated, taggedPath, deleted, «-/1»]
        using aligned.check
    · simp at success

private theorem integer_edits_pass (entries : Entries)
    (numeric : ∀ entry ∈ entries, ∃ index : Int, entry.1 = .integer index) :
    «integer_edits?/1» (pairs entries) = .ok Term.true := by
  induction entries with
  | nil => rw [«integer_edits?/1».eq_def]; rfl
  | cons head tail ih =>
    obtain ⟨index, key⟩ := numeric head (by simp)
    rw [«integer_edits?/1».eq_def]
    simpa [pairs, Term.list, key] using ih (fun entry member => numeric entry (by simp [member]))

theorem direct_alias_fallback_law (item : Term) :
    «traversal_defers_conflicting_signed_aliases:ensures/1» item = .ok Term.true := by
  let entries : Entries := [(.integer (-1), remove), (.integer 0, remove)]
  have enumerated : Erlang.maps.«to_list/1» (.map entries) = .ok (pairs (Term.mapEntries entries)) := rfl
  have integerEdits := integer_edits_pass (Term.mapEntries entries) (by
    intro entry member
    have original := Term.mem_of_mem_mapEntries member
    simp [entries] at original
    rcases original with rfl | rfl <;> exact ⟨_, rfl⟩)
  have deferSlot : «delete_items/4» (.cons item .nil) (.map entries) (.integer 0) (.integer (-1)) =
      .ok (.atom "fallback") := by
    dsimp [entries, remove]
    cbv
  unfold «traversal_defers_conflicting_signed_aliases:ensures/1»
  change («delete/2» (taggedPath (.cons item .nil)) (.map entries) >>= _) = _
  rw [«delete/2».eq_def]
  change («delete_array/3» (taggedPath (.cons item .nil)) (.cons item .nil) (.map entries) >>= _) = _
  rw [«delete_array/3».eq_def, enumerated, Lynx.Except.ok_bind, integerEdits, Lynx.Except.ok_bind]
  simp [«length/1», «-/1», Term.true, deferSlot, «finish_array/3», «=:=/2»]

end Elixir.BeamJQ.ObjectDeletionLawsTest
