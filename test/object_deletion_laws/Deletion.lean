module

public import Observation

@[expose] public section

namespace Elixir.BeamJQ.ObjectDeletionLawsTest

open Lynx (Term Exception)
open Erlang.erlang
open Elixir.BeamJQ.ObjectDeletion

private theorem not_seen {key other plan : Term} {rest : Entries}
    (distinct : Distinct ((key, plan) :: rest)) (same : Same other key) :
    lookup rest other = none := by
  apply no_lookup
  intro entry member hit
  exact (List.pairwise_cons.mp distinct).1 entry member
    (same_trans (same_sym.mp same) hit)

private theorem fields_step {before middle after rest : Entries} {key plan : Term}
    (distinct : Distinct ((key, plan) :: rest))
    (remaining : FieldEffect middle after rest)
    (separate : ∀ other, ¬ Same other key → lookup middle other = lookup before other)
    (atKey : ∀ other path, Same other key →
      (project plan path = keep → probeBinding (lookup middle other) path =
        probeBinding (lookup before other) path) ∧
      (project plan path = remove → probeBinding (lookup middle other) path = .ok missing)) :
    FieldEffect before after ((key, plan) :: rest) := by
  intro other path
  by_cases same : Same other key
  · have kept := (remaining other path).1
    simp only [project_map_cons, not_seen distinct same, Option.map_none, Option.getD_none] at kept
    have step := atKey other path same
    have status : project (.map ((key, plan) :: rest)) (.cons other path) = project plan path := by
      rw [project_map_cons, lookup_cons, ite_eq_left same]
      rfl
    rw [status]
    exact ⟨fun h => (kept trivial).trans (step.1 h), fun h => (kept trivial).trans (step.2 h)⟩
  · have status : project (.map ((key, plan) :: rest)) (.cons other path) =
        project (.map rest) (.cons other path) := by
      simp [project_map_cons, lookup_cons, same]
    rw [status]
    exact ⟨fun h => by rw [(remaining other path).1 h, separate other same], (remaining other path).2⟩

private theorem kept_null_binding {binding : Option Term}
    (asNull : binding.getD nothing = nothing) {rest : Term} (hasKey : rest ≠ .nil) :
    probeBinding binding rest = .ok missing := by
  cases binding with
  | none => rfl
  | some value =>
    have nilValue : value = nothing := asNull
    subst value
    change «probe/2» nothing rest = .ok missing
    cases rest <;> first | contradiction | (unfold «probe/2» nothing; rfl)

def DeletePost (root plan result : Term) : Prop :=
  ∀ updated changed, result = deleted updated changed → DeleteEffect root updated plan

def FieldsPost (fields plan changed result : Term) : Prop :=
  ∀ before edits updated flag,
    fields = .map before → plan = pairs edits → Distinct edits → result = deleted updated flag →
    ∃ after : Entries, updated = .map after ∧
      (flag = Term.false → after = before ∧ changed = Term.false) ∧ FieldEffect before after edits

private theorem empty_plan_guard {plan : Term}
    (accepted : Lynx.Except.guardPassed
      (Lynx.Except.tryWith
        (do let size ← «map_size/1» plan; «==/2» size (.integer 0))
        (fun value => pure value) (fun _ => pure (.atom "false"))) = true) :
    plan = .map [] := by
  cases plan <;> simp [«map_size/1», Lynx.Except.guardPassed] at accepted
  rename_i entries
  cases entries with
  | nil => rfl
  | cons head tail =>
    simp [List.eraseDupsBy_cons] at accepted

private theorem get_object_fields {root order : Term} {fields : Entries}
    (shape : Term.getMapKeys [.atom "__struct__", .atom "fields", .atom "reverse_keys"] root =
      [.atom "Elixir.BeamJQ.Object", .map fields, order]) :
    Term.getMapKeys [.atom "__struct__", .atom "fields"] root =
      [.atom "Elixir.BeamJQ.Object", .map fields] := by
  cases root with
  | map entries =>
    rw [map_keys] at shape ⊢
    cases tag : lookup entries (.atom "__struct__") <;>
      cases value : lookup entries (.atom "fields") <;>
      cases keys : lookup entries (.atom "reverse_keys") <;>
      simp_all [List.mapM, List.mapM.loop, Bind.bind]
  | _ => simp [Term.getMapKeys] at shape

private theorem computed_fields {value returned : Term}
    (enumerated : Erlang.maps.«to_list/1» value = .ok returned) :
    ∃ entries : Entries, value = .map entries ∧ returned = pairs (Term.mapEntries entries) := by
  cases value <;> simp [Erlang.maps.«to_list/1»] at enumerated
  rename_i entries
  exact ⟨entries, rfl, enumerated.symm⟩

private theorem field_effect_on_object {root updated : Term} {before after changes : Entries}
    (readOld : ∀ key rest, «probe/2» root (.cons key rest) = probeBinding (lookup before key) rest)
    (readNew : ∀ key rest, «probe/2» updated (.cons key rest) = probeBinding (lookup after key) rest)
    (effect : FieldEffect before after (Term.mapEntries changes)) :
    ∀ key rest,
      (project (.map changes) (.cons key rest) = keep →
        «probe/2» updated (.cons key rest) = «probe/2» root (.cons key rest)) ∧
      (project (.map changes) (.cons key rest) = remove →
        «probe/2» updated (.cons key rest) = .ok missing) := by
  intro key rest
  rw [readOld, readNew, ← project_enumerated]
  exact effect key rest

theorem delete_effect_of_success :
    (∀ root plan result, «delete/2» root plan = .ok result → DeletePost root plan result) ∧
    (∀ fields plan changed result, «delete_fields/3» fields plan changed = .ok result →
      FieldsPost fields plan changed result) := by
  apply «delete/2».mutual_fixpoint_induct
    (motive_1 := fun f => ∀ root plan result, f root plan = .ok result → DeletePost root plan result)
    (motive_2 := fun f => ∀ fields plan changed result, f fields plan changed = .ok result →
      FieldsPost fields plan changed result)
  · exact Lynx.Except.admissible_returns2 DeletePost
  · exact Lynx.Except.admissible_returns3 FieldsPost
  · intro applyFields ih root plan result evaluated updated changed returned
    subst result
    dsimp only at evaluated
    split at evaluated
    · simp [deleted] at evaluated
      obtain ⟨rfl, _⟩ := evaluated
      refine ⟨?_, fun key rest => ⟨?_, fun _ => probe_null key rest⟩⟩
      · unfold project keep
        simp [remove]
      · unfold project keep
        simp [remove]
    · simp only [Lynx.Except.guard_wf] at evaluated
      split at evaluated
      · cases evaluated
      · split at evaluated
        · rename_i accepted
          have empty : plan = .map [] := empty_plan_guard accepted
          simp [deleted] at evaluated
          obtain ⟨rfl, _⟩ := evaluated
          subst plan
          refine ⟨fun _ => rfl, fun key rest => ?_⟩
          simp [project_empty, keep, remove]
        · rename_i rejected
          split at evaluated
          · simp [deleted] at evaluated
            obtain ⟨rfl, _⟩ := evaluated
            exact ⟨fun _ => rfl, fun key rest => ⟨fun _ => rfl, fun _ => probe_null key rest⟩⟩
          · split at evaluated
            · rename_i fields order shape
              obtain ⟨listed, listIs, applied⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp evaluated
              obtain ⟨changes, formsMap, rfl⟩ := computed_fields listIs
              subst plan
              have shape := get_object_fields shape
              obtain ⟨fieldsResult, fieldsReturned, finished⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp applied
              have distinct := Term.mapEntries_distinct changes
              split at finished
              · rename_i unchangedFields
                obtain ⟨after, _, flagIs, effect⟩ :=
                  ih _ _ _ _ fieldsReturned fields (Term.mapEntries changes) unchangedFields
                    Term.false rfl rfl distinct rfl
                simp [deleted] at finished
                obtain ⟨rfl, _⟩ := finished
                obtain ⟨rfl, _⟩ := flagIs rfl
                exact ⟨fun _ => rfl, field_effect_on_object (fun _ _ => probe_object shape)
                  (fun _ _ => probe_object shape) effect⟩
              · rename_i updatedFields
                obtain ⟨after, fieldsAre, _, effect⟩ :=
                  ih _ _ _ _ fieldsReturned fields (Term.mapEntries changes) updatedFields
                    Term.true rfl rfl distinct rfl
                subst updatedFields
                obtain ⟨orderAfter, _, finished⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp finished
                simp [deleted] at finished
                obtain ⟨rfl, _⟩ := finished
                refine ⟨?_, field_effect_on_object (fun _ _ => probe_object shape)
                  (fun key rest => built_probe after orderAfter key rest) effect⟩
                intro unaffected
                cases changes with
                | nil => exact False.elim (rejected (by rfl))
                | cons entry rest =>
                  unfold project at unaffected
                  simp [below, keep] at unaffected
              · simp [deleted] at finished
              · cases finished
            · simp [deleted] at evaluated
  · intro apply applyFields childIH restIH fields plan changed result evaluated
    intro before edits updated flag fieldsIs planIs distinct returned
    subst fields plan result
    cases edits with
    | nil =>
      simp [pairs, deleted] at evaluated
      obtain ⟨rfl, rfl⟩ := evaluated
      refine ⟨before, rfl, fun h => ⟨rfl, h⟩, ?_⟩
      intro key rest
      simp [project_empty, keep, remove]
    | cons entry tail =>
      rcases entry with ⟨key, plan⟩
      have tailDistinct := (List.pairwise_cons.mp distinct).2
      have old := map_get before key nothing
      change Elixir.Map.«get/2» (.map before) key = _ at old
      simp only [pairs, List.map_cons, Term.list, old] at evaluated
      by_cases isRemoval : plan = remove
      · subst plan
        have evaluated : applyFields (.map (without before key)) (pairs tail) Term.true =
            .ok (deleted updated flag) := by simpa [remove, «=:=/2», Erlang.maps.«remove/2»,
              without, Term.true, pairs] using evaluated
        obtain ⟨after, rfl, flagIs, effect⟩ :=
          restIH _ _ _ _ evaluated _ _ _ _ rfl rfl tailDistinct rfl
        refine ⟨after, rfl, ?_, fields_step distinct effect ?_ ?_⟩
        · intro falseFlag
          have impossible := (flagIs falseFlag).2
          simp [Term.false] at impossible
        · intro other separate
          simp [lookup_without, separate]
        · intro other path same
          rw [lookup_without, ite_eq_left same]
          have removed : project (.atom "remove") path = remove := by unfold project; rfl
          simp only [removed, remove, keep, probeBinding]
          simp
      · have neq : «=:=/2» plan remove = .ok Term.false := by
          have different : ¬ Same plan remove := by
            intro same
            exact isRemoval ((Term.compareExact_eq_atom plan "remove").mp same)
          simp only [«=:=/2», Term.equalExact_eq_decide, different, decide_false, Bool.false_eq_true,
            ite_false]
        simp only [← show remove = .atom "remove" from rfl, neq, Term.false, Lynx.Except.ok_bind] at evaluated
        split at evaluated
        · rename_i impossible
          simp at impossible
        · obtain ⟨after, rfl, flagIs, effect⟩ :=
            restIH _ _ _ _ evaluated _ _ _ _ rfl rfl tailDistinct rfl
          refine ⟨after, rfl, flagIs, fields_step distinct effect (fun _ _ => rfl) ?_⟩
          rename_i absent
          intro other path same
          refine ⟨fun _ => rfl, fun removed => ?_⟩
          have nonempty : path ≠ .nil := by
            intro empty
            subst path
            exact project_nonempty isRemoval removed
          rw [lookup_same before same]
          exact kept_null_binding absent nonempty
        · rename_i excludesNil
          obtain ⟨childResult, childEvaluated, restEvaluated⟩ :=
            (Lynx.Except.bind_eq_ok _ _ _).mp evaluated
          split at restEvaluated
          · rename_i updatedChild childFlag
            have changedChild := childIH _ _ _ childEvaluated updatedChild childFlag rfl
            simp only [Erlang.maps.«put/3», Lynx.Except.ok_bind] at restEvaluated
            obtain ⟨after, rfl, flagIs, effect⟩ :=
              restIH _ _ _ _ restEvaluated _ _ _ _ rfl rfl tailDistinct rfl
            refine ⟨after, rfl, ?_, fields_step distinct effect ?_ ?_⟩
            · intro falseFlag
              have impossible := (flagIs falseFlag).2
              simp [Term.false] at impossible
            · intro other separate
              simp [lookup_cons, separate]
            · intro other path same
              rw [lookup_cons, ite_eq_left same, lookup_same before same]
              cases found : lookup before key with
              | none => exact False.elim (excludesNil (by simp [found, nothing]))
              | some value =>
                have beforeIs : (lookup before key).getD nothing = value := by simp [found]
                rw [beforeIs] at changedChild
                cases path with
                | nil =>
                  refine ⟨fun same => ?_, fun removed => (project_nonempty isRemoval removed).elim⟩
                  rw [changedChild.1 same]
                | cons k tail => exact changedChild.2 k tail
                | _ =>
                  simp only [probeBinding]
                  unfold «probe/2»
                  exact ⟨fun _ => rfl, fun _ => rfl⟩
          · simp [deleted] at restEvaluated
          · cases restEvaluated
        · simp at evaluated

end Elixir.BeamJQ.ObjectDeletionLawsTest
