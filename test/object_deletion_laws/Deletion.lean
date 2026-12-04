module

public import MixedFrame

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

private theorem fields_frame_step {before middle after rest : Entries} {key plan : Term}
    (distinct : Distinct ((key, plan) :: rest))
    (remaining : FieldsFrame middle after rest)
    (separate : ∀ other, ¬ Same other key → lookup middle other = lookup before other)
    (atKey : ∀ other, Same other key → BindingFrame (lookup before other) (lookup middle other) plan) :
    FieldsFrame before after ((key, plan) :: rest) := by
  intro other
  by_cases same : Same other key
  · rw [lookup_cons, ite_eq_left same]
    have unchanged := (remaining other).1 (not_seen distinct same)
    rw [unchanged]
    exact ⟨by simp, atKey other same⟩
  · rw [lookup_cons, ite_eq_right same]
    simpa only [separate other same] using remaining other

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
  ∀ updated changed, result = deleted updated changed →
    DeleteEffect root updated plan ∧ Frame root updated plan ∧
      ∀ (entries : Entries) (items : List Term), plan = .map entries → ArrayView root items →
        ∃ after, ArrayView updated after ∧ Aligned plan 0 (-(items.length : Int)) items after

def FieldsPost (fields plan changed result : Term) : Prop :=
  ∀ before edits updated flag,
    fields = .map before → plan = pairs edits → Distinct edits → result = deleted updated flag →
    ∃ after : Entries, updated = .map after ∧
      (flag = Term.false → after = before ∧ changed = Term.false) ∧
        FieldEffect before after edits ∧ FieldsFrame before after edits

def ArrayPost (root items plan result : Term) : Prop :=
  ∀ updated changed, (root = taggedPath items ∨ root = items) →
    result = deleted updated changed →
    ∃ before after entries, ArrayView root before ∧ ArrayView updated after ∧
      plan = .map entries ∧ Aligned plan 0 (-(before.length : Int)) before after

def ItemsPost (items plan position fromEnd result : Term) : Prop :=
  ∀ (old : List Term) (start ending : Int) updated changed,
    items = Term.list old → position = .integer start → fromEnd = .integer ending →
    result = deleted updated changed →
    ∃ after, updated = Term.list after ∧
      (changed = Term.false → after = old) ∧ Aligned plan start ending old after

def ItemPost (item edit result : Term) : Prop :=
  ∀ updated changed, result = deleted updated changed →
    (changed = Term.false → updated = item) ∧ (edit = nothing → updated = item) ∧ Frame item updated edit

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

private theorem array_observes_missing {root : Term} {items : List Term}
    (array : ArrayView root items) (key rest : Term) :
    «probe/2» root (.cons key rest) = .ok missing := by
  cases array with
  | tagged => unfold «probe/2» taggedPath; rfl
  | bare => cases items <;> unfold «probe/2» <;> rfl

theorem array_shape {value : Term} {items : List Term} (view : ArrayView value items) :
    value = taggedPath (Term.list items) ∨ value = Term.list items := by
  cases view
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem list_injective {left right : List Term} (same : Term.list left = Term.list right) :
    left = right := by
  simpa using congrArg Term.properList? same

private theorem array_view_unique {value : Term} {left right : List Term}
    (first : ArrayView value left) (second : ArrayView value right) : left = right := by
  rcases array_shape first with a | a <;> rcases array_shape second with b | b
  · apply list_injective
    have same := a.symm.trans b
    simpa [taggedPath] using same
  · have same := a.symm.trans b
    cases right <;> simp [taggedPath, Term.list] at same
  · have same := a.symm.trans b
    cases left <;> simp [taggedPath, Term.list] at same
  · exact list_injective (a.symm.trans b)

private theorem object_is_not_array {value : Term} {fields : Entries} {items : List Term}
    (shape : Term.getMapKeys [.atom "__struct__", .atom "fields"] value =
      [.atom "Elixir.BeamJQ.Object", .map fields]) (array : ArrayView value items) : False := by
  rcases array_shape array with tagged | bare
  · simp [tagged, taggedPath, Term.getMapKeys] at shape
  · cases items <;> simp [bare, Term.list, Term.getMapKeys] at shape

private theorem array_post_lifts {root items plan result updated changed : Term}
    (eligible : root = taggedPath items ∨ root = items)
    (nonempty : plan ≠ .map [])
    (computed : ArrayPost root items plan result)
    (returned : result = deleted updated changed) :
    DeleteEffect root updated plan ∧ Frame root updated plan ∧
      ∀ entries items, plan = .map entries → ArrayView root items →
        ∃ after, ArrayView updated after ∧ Aligned plan 0 (-(items.length : Int)) items after := by
  obtain ⟨before, after, changes, old, new, validPlan, alignment⟩ :=
    computed updated changed eligible returned
  subst plan
  cases changes with
  | nil => contradiction
  | cons head tail =>
    refine ⟨⟨?_, ?_⟩, aligned_array_frame old new alignment, ?_⟩
    · unfold project
      simp [below, keep]
    · intro key rest
      rw [array_observes_missing old, array_observes_missing new]
      exact ⟨fun _ => rfl, fun _ => rfl⟩
    · intro entries items same original
      have shape := array_view_unique old original
      subst items
      exact ⟨after, new, alignment⟩

theorem delete_effect_of_success :
    (∀ root plan result, «delete/2» root plan = .ok result → DeletePost root plan result) ∧
    (∀ root items plan result, «delete_array/3» root items plan = .ok result →
      ArrayPost root items plan result) ∧
    (∀ items plan position fromEnd result, «delete_items/4» items plan position fromEnd = .ok result →
      ItemsPost items plan position fromEnd result) ∧
    (∀ item edit result, «delete_item/2» item edit = .ok result → ItemPost item edit result) ∧
    (∀ fields plan changed result, «delete_fields/3» fields plan changed = .ok result →
      FieldsPost fields plan changed result) := by
  apply «delete/2».mutual_fixpoint_induct
    (motive_1 := fun f => ∀ root plan result, f root plan = .ok result → DeletePost root plan result)
    (motive_5 := fun f => ∀ fields plan changed result, f fields plan changed = .ok result →
      FieldsPost fields plan changed result)
    (motive_2 := fun f => ∀ root items plan result, f root items plan = .ok result →
      ArrayPost root items plan result)
    (motive_3 := fun f => ∀ items plan position fromEnd result, f items plan position fromEnd = .ok result →
      ItemsPost items plan position fromEnd result)
    (motive_4 := fun f => ∀ item edit result, f item edit = .ok result → ItemPost item edit result)
  · exact Lynx.Except.admissible_returns2 DeletePost
  · exact Lynx.Except.admissible_returns3 ArrayPost
  · exact Lynx.Except.admissible_returns4 ItemsPost
  · exact Lynx.Except.admissible_returns2 ItemPost
  · exact Lynx.Except.admissible_returns3 FieldsPost
  · intro applyArray applyFields arrayIH ih root plan result evaluated updated changed returned
    subst result
    dsimp only at evaluated
    split at evaluated
    · simp [deleted] at evaluated
      obtain ⟨rfl, _⟩ := evaluated
      refine ⟨⟨?_, fun key rest => ⟨?_, fun _ => probe_null key rest⟩⟩, frame_removed _ _, ?_⟩
      · unfold project keep
        simp [remove]
      · unfold project keep
        simp [remove]
      · intro entries items impossible
        cases impossible

    · simp only [Lynx.Except.guard_wf] at evaluated
      split at evaluated
      · cases evaluated
      · split at evaluated
        · rename_i accepted
          have empty : plan = .map [] := empty_plan_guard accepted
          simp [deleted] at evaluated
          obtain ⟨rfl, _⟩ := evaluated
          subst plan
          refine ⟨⟨fun _ => rfl, fun key rest => ?_⟩, frame_empty root, ?_⟩
          · simp [project_empty, keep, remove]
          · intro changedEntries items equality original
            exact ⟨items, original, aligned_empty_plan _ _ _⟩
        · rename_i rejected
          split at evaluated
          · simp [deleted] at evaluated
            obtain ⟨rfl, _⟩ := evaluated
            refine ⟨⟨fun _ => rfl, fun key rest => ⟨fun _ => rfl, fun _ => probe_null key rest⟩⟩,
              frame_null plan, ?_⟩
            intro changes items equality array
            rcases array_shape array with tagged | bare
            · simp [taggedPath] at tagged
            · cases items <;> simp [Term.list] at bare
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
                obtain ⟨after, _, flagIs, effect, fieldFrame⟩ :=
                  ih _ _ _ _ fieldsReturned fields (Term.mapEntries changes) unchangedFields
                    Term.false rfl rfl distinct rfl
                simp [deleted] at finished
                obtain ⟨rfl, _⟩ := finished
                obtain ⟨rfl, _⟩ := flagIs rfl
                have nonempty : changes ≠ [] := by intro empty; subst changes; exact rejected rfl
                cases changes with
                | nil => contradiction
                | cons head tail =>
                  refine ⟨⟨fun _ => rfl, field_effect_on_object (fun _ _ => probe_object shape)
                    (fun _ _ => probe_object shape) effect⟩, updated_object_frame shape shape fieldFrame, ?_⟩
                  intro entries items same array
                  exact (object_is_not_array shape array).elim
              · rename_i updatedFields
                obtain ⟨after, fieldsAre, _, effect, fieldFrame⟩ :=
                  ih _ _ _ _ fieldsReturned fields (Term.mapEntries changes) updatedFields
                    Term.true rfl rfl distinct rfl
                subst updatedFields
                obtain ⟨orderAfter, _, finished⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp finished
                simp [deleted] at finished
                obtain ⟨rfl, _⟩ := finished
                have nonempty : changes ≠ [] := by intro empty; subst changes; exact rejected rfl
                cases changes with
                | nil => contradiction
                | cons head tail =>
                  have newShape : Term.getMapKeys [.atom "__struct__", .atom "fields"]
                      (objectTerm after orderAfter) = [.atom "Elixir.BeamJQ.Object", .map after] := by
                    simp [objectTerm, Term.getMapKeys]
                  refine ⟨⟨?_, field_effect_on_object (fun _ _ => probe_object shape)
                    (fun key rest => built_probe after orderAfter key rest) effect⟩,
                    updated_object_frame shape newShape fieldFrame, ?_⟩
                  · intro unaffected
                    unfold project at unaffected
                    simp [below, keep] at unaffected
                  · intro entries items same array
                    exact (object_is_not_array shape array).elim
              · simp [deleted] at finished
              · cases finished
            · have nonempty : plan ≠ .map [] := by intro empty; subst plan; exact rejected rfl
              split at evaluated
              · rename_i values
                exact array_post_lifts (Or.inl rfl) nonempty (arrayIH _ _ _ _ evaluated) rfl
              · try simp only [Lynx.Except.guard_wf] at evaluated
                split at evaluated
                · cases evaluated
                · split at evaluated
                  · exact array_post_lifts (Or.inr rfl) nonempty (arrayIH _ _ _ _ evaluated) rfl
                  · simp [deleted] at evaluated
  · intro applyItems ih root items plan result evaluated updated changed shape finished
    subst result
    obtain ⟨changesTerm, enumerated, evaluated⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp evaluated
    obtain ⟨changes, rfl, rfl⟩ := computed_fields enumerated
    obtain ⟨checked, _, evaluated⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp evaluated
    simp only [Lynx.Except.guard_wf] at evaluated
    split at evaluated
    · cases evaluated
    · split at evaluated
      · simp [deleted] at evaluated
      · obtain ⟨size, measured, evaluated⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp evaluated
        obtain ⟨before, rfl, rfl⟩ := length_witness items size measured
        have oldArray : ArrayView root before := by
          rcases shape with rfl | rfl
          · exact .tagged _
          · exact .bare _
        simp only [«-/1», Lynx.Except.ok_bind] at evaluated
        obtain ⟨projected, computed, evaluated⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp evaluated
        unfold «finish_array/3» at evaluated
        split at evaluated
        · rename_i kept
          obtain ⟨after, rfl, _, align⟩ := ih _ _ _ _ _ computed before 0
            (-(before.length : Int)) kept Term.true rfl rfl rfl rfl
          simp [deleted] at evaluated
          obtain ⟨rfl, _⟩ := evaluated
          exact ⟨before, after, changes, oldArray, .tagged _, rfl, align⟩
        · rename_i kept
          obtain ⟨after, rfl, same, align⟩ := ih _ _ _ _ _ computed before 0
            (-(before.length : Int)) kept Term.false rfl rfl rfl rfl
          obtain ⟨removed, _, evaluated⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp evaluated
          dsimp only at evaluated
          simp only [Lynx.Except.guard_wf] at evaluated
          split at evaluated
          · cases evaluated
          · split at evaluated
            · simp [deleted] at evaluated
              obtain ⟨rfl, _⟩ := evaluated
              obtain rfl := same rfl
              exact ⟨_, _, changes, oldArray, oldArray, rfl, align⟩
            · simp [deleted] at evaluated
              obtain ⟨rfl, _⟩ := evaluated
              exact ⟨before, after, changes, oldArray, .tagged _, rfl, align⟩
        · simp [deleted] at evaluated
        · simp [deleted] at evaluated
  · intro applyItems applyItem ih itemIH items plan position fromEnd result evaluated
    intro before start ending updated changed itemsIs positionIs endingIs tupleIs
    subst items position fromEnd result
    cases before with
    | nil =>
      simp [deleted] at evaluated
      obtain ⟨rfl, rfl⟩ := evaluated
      exact ⟨[], rfl, fun _ => rfl, .empty _ _⟩
    | cons item rest =>
      obtain ⟨edit, selected, evaluated⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp evaluated
      split at evaluated
      · simp [deleted] at evaluated
      · simp only [«+/2_integers», Lynx.Except.ok_bind] at evaluated
        obtain ⟨result, tailResult, evaluated⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp evaluated
        split at evaluated
        · rename_i kept flag
          obtain ⟨after, rfl, _, aligned⟩ := ih _ _ _ _ _ tailResult rest (start + 1)
            (ending + 1) kept flag rfl rfl rfl rfl
          simp [deleted] at evaluated
          obtain ⟨rfl, rfl⟩ := evaluated
          exact ⟨after, rfl, by simp [Term.false], .drop selected aligned⟩
        · simp [deleted] at evaluated
        · cases evaluated
      · rename_i notFallback notRemoved
        obtain ⟨result, edited, evaluated⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp evaluated
        split at evaluated
        · rename_i value flag
          obtain ⟨unchangedIfFalse, unchangedIfAbsent, survives⟩ := itemIH _ _ _ edited value flag rfl
          simp only [«+/2_integers», Lynx.Except.ok_bind] at evaluated
          obtain ⟨restResult, tailResult, evaluated⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp evaluated
          unfold «finish_item/3» at evaluated
          split at evaluated
          · rename_i kept tailFlag _
            obtain ⟨after, rfl, _, aligned⟩ := ih _ _ _ _ _ tailResult rest (start + 1)
              (ending + 1) kept tailFlag rfl rfl rfl rfl
            simp [deleted] at evaluated
            obtain ⟨rfl, rfl⟩ := evaluated
            exact ⟨value :: after, rfl, by simp [Term.false],
              .retain selected notRemoved notFallback unchangedIfAbsent survives aligned⟩
          · rename_i kept tailFlag _
            obtain ⟨after, rfl, tailIdentity, aligned⟩ := ih _ _ _ _ _ tailResult rest (start + 1)
              (ending + 1) kept tailFlag rfl rfl rfl rfl
            simp [deleted] at evaluated
            obtain ⟨rfl, rfl⟩ := evaluated
            refine ⟨value :: after, rfl, fun falseFlag => ?_,
              .retain selected notRemoved notFallback unchangedIfAbsent survives aligned⟩
            rw [unchangedIfFalse rfl, tailIdentity falseFlag]
          · simp [deleted] at evaluated
          · cases evaluated
        · simp [deleted] at evaluated
        · cases evaluated
  · intro apply ih item edit result evaluated updated changed returned
    subst result
    dsimp only at evaluated
    split at evaluated
    · simp [deleted] at evaluated
      obtain ⟨rfl, _⟩ := evaluated
      exact ⟨fun _ => rfl, fun _ => rfl, frame_no_edit item⟩
    · simp [deleted] at evaluated
      obtain ⟨rfl, _⟩ := evaluated
      exact ⟨fun _ => rfl, fun _ => rfl, frame_null edit⟩
    · rename_i _ hasEdit
      obtain ⟨result, applied, evaluated⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp evaluated
      split at evaluated
      · rename_i child childFlag
        have frame := (ih _ _ _ applied child childFlag rfl).2.1
        simp [deleted] at evaluated
        obtain ⟨rfl, rfl⟩ := evaluated
        exact ⟨by simp [Term.false], fun eq => (hasEdit eq).elim, frame⟩
      · simp [deleted] at evaluated
      · cases evaluated
  · intro apply applyFields childIH restIH fields plan changed result evaluated
    intro before edits updated flag fieldsIs planIs distinct returned
    subst fields plan result
    cases edits with
    | nil =>
      simp [pairs, deleted] at evaluated
      obtain ⟨rfl, rfl⟩ := evaluated
      refine ⟨before, rfl, fun h => ⟨rfl, h⟩, ?_, ?_⟩
      · intro key rest
        simp [project_empty, keep, remove]
      · intro key
        exact ⟨fun _ => rfl, binding_identity (lookup before key)⟩
    | cons entry tail =>
      rcases entry with ⟨key, plan⟩
      have tailDistinct := (List.pairwise_cons.mp distinct).2
      have old := map_get before key nothing
      change Elixir.Map.«get/2» (.map before) key = _ at old
      simp only [pairs, List.map_cons, Term.list] at evaluated
      split at evaluated
      · rename_i impossible
        cases impossible
      · rename_i bytes valid childPlan remaining aligned
        change (Term.tuple #[key, plan]).cons (pairs tail) = _ at aligned
        simp only [Term.cons.injEq, Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at aligned
        obtain ⟨⟨keyIs, planIs, _⟩, restIs⟩ := aligned
        subst childPlan remaining
        rw [← keyIs] at evaluated
        simp only [old] at evaluated
        by_cases isRemoval : plan = remove
        · subst plan
          have evaluated : applyFields (.map (without before key)) (pairs tail) Term.true =
              .ok (deleted updated flag) := by simpa [remove, «=:=/2», Erlang.maps.«remove/2»,
                without, Term.true, pairs] using evaluated
          obtain ⟨after, rfl, flagIs, effect, fieldFrame⟩ :=
            restIH _ _ _ _ evaluated _ _ _ _ rfl rfl tailDistinct rfl
          refine ⟨after, rfl, ?_, fields_step distinct effect ?_ ?_, ?_⟩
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
          · exact fields_frame_step distinct fieldFrame
              (fun other separate => by simp [lookup_without, separate]) (fun _ _ mismatch => (mismatch rfl).elim)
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
          · rename_i absent
            obtain ⟨after, rfl, flagIs, effect, fieldFrame⟩ :=
              restIH _ _ _ _ evaluated _ _ _ _ rfl rfl tailDistinct rfl
            refine ⟨after, rfl, flagIs, fields_step distinct effect (fun _ _ => rfl) ?_, ?_⟩
            · intro other path same
              refine ⟨fun _ => rfl, fun removed => ?_⟩
              have nonempty : path ≠ .nil := by
                intro empty
                subst path
                exact project_nonempty isRemoval removed
              rw [lookup_same before same]
              exact kept_null_binding absent nonempty
            · refine fields_frame_step distinct fieldFrame (fun _ _ => rfl) ?_
              intro other same
              rw [lookup_same before same]
              exact binding_null _ _ absent
          · rename_i excludesNil
            obtain ⟨childResult, childEvaluated, restEvaluated⟩ :=
              (Lynx.Except.bind_eq_ok _ _ _).mp evaluated
            split at restEvaluated
            · rename_i updatedChild childFlag
              obtain ⟨changedChild, childFrame, _⟩ := childIH _ _ _ childEvaluated updatedChild childFlag rfl
              simp only [Erlang.maps.«put/3», Lynx.Except.ok_bind] at restEvaluated
              obtain ⟨after, rfl, flagIs, effect, fieldFrame⟩ :=
                restIH _ _ _ _ restEvaluated _ _ _ _ rfl rfl tailDistinct rfl
              refine ⟨after, rfl, ?_, fields_step distinct effect ?_ ?_, ?_⟩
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
              · refine fields_frame_step distinct fieldFrame
                  (fun other separate => by simp [lookup_cons, separate]) ?_
                intro other same
                rw [lookup_cons, ite_eq_left same, lookup_same before same]
                intro _
                cases found : lookup before key with
                | none => exact False.elim (excludesNil (by simp [found, nothing]))
                | some value =>
                  have beforeIs : (lookup before key).getD nothing = value := by simp [found]
                  rw [beforeIs] at childFrame
                  exact ⟨updatedChild, rfl, childFrame⟩
            · simp [deleted] at restEvaluated
            · cases restEvaluated
          · simp at evaluated
      · change Except.ok (.atom "fallback") = .ok (deleted updated flag) at evaluated
        simp [deleted] at evaluated

end Elixir.BeamJQ.ObjectDeletionLawsTest
