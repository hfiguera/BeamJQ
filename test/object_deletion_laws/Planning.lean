module

public import Observation

@[expose] public section

namespace Elixir.BeamJQ.ObjectDeletionLawsTest

open Lynx (Term Exception)
open Erlang.erlang
open Elixir.BeamJQ.ObjectDeletion

private def isPrefix (p q : Term) : Bool :=
  match p, q with
  | .nil, _ => true
  | .cons key rest, .cons other tail =>
    decide (Same key other) && isPrefix rest tail
  | _, _ => false

private def relation (p q : Term) : Term :=
  if isPrefix p q then remove else if isPrefix q p then below else keep

private def combine : Term → Term → Term
  | prior, .atom "keep" => prior
  | .atom "remove", _ => remove
  | _, status => status

private theorem prefix_model (p q : Term) :
    «prefix?/2» p q = .ok (if isPrefix p q then Term.true else Term.false) := by
  cases p with
  | nil => unfold «prefix?/2»; rfl
  | cons key rest =>
    cases q with
    | cons other tail =>
      unfold «prefix?/2»
      by_cases same : Same key other
      · simpa [«=:=/2», Term.equalExact_eq_decide, same, Same, isPrefix] using prefix_model rest tail
      · simp [«=:=/2», Term.equalExact_eq_decide, same, Same, isPrefix, Term.false]
    | _ => unfold «prefix?/2»; rfl
  | _ => unfold «prefix?/2»; rfl
termination_by sizeOf p

private theorem relation_model (p q : Term) :
    «path_relation/2» p q = .ok (relation p q) := by
  unfold «path_relation/2»
  rw [prefix_model p q, prefix_model q p]
  cases first : isPrefix p q <;> cases second : isPrefix q p <;>
    simp [relation, first, second, Term.true, Term.false, remove, keep, below]

private theorem combine_model (old status : Term) :
    «combine_relation/2» old status = .ok (combine old status) := by
  unfold «combine_relation/2» combine
  split <;> split <;> first | rfl | contradiction | simp_all [remove]

private theorem combine_keep (old : Term) : combine old keep = old := by
  unfold combine keep
  rfl

private theorem combine_removed (old : Term) : combine old remove = remove := by
  unfold combine remove
  split <;> first | rfl | contradiction | simp_all

private theorem removed_combines (status : Term) : combine remove status = remove := by
  unfold combine remove
  split <;> first | rfl | contradiction | simp_all

private theorem removed_project (path : Term) : project remove path = remove := by
  unfold project remove
  rfl

private theorem relation_cons {key other rest tail : Term} (same : Same other key) :
    relation (.cons key rest) (.cons other tail) = relation rest tail := by
  simp [relation, isPrefix, Same, same, same_sym.mp same]

private theorem relation_separate {key other rest tail : Term} (different : ¬ Same other key) :
    relation (.cons key rest) (.cons other tail) = keep := by
  have opposite : ¬ Same key other := fun same => different (same_sym.mp same)
  simp [relation, isPrefix, Same, different, opposite]

private theorem insert_effect (prior path updated query : Term)
    (inserted : «insert/2» prior path = .ok (okTerm updated)) :
    project updated query = combine (project prior query) (relation path query) := by
  unfold «insert/2» at inserted
  split at inserted
  · have shape : updated = remove := by simpa [okTerm, remove] using inserted.symm
    subst updated
    rw [removed_project]
    exact (combine_removed _).symm
  · rename_i bytes aligned rest
    have recursive := insert_effect remove rest updated query inserted
    change project updated query = combine (project remove query) _
    simpa only [removed_project, removed_combines] using recursive
  · rename_i entries bytes aligned rest
    let key := Term.bitstring bytes 0 aligned
    change (Elixir.Map.«get/3» (.map entries) key (.map []) >>= _) = _ at inserted
    rw [map_get] at inserted
    simp only [Lynx.Except.ok_bind] at inserted
    obtain ⟨result, childInserted, returned⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp inserted
    split at returned
    · rename_i child
      have shape : updated = .map ((key, child) :: entries) := by
        simpa [okTerm, Erlang.maps.«put/3»] using returned.symm
      subst updated
      cases query with
      | cons observed tail =>
        rw [project_map_cons, project_map_cons, lookup_cons]
        by_cases same : Same observed key
        · rw [ite_eq_left same]
          simp only [Option.map_some, Option.getD_some]
          change project child tail = combine _ (relation (.cons key rest) (.cons observed tail))
          rw [relation_cons same]
          have induced := insert_effect ((lookup entries key).getD (.map [])) rest child tail childInserted
          cases found : lookup entries key <;>
            have observedIs := lookup_same entries same <;>
            simp only [found] at observedIs induced <;>
            rw [observedIs] <;>
            simpa [project_empty] using induced
        · rw [ite_eq_right same]
          change _ = combine _ (relation (.cons key rest) (.cons observed tail))
          rw [relation_separate same, combine_keep]
      | nil =>
        unfold project
        simp [relation, isPrefix, combine, below, keep]
        cases entries <;> rfl
      | _ =>
        unfold project
        simp [relation, isPrefix, combine, keep]
    · simp [okTerm] at returned
    · cases returned
  · simp [okTerm] at inserted
termination_by sizeOf path

private theorem path_items_agree (path : Term) :
    Elixir.BeamJQ.ObjectDeletion.«path_items/1» path = «path_items/1» path := by
  unfold Elixir.BeamJQ.ObjectDeletion.«path_items/1» «path_items/1»
  rfl

theorem prepare_projects (paths prior maxDepth plan query : Term)
    (prepared : «prepare/3» paths prior maxDepth = .ok (okTerm plan)) :
    «relation/3» paths query (project prior query) = .ok (project plan query) := by
  cases paths with
  | nil =>
    have identity : plan = prior := by simpa [«prepare/3», okTerm] using prepared.symm
    subst plan
    unfold «relation/3»
    rfl
  | cons head tail =>
    unfold «prepare/3» at prepared
    obtain ⟨path, unwrapped, prepared⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp prepared
    simp only [Lynx.Except.guard_wf] at prepared
    split at prepared
    · cases prepared
    · split at prepared
      · obtain ⟨result, inserted, prepared⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp prepared
        split at prepared
        · rename_i next
          have nextStatus := insert_effect prior path next query inserted
          unfold «relation/3»
          rw [← path_items_agree, unwrapped]
          simp only [Lynx.Except.ok_bind, relation_model, combine_model, ← nextStatus]
          exact prepare_projects tail next maxDepth plan query prepared
        · simp [okTerm] at prepared
        · cases prepared
      · simp [okTerm] at prepared
  | _ => unfold «prepare/3» at prepared; simp [okTerm] at prepared
termination_by sizeOf paths

theorem prepared_status {paths plan query : Term}
    (prepared : «prepare/2» paths (.integer 10000) = .ok (okTerm plan)) :
    «relation/2» paths query = .ok (project plan query) := by
  have status := prepare_projects paths (.map []) (.integer 10000) plan query prepared
  simpa [«relation/2», project_empty, keep] using status

end Elixir.BeamJQ.ObjectDeletionLawsTest
