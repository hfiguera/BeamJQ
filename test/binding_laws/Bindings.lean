module

public import Elixir.BeamJQ.BindingLawsTest
public import StoredBinding

@[expose] public section

namespace Elixir.BeamJQ.BindingLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Evaluator.Bindings
open Erlang.erlang

theorem unrelated_binding_preserved (entries : List (Term × Term)) (slot other value origin saved : Term)
    (different : Term.equalExact (Term.fuel other slot) other slot = false)
    (present : Term.mapLookup entries other = some saved) :
    («store/4» (.map entries) slot value origin >>= («fetch/2» · other)) = .ok saved := by
  rw [stored_binding, Lynx.Except.ok_bind]
  apply fetch_present
  simp [Term.equalExact_eq_decide] at different
  simp [different, present]

theorem reads_bound_value_law (variables slot value origin : Term)
    (required : «reads_bound_value:requires/4» variables slot value origin = .ok Term.true) :
    «reads_bound_value:ensures/4» variables slot value origin = .ok Term.true := by
  unfold «reads_bound_value:requires/4» at required
  cases variables <;> simp [«is_map/1», Term.true, Term.false] at required
  rename_i entries
  unfold «reads_bound_value:ensures/4»
  change ((«store/4» (.map entries) slot value origin >>= («fetch/2» · slot)) >>= _) = _
  rw [reads_bound_value, Lynx.Except.ok_bind]
  simp [binding, «=:=/2»]

private theorem restored_scope_frame (pipeline caller : Term) :
    ∃ scope tail, «restore_scope/2» pipeline caller =
      .ok (.cons (.tuple #[.atom "restore_scope", scope]) tail) := by
  unfold «restore_scope/2»
  split
  · exact ⟨_, _, rfl⟩
  · exact ⟨caller, pipeline, rfl⟩

theorem tail_binding_restores_original_scope_law (pipeline caller nested : Term) :
    «tail_binding_restores_original_scope:ensures/3» pipeline caller nested = .ok Term.true := by
  unfold «tail_binding_restores_original_scope:ensures/3»
  obtain ⟨scope, tail, saved⟩ := restored_scope_frame pipeline caller
  rw [saved, Lynx.Except.ok_bind]
  have nested_saved : «restore_scope/2» (.cons (.tuple #[.atom "restore_scope", scope]) tail) nested =
      .ok (.cons (.tuple #[.atom "restore_scope", scope]) tail) := rfl
  rw [nested_saved]
  simp [«=:=/2»]

theorem binding_body_keeps_current_input_law (slot body current pipeline : Term) :
    «binding_body_keeps_current_input:ensures/4» slot body current pipeline = .ok Term.true := by
  simp [«binding_body_keeps_current_input:ensures/4», «source_continuation/4», «=:=/2»]

end Elixir.BeamJQ.BindingLawsTest
