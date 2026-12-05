module

public import Elixir.BeamJQ.EvaluatorPathLawsTest
public import Elixir.BeamJQ.Evaluator.Navigation

@[expose] public section

namespace Elixir.BeamJQ.EvaluatorPathLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Evaluator.Navigation Erlang.erlang

def pathState (path : Term) : Term := .map [(.atom "path", path)]

def trackedPath (keys expected mode : Term) : Term := .tuple #[keys, expected, mode]

def flattenPathBranch (allowed : Bool) (prepared : Term) : Term :=
  .tuple #[.atom (if allowed then "run" else "invalid_path"), prepared]

theorem flatten_action_checks_prepared_path (state current prepared path : Term) (allowed : Bool)
    (preparation : «prepare_navigation/2» state current = .ok prepared)
    (readPath : Term.getMapKeys [.atom "path"] prepared = [path])
    (validated : «path_intact?/2» path current = .ok (if allowed then Term.true else Term.false)) :
    «flatten_action/2» state current = .ok (flattenPathBranch allowed prepared) := by
  unfold «flatten_action/2»
  rw [preparation, Lynx.Except.ok_bind]
  simp only [readPath, validated]
  cases allowed <;> rfl

-- Lynx retains overwritten map entries behind the visible binding.
private def clearedBindingState (saved : Term) : Term :=
  .map [(.atom "path", .atom "nil"), (.atom "path", saved)]

private theorem prepare_stale_binding_path (keys expected identifier current : Term)
    (different : «=/=/2» expected current = .ok Term.true) :
    «prepare_navigation/2» (pathState (trackedPath keys expected (.tuple #[.atom "binding", identifier])))
      current = .ok (clearedBindingState (trackedPath keys expected (.tuple #[.atom "binding", identifier]))) := by
  let saved := Term.tuple #[keys, expected, Term.tuple #[.atom "binding", identifier]]
  let state := Term.map [(.atom "path", saved)]
  have path : Term.getMapKeys [.atom "path"] state = [saved] := rfl
  change «prepare_navigation/2» state current = _
  have map : «is_map/1» state = .ok Term.true := rfl
  simp only [«prepare_navigation/2», path, saved, different, map,
    Lynx.Except.guard_ok, Lynx.Except.pure_eq_ok, Term.true]
  rfl

theorem mismatched_binding_drops_the_path_law (keys expected identifier current : Term)
    (required : «mismatched_binding_drops_the_path:requires/4» keys expected identifier current = .ok Term.true) :
    «mismatched_binding_drops_the_path:ensures/4» keys expected identifier current = .ok Term.true := by
  unfold «mismatched_binding_drops_the_path:requires/4» at required
  have prepared := prepare_stale_binding_path keys expected identifier current required
  unfold «mismatched_binding_drops_the_path:ensures/4»
  simp only [Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind]
  change («prepare_navigation/2» (pathState (trackedPath keys expected (.tuple #[.atom "binding", identifier])))
    current >>= fun result => «=:=/2» result (pathState (.atom "nil"))) = _
  rw [prepared, Lynx.Except.ok_bind]
  rfl

theorem flatten_runs_with_untracked_navigation_law (current : Term) :
    «flatten_runs_with_untracked_navigation:ensures/1» current = .ok Term.true := by
  unfold «flatten_runs_with_untracked_navigation:ensures/1»
  change («flatten_action/2» (pathState (.atom "nil")) current >>= _) = _
  rw [flatten_action_checks_prepared_path _ _ _ _ true rfl rfl rfl, Lynx.Except.ok_bind]
  exact «=:=/2_self» _

private theorem prepare_matching_path (keys current mode : Term) :
    «prepare_navigation/2» (pathState (trackedPath keys current mode)) current =
      .ok (pathState (trackedPath keys current mode)) := by
  let saved := Term.tuple #[keys, current, mode]
  let state := Term.map [(.atom "path", saved)]
  have path : Term.getMapKeys [.atom "path"] state = [saved] := rfl
  change «prepare_navigation/2» state current = .ok state
  simp only [«prepare_navigation/2», path, saved]
  split
  · rename_i _ expected _ matched
    have entries := congrArg Array.toList (Term.tuple.inj (List.cons.inj matched).1)
    have same := (List.cons.inj (List.cons.inj entries).2).1
    subst expected
    simp [«=/=/2», Term.false, Lynx.Except.pure_eq_ok]
  · rfl

theorem flatten_keeps_a_matching_path_law (keys current mode : Term) :
    «flatten_keeps_a_matching_path:ensures/3» keys current mode = .ok Term.true := by
  have valid : «path_intact?/2» (trackedPath keys current mode) current = .ok Term.true :=
    «=:=/2_self» current
  unfold «flatten_keeps_a_matching_path:ensures/3»
  simp only [Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind]
  change («flatten_action/2» (pathState (trackedPath keys current mode)) current >>= _) = _
  rw [flatten_action_checks_prepared_path _ _ _ _ true (prepare_matching_path keys current mode) rfl valid,
    Lynx.Except.ok_bind]
  exact «=:=/2_self» _

theorem flatten_runs_after_clearing_a_stale_binding_law (keys expected identifier current : Term)
    (required : «flatten_runs_after_clearing_a_stale_binding:requires/4» keys expected identifier current = .ok Term.true) :
    «flatten_runs_after_clearing_a_stale_binding:ensures/4» keys expected identifier current = .ok Term.true := by
  unfold «flatten_runs_after_clearing_a_stale_binding:requires/4» at required
  have prepared := prepare_stale_binding_path keys expected identifier current required
  unfold «flatten_runs_after_clearing_a_stale_binding:ensures/4»
  simp only [Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind]
  change («flatten_action/2» (pathState (trackedPath keys expected (.tuple #[.atom "binding", identifier])))
    current >>= _) = _
  rw [flatten_action_checks_prepared_path _ _ _ _ true prepared rfl rfl, Lynx.Except.ok_bind]
  rfl

theorem flatten_rejects_a_mismatched_strict_path_law (keys expected identifier current : Term)
    (required : «flatten_rejects_a_mismatched_strict_path:requires/4» keys expected identifier current = .ok Term.true) :
    «flatten_rejects_a_mismatched_strict_path:ensures/4» keys expected identifier current = .ok Term.true := by
  unfold «flatten_rejects_a_mismatched_strict_path:requires/4» at required
  let path := trackedPath keys expected (.tuple #[.atom "strict", identifier])
  have bad : «path_intact?/2» path current = .ok Term.false := by
    change «=:=/2» expected current = .ok Term.false
    simpa [«=:=/2», «=/=/2», Term.true, Term.false] using required
  have unchanged : «prepare_navigation/2» (pathState path) current = .ok (pathState path) := by
    unfold «prepare_navigation/2»
    rfl
  unfold «flatten_rejects_a_mismatched_strict_path:ensures/4»
  simp only [Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind]
  change («flatten_action/2» (pathState path) current >>= _) = _
  rw [flatten_action_checks_prepared_path _ _ _ _ false unchanged rfl bad, Lynx.Except.ok_bind]
  exact «=:=/2_self» _

end Elixir.BeamJQ.EvaluatorPathLawsTest
