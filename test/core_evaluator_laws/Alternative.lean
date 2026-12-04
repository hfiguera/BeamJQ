module

public import Truth
public import Elixir.BeamJQ.CoreEvaluatorLawsTest
public import Erlang.lists

@[expose] public section

namespace Elixir.BeamJQ.CoreEvaluatorLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Evaluator.Core
open Erlang.erlang
open Erlang.lists

def fallbackFrame (id right current pipeline context : Term) : Term :=
  .tuple #[id, .atom "alternative_fallback", right, current, pipeline, context]

theorem schedules_fallback (id right current pipeline pending context : Term) :
    «schedule_alternative/6» id right current pipeline pending context =
      .ok (.tuple #[.cons (.tuple #[.atom "alternative_result", id]) pipeline,
        .cons (fallbackFrame id right current pipeline context) pending]) := rfl

theorem falsey_alternative (value id pending : Term) (falsey : jqTruthy value = false) :
    «alternative_output/3» value id pending = .ok (.atom "advance") := by
  unfold «alternative_output/3»
  simp [core_truthiness, truthValue, falsey, Term.false, Term.isMember]

theorem truthy_alternative (value id pending : Term) (truthy : jqTruthy value = true) :
    «alternative_output/3» value id pending =
      (do
        let rest ← «keydelete/3» id (.integer 1) pending
        pure (.tuple #[.atom "emit", value, rest])) := by
  unfold «alternative_output/3» Elixir.List.«keydelete/3»
  simp [core_truthiness, truthValue, truthy, Term.true, Term.isMember, «+/2_integers»]

theorem schedules_alternative_law (id right current pipeline pending context : Term) :
    «schedules_alternative:ensures/6» id right current pipeline pending context = .ok Term.true := by
  unfold «schedules_alternative:ensures/6»
  rw [schedules_fallback, Lynx.Except.ok_bind]
  simp [fallbackFrame, «=:=/2»]

private theorem as_first_key (id pending : Term) :
    «keydelete/3» id (.integer 1) pending = «keydelete3/3» id (.integer 1) pending := by
  simp [«keydelete/3», «>/2_integers», «and/2», Term.true]

private theorem deletion_keeps_prefix (id following result : Term) (earlier : List Term)
    (other : ∀ frame ∈ earlier, ∃ key, «element/2» (.integer 1) frame = .ok key ∧
      «==/2» key id = .ok Term.false)
    (finished : «keydelete3/3» id (.integer 1) following = .ok result) :
    «keydelete3/3» id (.integer 1) (earlier.foldr Term.cons following) =
      .ok (earlier.foldr Term.cons result) := by
  induction earlier with
  | nil => exact finished
  | cons frame rest ih =>
    obtain ⟨key, fetched, different⟩ := other frame List.mem_cons_self
    have tail := ih (fun entry member => other entry (List.mem_cons_of_mem _ member))
    unfold «keydelete3/3»
    simp [fetched, different, tail, Term.false]

theorem truthy_cancels_fallback (value id right current pipeline context pending : Term) (earlier : List Term)
    (truthy : jqTruthy value = true)
    (other : ∀ frame ∈ earlier, ∃ key, «element/2» (.integer 1) frame = .ok key ∧
      «==/2» key id = .ok Term.false) :
    «alternative_output/3» value id (earlier.foldr Term.cons (.cons (fallbackFrame id right current pipeline context) pending)) =
      .ok (.tuple #[.atom "emit", value, earlier.foldr Term.cons pending]) := by
  rw [truthy_alternative _ _ _ truthy, as_first_key,
    deletion_keeps_prefix id _ pending earlier other, Lynx.Except.ok_bind]
  · rfl
  · simp [«keydelete3/3», fallbackFrame, «element/2», «==/2», Term.true]

theorem truthy_preserves_queue_without_own_fallback (value id : Term) (pending : List Term)
    (truthy : jqTruthy value = true)
    (other : ∀ frame ∈ pending, ∃ key, «element/2» (.integer 1) frame = .ok key ∧
      «==/2» key id = .ok Term.false) :
    «alternative_output/3» value id (pending.foldr Term.cons .nil) =
      .ok (.tuple #[.atom "emit", value, pending.foldr Term.cons .nil]) := by
  rw [truthy_alternative _ _ _ truthy, as_first_key,
    deletion_keeps_prefix id .nil .nil pending other, Lynx.Except.ok_bind]
  · rfl
  · unfold «keydelete3/3»
    rfl

def independent (id : Term) (pending : List Term) : Prop :=
  ∀ frame ∈ pending, ∃ key, «element/2» (.integer 1) frame = .ok key ∧
    «==/2» key id = .ok Term.false

-- Replay the production acceptance step on the finitely many values that
-- reach the left-hand continuation before normal completion.
def acceptLeft (id : Term) (values : List Term) (pending : Term) : Except Lynx.Exception (List Term × Term) :=
  match values with
  | [] => .ok ([], pending)
  | value :: rest => do
    let action ← «alternative_output/3» value id pending
    match action with
    | .atom "advance" => acceptLeft id rest pending
    | .tuple ⟨[.atom "emit", emitted, following]⟩ => do
      let (outputs, remaining) ← acceptLeft id rest following
      pure (emitted :: outputs, remaining)
    | _ => .error (.error (.atom "unexpected_alternative_action"))

theorem accepts_without_fallback (id : Term) (values pending : List Term)
    (independentJobs : independent id pending) :
    acceptLeft id values (pending.foldr Term.cons .nil) =
      .ok (values.filter jqTruthy, pending.foldr Term.cons .nil) := by
  induction values with
  | nil => rfl
  | cons value rest ih =>
    unfold acceptLeft
    cases isTruthy : jqTruthy value with
    | false =>
      rw [falsey_alternative _ _ _ isTruthy, Lynx.Except.ok_bind]
      simpa [isTruthy] using ih
    | true =>
      rw [truthy_preserves_queue_without_own_fallback value id pending isTruthy independentJobs,
        Lynx.Except.ok_bind]
      change (acceptLeft id rest (pending.foldr Term.cons .nil) >>= _) = _
      rw [ih]
      simp [isTruthy]

theorem accepts_left_in_order (id right current pipeline context : Term) (values earlier later : List Term)
    (beforeIndependent : independent id earlier) (afterIndependent : independent id later) :
    let saved := earlier.foldr Term.cons (.cons (fallbackFrame id right current pipeline context)
      (later.foldr Term.cons .nil))
    let without := (earlier ++ later).foldr Term.cons .nil
    acceptLeft id values saved =
      .ok (values.filter jqTruthy, if (values.filter jqTruthy).isEmpty then saved else without) := by
  have together : independent id (earlier ++ later) := List.forall_mem_append.mpr ⟨beforeIndependent,
    afterIndependent⟩
  let saved := earlier.foldr Term.cons (.cons (fallbackFrame id right current pipeline context)
    (later.foldr Term.cons .nil))
  let without := (earlier ++ later).foldr Term.cons .nil
  change acceptLeft id values saved =
    .ok (values.filter jqTruthy, if (values.filter jqTruthy).isEmpty then saved else without)
  induction values with
  | nil => rfl
  | cons value rest ih =>
    unfold acceptLeft
    cases isTruthy : jqTruthy value with
    | false =>
      rw [falsey_alternative _ _ _ isTruthy, Lynx.Except.ok_bind]
      simpa [isTruthy] using ih
    | true =>
      have accepted : «alternative_output/3» value id saved =
          .ok (.tuple #[.atom "emit", value, without]) := by
        dsimp [saved, without]
        rw [List.foldr_append]
        exact truthy_cancels_fallback value id right current pipeline context _
          earlier isTruthy beforeIndependent
      rw [accepted, Lynx.Except.ok_bind]
      change (acceptLeft id rest without >>= _) = _
      rw [accepts_without_fallback id rest (earlier ++ later) together]
      simp [isTruthy, without]

theorem skips_false_alternative_law (id pending : Term) :
    «skips_false_alternative:ensures/2» id pending = .ok Term.true := by
  unfold «skips_false_alternative:ensures/2»
  rw [falsey_alternative _ _ _ rfl, Lynx.Except.ok_bind]
  simp [«=:=/2»]

theorem cancels_only_own_fallback_law (id pending : Term) :
    «cancels_only_own_fallback:ensures/2» id pending = .ok Term.true := by
  unfold «cancels_only_own_fallback:ensures/2»
  rw [truthy_alternative _ _ _ rfl, as_first_key]
  simp [«keydelete3/3», «element/2», «==/2», «=:=/2», Term.true]

end Elixir.BeamJQ.CoreEvaluatorLawsTest
