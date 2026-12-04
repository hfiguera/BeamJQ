module

public import FiniteSource
public import Elixir.BeamJQ.CoreEvaluatorLawsTest
public import Elixir.BeamJQ.Resolver

@[expose] public section

namespace Elixir.BeamJQ.CoreEvaluatorLawsTest

open Lynx (Term)

theorem lowers_select_law (predicate : Term) :
    «lowers_select:ensures/1» predicate = .ok Term.true := by
  simp [«lowers_select:ensures/1», Elixir.BeamJQ.Resolver.«select_filter/1», Erlang.erlang.«=:=/2»]

def selected (original : Term) : Trace → Trace
  | .done => .done
  | .yield value following =>
    if jqTruthy value then .yield original (selected original following) else selected original following
  | .read accept eof => .read (fun value => selected original (accept value)) (selected original eof)

private theorem selection_binds (trace : Trace) (original : Term) :
    trace.bind (fun value => if jqTruthy value then .yield original .done else .done) =
      selected original trace := by
  induction trace with
  | done => rfl
  | yield value following ih =>
    cases truthy : jqTruthy value <;> simp [Trace.bind, Trace.append, selected, truthy, ih]
  | read accept eof acceptIH eofIH => simp [Trace.bind, selected, acceptIH, eofIH]

def loweredSelect (predicate : StreamFilter) : StreamFilter :=
  .conditional predicate .identity .empty

theorem resolver_select_semantics (predicate : StreamFilter) (original : Term) :
    Elixir.BeamJQ.Resolver.«select_filter/1» predicate.encode = .ok (loweredSelect predicate).encode ∧
    meaning (loweredSelect predicate) original = selected original (meaning predicate original) :=
  ⟨rfl, selection_binds (meaning predicate original) original⟩

-- Selection keeps each input request at its position in the predicate trace,
-- so it consumes the same source prefix and emits one original per match.
theorem selected_observes_truthy_outputs (trace : Trace) (original : Term) (source : List Term) :
    (selected original trace).consume source =
      let (outputs, unread) := trace.consume source
      ((outputs.filter jqTruthy).map (fun _ => original), unread) := by
  induction trace generalizing source with
  | done => rfl
  | yield value following ih =>
    cases truthy : jqTruthy value <;>
      simp [selected, Trace.consume, truthy, ih]
  | read accept eof acceptIH eofIH =>
    cases source with
    | nil => exact eofIH []
    | cons value rest => exact acceptIH value rest

private theorem yields_unchanged (trace : Trace) :
    trace.bind (pipelineTrace []) = trace := by
  induction trace with
  | done => rfl
  | yield value following ih =>
    change Trace.yield value (following.bind (pipelineTrace [])) = Trace.yield value following
    rw [ih]
  | read accept eof acceptIH eofIH => simp [Trace.bind, acceptIH, eofIH]

theorem finite_select_correct (predicate : StreamFilter) (original : Term) (source : List Term) (context : Term) :
    let filled := supply source.length predicate
    let config : Configuration := ⟨[⟨loweredSelect filled, original, [], context⟩], source⟩
    execute config =
      let (outputs, unread) := (meaning filled original).consume source
      ((outputs.filter jqTruthy).map (fun _ => original), unread) := by
  have complete := (finite_filter_correct (loweredSelect predicate) original source context).2.2
  change execute ⟨[⟨loweredSelect (supply source.length predicate), original, [], context⟩], source⟩ =
    ((meaning (loweredSelect (supply source.length predicate)) original).bind (pipelineTrace [])).consume source at complete
  rw [yields_unchanged, (resolver_select_semantics _ _).2, selected_observes_truthy_outputs] at complete
  exact complete

end Elixir.BeamJQ.CoreEvaluatorLawsTest
