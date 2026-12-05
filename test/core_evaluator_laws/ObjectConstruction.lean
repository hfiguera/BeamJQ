module

public import Map

@[expose] public section

namespace Elixir.BeamJQ.CoreEvaluatorLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Evaluator.Core
open Erlang.erlang

theorem object_constructor_frame_law (key filter object members original pipeline : Term)
    (required :
      «object_constructor_preserves_original:requires/6» key filter object members original pipeline =
        .ok Term.true) :
    «object_constructor_preserves_original:ensures/6» key filter object members original pipeline =
      .ok Term.true := by
  unfold «object_constructor_preserves_original:requires/6» at required
  have different : filter ≠ .atom "shorthand" := by
    simpa [«=/=/2», Term.false, Term.true] using required
  have computed : «=:=/2» filter (.atom "shorthand") = .ok Term.false := by
    simp [«=:=/2», different]
  unfold «object_constructor_preserves_original:ensures/6» «object_key_frame/4» «object_value_step/6»
  simp only [computed]
  simp [«=:=/2», Term.true, Term.false]

theorem object_shorthand_frame_law (key object members original pipeline : Term) :
    «object_shorthand_reads_computed_key:ensures/5» key object members original pipeline =
      .ok Term.true := by
  simp [«object_shorthand_reads_computed_key:ensures/5», «object_value_step/6», «=:=/2», Term.true]

-- For each yielded key or value, finish its continuation with the current
-- source before resuming backtracking. Only a read changes the source.
def visitConstructor (next : Term → List Term → List Term × List Term) :
    Trace → List Term → List Term × List Term
  | .done, source => ([], source)
  | .yield value rest, source =>
    let (outputs, remaining) := next value source
    let (later, unread) := visitConstructor next rest remaining
    (outputs ++ later, unread)
  | .read _ onEOF, [] => visitConstructor next onEOF []
  | .read onValue _, value :: remaining => visitConstructor next (onValue value) remaining

theorem constructor_threads_source (trace : Trace) (next : Term → Trace) (source : List Term) :
    (trace.bind next).consume source =
      visitConstructor (fun value input => (next value).consume input) trace source := by
  induction trace generalizing source with
  | done => rfl
  | yield value rest ih =>
    rw [Trace.bind, append_threads_source, visitConstructor]
    simp [ih]
  | read onValue onEOF ihValue ihEOF =>
    cases source with
    | nil => exact ihEOF []
    | cons value rest => exact ihValue value rest

structure ConstructorMember where
  keys : Term → Trace
  values : Term → Term → Trace

def constructorTrace (write : Term → Term → Term → Term) (original : Term) :
    List ConstructorMember → Term → Trace
  | [], object => .yield object .done
  | member :: rest, object =>
    (member.keys original).bind fun key =>
      (member.values original key).bind fun value => constructorTrace write original rest (write object key value)

def constructorResults (write : Term → Term → Term → Term) (original : Term) :
    List ConstructorMember → Term → List Term → List Term × List Term
  | [], object, source => ([object], source)
  | member :: rest, object, source =>
    visitConstructor (fun key =>
      visitConstructor (fun value => constructorResults write original rest (write object key value))
        (member.values original key)) (member.keys original) source

theorem constructor_ordered_outputs (members : List ConstructorMember)
    (write : Term → Term → Term → Term) (original object : Term) (source : List Term) :
    (constructorTrace write original members object).consume source =
      constructorResults write original members object source := by
  induction members generalizing object source with
  | nil => rfl
  | cons member rest ih =>
    simp only [constructorTrace, constructorResults, constructor_threads_source, ih]

theorem visit_results (values : List Term) (source : List Term) (outputs : Term → List Term) :
    visitConstructor (fun value input => (outputs value, input)) (elementTrace values) source =
      (values.flatMap outputs, source) := by
  induction values with
  | nil => rfl
  | cons value rest ih => simp [elementTrace, visitConstructor, ih]

theorem constructor_cross_product (keys : List Term) (values : Term → List Term)
    (write : Term → Term → Term → Term) (original object : Term) (source : List Term) :
    (constructorTrace write original
      [⟨fun _ => elementTrace keys, fun _ key => elementTrace (values key)⟩] object).consume source =
      (keys.flatMap (fun key => (values key).map (write object key)), source) := by
  rw [constructor_ordered_outputs]
  have memberValues : (fun key =>
      visitConstructor (fun value input => ([write object key value], input)) (elementTrace (values key))) =
        (fun key input => ((values key).map (write object key), input)) := by
    funext key input
    rw [visit_results, ← List.map_eq_flatMap]
  simp only [constructorResults, memberValues, visit_results]

end Elixir.BeamJQ.CoreEvaluatorLawsTest
