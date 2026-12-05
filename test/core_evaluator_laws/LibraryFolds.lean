module

public import TraceVisit

@[expose] public section

namespace Elixir.BeamJQ.CoreEvaluatorLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Resolver
open Erlang.erlang

theorem add_lowering_law (generator slot : Term) :
    «add_lowers_to_a_null_seeded_fold:ensures/2» generator slot = .ok Term.true := by
  simp [«add_lowers_to_a_null_seeded_fold:ensures/2», «add_filter/2», «=:=/2»]

theorem join_lowering_law (separator slot item : Term) :
    «join_lowers_to_a_separator_bound_fold:ensures/3» separator slot item = .ok Term.true := by
  simp [«join_lowers_to_a_separator_bound_fold:ensures/3», «join_filter/3», «=:=/2»]

def foldTrace {α : Type} (update : α → Term → Except Term α) :
    Trace → α → List Term → Except Term α × List Term
  | .done, accumulator, source => (.ok accumulator, source)
  | .yield value rest, accumulator, source =>
    match update accumulator value with
    | .ok next => foldTrace update rest next source
    | .error error => (.error error, source)
  | .read _ onEOF, accumulator, [] => foldTrace update onEOF accumulator []
  | .read onValue _, accumulator, input :: rest => foldTrace update (onValue input) accumulator rest

theorem finite_fold_uses_result_order {α : Type} (update : α → Term → Except Term α)
    (values : List Term) (initial : α) (source : List Term) :
    foldTrace update (elementTrace values) initial source =
      (values.foldlM update initial, source) := by
  induction values generalizing initial with
  | nil => rfl
  | cons first rest ih =>
    cases result : update initial first <;> simp [foldTrace, elementTrace, List.foldlM_cons, result, ih] <;> rfl

def addTrace (plus : Term → Term → Except Term Term) (values : Trace) (source : List Term) :
    Except Term Term × List Term :=
  foldTrace plus values (.atom "nil") source

theorem add_folds_generated_values (plus : Term → Term → Except Term Term) (values source : List Term) :
    addTrace plus (elementTrace values) source =
      (values.foldlM plus (.atom "nil"), source) :=
  finite_fold_uses_result_order _ _ _ _

theorem add_failure_leaves_source (plus : Term → Term → Except Term Term)
    (value error : Term) (later : Trace) (source : List Term)
    (fails : plus (.atom "nil") value = .error error) :
    addTrace plus (.yield value later) source = (.error error, source) := by
  simp [addTrace, foldTrace, fails]

def joinStep {α : Type} (separator : List α) (accumulator : Option (List α)) (item : List α) :
    Option (List α) :=
  match accumulator with
  | none => some item
  | some text => some (text ++ separator ++ item)

theorem join_appends_one_separator {α : Type} (separator collected : List α) (items : List (List α)) :
    items.foldl (joinStep separator) (some collected) =
      some (collected ++ items.flatMap (fun item => separator ++ item)) := by
  induction items generalizing collected with
  | nil => simp
  | cons item more ih => simp [joinStep, ih, List.append_assoc]

theorem join_is_interleaved {α : Type} (separator : List α) (items : List (List α)) :
    (items.foldl (joinStep separator) none).getD [] =
      match items with
      | [] => []
      | first :: more => first ++ more.flatMap (fun item => separator ++ item) := by
  cases items with
  | nil => rfl
  | cons first rest =>
    simp [List.foldl_cons, joinStep, join_appends_one_separator]

theorem join_folds_converted_values {α : Type} (separator : List α) (text : Term → List α)
    (values source : List Term) (initial : Option (List α)) :
    foldTrace (fun accumulator value => .ok (joinStep separator accumulator (text value)))
      (elementTrace values) initial source =
      (.ok ((values.map text).foldl (joinStep separator) initial), source) := by
  induction values generalizing initial with
  | nil => rfl
  | cons value rest ih =>
    simp only [elementTrace, foldTrace, List.map_cons, List.foldl_cons, ih]

end Elixir.BeamJQ.CoreEvaluatorLawsTest
