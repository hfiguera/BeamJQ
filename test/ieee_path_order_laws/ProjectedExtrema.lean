module

public import ScalarExtrema
public import Elixir.BeamJQ.Ordering

@[expose] public section

namespace Elixir.BeamJQ.IEEEPathOrderLawsTest.ScalarExtrema

open Lynx (Term)
open Elixir.BeamJQ.ExtremaLawsTest
open Elixir.BeamJQ.Ordering

def winner (mode : Mode) : List Row → Term
  | [] => .atom "nil"
  | first :: rest => (rest.foldl (chooseRow mode) first).value

def values (rows : List Row) := Term.list (rows.map Row.value)
def keys (rows : List Row) := Term.list (rows.map fun row => row.key.raw)
def singleton (k : Term) : Term := .tuple #[.atom "array", .list [k]]
def singletons (rows : List Row) := Term.list (rows.map fun row => singleton row.key.raw)

-- Both paths use the same winner. Only the comparison depth changes.
theorem extremum (depth : Nat) (mode : Mode) (rows : List Row) (wrap : Bool) :
    «extremum/3» (comparisonDispatch depth) mode.encode (values rows)
      (if wrap then singletons rows else keys rows) = .ok (selected (winner mode rows)) := by
  have inputs : (if wrap then singletons rows else keys rows) =
      Term.list ((rows.map (candidate wrap)).map fun c => c.key.encode integerOrder.encode) := by
    cases wrap <;> rw [List.map_map] <;> rfl
  have outputs : values rows = Term.list ((rows.map (candidate wrap)).map Candidate.value) := by
    rw [List.map_map]; rfl
  rw [inputs, outputs, «extremum/3»]
  change (Elixir.BeamJQ.Evaluator.Extrema.«select/4» _ _ _ _ comparisonCallback >>= _) = _
  rw [production_extrema_match_scan, Lynx.Except.ok_bind]
  cases rows with
  | nil => rfl
  | cons first rest =>
    simp only [List.map_cons, scan_winner]
    rfl

private def predicate : Term := .function false "Elixir.BeamJQ.Ordering" "direct_key?" 1 #[]
private def restore : Term := .function false "Elixir.BeamJQ.Ordering" "-projected_order/3-fun-0-" 1 #[]

private theorem dispatch_keys (depth : Nat) (rows : List Row) :
    «direct_keys?/1» (comparisonDispatch depth) (keys rows) = .ok Term.true ∨
    «direct_keys?/1» (comparisonDispatch depth) (keys rows) = .ok Term.false := by
  let walk := Erlang.lists.«all_1/2» (comparisonDispatch depth) predicate
  have loop : walk (keys rows) = .ok Term.true ∨ walk (keys rows) = .ok Term.false := by
    induction rows with
    | nil => exact .inl rfl
    | cons row rows ih =>
      have step : (comparisonDispatch depth).pure predicate #[row.key.raw] = «direct_key?/1» row.key.raw := by
        rw [comparisonDispatch, predicate, Erlang.program.«Elixir.BeamJQ.Ordering:direct_key?/1».pure]
      unfold walk
      simp only [keys, List.map_cons, Term.list, Erlang.lists.«all_1/2», step]
      obtain ⟨k,v⟩ := row
      cases k <;> first | exact .inr rfl | exact ih
  cases rows <;> exact loop

private theorem restore_singletons (depth : Nat) (rows : List Row) :
    Elixir.Enum.«map/2» (comparisonDispatch depth) (keys rows) restore = .ok (singletons rows) := by
  have loop : Elixir.Enum.«-map/2-lists^map/1-/2» (comparisonDispatch depth) (keys rows) restore =
      .ok (singletons rows) := by
    induction rows with
    | nil => rfl
    | cons row rows ih =>
      have step : (comparisonDispatch depth).pure restore #[row.key.raw] = .ok (singleton row.key.raw) := by
        rw [comparisonDispatch, restore, Erlang.program.«Elixir.BeamJQ.Ordering:-projected_order/3-fun-0-/1».pure]
        rfl
      simp only [keys, singletons, List.map_cons, Term.list] at ih ⊢
      rw [Elixir.Enum.«-map/2-lists^map/1-/2», step, Lynx.Except.ok_bind, ih]
      rfl
  cases rows <;> exact loop

theorem projected (depth : Nat) (mode : Mode) (rows : List Row) :
    «projected_order/3» (comparisonDispatch depth) mode.encode (values rows) (keys rows) =
      .ok (selected (winner mode rows)) := by
  unfold «projected_order/3»
  rcases dispatch_keys depth rows with direct | fallback
  · rw [direct, Lynx.Except.ok_bind]
    cases mode <;> exact extremum depth _ rows false
  · rw [fallback, Lynx.Except.ok_bind]
    change (Elixir.Enum.«map/2» (comparisonDispatch depth) (keys rows) restore >>= _) = _
    rw [restore_singletons, Lynx.Except.ok_bind]
    cases mode <;> cases rows <;> exact extremum depth _ _ true

def input (tagged : Bool) (rows : List Row) : Term :=
  if tagged then .tuple #[.atom "array", values rows] else values rows

def selector (filter : Term) : Term :=
  .tuple #[.atom "array", .tuple #[.atom "pipe", .atom "iterate", .tuple #[.atom "array", filter]]]

def identityRows (xs : List Key) := xs.map fun key => Row.mk key key.raw

theorem identity_extrema (depth : Nat) (mode : Mode) (tagged : Bool) (xs : List Key) :
    let rows := identityRows xs
    «order/2» (comparisonDispatch depth) mode.encode (input tagged rows) =
        .ok (selected (winner mode rows)) ∧
    «project/3» (comparisonDispatch depth) mode.encode (input tagged rows) (selector (.atom "identity")) =
        .ok (selected (winner mode rows)) := by
  let rows := identityRows xs
  have same : keys rows = values rows := by simp [keys, values, rows, identityRows, Function.comp_def]
  have direct := extremum depth mode rows false
  have project := projected depth mode rows
  rw [same] at direct project
  have raw : «order/2» (comparisonDispatch depth) mode.encode (input false rows) =
      «extremum/3» (comparisonDispatch depth) mode.encode (values rows) (values rows) := by
    cases mode <;> cases xs <;> unfold «order/2» <;> rfl
  have identity : «project/3» (comparisonDispatch depth) mode.encode (input false rows) (selector (.atom "identity")) =
      «projected_order/3» (comparisonDispatch depth) mode.encode (values rows) (values rows) := by
    cases xs <;> unfold «project/3» <;> rfl
  cases tagged
  · exact ⟨raw.trans direct, identity.trans project⟩
  · simp only [input, ↓reduceIte]
    rw [«order/2», «project/3»]
    exact ⟨raw.trans direct, identity.trans project⟩

end Elixir.BeamJQ.IEEEPathOrderLawsTest.ScalarExtrema
