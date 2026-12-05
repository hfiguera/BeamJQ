module

public import PathLaws
public import Elixir.BeamJQ.Evaluator.Assignment
public import Erlang.program

@[expose] public section

namespace Elixir.BeamJQ.PathLawsTest

open Lynx (Dispatcher Term)
open Elixir.BeamJQ.Evaluator.Assignment
open Elixir.BeamJQ.Path
open Erlang.erlang

def literalSource (targets : List Term) (unread : Term) : Term :=
  .tuple #[.list targets, unread]

def sourceBinding (targets : List Term) (unread : Term) : Term × Term :=
  (.atom "source", literalSource targets unread)

def literalScan (targets : List Term) (unread : Term) (history : List (Term × Term) := []) : Term :=
  .map (sourceBinding targets unread :: history)

private theorem set_scan_source (before after : List Term) (unread : Term) (history : List (Term × Term)) :
    Erlang.maps.«update/3» (.atom "source") (literalSource after unread) (literalScan before unread history) =
      .ok (literalScan after unread (sourceBinding before unread :: history)) := by
  simp [literalScan, sourceBinding, Erlang.maps.«update/3»]

private theorem scan_is_map (targets : List Term) (unread : Term) (history : List (Term × Term)) :
    «is_map/1» (literalScan targets unread history) = .ok Term.true := rfl

def literalWrite (value : Term) : Term := .tuple #[.atom "assign", value]
def finishedBatch (root deletions unread : Term) : Term :=
  .tuple #[.tuple #[.atom "ok", root, deletions], literalSource [] unread]

def failedBatch (error : Term) (remaining : List Term) (unread : Term) : Term :=
  .tuple #[.tuple #[.atom "error", error], literalSource remaining unread]

def readLiteralTarget : Term := .function false "Elixir.BeamJQ.PathLawsTest" "next_literal_target" 1 #[]
def editLiteralTarget : Term := .function false "Elixir.BeamJQ.PathLawsTest" "write_literal_target" 5 #[]

inductive LiteralBatch (value deletions unread : Term) : Term → List Term → Term → Prop
  | halt (root : Term) : LiteralBatch value deletions unread root [] (finishedBatch root deletions unread)
  | next {root path updated : Term} {rest : List Term} {result : Term}
      (written : «set/3» root path value = .ok (okTerm updated))
      (remaining : LiteralBatch value deletions unread updated rest result) :
      LiteralBatch value deletions unread root (path :: rest) result
  | failed {root path error : Term} {rest : List Term}
      (written : «set/3» root path value = .ok (.tuple #[.atom "error", error])) :
      LiteralBatch value deletions unread root (path :: rest) (failedBatch error rest unread)

private theorem read_target (depth : Nat) (targets : List Term) (unread : Term) (history : List (Term × Term)) :
    (Dispatcher.ofTable Erlang.program.fun_table depth).pure readLiteralTarget #[literalScan targets unread history] =
      .ok (match targets with
        | [] => .tuple #[.atom "halt", literalScan [] unread history]
        | path :: rest => .tuple #[.list [.tuple #[.atom "value", path]],
            literalScan rest unread (sourceBinding (path :: rest) unread :: history)]) := by
  unfold readLiteralTarget
  rw [Erlang.program.«Elixir.BeamJQ.PathLawsTest:next_literal_target/1».pure]
  cases targets with
  | nil => rfl
  | cons path rest =>
    unfold «next_literal_target/1»
    change (Erlang.maps.«update/3» (.atom "source") (literalSource rest unread)
      (literalScan (path :: rest) unread history) >>= _) = _
    rw [set_scan_source]
    rfl

private theorem edit_target (depth : Nat) (root path value deletions unread : Term)
    (remaining : List Term) (history : List (Term × Term)) :
    (Dispatcher.ofTable Erlang.program.fun_table (depth + 1)).pure editLiteralTarget
      #[root, path, literalWrite value, deletions, literalScan remaining unread history] =
      «write_literal/5» (Dispatcher.ofTable Erlang.program.fun_table depth) root path value deletions
        (literalSource remaining unread) := by
  unfold editLiteralTarget
  rw [Erlang.program.«Elixir.BeamJQ.PathLawsTest:write_literal_target/5».pure]
  rfl

private theorem writes_with_path_set (depth : Nat) (root path value deletions source : Term) :
    «write_literal/5» (Dispatcher.ofTable Erlang.program.fun_table depth) root path value deletions source =
      («set/3» root path value >>= fun result =>
        match result with
        | .tuple ⟨[.atom "ok", updated]⟩ => .ok (.tuple #[.tuple #[.atom "ok", updated, deletions], source])
        | error@(.tuple ⟨[.atom "error", _]⟩) => .ok (.tuple #[error, source])
        | other => .error (.error (.tuple #[.atom "case_clause", other]))) := by
  unfold «write_literal/5» «write/6»
  rw [Erlang.program.«Elixir.BeamJQ.Path:set/3».pure]
  rfl

theorem literal_batch_follows_target_order (depth : Nat) {value deletions unread root : Term}
    {targets : List Term} {result : Term} (steps : LiteralBatch value deletions unread root targets result)
    (history : List (Term × Term)) :
    «apply_paths/6» (Dispatcher.ofTable Erlang.program.fun_table (depth + 1))
      (literalScan targets unread history) root (literalWrite value) deletions readLiteralTarget editLiteralTarget =
      .ok result := by
  induction steps generalizing history with
  | halt root =>
    rw [«apply_paths/6».eq_def, read_target, Lynx.Except.ok_bind]
    rfl
  | next written _ ih =>
    rw [«apply_paths/6».eq_def, read_target, Lynx.Except.ok_bind]
    change ((Dispatcher.ofTable Erlang.program.fun_table (depth + 1)).pure editLiteralTarget #[_, _, _, _, _] >>= _) = _
    rw [edit_target, writes_with_path_set]
    simp only [written, okTerm, Lynx.Except.ok_bind]
    simp only [scan_is_map, Lynx.Except.guard_ok, Term.true, set_scan_source, Lynx.Except.ok_bind]
    apply ih
  | failed written =>
    rw [«apply_paths/6».eq_def, read_target, Lynx.Except.ok_bind]
    change ((Dispatcher.ofTable Erlang.program.fun_table (depth + 1)).pure editLiteralTarget #[_, _, _, _, _] >>= _) = _
    rw [edit_target, writes_with_path_set, written, Lynx.Except.ok_bind]
    rfl

def singletonPath (index : Int) : Term := .list [.integer index]

private theorem set_array_slot (items : List Term) (index : Int) (value : Term)
    (normalized : «index/1» (.integer index) = .ok (.integer index))
    (lower : 0 ≤ arraySlot index items.length) (upper : arraySlot index items.length ≤ 536870911) :
    «set/3» (arrayTerm (.list items)) (singletonPath index) value =
      .ok (okTerm (arrayTerm (.list (writeSlot items (arraySlot index items.length).toNat value)))) := by
  have typed : «numeric_key?/1» (.integer index) = .ok Term.true := rfl
  have read := read_array_index (ArrayAt.tagged items) typed normalized
  have checked := check_array_write (ArrayAt.tagged items) typed normalized lower upper
  have put := put_array_index (ArrayAt.tagged items) typed normalized lower upper value
  unfold «set/3»
  change «replace/3» (arrayTerm (.list items)) (singletonPath index) value = _
  rw [«replace/3».eq_def]
  change («access/2» (arrayTerm (.list items)) (.integer index) >>= _) = _
  simp only [read, checked, Lynx.Except.ok_bind, okTerm]
  change («replace/3» _ .nil value >>= _) = _
  rw [«replace/3».eq_def]
  exact put

theorem literal_array_batch_law (first second third fourth value unread : Term) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «literal_assignment_visits_multiple_array_targets:ensures/6»
        Erlang.program.fun_table depth first second third fourth value unread = .ok Term.true := by
  let original := [first, second, third, fourth]
  let afterFirst := [value, second, third, fourth]
  let final := [value, second, value, fourth]
  let encode (values : List Term) := arrayTerm (.list values)
  let targets := [singletonPath 0, singletonPath 2, singletonPath (-4)]
  have firstWrite : «set/3» (encode original) (singletonPath 0) value = .ok (okTerm (encode afterFirst)) := by
    exact set_array_slot original 0 value rfl (by simp [arraySlot]) (by simp [arraySlot])
  have secondWrite : «set/3» (encode afterFirst) (singletonPath 2) value = .ok (okTerm (encode final)) := by
    exact set_array_slot afterFirst 2 value rfl (by simp [arraySlot]) (by simp [arraySlot])
  have aliasedWrite : «set/3» (encode final) (singletonPath (-4)) value = .ok (okTerm (encode final)) := by
    exact set_array_slot final (-4) value rfl (by simp [final, arraySlot]) (by simp [final, arraySlot])
  have batch : LiteralBatch value .nil unread (encode original) targets (finishedBatch (encode final) .nil unread) :=
    .next firstWrite (.next secondWrite (.next aliasedWrite (.halt _)))
  refine ⟨1, fun depth enough => ?_⟩
  cases depth with
  | zero => omega
  | succ depth =>
    unfold Lynx.apply «literal_assignment_visits_multiple_array_targets:ensures/6»
    change («apply_paths/6» (Dispatcher.ofTable Erlang.program.fun_table (depth + 1))
      (literalScan targets unread) (encode original) (literalWrite value) .nil readLiteralTarget editLiteralTarget >>= _) = _
    rw [literal_batch_follows_target_order depth batch [], Lynx.Except.ok_bind]
    simp [finishedBatch, literalSource, encode, final, arrayTerm, «=:=/2»]

end Elixir.BeamJQ.PathLawsTest
