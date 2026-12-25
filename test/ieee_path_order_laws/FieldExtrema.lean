module

public import ProjectedExtrema

@[expose] public section

namespace Elixir.BeamJQ.IEEEPathOrderLawsTest.ScalarExtrema

open Lynx (Term)
open Elixir.BeamJQ.ExtremaLawsTest
open Elixir.BeamJQ.Ordering Elixir.BeamJQ.Path

def metadata (value : Term) := Term.getMapKeys [.atom "__struct__", .atom "fields"] value

-- Relate a key to the stored fields, independently of Path.access.
def Reads (field : Term) (row : Row) : Prop :=
  row = ⟨.null, .atom "nil"⟩ ∨
  ∃ data fields, row.value = .map data ∧ metadata (.map fields) = [] ∧
    (data = fields ∨ metadata (.map data) = [.atom "Elixir.BeamJQ.Object", .map fields]) ∧
    (Term.getMapKeys [field] (.map fields) = [row.key.raw] ∨
      (Term.getMapKeys [field] (.map fields) = [] ∧ row.key = .null))

private theorem access_field (field : ByteArray) (row : Row) (reads : Reads (binaryTerm field) row) :
    «access/2» row.value (binaryTerm field) = .ok (selected row.key.raw) := by
  rcases reads with rfl | ⟨data, fields, shape, plain, source, found⟩
  · rw [«access/2».eq_def]; rfl
  have lookup : Elixir.Map.«get/2» (.map fields) (binaryTerm field) = .ok row.key.raw := by
    rcases found with hit | ⟨miss, null⟩
    · simp [Elixir.Map.«get/2», Elixir.Map.«get/3», hit]
    · simp [Elixir.Map.«get/2», Elixir.Map.«get/3», miss, null]; rfl
  have read : «access/2» (.map fields) (binaryTerm field) = .ok (selected row.key.raw) := by
    unfold metadata at plain
    unfold binaryTerm at lookup ⊢
    rw [«access/2».eq_def]
    simp only [plain]
    change (Elixir.Map.«get/2» _ _ >>= _) = _
    rw [lookup]; rfl
  rw [shape]
  rcases source with rfl | ordered
  · exact read
  · unfold metadata at ordered
    rw [«access/2».eq_def]
    unfold binaryTerm
    simp only [ordered]
    exact read

private theorem reverse_keys (xs : List Term) :
    Erlang.lists.«reverse/1» (.list xs) = .ok (.list xs.reverse) := by
  match xs with
  | [] | [_] | [_, _] => rfl
  | a :: b :: c :: rest =>
    change Erlang.lists.«reverse/2» (.list (c :: rest)) (.list [b, a]) = _
    rw [Erlang.lists.«reverse/2_lists»]
    simp

theorem field_keys (field : ByteArray) (rows : List Row) (acc : List Term)
    (reads : ∀ row ∈ rows, Reads (binaryTerm field) row) :
    «field_keys/3» (values rows) (binaryTerm field) (.list acc) =
      .ok (selected (.list (acc.reverse ++ rows.map fun r => r.key.raw))) := by
  induction rows generalizing acc with
  | nil =>
    rw [«field_keys/3».eq_def]
    simp [values, Term.list, reverse_keys, selected]
  | cons row rest ih =>
    have later := ih (row.key.raw :: acc) (fun x hx => reads x (List.mem_cons_of_mem _ hx))
    rw [«field_keys/3».eq_def]
    simp only [values, List.map_cons, Term.list, access_field field row (reads row List.mem_cons_self),
      Lynx.Except.ok_bind, selected]
    simpa [values, Term.list, List.reverse_cons, selected] using later

theorem field_extrema (depth : Nat) (mode : Mode) (tagged : Bool) (field : ByteArray) (rows : List Row)
    (reads : ∀ row ∈ rows, Reads (binaryTerm field) row) :
    «project/3» (comparisonDispatch depth) mode.encode (input tagged rows)
      (selector (.tuple #[.atom "access", binaryTerm field])) = .ok (selected (winner mode rows)) := by
  have projection : «project/3» (comparisonDispatch depth) mode.encode (input tagged rows)
      (selector (.tuple #[.atom "access", binaryTerm field])) =
      «project_field/3» (comparisonDispatch depth) mode.encode (values rows) (binaryTerm field) := by
    cases tagged <;> cases rows <;> unfold input <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      unfold «project/3» <;> first | rfl | unfold «project/3»; rfl
  rw [projection]
  have extracted : «field_keys/3» (values rows) (binaryTerm field) .nil = .ok (selected (keys rows)) :=
    field_keys field rows [] reads
  have result := projected depth mode rows
  cases mode <;> simp only [«project_field/3», extracted, Lynx.Except.ok_bind, selected] <;> exact result

-- State the observable result without referring to the scan implementation.
def StableResult (mode : Mode) (rows : List Row) (result : Except Lynx.Exception Term) : Prop :=
  match rows with
  | [] => result = .ok (selected (.atom "nil"))
  | _ :: _ => ∃ row, Wins mode rows row ∧ result = .ok (selected row.value)

private theorem stable_result (mode : Mode) (rows : List Row) {result : Except Lynx.Exception Term}
    (computed : result = .ok (selected (winner mode rows))) : StableResult mode rows result := by
  cases rows with
  | nil => exact computed
  | cons first rest => exact ⟨_, stable_winner mode first rest, computed⟩

theorem stable_field_extrema (depth : Nat) (mode : Mode) (tagged : Bool) (field : ByteArray)
    (rows : List Row) (reads : ∀ row ∈ rows, Reads (binaryTerm field) row) :
    StableResult mode rows («project/3» (comparisonDispatch depth) mode.encode (input tagged rows)
      (selector (.tuple #[.atom "access", binaryTerm field]))) :=
  stable_result mode rows (field_extrema depth mode tagged field rows reads)

theorem stable_identity_extrema (depth : Nat) (mode : Mode) (tagged : Bool) (xs : List Key) :
    let rows := identityRows xs
    StableResult mode rows («order/2» (comparisonDispatch depth) mode.encode (input tagged rows)) ∧
    StableResult mode rows («project/3» (comparisonDispatch depth) mode.encode (input tagged rows)
      (selector (.atom "identity"))) := by
  obtain ⟨direct, projected⟩ := identity_extrema depth mode tagged xs
  exact ⟨stable_result _ _ direct, stable_result _ _ projected⟩

end Elixir.BeamJQ.IEEEPathOrderLawsTest.ScalarExtrema
