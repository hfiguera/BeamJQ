module

public import ExtremaComparison

@[expose] public section

namespace Elixir.BeamJQ.IEEEPathOrderLawsTest.ScalarExtrema

open Lynx (Term)
open Elixir.BeamJQ.ExtremaLawsTest
open Elixir.BeamJQ.Ordering

-- In this domain the jq comparison is transitive, including across key types.
inductive Key where
  | null | no | yes
  | integer (n : Int)
  | binary (bytes : ByteArray)

def Key.scalar : Key → ArrayScalar Int
  | .null => .null
  | .no => .no
  | .yes => .yes
  | .integer n => .number n
  | .binary bytes => .binary bytes

def Key.raw (key : Key) := key.scalar.encode integerOrder.encode

structure Row where
  key : Key
  value : Term

-- Compare by jq type, then by the integer or byte string within that type.
def precedes (a b : Row) : Prop :=
  a.key.scalar.rank < b.key.scalar.rank ∨
    (a.key.scalar.rank = b.key.scalar.rank ∧ Term.sortLE a.key.raw b.key.raw)

instance : DecidableRel precedes := fun a b => by unfold precedes; infer_instance

private theorem trans {a b c : Row} (ab : precedes a b) (bc : precedes b c) : precedes a c := by
  unfold precedes at *
  rcases ab with h | ⟨h, left⟩ <;> rcases bc with k | ⟨k, right⟩
  · exact .inl (by omega)
  · exact .inl (by omega)
  · exact .inl (by omega)
  · exact .inr ⟨h.trans k, Term.sortLE_trans _ _ _ left right⟩

private theorem total (a b : Row) : precedes a b ∨ precedes b a := by
  have either := Term.sortLE_total a.key.raw b.key.raw
  simp only [Bool.or_eq_true] at either
  unfold precedes
  grind

def chooseRow (mode : Mode) (best next : Row) : Row :=
  if precedes best next then
    match mode with | .minimum => best | .maximum => next
  else
    match mode with | .minimum => next | .maximum => best

-- Splitting the original input at the winner pins the tie direction even
-- when two rows have identical payloads. No external ranks are needed.
def Wins (mode : Mode) (rows : List Row) (winner : Row) : Prop :=
  ∃ left right, rows = left ++ winner :: right ∧
    match mode with
    | .minimum => (∀ x ∈ rows, precedes winner x) ∧ (∀ x ∈ left, ¬ precedes x winner)
    | .maximum => (∀ x ∈ rows, precedes x winner) ∧ (∀ x ∈ right, ¬ precedes winner x)

private theorem extend {mode : Mode} {rows : List Row} {best : Row}
    (win : Wins mode rows best) (next : Row) :
    Wins mode (rows ++ [next]) (chooseRow mode best next) := by
  obtain ⟨left, right, split, bound⟩ := win
  have self := (total next next).elim id id
  cases mode <;> by_cases le : precedes best next <;> simp only [chooseRow, le, ↓reduceIte]
  · refine ⟨left, right ++ [next], by simp [split], ?_, bound.2⟩
    simpa [or_imp, forall_and] using And.intro bound.1 le
  · have lt := (total best next).resolve_left le
    refine ⟨rows, [], rfl, ?_, fun x hx h => le (trans (bound.1 x hx) h)⟩
    simp only [List.mem_append, List.mem_singleton]
    rintro x (hx | rfl)
    · exact trans lt (bound.1 x hx)
    · exact self
  · refine ⟨rows, [], rfl, ?_, by simp⟩
    simp only [List.mem_append, List.mem_singleton]
    rintro x (hx | rfl)
    · exact trans (bound.1 x hx) le
    · exact self
  · refine ⟨left, right ++ [next], by simp [split], ?_, ?_⟩
    · simpa [or_imp, forall_and] using And.intro bound.1 ((total best next).resolve_left le)
    · simpa [or_imp, forall_and] using And.intro bound.2 le

theorem stable_winner (mode : Mode) (first : Row) (rest : List Row) :
    Wins mode (first :: rest) (rest.foldl (chooseRow mode) first) := by
  suffices loop : ∀ (seen : List Row) (best : Row), Wins mode seen best →
      Wins mode (seen ++ rest) (rest.foldl (chooseRow mode) best) by
    have self := (total first first).elim id id
    exact loop [first] first ⟨[], [], rfl, by cases mode <;> simp [self]⟩
  induction rest with
  | nil => simp
  | cons next rest ih =>
    intro seen best win
    simpa using ih _ _ (extend win next)

def candidate (wrap : Bool) (row : Row) : Candidate Int :=
  ⟨if wrap then .array true [row.key.scalar] else row.key.scalar, row.value⟩

private theorem comparison (a b : Row) (d : Nat) (small : d ≤ 1) :
    ∃ result, referenceCompare integerOrder.compare b.key.scalar a.key.scalar d = some result ∧
      (result.isLT = false ↔ precedes a b) := by
  have shallow : ¬d > 10000 := by omega
  obtain ⟨a, av⟩ := a
  obtain ⟨b, bv⟩ := b
  cases a <;> cases b <;>
    simp [referenceCompare, shallow, Key.scalar, precedes, ArrayScalar.rank, Key.raw,
      ArrayScalar.encode, integerOrder, Term.sortLE, Int.isLE_compare,
      Term.true, Term.false, scalarBinaryOrder]
  all_goals try rfl
  · rename_i x y
    have h : (compare y x).isLT = false ↔ (compare y x).isGE := by cases compare y x <;> decide
    simp [h, Int.isGE_compare]
  rw [Term.compare_swap]
  cases Term.compare _ _ _ <;> decide

private theorem projected_comparison (a b : Row) (wrap : Bool) :
    ∃ result, referenceCompare integerOrder.compare (candidate wrap b).key (candidate wrap a).key 0 =
      some result ∧ (result.isLT = false ↔ precedes a b) := by
  cases wrap
  · exact comparison a b 0 (by decide)
  · obtain ⟨result, equal, le⟩ := comparison a b 1 (by decide)
    refine ⟨result, ?_, le⟩
    simp [candidate, referenceCompare, referenceArray, equal]
    cases result <;> rfl

theorem scan_winner (mode : Mode) (wrap : Bool) (best : Row) (rest : List Row) :
    referenceScan integerOrder mode (candidate wrap best) (rest.map (candidate wrap)) =
      selected (rest.foldl (chooseRow mode) best).value := by
  induction rest generalizing best with
  | nil => rfl
  | cons next rest ih =>
    obtain ⟨o, compared, le⟩ := projected_comparison best next wrap
    rw [List.map_cons, referenceScan, compared, List.foldl_cons]
    cases mode <;> cases o <;> simp [chooseRow, ← le, ih]

end Elixir.BeamJQ.IEEEPathOrderLawsTest.ScalarExtrema
