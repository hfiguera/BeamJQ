module

public import Erlang.lists

@[expose] public section

namespace UniqueKeys
open Lynx (Term)
open Erlang.erlang Erlang.lists

-- These are exactly the key shapes used by direct and tagged projections.
inductive Allowed : Term → Prop
  | number (n : Int) : Allowed (.integer n)
  | tag (n : Int) : Allowed (.tuple #[.integer n])
  | string (bytes : ByteArray) : Allowed (.bitstring bytes 0 (Term.Bitstring.valid_aligned _))

structure Key where
  val : Term
  ok : Allowed val

private theorem canonical {x : Term} (h : Allowed x) : x.Canonical := by
  cases h <;> constructor
  simp [Term.Canonical.integer]

theorem tie (x y : Key) :
    Term.compare (x.val.fuel y.val) x.val y.val = .eq ↔ x = y := by
  refine ⟨?_, by rintro rfl; simp⟩
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, hy⟩ := y
  intro eq
  suffices x = y by cases this; rfl
  apply Term.eq_of_canonical (canonical hx) (canonical hy)
  change Term.compare (x.fuel y) x y = .eq at eq
  cases hx <;> cases hy
  · simpa using eq
  case tag.tag =>
    rw [Term.compare_tuple] at eq
    rw [Term.compareExact_tuple]
    simpa [List.compareLex] using eq
  all_goals
    rw [Term.compare_step] at eq
    rw [Term.compareExact_step]
    exact eq

instance : LE Key := ⟨fun x y => Term.sortLE x.val y.val⟩
instance : LT Key := ⟨fun x y => Term.compare (x.val.fuel y.val) x.val y.val = .lt⟩

instance : Std.IsLinearOrder Key where
  le_refl x := by change Term.sortLE _ _ = true; simp [Term.sortLE]
  le_trans _ _ _ := Term.sortLE_trans _ _ _
  le_total x y := Bool.or_eq_true_iff.mp (Term.sortLE_total x.val y.val)
  le_antisymm x y := by
    change Term.sortLE x.val y.val → Term.sortLE y.val x.val → _
    unfold Term.sortLE
    rw [Term.compare_swap y.val, ← tie]
    cases Term.compare _ x.val y.val <;> simp

instance : Std.LawfulOrderLT Key where
  lt_iff x y := by
    change Term.compare _ x.val y.val = .lt ↔ Term.sortLE x.val y.val ∧ ¬ Term.sortLE y.val x.val
    unfold Term.sortLE
    rw [Term.compare_swap y.val]
    cases Term.compare _ x.val y.val <;> simp

structure Row where
  k : Key
  row : Term

def pair (x : Row) := Term.tuple #[x.k.val, x.row]
def rows (xs : List Row) := Term.list (xs.map pair)
def idx := Term.integer 1
theorem rows_cons (x xs) : rows (x :: xs) = .cons (pair x) (rows xs) := rfl
theorem rows_nil : rows [] = .nil := rfl
theorem key_of (x) : «element/2» idx (pair x) = .ok x.k.val := rfl
theorem reverse_rows (xs ys) :
    «reverse/2» (rows xs) (rows ys) = .ok (rows (xs.reverse ++ ys)) := by
  simp [rows, «reverse/2_lists»]

open scoped Classical

def matchesKey (d : Term) (k : Key) := Term.compare (k.val.fuel d) k.val d = .eq

theorem matches_val (x y : Key) : matchesKey x.val y ↔ y = x := tie y x

abbrev Call := Except Lynx.Exception Term

theorem le_guard (x y : Key) (a b : Unit → Call) :
    Lynx.Except.guard («=</2» x.val y.val) a b = if x ≤ y then a () else b () := by
  unfold «=</2»
  split <;> split <;> first | rfl | contradiction

theorem lt_guard (x y : Key) (a b : Unit → Call) :
    Lynx.Except.guard («</2» x.val y.val) a b = if x < y then a () else b () := by
  unfold «</2»
  simp only [Ordering.isLT_iff_eq_lt]
  split <;> split <;> first | rfl | contradiction

theorem eq_guard (x : Key) (d : Term) (a b : Unit → Call) :
    Lynx.Except.guard («==/2» x.val d) a b = if matchesKey d x then a () else b () := by
  unfold «==/2» matchesKey
  simp only [Term.equal_iff]
  split <;> rfl

def Asc (xs : List Row) := xs.Pairwise (fun a b => a.k < b.k)
def Desc (xs : List Row) := xs.Pairwise (fun a b => b.k < a.k)

-- Equality of the first lookup for every key survives concatenation.
-- With a strictly ordered result it also rules out lost or invented keys.
noncomputable def firstAt (xs : List Row) (q : Key) := xs.find? (fun r => decide (r.k = q))
def Same (xs ys : List Row) := ∀ q, firstAt xs q = firstAt ys q

theorem first_cons (x xs q) :
    firstAt (x :: xs) q = if x.k = q then some x else firstAt xs q := by
  by_cases h : x.k = q <;> simp [firstAt, h]

theorem first_append (xs ys q) :
    firstAt (xs ++ ys) q = (firstAt xs q).or (firstAt ys q) := by
  simp [firstAt, List.find?_append]

theorem first_nil (q) : firstAt [] q = none := rfl

theorem first_none (xs q) : firstAt xs q = none ↔ ∀ x ∈ xs, x.k ≠ q := by
  simp [firstAt, List.find?_eq_none]

theorem first_reverse (xs) (asc : Asc xs ∨ Desc xs) : Same xs.reverse xs := by
  intro q
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [Asc, Desc, List.pairwise_cons] at asc
    rw [List.reverse_cons, first_append, ih (by unfold Asc Desc; grind), first_cons, first_cons, first_nil]
    by_cases h : x.k = q
    · rw [(first_none xs q).mpr (by grind)]
      rfl
    · simp [h]

-- Include success in the conclusion, even for partial_fixpoint calls.
def Done (call : Call) (order : List Row → Prop) (input : List Row) :=
  ∃ out, call = .ok (rows out) ∧ order out ∧ Same out input

theorem change_input {call order xs ys} (h : Done call order xs) (eq : Same xs ys) : Done call order ys := by
  obtain ⟨out, result, sorted, same⟩ := h
  exact ⟨out, result, sorted, fun q => (same q).trans (eq q)⟩

end UniqueKeys
