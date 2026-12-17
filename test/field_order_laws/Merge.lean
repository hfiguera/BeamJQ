module

public import Keys

@[expose] public section

namespace UniqueKeys

open Lynx (Term)
open Erlang.lists

-- In a forward merge the accumulator is reversed. The later runs may
-- still start with the last emitted key. OTP remembers that key in d.
def Edge (m : List Row) (d : Term) (k : Key) :=
  (∀ p ∈ m, p.k ≤ k) ∧ (matchesKey d k ↔ ∃ p ∈ m, p.k = k)

def Below (l r : List Row) := ∀ a ∈ l, ∀ b ∈ r, a.k < b.k

theorem finish_up (t m : List Row) (a : Asc t) (b : Desc m) (c : Below m t) :
    Done («reverse/2» (rows t) (rows m)) Desc (m ++ t) := by
  refine ⟨_, reverse_rows t m, ?_, ?_⟩
  · simp only [Desc, List.pairwise_append, List.pairwise_reverse, List.mem_reverse]
    exact ⟨a, b, fun x hx y hy => c y hy x hx⟩
  · have rev := first_reverse (m.reverse ++ t) (.inl (by
      simp only [Asc, List.pairwise_append, List.pairwise_reverse, List.mem_reverse]
      exact ⟨b, a, c⟩))
    simp only [List.reverse_append, List.reverse_reverse] at rev
    intro q
    rw [rev q, first_append, first_reverse m (.inr b) q, first_append]

theorem finish_down (t m : List Row) (a : Desc t) (b : Asc m) (c : Below t m) :
    Done («reverse/2» (rows t) (rows m)) Asc (m ++ t) := by
  refine ⟨_, reverse_rows t m, ?_, ?_⟩
  · simp only [Asc, List.pairwise_append, List.pairwise_reverse, List.mem_reverse]
    exact ⟨a, b, c⟩
  · have rev := first_reverse (m.reverse ++ t) (.inr (by
      simp only [Desc, List.pairwise_append, List.pairwise_reverse, List.mem_reverse]
      exact ⟨b, a, fun x hx y hy => c y hy x hx⟩))
    simp only [List.reverse_append, List.reverse_reverse] at rev
    intro q
    rw [rev q, first_append, first_reverse m (.inl b) q, first_append]

open scoped Classical

theorem choose (a b : Option Row) : a.or b = if a = none then b else a := by cases a <;> simp

-- Each branch proves the next run bounds and equality of first lookups.
-- Expanding the heads leaves only order facts and membership in the tails.
macro "ordered" : tactic => `(tactic|
  (simp only [Asc, Desc, Below, Edge, List.pairwise_cons, List.Pairwise.nil,
    List.forall_mem_cons, List.mem_cons, List.not_mem_nil, matches_val] at *
   grind only))

macro "same_first" : tactic => `(tactic|
  (intro q
   simp only [first_cons, first_append, first_nil, Option.none_or, Option.or_none, Option.or_assoc, choose]
   simp only [Asc, Desc, Below, Edge, List.pairwise_cons, List.forall_mem_cons, matches_val] at *
   grind (splits := 20) only [= first_none]))

macro "check_merge" : tactic => `(tactic|
  first | (unfold Same; first | exact fun _ => rfl | same_first) | ordered)

mutual
theorem up1 (xs : List Row) (y : Row) (ys m : List Row) (d : Term)
    (a : Asc xs) (b : Asc (y :: ys)) (c : Desc m) (p : Below m xs) (e : Edge m d y.k) :
    Done («ukeymerge2_1/7» idx (rows xs) y.k.val d (rows ys) (rows m) (pair y))
      Desc (m ++ xs ++ (y :: ys)) := by
  cases xs with
  | nil =>
    rw [«ukeymerge2_1/7».eq_def]
    simp only [rows_nil, eq_guard]
    split
    · apply change_input (finish_up ys m _ _ _) <;> check_merge
    · apply change_input (finish_up ys (y :: m) _ _ _) <;> check_merge
  | cons x xs =>
    rw [«ukeymerge2_1/7».eq_def]
    simp only [rows_cons, key_of, Lynx.Except.ok_bind, le_guard, eq_guard]
    split
    · apply change_input (up1 xs y ys (x :: m) x.k.val _ _ _ _ _) <;> check_merge
    split
    · apply change_input (up2 x xs ys m _ _ _ _ _) <;> check_merge
    · apply change_input (up2 x xs ys (y :: m) _ _ _ _ _) <;> check_merge
termination_by xs.length + ys.length + 1

theorem up2 (x : Row) (xs ys m : List Row)
    (a : Asc (x :: xs)) (b : Asc ys) (c : Desc m) (p : Below m [x]) (r : Below m ys) :
    Done («ukeymerge2_2/6» idx (rows xs) x.k.val (pair x) (rows ys) (rows m))
      Desc (m ++ (x :: xs) ++ ys) := by
  cases ys with
  | nil =>
    rw [«ukeymerge2_2/6».eq_def]
    apply change_input (finish_up xs (x :: m) _ _ _) <;> check_merge
  | cons y ys =>
    rw [«ukeymerge2_2/6».eq_def]
    simp only [rows_cons, key_of, Lynx.Except.ok_bind, le_guard]
    split
    · apply change_input (up1 xs y ys (x :: m) x.k.val _ _ _ _ _) <;> check_merge
    · apply change_input (up2 x xs ys (y :: m) _ _ _ _ _) <;> check_merge
termination_by xs.length + ys.length + 1
end


mutual
theorem down1 (xs : List Row) (y : Row) (ys m : List Row)
    (a : Desc xs) (b : Desc (y :: ys)) (c : Asc m) (p : Below xs m) (r : Below [y] m) :
    Done («rukeymerge2_1/6» idx (rows xs) y.k.val (rows ys) (rows m) (pair y))
      Asc (m ++ xs ++ (y :: ys)) := by
  cases xs with
  | nil =>
    rw [«rukeymerge2_1/6».eq_def]
    apply change_input (finish_down ys (y :: m) _ _ _) <;> check_merge
  | cons x xs =>
    rw [«rukeymerge2_1/6».eq_def]
    simp only [rows_cons, key_of, Lynx.Except.ok_bind, le_guard]
    split
    · apply change_input (down2 x xs y ys m _ _ _ _ _) <;> check_merge
    · apply change_input (down1 xs y ys (x :: m) _ _ _ _ _) <;> check_merge
termination_by 2 * (xs.length + ys.length) + 3
decreasing_by all_goals subst_vars; simp only [List.length_cons] <;> omega

theorem down2 (x : Row) (xs : List Row) (y : Row) (ys m : List Row)
    (a : Desc (x :: xs)) (b : Desc (y :: ys)) (c : Asc m) (p : x.k ≤ y.k) (r : Below [y] m) :
    Done («rukeymerge2_2/8» idx (rows xs) x.k.val (rows ys) (rows m) y.k.val (pair y) (pair x))
      Asc (m ++ (x :: xs) ++ (y :: ys)) := by
  cases ys with
  | nil =>
    rw [«rukeymerge2_2/8».eq_def]
    simp only [rows_nil, eq_guard, matches_val]
    split
    · apply change_input (finish_down xs (x :: m) _ _ _) <;> check_merge
    · apply change_input (finish_down xs (x :: y :: m) _ _ _) <;> check_merge
  | cons z zs =>
    rw [«rukeymerge2_2/8».eq_def]
    simp only [rows_cons, key_of, Lynx.Except.ok_bind, le_guard, eq_guard, matches_val]
    split
    · apply change_input (down2 x xs z zs (y :: m) _ _ _ _ _) <;> check_merge
    split
    · apply change_input (down1 xs z zs (x :: m) _ _ _ _ _) <;> check_merge
    · apply change_input (down1 xs z zs (x :: y :: m) _ _ _ _ _) <;> check_merge
termination_by 2 * (xs.length + ys.length) + 4
decreasing_by all_goals subst_vars; simp only [List.length_cons] <;> omega
end

end UniqueKeys
