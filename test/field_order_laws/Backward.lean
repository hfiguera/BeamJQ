module

public import Merge

@[expose] public section

namespace UniqueKeys
open Lynx (Term)
open Erlang.lists

set_option maxHeartbeats 3000000

-- A descending merge delays a candidate from a lower-priority run
-- until it knows whether an earlier run supplies the same key.
mutual
theorem downA (xs : List Row) (y : Row) (ys : List Row) (z : Row) (zs m : List Row) (d e : Term)
    (a : Desc xs) (b : Desc (y :: ys)) (c : Desc (z :: zs)) (acc : Asc m)
    (p : Below xs m) (r : Below [y] m) (s : Below [z] m) :
    Done («rukeymerge3_1/11» idx (rows xs) d e y.k.val (pair y) (rows ys) (rows m)
      z.k.val (pair z) (rows zs)) Asc (m ++ xs ++ (y :: ys) ++ (z :: zs)) := by
  cases xs with
  | nil =>
    rw [«rukeymerge3_1/11».eq_def]
    simp only [rows_nil, le_guard]
    split
    · rw [List.append_nil]; exact down2 y ys z zs m b c acc (by assumption) s
    · apply change_input (down1 ys z zs (y :: m) _ _ _ _ _) <;> check_merge
  | cons x xs =>
    rw [«rukeymerge3_1/11».eq_def]
    simp only [rows_cons, key_of, Lynx.Except.ok_bind, le_guard]
    split
    · split
      · apply change_input (downXY x xs y ys z zs m _ _ _ _ _ _ _) <;> check_merge
      · apply change_input (downB x xs y ys z zs m _ _ _ _ _ _ _) <;> check_merge
    split
    · apply change_input (downYX x xs y ys z zs m _ _ _ _ _ _ _) <;> check_merge
    · apply change_input (downA xs y ys z zs (x :: m) d e _ _ _ _ _ _ _) <;> check_merge
termination_by 2 * (xs.length + ys.length + zs.length)
decreasing_by all_goals subst_vars; simp only [List.length_cons] <;> omega

theorem downB (x : Row) (xs : List Row) (y : Row) (ys : List Row) (z : Row) (zs m : List Row)
    (a : Desc (x :: xs)) (b : Desc (y :: ys)) (c : Desc (z :: zs)) (acc : Asc m)
    (p : x.k ≤ y.k) (r : z.k < y.k) (s : Below [y] m) :
    Done («rukeymerge3_2/11» idx x.k.val (pair x) (rows xs) (rows ys) (pair y) y.k.val
      (rows m) z.k.val (pair z) (rows zs)) Asc (m ++ (x :: xs) ++ (y :: ys) ++ (z :: zs)) := by
  cases ys with
  | nil =>
    rw [«rukeymerge3_2/11».eq_def]
    simp only [rows_nil, le_guard, eq_guard, matches_val]
    split
    · apply change_input (down1 xs z zs (x :: m) _ _ _ _ _) <;> check_merge
    split
    · apply change_input (down2 x xs z zs (y :: m) _ _ _ _ _) <;> check_merge
    · apply change_input (down1 xs z zs (x :: y :: m) _ _ _ _ _) <;> check_merge
  | cons t ys =>
    rw [«rukeymerge3_2/11».eq_def]
    simp only [rows_cons, key_of, Lynx.Except.ok_bind, le_guard, eq_guard, matches_val]
    split
    · split
      · apply change_input (downXY x xs t ys z zs (y :: m) _ _ _ _ _ _ _) <;> check_merge
      · apply change_input (downB x xs t ys z zs (y :: m) _ _ _ _ _ _ _) <;> check_merge
    split
    · apply change_input (downA xs t ys z zs (x :: m) (pair x) (rows xs) _ _ _ _ _ _ _) <;> check_merge
    split
    · apply change_input (downYX x xs t ys z zs (y :: m) _ _ _ _ _ _ _) <;> check_merge
    · apply change_input (downA xs t ys z zs (x :: y :: m) (pair x) (rows xs) _ _ _ _ _ _ _) <;> check_merge
termination_by 2 * (xs.length + ys.length + zs.length) + 1
decreasing_by all_goals subst_vars; simp only [List.length_cons] <;> omega

theorem downXY (x : Row) (xs : List Row) (y : Row) (ys : List Row) (z : Row) (zs m : List Row)
    (a : Desc (x :: xs)) (b : Desc (y :: ys)) (c : Desc (z :: zs)) (acc : Asc m)
    (p : x.k ≤ y.k) (r : y.k ≤ z.k) (s : Below [z] m) :
    Done («rukeymerge3_12_3/11» idx x.k.val (pair x) (rows xs) y.k.val (pair y) (rows ys)
      (rows m) z.k.val (pair z) (rows zs)) Asc (m ++ (x :: xs) ++ (y :: ys) ++ (z :: zs)) := by
  cases zs with
  | nil =>
    rw [«rukeymerge3_12_3/11».eq_def]
    simp only [rows_nil, eq_guard, matches_val]
    split
    · apply change_input (down2 x xs y ys m _ _ _ _ _) <;> check_merge
    · apply change_input (down2 x xs y ys (z :: m) _ _ _ _ _) <;> check_merge
  | cons t zs =>
    rw [«rukeymerge3_12_3/11».eq_def]
    simp only [rows_cons, key_of, Lynx.Except.ok_bind, le_guard, eq_guard, matches_val]
    split
    · apply change_input (downXY x xs y ys t zs (z :: m) _ _ _ _ _ _ _) <;> check_merge
    split
    · apply change_input (downB x xs y ys t zs m _ _ _ _ _ _ _) <;> check_merge
    · apply change_input (downB x xs y ys t zs (z :: m) _ _ _ _ _ _ _) <;> check_merge
termination_by 2 * (xs.length + ys.length + zs.length) + 1
decreasing_by all_goals subst_vars; simp only [List.length_cons] <;> omega

theorem downYX (x : Row) (xs : List Row) (y : Row) (ys : List Row) (z : Row) (zs m : List Row)
    (a : Desc (x :: xs)) (b : Desc (y :: ys)) (c : Desc (z :: zs)) (acc : Asc m)
    (p : y.k < x.k) (r : x.k ≤ z.k) (s : Below [z] m) :
    Done («rukeymerge3_21_3/11» idx x.k.val (pair x) (rows xs) y.k.val (pair y) (rows ys)
      (rows m) z.k.val (pair z) (rows zs)) Asc (m ++ (x :: xs) ++ (y :: ys) ++ (z :: zs)) := by
  cases zs with
  | nil =>
    rw [«rukeymerge3_21_3/11».eq_def]
    simp only [rows_nil, eq_guard, matches_val]
    split
    · apply change_input (down1 xs y ys (x :: m) _ _ _ _ _) <;> check_merge
    · apply change_input (down1 xs y ys (x :: z :: m) _ _ _ _ _) <;> check_merge
  | cons t zs =>
    rw [«rukeymerge3_21_3/11».eq_def]
    simp only [rows_cons, key_of, Lynx.Except.ok_bind, le_guard, eq_guard, matches_val]
    split
    · apply change_input (downYX x xs y ys t zs (z :: m) _ _ _ _ _ _ _) <;> check_merge
    split
    · apply change_input (downA xs y ys t zs (x :: m) (pair x) (rows xs) _ _ _ _ _ _ _) <;> check_merge
    · apply change_input (downA xs y ys t zs (x :: z :: m) (pair x) (rows xs) _ _ _ _ _ _ _) <;> check_merge
termination_by 2 * (xs.length + ys.length + zs.length) + 1
decreasing_by all_goals subst_vars; simp only [List.length_cons] <;> omega
end

end UniqueKeys
