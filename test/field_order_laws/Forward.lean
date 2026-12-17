module

public import Merge

@[expose] public section

namespace UniqueKeys
open Lynx (Term)
open Erlang.lists

set_option maxHeartbeats 3000000

-- OTP alternates which run supplies the next candidate. When both
-- candidates are known it scans the third run up to the smaller one.
mutual
theorem upA (xs : List Row) (y : Row) (ys : List Row) (z : Row) (zs m : List Row) (tmp d : Term)
    (a : Asc xs) (b : Asc (y :: ys)) (c : Asc (z :: zs)) (acc : Desc m)
    (p : Below m xs) (r : Edge m d y.k) (s : Edge m d z.k) :
    Done («ukeymerge3_1/11» idx (rows xs) tmp d y.k.val (pair y) (rows ys) (rows m)
      z.k.val (pair z) (rows zs)) Desc (m ++ xs ++ (y :: ys) ++ (z :: zs)) := by
  cases xs with
  | nil =>
    rw [«ukeymerge3_1/11».eq_def]
    simp only [rows_nil, eq_guard, le_guard]
    split
    · apply change_input (up1 ys z zs m d _ _ _ _ _) <;> check_merge
    split
    · apply change_input (up1 ys z zs (y :: m) y.k.val _ _ _ _ _) <;> check_merge
    split
    · apply change_input (up2 y ys zs m _ _ _ _ _) <;> check_merge
    · apply change_input (up2 y ys zs (z :: m) _ _ _ _ _) <;> check_merge
  | cons x xs =>
    rw [«ukeymerge3_1/11».eq_def]
    simp only [rows_cons, key_of, Lynx.Except.ok_bind, le_guard, eq_guard]
    split
    · split
      · apply change_input (upA xs y ys z zs (x :: m) tmp x.k.val _ _ _ _ _ _ _) <;> check_merge
      split
      · apply change_input (upXY x xs y ys zs m _ _ _ _ _ _ _) <;> check_merge
      · apply change_input (upXY x xs y ys zs (z :: m) _ _ _ _ _ _ _) <;> check_merge
    split
    · apply change_input (upB x xs ys z zs m (rows ys) d _ _ _ _ _ _ _) <;> check_merge
    split
    · apply change_input (upB x xs ys z zs (y :: m) (rows ys) y.k.val _ _ _ _ _ _ _) <;> check_merge
    split
    · apply change_input (upYX x xs y ys zs m _ _ _ _ _ _ _) <;> check_merge
    · apply change_input (upYX x xs y ys zs (z :: m) _ _ _ _ _ _ _) <;> check_merge
termination_by xs.length + ys.length + zs.length
decreasing_by all_goals subst_vars; simp only [List.length_cons] <;> omega

theorem upB (x : Row) (xs ys : List Row) (z : Row) (zs m : List Row) (tmp d : Term)
    (a : Asc (x :: xs)) (b : Asc ys) (c : Asc (z :: zs)) (acc : Desc m)
    (p : Below m [x]) (r : Below m ys) (s : Edge m d z.k) :
    Done («ukeymerge3_2/11» idx x.k.val (rows xs) (pair x) (rows ys) d tmp (rows m)
      z.k.val (pair z) (rows zs)) Desc (m ++ (x :: xs) ++ ys ++ (z :: zs)) := by
  cases ys with
  | nil =>
    rw [«ukeymerge3_2/11».eq_def]
    simp only [rows_nil, le_guard, eq_guard]
    split
    · apply change_input (up1 xs z zs (x :: m) x.k.val _ _ _ _ _) <;> check_merge
    split
    · apply change_input (up2 x xs zs m _ _ _ _ _) <;> check_merge
    · apply change_input (up2 x xs zs (z :: m) _ _ _ _ _) <;> check_merge
  | cons y ys =>
    rw [«ukeymerge3_2/11».eq_def]
    simp only [rows_cons, key_of, Lynx.Except.ok_bind, le_guard, eq_guard]
    split
    · split
      · apply change_input (upA xs y ys z zs (x :: m) (rows xs) x.k.val _ _ _ _ _ _ _) <;> check_merge
      split
      · apply change_input (upXY x xs y ys zs m _ _ _ _ _ _ _) <;> check_merge
      · apply change_input (upXY x xs y ys zs (z :: m) _ _ _ _ _ _ _) <;> check_merge
    split
    · apply change_input (upB x xs ys z zs (y :: m) tmp y.k.val _ _ _ _ _ _ _) <;> check_merge
    split
    · apply change_input (upYX x xs y ys zs m _ _ _ _ _ _ _) <;> check_merge
    · apply change_input (upYX x xs y ys zs (z :: m) _ _ _ _ _ _ _) <;> check_merge
termination_by xs.length + ys.length + zs.length
decreasing_by all_goals subst_vars; simp only [List.length_cons] <;> omega

theorem upXY (x : Row) (xs : List Row) (y : Row) (ys zs m : List Row)
    (a : Asc (x :: xs)) (b : Asc (y :: ys)) (c : Asc zs) (acc : Desc m)
    (p : Below m [x]) (r : x.k ≤ y.k) (s : Below m zs) :
    Done («ukeymerge3_12_3/9» idx x.k.val (rows xs) (pair x) y.k.val (pair y) (rows ys)
      (rows m) (rows zs)) Desc (m ++ (x :: xs) ++ (y :: ys) ++ zs) := by
  cases zs with
  | nil =>
    rw [«ukeymerge3_12_3/9».eq_def]
    apply change_input (up1 xs y ys (x :: m) x.k.val _ _ _ _ _) <;> check_merge
  | cons z zs =>
    rw [«ukeymerge3_12_3/9».eq_def]
    simp only [rows_cons, key_of, Lynx.Except.ok_bind, le_guard]
    split
    · apply change_input (upA xs y ys z zs (x :: m) (rows xs) x.k.val _ _ _ _ _ _ _) <;> check_merge
    · apply change_input (upXY x xs y ys zs (z :: m) _ _ _ _ _ _ _) <;> check_merge
termination_by xs.length + ys.length + zs.length
decreasing_by all_goals subst_vars; simp only [List.length_cons] <;> omega

theorem upYX (x : Row) (xs : List Row) (y : Row) (ys zs m : List Row)
    (a : Asc (x :: xs)) (b : Asc (y :: ys)) (c : Asc zs) (acc : Desc m)
    (p : Below m [y]) (r : y.k < x.k) (s : Below m zs) :
    Done («ukeymerge3_21_3/9» idx x.k.val (rows xs) (pair x) y.k.val (pair y) (rows ys)
      (rows m) (rows zs)) Desc (m ++ (x :: xs) ++ (y :: ys) ++ zs) := by
  cases zs with
  | nil =>
    rw [«ukeymerge3_21_3/9».eq_def]
    apply change_input (up2 x xs ys (y :: m) _ _ _ _ _) <;> check_merge
  | cons z zs =>
    rw [«ukeymerge3_21_3/9».eq_def]
    simp only [rows_cons, key_of, Lynx.Except.ok_bind, le_guard]
    split
    · apply change_input (upB x xs ys z zs (y :: m) (rows ys) y.k.val _ _ _ _ _ _ _) <;> check_merge
    · apply change_input (upYX x xs y ys zs (z :: m) _ _ _ _ _ _ _) <;> check_merge
termination_by xs.length + ys.length + zs.length
decreasing_by all_goals subst_vars; simp only [List.length_cons] <;> omega
end

end UniqueKeys
