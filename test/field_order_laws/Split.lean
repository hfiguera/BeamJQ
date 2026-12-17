module

public import Passes

@[expose] public section

namespace UniqueKeys
open Lynx (Term)
open Erlang.lists

set_option maxHeartbeats 2000000

theorem merge_runs (rs : Runs) (has : rs ≠ []) (ready : Ready Desc rs) :
    Done («rukeymergel/3» idx (runs rs) .nil) Asc rs.reverse.flatten := by
  simpa [runs_nil] using descending rs [] (.inl has) ready (start _)

private theorem empty_guard (r : List Row) (a b : Unit → Call) :
    Lynx.Except.guard (Erlang.erlang.«==/2» (rows r) .nil) a b =
      if r.isEmpty then a () else b () := by
  cases r with
  | nil => rfl
  | cons x xs =>
    simp only [rows_cons, Erlang.erlang.«==/2», Term.equal_iff]
    rw [Term.compare_step]
    rfl

macro "split_first" : tactic => `(tactic|
  (intro q
   simp only [List.reverse_cons, List.flatten_append, List.flatten_cons, List.flatten_nil,
     List.reverse_nil, List.append_nil, List.nil_append, first_cons, first_append, first_nil,
     Option.none_or, Option.or_none, Option.or_assoc, choose]
   simp only [Asc, Desc, List.pairwise_cons, List.forall_mem_cons, matches_val] at *
   grind (splits := 24) only [= first_none]))

macro "check_split" : tactic => `(tactic|
  first | assumption | (unfold Same; first | exact fun _ => rfl | split_first) | ordered)

-- The open ascending run is stored backwards. Its entries have distinct
-- keys, so reading it backwards still picks the same first row per key.
mutual
theorem rising (x y : Row) (rest r : List Row) (rs : Runs)
    (sorted : Desc (y :: x :: r)) (ready : Ready Desc rs) :
    Done («ukeysplit_1/8» idx (pair x) x.k.val (pair y) y.k.val (rows rest) (rows r) (runs rs))
      Asc (rs.reverse.flatten ++ (y :: x :: r) ++ rest) := by
  cases rest with
  | nil =>
    rw [«ukeysplit_1/8».eq_def]
    apply change_input (merge_runs ((y :: x :: r) :: rs) (by simp) (add (by simp) sorted ready))
    simp [Same]
  | cons z rest =>
    rw [«ukeysplit_1/8».eq_def]
    simp only [rows_cons, key_of, Lynx.Except.ok_bind, eq_guard, matches_val, lt_guard, empty_guard]
    split
    · apply change_input (rising x y rest r rs sorted ready); split_first
    split
    · apply change_input (rising y z rest (x :: r) rs _ ready) <;> check_split
    split
    · apply change_input (rising x y rest r rs sorted ready); split_first
    split
    · apply change_input (rising z y rest (x :: r) rs _ ready) <;> check_split
    split
    · have empty : r = [] := by simpa using (by assumption : r.isEmpty = true)
      subst r
      apply change_input (rising x y rest [z] rs _ ready) <;> check_split
    · apply change_input (pending x y z rest r rs sorted ready _) <;> check_split
termination_by rest.length

-- A key below the two current candidates can seed the next run.
-- All previous runs keep priority, even if this seed duplicates a key.
theorem pending (x y s : Row) (rest r : List Row) (rs : Runs)
    (sorted : Desc (y :: x :: r)) (ready : Ready Desc rs) (small : s.k < x.k) :
    Done («ukeysplit_1_1/10» idx (pair x) x.k.val (pair y) y.k.val (rows rest) (rows r)
      (runs rs) (pair s) s.k.val) Asc (rs.reverse.flatten ++ (y :: x :: r) ++ (s :: rest)) := by
  have closed := add (by simp) sorted ready
  cases rest with
  | nil =>
    rw [«ukeysplit_1_1/10».eq_def]
    apply change_input (merge_runs ([s] :: (y :: x :: r) :: rs) (by simp)
      (add (by simp) (by simp [Desc]) closed))
    simp [Same]
  | cons z rest =>
    rw [«ukeysplit_1_1/10».eq_def]
    simp only [rows_cons, key_of, Lynx.Except.ok_bind, eq_guard, matches_val, lt_guard]
    split
    · apply change_input (pending x y s rest r rs sorted ready small); split_first
    split
    · apply change_input (pending y z s rest (x :: r) rs _ ready _) <;> check_split
    split
    · apply change_input (pending x y s rest r rs sorted ready small); split_first
    split
    · apply change_input (pending z y s rest (x :: r) rs _ ready _) <;> check_split
    split
    · apply change_input (pending x y s rest r rs sorted ready small); split_first
    split
    · apply change_input (rising s z rest [] ((y :: x :: r) :: rs) _ closed) <;> check_split
    · apply change_input (rising z s rest [] ((y :: x :: r) :: rs) _ closed) <;> check_split
termination_by rest.length
end

theorem falling (y : Row) (rest r : List Row) (sorted : Asc (y :: r)) (ne : r ≠ []) :
    Done («ukeysplit_2/5» idx (pair y) y.k.val (rows rest) (rows r)) Asc (y :: r ++ rest) := by
  cases rest with
  | nil => exact ⟨_, by rw [«ukeysplit_2/5».eq_def]; rfl, sorted, by simp [Same]⟩
  | cons z rest =>
    rw [«ukeysplit_2/5».eq_def]
    simp only [rows_cons, key_of, Lynx.Except.ok_bind, eq_guard, matches_val, lt_guard]
    split
    · apply change_input (falling y rest r sorted ne); split_first
    split
    · have rev := reverse_rows r []
      simp only [rows_nil, List.append_nil] at rev
      rw [rev, Lynx.Except.ok_bind]
      have asc : Asc r := (List.pairwise_cons.mp sorted).2
      apply change_input (rising y z rest [] [r.reverse] (by ordered)
        (add (by simpa) (by simpa [Asc, Desc, List.pairwise_reverse] using asc) (start _)))
      intro q
      simp only [List.reverse_cons, List.reverse_nil, List.flatten_cons, List.flatten_nil,
        List.append_nil, List.nil_append, first_append, first_reverse r (.inl asc) q,
        first_cons, first_nil, choose]
      simp only [Asc, List.pairwise_cons] at *
      grind only [= first_none]
    · apply change_input (falling z rest (y :: r) _ (by simp)) <;> check_split

theorem leading (x : Row) (rest : List Row) :
    Done («ukeysort_1/4» idx (pair x) x.k.val (rows rest)) Asc (x :: rest) := by
  cases rest with
  | nil => exact ⟨[x], by rw [«ukeysort_1/4».eq_def]; rfl, by simp [Asc], fun _ => rfl⟩
  | cons y rest =>
    rw [«ukeysort_1/4».eq_def]
    simp only [rows_cons, key_of, Lynx.Except.ok_bind, eq_guard, matches_val, lt_guard]
    split
    · apply change_input (leading x rest); split_first
    split
    · apply change_input (rising x y rest [] [] _ (start _)) <;> check_split
    · apply change_input (falling y rest [x] _ (by simp)) <;> check_split


private theorem index_guard (a b : Unit → Call) :
    Lynx.Except.guard (do
      let positive ← Erlang.erlang.«>/2» (.integer 1) (.integer 0)
      Erlang.erlang.«and/2» (.atom "true") positive) a b = a () := by rfl

macro "open_sort" : tactic => `(tactic|
  (rw [«ukeysort/2»]
   simp only [rows_cons, rows_nil, idx, index_guard]
   simp only [show Term.integer 1 = idx from rfl, key_of,
     Lynx.Except.ok_bind, eq_guard, lt_guard, le_guard]
   split))

-- Total correctness of the translated OTP function, including the
-- specialized paths for short lists and initial ties.
theorem unique_sort (input : List Row) :
    Done («ukeysort/2» idx (rows input)) Asc input := by
  match input with
  | [] => exact ⟨[], rfl, by simp [Asc], fun _ => rfl⟩
  | [x] => exact ⟨[x], rfl, by simp [Asc], fun _ => rfl⟩
  | [x, y] =>
    open_sort
    · apply change_input (leading x []); split_first
    split
    · exact ⟨[x, y], rfl, by ordered, fun _ => rfl⟩
    · exact ⟨[y, x], rfl, by ordered, by split_first⟩
  | [x, y, z] =>
    open_sort
    · apply change_input (leading x [z]); split_first
    split
    · split
      · exact ⟨[x, y], rfl, by ordered, by split_first⟩
      split
      · exact ⟨[x, y, z], rfl, by ordered, fun _ => rfl⟩
      split
      · exact ⟨[x, y], rfl, by ordered, by split_first⟩
      split
      · exact ⟨[x, z, y], rfl, by ordered, by split_first⟩
      · exact ⟨[z, x, y], rfl, by ordered, by split_first⟩
    · split
      · exact ⟨[y, x], rfl, by ordered, by split_first⟩
      split
      · exact ⟨[y, x, z], rfl, by ordered, by split_first⟩
      split
      · exact ⟨[y, x], rfl, by ordered, by split_first⟩
      split
      · exact ⟨[y, z, x], rfl, by ordered, by split_first⟩
      · exact ⟨[z, y, x], rfl, by ordered, by split_first⟩
  | x :: y :: z :: w :: rest =>
    open_sort
    · apply change_input (leading x (z :: w :: rest)); split_first
    split
    · apply change_input (rising x y (z :: w :: rest) [] [] _ (start _)) <;> check_split
    · apply change_input (falling y (z :: w :: rest) [x] _ (by simp)) <;> check_split

end UniqueKeys
