module

public import Forward
public import Backward

@[expose] public section

namespace UniqueKeys
open Lynx (Term)
open Erlang.lists

abbrev Runs := List (List Row)
def runs (rs : Runs) := Term.list (rs.map rows)
def Ready (order : List Row → Prop) (rs : Runs) :=
  ∀ run ∈ rs, run ≠ [] ∧ order run

theorem runs_cons (xs rs) : runs (xs :: rs) = .cons (rows xs) (runs rs) := rfl
theorem runs_nil : runs [] = .nil := rfl

theorem add {order xs rs} (ne : xs ≠ []) (sorted : order xs) (rest : Ready order rs) :
    Ready order (xs :: rs) := List.forall_mem_cons.mpr ⟨⟨ne, sorted⟩, rest⟩

theorem start (order) : Ready order [] := by simp [Ready]

theorem nonempty {x xs out} (h : Same out (x :: xs)) : out ≠ [] := by
  rintro rfl
  simpa [first_nil, first_cons] using h x.k

-- OTP uses an improper list as an initial sentinel. No direct key
-- can compare equal to a cons, regardless of the row payloads.
private theorem initial (x y : Row) (k : Key) : Edge [] (.cons (pair x) (pair y)) k := by
  obtain ⟨v, h⟩ := k
  simp [Edge, matchesKey]
  rw [Term.compare_step]
  cases h <;> intro h <;> contradiction

-- A pass reduces the run count or changes direction. Give an exhausted
-- pass precedence over a fresh one and the final forward singleton.
def cost (forward : Bool) (rs acc : Runs) :=
  3 * (rs.length + acc.length) + if acc.length = 0 then (if forward then 0 else 1) else 2

-- Reversing the list of runs restores input priority on the reversed
-- side of the pass. Each individual run already contains distinct keys.
mutual
theorem ascending (rs acc : Runs) (has : rs ≠ [] ∨ acc ≠ [])
    (pending : Ready Asc rs) (done : Ready Desc acc) :
    Done («ukeymergel/3» idx (runs rs) (runs acc)) Asc (acc.reverse.flatten ++ rs.flatten) := by
  match rs, acc with
  | [], acc =>
    have ne : acc ≠ [] := by simpa using has
    rw [«ukeymergel/3».eq_def, runs_nil]
    simpa [runs_nil] using descending acc [] (.inl ne) done (start _)
  | [xs], [] =>
    exact ⟨xs, by rw [«ukeymergel/3».eq_def]; rfl, (pending xs (by simp)).2, by simp [Same]⟩
  | [xs], a :: acc =>
    obtain ⟨ne, sorted⟩ := pending xs (by simp)
    have next := descending (xs.reverse :: a :: acc) [] (.inl (by simp))
      (add (by simpa) (by simpa [Asc, Desc, List.pairwise_reverse] using sorted) done) (start _)
    rw [«ukeymergel/3».eq_def]
    change Done ((«reverse/2» (rows xs) (rows []) >>= _)) _ _
    rw [reverse_rows, List.append_nil, Lynx.Except.ok_bind]
    apply change_input next
    intro q
    simp [first_append, first_reverse xs (.inl sorted) q]
  | xs :: ys :: rest, acc =>
    obtain ⟨⟨nx, ax⟩, ⟨ny, ay⟩, tail⟩ := (show
      (xs ≠ [] ∧ Asc xs) ∧ (ys ≠ [] ∧ Asc ys) ∧ Ready Asc rest from
        by simpa only [Ready, List.forall_mem_cons] using pending)
    cases xs with
    | nil => contradiction
    | cons x xs =>
      cases rest with
      | nil =>
        cases ys with
        | nil => contradiction
        | cons y ys =>
          obtain ⟨out, merged, sorted, same⟩ :=
            up2 x xs (y :: ys) [] ax ay (by simp [Desc]) (by simp [Below]) (by simp [Below])
          have ne := nonempty (show Same out (x :: (xs ++ (y :: ys))) from same)
          have next := ascending [] (out :: acc) (.inr (by simp)) tail (add ne sorted done)
          rw [«ukeymergel/3».eq_def]
          simp only [rows_cons, rows_nil] at merged
          simp only [runs_cons, rows_cons, runs_nil, key_of, Lynx.Except.ok_bind, merged]
          apply change_input next
          intro q
          simp [first_append, same q]
      | cons zs rest =>
        obtain ⟨⟨nz, az⟩, more⟩ := List.forall_mem_cons.mp tail
        cases ys with
        | nil => contradiction
        | cons y ys =>
          cases zs with
          | nil => contradiction
          | cons z zs =>
            obtain ⟨out, merged, sorted, same⟩ :=
              upA (x :: xs) y ys z zs [] (runs acc) (.cons (pair y) (pair z))
                ax ay az (by simp [Desc]) (by simp [Below]) (initial _ _ _) (initial _ _ _)
            have ne := nonempty (show Same out (x :: (xs ++ (y :: ys) ++ (z :: zs))) from same)
            have next := ascending rest (out :: acc) (.inr (by simp)) more (add ne sorted done)
            rw [«ukeymergel/3».eq_def]
            simp only [rows_cons, rows_nil] at merged
            simp only [runs_cons, rows_cons, key_of, Lynx.Except.ok_bind, merged]
            apply change_input next
            intro q
            simp only [List.reverse_cons, List.flatten_append, List.flatten_cons, List.flatten_nil,
              List.append_nil, List.nil_append, first_append, same q, Option.or_assoc]
termination_by cost true rs acc
decreasing_by all_goals simp [cost, *] <;> first | omega | (split <;> omega)

theorem descending (rs acc : Runs) (has : rs ≠ [] ∨ acc ≠ [])
    (pending : Ready Desc rs) (done : Ready Asc acc) :
    Done («rukeymergel/3» idx (runs rs) (runs acc)) Asc (rs.reverse.flatten ++ acc.flatten) := by
  match rs, acc with
  | [], acc =>
    have ne : acc ≠ [] := by simpa using has
    rw [«rukeymergel/3».eq_def, runs_nil]
    simpa [runs_nil] using ascending acc [] (.inl ne) done (start _)
  | [[]], _ => exact ((pending [] (by simp)).1 rfl).elim
  | [x :: xs], acc =>
    let whole := x :: xs
    obtain ⟨ne, sorted⟩ := pending whole (by simp [whole])
    have next := ascending (whole.reverse :: acc) [] (.inl (by simp))
      (add (by simp) (by simpa [Asc, Desc, List.pairwise_reverse] using sorted) done) (start _)
    rw [«rukeymergel/3».eq_def]
    simp only [runs_cons, runs_nil, rows_cons]
    have rev := reverse_rows whole []
    simp only [whole, rows_cons, rows_nil, List.append_nil] at rev
    rw [rev, Lynx.Except.ok_bind]
    apply change_input next
    intro q
    simp [← show whole = x :: xs from rfl, first_append, first_reverse whole (.inr sorted) q]
  | zs :: ys :: rest, acc =>
    obtain ⟨⟨nz, az⟩, ⟨ny, ay⟩, tail⟩ := (show
      (zs ≠ [] ∧ Desc zs) ∧ (ys ≠ [] ∧ Desc ys) ∧ Ready Desc rest from
        by simpa only [Ready, List.forall_mem_cons] using pending)
    cases zs with
    | nil => contradiction
    | cons z zs =>
      cases rest with
      | nil =>
        cases ys with
        | nil => contradiction
        | cons y ys =>
          obtain ⟨out, merged, sorted, same⟩ :=
            down1 (y :: ys) z zs [] ay az (by simp [Asc]) (by simp [Below]) (by simp [Below])
          have ne := nonempty (show Same out (y :: (ys ++ (z :: zs))) from same)
          have next := descending [] (out :: acc) (.inr (by simp)) tail (add ne sorted done)
          rw [«rukeymergel/3».eq_def]
          simp only [rows_cons, rows_nil] at merged
          simp only [runs_cons, rows_cons, runs_nil, key_of, Lynx.Except.ok_bind, merged]
          apply change_input next
          intro q
          simp only [List.reverse_cons, List.flatten_append, List.flatten_cons, List.flatten_nil,
            List.append_nil, List.nil_append, first_append, same q, Option.or_assoc]
      | cons xs rest =>
        obtain ⟨⟨nx, ax⟩, more⟩ := List.forall_mem_cons.mp tail
        cases ys with
        | nil => contradiction
        | cons y ys =>
          obtain ⟨out, merged, sorted, same⟩ :=
            downA xs y ys z zs [] (runs acc) .nil ax ay az (by simp [Asc]) (by simp [Below])
              (by simp [Below]) (by simp [Below])
          have ne : out ≠ [] := by
            cases xs with
            | nil => contradiction
            | cons x xs =>
              exact nonempty (show Same out (x :: (xs ++ (y :: ys) ++ (z :: zs))) from same)
          have next := descending rest (out :: acc) (.inr (by simp)) more (add ne sorted done)
          rw [«rukeymergel/3».eq_def]
          simp only [rows_nil] at merged
          simp only [runs_cons, rows_cons, key_of, Lynx.Except.ok_bind, merged]
          apply change_input next
          intro q
          simp only [List.reverse_cons, List.flatten_append, List.flatten_cons, List.flatten_nil,
            List.append_nil, List.nil_append, first_append, same q, Option.or_assoc]
termination_by cost false rs acc
decreasing_by all_goals simp [cost, *] <;> first | omega | (split <;> omega)
end

end UniqueKeys
