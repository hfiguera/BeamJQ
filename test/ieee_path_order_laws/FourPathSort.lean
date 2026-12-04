module

public import Erlang.lists

@[expose] public section

namespace Elixir.BeamJQ.IEEEPathOrderLawsTest

open Lynx (Term Dispatcher)
open Erlang.lists

def picks {α : Type} : List α → List (α × List α)
  | [] => []
  | head :: rest => (head, rest) :: (picks rest).map (fun (item, others) => (item, head :: others))

private theorem pick_present {α : Type} {item : α} {canonical : List α} (inList : item ∈ canonical) :
    ∃ others, (item, others) ∈ picks canonical ∧ canonical.Perm (item :: others) := by
  induction canonical with
  | nil => cases inList
  | cons head tail ih =>
    rcases List.mem_cons.mp inList with same | member
    · subst head
      exact ⟨tail, by simp [picks], .refl _⟩
    · obtain ⟨others, selected, moved⟩ := ih member
      refine ⟨head :: others, ?_, (moved.cons head).trans (.swap _ _ _)⟩
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(item, others), selected, rfl⟩)

def permutations {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | fuel + 1, canonical =>
    (picks canonical).flatMap fun (item, others) => (permutations fuel others).map (item :: ·)

theorem permutation_present {α : Type} {input canonical : List α} (moved : input.Perm canonical) :
    input ∈ permutations input.length canonical := by
  induction input generalizing canonical with
  | nil => simp [permutations]
  | cons item remaining ih =>
    obtain ⟨others, selected, movedHead⟩ := pick_present (moved.mem_iff.mp List.mem_cons_self)
    have movedRest := (moved.trans movedHead).cons_inv
    exact List.mem_flatMap.mpr ⟨(item, others), selected, List.mem_map.mpr ⟨remaining, ih movedRest, rfl⟩⟩

macro "cases_four_permutation " input:ident " using " permuted:ident : tactic =>
  `(tactic| (
    have enumerated := permutation_present $permuted
    have size := List.Perm.length_eq $permuted
    rw [size] at enumerated
    simp only [List.length_cons, List.length_nil, permutations, picks, List.flatMap_cons, List.flatMap_nil,
      List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at enumerated
    rcases enumerated with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals subst $input))

-- Check every input order through the translated OTP sorter. Entries themselves
-- are opaque, so all that matters here is how the comparator orders them.
set_option maxHeartbeats 3000000 in
theorem sorts_four_distinct_paths (dispatch : Dispatcher) (cmp : Term) (input : List Term)
    (a b c d : Term) (permuted : input.Perm [a, b, c, d])
    (ab : dispatch.pure cmp #[a,b] = .ok Term.true)
    (ac : dispatch.pure cmp #[a,c] = .ok Term.true)
    (ad : dispatch.pure cmp #[a,d] = .ok Term.true)
    (bc : dispatch.pure cmp #[b,c] = .ok Term.true)
    (bd : dispatch.pure cmp #[b,d] = .ok Term.true)
    (cd : dispatch.pure cmp #[c,d] = .ok Term.true)
    (ba : dispatch.pure cmp #[b,a] = .ok Term.false)
    (ca : dispatch.pure cmp #[c,a] = .ok Term.false)
    (da : dispatch.pure cmp #[d,a] = .ok Term.false)
    (cb : dispatch.pure cmp #[c,b] = .ok Term.false)
    (db : dispatch.pure cmp #[d,b] = .ok Term.false)
    (dc : dispatch.pure cmp #[d,c] = .ok Term.false) :
    «sort/2» dispatch cmp (Term.list input) = .ok (Term.list [a, b, c, d]) := by
  cases_four_permutation input using permuted <;>
    simp only [Term.list, «sort/2», «fsplit_1/6», «fsplit_1_1/7», «fsplit_2/6», «fsplit_2_1/7»,
      «fmergel/4», «rfmergel/4», «fmerge2_1/5», «fmerge2_2/5», «rfmerge2_1/5», «rfmerge2_2/5»,
      «reverse/2», Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind, Term.true, Term.false,
      ab, ac, ad, bc, bd, cd, ba, ca, da, cb, db, dc, Erlang.erlang.«==/2», Lynx.Except.guard_wf] <;> rfl

end Elixir.BeamJQ.IEEEPathOrderLawsTest
