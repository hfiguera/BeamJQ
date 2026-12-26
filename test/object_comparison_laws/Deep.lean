module

public import Ordered

@[expose] public section

namespace Elixir.BeamJQ.ObjectComparisonLawsTest

open Lynx (Term)
open Elixir.BeamJQ.IEEEPathOrderLawsTest (NumericOrder integerOrder mixedOrder)
open Elixir.BeamJQ.Comparison
open Erlang.erlang

variable {α : Type}

theorem rank_tree (m : NumericOrder α) (a : Tree α) :
    «rank/1» (a.encode m) = .ok (.integer a.rank) := by
  cases a <;> rw [Tree.encode]
  case number n => exact m.rank n
  case array tag items => cases tag <;> cases items <;> rfl
  case obj ks fs => cases ks <;> rfl
  all_goals rfl

private theorem rank_order (a b : Int) :
    «order/2» (.integer a) (.integer b) = .ok (orderAtom (compare a b)) := by
  unfold «order/2»
  by_cases equal : a = b
  · subst b; simp [«=:=/2», orderAtom, eqOrder]
  by_cases lower : a < b
  · simp [«=:=/2», «</2_integers», Ne.symm equal, lower, Term.true, Term.false,
      orderAtom, Int.compare_eq_lt.mpr lower]
  · have greater : b < a := by omega
    simp [«=:=/2», «</2_integers», Ne.symm equal, lower, Term.false,
      orderAtom, Int.compare_eq_gt.mpr greater]

private theorem level (m : NumericOrder α) (d : Nat) (fits : d ≤ 10000)
    (child : Child α) (rule : Agrees m (d+1) child) : Agrees m d (layer m child d) := by
  intro a b
  by_cases same : a.rank = b.rank
  · have dispatch := comparison_dispatch _ _ _ d (rank_tree m a)
      (show «rank/1» (b.encode m) = .ok (.integer a.rank) by rw [rank_tree, same]) (by omega)
    cases a <;> cases b <;> simp only [Tree.rank] at same <;> try contradiction
    case obj.obj ks l js r =>
      rw [Tree.encode, Tree.encode]
      exact objects_order d rule l r ks js
    case string.string s t =>
      rw [Tree.encode, Tree.encode]
      exact binary_key_compare s t d (by omega)
    all_goals rw [dispatch, «same_type/5».eq_def]
    case number.number x y =>
      rw [Tree.encode, Tree.encode]
      exact m.compares x y
    case array.array a xs b ys =>
      have read (tag : Bool) (vs : List (Tree α)) :
          «items/1» ((Tree.array tag vs).encode m) = .ok (.list (vs.map (Tree.encode m))) := by
        rw [Tree.encode]; cases tag <;> cases vs <;> rfl
      simp [Tree.rank, «shared_container?/3», orderMode, read, «+/2_integers»]
      simpa only [Int.natCast_add, Int.natCast_one, orderMode, layer] using scan_arrays rule xs ys
    all_goals rfl
  · have apart : layer m child d a b = orderAtom (compare a.rank b.rank) := by
      cases a <;> cases b <;> first | rfl | exact (same rfl).elim
    have bound : ¬ (d : Int) > 10000 := by omega
    rw [apart, «compare/4».eq_def]
    have differentMode : «/=/2» orderMode (.atom "unbounded") = .ok Term.true := rfl
    simp [differentMode, «>/2_integers», bound, rank_tree, «==/2_integers», same,
      rank_order, Term.true, Term.false]

theorem recursive_order (m : NumericOrder α) (d n : Nat) (budget : d + n = 10001) :
    Agrees m d (reference m n) := by
  induction n generalizing d with
  | zero =>
    intro a b
    exact past_limit _ _ _ (by omega)
  | succ n ih =>
    rw [reference, show 10000 - n = d by omega]
    exact level m d (by omega) _ (ih (d+1) (by omega))

theorem bounded_order (m : NumericOrder α) (a b : Tree α) :
    «compare_bounded/2» (a.encode m) (b.encode m) = .ok (reference m 10001 a b) :=
  recursive_order m 0 10001 rfl a b

end Elixir.BeamJQ.ObjectComparisonLawsTest
