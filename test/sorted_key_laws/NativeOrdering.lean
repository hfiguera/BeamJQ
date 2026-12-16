module

public import NativeRuns
public import Coverage

@[expose] public section

namespace Elixir.BeamJQ.ObjectLawsTest

open Lynx (Term Exception)
open Erlang.erlang Erlang.beamjq_otp_lists
open Erlang.lists («reverse/2»)

set_option maxHeartbeats 450000

private theorem before_reversed (a b : Term) :
    (termOrder a b).isGE = (termOrder b a).isLE := by
  have swapped : termOrder a b = (termOrder b a).swap := Term.compare_swap a b
  rw [swapped]
  generalize termOrder b a = order
  cases order <;> rfl

private theorem guard_after (a b : Term) (yes no : Unit → Except Exception Term) :
    Lynx.Except.guard («>=/2» a b) yes no = if before b a then yes () else no () := by
  have comparison : «>=/2» a b = .ok (if before b a then Term.true else Term.false) := by
    unfold «>=/2» before
    change Except.ok (if (termOrder a b).isGE then Term.true else Term.false) = _
    rw [before_reversed]
    rfl
  rw [comparison]
  by_cases accepted : before b a <;> simp [accepted, Term.true, Term.false]

private theorem guard_greater (a b : Term) (yes no : Unit → Except Exception Term) :
    Lynx.Except.guard («>/2» a b) yes no = if before a b then no () else yes () := by
  have comparison : «>/2» a b = .ok (if before a b then Term.false else Term.true) := by
    unfold «>/2» before
    change Except.ok (if (termOrder a b).isGT then Term.true else Term.false) = _
    have flags (order : Ordering) :
        (if order.isGT then Term.true else Term.false) =
          (if order.isLE then Term.false else Term.true) := by cases order <;> rfl
    rw [flags]
    rfl
  rw [comparison]
  by_cases accepted : before a b <;> simp [accepted, Term.true, Term.false]

private theorem guard_less (a b : Term) (yes no : Unit → Except Exception Term) :
    Lynx.Except.guard («</2» a b) yes no = if before b a then no () else yes () := by
  have comparison : «</2» a b = .ok (if before b a then Term.false else Term.true) := by
    unfold «</2» before
    have swapped : termOrder a b = (termOrder b a).swap := Term.compare_swap a b
    change Except.ok (if (termOrder a b).isLT then Term.true else Term.false) = _
    rw [swapped]
    have flags (order : Ordering) :
        (if order.swap.isLT then Term.true else Term.false) =
          (if order.isLE then Term.false else Term.true) := by cases order <;> rfl
    rw [flags]
    rfl
  rw [comparison]
  by_cases accepted : before b a <;> simp [accepted, Term.true, Term.false]

private theorem guard_tied (a b : Term) (yes no : Unit → Except Exception Term) :
    Lynx.Except.guard («==/2» a b) yes no =
      if termOrder a b = .eq then yes () else no () := by
  have comparison : «==/2» a b = .ok (if termOrder a b = .eq then Term.true else Term.false) := by
    simp only [«==/2», termOrder, Term.equal_eq_decide, decide_eq_true_eq]
    rfl
  rw [comparison]
  by_cases same : termOrder a b = .eq <;> simp [same, Term.true, Term.false]

private theorem tied_before (a b : Term) (same : termOrder a b = .eq) : before a b := by
  unfold before
  rw [same]
  rfl

private theorem tied_after (a b : Term) (same : termOrder a b = .eq) : before b a := by
  have swapped : termOrder b a = (termOrder a b).swap := Term.compare_swap b a
  simp [before, swapped, same]

private theorem push_run (r : Relation) (head tail : Term) :
    run r tail → edge r (.cons head .nil) tail → run r (.cons head tail) := And.intro

private theorem push_runs (r : Relation) (head tail : Term) :
    run r head → runs r tail → runs r (.cons head tail) := And.intro

private theorem reverse_stack (input acc out : Term) (r : Relation)
    (evaluated : «reverse/2» input acc = .ok out) :
    runs r input → runs r acc → runs r out :=
  fun inputRuns outputRuns => reverse_runs r input acc out inputRuns outputRuns evaluated

private def splitRun (r : Relation) (x y _ runTail completed out : Term) : Prop :=
  run r (.cons y (.cons x runTail)) → runs r completed → run before out

private def splitPending (r : Relation) (x y tail runTail completed _ out : Term) : Prop :=
  splitRun r x y tail runTail completed out

local macro "run_in_order" : tactic =>
  `(tactic| (
    repeat' (first
      | assumption
      | (guard_target = True; trivial)
      | (guard_target = run _ .nil; trivial)
      | (guard_target = runs _ .nil; trivial)
      | (guard_target = edge _ (.cons _ _) .nil; trivial)
      | apply push_runs
      | apply push_run
      | (simp only [edge, Flip]; solve_by_elim [before_trans, reverse_of_not_before, tied_before, tied_after])
      | solve_by_elim [before_trans, reverse_of_not_before, tied_before, tied_after])))

local macro "split_order" pending:ident* : tactic =>
  `(tactic| (
    intro first next firstIH nextIH x y tail runTail completed $pending* out evaluated current completedOrder
    dsimp only at evaluated
    simp only [guard_after, guard_greater] at evaluated
    repeat' (first
      | split at evaluated
      | contradiction)
    all_goals try simp_all only [Term.cons.injEq]
    all_goals try contradiction
    all_goals try subst_vars
    all_goals
      first
      | apply firstIH _ _ _ _ _ _ evaluated
      | apply nextIH _ _ _ _ _ _ _ evaluated
      | apply merge_passes_order.1 _ _ _ evaluated
      | apply merge_passes_order.2 _ _ _ evaluated
      | (obtain ⟨reversed, rotation, merged⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp evaluated
         apply merge_passes_order.1 _ _ _ merged
         · apply reverse_stack _ _ _ before rotation
           · exact completedOrder
           · run_in_order
         · trivial)
    all_goals
      have xTail := current.1
      have oldTail := current.1.1
      have heads := current.2
      have boundary := current.1.2
      simp only [edge, Flip] at heads
      run_in_order))

private theorem split_ascending_order :
    (∀ x y tail runTail completed out, «split_1/5» x y tail runTail completed = .ok out →
      splitRun (Flip before) x y tail runTail completed out) ∧
    (∀ x y tail runTail completed pending out, «split_1_1/6» x y tail runTail completed pending = .ok out →
      splitPending (Flip before) x y tail runTail completed pending out) := by
  apply «split_1/5».mutual_fixpoint_induct
    (motive_1 := fun f => ∀ x y tail runTail completed out, f x y tail runTail completed = .ok out →
      splitRun (Flip before) x y tail runTail completed out)
    (motive_2 := fun f => ∀ x y tail runTail completed pending out, f x y tail runTail completed pending = .ok out →
      splitPending (Flip before) x y tail runTail completed pending out)
  · exact Lynx.Except.admissible_returns5 (splitRun (Flip before))
  · exact Lynx.Except.admissible_returns6 (splitPending (Flip before))
  · split_order
  · split_order pending

private theorem split_descending_order :
    (∀ x y tail runTail completed out, «split_2/5» x y tail runTail completed = .ok out →
      splitRun before x y tail runTail completed out) ∧
    (∀ x y tail runTail completed pending out, «split_2_1/6» x y tail runTail completed pending = .ok out →
      splitPending before x y tail runTail completed pending out) := by
  apply «split_2/5».mutual_fixpoint_induct
    (motive_1 := fun f => ∀ x y tail runTail completed out, f x y tail runTail completed = .ok out →
      splitRun before x y tail runTail completed out)
    (motive_2 := fun f => ∀ x y tail runTail completed pending out, f x y tail runTail completed pending = .ok out →
      splitPending before x y tail runTail completed pending out)
  · exact Lynx.Except.admissible_returns5 (splitRun before)
  · exact Lynx.Except.admissible_returns6 (splitPending before)
  · split_order
  · split_order pending

private def equalPrefix (x _ acc out : Term) : Prop :=
  run (Flip before) (.cons x acc) → run before out

private theorem equal_prefix_order :
    ∀ x tail acc out, «sort_1/3» x tail acc = .ok out → equalPrefix x tail acc out := by
  apply «sort_1/3».fixpoint_induct
    (motive := fun f => ∀ x tail acc out, f x tail acc = .ok out → equalPrefix x tail acc out)
  · exact Lynx.Except.admissible_returns3 equalPrefix
  intro again ih x tail acc out evaluated current
  dsimp only at evaluated
  simp only [guard_tied, guard_less] at evaluated
  repeat' (first
    | split at evaluated
    | contradiction)
  all_goals try simp_all only [Term.cons.injEq]
  all_goals try contradiction
  all_goals try subst_vars
  all_goals
    first
    | apply ih _ _ _ _ evaluated
    | apply split_ascending_order.1 _ _ _ _ _ _ evaluated
    | (apply reverse_run (Flip before) _ _ _ _ _ evaluated
       · exact ⟨trivial, trivial⟩
       · exact current)
    | (obtain ⟨reversed, reversedOk, divided⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp evaluated
       apply split_descending_order.1 _ _ _ _ _ _ divided
       · run_in_order
       · exact ⟨reverse_run (Flip before) _ .nil _ trivial
           (ready_from_empty _ _ current.1) reversedOk, trivial⟩)
  all_goals run_in_order

theorem native_sort_returns_order (input : List Term) (output : Term)
    (evaluated : «sort/1» (.list input) = .ok output) : run before output := by
  rcases input with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, tail⟩⟩⟩⟩
  all_goals
    simp only [Term.list, «sort/1», guard_before, guard_tied] at evaluated
    repeat' split at evaluated
  all_goals
    first
    | (change Except.ok _ = Except.ok _ at evaluated
       have same := Except.ok.inj evaluated
       subst output
       try simp only [Term.list])
    | apply equal_prefix_order _ _ _ _ evaluated
    | apply split_ascending_order.1 _ _ _ _ _ _ evaluated
    | apply split_descending_order.1 _ _ _ _ _ _ evaluated
  all_goals run_in_order

private theorem ordered_list (r : Relation) (trans : ∀ a b c, r a b → r b c → r a c) (ls : List Term)
    (ordered : run r (.list ls)) : ls.Pairwise r := by
  induction ls with
  | nil => exact .nil
  | cons head tail ih =>
    refine .cons ?_ (ih ordered.1)
    intro item member
    cases tail with
    | nil => cases member
    | cons next remaining =>
      have boundary : r head next := ordered.2
      rcases List.mem_cons.mp member with rfl | later
      · exact boundary
      · exact trans _ _ _ boundary ((List.pairwise_cons.mp (ih ordered.1)).1 item later)

theorem object_keys_sort_and_preserve_field_names (object : Term) (entries : List (Term × Term))
    (isMap : «is_map/1» object = .ok Term.true)
    (lookup : Elixir.BeamJQ.Object.«fields/1» object = .ok (.map entries)) (sorted : List Term)
    (evaluated : Elixir.BeamJQ.Value.«keys/1» object = .ok (keyArray sorted)) :
    sorted.Perm (exposedKeys entries) ∧ sorted.Pairwise before := by
  refine ⟨object_keys_preserve_field_names object entries isMap lookup sorted evaluated, ?_⟩
  rw [production_keys_uses_native_sort object entries isMap lookup] at evaluated
  obtain ⟨out, result, shape⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp evaluated
  simp [keyArray] at shape
  subst out
  simp only [Erlang.lists.«sort/1», Term.properList?_list, Except.ok.injEq] at result
  have same := congrArg Term.properList? result
  simp only [Term.properList?_list, Option.some.injEq] at same
  rw [← same]
  exact Term.ascending_sort _

end Elixir.BeamJQ.ObjectLawsTest
