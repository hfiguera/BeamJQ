module

public import StableMerge
import all FallbackRuns

@[expose] public section

namespace Elixir.BeamJQ.IEEEPathOrderLawsTest.Fallback

open Lynx (Dispatcher Term)
open Erlang.lists

def runProjection (pick : Term → Bool) (descending : Bool) (run : Term) : List Term :=
  if descending then (project pick run).reverse else project pick run

def stackProjection (pick : Term → Bool) (descending reverseStack : Bool) : Term → List Term
  | .cons run rest =>
    let current := runProjection pick descending run
    let following := stackProjection pick descending reverseStack rest
    if reverseStack then following ++ current else current ++ following
  | _ => []

def ascendingPass : Term → Bool
  | .atom "asc" => true
  | _ => false

def reverseStackFor (descending : Bool) (orientation : Term) : Bool :=
  if ascendingPass orientation then descending else !descending

def passProjection (pick : Term → Bool) (descending : Bool) (orientation runs acc : Term) : List Term :=
  let reverseStack := reverseStackFor descending orientation
  let ready := stackProjection pick descending reverseStack runs
  let collected := stackProjection pick (!descending) (!reverseStack) acc
  if reverseStack then ready ++ collected else collected ++ ready

def StablePass (d : Dispatcher) (pick : Term → Bool) (valid : Term → Prop) (r : Relation)
    (descending : Bool) (runs acc cmp orientation out : Term) : Prop :=
  stableComparator d cmp valid r →
    Runs valid (if descending then Flip r else r) runs →
    Runs valid (if descending then r else Flip r) acc →
    (orientation = .atom "asc" ∨ orientation = .atom "desc") →
    project pick out = passProjection pick descending orientation runs acc

local macro "stable_pass" pick:ident tied:ident trans:ident : tactic =>
  `(tactic| (
    intro forward backward forwardIH backwardIH runs acc cmp orientation out evaluated obeys ready collected direction
    dsimp only at evaluated
    split at evaluated
    all_goals try contradiction
    all_goals first
      | (change Except.ok _ = Except.ok _ at evaluated
         cases evaluated
         simp [passProjection, reverseStackFor, stackProjection, runProjection])
      | (first
           | have stable := forwardIH _ _ _ _ _ evaluated obeys collected (runs_nil _ _) direction
           | have stable := backwardIH _ _ _ _ _ evaluated obeys collected (runs_nil _ _) direction
         cases orient : ascendingPass orientation <;>
           simpa [passProjection, reverseStackFor, stackProjection, runProjection, orient] using stable)
      | skip
    all_goals
      obtain ⟨merged, applied, remaining⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp evaluated
      first
      | (have good := fun h1 h2 => (forward_merge _ _ _).1 _ _ _ _ _ _ applied obeys.1 h1 h2 trivial trivial trivial
         have same := (forward_merge_stable _ $pick _ _ $tied $trans).1 _ _ _ _ _ _ applied obeys
           (by first | exact ready.1 | exact ready.2.1.1) (by first | exact ready.2.1.1 | exact ready.1)
         have stable := forwardIH _ _ _ _ _ remaining obeys ready.2.1.2.1
           (runs_cons (good (by first | exact ready.1 | exact ready.2.1.1)
             (by first | exact ready.2.1.1 | exact ready.1)) collected) direction
         simpa [passProjection, reverseStackFor, ascendingPass, stackProjection, runProjection, same,
           List.reverse_append, List.append_assoc] using stable)
      | (have good := fun h1 h2 => (backward_merge _ _ _).1 _ _ _ _ _ _ applied obeys.1 h1 h2 trivial trivial trivial
         have same := (reverse_merge_stable _ $pick _ _ $tied $trans).1 _ _ _ _ _ _ applied obeys
           (by first | exact ready.1 | exact ready.2.1.1) (by first | exact ready.2.1.1 | exact ready.1)
         have stable := backwardIH _ _ _ _ _ remaining obeys ready.2.1.2.1
           (runs_cons (good (by first | exact ready.1 | exact ready.2.1.1)
             (by first | exact ready.2.1.1 | exact ready.1)) collected) direction
         simpa [passProjection, reverseStackFor, ascendingPass, stackProjection, runProjection, same,
           List.reverse_append, List.append_assoc] using stable)
      | (have good := reverse_run _ _ _ Term.nil _ ready.1 trivial trivial applied
         have same := reverse_projection $pick _ _ _ applied
         first
         | have stable := forwardIH _ _ _ _ _ remaining obeys (runs_cons good collected) (runs_nil _ _) direction
         | have stable := backwardIH _ _ _ _ _ remaining obeys (runs_cons good collected) (runs_nil _ _) direction
         cases orient : ascendingPass orientation <;>
           simpa [passProjection, reverseStackFor, stackProjection, runProjection, orient, same] using stable)))

theorem passes_stable (d : Dispatcher) (pick : Term → Bool) (valid : Term → Prop) (r : Relation)
    (tied : sameClass pick r) (trans : keyTransitive r) :
    (∀ runs acc cmp orientation out, «fmergel/4» d runs acc cmp orientation = .ok out →
      StablePass d pick valid r false runs acc cmp orientation out) ∧
    (∀ runs acc cmp orientation out, «rfmergel/4» d runs acc cmp orientation = .ok out →
      StablePass d pick valid r true runs acc cmp orientation out) := by
  apply «fmergel/4».mutual_fixpoint_induct
    (motive_1 := fun f => ∀ runs acc cmp orientation out, f runs acc cmp orientation = .ok out →
      StablePass d pick valid r false runs acc cmp orientation out)
    (motive_2 := fun f => ∀ runs acc cmp orientation out, f runs acc cmp orientation = .ok out →
      StablePass d pick valid r true runs acc cmp orientation out)
  · exact Lynx.Except.admissible_returns4 (StablePass d pick valid r false)
  · exact Lynx.Except.admissible_returns4 (StablePass d pick valid r true)
  · stable_pass pick tied trans
  · stable_pass pick tied trans

end Elixir.BeamJQ.IEEEPathOrderLawsTest.Fallback
