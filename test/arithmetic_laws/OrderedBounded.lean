module

public import NumericForest
public import OrderedFlatten

@[expose] public section

namespace Elixir.BeamJQ.ArithmeticLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Flatten Elixir.BeamJQ.FlattenLawsTest
open Elixir.BeamJQ.DecimalInputLawsTest
open Elixir.BeamJQ.ObjectLawsTest Erlang.erlang

theorem ordered_bounded_forest (fuel : Nat) (fields : Term) (entries : List (Term × Term))
    (forest : Forest) (depth : BoundedDepth) (values : entries.map Prod.snd = forest.encode)
    (found : ∀ entry ∈ entries, «map_get/2» entry.1 fields = .ok entry.2) :
    «run/2» (flattenDispatch (fuel + 1)) (orderedObject fields (entries.map Prod.fst).reverse) depth.encode =
      .ok (flattenResult (boundedLeaves forest depth)) := by
  apply Elixir.BeamJQ.Verification.C09LawsTest.flatten_consumes_values_in_entry_order _ _ _ _ _ found
  rw [values]
  exact bounded_walk fuel forest depth

theorem ordered_numeric_forest (fuel : Nat) (fields : Term) (entries : List (Term × Term))
    (forest : Forest) (values : entries.map Prod.snd = forest.encode)
    (found : ∀ entry ∈ entries, «map_get/2» entry.1 fields = .ok entry.2)
    (depth : Term) (numeric : NumericShape depth)
    (order : Ordering) (classified : «depth_order/1» depth = .ok (.atom (orderName order)))
    (converted : DepthDouble) (decoded : order ≠ .eq → Elixir.BeamJQ.Number.«double/1» depth = .ok converted.encode) :
    «run/2» (flattenDispatch (fuel + 1)) (orderedObject fields (entries.map Prod.fst).reverse) depth =
      .ok (flattenResult (rootLeaves forest (numericFirstStep order converted))) := by
  apply Elixir.BeamJQ.Verification.C09LawsTest.flatten_consumes_values_in_entry_order _ _ _ _ _ found
  rw [values]
  exact numeric_forest_walk fuel forest depth numeric order classified converted decoded

theorem ordered_forest_with_parsed_depth (fuel : Nat) (fields : Term) (entries : List (Term × Term))
    (forest : Forest) (values : entries.map Prod.snd = forest.encode)
    (found : ∀ entry ∈ entries, «map_get/2» entry.1 fields = .ok entry.2)
    (source : Term) (binary : «is_binary/1» source = .ok Term.true)
    (accepted : Elixir.BeamJQ.Decimal.«decimal_source?/1» source = .ok Term.true) :
    ∃ spelling : DecimalSpelling, Elixir.BeamJQ.Decimal.«parse/1» source = .ok (parsedValue spelling.result) ∧
      ∀ (order : Ordering) (converted : DepthDouble),
        parsedDepthOrder spelling.digits spelling.scale (negativeSign spelling.bytes) = .atom (orderName order) →
        (order ≠ .eq → spelling.binary64 = .ok converted.encode) →
        «run/2» (flattenDispatch (fuel + 1)) (orderedObject fields (entries.map Prod.fst).reverse)
          spelling.result = .ok (flattenResult (rootLeaves forest (numericFirstStep order converted))) := by
  obtain ⟨spelling, parsed, traversal⟩ := parsed_numeric_forest_walk fuel forest source binary accepted
  refine ⟨spelling, parsed, ?_⟩
  intro order converted modeledOrder decoded
  apply Elixir.BeamJQ.Verification.C09LawsTest.flatten_consumes_values_in_entry_order _ _ _ _ _ found
  rw [values]
  exact traversal order converted modeledOrder decoded

theorem ordered_bare_float_law (fuel : Nat) (first last depth : Term)
    (required : «bounded_flatten_matches_ordered_object_values:requires/3» first last depth = .ok Term.true) :
    Lynx.apply «bounded_flatten_matches_ordered_object_values:ensures/3» Erlang.program.fun_table
      (fuel + 1) first last depth = .ok Term.true := by
  cases depth <;> simp [«bounded_flatten_matches_ordered_object_values:requires/3», «is_float/1», Term.true] at required
  rename_i value
  let z := key 122
  let a := key 97
  let b := key 98
  let forest : Forest := .array false (.leaf (.number first) .empty)
    (.array false .empty (.array true (.array false (.leaf (.number last) .empty) .empty) .empty))
  let entries : List (Term × Term) :=
    [(z, Term.list [number first]), (a, Term.nil), (b, arrayTerm [Term.list [number last]])]
  let fields := Term.map [(a, Term.nil),
    (b, arrayTerm [Term.list [number last]]), (z, Term.list [number first])]
  have loaded : ∀ entry ∈ entries, «map_get/2» entry.1 fields = .ok entry.2 := by
    intro entry member
    simp only [entries, List.mem_cons, List.mem_nil_iff, or_false] at member
    rcases member with rfl | rfl | rfl <;> rfl
  have walk := bare_float_forest_walk fuel forest value
  have array := production_flatten_visits_leaves _ _ _ _ walk
  have object := Elixir.BeamJQ.Verification.C09LawsTest.flatten_consumes_values_in_entry_order
    (fuel + 1) fields (.float value) entries _ loaded walk
  change «run/2» (flattenDispatch (fuel + 1)) (orderedObject fields (entries.map Prod.fst).reverse)
    (.float value) = _ at object
  unfold Lynx.apply «bounded_flatten_matches_ordered_object_values:ensures/3»
  change (do
    let actual ← «run/2» (flattenDispatch (fuel + 1)) (orderedObject fields (entries.map Prod.fst).reverse)
      (.float value)
    let expected ← «run/2» (flattenDispatch (fuel + 1)) (Term.list forest.encode) (.float value)
    «=:=/2» actual expected) = _
  rw [object, Lynx.Except.ok_bind, array, Lynx.Except.ok_bind]
  exact «=:=/2_self» _

end Elixir.BeamJQ.ArithmeticLawsTest
