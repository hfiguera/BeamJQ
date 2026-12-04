module

public import Observation
import all Init.Data.List.Sort.Basic
public import Init.Data.List.Sort.Lemmas

@[expose] public section

namespace Elixir.BeamJQ.ObjectDeletionLawsTest

open Lynx (Term Exception)
open Erlang.erlang
open Elixir.BeamJQ.PathOrder

def sortFlag (b : Bool) : Term := if b then Term.true else Term.false

section

attribute [local instance] boolRelToRel

variable {α : Type} (encode : α → Term) (le : α → α → Bool)

def encoded (xs : List α) : Term := Term.list (xs.map encode)

def encodedRuns (runs : List (List α)) : Term := Term.list (runs.map (encoded encode))

@[simp] theorem encoded_cons (item : α) (rest : List α) :
    encoded encode (item :: rest) = .cons (encode item) (encoded encode rest) := rfl

@[simp] theorem encoded_runs_cons (run : List α) (rest : List (List α)) :
    encodedRuns encode (run :: rest) = .cons (encoded encode run) (encodedRuns encode rest) := rfl

def mergePairs : List (List α) → List (List α)
  | left :: right :: rest => left.merge right le :: mergePairs rest
  | runs => runs

private theorem merge_model (left right : List α)
    (compare : ∀ a ∈ left, ∀ b ∈ right, «before?/2» (encode a) (encode b) = .ok (sortFlag (le a b))) :
    «merge/2» (encoded encode left) (encoded encode right) =
      .ok (encoded encode (left.merge right le)) := by
  induction left generalizing right with
  | nil => unfold «merge/2»; simp [encoded]
  | cons a left ihLeft =>
    induction right with
    | nil => unfold «merge/2»; simp [encoded]
    | cons b right ihRight =>
      have checked := compare a List.mem_cons_self b List.mem_cons_self
      have dropLeft : ∀ x ∈ left, ∀ y ∈ b :: right, «before?/2» (encode x) (encode y) = .ok (sortFlag (le x y)) :=
        fun x hx y hy => compare x (List.mem_cons_of_mem _ hx) y hy
      have dropRight : ∀ x ∈ a :: left, ∀ y ∈ right, «before?/2» (encode x) (encode y) = .ok (sortFlag (le x y)) :=
        fun x hx y hy => compare x hx y (List.mem_cons_of_mem _ hy)
      change «merge/2» (.cons (encode a) (encoded encode left)) (.cons (encode b) (encoded encode right)) = _
      unfold «merge/2»
      cases precedes : le a b
      · have result := ihRight dropRight
        simp only [encoded_cons] at result
        simp [checked, precedes, result, sortFlag, Term.false]
      · have result := ihLeft (b :: right) dropLeft
        simp only [encoded_cons] at result
        simp [checked, precedes, result, sortFlag, Term.true]

private theorem pairs_model (runs : List (List α))
    (compare : ∀ a ∈ runs.flatten, ∀ b ∈ runs.flatten, «before?/2» (encode a) (encode b) = .ok (sortFlag (le a b))) :
    «merge_pairs/1» (encodedRuns encode runs) = .ok (encodedRuns encode (mergePairs le runs)) := by
  match runs with
  | [] => unfold «merge_pairs/1»; rfl
  | [single] => unfold «merge_pairs/1»; rfl
  | left :: right :: rest =>
    have compared : ∀ a ∈ left, ∀ b ∈ right,
        «before?/2» (encode a) (encode b) = .ok (sortFlag (le a b)) := by
      intro a ha b hb
      exact compare a (by simp [ha]) b (by simp [hb])
    have remaining : ∀ a ∈ rest.flatten, ∀ b ∈ rest.flatten,
        «before?/2» (encode a) (encode b) = .ok (sortFlag (le a b)) := by
      intro a ha b hb
      exact compare a (by simp [ha]) b (by simp [hb])
    change «merge_pairs/1» (.cons (encoded encode left) (.cons (encoded encode right) (encodedRuns encode rest))) = _
    unfold «merge_pairs/1»
    simp [merge_model encode le left right compared, pairs_model rest remaining, mergePairs]
termination_by runs.length

private theorem pair_count (runs : List (List α)) : (mergePairs le runs).length ≤ runs.length := by
  match runs with
  | [] => exact Nat.le_refl _
  | [_] => exact Nat.le_refl _
  | _ :: _ :: rest =>
    have below := pair_count rest
    simp [mergePairs]
    omega
termination_by runs.length

private theorem pairs_perm (runs : List (List α)) : (mergePairs le runs).flatten.Perm runs.flatten := by
  match runs with
  | [] => exact .refl _
  | [_] => exact .refl _
  | left :: right :: rest =>
    simpa [mergePairs, List.append_assoc] using
      (List.merge_perm_append le (xs := left) (ys := right)).append (pairs_perm rest)
termination_by runs.length

variable (trans : ∀ (a b c : α), le a b → le b c → le a c)
variable (total : ∀ (a b : α), le a b || le b a)

include trans total

private theorem pairs_sorted (runs : List (List α)) (sorted : ∀ run ∈ runs, run.Pairwise le) :
    ∀ run ∈ mergePairs le runs, run.Pairwise le := by
  match runs with
  | [] => intro run member; cases member
  | [_] => exact sorted
  | left :: right :: rest =>
    intro run member
    simp only [mergePairs, List.mem_cons] at member
    rcases member with rfl | member
    · exact List.pairwise_merge trans total left right (sorted left (by simp)) (sorted right (by simp))
    · exact pairs_sorted rest (fun xs member => sorted xs (by simp [member])) run member
termination_by runs.length

def equivalents (pivot : α) (xs : List α) : List α :=
  xs.filter fun item => le pivot item && le item pivot

omit trans total in
private theorem equivalents_cons (pivot item : α) (rest : List α) :
    equivalents le pivot (item :: rest) =
      if le pivot item && le item pivot then item :: equivalents le pivot rest else equivalents le pivot rest := by
  simp [equivalents, List.filter_cons]

private theorem merge_stable (left right : List α) (pivot : α) (leftSorted : left.Pairwise le) :
    equivalents le pivot (left.merge right le) =
      equivalents le pivot left ++ equivalents le pivot right := by
  induction left generalizing right with
  | nil => simp [equivalents]
  | cons a left ihLeft =>
    induction right with
    | nil => simp [equivalents]
    | cons b right ihRight =>
      cases before : le a b
      · have merged : (a :: left).merge (b :: right) le = b :: (a :: left).merge right le := by
          simp [before]
        rw [merged, equivalents_cons, equivalents_cons le pivot b right, ihRight]
        split
        · rename_i same
          have classAbsent : equivalents le pivot (a :: left) = [] := by
            unfold equivalents
            apply List.filter_eq_nil_iff.mpr
            intro item inLeft also
            have self : le a a = true := by simpa using total a a
            have toItem : le a item := by
              rcases List.mem_cons.mp inLeft with rfl | member
              · exact self
              · exact List.rel_of_pairwise_cons leftSorted member
            have also' : le pivot item = true ∧ le item pivot = true := by simpa using also
            have same' : le pivot b = true ∧ le b pivot = true := by simpa using same
            have toPivot := trans a item pivot toItem also'.2
            have toRight := trans a pivot b toPivot same'.1
            simp [before] at toRight
          simp [classAbsent]
        · rfl
      · have merged : (a :: left).merge (b :: right) le = a :: left.merge (b :: right) le := by
          simp [before]
        rw [merged, equivalents_cons, equivalents_cons le pivot a left,
          ihLeft (b :: right) leftSorted.tail]
        split <;> rfl

private theorem pairs_stable (runs : List (List α)) (sorted : ∀ run ∈ runs, run.Pairwise le) (pivot : α) :
    equivalents le pivot (mergePairs le runs).flatten = equivalents le pivot runs.flatten := by
  match runs with
  | [] => rfl
  | [_] => rfl
  | left :: right :: rest =>
    have step := merge_stable le trans total left right pivot (sorted left (by simp))
    have tail := pairs_stable rest (fun xs member => sorted xs (by simp [member])) pivot
    simp only [mergePairs, List.flatten_cons, equivalents, List.filter_append] at step tail ⊢
    rw [step, tail, List.append_assoc]
termination_by runs.length

omit trans total in
def mergeAll (runs : List (List α)) : List α :=
  match runs with
  | [] => []
  | [items] => items
  | left :: right :: rest => mergeAll (mergePairs le (left :: right :: rest))
termination_by runs.length
decreasing_by
  have cap := pair_count le rest
  simp [mergePairs]
  omega

private theorem runs_correct (runs : List (List α)) (sorted : ∀ run ∈ runs, run.Pairwise le)
    (compare : ∀ a ∈ runs.flatten, ∀ b ∈ runs.flatten, «before?/2» (encode a) (encode b) = .ok (sortFlag (le a b))) :
    ∃ output, «merge_runs/1» (encodedRuns encode runs) = .ok (encoded encode output) ∧
      output.Perm runs.flatten ∧ output.Pairwise le ∧
      (∀ pivot, equivalents le pivot output = equivalents le pivot runs.flatten) ∧ output = mergeAll le runs := by
  match runs with
  | [] =>
    exact ⟨[], by unfold «merge_runs/1»; rfl, .refl _, .nil, fun _ => rfl, by simp [mergeAll]⟩
  | [items] =>
    exact ⟨items, by unfold «merge_runs/1»; rfl, by simp, sorted items (by simp), by simp, by simp [mergeAll]⟩
  | left :: right :: rest =>
    let run := left :: right :: rest
    have fewer : (mergePairs le run).length < run.length := by
      have cap := pair_count le rest
      simp [mergePairs, run]
      omega
    have perm := pairs_perm le run
    have nextCompare : ∀ a ∈ (mergePairs le run).flatten, ∀ b ∈ (mergePairs le run).flatten,
        «before?/2» (encode a) (encode b) = .ok (sortFlag (le a b)) :=
      fun a ha b hb => compare a (perm.mem_iff.mp ha) b (perm.mem_iff.mp hb)
    have ready := pairs_model encode le run compare
    obtain ⟨output, evaluated, rearranges, ordered, stable, model⟩ :=
      runs_correct (mergePairs le run) (pairs_sorted le trans total run sorted) nextCompare
    refine ⟨output, ?_, rearranges.trans perm, ordered, (fun pivot => (stable pivot).trans ?_), ?_⟩
    · change «merge_runs/1» (.cons (encoded encode left) (.cons (encoded encode right) (encodedRuns encode rest))) = _
      unfold «merge_runs/1»
      change (do let merged ← «merge_pairs/1» (encodedRuns encode run); «merge_runs/1» merged) = _
      simp [ready, evaluated]
    · exact pairs_stable le trans total run sorted pivot
    · simpa only [mergeAll] using model
termination_by runs.length

omit trans total in
private theorem singletons_model (input : List α) :
    «singletons/1» (encoded encode input) = .ok (encodedRuns encode (input.map fun item => [item])) := by
  induction input with
  | nil => unfold «singletons/1»; rfl
  | cons first rest ih =>
    change «singletons/1» (.cons (encode first) (encoded encode rest)) = _
    unfold «singletons/1»
    simp only [List.map_cons, encoded_runs_cons]
    rw [ih]
    rfl

theorem sort_paths_correct (input : List α)
    (eligible : «ordered_values?/1» (encoded encode input) = .ok Term.true)
    (compare : ∀ a ∈ input, ∀ b ∈ input, «before?/2» (encode a) (encode b) = .ok (sortFlag (le a b))) :
    ∃ output, «sort/1» (encoded encode input) = .ok (encoded encode output) ∧
      output.Perm input ∧ output.Pairwise le ∧
      (∀ pivot, equivalents le pivot output = equivalents le pivot input) ∧
        output = mergeAll le (input.map fun item => [item]) := by
  let runs := input.map fun item => [item]
  have flattened : runs.flatten = input := by
    have flatten (items : List α) : (items.map fun item => [item]).flatten = items := by
      induction items with
      | nil => rfl
      | cons item items ih => simp [ih]
    exact flatten input
  have sorted : ∀ run ∈ runs, run.Pairwise le := by
    intro run member
    obtain ⟨item, _, rfl⟩ := List.mem_map.mp member
    exact List.pairwise_singleton _ _
  obtain ⟨output, evaluated, perm, ordered, stable, model⟩ :=
    runs_correct encode le trans total runs sorted (by simpa only [flattened] using compare)
  refine ⟨output, ?_, by simpa only [flattened] using perm, ordered, by simpa only [flattened] using stable, model⟩
  unfold «sort/1» «sort_ordered/1»
  simp [eligible, Term.true, singletons_model, evaluated, runs]

end

end Elixir.BeamJQ.ObjectDeletionLawsTest
