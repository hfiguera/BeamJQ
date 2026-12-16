module

public import Index

@[expose] public section

namespace Elixir.BeamJQ.ArrayDifferenceLawsTest

open Lynx (Term)
open Elixir.BeamJQ.ArrayDifference Erlang.erlang

-- Only these keys can bypass numeric coercion and recursive equality.
inductive Direct : Term → Prop
  | null : Direct (.atom "nil")
  | no : Direct Term.false
  | yes : Direct Term.true
  | integer (n : Int) : Direct (.integer n)
  | binary (bytes : ByteArray) : Direct (.bitstring bytes 0 (Term.Bitstring.valid_aligned _))

def direct (v : Term) : Except Lynx.Exception Term :=
  Lynx.Except.orElse («is_binary/1» v)
    (Lynx.Except.orElse («is_boolean/1» v)
      (Lynx.Except.orElse («==/2» v (.atom "nil")) («is_integer/1» v)))

theorem accepted {x : Term} (h : Direct x) : direct x = .ok Term.true := by
  cases h <;> rfl

theorem classify (x : Term) : Direct x ∨ direct x = .ok Term.false := by
  cases x
  case integer => exact .inl (.integer _)
  case atom a =>
    by_cases h : a = "nil"
    · subst a; exact .inl .null
    by_cases no : a = "false"
    · subst a; exact .inl .no
    by_cases yes : a = "true"
    · subst a; exact .inl .yes
    right
    simp [direct, «is_binary/1», «is_boolean/1», «is_integer/1», «==/2», h, no, yes, Term.false]
  case bitstring bytes bits valid =>
    obtain ⟨bits, limit⟩ := bits
    cases bits with
    | zero => exact .inl (.binary bytes)
    | succ => exact .inr rfl
  all_goals exact .inr rfl

abbrev AllDirect (xs : List Term) := ∀ x ∈ xs, Direct x

theorem direct_keys (xs : List Term) (valid : AllDirect xs) :
    «direct_keys?/1» (.list xs) = .ok Term.true := by
  induction xs with
  | nil => unfold «direct_keys?/1»; rfl
  | cons x xs ih =>
    have hit := accepted (valid x List.mem_cons_self)
    unfold direct at hit
    rw [Term.list, «direct_keys?/1».eq_def]
    simp only [hit, Lynx.Except.guard_ok, Term.true]
    exact ih (fun z hz => valid z (List.mem_cons_of_mem _ hz))

abbrev ltKey (x y : Term) := Term.compare (x.fuel y) x y = .lt

-- The final scan checks every remaining upper key against the maximum
-- reached by the lower scan. A successful scan also certifies key types.
theorem above (ys : List Term) (high : Term) :
    «above?/2» (.list ys) high = .ok Term.false ∨
      («above?/2» (.list ys) high = .ok Term.true ∧ AllDirect ys ∧ ∀ y ∈ ys, ltKey high y) := by
  induction ys with
  | nil => right; unfold «above?/2»; exact ⟨rfl, by simp [AllDirect], by simp⟩
  | cons y ys ih =>
    rw [Term.list, «above?/2».eq_def]
    rcases classify y with ok | miss
    · have hit := accepted ok
      unfold direct at hit
      simp only [hit, «>/2», Term.compare_swap y high]
      cases cmp : Term.compare (high.fuel y) high y with
      | lt =>
        rcases ih with done | ⟨done, valid, greater⟩
        · exact .inl done
        · exact .inr ⟨done, List.forall_mem_cons.mpr ⟨ok, valid⟩,
            List.forall_mem_cons.mpr ⟨cmp, greater⟩⟩
      | eq | gt => exact .inl rfl
    · unfold direct at miss
      simp only [miss]
      exact .inl rfl

def lowerThan (xs ys : List Term) := ∀ x ∈ xs, ∀ y ∈ ys, ltKey x y

private theorem maximum (x y : Term) :
    ∃ z, «max/2» x y = .ok z ∧ Term.sortLE x z ∧ Term.sortLE y z := by
  unfold «max/2» Term.sortLE
  cases cmp : Term.compare (x.fuel y) x y <;>
    simp [Term.compare_swap y x, cmp]

-- high is the maximum of the lower prefix. limit is the first upper key.
theorem below (xs ys : List Term) (high limit : Term) (start : ltKey high limit) :
    «below?/4» (.list xs) high limit (.list ys) = .ok Term.false ∨
      («below?/4» (.list xs) high limit (.list ys) = .ok Term.true ∧
       AllDirect xs ∧ AllDirect ys ∧ lowerThan (high :: xs) (limit :: ys)) := by
  induction xs generalizing high with
  | nil =>
    rw [Term.list, «below?/4»]
    rcases above ys high with done | ⟨done, valid, greater⟩
    · exact .inl done
    · refine .inr ⟨done, by simp [AllDirect], valid, ?_⟩
      simpa [lowerThan] using And.intro start greater
  | cons x xs ih =>
    rw [Term.list, «below?/4».eq_def]
    rcases classify x with ok | miss
    · have hit := accepted ok
      unfold direct at hit
      simp only [hit, «</2»]
      cases cmp : Term.compare (x.fuel limit) x limit with
      | eq | gt => exact .inl rfl
      | lt =>
        change («max/2» x high >>= fun z => «below?/4» (.list xs) z limit (.list ys)) = _ ∨
          ((«max/2» x high >>= fun z => «below?/4» (.list xs) z limit (.list ys)) = _ ∧ _)
        obtain ⟨z, max, xz, hz⟩ := maximum x high
        have small : ltKey z limit := by
          unfold «max/2» at max
          split at max <;> cases max <;> assumption
        rw [max, Lynx.Except.ok_bind]
        rcases ih z small with done | ⟨done, valid, validY, separated⟩
        · exact .inl done
        · refine .inr ⟨done, List.forall_mem_cons.mpr ⟨ok, valid⟩, validY, ?_⟩
          intro a ha b hb
          have zb := separated z List.mem_cons_self b hb
          rcases List.mem_cons.mp ha with rfl | ha
          · exact Term.compare_lt_of_isLE_of_lt hz zb
          rcases List.mem_cons.mp ha with rfl | ha
          · exact Term.compare_lt_of_isLE_of_lt xz zb
          exact separated a (List.mem_cons_of_mem _ ha) b hb
    · unfold direct at miss
      simp only [miss]
      exact .inl rfl

-- No type assumption: even for mixed inputs the shortcut can only
-- succeed when every item is direct and the two ranges are disjoint.
theorem separation (xs ys : List Term) :
    «separated?/2» (.list xs) (.list ys) = .ok Term.false ∨
      («separated?/2» (.list xs) (.list ys) = .ok Term.true ∧
       AllDirect xs ∧ AllDirect ys ∧ (lowerThan xs ys ∨ lowerThan ys xs)) := by
  cases xs with
  | nil => exact .inl rfl
  | cons x xs =>
    cases ys with
    | nil => exact .inl rfl
    | cons y ys =>
      unfold «separated?/2»
      rcases classify x with dx | miss
      · have hitX := accepted dx
        unfold direct at hitX
        rcases classify y with dy | miss
        · have hitY := accepted dy
          unfold direct at hitY
          simp only [hitX, hitY, «</2», Term.compare_swap y x]
          cases h : Term.compare (x.fuel y) x y with
          | eq => exact .inl rfl
          | lt =>
            rcases below xs ys x y h with done | ⟨done, a, b, disjoint⟩
            · exact .inl done
            · exact .inr ⟨done, List.forall_mem_cons.mpr ⟨dx, a⟩,
                List.forall_mem_cons.mpr ⟨dy, b⟩, .inl disjoint⟩
          | gt =>
            have less : ltKey y x := by rw [ltKey, Term.compare_swap, h]; rfl
            rcases below ys xs y x less with done | ⟨done, b, a, disjoint⟩
            · exact .inl done
            · exact .inr ⟨done, List.forall_mem_cons.mpr ⟨dx, a⟩,
                List.forall_mem_cons.mpr ⟨dy, b⟩, .inr disjoint⟩
        · unfold direct at miss
          simp only [hitX, miss]
          exact .inl rfl
      · unfold direct at miss
        simp only [miss]
        exact .inl rfl

theorem separated_survivors {xs ys : List Term} (disjoint : lowerThan xs ys ∨ lowerThan ys xs) :
    xs.filter (fun x => !excluded ys x) = xs := by
  apply List.filter_eq_self.mpr
  intro x hx
  simp only [Bool.not_eq_true', Bool.eq_false_iff, excluded]
  intro hit
  obtain ⟨y, hy, equal⟩ := List.any_eq_true.mp hit
  have tie := Term.compare_eq_of_compareExact_eq x y ((Term.equalExact_iff _ _ _).mp equal)
  rcases disjoint with less | greater
  · have earlier := less x hx y hy
    unfold ltKey at earlier
    rw [tie] at earlier
    contradiction
  · have earlier := greater y hy x hx
    rw [ltKey, Term.compare_swap, tie] at earlier
    contradiction

theorem indexed (xs ys : List Term) (left : AllDirect xs) (right : AllDirect ys) :
    «indexed/2» (.list xs) (.list ys) = .ok (.list (xs.filter (fun x => !excluded ys x))) := by
  unfold «indexed/2»
  rcases separation xs ys with overlaps | ⟨apart, _, _, disjoint⟩
  · rw [overlaps, Lynx.Except.ok_bind]
    simp only [direct_keys xs left, direct_keys ys right]
    exact reject xs ys
  · rw [apart, Lynx.Except.ok_bind, separated_survivors disjoint]
    rfl

end Elixir.BeamJQ.ArrayDifferenceLawsTest
