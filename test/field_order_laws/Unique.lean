module

public import Field
public import Split
public import DirectKeys

@[expose] public section

namespace Elixir.BeamJQ.FieldOrderLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Ordering
open Elixir.BeamJQ.OrderRunsLawsTest (entriesTerm)
open UniqueKeys
open scoped Classical

-- State the order on original keys, independent of the batch's encoding.
def scalarLT (a b : Term) : Prop :=
  match a, b with
  | .atom "nil", other => other ≠ .atom "nil"
  | .atom "false", other => other ≠ .atom "nil" ∧ other ≠ .atom "false"
  | .atom "true", .integer _ | .atom "true", .bitstring .. => True
  | .integer i, .integer j => i < j
  | .integer _, .bitstring .. => True
  | .bitstring .., .bitstring .. => Term.compare (a.fuel b) a b = .lt
  | _, _ => False

def FirstWins (input output : List Entry) : Prop :=
  output.Pairwise (fun a b => scalarLT a.1 b.1) ∧
  ∀ k : Term, output.find? (fun p => decide (p.1 = k)) =
    input.find? (fun p => decide (p.1 = k))

-- Interpret the key using the encoding chosen for the entire input,
-- including when a tag (0, 1 or 2) also occurs as an integer field.
private def code (tags : Bool) (k : Term) : Term :=
  if tags then (taggedEntry (k, .nil)).1 else k

private def original (tags : Bool) (x : Row) : Entry :=
  let key := if tags then
    match x.k.val with
    | .integer 0 => Term.atom "nil"
    | .integer 1 => Term.false
    | .integer 2 => Term.true
    | .tuple #[.integer n] => Term.integer n
    | other => other
  else x.k.val
  (key, x.row)

private def Valid (tags : Bool) (x : Row) : Prop :=
  Scalar (original tags x).1 ∧ code tags (original tags x).1 = x.k.val ∧
    (tags = false → ¬needsTags (original tags x).1)

private theorem represent (tags : Bool) (pairs : List Entry)
    (ok : ∀ p ∈ pairs, Scalar p.1) (direct : tags = false → ∀ p ∈ pairs, ¬needsTags p.1) :
    ∃ input, input.map (original tags) = pairs ∧ (∀ x ∈ input, Valid tags x) ∧
      rows input = entriesTerm (if tags then pairs.map taggedEntry else pairs) := by
  induction pairs with
  | nil => exact ⟨[], rfl, by simp, by cases tags <;> rfl⟩
  | cons p pairs ih =>
    obtain ⟨input, same, valid, packed⟩ := ih (fun x h => ok x (by simp [h]))
      (fun ht x h => direct ht x (by simp [h]))
    have sc := ok p List.mem_cons_self
    have raw : tags = false → ¬needsTags p.1 := fun ht => direct ht p List.mem_cons_self
    obtain ⟨k, v⟩ := p
    change Scalar k at sc
    have allowed : Allowed (code tags k) := by
      cases tags <;> cases sc <;> first | constructor | exact (raw rfl rfl).elim
    let x := Row.mk ⟨code tags k, allowed⟩ v
    have back : original tags x = (k, v) := by
      cases tags <;> cases sc <;> first | rfl | exact (raw rfl rfl).elim
    refine ⟨x :: input, by rw [List.map_cons, back, same], List.forall_mem_cons.mpr
      ⟨by unfold Valid; rw [back]; exact ⟨sc, rfl, raw⟩, valid⟩, ?_⟩
    rw [rows_cons, packed]
    cases tags <;> rfl

private theorem strict {tags a b} (sa : Scalar a) (sb : Scalar b)
    (lt : Term.compare ((code tags a).fuel (code tags b)) (code tags a) (code tags b) = .lt)
    (ok : tags = false → ¬needsTags a ∧ ¬needsTags b) : scalarLT a b := by
  cases tags <;> cases sa <;> cases sb
  all_goals first
    | exact ((ok rfl).1 rfl).elim
    | exact ((ok rfl).2 rfl).elim
    | exact lt
    | trivial
    | decide
    | (simp [code, taggedEntry, binary, Term.true, Term.false, scalarLT,
        Term.compare_tuple, List.compareLex] at lt ⊢ <;>
       first | exact lt | contradiction | grind | (rw [Term.compare_step] at lt; contradiction))

private theorem kept {input out : List Row} (sorted : Asc out) (same : Same out input) :
    ∀ x ∈ out, x ∈ input := by
  intro x hx
  have found : firstAt out x.k = some x := by
    clear same
    induction out with
    | nil => contradiction
    | cons y ys ih =>
      rw [first_cons]
      rcases List.mem_cons.mp hx with rfl | h
      · simp
      obtain ⟨head, tail⟩ := List.pairwise_cons.mp sorted
      rw [ite_eq_right (by have := head x h; grind), ih tail h]
  rw [same x.k] at found
  exact List.mem_of_find?_eq_some found

private theorem code_injective {tags : Bool} {a b : Term} (left : Scalar a) (right : Scalar b)
    (same : code tags a = code tags b) : a = b := by
  cases tags
  · exact same
  cases left <;> cases right <;> simp [code, taggedEntry, Term.true, Term.false, binary] at same ⊢
  all_goals assumption

private theorem lookup {tags : Bool} (xs : List Row) (valid : ∀ x ∈ xs, Valid tags x)
    (k : Term) (q : Key) (eq : code tags k = q.val) (sc : Scalar k) :
    (xs.map (original tags)).find? (fun p => decide (p.1 = k)) =
      (firstAt xs q).map (original tags) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨h, rest⟩ := List.forall_mem_cons.mp valid
    have iff : (original tags x).1 = k ↔ x.k = q := by
      constructor
      · intro tie
        have e := h.2.1
        rw [tie, eq] at e
        exact (UniqueKeys.tie x.k q).mp (by rw [e]; simp)
      · intro same
        exact code_injective h.1 sc (by rw [h.2.1, same, eq])
    rw [List.map_cons, List.find?_cons, first_cons]
    by_cases hit : x.k = q <;> simp [iff, hit, ih rest]

theorem unique_entries (depth : Nat) (pairs : List Entry) (ok : ∀ p ∈ pairs, Scalar p.1) :
    ∃ out, FirstWins pairs out ∧ (∀ p ∈ out, p ∈ pairs) ∧
      «direct_entries/2» (dispatch depth) (.atom "unique") (entriesTerm (encoded pairs)) =
        .ok (result (out.map Prod.snd)) := by
  obtain ⟨input, back, valid, packed⟩ := represent (needsEncoding pairs) pairs ok
    (fun h => List.any_eq_false.mp h)
  obtain ⟨out, computed, asc, same⟩ := unique_sort input
  have subset := kept asc same
  have validOut := fun x h => valid x (subset x h)
  let decode := original (needsEncoding pairs)
  have member : ∀ p ∈ out.map decode, p ∈ pairs := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    exact back ▸ List.mem_map_of_mem (f := decode) (subset x hx)
  refine ⟨out.map decode, ⟨?_, ?_⟩, member, ?_⟩
  · rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ asc
    intro x y hx hy lt
    obtain ⟨sx, ex, dx⟩ := validOut x hx
    obtain ⟨sy, ey, dy⟩ := validOut y hy
    apply strict sx sy _ (fun h => ⟨dx h, dy h⟩)
    rw [ex, ey]
    exact lt
  · intro k
    by_cases has : ∃ x ∈ input, (decode x).1 = k
    · obtain ⟨x, hx, rfl⟩ := has
      have v := valid x hx
      have link := lookup out validOut _ x.k v.2.1 v.1
      rw [same, ← lookup input valid _ x.k v.2.1 v.1, back] at link
      exact link
    · have absent : ∀ p ∈ pairs, p.1 ≠ k := by
        intro p hp
        rw [← back] at hp
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
        exact fun eq => has ⟨x, hx, eq⟩
      rw [List.find?_eq_none.mpr (by simpa using fun p h => absent p (member p h)),
        List.find?_eq_none.mpr (by simpa using absent)]
  · have project : «sorted_values/1» (rows out) = .ok (.list ((out.map decode).map Prod.snd)) := by
      have payload (x : Row) : (decode x).2 = x.row := rfl
      simpa [entriesTerm, rows, Function.comp_def, payload,
        show pair = fun x => Term.tuple #[x.k.val, x.row] from rfl] using
        values (out.map (fun x => (x.k.val, x.row)))
    change Erlang.lists.«ukeysort/2» (.integer 1) (rows input) = _ at computed
    change rows input = entriesTerm (encoded pairs) at packed
    rw [packed] at computed
    simp only [«direct_entries/2», computed, Lynx.Except.ok_bind, project]
    rfl

theorem field_unique (depth : Nat) (bytes : ByteArray) (tagged : Bool)
    (pairs : List Entry) (reads : ∀ p ∈ pairs, Reads (binary bytes) p) :
    ∃ out, FirstWins pairs out ∧ (∀ p ∈ out, p ∈ pairs) ∧
      «project/3» (dispatch depth) (.atom "unique") (items tagged pairs) (selector (binary bytes)) =
        .ok (result (out.map Prod.snd)) := by
  rw [show Term.atom "unique" = mode .unique from rfl, project_entries _ _ _ _ reads]
  exact unique_entries depth pairs (fun p h => (reads p h).1)

open Elixir.BeamJQ.DirectOrderLawsTest (Direct input direct_keys)

def identitySelector : Term :=
  .tuple #[.atom "array", .tuple #[.atom "pipe", .atom "iterate",
    .tuple #[.atom "array", .atom "identity"]]]

def selfPairs (xs : List Term) : List Entry := xs.map (fun x => (x, x))

private theorem zip_self (xs : List Term) :
    Erlang.lists.«zip/2» (.list xs) (.list xs) = .ok (entriesTerm (selfPairs xs)) := by
  unfold Erlang.lists.«zip/2»
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [Term.list, Erlang.lists.«zip/3».eq_def]
    simp only [ih, Lynx.Except.ok_bind]
    rfl

theorem identity_unique (depth : Nat) (tagged : Bool) (xs : List Term)
    (valid : ∀ x ∈ xs, Direct x) :
    ∃ out, FirstWins (selfPairs xs) out ∧ (∀ p ∈ out, p ∈ selfPairs xs) ∧
      «project/3» (dispatch depth) (.atom "unique") (input tagged xs) identitySelector =
        .ok (result (out.map Prod.snd)) := by
  have accepted := direct_keys depth xs (fun x hx => by cases valid x hx <;> rfl)
  have direct : ∀ p ∈ selfPairs xs, Scalar p.1 ∧ ¬needsTags p.1 := by
    intro p h
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    have scalar {k : Term} (key : Direct k) : Scalar k ∧ ¬needsTags k := by
      cases key <;> exact ⟨by constructor, by intro h; contradiction⟩
    exact scalar (valid x hx)
  have raw : needsEncoding (selfPairs xs) = false :=
    List.any_eq_false.mpr fun p h => (direct p h).2
  obtain ⟨out, wins, subset, projected⟩ := unique_entries depth (selfPairs xs) (fun p h => (direct p h).1)
  refine ⟨out, wins, subset, ?_⟩
  simp only [encoded, raw, Bool.false_eq_true, ↓reduceIte] at projected
  have select : «project/3» (dispatch depth) (.atom "unique") (input tagged xs) identitySelector =
      «projected_order/3» (dispatch depth) (.atom "unique") (.list xs) (.list xs) := by
    cases tagged <;> cases xs <;> rfl
  rw [select, «projected_order/3»]
  change «direct_keys?/1» (dispatch depth) _ = _ at accepted
  rw [accepted, Lynx.Except.ok_bind]
  change (Erlang.lists.«zip/2» (.list xs) (.list xs) >>= _) = _
  rw [zip_self, Lynx.Except.ok_bind]
  exact projected

end Elixir.BeamJQ.FieldOrderLawsTest
