module

public import Elixir.BeamJQ.Ordering
public import Erlang.program
public import RunModel

@[expose] public section

namespace Elixir.BeamJQ.FieldOrderLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Ordering Elixir.BeamJQ.OrderRunsLawsTest

theorem check_output (lhs : Except Lynx.Exception Term) (rhs : Term) (computed : lhs = .ok rhs) :
    (lhs >>= fun x => Erlang.erlang.«=:=/2» x rhs) = .ok Term.true := by
  rw [computed, Lynx.Except.ok_bind]
  exact Erlang.erlang.«=:=/2_self» _

abbrev Entry := Term × Term
abbrev dispatch (depth : Nat) := Lynx.Dispatcher.ofTable Erlang.program.fun_table depth

def before (a b : Entry) : Bool := Term.sortLE a.1 b.1
def sorted (pairs : List Entry) := pairs.mergeSort before

-- Every already ordered subsequence survives, including any sequence of ties.
theorem stable (pairs : List Entry) :
    (sorted pairs).Perm pairs ∧ (sorted pairs).Pairwise (fun a b => before a b) ∧
    ∀ sub : List Entry, sub.Pairwise (fun a b => before a b) →
      sub.Sublist pairs → sub.Sublist (sorted pairs) := by
  have trans : ∀ a b c, before a b → before b c → before a c :=
    fun _ _ _ => Term.sortLE_trans _ _ _
  have total : ∀ a b, (before a b || before b a) = true := fun _ _ => Term.sortLE_total _ _
  exact ⟨List.mergeSort_perm _ _, List.pairwise_mergeSort trans total _,
    fun _ => List.sublist_mergeSort trans total⟩

private def pack (entry : Entry) : Entry := (entry.1, .tuple #[entry.1, entry.2])

theorem keysort (pairs : List Entry) :
    Erlang.lists.«keysort/2» (.integer 1) (entriesTerm pairs) = .ok (entriesTerm (sorted pairs)) := by
  have keys := Erlang.lists.«keysort/2_list» (index := 1) (pairs := pairs.map pack) (by decide)
    (by
      intro pair member
      obtain ⟨⟨k,v⟩, _, rfl⟩ := List.mem_map.mp member
      exact ⟨#[k,v], rfl, rfl⟩)
  rw [← List.map_mergeSort (r := before) (by intros; rfl)] at keys
  simpa [entriesTerm, Function.comp_def, pack, sorted] using keys

theorem values (pairs : List Entry) :
    «sorted_values/1» (entriesTerm pairs) = .ok (.list (pairs.map Prod.snd)) := by
  induction pairs with
  | nil => unfold «sorted_values/1»; rfl
  | cons entry pairs ih =>
    obtain ⟨key,row⟩ := entry
    conv => lhs; unfold «sorted_values/1»
    simp [entriesTerm, Term.list] at ih ⊢
    rw [ih]
    rfl

private theorem reverse_list (xs : List Term) :
    Erlang.lists.«reverse/1» (.list xs) = .ok (.list xs.reverse) := by
  match xs with
  | [] | [_] | [_, _] => rfl
  | a :: b :: c :: rest =>
    change Erlang.lists.«reverse/2» (.list (c :: rest)) (.list [b, a]) = _
    rw [Erlang.lists.«reverse/2_lists»]
    simp

def binary (bytes : ByteArray) : Term := .bitstring bytes 0 (Term.Bitstring.valid_aligned _)

inductive Scalar : Term → Prop
  | null : Scalar (.atom "nil")
  | no : Scalar Term.false
  | yes : Scalar Term.true
  | number (n : Int) : Scalar (.integer n)
  | string (bytes : ByteArray) : Scalar (binary bytes)

-- A missing field and a null row both supply a null key. The map can be
-- the row itself or the fields stored inside an ordered object.
def Reads (field : Term) (entry : Entry) : Prop :=
  Scalar entry.1 ∧
    (entry = (.atom "nil", .atom "nil") ∨
      ∃ data fields, entry.2 = .map data ∧
        Elixir.BeamJQ.Object.«fields/1» entry.2 = .ok (.map fields) ∧
        (Term.getMapKeys [field] (.map fields) = [entry.1] ∨
          (Term.getMapKeys [field] (.map fields) = [] ∧ entry.1 = .atom "nil")))

def needsTags : Term → Bool
  | .atom _ => true
  | _ => false

def kind (tags : Bool) : Term := if tags then .atom "scalar" else .atom "direct"

def taggedEntry (entry : Entry) : Entry :=
  let key := match entry.1 with
    | .atom "nil" => Term.integer 0
    | .atom "false" => .integer 1
    | .atom "true" => .integer 2
    | .integer n => .tuple #[.integer n]
    | other => other
  (key, entry.2)

def needsEncoding (pairs : List Entry) := pairs.any (fun p => needsTags p.1)
def encoded (pairs : List Entry) := if needsEncoding pairs then pairs.map taggedEntry else pairs

theorem encoded_rows (pairs : List Entry) : (encoded pairs).map Prod.snd = pairs.map Prod.snd := by
  unfold encoded
  split <;> simp [Function.comp_def, taggedEntry]

-- Encoding only changes keys. State multiplicity and stability in terms
-- of the original rows, even when null or boolean keys force tagging.
theorem stable_rows (pairs : List Entry) :
    ((sorted (encoded pairs)).map Prod.snd).Perm (pairs.map Prod.snd) ∧
    ∀ sub : List Entry, sub.Sublist pairs → sub.Pairwise (fun a b => a.1 = b.1) →
      (sub.map Prod.snd).Sublist ((sorted (encoded pairs)).map Prod.snd) := by
  obtain ⟨perm, _, preserves⟩ := stable (encoded pairs)
  refine ⟨encoded_rows pairs ▸ perm.map Prod.snd, ?_⟩
  intro sub part ties
  have ordered (a b : Entry) (same : a.1 = b.1) : before a b := by
    unfold before
    rw [same]
    simpa using Term.sortLE_total b.1 b.1
  unfold encoded at preserves ⊢
  by_cases tags : needsEncoding pairs = true
  · rw [ite_eq_left tags] at preserves ⊢
    have orderedTags : (sub.map taggedEntry).Pairwise (fun a b => before a b) := by
      rw [List.pairwise_map]
      apply ties.imp
      intro a b same
      apply ordered
      simp [taggedEntry, same]
    have kept := preserves _ orderedTags (part.map taggedEntry)
    simpa [Function.comp_def, taggedEntry] using kept.map Prod.snd
  · rw [ite_eq_right tags] at preserves ⊢
    exact (preserves sub (ties.imp (fun {a b} => ordered a b)) part).map Prod.snd

private theorem classify (key : Term) (valid : Scalar key) (tags : Bool) :
    «key_kind/2» key (kind tags) = .ok (kind (tags || needsTags key)) := by
  cases valid <;> cases tags <;> rfl

def encodeFun : Term := .function false "Elixir.BeamJQ.Ordering" "scalar_entry" 1 #[]

theorem encode_entries (depth : Nat) (pairs : List Entry) (valid : ∀ p ∈ pairs, Scalar p.1) :
    Elixir.Enum.«map/2» (dispatch depth) (entriesTerm pairs) encodeFun =
      .ok (entriesTerm (pairs.map taggedEntry)) := by
  have loop : Elixir.Enum.«-map/2-lists^map/1-/2» (dispatch depth) (entriesTerm pairs) encodeFun =
      .ok (entriesTerm (pairs.map taggedEntry)) := by
    induction pairs with
    | nil => rfl
    | cons entry pairs ih =>
      obtain ⟨key,row⟩ := entry
      have validKey : Scalar key := valid (key,row) List.mem_cons_self
      have lift : (dispatch depth).pure encodeFun #[.tuple #[key,row]] =
          .ok (.tuple #[(taggedEntry (key,row)).1, row]) := by
        rw [dispatch, encodeFun, Erlang.program.«Elixir.BeamJQ.Ordering:scalar_entry/1».pure]
        cases validKey <;> rfl
      have rest := ih (fun p hp => valid p (List.mem_cons_of_mem _ hp))
      simp only [entriesTerm, List.map_cons, Term.list] at rest ⊢
      rw [Elixir.Enum.«-map/2-lists^map/1-/2», lift, Lynx.Except.ok_bind, rest]
      rfl
  cases pairs <;> exact loop

theorem field_entries (field : Term) (pairs acc : List Entry) (tags : Bool)
    (reads : ∀ p ∈ pairs, Reads field p) :
    «field_entries/4» (.list (pairs.map Prod.snd)) field (entriesTerm acc) (kind tags) =
      .ok (.tuple #[kind (tags || needsEncoding pairs), entriesTerm (acc.reverse ++ pairs)]) := by
  induction pairs generalizing acc tags with
  | nil =>
    unfold «field_entries/4»
    simp [Term.list, entriesTerm, reverse_list, List.map_reverse, needsEncoding]
  | cons entry pairs ih =>
    obtain ⟨key,row⟩ := entry
    obtain ⟨valid, source⟩ := reads (key,row) List.mem_cons_self
    have next := classify key valid tags
    have later := ih ((key,row) :: acc) (tags || needsTags key)
      (fun p hp => reads p (List.mem_cons_of_mem _ hp))
    conv => lhs; unfold «field_entries/4»
    rcases source with empty | ⟨data, fields, rfl, object, found⟩
    · cases empty
      simpa [entriesTerm, Term.list, next, List.reverse_cons, List.append_assoc, needsEncoding,
        Bool.or_assoc] using later
    · have lookup : Elixir.Map.«get/2» (.map fields) field = .ok key := by
        rcases found with hit | ⟨miss, null⟩
        · simp [Elixir.Map.«get/2», Elixir.Map.«get/3», hit]
        · change key = .atom "nil" at null
          simp [Elixir.Map.«get/2», Elixir.Map.«get/3», miss, null]
      simpa [entriesTerm, Term.list, object, lookup, next, List.reverse_cons, List.append_assoc,
        needsEncoding, Bool.or_assoc] using later

def equal : Term := .function true "erlang" "=:=" 2 #[]

private theorem split_run (depth : Nat) (key : Term) (rest : List Entry) :
    ∃ inside outside, rest = inside ++ outside ∧
      (∀ p ∈ inside, (dispatch depth).pure equal #[key, p.1] = .ok Term.true) ∧
      stopped (dispatch depth) equal key outside := by
  induction rest with
  | nil => exact ⟨[], [], rfl, by simp, trivial⟩
  | cons p rest ih =>
    have test : (dispatch depth).pure equal #[key, p.1] = .ok Term.true ∨
        (dispatch depth).pure equal #[key, p.1] = .ok Term.false := by
      rw [dispatch, equal, Erlang.program.«erlang:=:=/2».pure, «erlang:=:=/2», Erlang.erlang.«=:=/2»]
      split <;> simp
    rcases test with same | different
    · obtain ⟨inside, outside, rfl, matched, done⟩ := ih
      refine ⟨p :: inside, outside, rfl, ?_, done⟩
      intro entry h
      rcases List.mem_cons.mp h with rfl | h
      · exact same
      · exact matched entry h
    · exact ⟨[], p :: rest, rfl, by simp, different⟩

-- Construct the maximal runs, without assuming a partition of the input.
theorem partition (depth : Nat) (pairs : List Entry) :
    ∃ groups, Runs (dispatch depth) equal pairs groups ∧
      groups.flatten = pairs.map Prod.snd := by
  match pairs with
  | [] => exact ⟨[], .empty, rfl⟩
  | (key,row) :: rest =>
    obtain ⟨inside, outside, split, same, done⟩ := split_run depth key rest
    obtain ⟨later, runs, flat⟩ := partition depth outside
    rw [split]
    exact ⟨_, .run same done runs, by simp [flat]⟩
termination_by pairs.length
decreasing_by simp [split]; omega

def selector (field : Term) : Term :=
  .tuple #[.atom "array", .tuple #[.atom "pipe", .atom "iterate",
    .tuple #[.atom "array", .tuple #[.atom "access", field]]]]

def items (tagged : Bool) (pairs : List Entry) : Term :=
  let rows := Term.list (pairs.map Prod.snd)
  if tagged then .tuple #[.atom "array", rows] else rows

inductive Mode where
  | sort | group | unique

def mode : Mode → Term
  | .sort => .atom "sort"
  | .group => .atom "group"
  | .unique => .atom "unique"

theorem project_entries (depth : Nat) (bytes : ByteArray) (tagged : Bool)
    (pairs : List Entry) (reads : ∀ p ∈ pairs, Reads (binary bytes) p) (op : Mode) :
    «project/3» (dispatch depth) (mode op) (items tagged pairs) (selector (binary bytes)) =
      «direct_entries/2» (dispatch depth) (mode op) (entriesTerm (encoded pairs)) := by
  have extracted : «field_entries/4» (items false pairs) (binary bytes) .nil (.atom "direct") =
      .ok (.tuple #[kind (needsEncoding pairs), entriesTerm pairs]) := by
    simpa [items, entriesTerm, kind] using field_entries (binary bytes) pairs [] false reads
  have mapped := encode_entries depth pairs (fun p hp => (reads p hp).1)
  have raw : «project/3» (dispatch depth) (mode op) (items false pairs) (selector (binary bytes)) =
      «direct_entries/2» (dispatch depth) (mode op) (entriesTerm (encoded pairs)) := by
    unfold encoded
    cases tags : needsEncoding pairs <;> rw [tags] at extracted <;>
      cases pairs <;> cases op <;>
      change («field_entries/4» _ _ _ _ >>= _) = _ <;>
      rw [extracted, Lynx.Except.ok_bind] <;> first
      | rfl
      | change (Elixir.Enum.«map/2» _ _ encodeFun >>= _) = _
        rw [mapped, Lynx.Except.ok_bind]
        rfl
  cases tagged with
  | false => exact raw
  | true =>
    simp only [items, ↓reduceIte]
    rw [«project/3»]
    exact raw

def result (rows : List Term) : Term := .tuple #[.atom "ok", .tuple #[.atom "array", .list rows]]

theorem field_sort (depth : Nat) (bytes : ByteArray) (tagged : Bool)
    (pairs : List Entry) (reads : ∀ p ∈ pairs, Reads (binary bytes) p) :
    «project/3» (dispatch depth) (.atom "sort") (items tagged pairs) (selector (binary bytes)) =
      .ok (result ((sorted (encoded pairs)).map Prod.snd)) := by
  rw [show Term.atom "sort" = mode .sort from rfl, project_entries _ _ _ _ reads]
  simp only [mode, «direct_entries/2», keysort,
    Lynx.Except.ok_bind, values]
  rfl

theorem field_group (depth : Nat) (bytes : ByteArray) (tagged : Bool)
    (pairs : List Entry) (reads : ∀ p ∈ pairs, Reads (binary bytes) p) :
    ∃ groups, Runs (dispatch depth) equal (sorted (encoded pairs)) groups ∧
      groups.flatten = (sorted (encoded pairs)).map Prod.snd ∧
      «project/3» (dispatch depth) (.atom "group") (items tagged pairs) (selector (binary bytes)) =
        .ok (result (groups.map (runValue true))) := by
  obtain ⟨groups, runs, flat⟩ := partition depth (sorted (encoded pairs))
  refine ⟨groups, runs, flat, ?_⟩
  have collected : Elixir.BeamJQ.Evaluator.OrderRuns.«collect/3» (dispatch depth) (.atom "group")
      (entriesTerm (sorted (encoded pairs))) equal = .ok (.list (groups.map (runValue true))) :=
    collects_runs_in_order _ _ _ _ runs true []
  rw [show Term.atom "group" = mode .group from rfl, project_entries _ _ _ _ reads]
  simp only [mode, «direct_entries/2», keysort, Lynx.Except.ok_bind]
  unfold equal at collected
  rw [collected]
  rfl

end Elixir.BeamJQ.FieldOrderLawsTest
