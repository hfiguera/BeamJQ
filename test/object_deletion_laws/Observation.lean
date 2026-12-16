module

public import Elixir.BeamJQ.ObjectDeletionLawsTest

@[expose] public section

namespace Elixir.BeamJQ.ObjectDeletionLawsTest

open Lynx (Term Exception)
open Erlang.erlang
open Elixir.BeamJQ.ObjectDeletion

abbrev Entries := List (Term × Term)
def nothing : Term := .atom "nil"
def missing : Term := .atom "missing"
def remove : Term := .atom "remove"
def keep : Term := .atom "keep"
def below : Term := .atom "descendant"
def okTerm (v : Term) : Term := .tuple #[.atom "ok", v]
def deleted (v changed : Term) : Term := .tuple #[.atom "ok", v, changed]
def taggedPath (p : Term) : Term := .tuple #[.atom "array", p]
def objectTerm (fields : Entries) (order : Term) : Term :=
  .map [(.atom "__struct__", .atom "Elixir.BeamJQ.Object"), (.atom "fields", .map fields),
    (.atom "reverse_keys", order)]

abbrev Same (a b : Term) : Prop := Term.compareExact (Term.fuel a b) a b = .eq
abbrev lookup := Term.mapLookup

theorem same_sym {a b : Term} : Same a b ↔ Same b a :=
  ⟨Term.compareExact_eq_symm, Term.compareExact_eq_symm⟩

theorem same_trans {a b c : Term} (ab : Same a b) (bc : Same b c) : Same a c :=
  Term.compareExact_eq_trans ab bc

theorem lookup_put (key other value : Term) (entries : Entries) :
    lookup (Term.mapPut other value entries) key =
      if Same key other then some value else lookup entries key :=
  Term.mapLookup_mapPut entries other value key

theorem lookup_cons (key other value : Term) (entries : Entries) :
    lookup ((other, value) :: entries) key =
      if Same key other then some value else lookup entries key := by
  by_cases same : Same key other <;>
    simp [Term.mapLookup, same]

theorem lookup_same (entries : Entries) {a b : Term} (same : Same a b) :
    lookup entries a = lookup entries b := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨key, value⟩
    have hit : Same a key ↔ Same b key :=
      ⟨fun h => same_trans (same_sym.mp same) h, same_trans same⟩
    simp only [lookup_cons, hit, ih]

theorem no_lookup {entries : Entries} {key : Term}
    (absent : ∀ entry ∈ entries, ¬ Same key entry.1) : lookup entries key = none := by
  simp only [Term.mapLookup, Option.map_eq_none_iff, List.find?_eq_none,
    Term.equalExact_eq_decide]
  simpa using absent

def without (fields : Entries) (key : Term) : Entries :=
  fields.filter fun entry => !Term.equalExact (Term.fuel key entry.1) key entry.1

theorem lookup_without (fields : Entries) (key query : Term) :
    lookup (without fields key) query = if Same query key then none else lookup fields query := by
  induction fields with
  | nil => split <;> rfl
  | cons entry rest ih =>
    rcases entry with ⟨candidate, value⟩
    unfold without at ih ⊢
    simp only [Term.equalExact_eq_decide] at ih ⊢
    simp only [List.filter_cons]
    by_cases own : Same query key
    · have hit : Same query candidate ↔ Same key candidate :=
        ⟨fun h => same_trans (same_sym.mp own) h, same_trans own⟩
      by_cases drop : Same key candidate <;>
        simp [drop, lookup_cons, hit, ih] <;> rw [ite_eq_left own, ite_eq_left own]
    · by_cases drop : Same key candidate
      · have miss : ¬ Same query candidate := fun hit => own (same_trans hit (same_sym.mp drop))
        simp [drop, lookup_cons, miss, own, ih]
      · simp [drop, lookup_cons, own, ih]


theorem map_get (entries : Entries) (key default : Term) :
    Elixir.Map.«get/3» (.map entries) key default = .ok ((lookup entries key).getD default) := by
  simp only [Elixir.Map.«get/3», Term.getMapKeys_single]
  cases found : lookup entries key <;> simp [found]

theorem map_keys (keys : List Term) (entries : Entries) :
    Term.getMapKeys keys (.map entries) = (keys.mapM (lookup entries)).getD [] := rfl

def probeBinding (binding : Option Term) (rest : Term) : Except Exception Term :=
  match binding with
  | none => .ok missing
  | some value => «probe/2» value rest

theorem probe_object {root key rest : Term} {fields : Entries}
    (shape : Term.getMapKeys [.atom "__struct__", .atom "fields"] root =
      [.atom "Elixir.BeamJQ.Object", .map fields]) :
    «probe/2» root (.cons key rest) = probeBinding (lookup fields key) rest := by
  unfold «probe/2»
  simp only [shape]
  cases found : lookup fields key <;> simp [Erlang.maps.«find/2», probeBinding, found, missing]

theorem probe_null (key rest : Term) :
    «probe/2» nothing (.cons key rest) = .ok missing := by
  unfold «probe/2»
  rfl

theorem built_probe (fields : Entries) (order key rest : Term) :
    «probe/2» (objectTerm fields order) (.cons key rest) = probeBinding (lookup fields key) rest := by
  apply probe_object
  simp [objectTerm, Term.getMapKeys]

-- A branch is removed, has edits below it, or is wholly unrelated.
def project (plan path : Term) : Term :=
  match plan with
  | .atom "remove" => remove
  | .map entries =>
    match path with
    | .cons key rest =>
      match lookup entries key with
      | some child => project child rest
      | none => keep
    | .nil => if entries.isEmpty then keep else below
    | _ => keep
  | _ => keep
termination_by sizeOf path

theorem project_map_cons (entries : Entries) (key rest : Term) :
    project (.map entries) (.cons key rest) =
      ((lookup entries key).map (project · rest)).getD keep := by
  rw [project]
  cases lookup entries key <;> rfl

theorem project_empty (path : Term) : project (.map []) path = keep := by
  cases path <;> unfold project <;> rfl

theorem project_nonempty {plan : Term} (notRemove : plan ≠ remove) :
    project plan .nil ≠ remove := by
  cases plan <;> simp_all [project, remove, keep, below]
  split <;> simp

theorem project_enumerated (entries : Entries) (key rest : Term) :
    project (.map (Term.mapEntries entries)) (.cons key rest) =
      project (.map entries) (.cons key rest) := by
  simp [project_map_cons]

abbrev Distinct (entries : Entries) :=
  entries.Pairwise (fun a b => ¬ Same a.1 b.1)

def FieldEffect (before after changes : Entries) : Prop :=
  ∀ key rest,
    (project (.map changes) (.cons key rest) = keep →
      probeBinding (lookup after key) rest = probeBinding (lookup before key) rest) ∧
    (project (.map changes) (.cons key rest) = remove →
      probeBinding (lookup after key) rest = .ok missing)

def DeleteEffect (before after plan : Term) : Prop :=
  (project plan .nil = keep → after = before) ∧
  ∀ key rest,
    (project plan (.cons key rest) = keep → «probe/2» after (.cons key rest) = «probe/2» before (.cons key rest)) ∧
    (project plan (.cons key rest) = remove → «probe/2» after (.cons key rest) = .ok missing)

def pairs (entries : Entries) : Term :=
  Term.list (entries.map fun (key, value) => .tuple #[key, value])

end Elixir.BeamJQ.ObjectDeletionLawsTest
