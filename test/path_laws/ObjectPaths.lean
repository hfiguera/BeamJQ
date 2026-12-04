module

public import Elixir.BeamJQ.PathLawsTest

@[expose] public section

namespace Elixir.BeamJQ.PathLawsTest

open Lynx (Term Exception)
open Elixir.BeamJQ.Path
open Erlang.erlang

private def okTerm (value : Term) : Term := .tuple #[.atom "ok", value]
private def null : Term := .atom "nil"
private def structKey : Term := .atom "__struct__"
private def fieldsKey : Term := .atom "fields"
private def orderKey : Term := .atom "reverse_keys"
private def objectTag : Term := .atom "Elixir.BeamJQ.Object"

private abbrev Entries := List (Term × Term)

-- Look up struct fields by name because Lynx map updates retain shadowed entries.
private def parts (entries : Entries) (fields : Entries) (order : Term) : Prop :=
  Term.mapLookup entries structKey = some objectTag ∧
    Term.mapLookup entries fieldsKey = some (.map fields) ∧
    Term.mapLookup entries orderKey = some order

private def Binary (key : Term) : Prop :=
  ∃ bytes valid, key = .bitstring bytes 0 valid

private def field (entries : Entries) (key : Term) : Term :=
  (Term.mapLookup entries key).getD null

private theorem mapKeys (keys : List Term) (entries : Entries) :
    Term.getMapKeys keys (.map entries) = (keys.mapM (Term.mapLookup entries)).getD [] := rfl

private theorem lookup_cons (entries : Entries) (lookup key value : Term) :
    Term.mapLookup ((key, value) :: entries) lookup =
      if Term.equalExact (Term.fuel lookup key) lookup key then some value
      else Term.mapLookup entries lookup := by
  by_cases equal : Term.equalExact (Term.fuel lookup key) lookup key = true <;>
    simp_all only [Term.mapLookup, List.find?_cons, Bool.not_eq_true, ↓reduceIte,
      Bool.false_eq_true, Option.map_some]

private theorem lookup_absent (entries : Entries) (key : Term) :
    «is_map_key/2» key (.map entries) = .ok Term.false ↔ Term.mapLookup entries key = none := by
  simp [«is_map_key/2», Term.mapLookup, List.find?_eq_none]

private theorem map_get (entries : Entries) (key : Term) :
    Elixir.Map.«get/2» (.map entries) key = .ok (field entries key) := by
  simp only [Elixir.Map.«get/2», Elixir.Map.«get/3», Term.getMapKeys_single, field, null]
  cases Term.mapLookup entries key <;> rfl

private theorem keys_of_parts {entries fields order} (h : parts entries fields order) :
    Term.getMapKeys [structKey] (.map entries) = [objectTag] ∧
      Term.getMapKeys [structKey, fieldsKey] (.map entries) = [objectTag, .map fields] ∧
      Term.getMapKeys [structKey, fieldsKey, orderKey] (.map entries) =
        [objectTag, .map fields, order] := by
  rcases h with ⟨tag, contents, keys⟩
  simp [mapKeys, List.mapM, List.mapM.loop, Bind.bind, tag, contents, keys]

private theorem access_nil {key : Term} (binary : Binary key) :
    «access/2» null key = .ok (okTerm null) := by
  obtain ⟨bytes, valid, rfl⟩ := binary
  unfold null
  rw [«access/2»] <;> first | rfl | (intro item impossible; cases impossible)

private theorem access_object {entries fields order key}
    (h : parts entries fields order) (plain : Term.mapLookup fields structKey = none)
    (binary : Binary key) :
    «access/2» (.map entries) key = .ok (okTerm (field fields key)) := by
  obtain ⟨bytes, valid, rfl⟩ := binary
  have tagged := (keys_of_parts h).2.1
  have untagged : Term.getMapKeys [structKey, fieldsKey] (.map fields) = [] := by
    simp [mapKeys, List.mapM, List.mapM.loop, Bind.bind, plain]
  unfold structKey fieldsKey at tagged untagged
  unfold objectTag at tagged
  rw [«access/2»] <;> try (intro item impossible; cases impossible)
  simp only [tagged]
  rw [«access/2»] <;> try (intro item impossible; cases impossible)
  simp [untagged, «is_binary/1», «is_map/1», Lynx.Except.andAlso_true, map_get, okTerm]

private theorem parts_from_keys {entries : Entries} {contents order : Term}
    (keys : Term.getMapKeys [structKey, fieldsKey, orderKey] (.map entries) =
      [objectTag, contents, order]) :
    Term.mapLookup entries structKey = some objectTag ∧
      Term.mapLookup entries fieldsKey = some contents ∧
      Term.mapLookup entries orderKey = some order := by
  cases tag : Term.mapLookup entries structKey <;>
    cases fields : Term.mapLookup entries fieldsKey <;>
    cases rev : Term.mapLookup entries orderKey <;>
    simp_all [mapKeys, List.mapM, List.mapM.loop, Bind.bind]

private theorem map_update {entries : Entries} {key old : Term}
    (present : Term.mapLookup entries key = some old) (value : Term) :
    Erlang.maps.«update/3» key value (.map entries) = .ok (.map ((key, value) :: entries)) := by
  have found := congrArg Option.isSome present
  simp [Term.mapLookup] at found
  simp [Erlang.maps.«update/3», found]

private theorem write_fields {entries fields order : _}
    (h : parts entries fields order) (key value : Term) :
    ∃ updated newOrder, Elixir.BeamJQ.Object.«put/3» (.map entries) key value = .ok (.map updated) ∧
      parts updated ((key, value) :: fields) newOrder := by
  have keys := (keys_of_parts h).2.2
  unfold structKey fieldsKey orderKey objectTag at keys
  have present := h.2.1
  have rev := h.2.2
  have revAfter : Term.mapLookup ((fieldsKey, .map ((key, value) :: fields)) :: entries)
      orderKey = some order := by
    simpa [lookup_cons, orderKey, fieldsKey] using rev

  let presentKey := fields.any (fun entry => Term.equalExact (Term.fuel key entry.1) key entry.1)
  have result : «is_map_key/2» key (.map fields) =
      .ok (if presentKey then Term.true else Term.false) := rfl
  let newOrder := if presentKey then order else .cons key order
  let updated := (orderKey, newOrder) :: (fieldsKey, .map ((key, value) :: fields)) :: entries
  have updatedFields := map_update present (.map ((key, value) :: fields))
  have updatedOrder := map_update revAfter newOrder
  unfold fieldsKey at updatedFields updatedOrder
  unfold orderKey at updatedOrder
  have writes : Elixir.BeamJQ.Object.«put/3» (.map entries) key value = .ok (.map updated) := by
    unfold Elixir.BeamJQ.Object.«put/3»
    simp only [keys, result]
    cases existsKey : presentKey <;>
      simp [newOrder, existsKey] at updatedOrder <;>
      simp [existsKey, Term.isMember, «is_map/1», Erlang.maps.«put/3»,
        updatedFields, updatedOrder, updated, newOrder, orderKey, fieldsKey, Term.true, Term.false]
  refine ⟨updated, newOrder, writes, ?_⟩
  have tag := h.1
  simpa [parts, updated, lookup_cons, orderKey, fieldsKey, structKey] using tag

private theorem struct_is_not_binary {key : Term} (binary : Binary key) :
    Term.equalExact (Term.fuel structKey key) structKey key = false := by
  obtain ⟨bytes, valid, rfl⟩ := binary
  rw [Term.equalExact_eq_decide, Term.compareExact_step]
  rfl

private inductive ObjectAt : Term → Entries → Prop
  | missing : ObjectAt null []
  | present (entries fields : Entries) (order : Term)
      (shape : parts entries fields order) (plain : Term.mapLookup fields structKey = none) :
      ObjectAt (.map entries) fields

private theorem read_key {root fields key} (obj : ObjectAt root fields) (binary : Binary key) :
    «access/2» root key = .ok (okTerm (field fields key)) := by
  cases obj with
  | missing => exact access_nil binary
  | present _ _ _ shape plain => exact access_object shape plain binary

private theorem empty_parts :
    parts [(orderKey, .nil), (structKey, objectTag), (fieldsKey, .map [])] [] .nil := by
  simp [parts, orderKey, fieldsKey, structKey, Term.mapLookup]

private theorem write_key {root fields key} (obj : ObjectAt root fields)
    (binary : Binary key) (value : Term) :
    ∃ updated, «put/3» root key value = .ok (okTerm updated) ∧
      ObjectAt updated ((key, value) :: fields) := by
  have plainAfter (fields : Entries) (plain : Term.mapLookup fields structKey = none) :
      Term.mapLookup ((key, value) :: fields) structKey = none := by
    simp only [lookup_cons, struct_is_not_binary binary, Bool.false_eq_true, ite_false, plain]
  obtain ⟨bytes, valid, rfl⟩ := binary
  have binary : Binary (.bitstring bytes 0 valid) := ⟨bytes, valid, rfl⟩
  cases obj with
  | missing =>
    obtain ⟨updated, order, writes, shape⟩ := write_fields empty_parts (.bitstring bytes 0 valid) value
    refine ⟨.map updated, ?_, .present _ _ order shape (plainAfter [] rfl)⟩
    rw [«put/3»] <;> try (intro item impossible; cases impossible)
    unfold fieldsKey orderKey structKey objectTag at writes
    simp [null, okTerm, «is_map/1», «==/2», «is_binary/1», Term.isMember,
      Term.false, Elixir.BeamJQ.Object.«from_map/1», Term.getMapKeys, writes]
  | present entries fields order shape plain =>
    obtain ⟨updated, newOrder, writes, newShape⟩ := write_fields shape (.bitstring bytes 0 valid) value
    refine ⟨.map updated, ?_, .present _ _ newOrder newShape (plainAfter fields plain)⟩
    have tagged := (keys_of_parts shape).1
    unfold structKey objectTag at tagged
    rw [«put/3»] <;> try (intro item impossible; cases impossible)
    have truthy : Term.isMember (.map entries) [.atom "false", .atom "nil"] = Term.false := by
      simp [Term.isMember, Term.equalExact_eq_decide, Term.compareExact_step, Term.Compare.compareStep]
    simp [okTerm, «is_map/1», «is_binary/1», truthy, Term.false,
      Elixir.BeamJQ.Object.«from_map/1», tagged, writes]

private theorem allows_write {root fields key} (obj : ObjectAt root fields) (binary : Binary key) :
    «check_write/2» root key = .ok (.atom "ok") := by
  obtain ⟨bytes, valid, rfl⟩ := binary
  cases obj <;> rfl

private theorem binary_spec (key : Term) : «is_binary/1» key = .ok Term.true ↔ Binary key := by
  cases key <;> simp [«is_binary/1», Binary, Term.true, Term.false]
  rename_i bytes bits valid
  by_cases aligned : bits = 0
  · subst bits
    simp
  · simp [aligned]

private theorem object_step {root key rest : Term}
    (valid : «object_path?/2» root (.cons key rest) = .ok Term.true) :
    ∃ fields, Binary key ∧ ObjectAt root fields ∧
      «object_path?/2» (field fields key) rest = .ok Term.true := by
  unfold «object_path?/2» at valid
  simp only [Term.true, Lynx.Except.andAlso_eq_true] at valid
  obtain ⟨binary, down⟩ := valid
  have isBinary := (binary_spec key).mp binary
  cases root with
  | atom name =>
    by_cases missing : name = "nil"
    · subst name
      exact ⟨[], isBinary, .missing, down⟩
    · simp [missing, Term.getMapKeys] at down
  | map entries =>
    split at down
    · rename_i impossible
      cases impossible
    · split at down
      · rename_i fields order keys
        have views := parts_from_keys keys
        cases present : (fields.any fun entry =>
            Term.equalExact (Term.fuel structKey entry.1) structKey entry.1) <;>
          unfold structKey at present <;>
          simp only [«is_map_key/2», present, Bool.false_eq_true, ite_false, ite_true,
            Term.true, Term.false, Lynx.Except.ok_bind, map_get] at down
        · have absent : «is_map_key/2» structKey (.map fields) = .ok Term.false := by
            simp only [«is_map_key/2», structKey, present, Bool.false_eq_true, ite_false]
          exact ⟨fields, isBinary, .present _ _ order views ((lookup_absent _ _).mp absent), down⟩
        · simp at down
      · simp at down
  | _ => simp [Term.getMapKeys] at down

private theorem read_step {root fields key rest}
    (obj : ObjectAt root fields) (binary : Binary key) :
    «walk/2» root (.cons key rest) = «walk/2» (field fields key) rest := by
  rw [«walk/2»]
  simp [read_key obj binary, okTerm]

private theorem write_step {root key rest value child : Term}
    {entries : Entries} (obj : ObjectAt root entries) (binary : Binary key)
    (replaced : «replace/3» (field entries key) rest value = .ok (okTerm child)) :
    «replace/3» root (.cons key rest) value = «put/3» root key child := by
  rw [«replace/3»]
  simp [read_key obj binary, allows_write obj binary, replaced, okTerm]

-- Induct on the path and show that each updated parent points to the updated child.
private theorem replace_and_walk (root path value : Term)
    (valid : «object_path?/2» root path = .ok Term.true) :
    ∃ updated, «replace/3» root path value = .ok (okTerm updated) ∧
      «walk/2» updated path = .ok (okTerm value) := by
  cases path with
  | nil => exact ⟨value, by rw [«replace/3»]; rfl, by rw [«walk/2»]; rfl⟩
  | cons key rest =>
    obtain ⟨fields, binary, obj, validTail⟩ := object_step valid
    obtain ⟨child, replaced, read⟩ := replace_and_walk (field fields key) rest value validTail
    obtain ⟨updated, writes, updatedObj⟩ := write_key obj binary child
    refine ⟨updated, (write_step obj binary replaced).trans writes, ?_⟩
    rw [read_step updatedObj binary]
    simpa [field, lookup_cons, Term.equalExact_eq_decide] using read
  | _ => unfold «object_path?/2» at valid; simp [Term.true] at valid
termination_by sizeOf path

private def arrayPath (path : Term) : Term := .tuple #[.atom "array", path]

private theorem validate_object_path {path : Term}
    (depth : «within_path_limit?/1» path = .ok Term.true) :
    «validate_path/1» (arrayPath path) = .ok (okTerm path) := by
  unfold «within_path_limit?/1» at depth
  unfold «validate_path/1» «validate_depth/1» arrayPath
  simp [«is_list/1», «is_tuple/1», «tuple_size/1», «element/2», «items/1»,
    «==/2», depth, okTerm, Term.true]

theorem read_back_law (root path value : Term)
    (required : «reads_back:requires/3» root path value = .ok Term.true) :
    «reads_back:ensures/3» root path value = .ok Term.true := by
  simp only [«reads_back:requires/3», Term.true, Lynx.Except.andAlso_eq_true] at required
  obtain ⟨valid, depth⟩ := required
  obtain ⟨updated, replaced, read⟩ := replace_and_walk root path value valid
  have validated := validate_object_path depth
  simp [«reads_back:ensures/3», «read_back/3», «get/2», «set/3», okTerm,
    show «validate_path/1» (.tuple #[.atom "array", path]) = .ok (okTerm path) from validated,
    replaced, read]

-- The two paths share the prefix, then diverge at distinct keys in the same object.
private theorem sibling_after_replace (root commonPath key rest sibling value writePath siblingPath : Term)
    (writePathIs : «++/2» commonPath (.cons key rest) = .ok writePath)
    (siblingPathIs : «++/2» commonPath (.cons sibling .nil) = .ok siblingPath)
    (valid : «object_path?/2» root writePath = .ok Term.true)
    (binarySibling : Binary sibling)
    (distinct : Term.equalExact (Term.fuel sibling key) sibling key = false) :
    ∃ updated original, «replace/3» root writePath value = .ok (okTerm updated) ∧
      «walk/2» root siblingPath = .ok (okTerm original) ∧
      «walk/2» updated siblingPath = .ok (okTerm original) := by
  cases commonPath with
  | nil =>
    simp only [«++/2», Except.ok.injEq] at writePathIs siblingPathIs
    subst writePath siblingPath
    obtain ⟨fields, binaryKey, obj, validTail⟩ := object_step valid
    obtain ⟨child, replaced, _⟩ := replace_and_walk (field fields key) rest value validTail
    obtain ⟨updated, writes, updatedObj⟩ := write_key obj binaryKey child
    refine ⟨updated, field fields sibling, (write_step obj binaryKey replaced).trans writes, ?_, ?_⟩
    · rw [read_step obj binarySibling, «walk/2»]
      rfl
    · rw [read_step updatedObj binarySibling, «walk/2»]
      simp only [okTerm, field, lookup_cons, distinct, Bool.false_eq_true, ite_false, Pure.pure, Except.pure]
  | cons head tail =>
    simp only [«++/2»] at writePathIs siblingPathIs
    obtain ⟨writeTail, writeAppended, writeCons⟩ :=
      (Lynx.Except.bind_eq_ok _ _ _).mp writePathIs
    obtain ⟨siblingTail, siblingAppended, siblingCons⟩ :=
      (Lynx.Except.bind_eq_ok _ _ _).mp siblingPathIs
    simp only [Except.ok.injEq] at writeCons siblingCons
    subst writePath siblingPath
    obtain ⟨fields, binaryHead, obj, validTail⟩ := object_step valid
    obtain ⟨child, siblingValue, replaced, oldRead, newRead⟩ :=
      sibling_after_replace (field fields head) tail key rest sibling value writeTail siblingTail
        writeAppended siblingAppended validTail binarySibling distinct
    obtain ⟨updated, writes, updatedObj⟩ := write_key obj binaryHead child
    refine ⟨updated, siblingValue, (write_step obj binaryHead replaced).trans writes, ?_, ?_⟩
    · rw [read_step obj binaryHead, oldRead]
    · rw [read_step updatedObj binaryHead]
      simpa [field, lookup_cons, Term.equalExact_eq_decide] using newRead
  | _ => simp [«++/2»] at writePathIs
termination_by sizeOf commonPath

theorem preserves_sibling_law (root commonPath key rest sibling value : Term)
    (required : «preserves_sibling:requires/6» root commonPath key rest sibling value = .ok Term.true) :
    «preserves_sibling:ensures/6» root commonPath key rest sibling value = .ok Term.true := by
  simp only [«preserves_sibling:requires/6», Term.true, Lynx.Except.andAlso_eq_true] at required
  obtain ⟨⟨binary, distinct⟩, paths⟩ := required
  have binarySibling := (binary_spec sibling).mp binary
  have different : Term.equalExact (Term.fuel sibling key) sibling key = false := by
    cases equal : Term.equalExact (Term.fuel sibling key) sibling key with
    | false => rfl
    | true =>
      simp only [«=/=/2», equal, ite_true, Term.true, Term.false] at distinct
      simp at distinct
  obtain ⟨writePath, writePathIs, paths⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp paths
  obtain ⟨siblingPath, siblingPathIs, paths⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp paths
  simp only [«valid_sibling_paths?/3», Lynx.Except.andAlso_eq_true] at paths
  obtain ⟨⟨valid, writeDepth⟩, siblingDepth⟩ := paths
  obtain ⟨updated, original, replaced, oldRead, newRead⟩ :=
    sibling_after_replace root commonPath key rest sibling value writePath siblingPath
      writePathIs siblingPathIs valid binarySibling different
  have writeValidated := validate_object_path writeDepth
  have siblingValidated := validate_object_path siblingDepth
  unfold arrayPath at writeValidated siblingValidated
  simp [«preserves_sibling:ensures/6», writePathIs, siblingPathIs, «preserves_field?/4»,
    «get/2», «set/3», writeValidated, siblingValidated, replaced, oldRead, newRead, okTerm]

end Elixir.BeamJQ.PathLawsTest
