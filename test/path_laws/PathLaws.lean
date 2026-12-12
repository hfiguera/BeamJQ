module

public import ArrayPaths
public import Erlang.program

@[expose] public section

namespace Elixir.BeamJQ.PathLawsTest

open Lynx (Term Exception)
open Elixir.BeamJQ.Path
open Erlang.erlang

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
  simp [untagged, «is_binary/1», «is_map/1», «is_list/1», Term.false,
    Lynx.Except.andAlso_true, map_get, okTerm]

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
    simp [null, okTerm, «is_map/1», «==/2», «is_binary/1», «is_number/1», «is_tuple/1»,
      Term.isMember, Term.false, Elixir.BeamJQ.Object.«from_map/1», Term.getMapKeys, writes]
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

private theorem object_child_witness {root key child : Term}
    (read : «object_child/2» root key = .ok (okTerm child)) :
    ∃ fields, ObjectAt root fields ∧ child = field fields key := by
  unfold «object_child/2» at read
  split at read
  · refine ⟨[], .missing, ?_⟩
    change child = .atom "nil"
    simpa [okTerm] using read.symm
  · cases root with
    | map entries =>
      dsimp only at read
      split at read
      · rename_i contents order keys
        have views := parts_from_keys keys
        cases contents <;>
          simp only [«is_map/1», Term.true, Term.false, Lynx.Except.andAlso_false,
            Lynx.Except.andAlso_true, Lynx.Except.guard_eq, Lynx.Except.tryWith_ok,
            Pure.pure, Except.pure] at read <;> try (simp [okTerm] at read)
        rename_i fields
        cases present : (fields.any fun entry =>
            Term.equalExact (Term.fuel structKey entry.1) structKey entry.1) <;>
          unfold structKey at present <;>
          simp only [«is_map_key/2», present, Bool.false_eq_true, ite_false, ite_true,
            Term.true, Term.false, Lynx.Except.ok_bind, «not/1», Lynx.Except.tryWith_ok,
            map_get] at read
        · have absent : «is_map_key/2» structKey (.map fields) = .ok Term.false := by
            simp only [«is_map_key/2», structKey, present, Bool.false_eq_true, ite_false]
          exact ⟨fields, .present _ _ order views ((lookup_absent _ _).mp absent),
            by simpa [okTerm] using read.symm⟩
        · simp at read
      · simp [okTerm] at read
    | _ => simp [Term.getMapKeys, okTerm] at read

private inductive Step (root key : Term) : Term → Prop
  | object (fields : Entries) (shape : ObjectAt root fields) (binary : Binary key) :
      Step root key (field fields key)
  | array (items : List Term) (index : Int) (shape : ArrayAt root items)
      (numeric : «numeric_key?/1» key = .ok Term.true)
      (selector : «index/1» key = .ok (.integer index))
      (lower : 0 ≤ arraySlot index items.length) (upper : arraySlot index items.length ≤ 536870911) :
      Step root key (arrayElement items (arraySlot index items.length))

private theorem child_step {root key child : Term}
    (read : «path_child/2» root key = .ok (okTerm child)) :
    Step root key child := by
  unfold «path_child/2» at read
  cases binary : «is_binary/1» key with
  | error => simp [binary] at read
  | ok test =>
    simp only [binary, Lynx.Except.ok_bind] at read
    split at read
    · obtain ⟨isNumber, numeric, read⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp read
      split at read
      · obtain ⟨items, index, shape, selector, lower, upper, rfl⟩ := array_child_witness numeric read
        exact .array items index shape numeric selector lower upper
      · simp [okTerm] at read
      · simp at read
    · obtain ⟨fields, obj, rfl⟩ := object_child_witness read
      exact .object fields obj ((binary_spec key).mp binary)
    · simp at read

private theorem valid_step {root key rest : Term}
    (valid : «valid_path?/2» root (.cons key rest) = .ok Term.true) :
    ∃ child, «path_child/2» root key = .ok (okTerm child) ∧ Step root key child ∧
      «valid_path?/2» child rest = .ok Term.true := by
  unfold «valid_path?/2» at valid
  obtain ⟨result, read, valid⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp valid
  split at valid
  · rename_i child
    exact ⟨child, read, child_step read, valid⟩
  · simp [Term.true] at valid

private theorem Step.access {root key child : Term} (step : Step root key child) :
    «access/2» root key = .ok (okTerm child) := by
  cases step with
  | object _ obj binary => exact read_key obj binary
  | array _ _ array numeric selector lower upper => exact read_array_index array numeric selector

private theorem Step.check {root key child : Term} (step : Step root key child) :
    «check_write/2» root key = .ok (.atom "ok") := by
  cases step with
  | object _ obj binary => exact allows_write obj binary
  | array _ _ array numeric selector lower upper =>
    exact check_array_write array numeric selector lower upper

private theorem Step.write {root key child : Term} (step : Step root key child) (value : Term) :
    ∃ updated, «put/3» root key value = .ok (okTerm updated) ∧
      «access/2» updated key = .ok (okTerm value) := by
  cases step with
  | object fields obj binary =>
    obtain ⟨updated, written, updatedObj⟩ := write_key obj binary value
    refine ⟨updated, written, ?_⟩
    simpa [field, lookup_cons, Term.equalExact_eq_decide] using read_key updatedObj binary
  | array _ _ array numeric selector lower upper =>
    exact read_updated_array array numeric selector lower upper value

private theorem different_exact {left right : Term}
    (different : «=/=/2» left right = .ok Term.true) :
    Term.equalExact (Term.fuel left right) left right = false := by
  cases eq : Term.equalExact (Term.fuel left right) left right with
  | false => rfl
  | true => simp only [«=/=/2», eq, ite_true, Term.true, Term.false] at different; simp at different

private theorem Step.sibling {root key child sibling : Term} (step : Step root key child)
    (distinct : «distinct_sibling?/3» root key sibling = .ok Term.true) (value : Term) :
    ∃ updated original, «put/3» root key value = .ok (okTerm updated) ∧
      «access/2» root sibling = .ok (okTerm original) ∧
      «access/2» updated sibling = .ok (okTerm original) := by
  cases step with
  | object fields obj binary =>
    have isBinary : «is_binary/1» key = .ok Term.true := (binary_spec key).mpr binary
    simp only [«distinct_sibling?/3», isBinary, Term.true, Lynx.Except.ok_bind,
      Lynx.Except.andAlso_eq_true] at distinct
    obtain ⟨siblingIsBinary, different⟩ := distinct
    have siblingBinary := (binary_spec sibling).mp siblingIsBinary
    have separate := different_exact different
    obtain ⟨updated, written, updatedObj⟩ := write_key obj binary value
    refine ⟨updated, field fields sibling, written, read_key obj siblingBinary, ?_⟩
    simpa only [field, lookup_cons, separate, Bool.false_eq_true, ite_false] using
      read_key updatedObj siblingBinary
  | array items index array numeric selector lower upper =>
    simp only [«distinct_sibling?/3», numeric_is_not_binary numeric, Term.false, Term.true,
      Lynx.Except.ok_bind, Lynx.Except.andAlso_eq_true] at distinct
    obtain ⟨numericSibling, distinct⟩ := distinct
    obtain ⟨siblingIndex, siblingSelector, stable, distinct⟩ :=
      distinct_array_slots array selector distinct
    exact preserve_array_sibling array numeric selector lower upper numericSibling siblingSelector
      stable distinct value

private theorem walk_step {root key rest child : Term}
    (read : «access/2» root key = .ok (okTerm child)) :
    «walk/2» root (.cons key rest) = «walk/2» child rest := by
  rw [«walk/2»]
  simp [read, okTerm]

private theorem replace_step {root key rest value child updatedChild : Term}
    (step : Step root key child)
    (replaced : «replace/3» child rest value = .ok (okTerm updatedChild)) :
    «replace/3» root (.cons key rest) value = «put/3» root key updatedChild := by
  rw [«replace/3»]
  simp [step.access, step.check, replaced, okTerm]

-- Induct on the path and show that each updated parent points to the updated child.
private theorem replace_and_walk (root path value : Term)
    (valid : «valid_path?/2» root path = .ok Term.true) :
    ∃ updated, «replace/3» root path value = .ok (okTerm updated) ∧
      «walk/2» updated path = .ok (okTerm value) := by
  cases path with
  | nil => exact ⟨value, by rw [«replace/3»]; rfl, by rw [«walk/2»]; rfl⟩
  | cons key rest =>
    obtain ⟨child, _, step, validTail⟩ := valid_step valid
    obtain ⟨changedChild, replaced, read⟩ := replace_and_walk child rest value validTail
    obtain ⟨updated, writes, readChild⟩ := step.write changedChild
    exact ⟨updated, (replace_step step replaced).trans writes, (walk_step readChild).trans read⟩
  | _ => unfold «valid_path?/2» at valid; simp [Term.true] at valid
termination_by sizeOf path

private theorem validate_path_limit {path : Term}
    (depth : «within_path_limit?/1» path = .ok Term.true) :
    «validate_path/1» (arrayTerm path) = .ok (okTerm path) := by
  unfold «within_path_limit?/1» at depth
  unfold «validate_path/1» «validate_depth/1» arrayTerm
  simp [«is_list/1», «is_tuple/1», «tuple_size/1», «element/2», «items/1»,
    «==/2», depth, okTerm, Term.true]

-- A one-field projection can reuse the read already performed for the update.
private theorem projected_write (dispatch : Lynx.Dispatcher) (root key child project value : Term)
    (binary : «is_binary/1» key = .ok Term.true)
    (step : Step root key child)
    (result : dispatch.pure project #[child] = .ok (okTerm value)) :
    «update_field/3» dispatch root key project =
      «set/3» root (arrayTerm (.list [key])) value := by
  have validated := validate_path_limit (path := .list [key]) (by rfl)
  have leaf : «replace/3» child .nil value = .ok (okTerm value) := by rw [«replace/3»]; rfl
  have replaced := replace_step step leaf
  obtain ⟨bytes, valid, rfl⟩ := (binary_spec key).mp binary
  simp [«update_field/3», step.access, result, «set/3», validated, replaced, okTerm, Term.list]

theorem projected_field_law (depth : Nat) (root key : Term)
    (required : «projected_field_matches_path_write:requires/2» root key = .ok Term.true) :
    Lynx.apply «projected_field_matches_path_write:ensures/2» Erlang.program.fun_table depth root key =
      .ok Term.true := by
  unfold «projected_field_matches_path_write:requires/2» at required
  obtain ⟨binary, valid⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp required
  obtain ⟨child, _, step, _⟩ := valid_step valid
  let dispatch := Lynx.Dispatcher.ofTable Erlang.program.fun_table depth
  let project := Term.function false "Elixir.BeamJQ.PathLawsTest" "wrap_field" 1 #[]
  let value := arrayTerm (.list [child])
  have projected : dispatch.pure project #[child] = .ok (okTerm value) := by
    unfold dispatch project
    rw [Erlang.program.«Elixir.BeamJQ.PathLawsTest:wrap_field/1».pure]
    rfl
  have same := projected_write dispatch root key child project value binary step projected
  obtain ⟨updated, written, _⟩ := step.write value
  have validated := validate_path_limit (path := .list [key]) (by rfl)
  have leaf : «replace/3» child .nil value = .ok (okTerm value) := by rw [«replace/3»]; rfl
  have replaced := (replace_step step leaf).trans written
  have success : «set/3» root (arrayTerm (.list [key])) value = .ok (okTerm updated) := by
    simp [«set/3», validated, replaced, okTerm, Term.list]
  rw [success] at same
  unfold dispatch project at same
  unfold value arrayTerm at success
  simp [Lynx.apply, «projected_field_matches_path_write:ensures/2», step.access, okTerm, same, success, «=:=/2»]

theorem read_back_law (root path value : Term)
    (required : «reads_back:requires/3» root path value = .ok Term.true) :
    «reads_back:ensures/3» root path value = .ok Term.true := by
  simp only [«reads_back:requires/3», Term.true, Lynx.Except.andAlso_eq_true] at required
  obtain ⟨valid, depth⟩ := required
  obtain ⟨updated, replaced, read⟩ := replace_and_walk root path value valid
  have validated := validate_path_limit depth
  unfold arrayTerm at validated
  simp [«reads_back:ensures/3», «read_back/3», «get/2», «set/3», okTerm, validated, replaced, read]

theorem actual_update_write_law (root path value deletions source : Term)
    (required : «update_assignment_reaches_the_production_path_writer:requires/5»
      root path value deletions source = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «update_assignment_reaches_the_production_path_writer:ensures/5»
        Erlang.program.fun_table depth root path value deletions source = .ok Term.true := by
  simp only [«update_assignment_reaches_the_production_path_writer:requires/5», Term.true,
    Lynx.Except.andAlso_eq_true] at required
  obtain ⟨valid, depthBound⟩ := required
  obtain ⟨updated, replaced, read⟩ := replace_and_walk root path value valid
  have validated := validate_path_limit depthBound
  refine ⟨0, fun depth _ => ?_⟩
  unfold Lynx.apply «update_assignment_reaches_the_production_path_writer:ensures/5» «updated_path/5»
    Elixir.BeamJQ.Evaluator.Assignment.«update/6» Elixir.BeamJQ.Evaluator.Search.«first/2»
  simp only [Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind,
    Erlang.program.«Elixir.BeamJQ.PathLawsTest:observation/1».pure, «observation/1»]
  unfold Elixir.BeamJQ.Evaluator.Assignment.«finish_update/5»
  simp only [Term.list, Term.getMapKeys, List.find?_cons, Term.equalExact_eq_decide]
  unfold Elixir.BeamJQ.Evaluator.Assignment.«write/6»
  rw [Erlang.program.«Elixir.BeamJQ.Path:set/3».pure]
  unfold «Elixir.BeamJQ.Path:set/3» «set/3»
  unfold arrayTerm at validated
  simp [validated, replaced, «get/2», read, okTerm, «=:=/2»]

-- Traverse the shared prefix before comparing two sibling slots at the same parent.
private theorem sibling_after_replace (root commonPath key rest sibling value writePath siblingPath : Term)
    (writePathIs : «++/2» commonPath (.cons key rest) = .ok writePath)
    (siblingPathIs : «++/2» commonPath (.cons sibling .nil) = .ok siblingPath)
    (valid : «valid_path?/2» root writePath = .ok Term.true)
    (siblingValid : «sibling_path?/4» root commonPath key sibling = .ok Term.true) :
    ∃ updated original, «replace/3» root writePath value = .ok (okTerm updated) ∧
      «walk/2» root siblingPath = .ok (okTerm original) ∧
      «walk/2» updated siblingPath = .ok (okTerm original) := by
  cases commonPath with
  | nil =>
    simp only [«++/2», Except.ok.injEq] at writePathIs siblingPathIs
    subst writePath siblingPath
    unfold «sibling_path?/4» at siblingValid
    obtain ⟨child, _, step, validTail⟩ := valid_step valid
    obtain ⟨changedChild, replaced, _⟩ := replace_and_walk child rest value validTail
    obtain ⟨updated, original, writes, oldSibling, newSibling⟩ := step.sibling siblingValid changedChild
    refine ⟨updated, original, (replace_step step replaced).trans writes, ?_, ?_⟩
    · rw [walk_step oldSibling, «walk/2»]
      rfl
    · rw [walk_step newSibling, «walk/2»]
      rfl
  | cons head tail =>
    simp only [«++/2»] at writePathIs siblingPathIs
    obtain ⟨writeTail, writeAppended, writeCons⟩ :=
      (Lynx.Except.bind_eq_ok _ _ _).mp writePathIs
    obtain ⟨siblingTail, siblingAppended, siblingCons⟩ :=
      (Lynx.Except.bind_eq_ok _ _ _).mp siblingPathIs
    simp only [Except.ok.injEq] at writeCons siblingCons
    subst writePath siblingPath
    obtain ⟨child, pathChild, step, validTail⟩ := valid_step valid
    unfold «sibling_path?/4» at siblingValid
    simp [pathChild, okTerm] at siblingValid
    obtain ⟨changedChild, siblingValue, replaced, oldRead, newRead⟩ :=
      sibling_after_replace child tail key rest sibling value writeTail siblingTail
        writeAppended siblingAppended validTail siblingValid
    obtain ⟨updated, writes, readChild⟩ := step.write changedChild
    exact ⟨updated, siblingValue, (replace_step step replaced).trans writes,
      (walk_step step.access).trans oldRead, (walk_step readChild).trans newRead⟩
  | _ => simp [«++/2»] at writePathIs
termination_by sizeOf commonPath

theorem preserves_sibling_law (root commonPath key rest sibling value : Term)
    (required : «preserves_sibling:requires/6» root commonPath key rest sibling value = .ok Term.true) :
    «preserves_sibling:ensures/6» root commonPath key rest sibling value = .ok Term.true := by
  unfold «preserves_sibling:requires/6» at required
  obtain ⟨writePath, writePathIs, paths⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp required
  obtain ⟨siblingPath, siblingPathIs, paths⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp paths
  simp only [«valid_sibling_paths?/3», Term.true, Lynx.Except.andAlso_eq_true] at paths
  obtain ⟨⟨⟨valid, writeDepth⟩, siblingDepth⟩, siblingValid⟩ := paths
  obtain ⟨updated, original, replaced, oldRead, newRead⟩ :=
    sibling_after_replace root commonPath key rest sibling value writePath siblingPath
      writePathIs siblingPathIs valid siblingValid
  have writeValidated := validate_path_limit writeDepth
  have siblingValidated := validate_path_limit siblingDepth
  unfold arrayTerm at writeValidated siblingValidated
  simp [«preserves_sibling:ensures/6», writePathIs, siblingPathIs, «preserves_field?/4»,
    «get/2», «set/3», writeValidated, siblingValidated, replaced, oldRead, newRead, okTerm]

end Elixir.BeamJQ.PathLawsTest
