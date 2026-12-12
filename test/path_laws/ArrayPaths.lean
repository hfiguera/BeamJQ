module

public import Elixir.BeamJQ.PathLawsTest

@[expose] public section

namespace Elixir.BeamJQ.PathLawsTest

open Lynx (Term Exception)
open Elixir.BeamJQ.Path
open Erlang.erlang

def okTerm (value : Term) : Term := .tuple #[.atom "ok", value]
def null : Term := .atom "nil"
def arrayTerm (items : Term) : Term := .tuple #[.atom "array", items]

def arraySlot (index size : Int) : Int := if index < 0 then size + index else index
def arrayElement (items : List Term) (position : Int) : Term :=
  if position < 0 then null else (items[position.toNat]?).getD null

def writeSlot (items : List Term) (position : Nat) (value : Term) : List Term :=
  if position < items.length then items.set position value
  else items ++ (List.replicate (position - items.length) null ++ [value])

@[simp] theorem length_list (items : List Term) :
    «length/1» (Term.list items) = .ok (.integer items.length) := by
  induction items with
  | nil => rfl
  | cons head tail ih =>
    simp [«length/1», ih]

@[simp] theorem is_list_list (items : List Term) :
    «is_list/1» (Term.list items) = .ok Term.true := by
  cases items <;> rfl

private theorem append_lists (left right : List Term) :
    «++/2» (Term.list left) (Term.list right) = .ok (Term.list (left ++ right)) := by
  induction left with
  | nil => rfl
  | cons head tail ih => simp [Term.list, «++/2», ih]

theorem compare_lt_int (left right : Int) :
    «</2» (.integer left) (.integer right) =
      .ok (if left < right then Term.true else Term.false) := by
  simp [«</2», Term.compare_integers, Int.compare_eq_lt]

theorem compare_le_int (left right : Int) :
    «=</2» (.integer left) (.integer right) =
      .ok (if left ≤ right then Term.true else Term.false) := by
  simp [«=</2», Term.compare_integers, Int.isLE_compare]

theorem compare_ge_int (left right : Int) :
    «>=/2» (.integer left) (.integer right) =
      .ok (if left ≥ right then Term.true else Term.false) := by
  simp [«>=/2», Term.compare_integers, Int.isGE_compare]

private theorem duplicate_acc (count : Nat) (value : Term) (acc : List Term) :
    Elixir.List.«duplicate/3» (.integer count) value (Term.list acc) =
      .ok (Term.list (List.replicate count value ++ acc)) := by
  induction count generalizing acc with
  | zero => change Elixir.List.«duplicate/3» (.integer 0) value (Term.list acc) = _; unfold Elixir.List.«duplicate/3»; rfl
  | succ count ih =>
    rw [Elixir.List.«duplicate/3»] <;> try (intro impossible; cases impossible)
    have previous : (↑(count + 1) : Int) - 1 = ↑count := by omega
    simp only [«-/2», Lynx.Except.ok_bind, previous]
    simpa [List.replicate_succ', List.append_assoc] using ih (value :: acc)

private theorem duplicate_list (count : Nat) (value : Term) :
    Elixir.List.«duplicate/2» value (.integer count) =
      .ok (Term.list (List.replicate count value)) := by
  have ge : (0 : Int) ≤ count := by omega
  simp [Elixir.List.«duplicate/2», «is_integer/1», ge,
    duplicate_acc count value [], Term.true]

private theorem replace_item (items : List Term) (position : Nat) (value : Term) :
    Elixir.List.«do_replace_at/3» (Term.list items) (.integer position) value =
      .ok (Term.list (items.set position value)) := by
  induction items generalizing position with
  | nil => rw [Elixir.List.«do_replace_at/3»]; rfl
  | cons head tail ih =>
    cases position with
    | zero => change Elixir.List.«do_replace_at/3» (.cons head (Term.list tail)) (.integer 0) value = _; unfold Elixir.List.«do_replace_at/3»; rfl
    | succ position =>
      have previous : (↑position : Int) + 1 - 1 = ↑position := by omega
      simp only [Term.list]
      rw [Elixir.List.«do_replace_at/3»] <;> try (intro impossible; cases impossible)
      simp [previous, ih position, Term.list]

private theorem list_replace (items : List Term) (position : Nat) (value : Term) :
    Elixir.List.«replace_at/3» (Term.list items) (.integer position) value =
      .ok (Term.list (items.set position value)) := by
  have nonnegative : ¬ (↑position : Int) < 0 := by omega
  simp [Elixir.List.«replace_at/3», «is_integer/1», nonnegative,
    Term.true, Term.false, replace_item]

theorem modeled_slot (index size : Int) :
    «slot/2» (.integer index) (.integer size) = .ok (.integer (arraySlot index size)) := by
  by_cases negative : index < 0 <;>
    simp [«slot/2», negative, arraySlot, Term.true, Term.false]

private theorem normalize_slot (index size : Int) :
    «normalize_index/2» (.integer index) (.integer size) = .ok (.integer (arraySlot index size)) := by
  by_cases negative : index < 0 <;>
    simp [«normalize_index/2», Elixir.BeamJQ.ArrayDeletion.«position/2», negative, arraySlot, Term.true, Term.false]

private theorem write_index_value {key : Term} {index size : Int}
    (keyIndex : «index/1» key = .ok (.integer index))
    (lower : 0 ≤ arraySlot index size) (upper : arraySlot index size ≤ 536870911) :
    «write_index/2» key (.integer size) = .ok (okTerm (.integer (arraySlot index size))) := by
  have nonnegative : ¬ arraySlot index size < 0 := by omega
  have withinLimit : ¬ arraySlot index size > 536870911 := by omega
  simp [«write_index/2», «write_position/1», keyIndex, normalize_slot, nonnegative, withinLimit, Term.false, okTerm]

private theorem array_at_position (items : List Term) (position : Nat) :
    «array_at_position/2» (Term.list items) (.integer position) = .ok ((items[position]?).getD null) := by
  induction items generalizing position with
  | nil => rw [«array_at_position/2»]; rfl
  | cons head tail ih =>
    cases position with
    | zero =>
      change «array_at_position/2» (.cons head (Term.list tail)) (.integer 0) = _
      unfold «array_at_position/2»
      rfl
    | succ position =>
      have previous : (↑position : Int) + 1 - 1 = ↑position := by omega
      simp only [Term.list]
      rw [«array_at_position/2»]
      · simpa [previous] using ih position
      · intro impossible
        cases impossible

private theorem array_at_signed (items : List Term) (index : Int) :
    «array_at/2» (Term.list items) (.integer index) =
      .ok (arrayElement items (arraySlot index items.length)) := by
  by_cases negative : index < 0
  · have normalized := normalize_slot index items.length
    unfold «array_at/2»
    simp only [compare_lt_int, negative, ite_true, Term.true, Lynx.Except.guard_eq,
      Lynx.Except.tryWith_ok, length_list, Lynx.Except.ok_bind, normalized]
    by_cases tooNegative : arraySlot index items.length < 0
    · simp [arrayElement, tooNegative, null]
    · have nonnegative : (↑(arraySlot index items.length).toNat : Int) =
          arraySlot index items.length := by omega
      simp only [tooNegative, ite_false, Term.false, arrayElement]
      exact nonnegative ▸ array_at_position items (arraySlot index items.length).toNat
  · have nonnegative : (↑index.toNat : Int) = index := by omega
    unfold «array_at/2»
    simpa [arraySlot, arrayElement, negative, nonnegative, Term.false] using
      array_at_position items index.toNat

private theorem write_slot_length (items : List Term) (position : Nat) (value : Term)
    (inBounds : position < items.length) :
    (writeSlot items position value).length = items.length := by
  simp [writeSlot, inBounds]

-- Observation is by absolute slot, including slots outside the old array.
private theorem write_slot_element (items : List Term) (position : Nat) (value : Term) (observe : Int) :
    arrayElement (writeSlot items position value) observe =
      if observe = (position : Int) then value else arrayElement items observe := by
  by_cases negative : observe < 0
  · have different : observe ≠ (position : Int) := by omega
    simp [arrayElement, negative, different]
  · have ofNat : (↑observe.toNat : Int) = observe := by omega
    have exactSlot : observe = (position : Int) ↔ observe.toNat = position := by omega
    simp only [arrayElement, negative, ite_false, exactSlot]
    by_cases inBounds : position < items.length
    · by_cases same : observe.toNat = position
      · simp [writeSlot, inBounds, same]
      · simp [writeSlot, inBounds, same, Ne.symm same]
    · simp only [writeSlot, inBounds, ite_false]
      by_cases inside : observe.toNat < items.length
      · have different : observe.toNat ≠ position := by omega
        simp [List.getElem?_append_left inside, different]
      · have beyond : items.length ≤ observe.toNat := by omega
        rw [List.getElem?_append_right beyond]
        rw [List.getElem?_eq_none (by omega : items.length ≤ observe.toNat)]
        by_cases atWrite : observe.toNat = position
        · simp [atWrite, null]
        · by_cases inPadding : observe.toNat < position
          · have within : observe.toNat - items.length < (List.replicate (position - items.length) null).length := by
              simp; omega
            rw [List.getElem?_append_left within, List.getElem?_replicate_of_lt (by omega)]
            simp [atWrite]
          · have after : (List.replicate (position - items.length) null).length ≤ observe.toNat - items.length := by
              simp; omega
            have positive : 0 < observe.toNat - items.length -
                (List.replicate (position - items.length) null).length := by simp; omega
            rw [List.getElem?_append_right after]
            cases h : observe.toNat - items.length - (List.replicate (position - items.length) null).length
            · omega
            · simp [atWrite]

inductive ArrayAt : Term → List Term → Prop
  | missing : ArrayAt null []
  | tagged (items : List Term) : ArrayAt (arrayTerm (Term.list items)) items
  | bare (items : List Term) : ArrayAt (Term.list items) items

theorem numeric_is_not_binary {key : Term} (numeric : «numeric_key?/1» key = .ok Term.true) :
    «is_binary/1» key = .ok Term.false := by
  cases key <;> try rfl
  simp [«numeric_key?/1», «is_number/1», «is_tuple/1», Term.true, Term.false] at numeric

private theorem numeric_is_not_map {key : Term} (numeric : «numeric_key?/1» key = .ok Term.true) :
    «is_map/1» key = .ok Term.false := by
  cases key <;> try rfl
  simp [«numeric_key?/1», «is_number/1», «is_tuple/1», Term.true, Term.false] at numeric

private theorem false_is_not_true :
    «=:=/2» (.atom "false") (.atom "true") = .ok (.atom "false") := rfl

private theorem read_list_index (items : List Term) {key : Term} {index : Int}
    (numeric : «numeric_key?/1» key = .ok Term.true)
    (keyIndex : «index/1» key = .ok (.integer index)) :
    «access/2» (Term.list items) key =
      .ok (okTerm (arrayElement items (arraySlot index items.length))) := by
  unfold «numeric_key?/1» at numeric
  cases items <;> unfold «access/2» <;>
    simp only [Term.list, «is_list/1», numeric, Term.true, Lynx.Except.andAlso_true,
      Lynx.Except.guard_eq, Lynx.Except.tryWith_ok, Lynx.Except.ok_bind, keyIndex] <;>
    first
    | rw [show «array_at/2» .nil (.integer index) = _ from array_at_signed [] index]; rfl
    | rename_i head tail
      rw [show «array_at/2» (.cons head (Term.list tail)) (.integer index) = _ from
        array_at_signed (head :: tail) index]
      rfl

theorem read_array_index {root key : Term} {items : List Term} {index : Int}
    (array : ArrayAt root items) (numeric : «numeric_key?/1» key = .ok Term.true)
    (keyIndex : «index/1» key = .ok (.integer index)) :
    «access/2» root key = .ok (okTerm (arrayElement items (arraySlot index items.length))) := by
  cases array with
  | missing =>
    have notBinary := numeric_is_not_binary numeric
    have notMap := numeric_is_not_map numeric
    unfold «numeric_key?/1» at numeric
    unfold «access/2» null
    simp only [notBinary, notMap, numeric, Term.false, Term.true, Lynx.Except.orElse_false,
      Lynx.Except.guard_eq, Lynx.Except.tryWith_ok]
    by_cases negative : arraySlot index 0 < 0 <;> simp [arrayElement, negative, okTerm, null]
  | tagged items =>
    have read := read_list_index items numeric keyIndex
    unfold «access/2» arrayTerm
    exact read
  | bare items => exact read_list_index items numeric keyIndex

private theorem put_list_dispatch (items : List Term) {key value : Term}
    (numeric : «numeric_key?/1» key = .ok Term.true) :
    «put/3» (Term.list items) key value = «put_index/3» (Term.list items) key value := by
  have notBinary := numeric_is_not_binary numeric
  unfold «numeric_key?/1» at numeric
  cases items <;> unfold «put/3» <;>
    simp only [Term.list, «is_map/1», «is_list/1», Term.true, Term.false,
      Lynx.Except.orElse_false, Lynx.Except.andAlso_true, Lynx.Except.guard_eq,
      Lynx.Except.tryWith_ok, notBinary, numeric] <;>
    first
    | rfl
    | simp [«==/2», Term.equal_eq_decide, Term.compareExact_step, Term.Compare.compareStep]

private theorem put_list_index (items : List Term) (key value : Term) (index : Int)
    (numeric : «numeric_key?/1» key = .ok Term.true)
    (keyIndex : «index/1» key = .ok (.integer index))
    (lower : 0 ≤ arraySlot index items.length) (upper : arraySlot index items.length ≤ 536870911) :
    «put/3» (Term.list items) key value =
      .ok (okTerm (arrayTerm (Term.list (writeSlot items (arraySlot index items.length).toNat value)))) := by
  have checked := write_index_value keyIndex lower upper
  let position := (arraySlot index items.length).toNat
  have positionIs : (↑position : Int) = arraySlot index items.length := by dsimp [position]; omega
  have checked : «write_index/2» key (.integer (items.length : Int)) =
      .ok (okTerm (.integer position)) := by simpa only [positionIs] using checked
  rw [put_list_dispatch items numeric]
  change «put_index/3» (Term.list items) key value =
    .ok (okTerm (arrayTerm (Term.list (writeSlot items position value))))
  unfold «put_index/3»
  simp only [length_list, Lynx.Except.ok_bind, checked, okTerm, compare_lt_int]
  by_cases inside : position < items.length
  · have less : (↑position : Int) < items.length := by omega
    simp [less, inside, list_replace, writeSlot, arrayTerm, Term.true]
  · have outside : ¬ (↑position : Int) < items.length := by omega
    have gap : (↑position : Int) - items.length = ↑(position - items.length) := by omega
    simp only [outside, ite_false, Term.false, «-/2», gap, duplicate_list, Lynx.Except.ok_bind,
      writeSlot, inside, arrayTerm, null]
    rw [append_lists (List.replicate (position - items.length) (.atom "nil")) [value]]
    simp only [Lynx.Except.ok_bind, append_lists]
    rfl

theorem put_array_index {root key : Term} {items : List Term} {index : Int}
    (array : ArrayAt root items) (numeric : «numeric_key?/1» key = .ok Term.true)
    (keyIndex : «index/1» key = .ok (.integer index))
    (lower : 0 ≤ arraySlot index items.length) (upper : arraySlot index items.length ≤ 536870911)
    (value : Term) :
    «put/3» root key value =
      .ok (okTerm (arrayTerm (Term.list (writeSlot items (arraySlot index items.length).toNat value)))) := by
  have writes := put_list_index items key value index numeric keyIndex lower upper
  cases array with
  | missing =>
    have notMap := numeric_is_not_map numeric
    unfold «numeric_key?/1» at numeric
    unfold «put/3» null
    simp only [notMap, numeric, Term.true, Term.false, Lynx.Except.orElse_false,
      Lynx.Except.guard_eq, Lynx.Except.tryWith_ok]
    exact writes
  | tagged items =>
    unfold «put/3» arrayTerm
    exact writes
  | bare items => exact writes

theorem check_array_write {root key : Term} {items : List Term} {index : Int}
    (array : ArrayAt root items) (numeric : «numeric_key?/1» key = .ok Term.true)
    (keyIndex : «index/1» key = .ok (.integer index))
    (lower : 0 ≤ arraySlot index items.length) (upper : arraySlot index items.length ≤ 536870911) :
    «check_write/2» root key = .ok (.atom "ok") := by
  have checked := write_index_value keyIndex lower upper
  have exactTrue : «=:=/2» (.atom "true") (.atom "true") = .ok (.atom "true") := rfl
  unfold «numeric_key?/1» at numeric
  cases array with
  | missing =>
    unfold «check_write/2» null
    simp only [«is_list/1»,
      show «is_tuple/1» (.atom "nil") = .ok (.atom "false") from rfl,
      show «==/2» (.atom "nil") (.atom "nil") = .ok (.atom "true") from rfl,
      Term.true, Term.false, Lynx.Except.orElse_false, Lynx.Except.andAlso_false,
      Lynx.Except.andAlso_true, numeric, Lynx.Except.guard_eq, Lynx.Except.tryWith_ok,
      Lynx.Except.ok_bind, exactTrue, Pure.pure, Except.pure]
    have sizeChecked : «write_index/2» key (.integer 0) = _ := checked
    simp [Term.isMember, «items/1», «length/1», sizeChecked, okTerm]
  | tagged items =>
    unfold «check_write/2» arrayTerm
    simp only [«is_list/1»,
      show «is_tuple/1» (.tuple #[.atom "array", Term.list items]) = .ok (.atom "true") from rfl,
      show «tuple_size/1» (.tuple #[.atom "array", Term.list items]) = .ok (.integer 2) from rfl,
      show «==/2» (.integer 2) (.integer 2) = .ok (.atom "true") from rfl,
      show «element/2» (.integer 1) (.tuple #[.atom "array", Term.list items]) = .ok (.atom "array") from rfl,
      show «==/2» (.atom "array") (.atom "array") = .ok (.atom "true") from rfl,
      Term.true, Term.false, Lynx.Except.orElse_false, Lynx.Except.orElse_true, Lynx.Except.andAlso_true,
      numeric, Lynx.Except.guard_eq, Lynx.Except.tryWith_ok, Lynx.Except.ok_bind,
      exactTrue, Pure.pure, Except.pure]
    simp [Term.isMember, Term.equalExact_eq_decide, Term.compareExact_step, Term.Compare.compareStep,
      «items/1», checked, okTerm]
  | bare items =>
    have listShape := is_list_list items
    unfold «check_write/2»
    simp only [listShape, Term.true, Lynx.Except.orElse_true, Lynx.Except.andAlso_true,
      numeric, Lynx.Except.guard_eq, Lynx.Except.tryWith_ok, Lynx.Except.ok_bind, exactTrue,
      Pure.pure, Except.pure]
    cases items with
    | nil =>
      have sizeChecked : «write_index/2» key (.integer 0) = _ := checked
      simp [Term.isMember, «items/1», «length/1», sizeChecked, okTerm]
    | cons head tail =>
      have sizeIs : «length/1» (.cons head (Term.list tail)) =
          .ok (.integer ((head :: tail).length : Int)) := length_list (head :: tail)
      simp [List.length_cons, Int.natCast_succ] at checked
      simp [Term.list, Term.isMember, Term.equalExact_eq_decide, Term.compareExact_step,
        Term.Compare.compareStep, «items/1», sizeIs, checked, okTerm]

theorem length_witness (input size : Term) (count : «length/1» input = .ok size) :
    ∃ items : List Term, input = Term.list items ∧ size = .integer items.length := by
  cases input with
  | nil => exact ⟨[], rfl, by simpa [«length/1»] using count.symm⟩
  | cons head tail =>
    simp only [«length/1»] at count
    obtain ⟨tailSize, countedTail, countedHead⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp count
    obtain ⟨items, tailIs, sizeIs⟩ := length_witness tail tailSize countedTail
    subst tail tailSize
    exact ⟨head :: items, rfl, by simpa using countedHead.symm⟩
  | _ => simp [«length/1»] at count
termination_by sizeOf input

theorem array_items_witness {root items size : Term}
    (values : «array_items/1» root = .ok items) (length : «length/1» items = .ok size) :
    ∃ elements : List Term, ArrayAt root elements ∧ items = Term.list elements ∧
      size = .integer elements.length := by
  obtain ⟨elements, itemsIs, sizeIs⟩ := length_witness items size length
  refine ⟨elements, ?_, itemsIs, sizeIs⟩
  subst items size
  unfold «array_items/1» at values
  split at values
  · simp only [Pure.pure, Except.pure, Except.ok.injEq] at values
    cases elements with
    | nil => exact .missing
    | cons => cases values
  · rename_i extract
    simp only [Pure.pure, Except.pure, Except.ok.injEq] at values
    subst extract
    exact .tagged _
  · simp only [Pure.pure, Except.pure, Except.ok.injEq] at values
    subst root
    exact .bare _

theorem array_items_model {root : Term} {items : List Term} (array : ArrayAt root items) :
    «array_items/1» root = .ok (Term.list items) := by
  cases array with
  | missing => rfl
  | tagged => rfl
  | bare => cases items <;> rfl

theorem read_updated_array {root key : Term} {items : List Term} {index : Int}
    (array : ArrayAt root items) (numeric : «numeric_key?/1» key = .ok Term.true)
    (keyIndex : «index/1» key = .ok (.integer index))
    (lower : 0 ≤ arraySlot index items.length) (upper : arraySlot index items.length ≤ 536870911)
    (value : Term) :
    ∃ updated, «put/3» root key value = .ok (okTerm updated) ∧
      «access/2» updated key = .ok (okTerm value) := by
  let position := (arraySlot index items.length).toNat
  let written := writeSlot items position value
  have absolute : (↑position : Int) = arraySlot index items.length := by dsimp [position]; omega
  have stable : arraySlot index written.length = arraySlot index items.length := by
    by_cases negative : index < 0
    · have within : position < items.length := by
        simp only [arraySlot, negative, ite_true] at absolute
        omega
      simp [written, write_slot_length items position value within]
    · simp [arraySlot, negative]
  refine ⟨arrayTerm (Term.list written), put_array_index array numeric keyIndex lower upper value, ?_⟩
  rw [read_array_index (.tagged written) numeric keyIndex, stable, ← absolute]
  simp [written, write_slot_element]

theorem preserve_array_sibling {root key sibling : Term} {items : List Term} {index siblingIndex : Int}
    (array : ArrayAt root items) (numeric : «numeric_key?/1» key = .ok Term.true)
    (keyIndex : «index/1» key = .ok (.integer index))
    (lower : 0 ≤ arraySlot index items.length) (upper : arraySlot index items.length ≤ 536870911)
    (numericSibling : «numeric_key?/1» sibling = .ok Term.true)
    (siblingIndexIs : «index/1» sibling = .ok (.integer siblingIndex))
    (stable : 0 ≤ siblingIndex ∨ arraySlot index items.length < items.length)
    (distinct : arraySlot siblingIndex items.length ≠ arraySlot index items.length)
    (value : Term) :
    ∃ updated original, «put/3» root key value = .ok (okTerm updated) ∧
      «access/2» root sibling = .ok (okTerm original) ∧
      «access/2» updated sibling = .ok (okTerm original) := by
  let position := (arraySlot index items.length).toNat
  let written := writeSlot items position value
  have absolute : (↑position : Int) = arraySlot index items.length := by dsimp [position]; omega
  have unchanged : arraySlot siblingIndex written.length = arraySlot siblingIndex items.length := by
    rcases stable with nonnegative | within
    · simp [arraySlot, show ¬ siblingIndex < 0 by omega]
    · have inBounds : position < items.length := by omega
      simp [written, write_slot_length items position value inBounds]
  refine ⟨arrayTerm (Term.list written), arrayElement items (arraySlot siblingIndex items.length),
    put_array_index array numeric keyIndex lower upper value,
    read_array_index array numericSibling siblingIndexIs, ?_⟩
  rw [read_array_index (.tagged written) numericSibling siblingIndexIs, unchanged]
  simp [written, write_slot_element, absolute, distinct]

theorem array_child_witness {root key child : Term}
    (numeric : «numeric_key?/1» key = .ok Term.true)
    (read : «array_child/2» root key = .ok (okTerm child)) :
    ∃ (items : List Term) (index : Int), ArrayAt root items ∧
      «index/1» key = .ok (.integer index) ∧
      0 ≤ arraySlot index items.length ∧ arraySlot index items.length ≤ 536870911 ∧
      child = arrayElement items (arraySlot index items.length) := by
  unfold «array_child/2» at read
  obtain ⟨selector, selectorIs, read⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp read
  split at read
  · rename_i index
    obtain ⟨itemTerm, itemTermIs, read⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp read
    obtain ⟨size, sizeIs, read⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp read
    obtain ⟨items, array, _, sizeOfItems⟩ := array_items_witness itemTermIs sizeIs
    subst size
    simp only [modeled_slot, Lynx.Except.ok_bind, compare_le_int, compare_ge_int] at read
    by_cases lower : 0 ≤ arraySlot index items.length
    · by_cases upper : arraySlot index items.length ≤ 536870911
      · have expected := read_array_index array numeric selectorIs
        simp only [lower, upper, ite_true, Term.true, Lynx.Except.andAlso_true,
          Lynx.Except.ok_bind, expected, okTerm, Except.ok.injEq, Term.tuple.injEq] at read
        exact ⟨items, index, array, selectorIs, lower, upper, by simpa using read.symm⟩
      · simp [lower, upper, Term.true, Term.false, okTerm] at read
    · simp [lower, Term.true, Term.false, okTerm] at read
  · simp [okTerm] at read

theorem distinct_array_slots {root key sibling : Term} {items : List Term} {index : Int}
    (array : ArrayAt root items) (keyIndex : «index/1» key = .ok (.integer index))
    (required : «distinct_array_sibling?/3» root key sibling = .ok Term.true) :
    ∃ siblingIndex : Int, «index/1» sibling = .ok (.integer siblingIndex) ∧
      (0 ≤ siblingIndex ∨ arraySlot index items.length < items.length) ∧
      arraySlot siblingIndex items.length ≠ arraySlot index items.length := by
  unfold «distinct_array_sibling?/3» at required
  simp only [keyIndex, Lynx.Except.ok_bind] at required
  obtain ⟨selector, selectorIs, stable⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp required
  cases selector <;>
    simp only [«is_integer/1», Term.true, Term.false, Lynx.Except.andAlso_true, Lynx.Except.guard_eq,
      Lynx.Except.tryWith_ok, Pure.pure, Except.pure] at stable <;> try (simp at stable)
  rename_i siblingIndex
  simp only [array_items_model array, length_list, modeled_slot, Lynx.Except.ok_bind,
    compare_lt_int, «=/=/2_integers», Term.false, Term.true] at stable
  refine ⟨siblingIndex, selectorIs, ?_⟩
  by_cases nonnegative : 0 ≤ siblingIndex <;>
    by_cases within : arraySlot index items.length < items.length <;>
    simp_all

end Elixir.BeamJQ.PathLawsTest
