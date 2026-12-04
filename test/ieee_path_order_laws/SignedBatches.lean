module

public import ArraySlots
public import Elixir.BeamJQ.PathOrder

@[expose] public section

namespace Elixir.BeamJQ.IEEEPathOrderLawsTest.SignedBatches

open Lynx (Dispatcher Term)
open Erlang.erlang
open Elixir.BeamJQ.Path

def array (items : List Term) : Term := .tuple #[.atom "array", Term.list items]
def okValue (value : Term) : Term := .tuple #[.atom "ok", value]
def flag (value : Bool) : Term := if value then Term.true else Term.false
def success (value : Term) (changed : Bool) : Term := .tuple #[.atom "ok", value, flag changed]
def encodePaths (paths : List (List Term)) : Term := Term.list (paths.map Term.list)

-- Each path starts below the selected parent slot. Its remaining keys can have
-- any length and can be any selector understood by the child traversal.
structure Descendant where
  key : Term
  rest : List Term

def Descendant.keys (path : Descendant) : List Term := path.key :: path.rest

structure Descendants where
  first : Descendant
  rest : List Descendant

def Descendants.paths (children : Descendants) : List (List Term) :=
  (children.first :: children.rest).map Descendant.keys

structure Group where
  selector : Int
  children : Descendants

def Group.paths (group : Group) : List (List Term) :=
  (.integer group.selector :: group.children.first.keys) ::
    group.children.rest.map (fun path => .integer group.selector :: path.keys)

theorem Group.path_head (group : Group) (path : List Term) (member : path ∈ group.paths) :
    ∃ tail, path = .integer group.selector :: tail := by
  rcases List.mem_cons.mp member with here | later
  · exact ⟨_, here⟩
  · obtain ⟨result, _, rfl⟩ := List.mem_map.mp later
    exact ⟨result.keys, rfl⟩

def batchPaths : List Group → List (List Term)
  | [] => []
  | group :: rest => group.paths ++ batchPaths rest

-- The model records each slot independently. Only the result of executing a
-- descendant batch is supplied by recursive deletion.
inductive LocalEdit : Term → Descendants → Term → Bool → Prop
  | skip (paths : Descendants) : LocalEdit (.atom "nil") paths (.atom "nil") false
  | write {old result : Term} {paths : Descendants} {changed : Bool}
      (present : old ≠ .atom "nil")
      (ran : «traverse_deletion/2» old (encodePaths paths.paths) = .ok (success result changed)) :
      LocalEdit old paths result true

inductive Slot where
  | keep (value : Term)
  | edit (old intermediate result : Term) (negative nonnegative : Descendants)
      (negativeWrote nonnegativeWrote : Bool)

inductive Phase where
  | negative
  | nonnegative

def Slot.before : Phase → Slot → Term
  | _, .keep value => value
  | .negative, .edit old _ _ _ _ _ _ => old
  | .nonnegative, .edit _ intermediate _ _ _ _ _ => intermediate

def Slot.after : Phase → Slot → Term
  | _, .keep value => value
  | .negative, .edit _ intermediate _ _ _ _ _ => intermediate
  | .nonnegative, .edit _ _ result _ _ _ _ => result

def Slot.wrote : Phase → Slot → Bool
  | _, .keep _ => false
  | .negative, .edit _ _ _ _ _ wrote _ => wrote
  | .nonnegative, .edit _ _ _ _ _ _ wrote => wrote

def signedIndex (phase : Phase) (position trailing : Nat) : Int :=
  match phase with
  | .negative => -((trailing : Int) + 1)
  | .nonnegative => position

def Phase.children (phase : Phase) (negative nonnegative : Descendants) : Descendants :=
  match phase with
  | .negative => negative
  | .nonnegative => nonnegative

def Slot.group (phase : Phase) (position trailing : Nat) : Slot → List Group
  | .keep _ => []
  | .edit _ _ _ negative nonnegative _ _ =>
    [⟨signedIndex phase position trailing, phase.children negative nonnegative⟩]

def phaseGroups (phase : Phase) (position : Nat) : List Slot → List Group
  | [] => []
  | slot :: rest => slot.group phase position rest.length ++ phaseGroups phase (position + 1) rest

def signedGroups (slots : List Slot) : List Group :=
  phaseGroups .negative 0 slots ++ phaseGroups .nonnegative 0 slots

inductive ValidSlot (position trailing : Nat) : Slot → Prop
  | keep (value : Term) : ValidSlot position trailing (.keep value)
  | edit {old intermediate result : Term} {negative nonnegative : Descendants} {first second : Bool}
      (writable : position ≤ 536870911) (offset : trailing ≤ 2147483647)
      (negativeRun : LocalEdit old negative intermediate first)
      (nonnegativeRun : LocalEdit intermediate nonnegative result second) :
      ValidSlot position trailing (.edit old intermediate result negative nonnegative first second)

inductive ValidSlots : Nat → List Slot → Prop
  | nil (position : Nat) : ValidSlots position []
  | cons {position slot rest}
      (current : ValidSlot position (List.length rest) slot)
      (following : ValidSlots (position + 1) rest) : ValidSlots position (slot :: rest)

private theorem reverse_into (items tail : List Term) :
    Erlang.lists.«reverse/2» (Term.list items) (Term.list tail) =
      .ok (Term.list (items.reverse ++ tail)) := by
  induction items generalizing tail with
  | nil => rfl
  | cons head rest ih =>
    simpa [Term.list, Erlang.lists.«reverse/2», List.reverse_cons, List.append_assoc] using ih (head :: tail)

private theorem reverse_list (items : List Term) :
    Erlang.lists.«reverse/2» (Term.list items) .nil = .ok (Term.list items.reverse) := by
  simpa using reverse_into items []

private theorem integer_group (left right : Int) :
    «same_deletion_group?/2» (.integer left) (.integer right) =
      .ok (if left = right then Term.true else Term.false) := by
  unfold «same_deletion_group?/2»
  simp [«is_integer/1», Term.true, «=:=/2_integers»]

private theorem gather (selector : Int) (more : List Descendant) (following : List Group)
    (later : ∀ next ∈ following, selector < next.selector) (acc : List Term) :
    «take_deletion_group/3» (.integer selector)
      (encodePaths ((more.map (fun path => .integer selector :: path.keys)) ++ batchPaths following))
      (Term.list acc) =
    .ok (.tuple #[Term.list (acc.reverse ++ more.map (fun path => Term.list path.keys)),
      encodePaths (batchPaths following)]) := by
  induction more generalizing acc with
  | nil =>
    cases following with
    | nil => unfold «take_deletion_group/3» encodePaths batchPaths; simp [reverse_list]
    | cons next following =>
      have different : selector ≠ next.selector := by have := later next List.mem_cons_self; omega
      change «take_deletion_group/3» (.integer selector)
          (.cons (.cons (.integer next.selector) (Term.list next.children.first.keys)) _)
          (Term.list acc) = _
      unfold «take_deletion_group/3»
      simp [integer_group, different, Term.false, reverse_list, encodePaths, batchPaths,
        Group.paths, Term.list]
  | cons path more ih =>
    change «take_deletion_group/3» (.integer selector)
      (.cons (.cons (.integer selector) (Term.list path.keys))
        (encodePaths ((more.map (fun path => .integer selector :: path.keys)) ++ batchPaths following)))
      (Term.list acc) = _
    unfold «take_deletion_group/3»
    simp only [integer_group, Term.true]
    simpa [List.reverse_cons, List.append_assoc] using ih (Term.list path.keys :: acc)

private theorem partition_group (group : Group) (following : List Group)
    (later : ∀ next ∈ following, group.selector < next.selector) :
    «take_deletion_group/3» (.integer group.selector)
      (encodePaths ((group.children.rest.map (fun path => .integer group.selector :: path.keys)) ++
        batchPaths following)) (Term.list [Term.list group.children.first.keys]) =
    .ok (.tuple #[encodePaths group.children.paths, encodePaths (batchPaths following)]) := by
  simpa [encodePaths, Descendants.paths, Function.comp_def] using gather group.selector group.children.rest following
    later [Term.list group.children.first.keys]

private theorem child_at_slot (left right : List Term) (key : Int) (old new : Term)
    (paths : Descendants) (wrote : Bool)
    (alias : key = left.length ∨ key = -((right.length : Int) + 1))
    (low : -2147483648 ≤ key) (high : key ≤ 2147483647) (limit : left.length ≤ 536870911)
    (ran : LocalEdit old paths new wrote) :
    «delete_child/3» (array (left ++ old :: right)) (.integer key) (encodePaths paths.paths) =
      .ok (success (array (left ++ new :: right)) wrote) := by
  have read : «access/2» (array (left ++ old :: right)) (.integer key) = .ok (okValue old) :=
    reads_signed_alias left right old key alias low high
  have write : «put/3» (array (left ++ old :: right)) (.integer key) new =
      .ok (okValue (array (left ++ new :: right))) :=
    writes_signed_alias left right old new key alias low high limit
  unfold «delete_child/3»
  rw [read, Lynx.Except.ok_bind]
  cases ran with
  | skip => rfl
  | write present walked =>
    simp only [okValue]
    change («traverse_deletion/2» old (encodePaths paths.paths) >>= _) = _
    rw [walked, Lynx.Except.ok_bind]
    change («put/3» (array (left ++ old :: right)) (.integer key) new >>= _) = _
    rw [write]
    rfl

private theorem run_group (root updated result : Term) (group : Group) (following : List Group)
    (changed wrote : Bool)
    (later : ∀ next ∈ following, group.selector < next.selector)
    (edit : «delete_child/3» root (.integer group.selector) (encodePaths group.children.paths) =
      .ok (success updated wrote))
    (remaining : «delete_groups/4» updated (encodePaths (batchPaths following)) .nil (flag (changed || wrote)) =
      .ok result) :
    «delete_groups/4» root (encodePaths (batchPaths (group :: following))) .nil (flag changed) =
      .ok result := by
  let path := group.children.first
  change «delete_groups/4» root
    (.cons (.cons (.integer group.selector) (.cons path.key (Term.list path.rest)))
      (encodePaths (group.children.rest.map (fun tail => .integer group.selector :: tail.keys) ++
        batchPaths following))) .nil (flag changed) = _
  have matched := partition_group group following later
  unfold «delete_groups/4»
  change («take_deletion_group/3» (.integer group.selector)
    (encodePaths (group.children.rest.map (fun tail => .integer group.selector :: tail.keys) ++
      batchPaths following)) (Term.list [Term.list group.children.first.keys]) >>= _) = _
  rw [matched, Lynx.Except.ok_bind]
  change («delete_child/3» root (.integer group.selector) (encodePaths group.children.paths) >>= _) = _
  rw [edit, Lynx.Except.ok_bind]
  cases changed <;> cases wrote <;> exact remaining

private theorem phase_group_range (phase : Phase) (position : Nat) (slots : List Slot) :
    ∀ group ∈ phaseGroups phase position slots, match phase with
    | .negative => -(slots.length : Int) ≤ group.selector ∧ group.selector < 0
    | .nonnegative => (position : Int) ≤ group.selector := by
  induction slots generalizing position with
  | nil => simp [phaseGroups]
  | cons slot rest ih =>
    intro group member
    have casesOf := List.mem_append.mp (by simpa only [phaseGroups] using member)
    rcases casesOf with atHead | later
    · cases slot with
      | keep => simp [Slot.group] at atHead
      | edit =>
        cases phase <;>
          simp [Slot.group, signedIndex] at atHead <;>
          subst group <;> simp <;> omega
    · have inductionResult := ih (position + 1) group later
      cases phase <;> simp at inductionResult ⊢ <;> omega

private theorem phase_tail_is_later (phase : Phase) (position : Nat) (rest : List Slot) :
    ∀ group ∈ phaseGroups phase (position + 1) rest,
      signedIndex phase position rest.length < group.selector := by
  intro group member
  have bounds := phase_group_range phase (position + 1) rest group member
  cases phase <;> simp [signedIndex] at bounds ⊢ <;> omega

private theorem negative_before_nonnegative (slots : List Slot) :
    ∀ neg ∈ phaseGroups .negative 0 slots, ∀ pos ∈ phaseGroups .nonnegative 0 slots,
      neg.selector < pos.selector := by
  intro neg negMember pos posMember
  have negBounds := phase_group_range .negative 0 slots neg negMember
  have posBounds := phase_group_range .nonnegative 0 slots pos posMember
  omega

private theorem phase_groups_ordered (phase : Phase) (position : Nat) (slots : List Slot) :
    (phaseGroups phase position slots).Pairwise (fun a b => a.selector < b.selector) := by
  induction slots generalizing position with
  | nil => exact .nil
  | cons slot rest ih =>
    cases slot with
    | keep => exact ih (position + 1)
    | edit =>
      apply List.Pairwise.cons
      · exact phase_tail_is_later phase position rest
      · exact ih (position + 1)

theorem signed_groups_ordered (slots : List Slot) :
    (signedGroups slots).Pairwise (fun a b => a.selector < b.selector) := by
  exact List.pairwise_append.mpr
    ⟨phase_groups_ordered .negative 0 slots, phase_groups_ordered .nonnegative 0 slots,
      negative_before_nonnegative slots⟩

def phaseChanged (phase : Phase) (slots : List Slot) : Bool := slots.any (Slot.wrote phase)

private theorem run_phase (phase : Phase) (slots : List Slot) (left : List Term)
    (pending : List Group) (changed : Bool) (result : Term) (valid : ValidSlots left.length slots)
    (boundary : ∀ current ∈ phaseGroups phase left.length slots, ∀ next ∈ pending,
      current.selector < next.selector)
    (finish : «delete_groups/4» (array (left ++ slots.map (Slot.after phase)))
      (encodePaths (batchPaths pending)) .nil (flag (changed || phaseChanged phase slots)) = .ok result) :
    «delete_groups/4» (array (left ++ slots.map (Slot.before phase)))
      (encodePaths (batchPaths (phaseGroups phase left.length slots ++ pending))) .nil
      (flag changed) = .ok result := by
  induction slots generalizing left changed with
  | nil => simpa [phaseGroups, phaseChanged] using finish
  | cons slot rest ih =>
    cases valid with
    | cons current following =>
      have laterBoundary : ∀ group ∈ phaseGroups phase (left.length + 1) rest, ∀ next ∈ pending,
          group.selector < next.selector := by
        intro group member next later
        exact boundary group (by simp [phaseGroups, member]) next later
      cases current with
      | keep value =>
        have resumed := ih (left ++ [value]) changed (by simpa using following)
          (by simpa using laterBoundary)
          (by simpa [Slot.after, phaseChanged, Slot.wrote, List.append_assoc] using finish)
        simpa [phaseGroups, Slot.before, Slot.group, List.append_assoc] using resumed
      | @edit old intermediate final neg pos first second limit offset negativeRun nonnegativeRun =>
        let slot := Slot.edit old intermediate final neg pos first second
        let currentGroup : Group := ⟨signedIndex phase left.length rest.length, phase.children neg pos⟩
        let laterGroups := phaseGroups phase (left.length + 1) rest ++ pending
        have resumed := ih (left ++ [slot.after phase]) (changed || slot.wrote phase)
          (by simpa using following) (by simpa using laterBoundary)
          (by simpa [slot, phaseChanged, List.append_assoc, Bool.or_assoc] using finish)
        have increasing : ∀ next ∈ laterGroups, currentGroup.selector < next.selector := by
          intro next member
          rcases List.mem_append.mp member with samePhase | nextPhase
          · exact phase_tail_is_later phase left.length rest next samePhase
          · exact boundary currentGroup (by simp [phaseGroups, Slot.group, currentGroup]) next nextPhase
        have alias : currentGroup.selector = left.length ∨
            currentGroup.selector = -(((rest.map (Slot.before phase)).length : Int) + 1) := by
          cases phase <;> simp [currentGroup, signedIndex]
        have low : -2147483648 ≤ currentGroup.selector := by
          cases phase <;> simp [currentGroup, signedIndex] <;> omega
        have high : currentGroup.selector ≤ 2147483647 := by
          cases phase <;> simp [currentGroup, signedIndex] <;> omega
        have localRun : LocalEdit (slot.before phase) currentGroup.children (slot.after phase) (slot.wrote phase) := by
          cases phase
          · exact negativeRun
          · exact nonnegativeRun
        have edit := child_at_slot left (rest.map (Slot.before phase)) currentGroup.selector
          (slot.before phase) (slot.after phase) currentGroup.children (slot.wrote phase) alias low high limit localRun
        have step := run_group _ _ result currentGroup laterGroups changed (slot.wrote phase) increasing edit
          (by simpa [laterGroups, List.append_assoc] using resumed)
        simpa [phaseGroups, Slot.group, currentGroup, laterGroups, slot] using step

private theorem validate_paths (paths : List (List Term)) (acc : List Term)
    (within : ∀ path ∈ paths, path.length ≤ 10000) :
    «validate_paths/2» (encodePaths paths) (Term.list acc) =
      .ok (okValue (Term.list (acc.reverse ++ paths.map Term.list))) := by
  induction paths generalizing acc with
  | nil => unfold «validate_paths/2» encodePaths; simp [okValue, reverse_list]
  | cons path rest ih =>
    have bounded : (path.length : Int) ≤ 10000 := by
      have := within path List.mem_cons_self
      omega
    have untagged : «items/1» (Term.list path) = .ok (Term.list path) := by
      cases path <;> rfl
    conv => lhs; unfold «validate_paths/2» encodePaths
    simp [array_is_list, untagged, «validate_depth/1», array_length, «=</2_integers», bounded, Term.true]
    simpa [List.reverse_cons, List.append_assoc, encodePaths] using
      ih (Term.list path :: acc) (fun next member => within next (by simp [member]))

private theorem start_traversal (groups : List Group) (items : List Term) :
    «traverse_deletion/2» (array items) (encodePaths (batchPaths groups)) =
      «delete_groups/4» (array items) (encodePaths (batchPaths groups)) .nil Term.false := by
  cases groups with
  | nil => unfold «traverse_deletion/2» «delete_groups/4» «delete_keys/2» batchPaths encodePaths; rfl
  | cons group rest => unfold «traverse_deletion/2» encodePaths batchPaths Group.paths; rfl

-- The negative phase produces the intermediate snapshot consumed by the
-- nonnegative phase. Both snapshots retain every keep slot at its old index.
theorem traverses_signed_batch (slots : List Slot) (valid : ValidSlots 0 slots) :
    «traverse_deletion/2» (array (slots.map (Slot.before .negative)))
      (encodePaths (batchPaths (signedGroups slots))) =
    .ok (success (array (slots.map (Slot.after .nonnegative)))
      (phaseChanged .negative slots || phaseChanged .nonnegative slots)) := by
  let final := array (slots.map (Slot.after .nonnegative))
  let changed := phaseChanged .negative slots || phaseChanged .nonnegative slots
  let result := success final changed
  have done : «delete_groups/4» final (encodePaths (batchPaths [])) .nil (flag changed) = .ok result := by
    unfold result
    cases changed <;>
      simp [«delete_groups/4», encodePaths, batchPaths, «delete_keys/2», Erlang.lists.«reverse/2»,
        success, flag, Term.true, Term.false, «/=/2»]
  have second := run_phase .nonnegative slots [] [] (phaseChanged .negative slots) result valid
    (by simp) (by simpa using done)
  have samePhase : slots.map (Slot.after .negative) = slots.map (Slot.before .nonnegative) := by
    apply List.map_congr_left
    intro slot _
    cases slot <;> rfl
  have first := run_phase .negative slots [] (phaseGroups .nonnegative 0 slots) false result valid
    (negative_before_nonnegative slots) (by simpa [samePhase] using second)
  rw [start_traversal]
  simpa [signedGroups, flag, result] using first

theorem deletes_signed_batch (slots : List Slot) (valid : ValidSlots 0 slots)
    (within : ∀ path ∈ batchPaths (signedGroups slots), path.length ≤ 10000) :
    «delete_sorted/2» (array (slots.map (Slot.before .negative)))
      (encodePaths (batchPaths (signedGroups slots))) =
    .ok (success (array (slots.map (Slot.after .nonnegative)))
      (phaseChanged .negative slots || phaseChanged .nonnegative slots)) := by
  unfold «delete_sorted/2»
  have validated := validate_paths (batchPaths (signedGroups slots)) [] within
  simp only [List.reverse_nil, List.nil_append] at validated
  rw [validated, Lynx.Except.ok_bind]
  exact traverses_signed_batch slots valid

theorem deletes_mixed_signed_batch (dispatch : Dispatcher) (input : Term) (slots : List Slot)
    (valid : ValidSlots 0 slots)
    (ordered : Elixir.BeamJQ.PathOrder.«sort/1» dispatch input = .ok (encodePaths (batchPaths (signedGroups slots))))
    (within : ∀ path ∈ batchPaths (signedGroups slots), path.length ≤ 10000) :
    «delete_mixed/2» dispatch (array (slots.map (Slot.before .negative))) input =
    .ok (success (array (slots.map (Slot.after .nonnegative)))
      (phaseChanged .negative slots || phaseChanged .nonnegative slots)) := by
  unfold «delete_mixed/2»
  rw [ordered, Lynx.Except.ok_bind]
  exact deletes_signed_batch slots valid within

-- A single aliased slot embeds in the same model as any larger batch.
private theorem valid_keep_append (left : List Term) (right : List Slot) (position : Nat)
    (valid : ValidSlots (position + left.length) right) :
    ValidSlots position (left.map Slot.keep ++ right) := by
  induction left generalizing position with
  | nil => simpa using valid
  | cons value rest ih =>
    exact .cons (.keep value) (ih (position + 1) (by simpa [List.length_cons, Nat.add_right_comm, Nat.add_assoc] using valid))

private theorem phase_keep_append (phase : Phase) (left : List Term) (right : List Slot) (position : Nat) :
    phaseGroups phase position (left.map Slot.keep ++ right) = phaseGroups phase (position + left.length) right := by
  induction left generalizing position with
  | nil => rfl
  | cons value rest ih =>
    simpa [phaseGroups, Slot.group, Nat.add_right_comm, Nat.add_assoc] using ih (position + 1)

theorem deletes_single_signed_slot (left right : List Term) (old intermediate final : Term)
    (negative nonnegative : Descendants) (first second : Bool)
    (writable : left.length ≤ 536870911) (offset : right.length ≤ 2147483647)
    (negativeRun : LocalEdit old negative intermediate first)
    (nonnegativeRun : LocalEdit intermediate nonnegative final second)
    (within : ∀ path ∈ batchPaths [⟨-((right.length : Int) + 1), negative⟩, ⟨left.length, nonnegative⟩],
      path.length ≤ 10000) :
    «delete_sorted/2» (array (left ++ old :: right))
      (encodePaths (batchPaths [⟨-((right.length : Int) + 1), negative⟩, ⟨left.length, nonnegative⟩])) =
    .ok (success (array (left ++ final :: right)) (first || second)) := by
  let edit := Slot.edit old intermediate final negative nonnegative first second
  let slots := left.map Slot.keep ++ edit :: right.map Slot.keep
  have valid : ValidSlots 0 slots := by
    apply valid_keep_append
    simp only [Nat.zero_add]
    apply ValidSlots.cons
    · exact .edit (by simpa using writable) (by simpa using offset) negativeRun nonnegativeRun
    · simpa using valid_keep_append right [] (left.length + 1) (.nil _)
  have kept (phase : Phase) (position : Nat) : phaseGroups phase position (right.map Slot.keep) = [] := by
    simpa [phaseGroups] using phase_keep_append phase right [] position
  have groups : signedGroups slots = [⟨-((right.length : Int) + 1), negative⟩, ⟨left.length, nonnegative⟩] := by
    simp [slots, edit, signedGroups, phase_keep_append, phaseGroups, Slot.group, Phase.children, signedIndex, kept]
  have noneChanged (items : List Term) : (items.any fun _ => false) = false := by simp
  have result := deletes_signed_batch slots valid (by simpa only [groups] using within)
  simpa [slots, edit, groups, Slot.before, Slot.after, phaseChanged, Slot.wrote, List.any_append, List.any_map,
    Function.comp_def, noneChanged] using result

end Elixir.BeamJQ.IEEEPathOrderLawsTest.SignedBatches
