module

public import Elixir.BeamJQ.ArraySearchLawsTest
public import Elixir.BeamJQ.Evaluator.ArraySearch
public import Erlang.program

@[expose] public section

namespace Elixir.BeamJQ.ArraySearchLawsTest

open Lynx (Dispatcher Term)
open Elixir.BeamJQ.Evaluator.ArraySearch
open Erlang.erlang

def numbered (index : Int) : Term := .tuple #[.atom "ok", .tuple #[.atom "number", .integer index]]

private theorem seek_empty (dispatch : Dispatcher) (entries target compare : Term) (index : Int) :
    «seek/5» dispatch entries target compare (.integer index) (.integer index) =
      .ok (numbered (-1 - index)) := by
  conv => lhs; unfold «seek/5»
  simp [numbered, Term.true]

def probe (dispatch : Dispatcher) (entries target compare : Term) (middle : Int) :
    Except Lynx.Exception Term := do
  let value ← «element/2» (.integer (middle + 1)) entries
  dispatch.pure compare #[target, value]

def afterProbe (dispatch : Dispatcher) (entries target compare : Term) (start middle stop : Int) :
    Term → Except Lynx.Exception Term
  | .atom "eq" => .ok (numbered middle)
  | .atom "lt" => «seek/5» dispatch entries target compare (.integer start) (.integer middle)
  | .atom "gt" => «seek/5» dispatch entries target compare (.integer (middle + 1)) (.integer stop)
  | .atom "too_deep" => .ok (.atom "too_deep")
  | other => .error (.error (.tuple #[.atom "case_clause", other]))

theorem seek_probes_midpoint (dispatch : Dispatcher) (entries target compare : Term) (start stop : Int)
    (nonnegative : 0 ≤ start) (nonempty : start < stop) :
    «seek/5» dispatch entries target compare (.integer start) (.integer stop) =
      (probe dispatch entries target compare ((start + stop) / 2) >>=
        afterProbe dispatch entries target compare start ((start + stop) / 2) stop) := by
  have different : stop ≠ start := by omega
  have positive : 0 ≤ start + stop := by omega
  have divides := «div/2_nonneg» (start + stop) 2 positive (by decide)
  conv => lhs; unfold «seek/5»
  simp only [«=:=/2_integers», different, ite_false, «+/2_integers», divides,
    Lynx.Except.ok_bind, Lynx.Except.guard_ok, Term.false]
  unfold probe
  rw [bind_assoc]
  congr 1

inductive SearchAnswer where
  | found (index : Int)
  | insertion (index : Int)

def SearchAnswer.encode : SearchAnswer → Term
  | .found index => numbered index
  | .insertion index => numbered (-1 - index)

def SearchAnswer.valid (key : Int → Int) (target size : Int) : SearchAnswer → Prop
  | .found index => 0 ≤ index ∧ index < size ∧ key index = target
  | .insertion index =>
    0 ≤ index ∧ index ≤ size ∧
    (∀ i, 0 ≤ i → i < index → key i < target) ∧
    (∀ i, index ≤ i → i < size → target < key i)

def comparison (target value : Int) : Term :=
  if target < value then .atom "lt" else if value < target then .atom "gt" else .atom "eq"

-- The rank function supplies the sorted keys. The comparator must report
-- the same order when the production search reads an entry at that index.
theorem seek_correct (dispatch : Dispatcher) (entries : Array Term) (target compare : Term)
    (key : Int → Int) (targetKey : Int)
    (sorted : ∀ i j : Int, 0 ≤ i → i ≤ j → j < (entries.size : Int) → key i ≤ key j)
    (consistent : ∀ i : Int, 0 ≤ i → i < (entries.size : Int) →
      probe dispatch (.tuple entries) target compare i = .ok (comparison targetKey (key i)))
    (start stop : Int) (nonnegative : 0 ≤ start) (ordered : start ≤ stop) (inside : stop ≤ entries.size)
    (below : ∀ i, 0 ≤ i → i < start → key i < targetKey)
    (above : ∀ i, stop ≤ i → i < entries.size → targetKey < key i) :
    ∃ answer : SearchAnswer, «seek/5» dispatch (.tuple entries) target compare (.integer start) (.integer stop) =
      .ok answer.encode ∧ answer.valid key targetKey entries.size := by
  by_cases equalBounds : start = stop
  · subst stop
    exact ⟨.insertion start, seek_empty _ _ _ _ _, nonnegative, inside, below, above⟩
  · let middle := (start + stop) / 2
    have nonempty : start < stop := by omega
    have startMiddle : start ≤ middle := by dsimp [middle]; omega
    have middleStop : middle < stop := by dsimp [middle]; omega
    rw [seek_probes_midpoint _ _ _ _ _ _ nonnegative nonempty]
    change (∃ answer : SearchAnswer,
      (probe dispatch (.tuple entries) target compare middle >>=
        afterProbe dispatch (.tuple entries) target compare start middle stop) =
        .ok answer.encode ∧ answer.valid key targetKey entries.size)
    rw [consistent middle (by omega) (by omega), Lynx.Except.ok_bind]
    by_cases belowMiddle : targetKey < key middle
    · simp only [comparison, belowMiddle, ite_true, afterProbe]
      apply seek_correct dispatch entries target compare key targetKey sorted consistent start middle
        nonnegative startMiddle (by omega) below
      intro i ge lt
      exact Int.lt_of_lt_of_le belowMiddle (sorted middle i (by omega) ge lt)
    · by_cases aboveMiddle : key middle < targetKey
      · simp only [comparison, belowMiddle, aboveMiddle, ite_false, ite_true, afterProbe]
        apply seek_correct dispatch entries target compare key targetKey sorted consistent (middle + 1) stop
          (by omega) (by omega) inside ?_ above
        intro i ge lt
        exact Int.lt_of_le_of_lt (sorted i middle ge (by omega) (by omega)) aboveMiddle
      · simp only [comparison, belowMiddle, aboveMiddle, ite_false, afterProbe]
        exact ⟨.found middle, rfl, by omega, by omega, by omega⟩
termination_by (stop - start).toNat
decreasing_by all_goals omega

theorem search_sorted_tuple (dispatch : Dispatcher) (entries : Array Term) (target compare : Term)
    (key : Int → Int) (targetKey : Int)
    (sorted : ∀ i j : Int, 0 ≤ i → i ≤ j → j < (entries.size : Int) → key i ≤ key j)
    (consistent : ∀ i : Int, 0 ≤ i → i < (entries.size : Int) →
      probe dispatch (.tuple entries) target compare i = .ok (comparison targetKey (key i))) :
    ∃ answer : SearchAnswer, «search/3» dispatch (.tuple entries) target compare = .ok answer.encode ∧
      answer.valid key targetKey entries.size := by
  change ∃ answer : SearchAnswer, «seek/5» dispatch (.tuple entries) target compare (.integer 0) (.integer entries.size) =
    .ok answer.encode ∧ answer.valid key targetKey entries.size
  exact seek_correct dispatch entries target compare key targetKey sorted consistent 0 entries.size
    (by omega) (by omega) (by omega) (by omega) (by omega)

theorem finds_single_value_law (depth : Nat) (value : Term) :
    Lynx.apply «search_finds_the_only_value:ensures/1» Erlang.program.fun_table depth value = .ok Term.true := by
  let dispatch := Dispatcher.ofTable Erlang.program.fun_table depth
  let compare := Term.function false "Elixir.BeamJQ.ArraySearchLawsTest" "equal" 2 #[]
  have result : probe dispatch (.tuple #[value]) value compare 0 = .ok (.atom "eq") := by
    change dispatch.pure compare #[value, value] = _
    unfold dispatch compare
    rw [Erlang.program.«Elixir.BeamJQ.ArraySearchLawsTest:equal/2».pure]
    rfl
  unfold Lynx.apply «search_finds_the_only_value:ensures/1»
  change («seek/5» dispatch (.tuple #[value]) value compare (.integer 0) (.integer 1) >>= _) = _
  rw [seek_probes_midpoint _ _ _ _ _ _ (by omega) (by omega)]
  change ((probe dispatch (.tuple #[value]) value compare 0 >>=
    afterProbe dispatch (.tuple #[value]) value compare 0 0 1) >>= _) = _
  rw [result, Lynx.Except.ok_bind]
  rfl

end Elixir.BeamJQ.ArraySearchLawsTest
