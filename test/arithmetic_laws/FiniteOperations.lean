module

public import Arithmetic

@[expose] public section

namespace Elixir.BeamJQ.ArithmeticLawsTest

open Lynx (Dispatcher Term)
open Lynx.Term.Bitstring
open Elixir.BeamJQ.Number
open Erlang.erlang

def signAtom (negative : Bool) : Term := if negative then Term.true else Term.false

def overflowValue (negative : Bool) : Term :=
  .atom (if negative then "negative_infinity" else "positive_infinity")

theorem float_negative_matches_sign_bit (value : Term.FiniteFloat) :
    «negative?/1» (.float value) = .ok (signAtom value.negative) := by
  obtain ⟨encoded, segment, sign, _, _⟩ := floatSegment_fields value
  have empty : integerBits (encoded : Int) 0 false = [] := rfl
  have rest : matchInteger (ofBits (integerBits encoded 63 false)) (.integer 63) 1 false false =
      some (.integer ((encoded % 2^63 : Nat) : Int), ofBits []) := by
    simpa only [Nat.add_zero, Nat.shiftRight_zero, Int.cast_ofNat_Int, empty] using matchInteger_big encoded 63 0
  unfold «negative?/1»
  change (floatSegment (.float value) 64 false >>= _) = _
  rw [segment, Lynx.Except.ok_bind, sign]
  simp [extract, rest, matchEnd_bits, «==/2_integers», signAtom, Term.true, Term.false]

private theorem signed_overflow_floats (left right : Term.FiniteFloat) :
    «signed_infinity/2» (.float left) (.float right) =
      .ok (overflowValue (left.negative != right.negative)) := by
  unfold «signed_infinity/2»
  rw [float_negative_matches_sign_bit, Lynx.Except.ok_bind,
    float_negative_matches_sign_bit, Lynx.Except.ok_bind]
  cases left.negative <;> cases right.negative <;> rfl

private theorem signed_overflow_left (left : Term.FiniteFloat) :
    «signed_infinity/2» (.float left) (.integer 1) = .ok (overflowValue left.negative) := by
  have positiveOne : «negative?/1» (.integer 1) = .ok Term.false := by
    simp [«negative?/1», «is_number/1», «</2_integers», Term.true]
  unfold «signed_infinity/2»
  rw [float_negative_matches_sign_bit, Lynx.Except.ok_bind, positiveOne, Lynx.Except.ok_bind]
  cases left.negative <;> rfl

def primitiveResult : Option Term.FiniteFloat → Except Lynx.Exception Term
  | some value => .ok (.float value)
  | none => .error (.error (.atom "badarith"))

def arithmeticValue (negative : Bool) : Option Term.FiniteFloat → Term
  | some value => .float value
  | none => overflowValue negative

-- The inlined arithmetic guard chooses the sign only on a failed operation.
private theorem finishes_rounded_operation (operation : Except Lynx.Exception Term)
    (handler : Lynx.Exception → Except Lynx.Exception Term)
    (negative : Bool) (rounded : Option Term.FiniteFloat)
    (overflow : handler (.error (.atom "badarith")) = .ok (overflowValue negative))
    (executes : operation = primitiveResult rounded) :
    Lynx.Except.tryWith operation (fun value => .ok value) handler =
      .ok (arithmeticValue negative rounded) := by
  rw [executes]
  cases rounded
  · exact overflow
  · rfl

private theorem add_finite_values (depth : Nat) (left right : Term.FiniteFloat) :
    «add/2» (Dispatcher.ofTable Erlang.program.fun_table depth) (.float left) (.float right) =
      .ok (arithmeticValue left.negative (left.add right)) := by
  unfold «add/2»
  simp [Term.false, «=:=/2»]
  apply finishes_rounded_operation
  · simp [Lynx.Exception.classTerm, Lynx.Exception.reason, «map_get/2», «==/2», «or/2», signed_overflow_left]
  unfold «-add/2-fun-0-/2»
  rw [«+/2_floats»]
  cases left.add right <;> rfl

inductive FiniteOperation where
  | add
  | subtract
  | multiply
  | divide
deriving DecidableEq

def FiniteOperation.encode : FiniteOperation → Term
  | .add => .atom "add"
  | .subtract => .atom "subtract"
  | .multiply => .atom "multiply"
  | .divide => .atom "divide"

def FiniteOperation.round (op : FiniteOperation) (left right : Term.FiniteFloat) : Option Term.FiniteFloat :=
  match op with
  | .add => left.add right
  | .subtract => left.add { right with negative := !right.negative }
  | .multiply => left.mul right
  | .divide => left.div right

def FiniteOperation.overflowNegative (op : FiniteOperation) (left right : Term.FiniteFloat) : Bool :=
  match op with
  | .add | .subtract => left.negative
  | .multiply | .divide => left.negative != right.negative

theorem calculate_finite_values (depth : Nat) (op : FiniteOperation) (left right : Term.FiniteFloat)
    (nonzero : op = .divide → right.toRat ≠ 0) :
    «calculate/3» (Dispatcher.ofTable Erlang.program.fun_table depth) op.encode (.float left) (.float right) =
      .ok (arithmeticValue (op.overflowNegative left right) (op.round left right)) := by
  cases op with
  | add => exact add_finite_values depth left right
  | subtract =>
    change («opposite/1» (.float right) >>= fun negative =>
      «add/2» (Dispatcher.ofTable Erlang.program.fun_table depth) (.float left) negative) = _
    have opposite : «opposite/1» (.float right) = .ok (.float { right with negative := !right.negative }) := rfl
    rw [opposite, Lynx.Except.ok_bind]
    exact add_finite_values depth left _
  | multiply =>
    unfold FiniteOperation.encode FiniteOperation.overflowNegative FiniteOperation.round
    delta «calculate/3»
    simp [Term.false, «=:=/2»]
    apply finishes_rounded_operation
    · simp [Lynx.Exception.classTerm, Lynx.Exception.reason, «map_get/2», «==/2», «or/2», signed_overflow_floats]
    change (left.mul right).elim _ _ = _
    cases left.mul right <;> rfl
  | divide =>
    have divisor : «==/2» (.float right) (.float ⟨false, 0, 0⟩) = .ok Term.false := by
      simp [«==/2», Term.float_compare_float_eq, nonzero rfl]
    unfold FiniteOperation.encode FiniteOperation.overflowNegative FiniteOperation.round
    delta «calculate/3»
    simp [divisor, Term.false, «=:=/2»]
    apply finishes_rounded_operation
    · simp [Lynx.Exception.classTerm, Lynx.Exception.reason, «map_get/2», «==/2», «or/2», signed_overflow_floats]
    change (left.div right).elim _ _ = _
    cases left.div right <;> rfl

theorem binary_finite_values (depth : Nat) (op : FiniteOperation) (left right : Term.FiniteFloat)
    (nonzero : op = .divide → right.toRat ≠ 0) :
    «binary/3» (Dispatcher.ofTable Erlang.program.fun_table depth) op.encode
      (number (.float left)) (number (.float right)) =
      .ok (numericResult (arithmeticValue (op.overflowNegative left right) (op.round left right))) := by
  unfold «binary/3»
  simp only [number, «double/1», Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind]
  rw [calculate_finite_values depth op left right nonzero, Lynx.Except.ok_bind]
  cases op.round left right with
  | none => cases op.overflowNegative left right <;> rfl
  | some value => rfl

theorem rounded_operation_matches (op : FiniteOperation) (left right : Term.FiniteFloat) :
    «rounded_operation/3» op.encode (.float left) (.float right) = primitiveResult (op.round left right) := by
  cases op <;> simp only [FiniteOperation.round]
  case add =>
    change «+/2» (.float left) (.float right) = _
    rw [«+/2_floats»]
    cases left.add right <;> rfl
  case subtract =>
    change «+/2» (.float left) (.float { right with negative := !right.negative }) = _
    rw [«+/2_floats»]
    cases left.add { right with negative := !right.negative } <;> rfl
  case multiply =>
    change (left.mul right).elim _ _ = _
    cases left.mul right <;> rfl
  case divide =>
    change (left.div right).elim _ _ = _
    cases left.div right <;> rfl

theorem ordinary_finite_arithmetic_law (operation left right : Term)
    (required : «ordinary_finite_arithmetic:requires/3» operation left right = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «ordinary_finite_arithmetic:ensures/3» Erlang.program.fun_table depth operation left right =
        .ok Term.true := by
  simp only [«ordinary_finite_arithmetic:requires/3», Term.true, Lynx.Except.andAlso_eq_true] at required
  obtain ⟨⟨⟨⟨supported, floatLeft⟩, floatRight⟩, safe⟩, rounded⟩ := required
  obtain ⟨a, rfl⟩ := finite_float left floatLeft
  obtain ⟨b, rfl⟩ := finite_float right floatRight
  have isOperation : ∃ op : FiniteOperation, operation = op.encode := by
    by_cases add : operation = .atom "add"
    · exact ⟨.add, add⟩
    by_cases subtract : operation = .atom "subtract"
    · exact ⟨.subtract, subtract⟩
    by_cases multiply : operation = .atom "multiply"
    · exact ⟨.multiply, multiply⟩
    by_cases divide : operation = .atom "divide"
    · exact ⟨.divide, divide⟩
    simp [Term.isMember_cons, add, subtract, multiply, divide] at supported
  obtain ⟨op, rfl⟩ := isOperation
  have nonzero : op = .divide → b.toRat ≠ 0 := by
    intro isDivide zero
    subst op
    simp [FiniteOperation.encode, «/=/2», Term.float_compare_float_eq, zero, Term.false] at safe
  rw [rounded_operation_matches] at rounded
  cases result : op.round a b with
  | none => simp [result, primitiveResult] at rounded
  | some sum =>
    refine ⟨0, ?_⟩
    intro depth _
    unfold «ordinary_finite_arithmetic:ensures/3» Lynx.apply
    change («binary/3» _ op.encode (number (.float a)) (number (.float b)) >>= _) = _
    rw [binary_finite_values depth op a b nonzero, result, Lynx.Except.ok_bind, rounded_operation_matches, result]
    simp [primitiveResult, arithmeticValue, numericResult, number, «=:=/2»]

end Elixir.BeamJQ.ArithmeticLawsTest
