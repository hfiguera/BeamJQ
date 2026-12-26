module

public import IntegerOrder
public import Elixir.BeamJQ.Comparison

@[expose] public section

namespace Elixir.BeamJQ.IEEEPathOrderLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Comparison
open Elixir.BeamJQ.ObjectDeletionLawsTest (orderTerm number_order)
open Erlang.erlang

structure NumericOrder (Numeric : Type) where
  encode : Numeric → Term
  compare : Numeric → Numeric → Ordering
  rank : ∀ value, «rank/1» (encode value) = .ok (.integer 3)
  compares : ∀ left right, Elixir.BeamJQ.Number.«compare/2» (encode left) (encode right) =
    .ok (orderTerm (compare left right))

def integerOrder : NumericOrder Int where
  encode := Term.integer
  compare := compare
  rank := fun _ => rfl
  compares := number_order

def wrappedFloat (value : Term.FiniteFloat) : Term :=
  .tuple #[.atom "number", .float value]

def floatOrder (left right : Term.FiniteFloat) : Ordering :=
  compareOfLessAndEq left.toRat right.toRat

theorem wrapped_float_double (value : Term.FiniteFloat) :
    Elixir.BeamJQ.Number.«double/1» (wrappedFloat value) = .ok (.float value) := by
  unfold Elixir.BeamJQ.Number.«double/1» wrappedFloat
  rfl

theorem finite_float_values_order (left right : Term.FiniteFloat) :
    Elixir.BeamJQ.Number.«order/2» (.float left) (.float right) =
      .ok (orderTerm (floatOrder left right)) := by
  unfold Elixir.BeamJQ.Number.«order/2»
  cases ordered : floatOrder left right <;>
    simp [«==/2», «</2», Term.compare_floats, ← show floatOrder left right =
      compareOfLessAndEq left.toRat right.toRat from rfl, ordered, orderTerm, Term.true, Term.false]

theorem wrapped_floats_compare (left right : Term.FiniteFloat) :
    Elixir.BeamJQ.Number.«compare/2» (wrappedFloat left) (wrappedFloat right) =
      .ok (orderTerm (floatOrder left right)) := by
  unfold Elixir.BeamJQ.Number.«compare/2»
  change (Elixir.BeamJQ.Number.«double/1» (wrappedFloat left) >>= fun a =>
    Elixir.BeamJQ.Number.«double/1» (wrappedFloat right) >>= fun b =>
      Elixir.BeamJQ.Number.«order/2» a b) = _
  rw [wrapped_float_double, Lynx.Except.ok_bind, wrapped_float_double, Lynx.Except.ok_bind]
  exact finite_float_values_order left right

def wrappedFloatOrder : NumericOrder Term.FiniteFloat where
  encode := wrappedFloat
  compare := floatOrder
  rank := fun _ => rfl
  compares := wrapped_floats_compare

end Elixir.BeamJQ.IEEEPathOrderLawsTest
