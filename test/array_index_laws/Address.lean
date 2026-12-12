module

public import Elixir.BeamJQ.ArrayIndexLawsTest
public import Elixir.BeamJQ.Evaluator.ArrayIndex

@[expose] public section

namespace Elixir.BeamJQ.ArrayIndexLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Evaluator.ArrayIndex
open Erlang.erlang

theorem address_nonnegative (i : Int) (hi : 0 ≤ i) :
    «address/1» (.integer i) = .ok (.tuple #[.integer (i / 32), .integer (i % 32)]) := by
  simp only [«address/1», «div/2_nonneg» i 32 hi (by decide),
    «rem/2_nonneg» i 32 hi (by decide), Lynx.Except.ok_bind]
  rfl

theorem address_law (position : Term)
    (valid : «block_address_recovers_position:requires/1» position = .ok Term.true) :
    «block_address_recovers_position:ensures/1» position = .ok Term.true := by
  cases position <;> simp [«block_address_recovers_position:requires/1», «is_integer/1»,
    Term.true, Term.false] at valid
  case integer i =>
    have same : i / 32 * 32 + i % 32 = i := by omega
    simp [«block_address_recovers_position:ensures/1», address_nonnegative i valid,
      same, show 0 ≤ i % 32 by omega, show i % 32 < 32 by omega, Term.true]

-- Reading the offset from the indicated tail also preserves an out-of-bounds miss.
theorem tail_lookup (xs : List Term) (i : Nat) :
    «address/1» (.integer i) =
      .ok (.tuple #[.integer (i / 32 : Nat), .integer (i % 32 : Nat)]) ∧
    (xs.drop (i / 32 * 32))[i % 32]? = xs[i]? := by
  constructor
  · simpa [Int.natCast_ediv, Int.natCast_emod] using address_nonnegative i (by omega)
  · rw [List.getElem?_drop, show i / 32 * 32 + i % 32 = i by omega]

end Elixir.BeamJQ.ArrayIndexLawsTest
