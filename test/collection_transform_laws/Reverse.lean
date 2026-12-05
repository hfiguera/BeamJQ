module

public import Elixir.BeamJQ.CollectionTransformLawsTest
public import Elixir.BeamJQ.Value
public import Lynx.Modules.Erlang.lists

@[expose] public section

namespace Elixir.BeamJQ.CollectionTransformLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Value Erlang.erlang

private theorem reverse_accumulator (items tail : List Term) :
    Erlang.lists.«reverse/2» (.list items) (.list tail) = .ok (.list (items.reverse ++ tail)) := by
  induction items generalizing tail with
  | nil => rfl
  | cons head rest ih =>
    change Erlang.lists.«reverse/2» (.list rest) (.list (head :: tail)) = _
    simpa [List.reverse_cons, List.append_assoc] using ih (head :: tail)

theorem reverse_array_items (items : List Term) :
    «reverse_array/1» (.tuple #[.atom "array", .list items]) =
      .ok (.tuple #[.atom "ok", .tuple #[.atom "array", .list items.reverse]]) := by
  unfold «reverse_array/1»
  change (Erlang.lists.«reverse/2» (.list items) (.list []) >>= _) = _
  rw [reverse_accumulator items []]
  simp

theorem reverse_example (first second third : Term) :
    «reverse_uses_the_array_elements_in_reverse_order:ensures/3» first second third =
      .ok Term.true := by
  unfold «reverse_uses_the_array_elements_in_reverse_order:ensures/3»
  rw [reverse_array_items [first, second, third]]
  simp [«=:=/2»]

end Elixir.BeamJQ.CollectionTransformLawsTest
