module

public import Inside

@[expose] public section

namespace Elixir.BeamJQ.ContainmentLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Containment Erlang.erlang
open Elixir.BeamJQ.StringContainmentLawsTest (bytesTerm)

private theorem int_supported (n : Int) : Supported .integers (.integer n) :=
  .node (.integer n) (.inl rfl) (by simp [Node.children])

private theorem one_field (key : List UInt8) (n : Int) :
    Supported .integers (.map [(bytesTerm key, .integer n)]) :=
  .node (.object [(bytesTerm key, .integer n)] none) rfl
    (by simpa [Node.children] using int_supported n)

private theorem single_request (n : Nat) (fields : Fields) (key value : Term)
    (plain : Term.mapLookup fields (.atom "__struct__") = none)
    (single : Term.mapLookup [(key,value)] (.atom "__struct__") = none) :
    matchesAt (n+1) (.map fields) (.map [(key, value)]) = matchesAt n (lookup fields key) value := by
  have raw (fs : Fields) (ok : Term.mapLookup fs (.atom "__struct__") = none) :
      readNode (.map fs) = .object fs none := read_encode (family := .integers) (.object fs none) ok
  rw [matchesAt, raw fields plain, raw _ single]
  simp [absent, compareNode, entries, every]
  exact Eq.symm

theorem boundary_law (n : Term) (required : «depth_precedes_missing_nested_key:requires/1» n = .ok Term.true) :
    ∃ bound : Nat, ∀ fuel : Nat, bound ≤ fuel →
      Lynx.apply «depth_precedes_missing_nested_key:ensures/1» Erlang.program.fun_table fuel n = .ok Term.true := by
  cases n <;> simp [«depth_precedes_missing_nested_key:requires/1», «is_integer/1», Term.true, Term.false] at required
  rename_i i
  refine ⟨2, fun fuel enough => ?_⟩
  have empty : Supported .integers (.map []) := .node (.object [] none) rfl (by simp [Node.children])
  let p := Term.map [(bytesTerm [120], .integer i)]
  have over := recursive_step (family := .integers) (depth := 10000) (by decide)
    (recursive_callback 0 10001 fuel rfl (by omega)) _ p (.inr empty) (one_field [120] i)
  have within := recursive_step (family := .integers) (depth := 9999) (by decide)
    (recursive_callback 1 10000 fuel rfl enough) _ p (.inr empty) (one_field [120] i)
  simp only [Lynx.apply, «depth_precedes_missing_nested_key:ensures/1», Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind]
  change («nested_contains/3» (dispatch fuel) (.map []) p (.integer (↑(10000 : Nat))) >>= _) = _
  rw [over, Lynx.Except.ok_bind]
  change («nested_contains/3» (dispatch fuel) (.map []) p (.integer (↑(9999 : Nat))) >>= _) = _
  rw [within, Lynx.Except.ok_bind]
  unfold p
  rw [single_request 0 _ _ _ rfl rfl, single_request 1 _ _ _ rfl rfl]
  rfl

theorem reuse_law (n : Term) (required : «reuses_nested_matches:requires/1» n = .ok Term.true) :
    ∃ bound : Nat, ∀ fuel : Nat, bound ≤ fuel →
      Lynx.apply «reuses_nested_matches:ensures/1» Erlang.program.fun_table fuel n = .ok Term.true := by
  cases n <;> simp [«reuses_nested_matches:requires/1», «is_integer/1», Term.true, Term.false] at required
  rename_i i
  refine ⟨10001, fun fuel enough => ?_⟩
  let member := fun tag => (Node.array tag [.integer i]).encode
  have valid (tag : Bool) : Supported .integers (member tag) :=
    .node (.array tag [.integer i]) trivial (by simpa [Node.children] using int_supported i)
  have left : Supported .integers (.list [member true]) :=
    .node (.array false [member true]) trivial (by simpa [Node.children] using valid true)
  have right : Supported .integers (.list [member false, member false]) :=
    .node (.array false [member false, member false]) trivial (by simp [Node.children, valid])
  unfold Lynx.apply «reuses_nested_matches:ensures/1»
  change («check/2» (dispatch fuel) (.list [member true]) (.list [member false, member false]) >>= _) = _
  rw [contains fuel enough _ _ left right rfl, Lynx.Except.ok_bind]
  have reused (n : Nat) : matchesAt (n+3) (.list [member true]) (.list [member false, member false]) =
      some true := by
    simp [matchesAt, member, Node.encode, absent, readNode, compareNode, every, anyMatch,
      Term.list, Term.properList?]
  rw [reused 9998]
  rfl

theorem inside_law (slot n : Term) (required : «inside_uses_saved_pattern:requires/2» slot n = .ok Term.true) :
    ∃ bound : Nat, ∀ fuel : Nat, bound ≤ fuel →
      Lynx.apply «inside_uses_saved_pattern:ensures/2» Erlang.program.fun_table fuel slot n = .ok Term.true := by
  cases n <;> simp [«inside_uses_saved_pattern:requires/2», «is_integer/1», Term.true, Term.false] at required
  rename_i i
  refine ⟨10001, fun fuel enough => ?_⟩
  let p := Term.map [(bytesTerm [107], .integer i)]
  let fields : Fields := [(bytesTerm [107], .integer i), (bytesTerm [101,120,116,114,97], .atom "nil")]
  have null : Supported .integers (.atom "nil") := .node .null trivial (by simp [Node.children])
  have valid : Supported .integers (.map fields) := .node (.object fields none) rfl
    (by simp [Node.children, fields, null, int_supported])
  simp only [Lynx.apply, «inside_uses_saved_pattern:ensures/2», Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind]
  change («inside_result/5» (dispatch fuel) p (.map fields) (.map []) slot (.atom "nil") >>= _) = _
  rw [inside fuel enough p _ _ _ _ (one_field [107] i) valid rfl, Lynx.Except.ok_bind]
  unfold p
  rw [single_request 10000 fields _ _ rfl rfl]
  change «=:=/2» (result (some (decide (i = i)))) _ = _
  rw [decide_eq_true (Eq.refl i)]
  rfl

end Elixir.BeamJQ.ContainmentLawsTest
