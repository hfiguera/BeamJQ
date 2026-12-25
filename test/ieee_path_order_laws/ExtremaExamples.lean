module

public import FieldExtrema

@[expose] public section

namespace Elixir.BeamJQ.IEEEPathOrderLawsTest

open Lynx (Term)
open Elixir.BeamJQ.ExtremaLawsTest ScalarExtrema
open Elixir.BeamJQ.Ordering Erlang.erlang

theorem field_extrema_law (first last : Term) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «field_extrema_preserve_ties:ensures/2» Erlang.program.fun_table depth first last =
        .ok Term.true := by
  refine ⟨0, fun depth _ => ?_⟩
  let k : ByteArray := ⟨#[107]⟩
  let v := binaryTerm ⟨#[118]⟩
  let a := Row.mk .null (.map [(v, first)])
  let b := Row.mk .null (.map [(binaryTerm k, .atom "nil"), (v, last)])
  have reads : ∀ r ∈ [a,b], Reads (binaryTerm k) r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact .inr ⟨_, _, rfl, rfl, .inl rfl, .inr ⟨rfl, rfl⟩⟩
    · exact .inr ⟨_, _, rfl, rfl, .inl rfl, .inl rfl⟩
  let sel := selector (.tuple #[.atom "access", binaryTerm k])
  simp only [Lynx.apply, «field_extrema_preserve_ties:ensures/2», Lynx.Except.pure_eq_ok,
    Lynx.Except.ok_bind]
  change («project/3» (comparisonDispatch depth) Mode.minimum.encode (input false [a,b]) sel >>= _) = _
  rw [field_extrema depth .minimum false k _ reads, Lynx.Except.ok_bind]
  change («project/3» (comparisonDispatch depth) Mode.maximum.encode (input true [a,b]) sel >>= _) = _
  rw [field_extrema depth .maximum true k _ reads, Lynx.Except.ok_bind]
  exact «=:=/2_self» _

theorem identity_extrema_law (value : Term)
    (required : «identity_extrema:requires/1» value = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «identity_extrema:ensures/1» Erlang.program.fun_table depth value = .ok Term.true := by
  cases value <;> simp [«identity_extrema:requires/1», «is_integer/1», Term.true, Term.false] at required
  rename_i n
  refine ⟨0, fun depth _ => ?_⟩
  let xs := [Key.integer n]
  unfold Lynx.apply «identity_extrema:ensures/1»
  change («order/2» (comparisonDispatch depth) Mode.minimum.encode (input false (identityRows xs)) >>= _) = _
  rw [(identity_extrema depth .minimum false xs).1, Lynx.Except.ok_bind]
  change («project/3» (comparisonDispatch depth) Mode.maximum.encode (input false (identityRows xs))
    (selector (.atom "identity")) >>= _) = _
  rw [(identity_extrema depth .maximum false xs).2, Lynx.Except.ok_bind]
  exact «=:=/2_self» _

end Elixir.BeamJQ.IEEEPathOrderLawsTest
