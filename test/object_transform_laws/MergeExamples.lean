module

public import Merge

@[expose] public section

namespace Elixir.BeamJQ.ObjectTransformLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Operators
open Erlang.erlang

private def single (key : String) (v : Term) : Obj := ⟨[(bytes key,v)], none⟩

theorem shallow_law (value : Term) :
    ∃ bound : Nat, ∀ fuel : Nat, bound ≤ fuel →
      Lynx.apply «shallow_replaces_object:ensures/1» Erlang.program.fun_table fuel value = .ok Term.true := by
  refine ⟨0, fun fuel _ => ?_⟩
  have h := add fuel (single "k" (single "a" (.atom "nil")).encode) (single "k" value) rfl rfl
  simp only [single, Obj.entries, initial, Obj.keys, Term.mapEntries_singleton] at h
  unfold Lynx.apply «shallow_replaces_object:ensures/1»
  change («binary/3» _ _ _ _ >>= _) = _
  erw [h, Lynx.Except.ok_bind]
  let t := ok (Acc.mk [(bytes "k",value)] [bytes "k"]).encode
  change «=:=/2» t t = _
  simp [«=:=/2»]

private theorem singleton_safe (key : String) (v : Term) (safe : Safe v) :
    Children (single key v).fields := by
  intro k x found
  simp only [single, Term.mapLookup_cons, Term.mapLookup_nil] at found
  split at found
  · cases found; exact safe
  · contradiction

private theorem nested (n : Nat) (v : Term) :
    merge (member (n+1)) (single "k" (single "a" v).encode) (single "k" (.map [])) =
      some (Acc.mk [(bytes "k", (Acc.mk [(bytes "a",v)] [bytes "a"]).encode)] [bytes "k"]).encode := by
  have inner : member (n+1) (single "a" v).encode (.map []) =
      some (Acc.mk [(bytes "a",v)] [bytes "a"]).encode := by
    rw [member]
    change merge (member n) (single "a" v) ⟨[],none⟩ = _
    simp only [merge, single, Obj.entries, Term.mapEntries_nil, combine, initial, Obj.keys, Term.mapEntries_singleton]
    rfl
  simp only [merge, single, Obj.entries, initial, Obj.keys, Term.mapEntries_singleton, combine]
  change (Option.map Acc.encode (member (n+1) (single "a" v).encode (.map []) >>= _)) = _
  rw [inner]
  rfl

theorem recursive_law (v : Term) (required : «recursive_preserves_child:requires/1» v = .ok Term.true) :
    ∃ bound : Nat, ∀ fuel : Nat, bound ≤ fuel →
      Lynx.apply «recursive_preserves_child:ensures/1» Erlang.program.fun_table fuel v = .ok Term.true := by
  have safe : Safe v := by
    cases v <;> simp [«recursive_preserves_child:requires/1», «is_integer/1», Term.true, Term.false] at required
    exact .leaf _ rfl
  refine ⟨10001, fun fuel enough => ?_⟩
  have h := multiply fuel enough (single "k" (single "a" v).encode) (single "k" (.map [])) rfl rfl
    (singleton_safe _ _ (.obj (single "a" v) rfl (singleton_safe _ _ safe)))
    (singleton_safe _ _ (.obj ⟨[],none⟩ rfl (by intro _ _ h; contradiction)))
  rw [nested 9999] at h
  unfold Lynx.apply «recursive_preserves_child:ensures/1»
  change («binary/3» _ _ _ _ >>= _) = _
  erw [h, Lynx.Except.ok_bind]
  let t := ok (Acc.mk [(bytes "k",(Acc.mk [(bytes "a",v)] [bytes "a"]).encode)] [bytes "k"]).encode
  change «=:=/2» t t = _
  simp [«=:=/2»]

end Elixir.BeamJQ.ObjectTransformLawsTest
