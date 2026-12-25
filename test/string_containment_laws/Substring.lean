module

public import Elixir.BeamJQ.StringContainmentLawsTest
public import ByteMatch
import all Lynx.Modules.Erlang.binary

@[expose] public section

namespace Elixir.BeamJQ.StringContainmentLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Containment
open Lynx.Binary (find longest)
open Erlang.erlang

def containsResult (present : Prop) [Decidable present] : Term :=
  .tuple #[.atom "ok", if present then Term.true else Term.false]

private def stringKind : Term := bytesTerm [115, 116, 114, 105, 110, 103]

private theorem string_kind (bytes : List UInt8) :
    «kind/1» (bytesTerm bytes) = .ok stringKind := by
  unfold «kind/1» Elixir.BeamJQ.Value.«type/1»
  simp [bytesTerm, stringKind, «is_boolean/1», «is_number/1», «is_tuple/1», Term.false]

theorem string_contains_iff_infix (subject pattern : List UInt8) :
    «check/2» (bytesTerm subject) (bytesTerm pattern) = .ok (containsResult (pattern <:+: subject)) := by
  unfold «check/2»
  rw [string_kind, Lynx.Except.ok_bind, string_kind, Lynx.Except.ok_bind]
  have kindEq : «==/2» stringKind stringKind = .ok Term.true := by simp [«==/2», stringKind, bytesTerm]
  rw [kindEq, Lynx.Except.ok_bind]
  cases pattern with
  | nil =>
    change «contains/4» stringKind (bytesTerm subject) (bytesTerm []) (.integer 0) >>= _ = _
    unfold «contains/4» stringKind bytesTerm
    simp [containsResult]
  | cons first rest =>
    have nonempty : first :: rest ≠ [] := by simp
    change («contains/4» stringKind (bytesTerm subject) (bytesTerm (first :: rest)) (.integer 0) >>= _) = _
    unfold «contains/4»
    change ((Erlang.binary.«match/2» (bytesTerm subject) (bytesTerm (first :: rest)) >>= _) >>= _) = _
    rw [binary_match_result _ _ nonempty, Lynx.Except.ok_bind]
    have present := find_detects_infix (first :: rest) subject nonempty 0
    simp only [Nat.zero_add] at present
    cases result : find [first :: rest] 0 subject.length subject 0 with
    | none =>
      rw [result] at present
      have absent : ¬first :: rest <:+: subject := of_decide_eq_false present.symm
      simp [containsResult, absent, «/=/2», Term.false]
    | some matchAt =>
      obtain ⟨index, size⟩ := matchAt
      rw [result] at present
      have occurs : first :: rest <:+: subject := of_decide_eq_true present.symm
      simp [containsResult, occurs, «/=/2», Term.true]

theorem containment_law (subject : Term)
    (typed : «every_binary_contains_itself_and_the_empty_pattern:requires/1» subject = .ok Term.true) :
    «every_binary_contains_itself_and_the_empty_pattern:ensures/1» subject = .ok Term.true := by
  cases subject <;> simp [«every_binary_contains_itself_and_the_empty_pattern:requires/1»,
    «is_binary/1», Term.true, Term.false] at typed
  rename_i bytes bits valid
  by_cases aligned : bits = 0
  case neg => simp [aligned] at typed
  subst bits
  obtain ⟨data⟩ := bytes
  unfold «every_binary_contains_itself_and_the_empty_pattern:ensures/1»
  have full := string_contains_iff_infix data.toList data.toList
  have empty := string_contains_iff_infix data.toList []
  simp [bytesTerm, containsResult] at full empty
  simp [full, empty, «=:=/2»]

theorem string_containment_law :
    (do
      let a ← «check/2» (bytesTerm [195,169,97,195,169]) (bytesTerm [97,195,169])
      let b ← «check/2» (bytesTerm [195,169,97,195,169]) (bytesTerm [195,169,195,169])
      let c ← «check/2» (bytesTerm [195,169,97,195,169]) (bytesTerm [])
      «=:=/2» (.tuple #[a,b,c]) (.tuple #[containsResult True, containsResult False, containsResult True])) =
        .ok Term.true := by
  let subject : List UInt8 := [195, 169, 97, 195, 169]
  let present : List UInt8 := [97, 195, 169]
  let absent : List UInt8 := [195, 169, 195, 169]
  change («check/2» (bytesTerm subject) (bytesTerm present) >>= _) = _
  rw [string_contains_iff_infix, Lynx.Except.ok_bind]
  change («check/2» (bytesTerm subject) (bytesTerm absent) >>= _) = _
  rw [string_contains_iff_infix, Lynx.Except.ok_bind]
  change («check/2» (bytesTerm subject) (bytesTerm []) >>= _) = _
  rw [string_contains_iff_infix]
  rfl

end Elixir.BeamJQ.StringContainmentLawsTest
