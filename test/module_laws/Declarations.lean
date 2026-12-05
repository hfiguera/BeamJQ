module

public import Elixir.BeamJQ.ModuleLawsTest
public import Elixir.BeamJQ.Modules

@[expose] public section

namespace Elixir.BeamJQ.ModuleLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Modules
open Erlang.erlang
open Lynx.Term.Bitstring

structure Decl where
  name : Term
  params : List Term
  body : Term

def declare (decl : Decl) (continuation : Term) : Term :=
  .tuple #[.atom "declare", decl.name, .list decl.params, decl.body, continuation]

def declarationChain (decls : List Decl) : Term :=
  decls.foldr declare (.atom "identity")

def signature (decl : Decl) : Term := .tuple #[decl.name, .integer decl.params.length]

private theorem parameter_count (params : List Term) :
    «length/1» (Term.list params) = .ok (.integer params.length) := by
  induction params with
  | nil => rfl
  | cons _ _ ih => simp [«length/1», ih, Int.natCast_succ]

theorem signatures_follow_declaration_order (decls : List Decl) :
    «signatures/1» (declarationChain decls) = .ok (.list (decls.map signature)) := by
  induction decls with
  | nil =>
    unfold declarationChain «signatures/1»
    rfl
  | cons decl rest ih =>
    change «signatures/1» (declare decl (declarationChain rest)) = _
    rw [declare, «signatures/1».eq_def]
    change («length/1» (.list decl.params) >>= _) = _
    rw [parameter_count, Lynx.Except.ok_bind, ih, Lynx.Except.ok_bind]
    rfl

theorem exports_follow_local_declarations (decls : List Decl) (exports : Term) :
    «append_exports/2» (declarationChain decls) exports = .ok (decls.foldr declare exports) := by
  induction decls with
  | nil =>
    unfold declarationChain «append_exports/2»
    rfl
  | cons decl rest ih =>
    change «append_exports/2» (declare decl (declarationChain rest)) exports = _
    rw [declare, «append_exports/2».eq_def]
    change («append_exports/2» (declarationChain rest) exports >>= _) = _
    rw [ih]
    rfl

theorem signature_order_law (first second : Term) :
    «module_signatures_keep_source_order:ensures/2» first second = .ok Term.true := by
  unfold «module_signatures_keep_source_order:ensures/2»
  change («signatures/1» (declarationChain [⟨first, [], .atom "identity"⟩,
    ⟨second, [.atom "arg"], .atom "identity"⟩]) >>= _) = _
  rw [signatures_follow_declaration_order, Lynx.Except.ok_bind]
  simp [signature, «=:=/2», Term.list]

theorem appended_exports_law (name body exports : Term) :
    «module_exports_follow_the_existing_declarations:ensures/3» name body exports = .ok Term.true := by
  unfold «module_exports_follow_the_existing_declarations:ensures/3»
  change («append_exports/2» (declarationChain [⟨name, [], body⟩]) exports >>= _) = _
  rw [exports_follow_local_declarations, Lynx.Except.ok_bind]
  simp [declare, «=:=/2»]

def nameBytes (bytes : List UInt8) : Term :=
  .bitstring ⟨bytes.toArray⟩ 0 (valid_aligned _)

def exportEntry (name arity id : Term) : Term :=
  .tuple #[.tuple #[name, arity], id]

theorem namespace_keeps_the_arity_and_binding (ns name : List UInt8) (arity id : Term) :
    «-export_names/2-fun-0-/2» (nameBytes ns) (exportEntry (nameBytes name) arity id) =
      .ok (exportEntry (nameBytes (ns ++ [58, 58] ++ name)) arity id) := by
  have separator : integerSegment (.integer 14906) (.integer 16) 1 false = .ok (nameBytes [58, 58]) := by
    rfl
  unfold «-export_names/2-fun-0-/2» exportEntry
  simp [nameBytes, binarySegment_aligned, separator, append_bytes, Except.bind, List.append_assoc]

end Elixir.BeamJQ.ModuleLawsTest
