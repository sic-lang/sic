module

public import Sic.Core.Typing.Resumption
import Sic.Core.Typing.Induction
import Sic.Core.Typing.Signature

/-!
# Resumption of the Destructors of a Block

This module proves that the result of each destructor of a codata type of a well-formed signature is
resumable at its nesting, `Term.Resumable`, at any values of its levels and any substitution of its
variables, so that the observation of a corecursor by any of its destructors resumes its branch.

The result of a destructor satisfies `Term.InBlock`, so that `Term.resumable_of` gives its
resumption, by the declarations before the block: its positions are the types of the block that it
holds, whose types are instances.

ADE have no declared types, and no corecursor.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {k : Nat} {sig : Signature} {names : List Name} {r : Grade} {qs : List Quality}
  {ls : List (Level k)} {ps : List Grade} {κ : Universe k} {χ : Grade}

/-- Destructors well formed in the sort `κ` with a nested destructor are in a universe of types. -/
theorem WfDestructors.nested_type {sig' : Signature} {decl : TypeDeclaration}
    {ι : Instance decl.sorts decl.grades} {Γ : Scope} {ns : List Name} {ν : Nesting Nat Γ}
    {as : InstanceArgs decl.levels Γ decl.scope} {ctx : Context decl.levels Γ}
    {ds : Destructors decl.levels Γ ns} {κ' : Universe decl.levels}
    (h : WfDestructors sig' decl ι @ν as ctx ds κ') :
    ∀ νs, Nest.inst νs ∈ ds.nest decl.names → κ'.quality = .type := by
  suffices H : Derivations.Conclusion
      (wfDestructors := fun _ decl _ {_ _} _ _ _ ds κ' _ =>
        ∀ νs, Nest.inst νs ∈ ds.nest decl.names → κ'.quality = .type) from
    H.wfDestructors h
  apply Derivations.induction
  case wfDestructors_nil => exact fun _ _ _ hν => nomatch hν
  case wfDestructors_cons =>
    refine fun hn _ _ _ _ _ _ _ _ hds_ih => fun νs hν => ?_
    rcases List.mem_cons.1 hν with e | e
    · exact nomatch e.trans hn
    · exact hds_ih νs (by simpa only [Destructors.nest_rename] using e)
  case wfDestructors_nested =>
    refine fun hn _ _ _ _ _ _ _ _ hds_ih => fun νs hν => ?_
    rcases List.mem_cons.1 hν with e | e
    · exact nomatch e.trans hn
    · exact hds_ih νs (by simpa only [Destructors.nest_rename] using e)
  case wfDestructors_recursive =>
    refine fun hD _ _ _ _ _ _ hds_ih => fun νs hν => ?_
    rcases List.mem_cons.1 hν with e | e
    · simp only [TypeDeclaration.blockInstance, Term.blockNest, Term.nest, Nest.marks, hD,
      ↓reduceIte] at e
      cases e
    · exact hds_ih νs (by simpa only [Destructors.nest_rename] using e)
  case wfDestructors_nestedBlock => exact fun _ _ _ _ hq _ _ _ _ _ _ _ => fun _ _ => hq
  all_goals intros; trivial

/-- A block of codata types of a well-formed signature that has a nested destructor, at an
admissible instance, is in a universe of types. -/
theorem Signature.HasCodataType.hasNested_type (hsig : WfSig sig) {D : Name}
    {decl : TypeDeclaration} {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) {qs' : List Quality} {ps' : List Grade}
    (hqp : Instance.AsMany decl.sorts decl.grades qs' ps') (hadm : decl.constraint hqp.inst) :
    decl.HasNested hqp.inst → (decl.sort hqp.inst).quality = .type := by
  rintro ⟨j, T', i, νs, hj, hn⟩
  obtain ⟨sig', -, hdecl⟩ := hsig.wfTypeDeclaration h.1
  cases hdecl with
  | data hb _ _ _ _ _ _ =>
    simp [TypeDeclaration.codataTypes, hb] at hj
  | codata _ _ _ hds _ _ _ =>
    refine (hds _ hadm T' (List.mem_of_getElem? hj)).nested_type νs ?_
    unfold Destructors.nestAt at hn
    cases e : ((T'.body hqp.inst).nest decl.names)[i]? with
    | none => simp [e] at hn
    | some x =>
      simp only [e, Option.getD_some] at hn
      exact hn ▸ List.mem_of_getElem? e

/-- The result of each destructor of a codata type of a well-formed signature, at an admissible
instance, is resumable at its nesting, at any values of its levels and any substitution of its
variables.
RFC: `\mathsf{exists}_{\mathsf{resume}}` -/
theorem Signature.HasCodataType.resumable (hsig : WfSig sig) {D : Name} {decl : TypeDeclaration}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} (h : sig.HasCodataType D decl T)
    {qs' : List Quality} {ps' : List Grade} (hqp : Instance.AsMany decl.sorts decl.grades qs' ps')
    (hadm : decl.constraint hqp.inst) {d : Name} {p q ς : Grade} {ps₁ : List Parameter}
    {Ξ : Scope} {Θ : Telescope decl.levels Ξ ps₁} {B : Term decl.levels (Ξ.extend ps₁.length)}
    {ψ : ResultOwnership Grade ps₁.length} (hd : (T.body hqp.inst).Pos d p q ς Ξ Θ B ψ)
    (L : Fin decl.levels → Level k) {Γ' : Scope} (φ : Subst k Γ' (Ξ.extend ps₁.length)) :
    Term.Resumable sig names r qs ls ps κ χ ((B.blockNest decl.names).map .corec)
      ((B.substLevels L).subst φ) := by
  obtain ⟨sig', hsuf, hdecl⟩ := hsig.wfTypeDeclaration h.1
  cases hdecl with
  | data hb _ _ _ _ _ _ =>
    have hT := h.2.1
    simp [TypeDeclaration.codataTypes, hb] at hT
  | codata hb _ _ hds _ _ fresh _ =>
    obtain ⟨_, hB, -⟩ := ((hds _ hadm T h.2.1).inBlock fresh).pos hd
    rw [Term.blockNest_map]
    exact Term.resumable_corec (Signature.instancesResumable sig'
      (hsig.of_suffix ((List.suffix_cons _ _).trans hsuf))
      fun decl' h' => Signature.subset_of_cons_suffix hsuf h') L B hB Nesting.plain φ
        (fun _ _ h => absurd rfl h) fun _ _ h => absurd rfl h

end Sic.Core
