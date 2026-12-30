module

public import Sic.Core.Typing
import Sic.Core.Syntax.Signature
import Sic.Core.Typing.Induction
import Sic.Core.Typing.Presuppositions

/-!
# Inversion

This module proves the inversion of the rules `(var_X)`, `(D)`, `(U)` and `(Ω)` of annex 15 of
RFC 36: a typing of an application of a second-order variable, or of an instance of a declared type,
has the premises of its rule, and a typing of a sort gives it a type equal to the one of its rule,
since the rule of its term and the rule `(conv)`, which keeps the term and its premises, are the
only ones that conclude it.
The proof is by the induction on the derivations, `Derivations.induction`, through the premise of
`(conv)`.

The inversions of `(var_X)` and `(D)` leave out the type of the typing, which is the type that the
rule gives or a type equal to it.

The type declaration of the premises of `(D)` is the one of the signature that declares the name of
the instance, since the names of a well-formed signature are distinct.

ADE prove the inversion of each of their rules, with the equality of the type to the one that the
rule gives.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {sig : Signature} {k : Nat}

/-- Its counterpart in ADE is for the applications.

ADE: [`inversion-app`][ADE], in `Definition/Typed/Inversion.agda`. -/
theorem HasType.secondOrder_inv {Γ : Scope} {ctx : Context k Γ} {ps : List Parameter}
    {ψ : ResultOwnership Grade ps.length} {X : Var Γ (.secondOrder ps ψ)} {ts : Args k Γ ps}
    {B : Term k Γ} (h : HasType sig ctx (.var X ts) B) :
    ∃ (Θ : Telescope k Γ ps) (A : Term k (Γ.extend ps.length)),
      ctx.SecondOrderIn X Θ A ∧ HasArgs sig ctx ts Θ :=
  go h rfl
where
  go {Γ : Scope} {ctx : Context k Γ} {ps : List Parameter} {ψ : ResultOwnership Grade ps.length}
      {X : Var Γ (.secondOrder ps ψ)} {ts : Args k Γ ps} : {t B : Term k Γ} →
      HasType sig ctx t B → t = .var X ts →
      ∃ (Θ : Telescope k Γ ps) (A : Term k (Γ.extend ps.length)),
        ctx.SecondOrderIn X Θ A ∧ HasArgs sig ctx ts Θ := by
    suffices H : Derivations.Conclusion
        (hasType := fun sig {k Γ} ctx t _ _ => ∀ {ps : List Parameter}
          {ψ : ResultOwnership Grade ps.length} {X : Var Γ (.secondOrder ps ψ)} {ts : Args k Γ ps},
          t = .var X ts → ∃ (Θ : Telescope k Γ ps) (A : Term k (Γ.extend ps.length)),
            ctx.SecondOrderIn X Θ A ∧ HasArgs sig ctx ts Θ) from
      fun {_ _} h e => H.hasType h e
    apply Derivations.induction
    case hasType_secondOrder =>
      refine fun hX hts hts_ih => fun e => ?_
      cases e; exact ⟨_, _, hX, hts⟩
    case hasType_conv => exact fun ht _ ht_ih _ => fun e => ht_ih e
    case hasType_var | hasType_const | hasType_univ | hasType_prop | hasType_inst |
        hasType_equality | hasType_reflProof | hasType_transp | hasType_propExt |
        hasType_projField | hasType_projArgument | hasType_projResult | hasType_coind |
        hasType_ctor | hasType_recursor | hasType_obs | hasType_corec =>
      intros; cases ‹_ = _›
    all_goals intros; trivial

/-- A typing of a sort gives it a type equal to the universe above its level.

ADE: [`inversion-U`][ADE], in `Definition/Typed/Inversion/Primitive.agda`. -/
theorem HasType.sort_inv {Γ : Scope} {ctx : Context k Γ} {κ : Universe k} {B : Term k Γ}
    (h : HasType sig ctx (.sort κ) B) :
    EqType sig ctx (.sort ⟨.type, .succ κ.level⟩) B :=
  go h rfl
where
  go {Γ : Scope} {ctx : Context k Γ} {κ : Universe k} : {t B : Term k Γ} →
      HasType sig ctx t B → t = .sort κ → EqType sig ctx (.sort ⟨.type, .succ κ.level⟩) B := by
    suffices H : Derivations.Conclusion
        (hasType := fun sig {k Γ} ctx t B _ => ∀ {κ : Universe k}, t = .sort κ →
          EqType sig ctx (.sort ⟨.type, .succ κ.level⟩) B) from
      fun {_ _} h e => H.hasType h e
    apply Derivations.induction
    case hasType_univ | hasType_prop =>
      refine fun hctx hctx_ih => fun e => ?_
      cases e; exact .refl (.univType (.univ hctx))
    case hasType_conv => exact fun _ hA ht_ih _ => fun e => (ht_ih e).trans hA
    case hasType_var | hasType_secondOrder | hasType_const | hasType_inst | hasType_equality |
        hasType_reflProof | hasType_transp | hasType_propExt | hasType_projField |
        hasType_projArgument | hasType_projResult | hasType_coind | hasType_ctor |
        hasType_recursor | hasType_obs | hasType_corec =>
      intros; cases ‹_ = _›
    all_goals intros; trivial

/-- Its counterpart in ADE is for the types of functions and of pairs.

ADE: [`inversion-ΠΣ-U`][ADE], in `Definition/Typed/Inversion/Primitive.agda`. -/
theorem HasType.inst_inv {Γ Δ : Scope} {ctx : Context k Γ} {D : Name} {qs : List Quality}
    {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ Δ} {B : Term k Γ}
    (h : HasType sig ctx (.inst D qs ls ps as) B) :
    ∃ (decl : TypeDeclaration) (hΔ : Δ = decl.scope)
        (hI : decl.AsMany qs ls ps),
      sig.HasDeclaredType D decl ∧ decl.constraint hI.inst ∧
        HasInstanceArgs sig ctx (hΔ ▸ as : InstanceArgs k Γ decl.scope) hI.params :=
  go h rfl
where
  go {Γ Δ : Scope} {ctx : Context k Γ} {D : Name} {qs : List Quality} {ls : List (Level k)}
      {ps : List Grade} {as : InstanceArgs k Γ Δ} : {t B : Term k Γ} →
      HasType sig ctx t B → t = .inst D qs ls ps as →
      ∃ (decl : TypeDeclaration) (hΔ : Δ = decl.scope)
          (hI : decl.AsMany qs ls ps),
        sig.HasDeclaredType D decl ∧ decl.constraint hI.inst ∧
          HasInstanceArgs sig ctx (hΔ ▸ as : InstanceArgs k Γ decl.scope) hI.params := by
    suffices H : Derivations.Conclusion
        (hasType := fun sig {k Γ} ctx t _ _ => ∀ {Δ : Scope} {D : Name} {qs : List Quality}
          {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ Δ},
          t = .inst D qs ls ps as →
          ∃ (decl : TypeDeclaration) (hΔ : Δ = decl.scope)
              (hI : decl.AsMany qs ls ps),
            sig.HasDeclaredType D decl ∧ decl.constraint hI.inst ∧
              HasInstanceArgs sig ctx (hΔ ▸ as : InstanceArgs k Γ decl.scope) hI.params) from
      fun {_ _} h e => H.hasType h e
    apply Derivations.induction
    case hasType_inst =>
      refine fun h hI hadm has has_ih => fun e => ?_
      cases e; exact ⟨_, rfl, hI, h, hadm, has⟩
    case hasType_conv => exact fun ht _ ht_ih _ => fun e => ht_ih e
    case hasType_var | hasType_secondOrder | hasType_const | hasType_univ | hasType_prop |
        hasType_equality | hasType_reflProof | hasType_transp | hasType_propExt |
        hasType_projField | hasType_projArgument | hasType_projResult | hasType_coind |
        hasType_ctor | hasType_recursor | hasType_obs | hasType_corec =>
      intros; cases ‹_ = _›
    all_goals intros; trivial

theorem HasType.inst_inv_of_mem {Γ : Scope} {ctx : Context k Γ} {decl : TypeDeclaration} {D : Name}
    {qs : List Quality} {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ decl.scope}
    {B : Term k Γ} (h : HasType sig ctx (.inst D qs ls ps as) B)
    (hd : .typeDeclaration decl ∈ sig) (hD : D ∈ decl.names) :
    ∃ (hI : decl.AsMany qs ls ps),
      sig.HasDeclaredType D decl ∧ decl.constraint hI.inst ∧
        HasInstanceArgs sig ctx as hI.params := by
  obtain ⟨decl', hΔ, hI, hD', hadm, has⟩ := h.inst_inv
  have hm : D ∈ decl'.names := by
    rcases hD'.2 with ⟨T, hT, rfl⟩ | ⟨T, hT, rfl⟩
    · exact TypeDeclaration.name_mem_names hT
    · exact TypeDeclaration.codata_name_mem_names hT
  have he := (presuppositions.wfCtx (contextPresuppositions.hasType h)).distinct.entry_unique
    hD'.1 hd (n := D) hm hD
  injection he with he
  subst he
  exact ⟨hI, hD', hadm, has⟩

end Sic.Core
