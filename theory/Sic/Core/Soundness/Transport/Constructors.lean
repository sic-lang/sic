module

public import Sic.Core.Soundness.Signature
import Sic.Core.Soundness.Closed
import Sic.Core.Soundness.Projections.Rules
import Sic.Core.Soundness.Rules
import Sic.Core.Soundness.StructuralEquality
import Sic.Core.Soundness.Substitution
import Sic.Core.Soundness.Transport
import Sic.Core.Syntax.Signature

/-!
# Soundness of the Casts of the Constructors

This module proves that the rule `(transp_c)` of annex 15 of RFC 36 keeps the meaning.
The cast of a constructor is equal to it, by `Sic/Core/Soundness/Transport.lean`, hence a term of
the second instance, and its closed instances step to the constructor at the second instance applied
to the casts of the fields, since the two instances, which are equal types, have the same head.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {sig sigT : Signature} {ι : Interpretation} {Γ : Scope} {ctx : Context 0 Γ}

/-- `(transp_c)` keeps the meaning.
The Lean does not ask that the declaration records the same sorts for the fields at the two
instances, since the truth of the equality of the instances implies it. -/
theorem ValidEqTermΓ.castCtor (hent : sig.ValidEntries ι sigT) (hs : sig.Positions)
    {decl : TypeDeclaration} {D : Name}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope}
    {con : Constructor decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
    {ls₁ ls₂ : List (Level 0)} {ps : List Grade} {as₁ as₂ : InstanceArgs 0 Γ decl.scope}
    {l : Level 0} {t : Term 0 Γ} (h : sigT.HasDataType D decl T) (hc : con ∈ T.constructors)
    (hI₁ : decl.AsMany qs ls₁ ps) (hI₂ : decl.AsMany qs ls₂ ps) (hadm : decl.constraint hI₁.inst)
    (has₁ : ValidInstanceArgsΓ sig ι ctx as₁ hI₁.params)
    (has₂ : ValidInstanceArgsΓ sig ι ctx as₂ hI₂.params)
    (hl₁ : Universe.LevelEquiv hI₁.sort ⟨.type, l⟩) (hl₂ : Universe.LevelEquiv hI₂.sort ⟨.type, l⟩)
    (ht : ValidTermΓ sig ι ctx t (.equality .type (.succ l) (.sort ⟨.type, l⟩)
      (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂)))
    {ts : Args 0 Γ (con.params hI₁.inst)}
    (hts : ValidArgsΓ sig ι ctx ts (con.fieldsAt hI₁.inst hI₁.levelSubst as₁)) :
    ValidEqTermΓ sig ι ctx
      (.cast ⟨.type, l⟩ (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂) t
        (.ctor D qs ls₁ ps as₁ con.name ts.terms))
      (.ctor D qs ls₂ ps as₂ con.name
        (ts.castFields con.name (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂) t
          (con.fieldsAt hI₁.inst hI₁.levelSubst as₁) (con.fieldsAt hI₂.inst hI₂.levelSubst as₂)
          (con.sortsAt hI₁.inst hI₁.levelSubst)).terms)
      (.inst D qs ls₂ ps as₂) := by
  have hT := ValidTermΓ.instances_eq hent h.hasDeclaredType hI₁ hI₂ hadm has₁ has₂ hl₁ hl₂ ht
  have hu := ValidEqTermΓ.ctor hent h hc hI₁ hI₁ hadm has₁ (fun _ => Level.equivalence.refl _) hts
  have hcast := (ValidEqTermΓ.cast hs hT hu t).trans (ValidEqTermΓ.cast hs hT hu t).symm
  obtain ⟨h', -⟩ := hent.hasDataType h
  have hd := has₁.1.distinct
  refine ⟨hcast.1, fun σ₁ σ₂ hσ => ?_⟩
  have hh := (hT.2 σ₂ σ₂ (hσ.right has₁.1)).sameHead (Whnf.inst ..).computes (Whnf.inst ..).computes
  have hstep := Red.castCtor (e := t.subst σ₂) (D' := D) (qs' := qs) (ls' := ls₁) (ps' := ps)
    (as' := as₁.subst σ₂) (.refl _) rfl h'.interpret hc rfl hI₁ hI₂ rfl rfl
    (Term.SameHead.interpret_iff (ι := ι) |>.2 hh) (ts.subst σ₂)
  rw [Term.ctor_subst, Args.castFields_subst, Constructor.fieldsAt_subst,
    Constructor.fieldsAt_subst]
  have hcl := (hcast.2 σ₁ σ₂ hσ).symm
  rw [Term.cast_subst σ₂, Term.ctor_subst] at hcl
  exact ((ValidEqTerm₀.red_iff hd hstep).1 hcl).symm

end Sic.Core
