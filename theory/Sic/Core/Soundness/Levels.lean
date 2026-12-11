module

public import Sic.Core.Meaning.Levels
import Sic.Core.Soundness.Substitution

/-!
# Equal Substitutions at Levels by Their Values

This module states that two equal substitutions of a context are equal substitutions of the context
at levels of the same values, which the meaning of the closed judgments does not tell apart.
The soundness reads the fields of a type declaration and the arguments of a destructor at the values
of the levels of an instance, while an instance gives them at its own levels.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

theorem EqSubst.levelEquiv {sig : Signature} {ι : Interpretation} : {Γ : Scope} →
    {ctx₁ ctx₂ : Context 0 Γ} → Context.LevelEquiv ctx₁ ctx₂ → {σ₁ σ₂ : Subst 0 [] Γ} →
      EqSubst sig ι ctx₁ σ₁ σ₂ → EqSubst sig ι ctx₂ σ₁ σ₂
  | _, _, _, .empty, _, _, hσ => hσ
  | _, _, _, .var h hA, _, _, hσ => by
    obtain ⟨hσ, ht⟩ := (EqSubst.var_iff _ _ _ _).1 hσ
    exact (EqSubst.var_iff _ _ _ _).2 ⟨EqSubst.levelEquiv h hσ,
      ht.levelEquiv (Term.LevelEquiv.refl _) (Term.LevelEquiv.refl _)
        (hA.subst (Subst.LevelEquiv.refl _))⟩
  | _, _, _, .secondOrder ψ h hΘ hA, _, _, hσ => by
    obtain ⟨hσ, ht⟩ := (EqSubst.secondOrder_iff _ _ _ _ _ _).1 hσ
    refine (EqSubst.secondOrder_iff _ _ _ _ _ _).2 ⟨EqSubst.levelEquiv h hσ, fun τ₁ τ₂ hτ => ?_⟩
    have hτ' := EqSubst.levelEquiv
      (Context.LevelEquiv.empty.append (hΘ.symm.subst (Subst.LevelEquiv.refl _))) hτ
    exact (ht τ₁ τ₂ hτ').levelEquiv (Term.LevelEquiv.refl _) (Term.LevelEquiv.refl _)
      ((hA.subst (Subst.LevelEquiv.refl _)).subst (Subst.LevelEquiv.refl _))
termination_by _ ctx₁ => ctx₁.size
decreasing_by
  all_goals first
    | (simp only [Context.size]; omega)
    | (rw [Context.size_append]; simp only [Context.size]; omega)

/-- Two equal substitutions stay equal when the second one changes up to its levels, since the
types of a context read the first one only. -/
theorem EqSubst.levelEquiv_right {sig : Signature} {ι : Interpretation} : {Γ : Scope} →
    {ctx : Context 0 Γ} → {σ₁ σ₂ σ₂' : Subst 0 [] Γ} → Subst.LevelEquiv σ₂ σ₂' →
      EqSubst sig ι ctx σ₁ σ₂ → EqSubst sig ι ctx σ₁ σ₂'
  | _, .empty, _, _, _, _, _ => (EqSubst.empty_iff _ _).2 trivial
  | _, .var _ _, _, _, _, h, hσ => by
    obtain ⟨hσ, ht⟩ := (EqSubst.var_iff _ _ _ _).1 hσ
    exact (EqSubst.var_iff _ _ _ _).2 ⟨EqSubst.levelEquiv_right (fun x => h x.succ) hσ,
      ht.levelEquiv (Term.LevelEquiv.refl _) (h .zero) (Term.LevelEquiv.refl _)⟩
  | _, .secondOrder _ _ _ _, _, _, _, h, hσ => by
    obtain ⟨hσ, ht⟩ := (EqSubst.secondOrder_iff _ _ _ _ _ _).1 hσ
    exact (EqSubst.secondOrder_iff _ _ _ _ _ _).2 ⟨EqSubst.levelEquiv_right (fun x => h x.succ) hσ,
      fun τ₁ τ₂ hτ => (ht τ₁ τ₂ hτ).levelEquiv (Term.LevelEquiv.refl _)
        ((h .zero).subst (Subst.LevelEquiv.refl _)) (Term.LevelEquiv.refl _)⟩

/-- Two equal substitutions of a meaningful context stay equal when both change up to their
levels. -/
theorem EqSubst.levelEquiv_subst {sig : Signature} {ι : Interpretation} {Γ : Scope}
    {ctx : Context 0 Γ} (hctx : ValidCtx₀ sig ι ctx) {σ₁ σ₂ σ₁' σ₂' : Subst 0 [] Γ}
    (h₁ : Subst.LevelEquiv σ₁ σ₁') (h₂ : Subst.LevelEquiv σ₂ σ₂') (h : EqSubst sig ι ctx σ₁ σ₂) :
    EqSubst sig ι ctx σ₁' σ₂' :=
  ((((h.levelEquiv_right h₂).symm hctx).levelEquiv_right h₁).symm hctx)

theorem EqSubst.substLevels_iff_atLevels {sig : Signature} {ι : Interpretation} {k : Nat}
    (L : Fin k → Level 0) {Ξ : Scope} {ps : List Parameter} (Θ : Telescope k Ξ ps)
    {τ τ' : Subst 0 [] Ξ} (hτ : Subst.LevelEquiv τ τ') {σ₁ σ₂ : Subst 0 [] _} :
    EqSubst sig ι (Context.empty.append ((Θ.substLevels L).subst τ)) σ₁ σ₂ ↔
      EqSubst sig ι (Context.empty.append ((Θ.atLevels fun i => (L i).closedValue).subst τ'))
        σ₁ σ₂ :=
  ⟨EqSubst.levelEquiv (Context.LevelEquiv.append .empty (Θ.closedValues_levelEquiv L hτ)),
    EqSubst.levelEquiv (Context.LevelEquiv.append .empty (Θ.closedValues_levelEquiv L hτ).symm)⟩

theorem EqSubst.atLevels_of_substLevels {sig : Signature} {ι : Interpretation} {k : Nat}
    (L : Fin k → Level 0) {Γ : Scope} {ctx : Context k Γ} {σ₁ σ₂ : Subst 0 [] Γ}
    (h : EqSubst sig ι (ctx.substLevels L) σ₁ σ₂) :
    EqSubst sig ι (ctx.atLevels fun i => (L i).closedValue) σ₁ σ₂ :=
  EqSubst.levelEquiv
    (Context.substLevels_levelEquiv (fun _ => Level.equivalence.symm (Level.ofNat_closedValue _)) _)
    h

/-- The substitutions of the scope of a recursor or a corecursor followed by equal arguments that
vary of equal closed instances are equal in the context extended by the telescope of the parameters
that vary, when the uniform arguments of the first instance are those of the recursor or the
corecursor up to their levels. -/
theorem EqSubst.append_varyingTelescope {sig : Signature} {ι : Interpretation} {Γ : Scope}
    {ctx : Context 0 Γ} {decl : TypeDeclaration} (I : Instance decl.sorts decl.grades)
    (L : Fin decl.levels → Level 0) (as : InstanceArgs 0 Γ decl.scope) {σ₁ σ₂ : Subst 0 [] Γ}
    (hσ : EqSubst sig ι ctx σ₁ σ₂) {a a₂ : InstanceArgs 0 [] decl.scope}
    (ha : EqSubst sig ι ((decl.params I).substLevels L) a.toSubst a₂.toSubst)
    (hu : InstanceArgs.LevelEquiv (a.uniform decl.varying) ((as.subst σ₁).uniform decl.varying)) :
    EqSubst sig ι (ctx.append (decl.varyingTelescope I L as))
      (Subst.append σ₁ (a.varying decl.varying).toSubst)
      (Subst.append σ₂ (a₂.varying decl.varying).toSubst) := by
  refine (EqSubst.append_append_iff ctx _ _ _ _ _).2 ⟨hσ, ?_⟩
  rw [TypeDeclaration.varyingTelescope_subst]
  exact EqSubst.levelEquiv (Context.LevelEquiv.append .empty
    (Telescope.LevelEquiv.subst hu.toSubst (Telescope.LevelEquiv.refl _)))
    (EqSubst.varyingTelescope I L ha)

end Sic.Core
