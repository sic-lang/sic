module

public import Sic.Core.Meaning
public import Sic.Core.Typing
import Sic.Core.Soundness.Substitution
import Sic.Core.Typing.Lifting.Context
import Sic.Core.Typing.Presuppositions

/-!
# Type Variables of a Block

This module states what the type variables of a block are for the readings of the nested types.
A type nested in a block, that of a field or the result of a destructor, is a type over a
second-order variable for each type of the block, which its substitutions give an abstraction for
each name of the block.

ADE have no declared types, and no nesting.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

/-! ## Type Variables of a Block

The type variables of a block are second-order variables after the context, which a substitution
followed by an abstraction for each name of the block replaces, and whose context commutes with the
substitution of the levels. -/

section

variable {k : Nat}

theorem Telescope.subst_snocNames_weakenBy {Γ Δ : Scope} {e : Scope.Entry} {ps : List Parameter}
    (θ : Subst k Γ Δ) (f : Name → Term k (Γ.extend e.params.length)) (names : List Name)
    (Θ : Telescope k Δ ps) :
    (Θ.rename (Ren.weakenBy e names.length)).subst (Subst.snocNames θ f names) = Θ.subst θ :=
  Telescope.subst_rename_of (fun y => Subst.snocNames_weakenBy θ f names y) Θ

theorem Context.blockVariables_substLevels {k' : Nat} {Γ : Scope} {ps : List Parameter}
    (ls' : Fin k → Level k') (ctx : Context k Γ) (Θ : Telescope k Γ ps) (κ : Universe k) :
    (n : Nat) → (ctx.blockVariables Θ κ n).substLevels ls' =
      (ctx.substLevels ls').blockVariables (Θ.substLevels ls') (κ.substLevels ls') n
  | 0 => rfl
  | n + 1 => by
    show Context.secondOrder ((ctx.blockVariables Θ κ n).substLevels ls')
      ((Θ.rename (Ren.weakenBy _ n)).substLevels ls') ((Term.sort κ).substLevels ls') _ = _
    rw [Context.blockVariables_substLevels ls' ctx Θ κ n, Telescope.substLevels_rename]
    rfl

theorem Context.SecondOrderIn.blockVariables {Γ : Scope} {ps : List Parameter}
    {ctx : Context k Γ} {Θ : Telescope k Γ ps} {κ : Universe k} :
    (n : Nat) → (z : Var (Scope.extendBy [] (.family ps) n) (.family ps)) →
      {Θ' : Telescope k (Γ.extendBy (.family ps) n) ps} →
      {A' : Term k ((Γ.extendBy (.family ps) n).extend ps.length)} →
      (ctx.blockVariables Θ κ n).SecondOrderIn (Ren.liftBy _ n Ren.empty z) Θ' A' →
        Θ' = Θ.rename (Ren.weakenBy _ n)
  | 0, z, _, _, _ => nomatch z
  | n + 1, .zero, _, _, h => by
    change ((ctx.blockVariables Θ κ n).secondOrder (Θ.rename (Ren.weakenBy _ n)) (.sort κ)
      ⟨none, fun _ => none⟩).SecondOrderIn .zero _ _ at h
    cases h
    exact Telescope.rename_rename_of (fun _ => rfl) Θ
  | n + 1, .succ z, _, _, h => by
    change ((ctx.blockVariables Θ κ n).secondOrder (Θ.rename (Ren.weakenBy _ n)) (.sort κ)
      ⟨none, fun _ => none⟩).SecondOrderIn (Ren.liftBy _ n Ren.empty z).succ _ _ at h
    cases h with
    | succSecondOrder h =>
      rw [Context.SecondOrderIn.blockVariables n z h]
      exact Telescope.rename_rename_of (fun _ => rfl) Θ

theorem WfCtx.of_blockVariables {sig : Signature} {Γ : Scope} {ps : List Parameter}
    {ctx : Context k Γ} {Θ : Telescope k Γ ps} {κ : Universe k} :
    (n : Nat) → WfCtx sig (ctx.blockVariables Θ κ n) → WfCtx sig ctx
  | 0, h => h
  | n + 1, h =>
    match h with
    | .secondOrder hA => WfCtx.of_blockVariables n
        (WfCtx.of_append (contextPresuppositions.wfType hA))

/-- A type over the type variables of a block, at the abstractions of the types of the block, at
values `ρ` of its levels and at a closed substitution `σ`, is the type at these values at `σ`
followed by the abstractions at these values at `σ`. -/
theorem TypeDeclaration.blockFamilies_atLevels_subst (decl : TypeDeclaration)
    (I : Instance decl.sorts decl.grades) {Γ : Scope} (as : InstanceArgs decl.levels Γ decl.scope)
    (ρ : Fin decl.levels → Nat) (σ : Subst 0 [] Γ)
    (A₀ : Term decl.levels (Γ.extendBy (.family decl.varyingParams) decl.names.length)) :
    ((A₀.subst (decl.blockFamilies I as)).atLevels ρ).subst σ =
      (A₀.atLevels ρ).subst (Subst.snocNames (e := .family decl.varyingParams) σ
        (fun D => ((decl.blockInstance I D (as.boundVarying decl.varying)).atLevels ρ).subst
          (Subst.liftN decl.varyingParams.length σ)) decl.names) := by
  have h : ∀ {a : Scope.Entry} (x : Var (Γ.extendBy (.family decl.varyingParams)
      decl.names.length) a),
      ((decl.blockFamilies I as x).substLevels fun i => .ofNat (ρ i)).subst
          (Subst.liftN a.params.length σ) =
        Subst.snocNames (e := .family decl.varyingParams) σ (fun D => ((decl.blockInstance I D
          (as.boundVarying decl.varying)).atLevels
          ρ).subst (Subst.liftN decl.varyingParams.length σ)) decl.names x := by
    intro a x
    rcases Var.cases_extendBy _ x with ⟨y, rfl⟩ | ⟨z, rfl⟩
    · rw [TypeDeclaration.blockFamilies, Subst.snocNames_weakenBy, Subst.snocNames_weakenBy,
        Var.eta_substLevels, Var.eta_subst]
    · obtain rfl := Var.extendBy_entry _ z
      obtain ⟨D, -, hz⟩ := Subst.snocNames_liftBy decl.names z
      rw [TypeDeclaration.blockFamilies, hz, hz]
      rfl
  rw [Term.atLevels, Term.substLevels_subst_of (fun _ => rfl), Term.subst_subst_of h]
  rfl

end

section

variable {sig : Signature} {ι : Interpretation}

theorem EqSubst.blockVariables {Γ : Scope} {ps : List Parameter} {ctx : Context 0 Γ}
    {Θ : Telescope 0 Γ ps} {κ : Universe 0} {σ₁ σ₂ : Subst 0 [] Γ}
    (hσ : EqSubst sig ι ctx σ₁ σ₂) {g₁ g₂ : Name → Term 0 (Scope.extend [] ps.length)} :
    (names : List Name) → (∀ D ∈ names, ∀ τ₁ τ₂,
      EqSubst sig ι (Context.empty.append (Θ.subst σ₁)) τ₁ τ₂ →
        ValidEqTerm₀ sig ι ((g₁ D).subst τ₁) ((g₂ D).subst τ₂) (.sort κ)) →
      EqSubst sig ι (ctx.blockVariables Θ κ names.length)
        (Subst.snocNames (e := .family ps) σ₁ g₁ names)
        (Subst.snocNames (e := .family ps) σ₂ g₂ names)
  | [], _ => hσ
  | D :: names, h => by
    refine (EqSubst.secondOrder_iff _ _ _ _ _ _).2
      ⟨EqSubst.blockVariables hσ names fun D' hD' => h D' (List.mem_cons_of_mem _ hD'),
        fun τ₁ τ₂ hτ => ?_⟩
    have e := Telescope.subst_snocNames_weakenBy (e := .family ps) σ₁ g₁ names Θ
    exact h D List.mem_cons_self τ₁ τ₂ (by rw [← e]; exact hτ)

end

end Sic.Core
