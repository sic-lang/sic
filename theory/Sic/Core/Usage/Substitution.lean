module

public import Sic.Core.Substitution.Composition
public import Sic.Core.Usage.Substitution.Simultaneous
public import Sic.Core.Usage.Substitution.Vector
import Sic.Core.Usage.Image
import Sic.Core.Usage.Renaming
import Sic.Core.Usage.Substitution.Mode

/-!
# Substitution of the Usage

This module proves `(subst_▶)` of annex 17 of RFC 36: the substitution of an abstraction `x̄. u` for
the variable `x` that extends the scope, which gives each other variable itself, keeps the usage,
the uses of `u` counted as many times as the grade `p` of `x` says.

It applies the stability of the usage under the simultaneous substitutions twice.
The application of an abstraction to arguments substitutes the arguments for its variables one at
a time, each argument checked in the mode `m ⊙ p'` of the grade `p'` of its parameter and counted
`p'` times, which the vector `⌜m⌝ · p'` of its variable in the abstraction counts as well, since the
uses of the argument lie in the image of its mode.
The substitution of `x̄. u` for `x` then reads the abstraction, checked in the mode `m ⊙ p`, at each
application of `x`, whose mode is as erased as `m ⊙ p`, by the product of the mode.

ADE: [`sgSubstₘ-lemma₂`][ADE], in `Graded/Substitution/Properties.agda`.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

/-! ## Variables Substituted by Themselves

A variable that a substitution gives itself, applied to arguments, uses itself as the mode of the
application allows, plus the uses of the arguments. -/

theorem Mode.mul_comm : ∀ m₁ m₂ : Mode, m₁ ·ᵐ m₂ = m₂ ·ᵐ m₁ := by decide

/-- The vectors of a substitution that gives the variable that extends the scope what uses the
variables as `δ` allows, and each other variable itself. -/
def GradeVector.substSnoc {n : Nat} (δ : GradeVector n) : Fin (n + 1) → GradeVector n :=
  Fin.cases δ GradeVector.units

/-- The bounds of the modes of a substitution that gives the variable that extends the scope what
is checked in the mode `m`, and each other variable itself. -/
def Mode.boundsSnoc {n : Nat} (m : Mode) : Fin (n + 1) → Mode := Fin.cases m fun _ => .oneOne

theorem Usage.eta_instantiate {sig : Signature} {k : Nat} {Γ Γ' : Scope} {e : Scope.Entry}
    (y : Var Γ e) (α : Ren Γ' Γ) {m : Mode} {ts : Args k Γ' e.params} {ξ : GradeVector Γ'.length}
    (hts : UsageArgs sig ξ m ts) :
    Usage sig ((m.grade ·ᶜ (GradeVector.units y.toFin).rename α) +ᶜ ξ) m
      (((Var.eta y).rename (Ren.liftN _ α)).instantiate ts) := by
  rw [Var.eta_rename, Var.eta_instantiate, GradeVector.units,
    GradeVector.rename_commutes.rename_update]
  refine (congrArg (fun v => Usage sig v m _) ?_).mp (Usage.var hts)
  congr 1
  funext j
  simp only [GradeVector.smul, GradeVector.update, GradeVector.zero]
  split
  · exact (Grade.modality.semiring.mul_one _).symm
  · exact (Grade.modality.semiring.mul_zero _).symm

/-! ## Instantiation of the Usage

An abstraction applied to arguments uses the variables as the abstraction does, plus the uses of the
arguments. -/

/-- The substitution of the argument `t` for the first variable of the telescope of an abstraction,
in the mode `m ⊙ p` of the grade `p` of its parameter, which gives each other variable itself. -/
theorem Subst.Uses.single {sig : Signature} {k : Nat} {Γ : Scope} {m : Mode} {p : Grade}
    {γ : GradeVector Γ.length} {t : Term k Γ} (ht : Usage sig γ (m ⊙ p) t) :
    Subst.Uses sig (Subst₀.toSubst (Subst₀.single t)) (GradeVector.substSnoc γ)
      (Mode.boundsSnoc (m ⊙ p)) := by
  intro e y Γ' α m' ts ξ hm hts
  cases y with
  | zero =>
    cases hts
    have hm : (m ⊙ p) ·ᵐ m' = m' := hm
    show Usage sig _ m' (t.rename α)
    have h := usageStableUnderModeProduct.usage m' (usageStableUnderRenaming.usage α ht)
    rw [Mode.mul_comm, hm] at h
    rw [(GradeVector.module Grade.modality).add_comm, (GradeVector.module Grade.modality).zero_add]
    exact h
  | succ y => exact Usage.eta_instantiate y α hts

/-- An abstraction applied to arguments uses the variables as the abstraction does, plus the uses
of the arguments, each counted as many times as the grade of its parameter says. -/
theorem Usage.instantiate {sig : Signature} {k : Nat} {Γ : Scope} {m : Mode} :
    {ps : List Parameter} → {η ξ : GradeVector Γ.length} → {B : Term k (Γ.extend ps.length)} →
    {ts : Args k Γ ps} → Usage sig (η.extendParams m.grade ps) m B → UsageArgs sig ξ m ts →
    Usage sig (η +ᶜ ξ) m (B.instantiate ts)
  | [], _, _, _, _, hB, .nil => by
    rw [(GradeVector.module Grade.modality).add_comm, (GradeVector.module Grade.modality).zero_add]
    exact hB
  | p :: ps, η, _, B, _, hB, .cons (γ := γ) (δ := ξ) (t := t) ht hts => by
    have e := Term.subst₀_liftN_eq_subst ps.length (Subst₀.single t) B
    show Usage sig _ m ((B.subst₀ (Subst₀.liftN ps.length (Subst₀.single t))).instantiate _)
    rw [e]
    have hb : Mode.Bounds (Mode.boundsSnoc (m ⊙ p.usage)) m (η ∙ (m.grade * p.usage)) :=
      fun i => by
        cases i using Fin.cases with
        | zero => exact (by decide : ∀ (m : Mode) (p : Grade),
            (m ⊙ p) ·ᵐ (m ⊙ (m.grade * p)) = m ⊙ (m.grade * p)) m p.usage
        | succ i => exact (by decide : ∀ m : Mode, Mode.oneOne ·ᵐ m = m) _
    have hB' := usageStableUnderSimultaneousSubstitution.usage hB
      (hb.extendParams (r := m.grade) ps) (Subst.Uses.liftN ps.length (Subst.Uses.single ht))
    replace hB' := (congrArg (fun v => Usage sig v m _) (GradeVector.subst_extendParams
      (Δ := .var :: Γ) (η ∙ (m.grade * p.usage)) m.grade ps (GradeVector.substSnoc γ))).mp hB'
    have hη : GradeVector.subst (η ∙ (m.grade * p.usage)) (GradeVector.substSnoc γ) =
        (m.grade * p.usage) ·ᶜ γ +ᶜ η :=
      congrArg (_ +ᶜ ·) (GradeVector.subst_units η)
    rw [hη] at hB'
    refine .sub (Usage.instantiate hB' hts) fun i => ?_
    have himage := GradeVector.image_smul_odot (usageInImage.usage ht) i
    simp only [GradeVector.add, GradeVector.smul] at himage ⊢
    rw [Grade.modality.semiring.mul_assoc]
    exact (by decide : ∀ a b c d : Grade, b ≤ c → a + (b + d) ≤ c + a + d) _ _ _ _ himage

/-! ## Stability of the Usage

The stability of each judgment of usage under the substitution of an abstraction for the variable
that extends the scope is a field of `UsageStableUnderSubstitution`. -/

/-- The substitution of the abstraction `x̄. u` for the variable that extends the scope, which gives
each other variable itself, as the vectors of `u` and of the variables allow, in the modes as erased
as the mode `m ⊙ p` of `u`. -/
theorem Subst.Uses.snoc {sig : Signature} {k : Nat} {Γ : Scope} {e : Scope.Entry} {m : Mode}
    {p : Grade} {δ : GradeVector Γ.length} {u : Term k (Γ.extend e.params.length)}
    (hu : Usage sig (δ.extendParams (m ⊙ p).grade e.params) (m ⊙ p) u) :
    Subst.Uses sig (Subst.snoc (e := e) (fun y => Var.eta y) u) (GradeVector.substSnoc δ)
      (Mode.boundsSnoc (m ⊙ p)) := by
  intro e' y Γ' α m' ts ξ hm hts
  cases y with
  | zero =>
    have hm : (m ⊙ p) ·ᵐ m' = m' := hm
    show Usage sig _ m' ((u.rename (Ren.liftN _ α)).instantiate ts)
    have h := usageStableUnderRenaming.usage (Ren.liftN _ α) hu
    rw [GradeVector.rename_extendParams] at h
    have h' := usageStableUnderModeProduct.usage m' h
    rw [GradeVector.smul_extendParams, ← Mode.grade_mul, Mode.mul_comm, hm] at h'
    exact Usage.instantiate h' hts
  | succ y => exact Usage.eta_instantiate y α hts

theorem Mode.Bounds.snoc {n : Nat} (m : Mode) (p : Grade) (γ : GradeVector n) :
    Mode.Bounds (Mode.boundsSnoc (m ⊙ p)) m (γ ∙ p) := fun i => by
  cases i using Fin.cases with
  | zero => exact (by decide : ∀ (m : Mode) (p : Grade), (m ⊙ p) ·ᵐ (m ⊙ p) = m ⊙ p) m p
  | succ i => exact (by decide : ∀ m : Mode, Mode.oneOne ·ᵐ m = m) _

theorem GradeVector.subst_snoc {n : Nat} (γ δ : GradeVector n) (p : Grade) :
    GradeVector.subst (γ ∙ p) (GradeVector.substSnoc δ) = γ +ᶜ p ·ᶜ δ :=
  (congrArg (_ +ᶜ ·) (GradeVector.subst_units γ)).trans
    ((GradeVector.module Grade.modality).add_comm _ _)

/-- The judgments of usage are stable under the substitution of an abstraction for the variable
that extends the scope, which gives each other variable itself.

ADE: [`sgSubstₘ-lemma₂`][ADE], in `Graded/Substitution/Properties.agda`. -/
structure UsageStableUnderSubstitution : Prop where
  /-- A term, substituted, uses the other variables as it did, plus the uses of the abstraction
  counted as many times as the grade of the variable says.
  RFC: `\mathsf{subst}_{▶}.t` -/
  usage : ∀ {sig : Signature} {k : Nat} {Γ : Scope} {e : Scope.Entry} {γ δ : GradeVector Γ.length}
    {m : Mode} {p : Grade} {u : Term k (Γ.extend e.params.length)} {t : Term k (e :: Γ)},
    Usage sig (δ.extendParams (m ⊙ p).grade e.params) (m ⊙ p) u →
    Usage sig (Γ := e :: Γ) (γ ∙ p) m t →
    Usage sig (γ +ᶜ p ·ᶜ δ) m (t.subst (Subst.snoc (fun y => Var.eta y) u))
  /-- Arguments of a telescope, substituted, use the other variables as they did, plus the uses of
  the abstraction counted as many times as the grade of the variable says.
  RFC: `\mathsf{subst}_{▶}.\bar t` -/
  usageArgs : ∀ {sig : Signature} {k : Nat} {Γ : Scope} {e : Scope.Entry}
    {γ δ : GradeVector Γ.length} {m : Mode} {p : Grade} {u : Term k (Γ.extend e.params.length)}
    {ps : List Parameter} {ts : Args k (e :: Γ) ps},
    Usage sig (δ.extendParams (m ⊙ p).grade e.params) (m ⊙ p) u →
    UsageArgs sig (Γ := e :: Γ) (γ ∙ p) m ts →
    UsageArgs sig (γ +ᶜ p ·ᶜ δ) m (ts.subst (Subst.snoc (fun y => Var.eta y) u))
  /-- Arguments of an instance, substituted, use the other variables as they did, plus the uses of
  the abstraction counted as many times as the grade of the variable says.
  RFC: `\mathsf{subst}_{▶}.\bar a` -/
  usageInstanceArgs : ∀ {sig : Signature} {k : Nat} {Γ Ξ : Scope} {e : Scope.Entry}
    {γ δ : GradeVector Γ.length} {m : Mode} {p : Grade} {u : Term k (Γ.extend e.params.length)}
    {ζ : GradeVector Ξ.length} {as : InstanceArgs k (e :: Γ) Ξ},
    Usage sig (δ.extendParams (m ⊙ p).grade e.params) (m ⊙ p) u →
    UsageInstanceArgs sig (Γ := e :: Γ) (γ ∙ p) m ζ as →
    UsageInstanceArgs sig (γ +ᶜ p ·ᶜ δ) m ζ (as.subst (Subst.snoc (fun y => Var.eta y) u))
  /-- A telescope, substituted, uses the other variables as it did, plus the uses of the
  abstraction counted as many times as the grade of the variable says.
  RFC: `\mathsf{subst}_{▶}.\Theta` -/
  usageTelescope : ∀ {sig : Signature} {k : Nat} {Γ : Scope} {e : Scope.Entry}
    {γ δ : GradeVector Γ.length} {m : Mode} {p : Grade} {u : Term k (Γ.extend e.params.length)}
    {ps : List Parameter} {Θ : Telescope k (e :: Γ) ps},
    Usage sig (δ.extendParams (m ⊙ p).grade e.params) (m ⊙ p) u →
    UsageTelescope sig (Γ := e :: Γ) (γ ∙ p) m Θ →
    UsageTelescope sig (γ +ᶜ p ·ᶜ δ) m (Θ.subst (Subst.snoc (fun y => Var.eta y) u))

/-- The judgments of usage are stable under the substitution of an abstraction for the variable
that extends the scope, which gives each other variable itself.
RFC: `\mathsf{subst}_{▶}.t`
RFC: `\mathsf{subst}_{▶}.\bar t`
RFC: `\mathsf{subst}_{▶}.\bar a`
RFC: `\mathsf{subst}_{▶}.\Theta`

ADE: [`sgSubstₘ-lemma₂`][ADE], in `Graded/Substitution/Properties.agda`. -/
theorem usageStableUnderSubstitution : UsageStableUnderSubstitution where
  usage hu ht := by
    have h := usageStableUnderSimultaneousSubstitution.usage ht (Mode.Bounds.snoc _ _ _)
      (Subst.Uses.snoc hu)
    rwa [GradeVector.subst_snoc] at h
  usageArgs hu hts := by
    have h := usageStableUnderSimultaneousSubstitution.usageArgs hts (Mode.Bounds.snoc _ _ _)
      (Subst.Uses.snoc hu)
    rwa [GradeVector.subst_snoc] at h
  usageInstanceArgs hu has := by
    have h := usageStableUnderSimultaneousSubstitution.usageInstanceArgs has
      (Mode.Bounds.snoc _ _ _) (Subst.Uses.snoc hu)
    rwa [GradeVector.subst_snoc] at h
  usageTelescope hu hΘ := by
    have h := usageStableUnderSimultaneousSubstitution.usageTelescope hΘ (Mode.Bounds.snoc _ _ _)
      (Subst.Uses.snoc hu)
    rwa [GradeVector.subst_snoc] at h

end Sic.Core
