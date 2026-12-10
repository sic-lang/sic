module

public import Sic.Core.Coinduction
import Sic.Core.Substitution.Composition
import Sic.Core.Substitution.Levels
import Sic.Core.Substitution.Rules

/-!
# Substitutions of the Notations of the Coinduction

This module states the laws of the telescope and the result of a destructor at the observations of
each of the two terms of the rule `(coind)` of annex 15 of RFC 36: they commute with the
substitutions and the instantiation of the levels, and those at the second term are those at the
first, renamed by the exchange of the two terms.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {k : Nat}

/-- The renaming that exchanges the two last variables `x₁` and `x₂` of the scope `Γ, x₁, x₂`. -/
def Ren.swap {Γ : Scope} : Ren (.var :: .var :: Γ) (.var :: .var :: Γ) := fun x =>
  match x with
  | .zero => .succ .zero
  | .succ y =>
    match y with
    | .zero => .zero
    | .succ z => .succ (.succ z)

namespace Destructors.Pos

variable {k' : Nat} {Δ : Scope} {d : Name} {p q ς : Grade} {ps' : List Parameter} {ns : List Name}
  {ds : Destructors k' Δ ns} {Ξ : Scope} {Θ : Telescope k' Ξ ps'}
  {B : Term k' (Ξ.extend ps'.length)} {ψ : ResultOwnership Grade ps'.length}

/-! ## Substitutions -/

theorem coindTelescope_subst {Γ Γ' : Scope} (hd : Destructors.Pos d p q ς ds Ξ Θ B ψ)
    (L : Fin k' → Level k) (D : Name) (qs : List Quality) (ls : List (Level k)) (ps : List Grade)
    (as : InstanceArgs k Γ Δ) (x : Var (Γ.extend 2) .var) (θ : Subst k Γ' Γ)
    (x' : Var (Γ'.extend 2) .var)
    (hx : (Term.var₀ x).subst (Subst.liftN 2 θ) = Term.var₀ x') :
    (hd.coindTelescope L D qs ls ps as x).subst (Subst.liftN 2 θ) =
      hd.coindTelescope L D qs ls ps (as.subst θ) x' := by
  rw [coindTelescope, coindTelescope, Telescope.subst_subst_of (hd.obsSubstOf_subst _ _ _ _ _ _ _),
    InstanceArgs.subst_liftN_rename_weakenN, hx]

theorem coindResult_subst {Γ Γ' : Scope} (hd : Destructors.Pos d p q ς ds Ξ Θ B ψ)
    (L : Fin k' → Level k) (D : Name) (qs : List Quality) (ls : List (Level k)) (ps : List Grade)
    (as : InstanceArgs k Γ Δ) (x : Var (Γ.extend 2) .var) (θ : Subst k Γ' Γ)
    (x' : Var (Γ'.extend 2) .var)
    (hx : (Term.var₀ x).subst (Subst.liftN 2 θ) = Term.var₀ x') :
    (hd.coindResult L D qs ls ps as x).subst (Subst.liftN ps'.length (Subst.liftN 2 θ)) =
      hd.coindResult L D qs ls ps (as.subst θ) x' := by
  rw [coindResult, coindResult,
    Term.subst_subst_of (Subst.liftN_subst_of _ (hd.obsSubstOf_subst _ _ _ _ _ _ _)),
    InstanceArgs.subst_liftN_rename_weakenN, hx]

/-! ## Instantiation of the Levels -/

theorem coindTelescope_substLevels {k'' : Nat} {Γ : Scope}
    (hd : Destructors.Pos d p q ς ds Ξ Θ B ψ) (L : Fin k' → Level k) (D : Name)
    (qs : List Quality) (ls : List (Level k)) (ps : List Grade) (as : InstanceArgs k Γ Δ)
    (x : Var (Γ.extend 2) .var) (L' : Fin k → Level k'') :
    (hd.coindTelescope L D qs ls ps as x).substLevels L' =
      hd.coindTelescope (fun i => (L i).subst L') D qs (ls.map (Level.subst L')) ps
        (as.substLevels L') x := by
  rw [coindTelescope, coindTelescope,
    Telescope.substLevels_subst_of (hd.obsSubstOf_substLevels _ _ _ _ _ _ _),
    Telescope.substLevels_substLevels, InstanceArgs.substLevels_rename]
  rfl

theorem coindResult_substLevels {k'' : Nat} {Γ : Scope}
    (hd : Destructors.Pos d p q ς ds Ξ Θ B ψ) (L : Fin k' → Level k) (D : Name)
    (qs : List Quality) (ls : List (Level k)) (ps : List Grade) (as : InstanceArgs k Γ Δ)
    (x : Var (Γ.extend 2) .var) (L' : Fin k → Level k'') :
    (hd.coindResult L D qs ls ps as x).substLevels L' =
      hd.coindResult (fun i => (L i).subst L') D qs (ls.map (Level.subst L')) ps
        (as.substLevels L') x := by
  rw [coindResult, coindResult,
    Term.substLevels_subst_of
      (Subst.liftN_substLevels_of _ (hd.obsSubstOf_substLevels _ _ _ _ _ _ _)),
    Term.substLevels_substLevels, InstanceArgs.substLevels_rename]
  rfl

/-! ## The Two Terms -/

/-- The telescope at the second term is the telescope at the first, the two terms exchanged. -/
theorem coindTelescope_swap {Γ : Scope} (hd : Destructors.Pos d p q ς ds Ξ Θ B ψ)
    (L : Fin k' → Level k) (D : Name) (qs : List Quality) (ls : List (Level k)) (ps : List Grade)
    (as : InstanceArgs k Γ Δ) :
    (hd.coindTelescope L D qs ls ps as (.succ .zero)).rename Ren.swap =
      hd.coindTelescope L D qs ls ps as .zero := by
  have e := InstanceArgs.rename_rename_of (α₁ := (Ren.swap : Ren (Γ.extend 2) (Γ.extend 2)))
    (α₂ := Ren.weakenN 2) (α₃ := Ren.weakenN 2) (fun _ => rfl) as
  refine (Telescope.rename_subst_of (fun x => hd.obsSubstOf_rename Ren.swap D qs ls ps _ _ x)
    (Θ.substLevels L)).trans ?_
  erw [e]
  rfl

/-- The result at the second term is the result at the first, the two terms exchanged. -/
theorem coindResult_swap {Γ : Scope} (hd : Destructors.Pos d p q ς ds Ξ Θ B ψ)
    (L : Fin k' → Level k) (D : Name) (qs : List Quality) (ls : List (Level k)) (ps : List Grade)
    (as : InstanceArgs k Γ Δ) :
    (hd.coindResult L D qs ls ps as (.succ .zero)).rename (Ren.liftN ps'.length Ren.swap) =
      hd.coindResult L D qs ls ps as .zero := by
  have e := InstanceArgs.rename_rename_of (α₁ := (Ren.swap : Ren (Γ.extend 2) (Γ.extend 2)))
    (α₂ := Ren.weakenN 2) (α₃ := Ren.weakenN 2) (fun _ => rfl) as
  refine (Term.rename_subst_of (Subst.liftN_rename_after_of _
    (fun x => hd.obsSubstOf_rename Ren.swap D qs ls ps _ _ x)) (B.substLevels L)).trans ?_
  erw [e]
  rfl

end Destructors.Pos

end Sic.Core
