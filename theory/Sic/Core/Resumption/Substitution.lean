module

public import Sic.Core.Resumption
import Sic.Core.Substitution.Composition
import Sic.Core.Substitution.Levels
import Sic.Core.Substitution.Nesting

/-!
# Resumption Under the Substitutions

This module states that the resumption commutes with the substitutions of the variables and of the
level variables: a substitution maps the states, the branches, the type and the term of a
resumption to those of another, at the same nesting.

ADE have no declared types, and no corecursor.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {k : Nat} {sig : Signature} {names : List Name} {r : Grade} {qs : List Quality}
  {ps : List Grade} {χ : Grade}

/-- The resumption commutes with the substitutions of the variables. -/
theorem Term.Resumed.subst {ls : List (Level k)} {κ : Universe k} {Δ : Scope}
    {Ss : States k Δ} {gs : DestructorBranches k Δ} {ν : Nest Name} {T t w : Term k Δ}
    (h : Term.Resumed sig names r qs ls ps κ χ Ss gs ν T t w) :
    ∀ {Γ : Scope} (θ : Subst k Γ Δ),
      Term.Resumed sig names r qs ls ps κ χ (Ss.subst θ) (gs.subst θ) ν (T.subst θ) (t.subst θ)
        (w.subst θ) := by
  induction h with
  | plain => exact fun θ => .plain
  | block hT =>
    intro Γ θ
    rw [Term.observed_subst θ names _ r qs ls ps (fun _ => hT)]
    exact .block (hT.subst θ)
  | @codata Δ Ss gs t decl T E qs' ls' ps' as νs gs' h hqp hl has hpos hgl hgo hgs _ ih =>
    intro Γ θ
    simp only [Term.subst, Terms.subst, States.subst, Telescope.subst]
    refine .codata h hqp hl (InstanceArgs.instancesAt_subst θ has) hpos
      ((DestructorBranches.length_subst θ gs').trans hgl)
      (fun i j T' d hi hn => DestructorBranches.get_subst θ (hgo i j T' d hi hn)) ?_ ?_
    · intro i j d hi
      obtain ⟨p, q, ς, ps₁, Ξ, Θ, B, ψ, hd, g, hg⟩ := hgs i j d hi
      exact ⟨p, q, ς, ps₁, Ξ, Θ, B, ψ, hd, _, DestructorBranches.get_subst θ hg⟩
    · intro i j d p q ς ps₁ Ξ Θ B ψ g hi hd hg
      obtain ⟨g₀, hg₀, rfl⟩ := DestructorBranches.get_subst_inv θ hg
      have ih' := ih i j d p q ς ps₁ Ξ Θ B ψ g₀ hi hd hg₀ (Subst.liftN ps₁.length θ)
      rw [States.subst_liftN_rename_weakenN, DestructorBranches.subst_liftN_rename_weakenN,
        Term.subst_subst_of (Subst.liftN_subst_of _ (hd.obsSubstOf_subst θ E qs' ls' ps' as t)),
        Term.observation_subst, InstanceArgs.positionsIn_subst names κ r χ θ Ss has] at ih'
      exact ih'

/-- The resumption commutes with the substitutions of the level variables. -/
theorem Term.Resumed.substLevels {k' : Nat} (L : Fin k → Level k') {ls : List (Level k)}
    {κ : Universe k} {Γ : Scope} {Ss : States k Γ} {gs : DestructorBranches k Γ} {ν : Nest Name}
    {T t w : Term k Γ} (h : Term.Resumed sig names r qs ls ps κ χ Ss gs ν T t w) :
    Term.Resumed sig names r qs (ls.map (Level.subst L)) ps (κ.substLevels L) χ
      (Ss.substLevels L) (gs.substLevels L) ν (T.substLevels L) (t.substLevels L)
        (w.substLevels L) := by
  induction h with
  | plain => exact .plain
  | block hT =>
    rw [Term.observed_substLevels]
    exact .block (hT.substLevels L)
  | @codata Γ Ss gs t decl T E qs' ls' ps' as νs gs' h hqp hl has hpos hgl hgo hgs _ ih =>
    simp only [Term.substLevels, Terms.substLevels, States.substLevels, Telescope.substLevels]
    refine .codata h hqp ((List.length_map _).trans hl)
      (InstanceArgs.instancesAt_substLevels L has) hpos
      ((DestructorBranches.length_substLevels L gs').trans hgl)
      (fun i j T' d hi hn => DestructorBranches.get_substLevels_of L (hgo i j T' d hi hn)) ?_ ?_
    · intro i j d hi
      obtain ⟨p, q, ς, ps₁, Ξ, Θ, B, ψ, hd, g, hg⟩ := hgs i j d hi
      exact ⟨p, q, ς, ps₁, Ξ, Θ, B, ψ, hd, _, DestructorBranches.get_substLevels_of L hg⟩
    · intro i j d p q ς ps₁ Ξ Θ B ψ g hi hd hg
      obtain ⟨g₀, hg₀, rfl⟩ := DestructorBranches.get_substLevels L hg
      have ih' := ih i j d p q ς ps₁ Ξ Θ B ψ g₀ hi hd hg₀
      rw [States.substLevels_rename, DestructorBranches.substLevels_rename,
        Term.substLevels_subst_of (Subst.liftN_substLevels_of _
          (hd.obsSubstOf_substLevels L E qs' ls' ps' as t)),
        Term.substLevels_substLevels_getFin, Term.observation_substLevels,
        InstanceArgs.positionsIn_substLevels] at ih'
      exact ih'

end Sic.Core
