module

public import Sic.Core.Resumption
import Sic.Core.Substitution.Composition
import Sic.Core.Substitution.Levels
import Sic.Core.Substitution.Nesting
import Sic.Core.Syntax.Terms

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

mutual

/-- The resumption commutes with the substitutions of the variables. -/
theorem Term.Resumed.subst {ls : List (Level k)} {κ : Universe k} {Δ : Scope} {χ : Grade}
    {Ss : States k Δ} {gs : DestructorBranches k Δ} {ν : Nest Name} {T t w : Term k Δ} :
    Term.Resumed sig names r qs ls ps κ χ Ss gs ν T t w →
    ∀ {Γ : Scope} (θ : Subst k Γ Δ),
      Term.Resumed sig names r qs ls ps κ χ (Ss.subst θ) (gs.subst θ) ν (T.subst θ) (t.subst θ)
        (w.subst θ)
  | .plain, _, _ => .plain
  | .block hT, Γ, θ => by
    rw [Term.observed_subst θ names _ r qs ls ps (fun _ => hT)]
    exact .block (hT.subst θ)
  | .codata (t := t) (E := E) (qs' := qs') (ls' := ls') (ps' := ps') (as := as) (gs' := gs') h
      hqp hl has hpos hgl hgo hgs hgt, Γ, θ => by
    simp only [Term.subst, Terms.subst, States.subst, Telescope.subst]
    refine .codata h hqp hl (InstanceArgs.instancesAt_subst θ has) hpos
      ((DestructorBranches.length_subst θ gs').trans hgl)
      (fun i j T' d hi hn => DestructorBranches.get_subst θ (hgo i j T' d hi hn)) ?_ ?_
    · intro i j d hi
      obtain ⟨p, q, ς, ps₁, Ξ, Θ, B, ψ, hd, g, hg⟩ := hgs i j d hi
      exact ⟨p, q, ς, ps₁, Ξ, Θ, B, ψ, hd, _, DestructorBranches.get_subst θ hg⟩
    · intro i j d p q ς ps₁ Ξ Θ B ψ g hi hd hg
      obtain ⟨g₀, hg₀, rfl⟩ := DestructorBranches.get_subst_inv θ hg
      have ih' := Term.Resumed.subst (hgt i j d p q ς ps₁ Ξ Θ B ψ g₀ hi hd hg₀)
        (Subst.liftN ps₁.length θ)
      rw [States.subst_liftN_rename_weakenN, DestructorBranches.subst_liftN_rename_weakenN,
        Term.subst_subst_of (Subst.liftN_subst_of _ (hd.obsSubstOf_subst θ E qs' ls' ps' as t)),
        Term.observation_subst, InstanceArgs.positionsIn_subst names κ r θ Ss has] at ih'
      exact ih'
  | .data (decl := decl) (E := E) (qs' := qs') (ls' := ls') (ps' := ps') (as := as) (Cs := Cs)
      (us := us) h hqp hl has hpos hCl hC hul hus hut, Γ, θ => by
    simp only [Term.subst]
    rw [InstanceArgs.positionsIn_subst names κ r θ Ss has]
    refine .data h hqp hl (InstanceArgs.instancesAt_subst θ has) hpos
      ((Motives.length_subst θ Cs).trans hCl) (fun j T' hj => ?_)
      ((Branches.length_subst θ us).trans hul) (fun i j T' con hi => ?_)
      (fun i j T' con ws hi hw => ?_)
    · rw [Motives.get_subst θ (hC j T' hj)]
      exact congrArg (fun C => (some ⟨decl.varyingParams.length, C⟩ :
          Option (Σ n, Term k ((Γ.extend n).extend 1))))
        ((Term.subst_lift_rename_weaken (Subst.liftN _ θ) _).trans
          (by rw [Term.subst, InstanceArgs.boundVarying_subst]; rfl))
    · obtain ⟨hg, ws, hw⟩ := hus i j T' con hi
      refine ⟨(Branches.grades_subst θ us i).trans hg,
        ws.subst (Subst.liftN _ (Subst.liftN _ (Subst.liftN _ θ))),
        (Branches.get_subst θ hw).trans ?_⟩
      simp only [Term.subst, InstanceArgs.subst_liftN_rename_weakenN,
        InstanceArgs.boundVarying_subst]
    · obtain ⟨-, ws₀, hw₀⟩ := hus i j T' con hi
      obtain ⟨u₀, hu₀, hu⟩ := Branches.get_subst_inv θ hw
      cases Branches.get_inj hw₀ hu₀
      simp only [Term.subst, Term.ctor.injEq, true_and] at hu
      obtain ⟨-, rfl⟩ := hu
      have ih' := Terms.Resumed.subst (hut i j T' con ws₀ hi hw₀)
        (Subst.liftN _ (Subst.liftN _ (Subst.liftN decl.varyingParams.length θ)))
      rw [States.subst_liftN_rename_weakenN, States.subst_liftN_rename_weakenN,
        States.subst_liftN_rename_weakenN, DestructorBranches.subst_liftN_rename_weakenN,
        DestructorBranches.subst_liftN_rename_weakenN,
        DestructorBranches.subst_liftN_rename_weakenN, Terms.subst_liftN_rename_weakenN,
        Telescope.typesAt_subst, Telescope.subst_liftN_rename_weakenN, Args.bound_subst,
        Constructor.fieldsAt_subst, InstanceArgs.boundVarying_subst,
        Terms.subst_liftN_rename_weakenN, ← Args.terms_subst, Args.bound_subst,
        ← Args.terms_subst, Args.bound_subst] at ih'
      exact ih'

/-- The terms that rebuild a constructor commute with the substitutions of the variables. -/
theorem Terms.Resumed.subst {ls : List (Level k)} {κ : Universe k} {nv : Nat} {μ : Nest Name}
    {Δ : Scope}
    {Ss : States k Δ} {gs : DestructorBranches k Δ} {ns νs : List (Nest Name)}
    {As ts ys ws : Terms k Δ} :
    Terms.Resumed sig names r qs ls ps κ nv μ Ss gs ns νs As ts ys ws →
    ∀ {Γ : Scope} (θ : Subst k Γ Δ),
      Terms.Resumed sig names r qs ls ps κ nv μ (Ss.subst θ) (gs.subst θ) ns νs (As.subst θ)
        (ts.subst θ) (ys.subst θ) (ws.subst θ)
  | .nil, _, _ => .nil
  | .plain h, _, θ => .plain (Terms.Resumed.subst h θ)
  | .positioned hν hw h, _, θ =>
    .positioned hν (Term.Resumed.subst hw θ) (Terms.Resumed.subst h θ)
  | .recursive hΔ h, _, θ => .recursive hΔ (Terms.Resumed.subst h θ)

end

mutual

/-- The resumption commutes with the substitutions of the level variables. -/
theorem Term.Resumed.substLevels {k' : Nat} (L : Fin k → Level k') {ls : List (Level k)}
    {κ : Universe k} {χ : Grade} {Γ : Scope} {Ss : States k Γ} {gs : DestructorBranches k Γ}
    {ν : Nest Name} {T t w : Term k Γ} :
    Term.Resumed sig names r qs ls ps κ χ Ss gs ν T t w →
    Term.Resumed sig names r qs (ls.map (Level.subst L)) ps (κ.substLevels L) χ
      (Ss.substLevels L) (gs.substLevels L) ν (T.substLevels L) (t.substLevels L)
        (w.substLevels L)
  | .plain => .plain
  | .block hT => by
    rw [Term.observed_substLevels]
    exact .block (hT.substLevels L)
  | .codata (t := t) (E := E) (qs' := qs') (ls' := ls') (ps' := ps') (as := as) (gs' := gs') h
      hqp hl has hpos hgl hgo hgs hgt => by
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
      have ih' := Term.Resumed.substLevels L (hgt i j d p q ς ps₁ Ξ Θ B ψ g₀ hi hd hg₀)
      rw [States.substLevels_rename, DestructorBranches.substLevels_rename,
        Term.substLevels_subst_of (Subst.liftN_substLevels_of _
          (hd.obsSubstOf_substLevels L E qs' ls' ps' as t)),
        Term.substLevels_substLevels_getFin, Term.observation_substLevels,
        InstanceArgs.positionsIn_substLevels] at ih'
      exact ih'
  | .data (decl := decl) (E := E) (qs' := qs') (ls' := ls') (ps' := ps') (as := as) (Cs := Cs)
      (us := us) h hqp hl has hpos hCl hC hul hus hut => by
    simp only [Term.substLevels]
    rw [InstanceArgs.positionsIn_substLevels, Universe.substLevels_substLevels_getFin]
    refine .data h hqp ((List.length_map _).trans hl) (InstanceArgs.instancesAt_substLevels L has)
      hpos ((Motives.length_substLevels L Cs).trans hCl) (fun j T' hj => ?_)
      ((Branches.length_substLevels L us).trans hul) (fun i j T' con hi => ?_)
      (fun i j T' con ws hi hw => ?_)
    · rw [Motives.get_substLevels_of L (hC j T' hj)]
      exact congrArg (fun C => (some ⟨decl.varyingParams.length, C⟩ :
          Option (Σ n, Term k' ((Γ.extend n).extend 1))))
        ((Term.substLevels_rename L Ren.weaken _).trans
          (by rw [Term.substLevels, InstanceArgs.boundVarying_substLevels]; rfl))
    · obtain ⟨hg, ws, hw⟩ := hus i j T' con hi
      refine ⟨(Branches.grades_substLevels L us i).trans hg, ws.substLevels L,
        (Branches.get_substLevels_of L hw).trans ?_⟩
      simp only [Term.substLevels, InstanceArgs.substLevels_rename,
        InstanceArgs.boundVarying_substLevels]
    · obtain ⟨-, ws₀, hw₀⟩ := hus i j T' con hi
      obtain ⟨u₀, hu₀, hu⟩ := Branches.get_substLevels L hw
      cases Branches.get_inj hw₀ hu₀
      simp only [Term.substLevels, Term.ctor.injEq, true_and] at hu
      obtain ⟨-, rfl⟩ := hu
      have ih' := Terms.Resumed.substLevels L (hut i j T' con ws₀ hi hw₀)
      rw [States.substLevels_rename, States.substLevels_rename, States.substLevels_rename,
        DestructorBranches.substLevels_rename, DestructorBranches.substLevels_rename,
        DestructorBranches.substLevels_rename, Terms.substLevels_rename,
        Telescope.typesAt_substLevels, Telescope.substLevels_rename, Args.bound_substLevels,
        Constructor.fieldsAt_substLevels, InstanceArgs.boundVarying_substLevels,
        Terms.substLevels_rename, ← Args.terms_substLevels, Args.bound_substLevels,
        ← Args.terms_substLevels, Args.bound_substLevels, ← Level.getFin_map_subst] at ih'
      exact ih'

/-- The terms that rebuild a constructor commute with the substitutions of the level variables. -/
theorem Terms.Resumed.substLevels {k' : Nat} (L : Fin k → Level k') {ls : List (Level k)}
    {κ : Universe k} {nv : Nat} {μ : Nest Name} {Γ : Scope} {Ss : States k Γ}
    {gs : DestructorBranches k Γ}
    {ns νs : List (Nest Name)} {As ts ys ws : Terms k Γ} :
    Terms.Resumed sig names r qs ls ps κ nv μ Ss gs ns νs As ts ys ws →
    Terms.Resumed sig names r qs (ls.map (Level.subst L)) ps (κ.substLevels L) nv μ
      (Ss.substLevels L)
      (gs.substLevels L) ns νs (As.substLevels L) (ts.substLevels L) (ys.substLevels L)
      (ws.substLevels L)
  | .nil => .nil
  | .plain h => .plain (Terms.Resumed.substLevels L h)
  | .positioned hν hw h =>
    .positioned hν (Term.Resumed.substLevels L hw) (Terms.Resumed.substLevels L h)
  | .recursive hΔ h => .recursive hΔ (Terms.Resumed.substLevels L h)

end

end Sic.Core
