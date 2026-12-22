module

public import Sic.Core.Resumption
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

/-! ## Map of a Codata Type -/

namespace TypeDeclaration.AsMany

variable {decl : TypeDeclaration} {qs' : List Quality} {ls : List (Level k)} {ps' : List Grade}
  (hI : decl.AsMany qs' ls ps')

theorem mapStates_subst {Γ Δ : Scope} (θ : Subst k Γ Δ) (as : InstanceArgs k Δ decl.scope) :
    (Ds : List Name) → (hI.mapStates as Ds).subst θ = hI.mapStates (as.subst θ) Ds
  | [] => rfl
  | D :: Ds => by
    simp only [mapStates, States.subst, Telescope.subst, mapStates_subst θ as Ds]
    rw [hI.typeAt_subst θ D as]

theorem mapStates_substLevels {k' : Nat} (L : Fin k → Level k') {Γ : Scope}
    (as : InstanceArgs k Γ decl.scope) : (Ds : List Name) →
      (hI.mapStates as Ds).substLevels L = (hI.substLevels L).mapStates (as.substLevels L) Ds
  | [] => rfl
  | D :: Ds => by
    simp only [mapStates, States.substLevels, Telescope.substLevels, List.map,
      mapStates_substLevels L as Ds]
    rw [hI.typeAt_substLevels L D as, hI.sort_substLevels]

theorem mapArgs_subst {Γ Δ : Scope} (θ : Subst k Γ Δ) (as : InstanceArgs k Δ decl.scope) :
    (hI.mapArgs as).subst (Subst.liftN 1 (Subst.liftN decl.varyingParams.length θ)) =
      hI.mapArgs (as.subst θ) := by
  rw [mapArgs, InstanceArgs.subst_liftN_rename_weakenN, InstanceArgs.boundVarying_subst]

theorem mapObservation_subst {Γ Δ : Scope} (θ : Subst k Γ Δ) (c : decl.CodataCase hI.inst)
    (as : InstanceArgs k Δ decl.scope) :
    (hI.mapObservation c as).subst (Subst.liftN c.ps₁.length
        (Subst.liftN 1 (Subst.liftN decl.varyingParams.length θ))) =
      hI.mapObservation c (as.subst θ) := by
  rw [mapObservation, Term.observation_subst, hI.mapArgs_subst]
  rfl

theorem mapResult_subst {Γ Δ : Scope} (θ : Subst k Γ Δ) (c : decl.CodataCase hI.inst)
    (as : InstanceArgs k Δ decl.scope) :
    (hI.mapResult c as).subst (Subst.liftN c.ps₁.length
        (Subst.liftN 1 (Subst.liftN decl.varyingParams.length θ))) =
      hI.mapResult c (as.subst θ) := by
  rw [mapResult, Term.subst_subst_of (Subst.liftN_subst_of _ (c.hd.obsSubstOf_subst _ _ _ _ _ _ _)),
    hI.mapArgs_subst]
  rfl

theorem mapObservation_substLevels {k' : Nat} (L : Fin k → Level k') {Γ : Scope}
    (c : decl.CodataCase hI.inst) (as : InstanceArgs k Γ decl.scope) :
    (hI.mapObservation c as).substLevels L =
      (hI.substLevels L).mapObservation c (as.substLevels L) := by
  rw [mapObservation, Term.observation_substLevels, InstanceArgs.substLevels_rename,
    InstanceArgs.boundVarying_substLevels]
  rfl

theorem mapResult_substLevels {k' : Nat} (L : Fin k → Level k') {Γ : Scope}
    (c : decl.CodataCase hI.inst) (as : InstanceArgs k Γ decl.scope) :
    (hI.mapResult c as).substLevels L = (hI.substLevels L).mapResult c (as.substLevels L) := by
  rw [mapResult, Term.substLevels_subst_of (Subst.liftN_substLevels_of _
      (c.hd.obsSubstOf_substLevels L _ _ _ _ _ _)), Term.substLevels_substLevels_getFin,
    InstanceArgs.substLevels_rename, InstanceArgs.boundVarying_substLevels]
  rfl

/-- The result of a destructor at the state of a map is an instance at the positions that the
arguments of the map give it, when only the uniform parameters have positions. -/
theorem mapResult_instancesAt {Γ : Scope} (c : decl.CodataCase hI.inst)
    {as : InstanceArgs k Γ decl.scope} {νs : List (Nest Name)} (has : as.InstancesAt νs)
    (hu : ∀ (e : Scope.Entry) (x : Var decl.scope e), Nesting.ofArgs νs x ≠ .plain →
      x.level < decl.uniformScope.length) :
    (hI.mapResult c as).InstancesAt (c.B.nest (fun _ => none)
      (Nesting.liftN c.ps₁.length (c.hd.nesting (Nesting.ofArgs νs)))) := by
  rw [← Term.nest_substLevels _ hI.levelSubst]
  refine Term.instancesAt_nest_subst _ _ (Subst.liftN_instancesAt _ _
    (c.hd.instancesAt_obsSubst (InstanceArgs.instancesAt_toSubst νs _
      (InstanceArgs.instancesAt_rename _ ?_)))) _
  rw [InstanceArgs.boundVarying, ← InstanceArgs.uniform_rename]
  exact InstanceArgs.instancesAt_withVarying _ νs hu (InstanceArgs.instancesAt_rename _ has) _

theorem mapPosition_subst (names : List Name) (κ : Universe k) (r : Grade) {Γ Δ : Scope}
    (θ : Subst k Γ Δ) (Ss : States k Δ) (c : decl.CodataCase hI.inst)
    {as : InstanceArgs k Δ decl.scope} {νs : List (Nest Name)} (has : as.InstancesAt νs)
    (hu : ∀ (e : Scope.Entry) (x : Var decl.scope e), Nesting.ofArgs νs x ≠ .plain →
      x.level < decl.uniformScope.length) :
    (hI.mapPosition names κ r Ss νs c as).subst (Subst.liftN c.ps₁.length
        (Subst.liftN 1 (Subst.liftN decl.varyingParams.length θ))) =
      hI.mapPosition names κ r (Ss.subst θ) νs c (as.subst θ) := by
  rw [mapPosition, Term.position_subst]
  simp only [Telescope.subst, Args.subst]
  rw [Term.positionsIn_subst names κ r Grade.one _ _ (hI.mapResult_instancesAt c has hu),
    hI.mapResult_subst, hI.mapObservation_subst, InstanceArgs.positionsIn_subst names κ r θ Ss has,
    States.subst_liftN_rename_weakenN, States.subst_liftN_rename_weakenN,
    States.subst_liftN_rename_weakenN]

theorem mapPosition_substLevels {k' : Nat} (L : Fin k → Level k') (names : List Name)
    (κ : Universe k) (r : Grade) {Γ : Scope} (Ss : States k Γ) (νs : List (Nest Name))
    (c : decl.CodataCase hI.inst) (as : InstanceArgs k Γ decl.scope) :
    (hI.mapPosition names κ r Ss νs c as).substLevels L =
      (hI.substLevels L).mapPosition names (κ.substLevels L) r (Ss.substLevels L) νs c
        (as.substLevels L) := by
  rw [mapPosition, Term.position_substLevels]
  simp only [Telescope.substLevels, Args.substLevels, List.map]
  rw [Term.positionsIn_substLevels, hI.mapResult_substLevels, hI.mapObservation_substLevels,
    InstanceArgs.positionsIn_substLevels, States.substLevels_rename, States.substLevels_rename,
    States.substLevels_rename, hI.sort_substLevels]

end TypeDeclaration.AsMany

/-! ## Resumption -/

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
  | .codata (decl := decl) (as := as) (gs' := gs') h hI has hdir hpos hind hnest hgl hgs hgo hgr
      hgt,
      Γ, θ => by
    simp only [Term.subst, Terms.subst]
    rw [hI.mapStates_subst, InstanceArgs.positionsIn_subst names κ r θ Ss has]
    refine .codata h hI (InstanceArgs.instancesAt_subst θ has) hdir hpos hind hnest
      ((DestructorBranches.length_subst θ gs').trans hgl) (fun c => ?_) (fun c g hT hg => ?_)
      (fun c g hT hB hg => ?_) (fun c g hT hB hg => ?_)
    · obtain ⟨g, hg⟩ := hgs c
      exact ⟨_, DestructorBranches.get_subst θ hg⟩
    · obtain ⟨g₀, hg₀, rfl⟩ := DestructorBranches.get_subst_inv θ hg
      rw [hgo c g₀ hT hg₀]
      exact Term.subst_liftN_rename_weakenN _ _ _
    · obtain ⟨g₀, hg₀, rfl⟩ := DestructorBranches.get_subst_inv θ hg
      rw [hgr c g₀ hT hB hg₀, hI.mapPosition_subst names κ r θ Ss c has fun e x hx =>
        (hpos e x hx).1]
    · obtain ⟨g₀, hg₀, rfl⟩ := DestructorBranches.get_subst_inv θ hg
      have ih' := Term.Resumed.subst (hgt c g₀ hT hB hg₀) (Subst.liftN c.ps₁.length
        (Subst.liftN 1 (Subst.liftN decl.varyingParams.length θ)))
      rw [States.subst_liftN_rename_weakenN, States.subst_liftN_rename_weakenN,
        States.subst_liftN_rename_weakenN, DestructorBranches.subst_liftN_rename_weakenN,
        DestructorBranches.subst_liftN_rename_weakenN,
        DestructorBranches.subst_liftN_rename_weakenN, hI.mapResult_subst,
        hI.mapObservation_subst, InstanceArgs.positionsIn_subst names κ r θ Ss has] at ih'
      exact ih'
  | .data (decl := decl) (E := E) (qs' := qs') (ls' := ls') (ps' := ps') (as := as) (Cs := Cs)
      (us := us) h hI has hpos hCl hC hul hus hut, Γ, θ => by
    simp only [Term.subst]
    rw [InstanceArgs.positionsIn_subst names κ r θ Ss has]
    refine .data h hI (InstanceArgs.instancesAt_subst θ has) hpos
      ((Motives.length_subst θ Cs).trans hCl) (fun j T' hj => ?_)
      ((Branches.length_subst θ us).trans hul) (fun c => ?_)
      (fun c ws hw => ?_)
    · rw [Motives.get_subst θ (hC j T' hj)]
      exact congrArg (fun C => (some ⟨decl.varyingParams.length, C⟩ :
          Option (Σ n, Term k ((Γ.extend n).extend 1))))
        ((Term.subst_lift_rename_weaken (Subst.liftN _ θ) _).trans
          (by rw [Term.subst, InstanceArgs.boundVarying_subst]; rfl))
    · obtain ⟨hg, ws, hw⟩ := hus c
      refine ⟨(Branches.grades_subst θ us c.i).trans hg,
        ws.subst (Subst.liftN _ (Subst.liftN _ (Subst.liftN _ θ))),
        (Branches.get_subst θ hw).trans ?_⟩
      simp only [Term.subst, InstanceArgs.subst_liftN_rename_weakenN,
        InstanceArgs.boundVarying_subst]
    · obtain ⟨-, ws₀, hw₀⟩ := hus c
      obtain ⟨u₀, hu₀, hu⟩ := Branches.get_subst_inv θ hw
      cases Branches.get_inj hw₀ hu₀
      simp only [Term.subst, Term.ctor.injEq, true_and] at hu
      obtain ⟨-, rfl⟩ := hu
      have ih' := Terms.Resumed.subst (hut c ws₀ hw₀)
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
  | .codata (as := as) (gs' := gs') h hI has hdir hpos hind hnest hgl hgs hgo hgr hgt => by
    simp only [Term.substLevels, Terms.substLevels]
    rw [hI.mapStates_substLevels, InstanceArgs.positionsIn_substLevels]
    refine .codata h (hI.substLevels L) (InstanceArgs.instancesAt_substLevels L has) hdir hpos hind
      hnest
      ((DestructorBranches.length_substLevels L gs').trans hgl) (fun c => ?_)
      (fun c g hT hg => ?_) (fun c g hT hB hg => ?_) (fun c g hT hB hg => ?_)
    · obtain ⟨g, hg⟩ := hgs c
      exact ⟨_, DestructorBranches.get_substLevels_of L hg⟩
    · obtain ⟨g₀, hg₀, rfl⟩ := DestructorBranches.get_substLevels L hg
      rw [hgo c g₀ hT hg₀]
      exact Term.substLevels_rename _ _ _
    · obtain ⟨g₀, hg₀, rfl⟩ := DestructorBranches.get_substLevels L hg
      rw [hgr c g₀ hT hB hg₀, hI.mapPosition_substLevels]
    · obtain ⟨g₀, hg₀, rfl⟩ := DestructorBranches.get_substLevels L hg
      have ih' := Term.Resumed.substLevels L (hgt c g₀ hT hB hg₀)
      rw [States.substLevels_rename, States.substLevels_rename, States.substLevels_rename,
        DestructorBranches.substLevels_rename, DestructorBranches.substLevels_rename,
        DestructorBranches.substLevels_rename, hI.mapResult_substLevels,
        hI.mapObservation_substLevels, InstanceArgs.positionsIn_substLevels] at ih'
      exact ih'
  | .data (decl := decl) (E := E) (qs' := qs') (ls' := ls') (ps' := ps') (as := as) (Cs := Cs)
      (us := us) h hI has hpos hCl hC hul hus hut => by
    simp only [Term.substLevels]
    rw [InstanceArgs.positionsIn_substLevels, hI.sort_substLevels]
    refine .data h (hI.substLevels L) (InstanceArgs.instancesAt_substLevels L has)
      hpos ((Motives.length_substLevels L Cs).trans hCl) (fun j T' hj => ?_)
      ((Branches.length_substLevels L us).trans hul) (fun c => ?_)
      (fun c ws hw => ?_)
    · rw [Motives.get_substLevels_of L (hC j T' hj)]
      exact congrArg (fun C => (some ⟨decl.varyingParams.length, C⟩ :
          Option (Σ n, Term k' ((Γ.extend n).extend 1))))
        ((Term.substLevels_rename L Ren.weaken _).trans
          (by rw [Term.substLevels, InstanceArgs.boundVarying_substLevels]; rfl))
    · obtain ⟨hg, ws, hw⟩ := hus c
      refine ⟨(Branches.grades_substLevels L us c.i).trans hg, ws.substLevels L,
        (Branches.get_substLevels_of L hw).trans ?_⟩
      simp only [Term.substLevels, InstanceArgs.substLevels_rename,
        InstanceArgs.boundVarying_substLevels]
    · obtain ⟨-, ws₀, hw₀⟩ := hus c
      obtain ⟨u₀, hu₀, hu⟩ := Branches.get_substLevels L hw
      cases Branches.get_inj hw₀ hu₀
      simp only [Term.substLevels, Term.ctor.injEq, true_and] at hu
      obtain ⟨-, rfl⟩ := hu
      have ih' := Terms.Resumed.substLevels L (hut c ws₀ hw₀)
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
