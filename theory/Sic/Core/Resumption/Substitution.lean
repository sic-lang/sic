module

public import Sic.Core.Resumption
import Sic.Core.Resumption.Positions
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

/-! ## Type of the Resumption

The type of a resumption commutes with the substitutions, since the types of the positions do. -/

mutual

theorem Term.targetIn_subst {κ : Universe k} {χ : Grade} : {Γ Δ : Scope} → (θ : Subst k Γ Δ) →
    (Ss : States k Δ) → {ν : Nest Position} → {T : Term k Δ} → T.InstancesAt ν.source →
      (T.targetIn names κ r χ Ss ν).subst θ = (T.subst θ).targetIn names κ r χ (Ss.subst θ) ν
  | _, _, _, _, .plain, _, _ | _, _, _, _, .direct (.corec _), _, _ => by simp only [Term.targetIn]
  | _, _, θ, Ss, .direct (.next decl νs), .inst E qs ls ps as, hT => by
    simp only [Term.targetIn, Term.subst]
    split
    · rw [Term.positions_subst, Term.subst, InstanceArgs.targetIn_subst θ Ss hT]
      simp only [Telescope.subst, Term.subst]
      rw [InstanceArgs.positionsIn_subst names κ r θ Ss hT]
    · rw [Term.subst]
  | _, _, θ, Ss, .inst νs, .inst E qs ls ps as, hT => by
    simp only [Term.targetIn, Term.subst]
    rw [InstanceArgs.targetIn_subst θ Ss hT]
  | _, _, _, _, .direct (.next _ _), .var .., hT | _, _, _, _, .direct (.next _ _), .sort .., hT
  | _, _, _, _, .direct (.next _ _), .const .., hT
  | _, _, _, _, .direct (.next _ _), .ctor .., hT
  | _, _, _, _, .direct (.next _ _), .recursor .., hT
  | _, _, _, _, .direct (.next _ _), .obs .., hT
  | _, _, _, _, .direct (.next _ _), .corec .., hT
  | _, _, _, _, .direct (.next _ _), .equality .., hT
  | _, _, _, _, .direct (.next _ _), .refl .., hT
  | _, _, _, _, .direct (.next _ _), .transp .., hT
  | _, _, _, _, .direct (.next _ _), .propExt .., hT
  | _, _, _, _, .direct (.next _ _), .coind .., hT | _, _, _, _, .inst _, .var .., hT
  | _, _, _, _, .inst _, .sort .., hT | _, _, _, _, .inst _, .const .., hT
  | _, _, _, _, .inst _, .ctor .., hT | _, _, _, _, .inst _, .recursor .., hT
  | _, _, _, _, .inst _, .obs .., hT | _, _, _, _, .inst _, .corec .., hT
  | _, _, _, _, .inst _, .equality .., hT | _, _, _, _, .inst _, .refl .., hT
  | _, _, _, _, .inst _, .transp .., hT | _, _, _, _, .inst _, .propExt .., hT
  | _, _, _, _, .inst _, .coind .., hT => absurd hT id
termination_by structural _ _ _ _ _ T => T

theorem InstanceArgs.targetIn_subst {κ : Universe k} : {Γ Δ Ξ : Scope} → (θ : Subst k Γ Δ) →
    (Ss : States k Δ) → {νs : List (Nest Position)} → {as : InstanceArgs k Δ Ξ} →
      as.InstancesAt (Nest.sources νs) →
      (as.targetIn names κ r Ss νs).subst θ = (as.subst θ).targetIn names κ r (Ss.subst θ) νs
  | _, _, _, _, _, [], _, _ => by simp only [InstanceArgs.targetIn]
  | _, _, _, _, _, _ :: _, .nil, _ => by simp only [InstanceArgs.targetIn, InstanceArgs.subst]
  | _, _, _, θ, Ss, ν :: νs, .snoc as B, h => by
    simp only [InstanceArgs.targetIn, InstanceArgs.subst]
    rw [InstanceArgs.targetIn_subst θ Ss h.2, Term.targetIn_subst _ _ h.1,
      States.subst_liftN_rename_weakenN]
termination_by structural _ _ _ _ _ _ as => as

end

mutual

theorem Term.targetIn_substLevels {k' : Nat} (L : Fin k → Level k') {κ : Universe k} {χ : Grade} :
    {Γ : Scope} → (Ss : States k Γ) → (ν : Nest Position) → (T : Term k Γ) →
      (T.targetIn names κ r χ Ss ν).substLevels L =
        (T.substLevels L).targetIn names (κ.substLevels L) r χ (Ss.substLevels L) ν
  | _, _, .plain, _ | _, _, .direct (.corec _), _ => by simp only [Term.targetIn]
  | _, Ss, .direct (.next decl νs), .inst E qs ls ps as => by
    simp only [Term.targetIn, Term.substLevels]
    split
    · rename_i hI
      rw [dite_eq_left (hI.substLevels L), Term.positions_substLevels, Term.substLevels,
        InstanceArgs.targetIn_substLevels L Ss νs as, hI.sort_substLevels]
      simp only [Telescope.substLevels, Term.substLevels, List.map]
      rw [InstanceArgs.positionsIn_substLevels, hI.sort_substLevels]
    · rename_i hI
      rw [dite_eq_right fun h => hI { h with levels := (List.length_map _).symm.trans h.levels },
        Term.substLevels]
  | _, Ss, .inst νs, .inst E qs ls ps as => by
    simp only [Term.targetIn, Term.substLevels]
    rw [InstanceArgs.targetIn_substLevels L Ss νs as]
  | _, _, .direct (.next _ _), .var .. | _, _, .direct (.next _ _), .sort ..
  | _, _, .direct (.next _ _), .const .. | _, _, .direct (.next _ _), .ctor ..
  | _, _, .direct (.next _ _), .recursor .. | _, _, .direct (.next _ _), .obs ..
  | _, _, .direct (.next _ _), .corec .. | _, _, .direct (.next _ _), .equality ..
  | _, _, .direct (.next _ _), .refl .. | _, _, .direct (.next _ _), .transp ..
  | _, _, .direct (.next _ _), .propExt .. | _, _, .direct (.next _ _), .coind ..
  | _, _, .inst _, .var .. | _, _, .inst _, .sort .. | _, _, .inst _, .const ..
  | _, _, .inst _, .ctor .. | _, _, .inst _, .recursor .. | _, _, .inst _, .obs ..
  | _, _, .inst _, .corec .. | _, _, .inst _, .equality .. | _, _, .inst _, .refl ..
  | _, _, .inst _, .transp .. | _, _, .inst _, .propExt .. | _, _, .inst _, .coind .. => by
    simp only [Term.targetIn, Term.substLevels]
termination_by structural _ _ _ T => T

theorem InstanceArgs.targetIn_substLevels {k' : Nat} (L : Fin k → Level k') {κ : Universe k} :
    {Γ Δ : Scope} → (Ss : States k Γ) → (νs : List (Nest Position)) → (as : InstanceArgs k Γ Δ) →
      (as.targetIn names κ r Ss νs).substLevels L =
        (as.substLevels L).targetIn names (κ.substLevels L) r (Ss.substLevels L) νs
  | _, _, _, [], _ => by simp only [InstanceArgs.targetIn]
  | _, _, _, _ :: _, .nil => by simp only [InstanceArgs.targetIn, InstanceArgs.substLevels]
  | _, _, Ss, ν :: νs, .snoc as B => by
    simp only [InstanceArgs.targetIn, InstanceArgs.substLevels]
    rw [InstanceArgs.targetIn_substLevels L Ss νs as, Term.targetIn_substLevels L _ ν B,
      States.substLevels_rename]
termination_by structural _ _ _ _ as => as

end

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

end TypeDeclaration.AsMany

/-! ## Resumption -/

mutual

/-- The resumption commutes with the substitutions of the variables. -/
theorem Term.Resumed.subst {ls : List (Level k)} {κ : Universe k} {Δ : Scope} {χ : Grade}
    {Ss : States k Δ} {gs : DestructorBranches k Δ} {ν : Nest Position} {T t w : Term k Δ} :
    Term.Resumed sig names r qs ls ps κ χ Ss gs ν T t w →
    ∀ {Γ : Scope} (θ : Subst k Γ Δ),
      Term.Resumed sig names r qs ls ps κ χ (Ss.subst θ) (gs.subst θ) ν (T.subst θ) (t.subst θ)
        (w.subst θ)
  | .plain, _, _ => .plain
  | .block hT, Γ, θ => by
    rw [Term.observed_subst θ names _ r qs ls ps (fun _ => hT)]
    exact .block (hT.subst θ)
  | .next (decl := decl) (as := as) hI has, Γ, θ => by
    rw [Term.position_subst]
    simp only [Telescope.subst, Args.subst, Term.subst]
    rw [InstanceArgs.positionsIn_subst names κ r θ Ss has, InstanceArgs.targetIn_subst θ Ss has]
    exact .next hI (InstanceArgs.instancesAt_subst θ has)
  | .codata (decl := decl) (as := as) (gs' := gs') h hI has hdir hpos hind hnest hgl hgs hgo hgt,
      Γ, θ => by
    simp only [Term.subst, Terms.subst]
    rw [hI.mapStates_subst, InstanceArgs.positionsIn_subst names κ r θ Ss has,
      InstanceArgs.targetIn_subst θ Ss has]
    refine .codata h hI (InstanceArgs.instancesAt_subst θ has) hdir hpos hind hnest
      ((DestructorBranches.length_subst θ gs').trans hgl) (fun c => ?_) (fun c g hT hg => ?_)
      (fun c g hT hg => ?_)
    · obtain ⟨g, hg⟩ := hgs c
      exact ⟨_, DestructorBranches.get_subst θ hg⟩
    · obtain ⟨g₀, hg₀, rfl⟩ := DestructorBranches.get_subst_inv θ hg
      rw [hgo c g₀ hT hg₀]
      exact Term.subst_liftN_rename_weakenN _ _ _
    · obtain ⟨g₀, hg₀, rfl⟩ := DestructorBranches.get_subst_inv θ hg
      have ih' := Term.Resumed.subst (hgt c g₀ hT hg₀) (Subst.liftN c.ps₁.length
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
    have ht := InstanceArgs.targetIn_subst (names := names) (r := r) (κ := κ) θ Ss has
    refine .data h hI (InstanceArgs.instancesAt_subst θ has) hpos
      ((Motives.length_subst θ Cs).trans hCl) (fun j T' hj => ?_)
      ((Branches.length_subst θ us).trans hul) (fun c => ?_)
      (fun c ws hw => ?_)
    · rw [Motives.get_subst θ (hC j T' hj)]
      exact congrArg (fun C => (some ⟨decl.varyingParams.length, C⟩ :
          Option (Σ n, Term k ((Γ.extend n).extend 1))))
        ((Term.subst_lift_rename_weaken (Subst.liftN _ θ) _).trans
          (by rw [Term.subst, InstanceArgs.boundVarying_subst, ht]; rfl))
    · obtain ⟨hg, ws, hw⟩ := hus c
      refine ⟨(Branches.grades_subst θ us c.i).trans hg,
        ws.subst (Subst.liftN _ (Subst.liftN _ (Subst.liftN _ θ))),
        (Branches.get_subst θ hw).trans ?_⟩
      simp only [Term.subst, InstanceArgs.subst_liftN_rename_weakenN,
        InstanceArgs.boundVarying_subst, ht]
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
theorem Terms.Resumed.subst {ls : List (Level k)} {κ : Universe k} {nv : Nat} {μ : Nest Position}
    {Δ : Scope}
    {Ss : States k Δ} {gs : DestructorBranches k Δ} {ns : List (Nest Name)}
    {νs : List (Nest Position)} {As ts ys ws : Terms k Δ} :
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
    {ν : Nest Position} {T t w : Term k Γ} :
    Term.Resumed sig names r qs ls ps κ χ Ss gs ν T t w →
    Term.Resumed sig names r qs (ls.map (Level.subst L)) ps (κ.substLevels L) χ
      (Ss.substLevels L) (gs.substLevels L) ν (T.substLevels L) (t.substLevels L)
        (w.substLevels L)
  | .plain => .plain
  | .block hT => by
    rw [Term.observed_substLevels]
    exact .block (hT.substLevels L)
  | .next hI has => by
    rw [Term.position_substLevels]
    simp only [Telescope.substLevels, Args.substLevels, Term.substLevels, List.map]
    rw [InstanceArgs.positionsIn_substLevels, InstanceArgs.targetIn_substLevels,
      hI.sort_substLevels]
    exact .next (hI.substLevels L) (InstanceArgs.instancesAt_substLevels L has)
  | .codata (as := as) (gs' := gs') h hI has hdir hpos hind hnest hgl hgs hgo hgt => by
    simp only [Term.substLevels, Terms.substLevels]
    rw [hI.mapStates_substLevels, InstanceArgs.positionsIn_substLevels,
      InstanceArgs.targetIn_substLevels]
    refine .codata h (hI.substLevels L) (InstanceArgs.instancesAt_substLevels L has) hdir hpos hind
      hnest
      ((DestructorBranches.length_substLevels L gs').trans hgl) (fun c => ?_)
      (fun c g hT hg => ?_) (fun c g hT hg => ?_)
    · obtain ⟨g, hg⟩ := hgs c
      exact ⟨_, DestructorBranches.get_substLevels_of L hg⟩
    · obtain ⟨g₀, hg₀, rfl⟩ := DestructorBranches.get_substLevels L hg
      rw [hgo c g₀ hT hg₀]
      exact Term.substLevels_rename _ _ _
    · obtain ⟨g₀, hg₀, rfl⟩ := DestructorBranches.get_substLevels L hg
      have ih' := Term.Resumed.substLevels L (hgt c g₀ hT hg₀)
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
          (by rw [Term.substLevels, InstanceArgs.boundVarying_substLevels,
            InstanceArgs.targetIn_substLevels]; rfl))
    · obtain ⟨hg, ws, hw⟩ := hus c
      refine ⟨(Branches.grades_substLevels L us c.i).trans hg, ws.substLevels L,
        (Branches.get_substLevels_of L hw).trans ?_⟩
      simp only [Term.substLevels, InstanceArgs.substLevels_rename,
        InstanceArgs.boundVarying_substLevels, InstanceArgs.targetIn_substLevels]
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
    {κ : Universe k} {nv : Nat} {μ : Nest Position} {Γ : Scope} {Ss : States k Γ}
    {gs : DestructorBranches k Γ}
    {ns : List (Nest Name)} {νs : List (Nest Position)} {As ts ys ws : Terms k Γ} :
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
