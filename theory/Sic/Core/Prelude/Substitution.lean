module

public import Sic.Core.Prelude
public import Sic.Core.Substitution.Composition
import Sic.Core.Substitution.Levels
import Sic.Core.Substitution.Nesting

/-!
# Substitutions of the Notations of the Corecursors

This module states the laws of the context and of the type of the branch of a case of a corecursor:
they commute with the substitutions and the instantiation of the levels.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {k : Nat}

namespace TypeDeclaration.AsMany

variable {k' : Nat} {decl : TypeDeclaration} {qs : List Quality} {ls : List (Level k)}
  {ps : List Grade} {Γ Δ : Scope}

theorem corecObservations_substLevels (hI : decl.AsMany qs ls ps) (ls' : Fin k → Level k')
    (c : decl.CodataCase hI.inst) (r : Grade) (as : InstanceArgs k Γ decl.scope)
    (Ss : States k Γ) (gs : DestructorBranches k Γ) (ps'' : List Parameter) {a : Scope.Entry}
    (x : Var c.Ξ a) :
    (hI.corecObservations c r as Ss gs ps'' x).substLevels ls' =
      (hI.substLevels ls').corecObservations c r (as.substLevels ls') (Ss.substLevels ls')
        (gs.substLevels ls') ps'' x := by
  simp only [corecObservations]
  rw [c.hd.obsSubstOf_substLevels, Term.corecAt_substLevels, InstanceArgs.substLevels_rename,
    States.substLevels_rename, DestructorBranches.substLevels_rename,
    InstanceArgs.boundVarying_substLevels]

theorem corecContext_substLevels (hI : decl.AsMany qs ls ps) (ls' : Fin k → Level k')
    (ctx : Context k Γ) (c : decl.CodataCase hI.inst) (r : Grade)
    (as : InstanceArgs k Γ decl.scope) (Ss : States k Γ) (gs : DestructorBranches k Γ)
    {ps'' : List Parameter} (S' : Telescope k (Γ.extend decl.varyingParams.length) ps'') :
    (hI.corecContext ctx c r as Ss gs S').substLevels ls' =
      (hI.substLevels ls').corecContext (ctx.substLevels ls') c r (as.substLevels ls')
        (Ss.substLevels ls') (gs.substLevels ls') (S'.substLevels ls') := by
  rw [corecContext, corecContext, Context.substLevels_append, Context.substLevels_append,
    Context.substLevels_append_varyingTelescope,
    Telescope.substLevels_subst_of (hI.corecObservations_substLevels ls' c r as Ss gs ps''),
    Telescope.substLevels_substLevels_getFin]

theorem corecType_substLevels (hI : decl.AsMany qs ls ps) (ls' : Fin k → Level k')
    (c : decl.CodataCase hI.inst) (r : Grade) (as : InstanceArgs k Γ decl.scope)
    (Ss : States k Γ) (gs : DestructorBranches k Γ) (ps'' : List Parameter) :
    (hI.corecType c r as Ss gs ps'').substLevels ls' =
      (hI.substLevels ls').corecType c r (as.substLevels ls') (Ss.substLevels ls')
        (gs.substLevels ls') ps'' := by
  rw [corecType, corecType, Term.branchResult_substLevels, hI.sort_substLevels,
    Term.substLevels_subst_of
      (Subst.liftN_substLevels_of _ (hI.corecObservations_substLevels ls' c r as Ss gs ps'')),
    Term.substLevels_substLevels_getFin]
  simp only [States.substLevels_rename]

theorem corecObservations_subst (hI : decl.AsMany qs ls ps) (θ : Subst k Γ Δ)
    (c : decl.CodataCase hI.inst) (r : Grade) (as : InstanceArgs k Δ decl.scope)
    (Ss : States k Δ) (gs : DestructorBranches k Δ) (ps'' : List Parameter) {a : Scope.Entry}
    (x : Var c.Ξ a) :
    (hI.corecObservations c r as Ss gs ps'' x).subst
        (Subst.liftN a.params.length
          (Subst.liftN ps''.length (Subst.liftN decl.varyingParams.length θ))) =
      hI.corecObservations c r (as.subst θ) (Ss.subst θ) (gs.subst θ) ps'' x := by
  simp only [corecObservations]
  rw [c.hd.obsSubstOf_corecAt_subst, States.subst_liftN_rename_weakenN,
    DestructorBranches.subst_liftN_rename_weakenN, InstanceArgs.boundVarying_subst]

theorem corecType_subst (hI : decl.AsMany qs ls ps) (θ : Subst k Γ Δ)
    (c : decl.CodataCase hI.inst) (r : Grade) (as : InstanceArgs k Δ decl.scope)
    (Ss : States k Δ) (gs : DestructorBranches k Δ) (ps'' : List Parameter) :
    (hI.corecType c r as Ss gs ps'').subst
        (Subst.liftN _ (Subst.liftN ps''.length (Subst.liftN decl.varyingParams.length θ))) =
      hI.corecType c r (as.subst θ) (Ss.subst θ) (gs.subst θ) ps'' := by
  rw [corecType, corecType, Term.branchResult_subst, States.subst_liftN_rename_weakenN,
    States.subst_liftN_rename_weakenN, States.subst_liftN_rename_weakenN,
    Term.subst_subst_of (Subst.liftN_subst_of _ (hI.corecObservations_subst θ c r as Ss gs ps''))]
  exact Term.instancesAt_subst _
    (Term.instancesAt_substLevels _ (Term.instancesAt_blockNest _ _))

end TypeDeclaration.AsMany

end Sic.Core
