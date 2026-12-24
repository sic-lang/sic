module

public import Sic.Core.Lifting.Substitution
public import Sic.Core.Results
import Sic.Core.Lifting.Observations
import Sic.Core.Substitution.Levels

/-!
# Motive of the Type Lifted in the Branches of Its Corecursor

This module states that the lifting of the branches of the corecursor of a lifting gives the type
lifted the motive that the declaration of the lifting gives it, at the instance: the declaration
lifts the results of the destructors at its own variables, and the branches of the corecursor are
recursive results at the arguments of the instance.

ADE have no declared types, no liftings and no corecursors.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {k : Nat} {v : Lifting.Variables}

theorem Lifting.BlockMotive.positions_subst (κ : Universe k) (r : Grade) {Γ' Γ Δ' Δ : Scope}
    (θ : Subst k Γ Δ) (θ' : Subst k Γ' Δ') (b : Lifting.BlockMotive k Δ' Δ) :
    (b.positions κ r).subst θ θ' = (b.subst θ θ').positions κ r :=
  Lifting.BlockMotive.mk_congr _ _ _ rfl rfl (Term.positions_subst _ κ r Grade.one .nil [] _)

/-- The arguments of the motive of a type in its lifting, at an instance: those of the instance
lifted, over new parameters that vary and a new term. -/
theorem TypeDeclaration.liftingBound_instantiate (decl : TypeDeclaration) (S : List Nat)
    {Γ Ξ : Scope} (as' : InstanceArgs k Γ (decl.uniformScope.lifted S))
    (bs' : Args k Γ (List.replicate (decl.varying + 1) ⟨.zero, .zero⟩))
    (β : Ren Ξ ((decl.uniformScope.lifted S).extend (decl.varying + 1))) (θ' : Subst k Γ Ξ)
    (hβ : ∀ {a} (z : Var ((decl.uniformScope.lifted S).extend (decl.varying + 1)) a),
      θ' (β z) = (as'.withVarying bs').toSubst z) :
    ((decl.liftingBound (k := k) S).rename
        (Ren.liftN 1 (Ren.liftN decl.varyingParams.length β))).subst
        (Subst.lift (Subst.liftN decl.varyingParams.length θ')) =
      (as'.rename (fun x => .succ (Ren.weakenN decl.varyingParams.length x))).withVarying
        (Args.snocVarying ((Args.bound decl.varyingParams).rename Ren.weaken) (.var₀ .zero)) := by
  refine (InstanceArgs.subst_rename_of (θ' := Subst.lift (Subst.liftN decl.varyingParams.length
    (as'.withVarying bs').toSubst)) (fun x => ?_) _).trans ?_
  · exact Subst.lift_rename_of (Subst.liftN_rename_of _ hβ) x
  refine (InstanceArgs.withVarying_subst _ (n := decl.varying + 1) _ _).trans ?_
  refine congr (congrArg _ ?_) ((Args.snocVarying_subst _ (n := decl.varying) _ _).trans
    (congr (congrArg _ ?_) ?_))
  · refine (InstanceArgs.subst_rename_of (θ' := fun x => ((as'.withVarying bs').toSubst x).rename
      (Ren.liftN _ fun x => .succ (Ren.weakenN decl.varyingParams.length x)))
      (fun x => ?_) _).trans ?_
    · refine (congrArg (Term.rename (Ren.liftN _ Ren.weaken))
        (Subst.liftN_weakenN decl.varyingParams.length (as'.withVarying bs').toSubst x)).trans ?_
      exact Term.rename_rename_of (Ren.liftN_comp_of _ fun _ => rfl) _
    · rw [← InstanceArgs.rename_subst_of (fun _ => rfl), ← InstanceArgs.uniform_subst,
        InstanceArgs.identity_subst_toSubst, InstanceArgs.uniform_withVarying]
  · exact (Args.subst_rename_comm_of (fun _ => rfl) _).trans
      (congrArg (Args.rename Ren.weaken) (Args.bound_subst decl.varyingParams _))
  · exact Term.var₀_zero_subst_lift _

/-- The motive of the type `D` in its lifting, at an instance: the lifting of `D` at the arguments
of the instance lifted, over new parameters that vary and a new term. -/
theorem TypeDeclaration.AsMany.liftingBlock_instantiate {decl : TypeDeclaration}
    {qs : List Quality} {ls : List (Level k)} {ps : List Grade} (hI : decl.AsMany qs ls ps)
    (D : Name) {S : List Nat} {ms : List (Lifting.Result k)} (hm : ms.length = S.length)
    {Γ Ξ : Scope} (as : InstanceArgs k Γ decl.uniformScope)
    (bs : Args k Γ (List.replicate decl.varying ⟨.zero, .zero⟩)) (t : Term k Γ)
    (as' : InstanceArgs k Γ (decl.uniformScope.lifted S))
    (bs' : Args k Γ (List.replicate (decl.varying + 1) ⟨.zero, .zero⟩))
    (β : Ren Ξ ((decl.uniformScope.lifted S).extend (decl.varying + 1))) (θ' : Subst k Γ Ξ)
    (hβ : ∀ {a} (z : Var ((decl.uniformScope.lifted S).extend (decl.varying + 1)) a),
      θ' (β z) = (as'.withVarying bs').toSubst z) :
    (((decl.liftingBlock D S (hI.lifting v hm).inst).rename β).substLevels
        ((ls ++ ms.map (·.level)).getFin (hI.length_lifted hm))).subst
        (as.withVarying (bs.snocVarying t)).toSubst θ' =
      hI.liftedMotive D ((decl.liftingSort S (hI.lifting v hm).inst).substLevels
          ((ls ++ ms.map (·.level)).getFin (hI.length_lifted hm))).level
        (as.withVarying bs)
        (decl.liftedInstanceAt (Lifting.name D S) (qs ++ [v.quality]) (ls ++ ms.map (·.level))
          (v.grades ps ms) as') := by
  have parameters_at_instance :
      (((InstanceArgs.identity (k := decl.levels + S.length) decl.scope).rename
        (Ren.weakenTop decl.varying)).substLevels
          ((ls ++ ms.map (·.level)).getFin (hI.length_lifted hm))).subst
      (as.withVarying (bs.snocVarying t)).toSubst = as.withVarying bs := by
    rw [InstanceArgs.substLevels_rename, InstanceArgs.identity_substLevels]
    exact (InstanceArgs.subst_rename_of (α := Ren.weakenTop decl.varying)
      (θ' := (as.withVarying bs).toSubst)
      (fun x => InstanceArgs.toSubst_snocVarying_weakenTop as bs t x) _).trans
        (InstanceArgs.identity_subst_toSubst _)
  have hl : (fun i => (Level.lifted (k := decl.levels) S.length i).subst
      ((ls ++ ms.map (·.level)).getFin (hI.length_lifted hm))) = hI.levelSubst :=
    Level.lifted_subst ls (ms.map fun m : Lifting.Result k => m.level) hI.levels
      (hI.length_lifted hm)
  refine Lifting.BlockMotive.mk_congr _ _ _ ?_ ?_ ?_
  · refine (congrArg _ (TypeDeclaration.varyingTelescope_substLevels ..)).trans
      ((TypeDeclaration.varyingTelescope_subst ..).trans ?_)
    rw [parameters_at_instance, hl, hI.lifted_inst (hI.lifting v hm)]
  · refine (congrArg (fun as₀ => Term.inst D _ _ _ as₀)
      ((congrArg _ (InstanceArgs.boundVarying_substLevels _ _ _)).trans
        (InstanceArgs.boundVarying_subst _ _ _))).trans ?_
    refine (congrArg (fun as₀ => Term.inst D _ _ _ (InstanceArgs.boundVarying decl.varying as₀))
      parameters_at_instance).trans ?_
    rw [hI.lifted_inst (hI.lifting v hm),
      hI.toAsMany.ofFn_inst_sorts, hI.toAsMany.ofFn_inst_grades, List.map_ofFn]
    exact congrArg (fun ls' => Term.inst D qs ls' ps _)
      ((congrArg List.ofFn hl).trans (List.ofFn_getFin ls hI.levels))
  · let L := (ls ++ ms.map (·.level)).getFin (hI.length_lifted hm)
    have e : ((decl.liftingBound S).rename
          (Ren.liftN 1 (Ren.liftN decl.varyingParams.length β))).substLevels L =
        (decl.liftingBound S).rename (Ren.liftN 1 (Ren.liftN decl.varyingParams.length β)) :=
      (InstanceArgs.substLevels_rename ..).trans
        (congrArg _ (TypeDeclaration.liftingBound_substLevels L decl S))
    refine (congrArg (fun as₀ => Term.inst (Lifting.name D S) _ _ _ as₀)
      ((congrArg (InstanceArgs.subst _) e).trans
        (decl.liftingBound_instantiate S as' bs' β θ' hβ))).trans ?_
    rw [(hI.lifting v hm).ofFn_inst_sorts, (hI.lifting v hm).ofFn_inst_grades, List.map_ofFn]
    exact congrArg (fun ls' => Term.inst (Lifting.name D S) _ ls' _ _)
      (List.ofFn_getFin (ls ++ ms.map (·.level)) (hI.length_lifted hm))

end Sic.Core
