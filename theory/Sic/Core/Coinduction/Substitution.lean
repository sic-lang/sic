module

public import Sic.Core.Coinduction
import Sic.Core.Substitution.Composition
import Sic.Core.Substitution.Levels
import Sic.Core.Substitution.Reflection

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

theorem coindTelescope_substLevels_getFin {k'' : Nat} {Γ : Scope}
    (hd : Destructors.Pos d p q ς ds Ξ Θ B ψ) (ls : List (Level k)) (hl : ls.length = k')
    (D : Name) (qs : List Quality) (ps : List Grade) (as : InstanceArgs k Γ Δ)
    (x : Var (Γ.extend 2) .var) (ls' : Fin k → Level k'') :
    (hd.coindTelescope (ls.getFin hl) D qs ls ps as x).substLevels ls' =
      hd.coindTelescope ((ls.map (Level.subst ls')).getFin ((List.length_map _).trans hl)) D qs
        (ls.map (Level.subst ls')) ps (as.substLevels ls') x := by
  rw [coindTelescope_substLevels, Level.getFin_map_subst]

theorem coindResult_substLevels_getFin {k'' : Nat} {Γ : Scope}
    (hd : Destructors.Pos d p q ς ds Ξ Θ B ψ) (ls : List (Level k)) (hl : ls.length = k')
    (D : Name) (qs : List Quality) (ps : List Grade) (as : InstanceArgs k Γ Δ)
    (x : Var (Γ.extend 2) .var) (ls' : Fin k → Level k'') :
    (hd.coindResult (ls.getFin hl) D qs ls ps as x).substLevels ls' =
      hd.coindResult ((ls.map (Level.subst ls')).getFin ((List.length_map _).trans hl)) D qs
        (ls.map (Level.subst ls')) ps (as.substLevels ls') x := by
  rw [coindResult_substLevels, Level.getFin_map_subst]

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

/-- The telescopes at the two terms are the same when they are at the levels `ls'`. -/
theorem coindTelescope_eq_of_substLevels {k'' : Nat} {Γ : Scope}
    (hd : Destructors.Pos d p q ς ds Ξ Θ B ψ) (L : Fin k' → Level k) (D : Name)
    (qs : List Quality) (ls : List (Level k)) (ps : List Grade) (as : InstanceArgs k Γ Δ)
    (ls' : Fin k → Level k'')
    (h : (hd.coindTelescope L D qs ls ps as (.succ .zero)).substLevels ls' =
      (hd.coindTelescope L D qs ls ps as .zero).substLevels ls') :
    hd.coindTelescope L D qs ls ps as (.succ .zero) = hd.coindTelescope L D qs ls ps as .zero := by
  rw [← hd.coindTelescope_swap L D qs ls ps as] at h ⊢
  erw [Telescope.substLevels_rename] at h
  have e := Telescope.rename_eq_of_substLevels (α₁ := fun x => x) (α₂ := Ren.swap) _
    ((Telescope.rename_id_of (fun _ => rfl) _).trans h)
  exact (Telescope.rename_id_of (fun _ => rfl) _).symm.trans e

/-- The results at the two terms, renamed by `α₁` and by `α₂`, are the same when they are at the
levels `ls'`. -/
theorem coindResult_rename_eq_of_substLevels {k'' : Nat} {Γ Ψ : Scope}
    (hd : Destructors.Pos d p q ς ds Ξ Θ B ψ) (L : Fin k' → Level k) (D : Name)
    (qs : List Quality) (ls : List (Level k)) (ps : List Grade) (as : InstanceArgs k Γ Δ)
    (ls' : Fin k → Level k'') (α₁ α₂ : Ren Ψ ((Γ.extend 2).extend ps'.length))
    (h : ((hd.coindResult L D qs ls ps as (.succ .zero)).substLevels ls').rename α₁ =
      ((hd.coindResult L D qs ls ps as .zero).substLevels ls').rename α₂) :
    (hd.coindResult L D qs ls ps as (.succ .zero)).rename α₁ =
      (hd.coindResult L D qs ls ps as .zero).rename α₂ := by
  rw [← hd.coindResult_swap L D qs ls ps as] at h ⊢
  erw [Term.substLevels_rename] at h
  exact (Term.rename_eq_of_substLevels (α₂ := fun x => α₂ (Ren.liftN _ Ren.swap x)) _
    (h.trans (Term.rename_rename_of (fun _ => rfl) _))).trans
    (Term.rename_rename_of (fun _ => rfl) _).symm

end Destructors.Pos

/-! ## The Context of a Branch at Levels -/

section

variable {k'' : Nat} {Γ : Scope} {ps' : List Parameter}

theorem Context.coindSame_substLevels (ctx : Context k (Γ.extend 3))
    (Θ : Telescope k (Γ.extend 2) ps') (ls' : Fin k → Level k'') :
    (ctx.coindSame Θ).substLevels ls' = (ctx.substLevels ls').coindSame (Θ.substLevels ls') := by
  simp only [Context.coindSame, CoindBranch.substLevels, Context.substLevels_append]
  erw [Telescope.substLevels_rename]
  rfl

theorem Context.coindDiffer_substLevels (ctx : Context k (Γ.extend 3))
    (Θ₁ Θ₂ : Telescope k (Γ.extend 2) ps') (κs : List (Universe k)) (ls' : Fin k → Level k'') :
    (ctx.coindDiffer Θ₁ Θ₂ κs).substLevels ls' =
      (ctx.substLevels ls').coindDiffer (Θ₁.substLevels ls') (Θ₂.substLevels ls')
        (κs.map (Universe.substLevels ls')) := by
  simp only [Context.coindDiffer, CoindBranch.substLevels]
  congr 1
  simp only [Context.substLevels, Context.substLevels_append, Term.substLevels,
    Universe.substLevels, Args.substLevels, Level.subst, Telescope.packLevel_subst]
  -- The scopes of the renamings mix `Γ.extend n` and its unfolding, which `rw` and `simp` reject.
  congr
  all_goals
    repeat (first
      | refine (Term.substLevels_rename _ _ _).trans (congrArg (Term.rename _) ?_)
      | refine (Telescope.substLevels_rename _ _ _).trans (congrArg (Telescope.rename _) ?_)
      | refine (Telescope.pack_packLevel_substLevels _ _ _).trans
          (congrArg (fun Θ => Telescope.pack Θ _ _) ?_)
      | refine (Args.bound_pack_packLevel_substLevels _ _ _).trans
          (congrArg (fun Θ => Args.pack _ Θ _ _) ?_))
  all_goals rfl

/-- A branch at the levels `ls'` of a context, two telescopes and their sorts at these levels is a
branch of these, at the levels `ls'`, when the telescopes at these levels are the same only if they
are. -/
theorem CoindBranch.Of.of_substLevels {ctx : Context k (Γ.extend 3)}
    {Θ₁ Θ₂ : Telescope k (Γ.extend 2) ps'} {κs : List (Universe k)} {ls' : Fin k → Level k''}
    {cb' : CoindBranch k'' Γ ps'.length}
    (hr : Θ₁.substLevels ls' = Θ₂.substLevels ls' → Θ₁ = Θ₂)
    (h : CoindBranch.Of (ctx.substLevels ls') (Θ₁.substLevels ls') (Θ₂.substLevels ls')
      (κs.map (Universe.substLevels ls')) cb') :
    ∃ cb, CoindBranch.Of ctx Θ₁ Θ₂ κs cb ∧ cb' = cb.substLevels ls' := by
  cases h with
  | same e => exact ⟨_, .same (hr e), (Context.coindSame_substLevels ctx Θ₁ ls').symm⟩
  | differ e =>
    exact ⟨_, .differ fun h' => e (congrArg _ h'),
      (Context.coindDiffer_substLevels ctx Θ₁ Θ₂ κs ls').symm⟩

/-- A branch of a destructor at the levels `ls'` is a branch at the levels of the rule, at the
levels `ls'`. -/
theorem Destructors.Pos.coindBranch_of_substLevels {k' : Nat} {Δ : Scope} {d : Name}
    {p q ς : Grade} {ns : List Name} {ds : Destructors k' Δ ns} {Ξ : Scope}
    {Θ : Telescope k' Ξ ps'} {B : Term k' (Ξ.extend ps'.length)}
    {ψ : ResultOwnership Grade ps'.length} (hd : Destructors.Pos d p q ς ds Ξ Θ B ψ)
    (ls : List (Level k)) (hl : ls.length = k') (D : Name) (qs : List Quality) (ps : List Grade)
    (as : InstanceArgs k Γ Δ) (ls' : Fin k → Level k'') {κs : List (Universe k)}
    {ctx : Context k (Γ.extend 3)} {ctx' : Context k'' (Γ.extend 3)}
    {cb' : CoindBranch k'' Γ ps'.length} (hctx : ctx.substLevels ls' = ctx')
    (h : CoindBranch.Of ctx'
      (hd.coindTelescope ((ls.map (Level.subst ls')).getFin ((List.length_map _).trans hl)) D qs
        (ls.map (Level.subst ls')) ps (as.substLevels ls') (.succ .zero))
      (hd.coindTelescope ((ls.map (Level.subst ls')).getFin ((List.length_map _).trans hl)) D qs
        (ls.map (Level.subst ls')) ps (as.substLevels ls') .zero)
      (κs.map (Universe.substLevels ls')) cb') :
    ∃ cb, CoindBranch.Of ctx (hd.coindTelescope (ls.getFin hl) D qs ls ps as (.succ .zero))
      (hd.coindTelescope (ls.getFin hl) D qs ls ps as .zero) κs cb ∧
      cb' = cb.substLevels ls' := by
  subst hctx
  refine CoindBranch.Of.of_substLevels (hd.coindTelescope_eq_of_substLevels _ D qs ls ps as ls') ?_
  erw [coindTelescope_substLevels_getFin, coindTelescope_substLevels_getFin]
  exact h

/-- The results of a destructor at the two terms, renamed by the embeddings of a branch at the
levels `ls'`, are the same exactly when they are at the levels of the rule. -/
theorem Destructors.Pos.coindResult_rename_substLevels_iff {k' : Nat} {Δ : Scope} {d : Name}
    {p q ς : Grade} {ns : List Name} {ds : Destructors k' Δ ns} {Ξ : Scope}
    {Θ : Telescope k' Ξ ps'} {B : Term k' (Ξ.extend ps'.length)}
    {ψ : ResultOwnership Grade ps'.length} (hd : Destructors.Pos d p q ς ds Ξ Θ B ψ)
    (ls : List (Level k)) (hl : ls.length = k') (D : Name) (qs : List Quality) (ps : List Grade)
    (as : InstanceArgs k Γ Δ) (ls' : Fin k → Level k'') (cb : CoindBranch k Γ ps'.length) :
    (hd.coindResult ((ls.map (Level.subst ls')).getFin ((List.length_map _).trans hl)) D qs
        (ls.map (Level.subst ls')) ps (as.substLevels ls') (.succ .zero)).rename
        (cb.substLevels ls').emb₁ =
      (hd.coindResult ((ls.map (Level.subst ls')).getFin ((List.length_map _).trans hl)) D qs
        (ls.map (Level.subst ls')) ps (as.substLevels ls') .zero).rename
        (cb.substLevels ls').emb₂ ↔
    (hd.coindResult (ls.getFin hl) D qs ls ps as (.succ .zero)).rename cb.emb₁ =
      (hd.coindResult (ls.getFin hl) D qs ls ps as .zero).rename cb.emb₂ := by
  have e₁ := coindResult_substLevels_getFin hd ls hl D qs ps as (.succ .zero) ls'
  have e₂ := coindResult_substLevels_getFin hd ls hl D qs ps as .zero ls'
  constructor
  · intro h
    apply hd.coindResult_rename_eq_of_substLevels _ D qs ls ps as ls'
    exact (congrArg (Term.rename _) e₁).trans (h.trans (congrArg (Term.rename _) e₂).symm)
  · intro h
    exact (congrArg (Term.rename _) e₁).symm.trans ((Term.substLevels_rename _ _ _).symm.trans
      ((congrArg (Term.substLevels ls') h).trans
        ((Term.substLevels_rename _ _ _).trans (congrArg (Term.rename _) e₂))))

/-! ## The Types of a Branch at Levels -/

namespace CoindBranch

variable {n : Nat} (cb : CoindBranch k Γ n) (ls' : Fin k → Level k'')

theorem resultEq_substLevels (κ : Universe k) (B₁ B₂ : Term k ((Γ.extend 2).extend n)) :
    (cb.resultEq κ B₁ B₂).substLevels ls' =
      (cb.substLevels ls').resultEq (κ.substLevels ls') (B₁.substLevels ls')
        (B₂.substLevels ls') := by
  simp only [resultEq, Term.substLevels, Term.substLevels_rename]
  rfl

theorem obsEq_substLevels (κ : Universe k) (B₁ o₁ o₂ : Term k ((Γ.extend 2).extend n)) :
    (cb.obsEq κ B₁ o₁ o₂).substLevels ls' =
      (cb.substLevels ls').obsEq (κ.substLevels ls') (B₁.substLevels ls') (o₁.substLevels ls')
        (o₂.substLevels ls') := by
  simp only [obsEq, Term.substLevels, Term.substLevels_rename]
  rfl

theorem castEq_substLevels (κ : Universe k) (B₁ B₂ o₁ o₂ : Term k ((Γ.extend 2).extend n)) :
    (cb.castEq κ B₁ B₂ o₁ o₂).substLevels ls' =
      (cb.substLevels ls').castEq (κ.substLevels ls') (B₁.substLevels ls') (B₂.substLevels ls')
        (o₁.substLevels ls') (o₂.substLevels ls') := by
  simp only [castEq, Term.substLevels]
  congr
  all_goals
    repeat refine (Term.substLevels_rename _ _ _).trans (congrArg (Term.rename _) ?_)
  all_goals rfl

theorem relAt_substLevels (A : Term k (Γ.extend 2)) (o₁ o₂ : Term k ((Γ.extend 2).extend n)) :
    (cb.relAt A o₁ o₂).substLevels ls' =
      (cb.substLevels ls').relAt (A.substLevels ls') (o₁.substLevels ls') (o₂.substLevels ls') := by
  simp only [relAt]
  refine (Term.substLevels_subst₀_single _).trans ?_
  refine (congrArg (Term.subst₀ _) (Term.substLevels_subst₀_of
    (Subst₀.liftN_substLevels_of 1 (σ' := Subst₀.single ((o₁.rename cb.emb₁).substLevels ls'))
      fun x => by cases x <;> rfl) _)).trans ?_
  congr
  all_goals
    repeat refine (Term.substLevels_rename _ _ _).trans (congrArg (Term.rename _) ?_)
  all_goals first | rfl | (simp only [Term.substLevels_rename]; rfl)

end CoindBranch

end

end Sic.Core
