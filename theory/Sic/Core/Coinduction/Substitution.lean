module

public import Sic.Core.Coinduction
public import Sic.Core.Substitution.Reflection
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

/-- The result of a destructor whose result in the declaration is an instance is an instance. -/
theorem coindResult_isInst {Γ : Scope} (hd : Destructors.Pos d p q ς ds Ξ Θ B ψ) (hB : B.IsInst)
    (L : Fin k' → Level k) (D : Name) (qs : List Quality) (ls : List (Level k)) (ps : List Grade)
    (as : InstanceArgs k Γ Δ) (x : Var (Γ.extend 2) .var) :
    (hd.coindResult L D qs ls ps as x).IsInst :=
  (hB.substLevels L).subst _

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

theorem relAt_substLevels {Δ : Scope} {ps : List Parameter} (ρ : Ren Γ Δ)
    (A : Term k ((Δ.extend ps.length).extend 2)) (bs : Args k ((Γ.extend 2).extend n) ps)
    (o₁ o₂ : Term k ((Γ.extend 2).extend n)) :
    (cb.relAt ρ A bs o₁ o₂).substLevels ls' =
      (cb.substLevels ls').relAt ρ (A.substLevels ls') (bs.substLevels ls') (o₁.substLevels ls')
        (o₂.substLevels ls') := by
  simp only [relAt, Term.relationAt_substLevels, Term.substLevels_rename,
    Args.substLevels_rename]
  rfl

theorem castRel_substLevels {Δ : Scope} {ps : List Parameter} (κ : Universe k) (ρ : Ren Γ Δ)
    (A : Term k ((Δ.extend ps.length).extend 2)) (bs : Args k ((Γ.extend 2).extend n) ps)
    (B₁ B₂ o₁ o₂ : Term k ((Γ.extend 2).extend n)) :
    (cb.castRel κ ρ A bs B₁ B₂ o₁ o₂).substLevels ls' =
      (cb.substLevels ls').castRel (κ.substLevels ls') ρ (A.substLevels ls') (bs.substLevels ls')
        (B₁.substLevels ls') (B₂.substLevels ls') (o₁.substLevels ls') (o₂.substLevels ls') := by
  simp only [castRel]
  erw [Term.relationAt_substLevels]
  simp only [Term.substLevels]
  repeat erw [Term.substLevels_rename]
  repeat erw [Args.substLevels_rename]
  rfl

end CoindBranch

end

/-! ## The Cases of a Block, Substituted

The notations of the rule at a case, substituted under the parameters that vary and the two terms,
are those at the arguments substituted. -/

namespace TypeDeclaration.AsMany

variable {decl : TypeDeclaration} {qs : List Quality} {ls : List (Level k)} {ps : List Grade}
  {Γ Δ : Scope}

theorem coindTelescope_subst (hI : decl.AsMany qs ls ps) (θ : Subst k Γ Δ)
    (c : decl.CoindCase hI.inst) (as : InstanceArgs k Δ decl.scope)
    (x : Var ((Δ.extend decl.varyingParams.length).extend 2) .var)
    (x' : Var ((Γ.extend decl.varyingParams.length).extend 2) .var)
    (hx : (Term.var₀ x).subst (Subst.liftN 2 (Subst.liftN decl.varyingParams.length θ)) =
      Term.var₀ x') :
    (hI.coindTelescope c as x).subst (Subst.liftN 2 (Subst.liftN decl.varyingParams.length θ)) =
      hI.coindTelescope c (as.subst θ) x' := by
  simp only [coindTelescope, ← InstanceArgs.boundVarying_subst]
  exact c.hd.coindTelescope_subst _ _ qs ls ps _ x _ x' hx

theorem coindResult_subst (hI : decl.AsMany qs ls ps) (θ : Subst k Γ Δ)
    (c : decl.CoindCase hI.inst) (as : InstanceArgs k Δ decl.scope)
    (x : Var ((Δ.extend decl.varyingParams.length).extend 2) .var)
    (x' : Var ((Γ.extend decl.varyingParams.length).extend 2) .var)
    (hx : (Term.var₀ x).subst (Subst.liftN 2 (Subst.liftN decl.varyingParams.length θ)) =
      Term.var₀ x') :
    (hI.coindResult c as x).subst
        (Subst.liftN _ (Subst.liftN 2 (Subst.liftN decl.varyingParams.length θ))) =
      hI.coindResult c (as.subst θ) x' := by
  simp only [coindResult, ← InstanceArgs.boundVarying_subst]
  exact c.hd.coindResult_subst _ _ qs ls ps _ x _ x' hx

theorem coindObservation_subst (hI : decl.AsMany qs ls ps) (θ : Subst k Γ Δ)
    (c : decl.CoindCase hI.inst) (as : InstanceArgs k Δ decl.scope)
    (x : Var ((Δ.extend decl.varyingParams.length).extend 2) .var)
    (x' : Var ((Γ.extend decl.varyingParams.length).extend 2) .var)
    (hx : (Term.var₀ x).subst (Subst.liftN 2 (Subst.liftN decl.varyingParams.length θ)) =
      Term.var₀ x') :
    (hI.coindObservation c as x).subst
        (Subst.liftN _ (Subst.liftN 2 (Subst.liftN decl.varyingParams.length θ))) =
      hI.coindObservation c (as.subst θ) x' := by
  simp only [coindObservation]
  rw [Term.observation_subst, InstanceArgs.subst_liftN_rename_weakenN, hx,
    InstanceArgs.boundVarying_subst]

end TypeDeclaration.AsMany

/-! ## The Cases and the Branches of a Block at Levels

A case of the block at the instance is a case at the levels `ls'`, since its instance has the same
sorts and grades: the notations of the rule at these levels are those of the case, at these levels,
and so is each branch. -/

namespace TypeDeclaration.AsMany

variable {k'' : Nat} {decl : TypeDeclaration} {qs : List Quality} {ls : List (Level k)}
  {ps : List Grade} {Γ : Scope}

theorem coindContext_substLevels (hI : decl.AsMany qs ls ps) (ls' : Fin k → Level k'')
    (ctx : Context k Γ) (as : InstanceArgs k Γ decl.scope) (D : Name) :
    (hI.coindContext ctx as D).substLevels ls' =
      (hI.substLevels ls').coindContext (ctx.substLevels ls') (as.substLevels ls') D := by
  simp only [coindContext, Context.substLevels, Term.substLevels_rename, hI.typeAt_substLevels,
    Context.substLevels_append_varyingTelescope]
  rfl

theorem coindTelescope_substLevels (hI : decl.AsMany qs ls ps) (ls' : Fin k → Level k'')
    (c : decl.CoindCase hI.inst) (as : InstanceArgs k Γ decl.scope)
    (x : Var ((Γ.extend decl.varyingParams.length).extend 2) .var) :
    (hI.coindTelescope c as x).substLevels ls' =
      (hI.substLevels ls').coindTelescope c (as.substLevels ls') x := by
  simp only [coindTelescope, ← InstanceArgs.boundVarying_substLevels]
  exact c.hd.coindTelescope_substLevels_getFin ls hI.levels c.T'.name qs ps _ x ls'

theorem coindResult_substLevels (hI : decl.AsMany qs ls ps) (ls' : Fin k → Level k'')
    (c : decl.CoindCase hI.inst) (as : InstanceArgs k Γ decl.scope)
    (x : Var ((Γ.extend decl.varyingParams.length).extend 2) .var) :
    (hI.coindResult c as x).substLevels ls' =
      (hI.substLevels ls').coindResult c (as.substLevels ls') x := by
  simp only [coindResult, ← InstanceArgs.boundVarying_substLevels]
  exact c.hd.coindResult_substLevels_getFin ls hI.levels c.T'.name qs ps _ x ls'

theorem coindObservation_substLevels (hI : decl.AsMany qs ls ps) (ls' : Fin k → Level k'')
    (c : decl.CoindCase hI.inst) (as : InstanceArgs k Γ decl.scope)
    (x : Var ((Γ.extend decl.varyingParams.length).extend 2) .var) :
    (hI.coindObservation c as x).substLevels ls' =
      (hI.substLevels ls').coindObservation c (as.substLevels ls') x := by
  simp only [coindObservation, Term.observation_substLevels, InstanceArgs.substLevels_rename,
    InstanceArgs.boundVarying_substLevels]
  rfl

/-- The results of a case at the two terms, renamed by the embeddings of a branch at the levels
`ls'`, are the same exactly when they are at the levels of the rule. -/
theorem coindResult_rename_substLevels_iff (hI : decl.AsMany qs ls ps) (ls' : Fin k → Level k'')
    (c : decl.CoindCase hI.inst) (as : InstanceArgs k Γ decl.scope)
    (cb : CoindBranch k (Γ.extend decl.varyingParams.length) c.ps₁.length) :
    ((hI.substLevels ls').coindResult c (as.substLevels ls') (.succ .zero)).rename
        (cb.substLevels ls').emb₁ =
      ((hI.substLevels ls').coindResult c (as.substLevels ls') .zero).rename
        (cb.substLevels ls').emb₂ ↔
    (hI.coindResult c as (.succ .zero)).rename cb.emb₁ =
      (hI.coindResult c as .zero).rename cb.emb₂ := by
  erw [← coindResult_substLevels, ← coindResult_substLevels]
  constructor
  · exact c.hd.coindResult_rename_eq_of_substLevels _ c.T'.name qs ls ps _ ls' _ _
  · intro h
    exact (Term.substLevels_rename _ _ _).symm.trans ((congrArg (Term.substLevels ls') h).trans
      (Term.substLevels_rename _ _ _))

end TypeDeclaration.AsMany

/-- A branch of the rule at the levels `ls'` is a branch at the levels of the rule, at the levels
`ls'`. -/
theorem CoindBranchAt.substLevels_cases {k'' : Nat} {Γ : Scope} {ctx : Context k Γ}
    {decl : TypeDeclaration} {qs : List Quality} {ls : List (Level k)} {ps : List Grade}
    {hI : decl.AsMany qs ls ps} {as : InstanceArgs k Γ decl.scope}
    {As : Terms k ((Γ.extend decl.varyingParams.length).extend 2)}
    {κΘs : Nat → List (Universe k)} {ls' : Fin k → Level k''}
    {motive : CoindBranchAt (ctx.substLevels ls') (hI.substLevels ls') (as.substLevels ls')
      (As.substLevels ls') (fun i => (κΘs i).map (Universe.substLevels ls')) → Prop}
    (h : ∀ (b : CoindBranchAt ctx hI as As κΘs) hA hcb,
      motive ⟨b.c, b.A'.substLevels ls', hA, b.cb.substLevels ls', hcb⟩)
    (b' : CoindBranchAt (ctx.substLevels ls') (hI.substLevels ls') (as.substLevels ls')
      (As.substLevels ls') (fun i => (κΘs i).map (Universe.substLevels ls'))) :
    motive b' := by
  obtain ⟨c, A', hA', cb', hcb'⟩ := b'
  obtain ⟨A₀, hA₀, rfl⟩ := Terms.get_substLevels ls' hA'
  have hcb₀ := hcb'
  erw [← hI.coindContext_substLevels, ← hI.coindTelescope_substLevels,
    ← hI.coindTelescope_substLevels] at hcb₀
  obtain ⟨cb, hcb, rfl⟩ := CoindBranch.Of.of_substLevels (ctx := (hI.coindContext ctx as
    c.T'.name).var A₀) (c.hd.coindTelescope_eq_of_substLevels _ c.T'.name qs ls ps _ ls') hcb₀
  exact h ⟨c, A₀, hA₀, cb, hcb⟩ hA' hcb'

/-! ## Reflection of the Tests

A substitution that keeps the two terms, and gives the other variables abstractions that instantiate
injectively, reflects the tests whether the telescope and the result of a destructor are the same at
the two terms: the second is the first with the two terms exchanged, and the substitution reflects
the exchange. -/

theorem Subst.Reflects.swap {Γ Γ' : Scope} {θ : Subst k Γ' Γ} (hθ : Subst.Injective θ) :
    Subst.Reflects (Subst.liftN 2 θ) (fun x => x) Ren.swap (fun x => x) Ren.swap :=
  Subst.Reflects.liftN_of_inj 2 hθ (fun _ => rfl) (fun _ => rfl) fun x₀ h => by
    cases x₀ with
    | zero => cases h
    | succ x₀ =>
      cases x₀ with
      | zero => cases h
      | succ x₀ => nomatch x₀

theorem Telescope.eq_swap_of_subst {Γ Γ' : Scope} {ps : List Parameter} {θ : Subst k Γ' Γ}
    (hθ : Subst.Injective θ) (Θ : Telescope k (Γ.extend 2) ps)
    (h : Θ.subst (Subst.liftN 2 θ) = (Θ.subst (Subst.liftN 2 θ)).rename Ren.swap) :
    Θ = Θ.rename Ren.swap :=
  (Telescope.rename_id_of (fun _ => rfl) Θ).symm.trans
    (Telescope.rename_eq_of_reflects (L := Level.var) (Subst.Reflects.swap hθ) Θ
      (by rw [Telescope.substLevels_var, Telescope.rename_id_of (fun _ => rfl)]; exact h))

theorem Term.eq_swap_of_subst {Γ Γ' : Scope} {θ : Subst k Γ' Γ} (hθ : Subst.Injective θ)
    (n : Nat) (t : Term k ((Γ.extend 2).extend n))
    (h : t.subst (Subst.liftN n (Subst.liftN 2 θ)) =
      (t.subst (Subst.liftN n (Subst.liftN 2 θ))).rename (Ren.liftN n Ren.swap)) :
    t = t.rename (Ren.liftN n Ren.swap) :=
  (Term.rename_id_of (Ren.liftN_id_of n fun _ => rfl) t).symm.trans
    (Term.rename_eq_of_reflects (L := Level.var) ((Subst.Reflects.swap hθ).liftN n) t
      (by rw [Term.substLevels_var, Term.rename_id_of (Ren.liftN_id_of n fun _ => rfl)]; exact h))

/-- The renaming that sends the variables `x₁`, `x₂` and the `n` variables after them to the
copies of these past `n` more variables, and keeps the variables before them, and the one that
sends them, `x₁` and `x₂` exchanged, to the `n` last variables. -/
theorem Term.rename_weakenN_eq_of_subst {Γ Γ' : Scope} {θ : Subst k Γ' Γ}
    (hθ : Subst.Injective θ) (n : Nat) (t : Term k ((Γ.extend 2).extend n))
    (h : (t.subst (Subst.liftN n (Subst.liftN 2 θ))).rename (Ren.weakenN n) =
      (t.subst (Subst.liftN n (Subst.liftN 2 θ))).rename
        (fun x => Ren.liftN n (Ren.weakenN n) (Ren.liftN n Ren.swap x))) :
    t.rename (Ren.weakenN n) =
      t.rename (fun x => Ren.liftN n (Ren.weakenN n) (Ren.liftN n Ren.swap x)) := by
  have hr : Subst.Reflects (Subst.liftN n (Subst.liftN 2 θ)) (Ren.weakenN n)
      (fun x => Ren.liftN n (Ren.weakenN n) (Ren.liftN n Ren.swap x)) (Ren.weakenN n)
      (fun x => Ren.liftN n (Ren.weakenN n) (Ren.liftN n Ren.swap x)) := by
    refine Subst.Reflects.liftN_of_inj (n + 2) hθ (fun y => ?_) (fun y => ?_) fun x₀ hx => ?_
    · show _ = Ren.liftN n (Ren.weakenN n)
        (Ren.liftN n Ren.swap (Var.weakenN n (Var.succ (Var.succ y))))
      rw [Ren.liftN_weakenN, Ren.liftN_weakenN]
      rfl
    · show _ = Ren.liftN n (Ren.weakenN n)
        (Ren.liftN n Ren.swap (Var.weakenN n (Var.succ (Var.succ y))))
      rw [Ren.liftN_weakenN, Ren.liftN_weakenN]
      rfl
    · exfalso
      rcases Var.extend_cases (Γ := [.var, .var]) n x₀ with ⟨z, rfl⟩ | ⟨x₁, rfl⟩
      · have e₁ : Ren.liftN (n + 2) (Ren.ofEmpty (Γ := Γ')) (z.weakenN n) =
            (Ren.lift (Ren.lift Ren.ofEmpty) z).weakenN n := Ren.liftN_weakenN n _ z
        rw [e₁, Ren.liftN_weakenN] at hx
        have e₂ := Var.weakenN_inj n (Var.weakenN_inj n
          (hx.trans (Ren.liftN_weakenN n (Ren.weakenN n) _)))
        cases z with
        | zero => cases e₂
        | succ z =>
          cases z with
          | zero => cases e₂
          | succ z => nomatch z
      · have e₁ : Ren.liftN (n + 2) (Ren.ofEmpty (Γ := Γ')) (Ren.liftN n Ren.ofEmpty x₁) =
            Ren.liftN n Ren.ofEmpty x₁ := Ren.liftN_comp_of (Ξ := []) n (fun x => nomatch x) x₁
        rw [e₁] at hx
        refine Var.weakenN_ne_liftN_ofEmpty n _ x₁ (hx.trans ?_)
        rw [Ren.liftN_comp_of (Ξ := []) n (α₃ := Ren.ofEmpty) (fun x => nomatch x) x₁]
        exact Ren.liftN_comp_of (Ξ := []) n (fun x => nomatch x) x₁
  exact Term.rename_eq_of_reflects (L := Level.var) hr t (by rw [Term.substLevels_var]; exact h)


theorem Ren.coindDiffer_emb_iff {Ξ : Scope} (n : Nat) {e : Scope.Entry}
    (x y : Var ((Ξ.extend 2).extend n) e) :
    (Ren.liftN n (Ren.weaken (e := .var)) x).weakenN n =
        Ren.liftN n (Ren.weakenN n) (Ren.liftN n (Ren.weaken (e := .var)) y) ↔
      x.weakenN n = Ren.liftN n (Ren.weakenN n) y := by
  have hc : Ren.liftN n (Ren.weakenN n) (Ren.liftN n (Ren.weaken (e := .var)) y) =
      Ren.liftN n (Ren.liftN n (Ren.weaken (e := .var))) (Ren.liftN n (Ren.weakenN n) y) :=
    (Ren.liftN_comp_of n (α₃ := fun z => Ren.weakenN n (Ren.weaken (e := .var) z))
      (fun _ => rfl) y).trans
      (Ren.liftN_comp_of n (fun z => Ren.liftN_weakenN n (Ren.weaken (e := .var)) z) y).symm
  rw [hc, ← Ren.liftN_weakenN n (Ren.liftN n (Ren.weaken (e := .var))) x]
  exact ⟨Ren.liftN_inj n (Ren.liftN_inj n fun h => Var.succ.inj h), congrArg _⟩

section

variable {Γ Γ' : Scope} {ps' : List Parameter}

/-- The telescopes of a destructor at the two terms are the same when they are, substituted. -/
theorem Destructors.Pos.coindTelescope_eq_of_subst {k' : Nat} {Δ : Scope} {d : Name}
    {p q ς : Grade} {ns : List Name} {ds : Destructors k' Δ ns} {Ξ : Scope}
    {Θ : Telescope k' Ξ ps'} {B : Term k' (Ξ.extend ps'.length)}
    {ψ : ResultOwnership Grade ps'.length} (hd : Destructors.Pos d p q ς ds Ξ Θ B ψ)
    (L : Fin k' → Level k) (D : Name) (qs : List Quality) (ls : List (Level k)) (ps : List Grade)
    (as : InstanceArgs k Γ Δ) {θ : Subst k Γ' Γ} (hθ : Subst.Injective θ)
    (h : (hd.coindTelescope L D qs ls ps as (.succ .zero)).subst (Subst.liftN 2 θ) =
      (hd.coindTelescope L D qs ls ps as .zero).subst (Subst.liftN 2 θ)) :
    hd.coindTelescope L D qs ls ps as (.succ .zero) = hd.coindTelescope L D qs ls ps as .zero := by
  have e₁ := hd.coindTelescope_subst L D qs ls ps as (.succ .zero) θ (.succ .zero) rfl
  have e₀ := hd.coindTelescope_subst L D qs ls ps as .zero θ .zero rfl
  have h' := (h.trans e₀).trans (hd.coindTelescope_swap L D qs ls ps (as.subst θ)).symm
  rw [← e₁] at h'
  exact (Telescope.eq_swap_of_subst hθ _ h').trans (hd.coindTelescope_swap L D qs ls ps as)

/-- The results of a destructor at the two terms, renamed by `e₁` and by `e₂`, are the same when,
substituted, they are the same renamed by `e₁'` and by `e₂'`, and the substitution reflects these
renamings. -/
theorem Destructors.Pos.coindResult_rename_eq_of_subst {k' : Nat} {Δ Ψ Ψ' : Scope} {d : Name}
    {p q ς : Grade} {ns : List Name} {ds : Destructors k' Δ ns} {Ξ : Scope}
    {Θ : Telescope k' Ξ ps'} {B : Term k' (Ξ.extend ps'.length)}
    {ψ : ResultOwnership Grade ps'.length} (hd : Destructors.Pos d p q ς ds Ξ Θ B ψ)
    (L : Fin k' → Level k) (D : Name) (qs : List Quality) (ls : List (Level k)) (ps : List Grade)
    (as : InstanceArgs k Γ Δ) {θ : Subst k Γ' Γ}
    {e₁ e₂ : Ren Ψ ((Γ.extend 2).extend ps'.length)}
    {e₁' e₂' : Ren Ψ' ((Γ'.extend 2).extend ps'.length)}
    (hr : ∀ t : Term k ((Γ.extend 2).extend ps'.length),
      (t.subst (Subst.liftN _ (Subst.liftN 2 θ))).rename e₁' =
          (t.subst (Subst.liftN _ (Subst.liftN 2 θ))).rename
            (fun x => e₂' (Ren.liftN _ Ren.swap x)) →
        t.rename e₁ = t.rename (fun x => e₂ (Ren.liftN _ Ren.swap x)))
    (h : (hd.coindResult L D qs ls ps (as.subst θ) (.succ .zero)).rename e₁' =
      (hd.coindResult L D qs ls ps (as.subst θ) .zero).rename e₂') :
    (hd.coindResult L D qs ls ps as (.succ .zero)).rename e₁ =
      (hd.coindResult L D qs ls ps as .zero).rename e₂ := by
  have e := hd.coindResult_subst L D qs ls ps as (.succ .zero) θ (.succ .zero) rfl
  rw [← hd.coindResult_swap L D qs ls ps (as.subst θ), ← e] at h
  rw [← hd.coindResult_swap L D qs ls ps as]
  exact (hr _ (h.trans (Term.rename_rename_of (fun _ => rfl) _))).trans
    (Term.rename_rename_of (fun _ => rfl) _).symm

theorem Context.coindSame_rename_eq_of_subst {θ : Subst k Γ' Γ} (hθ : Subst.Injective θ)
    (ctx : Context k (Γ.extend 3)) (Θ : Telescope k (Γ.extend 2) ps')
    (ctx' : Context k (Γ'.extend 3)) (Θ' : Telescope k (Γ'.extend 2) ps')
    (t : Term k ((Γ.extend 2).extend ps'.length))
    (h : (t.subst (Subst.liftN _ (Subst.liftN 2 θ))).rename (ctx'.coindSame Θ').emb₁ =
      (t.subst (Subst.liftN _ (Subst.liftN 2 θ))).rename
        (fun x => (ctx'.coindSame Θ').emb₂ (Ren.liftN _ Ren.swap x))) :
    t.rename (ctx.coindSame Θ).emb₁ =
      t.rename (fun x => (ctx.coindSame Θ).emb₂ (Ren.liftN _ Ren.swap x)) := by
  have e := Term.rename_eq_of_rename_eq (α₁ := fun x => x) (α₂ := Ren.liftN _ Ren.swap)
    (fun x hx => Ren.liftN_inj _ (fun hx' => Var.succ.inj hx') hx) _ h
  have e' := Term.eq_swap_of_subst hθ _ t ((Term.rename_id_of (fun _ => rfl) _).symm.trans e)
  exact (congrArg (Term.rename _) e').trans (Term.rename_rename_of (fun _ => rfl) t)


theorem Context.coindDiffer_rename_eq_of_subst {θ : Subst k Γ' Γ} (hθ : Subst.Injective θ)
    (ctx : Context k (Γ.extend 3)) (Θ₁ Θ₂ : Telescope k (Γ.extend 2) ps')
    (κs : List (Universe k)) (ctx' : Context k (Γ'.extend 3))
    (Θ₁' Θ₂' : Telescope k (Γ'.extend 2) ps') (κs' : List (Universe k))
    (t : Term k ((Γ.extend 2).extend ps'.length))
    (h : (t.subst (Subst.liftN _ (Subst.liftN 2 θ))).rename
        (ctx'.coindDiffer Θ₁' Θ₂' κs').emb₁ =
      (t.subst (Subst.liftN _ (Subst.liftN 2 θ))).rename
        (fun x => (ctx'.coindDiffer Θ₁' Θ₂' κs').emb₂ (Ren.liftN _ Ren.swap x))) :
    t.rename (ctx.coindDiffer Θ₁ Θ₂ κs).emb₁ =
      t.rename (fun x => (ctx.coindDiffer Θ₁ Θ₂ κs).emb₂ (Ren.liftN _ Ren.swap x)) := by
  have e := Term.rename_eq_of_rename_eq (α₁ := Ren.weakenN ps'.length)
    (α₂ := fun x => Ren.liftN _ (Ren.weakenN _) (Ren.liftN _ Ren.swap x))
    (fun x hx => (Ren.coindDiffer_emb_iff _ x _).1 (Var.weakenN_inj 2 hx)) _ h
  have e' := Term.rename_weakenN_eq_of_subst hθ _ t e
  exact Term.rename_eq_of_rename_eq
    (fun x hx => congrArg (Var.weakenN 2) ((Ren.coindDiffer_emb_iff _ x _).2 hx)) t e'

end

/-! ## The Context of a Branch Substituted

The context of a branch of a destructor whose telescopes are substituted is the context of the
branch at the telescopes, substituted by the substitution lifted under its variables, which commutes
with the renaming of the branch and with the embeddings. -/

/-- The branch `cb'` is the branch `cb` substituted by `θ`: the substitution `θcb` of the scope of
`cb` commutes with the renaming of the branch and with the two embeddings, at `θ` lifted. -/
inductive CoindBranch.SubstOf {Γ Δ : Scope} {n : Nat} (θ : Subst k Γ Δ) :
    (cb' : CoindBranch k Γ n) → (cb : CoindBranch k Δ n) → Subst k cb'.scope cb.scope → Prop
  /-- The laws of two branches of the same arity. -/
  | mk {scope' scope : Scope} {ctx' : Context k scope'} {ctx : Context k scope} {m : Nat}
      {ren' : Ren scope' ((Γ.extend 3).extend m)} {ren : Ren scope ((Δ.extend 3).extend m)}
      {emb₁' emb₂' : Ren scope' ((Γ.extend 2).extend n)}
      {emb₁ emb₂ : Ren scope ((Δ.extend 2).extend n)} {θcb : Subst k scope' scope}
      (hren : ∀ {a} (x : Var ((Δ.extend 3).extend m) a),
        θcb (ren x) = (Subst.liftN m (Subst.liftN 3 θ) x).rename (Ren.liftN _ ren'))
      (hemb₁ : ∀ {a} (x : Var ((Δ.extend 2).extend n) a),
        θcb (emb₁ x) = (Subst.liftN n (Subst.liftN 2 θ) x).rename (Ren.liftN _ emb₁'))
      (hemb₂ : ∀ {a} (x : Var ((Δ.extend 2).extend n) a),
        θcb (emb₂ x) = (Subst.liftN n (Subst.liftN 2 θ) x).rename (Ren.liftN _ emb₂')) :
      SubstOf @θ ⟨scope', ctx', m, ren', emb₁', emb₂'⟩ ⟨scope, ctx, m, ren, emb₁, emb₂⟩ @θcb

namespace CoindBranch.SubstOf

variable {Γ Δ : Scope} {n : Nat} {θ : Subst k Γ Δ} {cb' : CoindBranch k Γ n}
  {cb : CoindBranch k Δ n} {θcb : Subst k cb'.scope cb.scope}

theorem emb₁_subst (h : SubstOf @θ cb' cb @θcb) (t : Term k ((Δ.extend 2).extend n)) :
    (t.rename cb.emb₁).subst θcb = (t.subst (Subst.liftN n (Subst.liftN 2 θ))).rename cb'.emb₁ := by
  cases h with
  | mk _ hemb₁ _ => exact Term.subst_rename_comm_of hemb₁ t

theorem emb₂_subst (h : SubstOf @θ cb' cb @θcb) (t : Term k ((Δ.extend 2).extend n)) :
    (t.rename cb.emb₂).subst θcb = (t.subst (Subst.liftN n (Subst.liftN 2 θ))).rename cb'.emb₂ := by
  cases h with
  | mk _ _ hemb₂ => exact Term.subst_rename_comm_of hemb₂ t

theorem outer_var (h : SubstOf @θ cb' cb @θcb) {a : Scope.Entry} (x : Var Δ a) :
    θcb (cb.outer x) = (θ x).rename (Ren.liftN _ cb'.outer) := by
  cases h with
  | mk _ hemb₁ _ =>
    refine (hemb₁ _).trans ?_
    show ((Subst.liftN n (Subst.liftN 2 θ)) ((x.weakenN 2).weakenN n)).rename _ = _
    rw [Subst.liftN_weakenN, Subst.liftN_weakenN, Term.rename_rename_of
      (Ren.liftN_comp_of _ fun _ => rfl), Term.rename_rename_of (Ren.liftN_comp_of _ fun _ => rfl)]
    rfl

theorem resultEq_subst (h : SubstOf @θ cb' cb @θcb) (κ : Universe k)
    (B₁ B₂ : Term k ((Δ.extend 2).extend n)) :
    (cb.resultEq κ B₁ B₂).subst θcb =
      cb'.resultEq κ (B₁.subst (Subst.liftN n (Subst.liftN 2 θ)))
        (B₂.subst (Subst.liftN n (Subst.liftN 2 θ))) := by
  simp only [resultEq, Term.subst, h.emb₁_subst, h.emb₂_subst]

theorem obsEq_subst (h : SubstOf @θ cb' cb @θcb) (κ : Universe k)
    (B₁ o₁ o₂ : Term k ((Δ.extend 2).extend n)) :
    (cb.obsEq κ B₁ o₁ o₂).subst θcb =
      cb'.obsEq κ (B₁.subst (Subst.liftN n (Subst.liftN 2 θ)))
        (o₁.subst (Subst.liftN n (Subst.liftN 2 θ)))
        (o₂.subst (Subst.liftN n (Subst.liftN 2 θ))) := by
  simp only [obsEq, Term.subst, h.emb₁_subst, h.emb₂_subst]

theorem castEq_subst (h : SubstOf @θ cb' cb @θcb) (κ : Universe k)
    (B₁ B₂ o₁ o₂ : Term k ((Δ.extend 2).extend n)) :
    (cb.castEq κ B₁ B₂ o₁ o₂).subst (Subst.lift θcb) =
      cb'.castEq κ (B₁.subst (Subst.liftN n (Subst.liftN 2 θ)))
        (B₂.subst (Subst.liftN n (Subst.liftN 2 θ)))
        (o₁.subst (Subst.liftN n (Subst.liftN 2 θ)))
        (o₂.subst (Subst.liftN n (Subst.liftN 2 θ))) := by
  have w : ∀ t : Term k cb.scope, (t.rename Ren.weaken).subst (Subst.lift θcb) =
      (t.subst θcb).rename (Ren.weaken (e := .var)) := Term.subst_lift_rename_weaken _
  simp only [castEq, Term.subst]
  erw [w, w, w, w, h.emb₁_subst, h.emb₂_subst, h.emb₁_subst, h.emb₂_subst]
  rfl

theorem emb₂_subst_args {ps : List Parameter} (h : SubstOf @θ cb' cb @θcb)
    (bs : Args k ((Δ.extend 2).extend n) ps) :
    (bs.rename cb.emb₂).subst θcb =
      (bs.subst (Subst.liftN n (Subst.liftN 2 θ))).rename cb'.emb₂ := by
  cases h with
  | mk _ _ hemb₂ => exact Args.subst_rename_comm_of hemb₂ bs

/-- The embedding of the outer scope, after a renaming `ρ` into it, commutes with the substitution
at `θ₀`, when `ρ` and a renaming `ρ'` of the outer scope of `cb'` commute with `θ` at `θ₀`. -/
theorem outer_comp (h : SubstOf @θ cb' cb @θcb) {Γ₀ Δ₀ : Scope} {ρ : Ren Δ Δ₀}
    {ρ' : Ren Γ Γ₀} {θ₀ : Subst k Γ₀ Δ₀}
    (hρ : ∀ {a} (x : Var Δ₀ a), θ (ρ x) = (θ₀ x).rename (Ren.liftN _ ρ')) {a : Scope.Entry}
    (x : Var Δ₀ a) :
    θcb (cb.outer (ρ x)) = (θ₀ x).rename (Ren.liftN _ fun y => cb'.outer (ρ' y)) := by
  rw [h.outer_var, hρ]
  exact Term.rename_rename_of (Ren.liftN_comp_of _ fun _ => rfl) _

theorem relAt_subst (h : SubstOf @θ cb' cb @θcb) {Γ₀ Δ₀ : Scope} {ps : List Parameter}
    {ρ : Ren Δ Δ₀} {ρ' : Ren Γ Γ₀} {θ₀ : Subst k Γ₀ Δ₀}
    (hρ : ∀ {a} (x : Var Δ₀ a), θ (ρ x) = (θ₀ x).rename (Ren.liftN _ ρ'))
    (A : Term k ((Δ₀.extend ps.length).extend 2)) (bs : Args k ((Δ.extend 2).extend n) ps)
    (o₁ o₂ : Term k ((Δ.extend 2).extend n)) :
    (cb.relAt ρ A bs o₁ o₂).subst θcb =
      cb'.relAt ρ' (A.subst (Subst.liftN 2 (Subst.liftN ps.length θ₀)))
        (bs.subst (Subst.liftN n (Subst.liftN 2 θ)))
        (o₁.subst (Subst.liftN n (Subst.liftN 2 θ)))
          (o₂.subst (Subst.liftN n (Subst.liftN 2 θ))) := by
  simp only [relAt]
  rw [Term.relationAt_subst, h.emb₁_subst, h.emb₂_subst, h.emb₂_subst_args]
  congr 1
  exact Term.subst_rename_comm_of
    (Subst.liftN_rename_comm_of 2 (Subst.liftN_rename_comm_of _ (h.outer_comp hρ))) A

theorem castRel_subst (h : SubstOf @θ cb' cb @θcb) {Γ₀ Δ₀ : Scope} {ps : List Parameter}
    {ρ : Ren Δ Δ₀} {ρ' : Ren Γ Γ₀} {θ₀ : Subst k Γ₀ Δ₀}
    (hρ : ∀ {a} (x : Var Δ₀ a), θ (ρ x) = (θ₀ x).rename (Ren.liftN _ ρ')) (κ : Universe k)
    (A : Term k ((Δ₀.extend ps.length).extend 2)) (bs : Args k ((Δ.extend 2).extend n) ps)
    (B₁ B₂ o₁ o₂ : Term k ((Δ.extend 2).extend n)) :
    (cb.castRel κ ρ A bs B₁ B₂ o₁ o₂).subst (Subst.lift θcb) =
      cb'.castRel κ ρ' (A.subst (Subst.liftN 2 (Subst.liftN ps.length θ₀)))
        (bs.subst (Subst.liftN n (Subst.liftN 2 θ)))
        (B₁.subst (Subst.liftN n (Subst.liftN 2 θ))) (B₂.subst (Subst.liftN n (Subst.liftN 2 θ)))
        (o₁.subst (Subst.liftN n (Subst.liftN 2 θ)))
          (o₂.subst (Subst.liftN n (Subst.liftN 2 θ))) := by
  have w : ∀ t : Term k cb.scope, (t.rename Ren.weaken).subst (Subst.lift θcb) =
      (t.subst θcb).rename (Ren.weaken (e := .var)) := Term.subst_lift_rename_weaken _
  have wa : ((bs.rename cb.emb₂).rename (Ren.weaken (e := .var))).subst (Subst.lift θcb) =
      ((bs.rename cb.emb₂).subst θcb).rename Ren.weaken :=
    Args.subst_rename_comm_of (fun _ => rfl) _
  simp only [castRel]
  erw [Term.relationAt_subst, wa, h.emb₂_subst_args]
  simp only [Term.subst]
  erw [w, w, w, w, h.emb₁_subst, h.emb₂_subst, h.emb₁_subst, h.emb₂_subst]
  congr 1
  refine Term.subst_rename_comm_of
    (Subst.liftN_rename_comm_of 2 (Subst.liftN_rename_comm_of _ fun x => ?_)) A
  show (θcb (cb.outer (ρ x))).rename _ = _
  rw [h.outer_comp hρ]
  exact Term.rename_rename_of (Ren.liftN_comp_of _ fun _ => rfl) _

/-- The renaming of a branch that also binds `y_B` commutes with the substitution lifted. -/
theorem castRen_var {scope' scope : Scope} {m : Nat} {ren' : Ren scope' ((Γ.extend 3).extend m)}
    {ren : Ren scope ((Δ.extend 3).extend m)} {θcb : Subst k scope' scope}
    (hren : ∀ {a} (x : Var ((Δ.extend 3).extend m) a),
      θcb (ren x) = (Subst.liftN m (Subst.liftN 3 θ) x).rename (Ren.liftN _ ren'))
    {a : Scope.Entry} (x : Var ((Δ.extend 3).extend (1 + m)) a) :
    Subst.lift θcb (Ren.lift ren (Ren.extendAdd 1 m x)) =
      (Subst.liftN (1 + m) (Subst.liftN 3 θ) x).rename
        (Ren.liftN _ fun y => Ren.lift ren' (Ren.extendAdd 1 m y)) := by
  refine (Subst.lift_rename_comm_of hren (Ren.extendAdd 1 m x)).trans ?_
  refine (congrArg (Term.rename _)
    (Subst.liftN_extendAdd 1 m (Subst.liftN 3 θ) x)).trans ?_
  exact Term.rename_rename_of (Ren.liftN_comp_of _ fun _ => rfl) _

end CoindBranch.SubstOf

section

variable {Γ Δ : Scope} {ps' : List Parameter}

theorem Context.coindSame_substOf (θ : Subst k Γ Δ) (ctx : Context k (Δ.extend 3))
    (Θ : Telescope k (Δ.extend 2) ps') (ctx' : Context k (Γ.extend 3))
    (Θ' : Telescope k (Γ.extend 2) ps') :
    CoindBranch.SubstOf @θ (ctx'.coindSame Θ') (ctx.coindSame Θ)
      (Subst.liftN ps'.length (Subst.liftN 3 θ)) :=
  .mk (fun _ => (Term.rename_id_of (Ren.liftN_id_of _ fun _ => rfl) _).symm)
    (fun x => Subst.liftN_rename_comm_of _ (fun _ => rfl) x)
    (fun x => Subst.liftN_rename_comm_of _ (fun _ => rfl) x)

theorem Context.coindDiffer_substOf (θ : Subst k Γ Δ) (ctx : Context k (Δ.extend 3))
    (Θ₁ Θ₂ : Telescope k (Δ.extend 2) ps') (κs : List (Universe k))
    (ctx' : Context k (Γ.extend 3)) (Θ₁' Θ₂' : Telescope k (Γ.extend 2) ps')
    (κs' : List (Universe k)) :
    CoindBranch.SubstOf @θ (ctx'.coindDiffer Θ₁' Θ₂' κs') (ctx.coindDiffer Θ₁ Θ₂ κs)
      (Subst.liftN 2 (Subst.liftN ps'.length (Subst.liftN ps'.length (Subst.liftN 3 θ)))) := by
  refine .mk (fun x => ?_) (fun x => ?_) (fun x => ?_)
  · refine (Subst.liftN_rename_comm_of 2
      (fun y => Subst.liftN_extendAdd _ _ (Subst.liftN 3 θ) y) _).trans ?_
    refine (congrArg (Term.rename _) (Subst.liftN_extendAdd 2 _ (Subst.liftN 3 θ) x)).trans ?_
    exact Term.rename_rename_of (Ren.liftN_comp_of _ fun _ => rfl) _
  · refine (Subst.liftN_weakenN 2 _ _).trans ?_
    refine (congrArg (Term.rename _) (Subst.liftN_weakenN _ _ _)).trans ?_
    refine (congrArg (fun t => (Term.rename _ t).rename _)
      (Subst.liftN_rename_comm_of _ (fun _ => rfl) x)).trans ?_
    exact (Term.rename_rename_of (Ren.liftN_comp_of _ fun _ => rfl) _).trans
      (Term.rename_rename_of (Ren.liftN_comp_of _ fun _ => rfl) _)
  · refine (Subst.liftN_weakenN 2 _ _).trans ?_
    refine (congrArg (Term.rename _) (Subst.liftN_rename_comm_of _
      (fun y => Subst.liftN_weakenN _ (Subst.liftN 3 θ) y) _)).trans ?_
    refine (congrArg (fun t => (Term.rename _ t).rename _)
      (Subst.liftN_rename_comm_of _ (fun _ => rfl) x)).trans ?_
    exact (Term.rename_rename_of (Ren.liftN_comp_of _ fun _ => rfl) _).trans
      (Term.rename_rename_of (Ren.liftN_comp_of _ fun _ => rfl) _)

end

end Sic.Core
