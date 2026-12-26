module

public import Sic.Core.Substitution.Composition
import Sic.Core.Substitution.Closed
import Sic.Core.Substitution.Levels

/-!
# Substitutions of the Rules

This module defines the substitutions that the rules of annexes 15 and 21 of RFC 36 build: the
motive `C[T.c(x̄) / z]` at a constructor, the corecursor at the variables of its state, the motives
and the branches at a position and the observations, with their commutation with the renamings, the
substitutions and the instantiation of the levels.

ADE have none of them: their eliminators substitute their constructors in their motives directly,
and they have no codata types.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {k : Nat}

/-! ## Motives, Branches and States at a Position

The motive, the branch, the state or the term at a position of a list commutes with the
substitutions and the instantiation of the levels, which keep the length of the list. -/

theorem Motives.get_subst {Γ Δ : Scope} (θ : Subst k Γ Δ) :
    {Cs : Motives k Δ} → {j n : Nat} → {C : Term k ((Δ.extend n).extend 1)} →
      Cs.get j = some ⟨n, C⟩ →
      (Cs.subst θ).get j = some ⟨n, C.subst (Subst.liftN 1 (Subst.liftN n θ))⟩
  | .nil, _, _, _, h => nomatch h
  | .cons .., 0, _, _, h => by cases h; rfl
  | .cons _ _ Cs, _ + 1, _, _, h => Motives.get_subst θ (Cs := Cs) h

theorem Branches.get_subst {Γ Δ : Scope} (θ : Subst k Γ Δ) :
    {us : Branches k Δ} → {i v n m : Nat} → {u : Term k (((Δ.extend v).extend n).extend m)} →
      us.get i = some ⟨v, n, m, u⟩ →
        (us.subst θ).get i =
          some ⟨v, n, m, u.subst (Subst.liftN m (Subst.liftN n (Subst.liftN v θ)))⟩
  | .nil, _, _, _, _, _, h => nomatch h
  | .cons .., 0, _, _, _, _, h => by cases h; rfl
  | .cons _ _ _ _ _ us, _ + 1, _, _, _, _, h => Branches.get_subst θ (us := us) h

theorem Motives.get_substLevels {k' : Nat} (ls' : Fin k → Level k') {Γ : Scope} :
    {Cs : Motives k Γ} → {j n : Nat} → {C : Term k' ((Γ.extend n).extend 1)} →
      (Cs.substLevels ls').get j = some ⟨n, C⟩ →
        ∃ C₀, Cs.get j = some ⟨n, C₀⟩ ∧ C = C₀.substLevels ls'
  | .nil, _, _, _, h => nomatch h
  | .cons .., 0, _, _, h => by cases h; exact ⟨_, rfl, rfl⟩
  | .cons _ _ Cs, _ + 1, _, _, h => Motives.get_substLevels ls' (Cs := Cs) h

theorem Motives.get_substLevels_of {k' : Nat} (ls' : Fin k → Level k') {Γ : Scope} :
    {Cs : Motives k Γ} → {j n : Nat} → {C : Term k ((Γ.extend n).extend 1)} →
      Cs.get j = some ⟨n, C⟩ →
      (Cs.substLevels ls').get j = some ⟨n, C.substLevels ls'⟩
  | .nil, _, _, _, h => nomatch h
  | .cons .., 0, _, _, h => by cases h; rfl
  | .cons _ _ Cs, _ + 1, _, _, h => Motives.get_substLevels_of ls' (Cs := Cs) h

theorem Branches.get_substLevels {k' : Nat} (ls' : Fin k → Level k') {Γ : Scope} :
    {us : Branches k Γ} → {i v n m : Nat} → {u : Term k' (((Γ.extend v).extend n).extend m)} →
      (us.substLevels ls').get i = some ⟨v, n, m, u⟩ →
        ∃ u₀, us.get i = some ⟨v, n, m, u₀⟩ ∧ u = u₀.substLevels ls'
  | .nil, _, _, _, _, _, h => nomatch h
  | .cons .., 0, _, _, _, _, h => by cases h; exact ⟨_, rfl, rfl⟩
  | .cons _ _ _ _ _ us, _ + 1, _, _, _, _, h => Branches.get_substLevels ls' (us := us) h

theorem Branches.get_substLevels_of {k' : Nat} (ls' : Fin k → Level k') {Γ : Scope} :
    {us : Branches k Γ} → {i v n m : Nat} → {u : Term k (((Γ.extend v).extend n).extend m)} →
      us.get i = some ⟨v, n, m, u⟩ →
        (us.substLevels ls').get i = some ⟨v, n, m, u.substLevels ls'⟩
  | .nil, _, _, _, _, _, h => nomatch h
  | .cons .., 0, _, _, _, _, h => by cases h; rfl
  | .cons _ _ _ _ _ us, _ + 1, _, _, _, _, h => Branches.get_substLevels_of ls' (us := us) h

theorem Motives.get_subst_inv {Γ Δ : Scope} (θ : Subst k Γ Δ) :
    {Cs : Motives k Δ} → {j n : Nat} → {C : Term k ((Γ.extend n).extend 1)} →
      (Cs.subst θ).get j = some ⟨n, C⟩ →
        ∃ C₀, Cs.get j = some ⟨n, C₀⟩ ∧ C = C₀.subst (Subst.liftN 1 (Subst.liftN n θ))
  | .nil, _, _, _, h => nomatch h
  | .cons .., 0, _, _, h => by cases h; exact ⟨_, rfl, rfl⟩
  | .cons _ _ Cs, _ + 1, _, _, h => Motives.get_subst_inv θ (Cs := Cs) h

theorem Branches.get_subst_inv {Γ Δ : Scope} (θ : Subst k Γ Δ) :
    {us : Branches k Δ} → {i v n m : Nat} → {u : Term k (((Γ.extend v).extend n).extend m)} →
      (us.subst θ).get i = some ⟨v, n, m, u⟩ →
        ∃ u₀, us.get i = some ⟨v, n, m, u₀⟩ ∧
          u = u₀.subst (Subst.liftN m (Subst.liftN n (Subst.liftN v θ)))
  | .nil, _, _, _, _, _, h => nomatch h
  | .cons .., 0, _, _, _, _, h => by cases h; exact ⟨_, rfl, rfl⟩
  | .cons _ _ _ _ _ us, _ + 1, _, _, _, _, h => Branches.get_subst_inv θ (us := us) h

theorem Motives.length_subst {Γ Δ : Scope} (θ : Subst k Γ Δ) :
    (Cs : Motives k Δ) → (Cs.subst θ).length = Cs.length
  | .nil => rfl
  | .cons _ _ Cs => congrArg (· + 1) (Motives.length_subst θ Cs)

theorem Motives.length_substLevels {k' : Nat} (ls' : Fin k → Level k') {Γ : Scope} :
    (Cs : Motives k Γ) → (Cs.substLevels ls').length = Cs.length
  | .nil => rfl
  | .cons _ _ Cs => congrArg (· + 1) (Motives.length_substLevels ls' Cs)

theorem Branches.length_subst {Γ Δ : Scope} (θ : Subst k Γ Δ) :
    (us : Branches k Δ) → (us.subst θ).length = us.length
  | .nil => rfl
  | .cons _ _ _ _ _ us => congrArg (· + 1) (Branches.length_subst θ us)

theorem Branches.length_substLevels {k' : Nat} (ls' : Fin k → Level k') {Γ : Scope} :
    (us : Branches k Γ) → (us.substLevels ls').length = us.length
  | .nil => rfl
  | .cons _ _ _ _ _ us => congrArg (· + 1) (Branches.length_substLevels ls' us)

theorem Branches.grades_subst {Γ Δ : Scope} (θ : Subst k Γ Δ) :
    (us : Branches k Δ) → (i : Nat) → (us.subst θ).grades i = us.grades i
  | .nil, _ => rfl
  | .cons .., 0 => rfl
  | .cons _ _ _ _ _ us, i + 1 => Branches.grades_subst θ us i

theorem Branches.grades_substLevels {k' : Nat} (ls' : Fin k → Level k') {Γ : Scope} :
    (us : Branches k Γ) → (i : Nat) → (us.substLevels ls').grades i = us.grades i
  | .nil, _ => rfl
  | .cons .., 0 => rfl
  | .cons _ _ _ _ _ us, i + 1 => Branches.grades_substLevels ls' us i

theorem States.get_subst {Γ Δ : Scope} (θ : Subst k Γ Δ) :
    {Ss : States k Δ} → {j n : Nat} → {ps : List Parameter} → {S : Telescope k (Δ.extend n) ps} →
      Ss.get j = some ⟨n, ps, S⟩ → (Ss.subst θ).get j = some ⟨n, ps, S.subst (Subst.liftN n θ)⟩
  | .nil, _, _, _, _, h => nomatch h
  | .cons .., 0, _, _, _, h => by cases h; rfl
  | .cons _ _ _ Ss, _ + 1, _, _, _, h => States.get_subst θ (Ss := Ss) h

theorem States.get_substLevels {k' : Nat} (ls' : Fin k → Level k') {Γ : Scope} :
    {Ss : States k Γ} → {j n : Nat} → {ps : List Parameter} → {S : Telescope k' (Γ.extend n) ps} →
      (Ss.substLevels ls').get j = some ⟨n, ps, S⟩ →
        ∃ S₀, Ss.get j = some ⟨n, ps, S₀⟩ ∧ S = S₀.substLevels ls'
  | .nil, _, _, _, _, h => nomatch h
  | .cons .., 0, _, _, _, h => by cases h; exact ⟨_, rfl, rfl⟩
  | .cons _ _ _ Ss, _ + 1, _, _, _, h => States.get_substLevels ls' (Ss := Ss) h

theorem States.get_substLevels_of {k' : Nat} (ls' : Fin k → Level k') {Γ : Scope} :
    {Ss : States k Γ} → {j n : Nat} → {ps : List Parameter} → {S : Telescope k (Γ.extend n) ps} →
      Ss.get j = some ⟨n, ps, S⟩ → (Ss.substLevels ls').get j = some ⟨n, ps, S.substLevels ls'⟩
  | .nil, _, _, _, _, h => nomatch h
  | .cons .., 0, _, _, _, h => by cases h; rfl
  | .cons _ _ _ Ss, _ + 1, _, _, _, h => States.get_substLevels_of ls' (Ss := Ss) h

theorem States.get_subst_inv {Γ Δ : Scope} (θ : Subst k Γ Δ) :
    {Ss : States k Δ} → {j n : Nat} → {ps : List Parameter} → {S : Telescope k (Γ.extend n) ps} →
      (Ss.subst θ).get j = some ⟨n, ps, S⟩ →
        ∃ S₀, Ss.get j = some ⟨n, ps, S₀⟩ ∧ S = S₀.subst (Subst.liftN n θ)
  | .nil, _, _, _, _, h => nomatch h
  | .cons .., 0, _, _, _, h => by cases h; exact ⟨_, rfl, rfl⟩
  | .cons _ _ _ Ss, _ + 1, _, _, _, h => States.get_subst_inv θ (Ss := Ss) h

theorem States.length_subst {Γ Δ : Scope} (θ : Subst k Γ Δ) :
    (Ss : States k Δ) → (Ss.subst θ).length = Ss.length
  | .nil => rfl
  | .cons _ _ _ Ss => congrArg (· + 1) (States.length_subst θ Ss)

theorem States.length_substLevels {k' : Nat} (ls' : Fin k → Level k') {Γ : Scope} :
    (Ss : States k Γ) → (Ss.substLevels ls').length = Ss.length
  | .nil => rfl
  | .cons _ _ _ Ss => congrArg (· + 1) (States.length_substLevels ls' Ss)

theorem States.sorts_subst {Γ Δ : Scope} (θ : Subst k Γ Δ) :
    (Ss : States k Δ) → (j : Nat) → (Ss.subst θ).sorts j = Ss.sorts j
  | .nil, _ => rfl
  | .cons .., 0 => rfl
  | .cons _ _ _ Ss, j + 1 => States.sorts_subst θ Ss j

theorem States.sorts_substLevels {k' : Nat} {Γ : Scope} (ls' : Fin k → Level k') :
    (Ss : States k Γ) → (j : Nat) →
      (Ss.substLevels ls').sorts j = (Ss.sorts j).map (Universe.substLevels ls')
  | .nil, _ => rfl
  | .cons .., 0 => rfl
  | .cons _ _ _ Ss, j + 1 => States.sorts_substLevels ls' Ss j

theorem DestructorBranches.get_subst {Γ Δ : Scope} (θ : Subst k Γ Δ) :
    {vs : DestructorBranches k Δ} → {i n m a : Nat} →
    {v : Term k (((Δ.extend n).extend m).extend a)} →
      vs.get i = some ⟨n, m, a, v⟩ →
        (vs.subst θ).get i =
          some ⟨n, m, a, v.subst (Subst.liftN a (Subst.liftN m (Subst.liftN n θ)))⟩
  | .nil, _, _, _, _, _, h => nomatch h
  | .cons .., 0, _, _, _, _, h => by cases h; rfl
  | .cons _ _ _ _ vs, _ + 1, _, _, _, _, h => DestructorBranches.get_subst θ (vs := vs) h

theorem DestructorBranches.get_substLevels {k' : Nat} (ls' : Fin k → Level k') {Γ : Scope} :
    {vs : DestructorBranches k Γ} → {i n m a : Nat} →
    {v : Term k' (((Γ.extend n).extend m).extend a)} →
      (vs.substLevels ls').get i = some ⟨n, m, a, v⟩ →
        ∃ v₀, vs.get i = some ⟨n, m, a, v₀⟩ ∧ v = v₀.substLevels ls'
  | .nil, _, _, _, _, _, h => nomatch h
  | .cons .., 0, _, _, _, _, h => by cases h; exact ⟨_, rfl, rfl⟩
  | .cons _ _ _ _ vs, _ + 1, _, _, _, _, h => DestructorBranches.get_substLevels ls' (vs := vs) h

theorem DestructorBranches.get_substLevels_of {k' : Nat} (ls' : Fin k → Level k') {Γ : Scope} :
    {vs : DestructorBranches k Γ} → {i n m a : Nat} →
    {v : Term k (((Γ.extend n).extend m).extend a)} →
      vs.get i = some ⟨n, m, a, v⟩ → (vs.substLevels ls').get i = some ⟨n, m, a, v.substLevels ls'⟩
  | .nil, _, _, _, _, _, h => nomatch h
  | .cons .., 0, _, _, _, _, h => by cases h; rfl
  | .cons _ _ _ _ vs, _ + 1, _, _, _, _, h => DestructorBranches.get_substLevels_of ls' (vs := vs) h

theorem DestructorBranches.get_subst_inv {Γ Δ : Scope} (θ : Subst k Γ Δ) :
    {vs : DestructorBranches k Δ} → {i n m a : Nat} →
    {v : Term k (((Γ.extend n).extend m).extend a)} →
      (vs.subst θ).get i = some ⟨n, m, a, v⟩ →
        ∃ v₀, vs.get i = some ⟨n, m, a, v₀⟩ ∧
          v = v₀.subst (Subst.liftN a (Subst.liftN m (Subst.liftN n θ)))
  | .nil, _, _, _, _, _, h => nomatch h
  | .cons .., 0, _, _, _, _, h => by cases h; exact ⟨_, rfl, rfl⟩
  | .cons _ _ _ _ vs, _ + 1, _, _, _, _, h => DestructorBranches.get_subst_inv θ (vs := vs) h

theorem DestructorBranches.length_subst {Γ Δ : Scope} (θ : Subst k Γ Δ) :
    (vs : DestructorBranches k Δ) → (vs.subst θ).length = vs.length
  | .nil => rfl
  | .cons _ _ _ _ vs => congrArg (· + 1) (DestructorBranches.length_subst θ vs)

theorem DestructorBranches.length_substLevels {k' : Nat} (ls' : Fin k → Level k') {Γ : Scope} :
    (vs : DestructorBranches k Γ) → (vs.substLevels ls').length = vs.length
  | .nil => rfl
  | .cons _ _ _ _ vs => congrArg (· + 1) (DestructorBranches.length_substLevels ls' vs)

theorem Terms.get_subst {Γ Δ : Scope} (θ : Subst k Γ Δ) :
    {ts : Terms k Δ} → {j : Nat} → {t : Term k Δ} → ts.get j = some t →
      (ts.subst θ).get j = some (t.subst θ)
  | .nil, _, _, h => nomatch h
  | .cons .., 0, _, h => by cases h; rfl
  | .cons _ ts, _ + 1, _, h => Terms.get_subst θ (ts := ts) h

theorem Terms.get_subst_inv {Γ Δ : Scope} (θ : Subst k Γ Δ) :
    {ts : Terms k Δ} → {j : Nat} → {t : Term k Γ} → (ts.subst θ).get j = some t →
      ∃ t₀, ts.get j = some t₀ ∧ t = t₀.subst θ
  | .nil, _, _, h => nomatch h
  | .cons .., 0, _, h => by cases h; exact ⟨_, rfl, rfl⟩
  | .cons _ ts, _ + 1, _, h => Terms.get_subst_inv θ (ts := ts) h

theorem Terms.length_subst {Γ Δ : Scope} (θ : Subst k Γ Δ) :
    (ts : Terms k Δ) → (ts.subst θ).length = ts.length
  | .nil => rfl
  | .cons _ ts => congrArg (· + 1) (Terms.length_subst θ ts)

theorem Terms.get_substLevels_of {k' : Nat} (ls' : Fin k → Level k') {Γ : Scope} :
    {ts : Terms k Γ} → {j : Nat} → {t : Term k Γ} → ts.get j = some t →
      (ts.substLevels ls').get j = some (t.substLevels ls')
  | .nil, _, _, h => nomatch h
  | .cons .., 0, _, h => by cases h; rfl
  | .cons _ ts, _ + 1, _, h => Terms.get_substLevels_of ls' (ts := ts) h

theorem Terms.get_substLevels {k' : Nat} (ls' : Fin k → Level k') {Γ : Scope} :
    {ts : Terms k Γ} → {j : Nat} → {t : Term k' Γ} → (ts.substLevels ls').get j = some t →
      ∃ t₀, ts.get j = some t₀ ∧ t = t₀.substLevels ls'
  | .nil, _, _, h => nomatch h
  | .cons .., 0, _, h => by cases h; exact ⟨_, rfl, rfl⟩
  | .cons _ ts, _ + 1, _, h => Terms.get_substLevels ls' (ts := ts) h

theorem Terms.length_substLevels {k' : Nat} (ls' : Fin k → Level k') {Γ : Scope} :
    (ts : Terms k Γ) → (ts.substLevels ls').length = ts.length
  | .nil => rfl
  | .cons _ ts => congrArg (· + 1) (Terms.length_substLevels ls' ts)

/-! ## Motives at a Constructor

The motive at a constructor applied to the new variables of its fields is the type of the branch of
the constructor. -/

/-- `C[T.c(x̄) / z]`: the motive `C`, over the term `z` it eliminates, at the constructor `c` of the
instance `T = D.{s̄; l̄; p̄} ā` applied to the new variables `x̄` of its fields, whose entries have
the parameters `fs`, the type of the branch of `c`. -/
def Term.atCtor {Γ Δ : Scope} (C : Term k (.var :: Γ)) (D : Name) (qs : List Quality)
    (ls : List (Level k)) (ps : List Grade) (as : InstanceArgs k Γ Δ) (c : Name)
    (fs : List Parameter) : Term k (Γ.extend fs.length) :=
  (C.rename (Ren.lift (Ren.weakenN fs.length))).subst₀
    (Subst₀.single (.ctor D qs ls ps (as.rename (Ren.weakenN fs.length)) c (Args.bound fs).terms))

theorem Term.atCtor_instantiate {Γ Δ : Scope} (C : Term k (.var :: Γ)) (D : Name)
    (qs : List Quality) (ls : List (Level k)) (ps : List Grade) (as : InstanceArgs k Γ Δ) (c : Name)
    {fs : List Parameter} (ts : Args k Γ fs) :
    (C.atCtor D qs ls ps as c fs).instantiate ts =
      C.subst₀ (Subst₀.single (.ctor D qs ls ps as c ts.terms)) := by
  rw [Term.instantiate_eq_subst₀, Term.atCtor, Term.subst₀_subst₀_of (fun _ => rfl),
    Term.subst₀_rename_of]
  intro _ x
  cases x with
  | zero =>
    show Val.term ((Term.ctor D qs ls ps (as.rename (Ren.weakenN fs.length)) c
      (Args.bound fs).terms).subst₀ ts.toSubst₀) = _
    rw [Term.subst₀, InstanceArgs.subst₀_rename_of (α := Ren.weakenN fs.length) (σ' := Subst₀.id)
        (fun y => Args.toSubst₀_weakenN ts y),
      InstanceArgs.subst₀_id_of (σ := Subst₀.id) (fun _ => rfl), ← Args.terms_subst₀,
      Args.bound_toSubst₀]
    rfl
  | succ y => exact Args.toSubst₀_weakenN ts y

theorem Term.atCtor_subst {Γ Γ' Δ : Scope} (θ : Subst k Γ' Γ) (C : Term k (.var :: Γ)) (D : Name)
    (qs : List Quality) (ls : List (Level k)) (ps : List Grade) (as : InstanceArgs k Γ Δ) (c : Name)
    (fs : List Parameter) :
    (C.atCtor D qs ls ps as c fs).subst (Subst.liftN fs.length θ) =
      (C.subst (Subst.lift θ)).atCtor D qs ls ps (as.subst θ) c fs := by
  rw [Term.atCtor, Term.atCtor, Term.subst_subst₀_of (Subst₀.Swaps.single _ _)]
  congr 1
  · have hX : (Term.ctor D qs ls ps (as.rename (Ren.weakenN fs.length)) c
          (Args.bound fs).terms).subst (Subst.liftN fs.length θ) =
        Term.ctor D qs ls ps ((as.subst θ).rename (Ren.weakenN fs.length)) c
          (Args.bound fs).terms := by
      rw [Term.subst, ← Args.terms_subst, Args.bound_subst,
        InstanceArgs.subst_rename_of (fun _ => rfl),
        InstanceArgs.rename_subst_of (θ' := fun y => Subst.liftN fs.length θ (y.weakenN fs.length))
          fun y => (Subst.liftN_weakenN _ θ y).symm]
      rfl
    rw [hX]
  · rw [Term.subst_rename_of (fun _ => rfl), Term.rename_subst_of (fun _ => rfl)]
    refine congrArg (fun θ' : Subst k _ _ => Term.subst θ' C) ?_
    funext _ x
    cases x with
    | zero => rfl
    | succ y =>
      show ((Subst.liftN fs.length θ) (y.weakenN fs.length)).rename (Ren.liftN _ Ren.weaken) =
        ((θ y).rename (Ren.liftN _ Ren.weaken)).rename (Ren.liftN _ (Ren.lift (Ren.weakenN _)))
      rw [Subst.liftN_weakenN, Term.rename_rename_of (Ren.liftN_comp_of _ fun _ => rfl),
        Term.rename_rename_of (Ren.liftN_comp_of _ fun _ => rfl)]
      rfl

theorem Term.atCtor_substLevels {k' : Nat} (ls' : Fin k → Level k') {Γ Δ : Scope}
    (C : Term k (.var :: Γ)) (D : Name) (qs : List Quality) (ls : List (Level k)) (ps : List Grade)
    (as : InstanceArgs k Γ Δ) (c : Name) (fs : List Parameter) :
    (C.atCtor D qs ls ps as c fs).substLevels ls' =
      (C.substLevels ls').atCtor D qs (ls.map (Level.subst ls')) ps (as.substLevels ls') c fs := by
  rw [Term.atCtor, Term.atCtor, Term.substLevels_subst₀_single, Term.substLevels_rename]
  congr 2
  rw [Term.substLevels, InstanceArgs.substLevels_rename, ← Args.terms_substLevels,
    Args.substLevels_bound]

theorem Term.atCtor_rename_weaken {Γ Δ : Scope} (C : Term k Γ) (D : Name) (qs : List Quality)
    (ls : List (Level k)) (ps : List Grade) (as : InstanceArgs k Γ Δ) (c : Name)
    (fs : List Parameter) :
    (C.rename Ren.weaken).atCtor D qs ls ps as c fs = C.rename (Ren.weakenN fs.length) := by
  rw [Term.atCtor, Term.rename_rename_of (α₁ := Ren.lift (Ren.weakenN fs.length))
    (α₂ := Ren.weaken) (α₃ := fun x => .succ (Ren.weakenN fs.length x)) (fun _ => rfl),
    Term.subst₀_rename_of (α := fun x => .succ (Ren.weakenN fs.length x))
      (σ' := fun x => .var (Ren.weakenN fs.length x)) (fun _ => rfl)]
  exact Term.subst₀_eq_rename_of (fun _ => rfl) C

/-! ## Recursors at a Variable

The recursor on a new variable, over the new variables of the parameters that vary, gives the
recursive result of a term of a type of the block. -/

theorem InstanceArgs.toSubst_boundVarying_of_lt {Γ Δ : Scope} (n : Nat)
    (as : InstanceArgs k Γ (Δ.extend n)) {e : Scope.Entry} (x : Var (Δ.extend n) e)
    (hx : x.level < Δ.length) : (as.boundVarying n).toSubst x =
      (as.toSubst x).rename (Ren.liftN e.params.length (Ren.weakenN _)) := by
  rw [InstanceArgs.boundVarying, ← InstanceArgs.uniform_rename,
    InstanceArgs.toSubst_uniform_withVarying _ _ x hx, InstanceArgs.toSubst_rename]

theorem InstanceArgs.boundVarying_subst {Γ Δ Ξ : Scope} (θ : Subst k Γ Δ) (n : Nat)
    (as : InstanceArgs k Δ (Ξ.extend n)) :
    (as.boundVarying n).subst (Subst.liftN _ θ) = (as.subst θ).boundVarying n := by
  rw [InstanceArgs.boundVarying, InstanceArgs.boundVarying, InstanceArgs.withVarying_subst,
    Args.bound_subst, InstanceArgs.uniform_subst,
    InstanceArgs.subst_rename_of (α := Ren.weakenN _)
      (θ' := fun x => (θ x).rename (Ren.liftN _ (Ren.weakenN _)))
      (fun x => Subst.liftN_weakenN _ θ x),
    InstanceArgs.rename_subst_of (α := Ren.weakenN _) (θ := θ) (fun _ => rfl)]

/-- A substitution under `n + 1` new variables commutes with skipping the last of them. -/
theorem Subst.liftN_weakenTop : {Γ Δ : Scope} → (θ : Subst k Γ Δ) → (n : Nat) →
    ∀ {a : Scope.Entry} (x : Var (Δ.extend n) a),
      Subst.liftN (n + 1) θ (Ren.weakenTop n x) =
        (Subst.liftN n θ x).rename (Ren.liftN a.params.length (Ren.weakenTop n))
  | _, _, _, 0, _, _ => rfl
  | Γ, Δ, θ, n + 1, _, x => Subst.liftN_weakenTop (Γ := .var :: Γ) (Δ := .var :: Δ)
    (Subst.lift θ) n x

/-- A substitution under `n + 1` new variables keeps the last of them. -/
theorem Subst.liftN_top : {Γ Δ : Scope} → (θ : Subst k Γ Δ) → (n : Nat) →
    Subst.liftN (n + 1) θ (Var.top n) = Var.eta (Var.top n)
  | _, _, _, 0 => rfl
  | Γ, Δ, θ, n + 1 => Subst.liftN_top (Γ := .var :: Γ) (Δ := .var :: Δ) (Subst.lift θ) n

theorem InstanceArgs.boundVarying_substLevels {k' : Nat} {Γ Ξ : Scope} (ls' : Fin k → Level k')
    (n : Nat) (as : InstanceArgs k Γ (Ξ.extend n)) :
    (as.boundVarying n).substLevels ls' = (as.substLevels ls').boundVarying n := by
  rw [InstanceArgs.boundVarying, InstanceArgs.boundVarying, InstanceArgs.withVarying_substLevels,
    Args.bound_substLevels, InstanceArgs.uniform_substLevels, InstanceArgs.substLevels_rename]

/-- A type of a block at an instance, at instantiated levels, is the type at the instance whose
levels are instantiated and at the instantiated arguments. -/
theorem TypeDeclaration.AsMany.typeAt_substLevels {k' : Nat} {Γ : Scope} {decl : TypeDeclaration}
    {qs : List Quality} {ls : List (Level k)} {ps : List Grade} (hI : decl.AsMany qs ls ps)
    (ls' : Fin k → Level k') (D : Name) (as : InstanceArgs k Γ decl.scope) :
    (hI.typeAt D as).substLevels ls' = (hI.substLevels ls').typeAt D (as.substLevels ls') := by
  rw [TypeDeclaration.AsMany.typeAt, Term.substLevels, InstanceArgs.boundVarying_substLevels]

theorem InstanceArgs.boundVarying_toSubst₀ {Γ Ξ : Scope} (n : Nat)
    (as : InstanceArgs k Γ (Ξ.extend n))
    (bs : Args k Γ (List.replicate n (⟨.zero, .zero⟩ : Parameter))) :
    (as.boundVarying n).subst₀ bs.toSubst₀ = (as.uniform n).withVarying bs := by
  rw [InstanceArgs.boundVarying, InstanceArgs.withVarying_subst₀, Args.bound_toSubst₀,
    InstanceArgs.subst₀_rename_of (α := Ren.weakenN _) (σ' := Subst₀.id)
      (fun y => Args.toSubst₀_weakenN bs y),
    InstanceArgs.subst₀_id_of (σ := Subst₀.id) (fun _ => rfl)]

/-- The parameters that vary of a block at uniform arguments substituted are these parameters
substituted. -/
theorem TypeDeclaration.varyingTelescope_subst {Γ Δ : Scope} (θ : Subst k Γ Δ)
    (decl : TypeDeclaration) (I : Instance decl.sorts decl.grades) (ls : Fin decl.levels → Level k)
    (as : InstanceArgs k Δ decl.scope) :
    (decl.varyingTelescope I ls as).subst θ = decl.varyingTelescope I ls (as.subst θ) := by
  unfold TypeDeclaration.varyingTelescope
  refine Telescope.subst_subst_of (fun x => ?_) _
  rw [InstanceArgs.uniform_subst]
  exact InstanceArgs.toSubst_subst θ _ x

/-- The parameters that vary of a block at an instance, at uniform arguments substituted, are these
parameters substituted. -/
theorem TypeDeclaration.AsMany.varyingTelescope_subst {Γ Δ : Scope} {decl : TypeDeclaration}
    {qs : List Quality} {ls : List (Level k)} {ps : List Grade} (hI : decl.AsMany qs ls ps)
    (θ : Subst k Γ Δ) (as : InstanceArgs k Δ decl.scope) :
    (hI.varyingTelescope as).subst θ = hI.varyingTelescope (as.subst θ) :=
  TypeDeclaration.varyingTelescope_subst θ decl hI.inst hI.levelSubst as

/-- A type of a block at an instance, at uniform arguments substituted, is this type substituted
under the parameters that vary. -/
theorem TypeDeclaration.AsMany.typeAt_subst {Γ Δ : Scope} {decl : TypeDeclaration}
    {qs : List Quality} {ls : List (Level k)} {ps : List Grade} (hI : decl.AsMany qs ls ps)
    (θ : Subst k Γ Δ) (D : Name) (as : InstanceArgs k Δ decl.scope) :
    (hI.typeAt D as).subst (Subst.liftN decl.varyingParams.length θ) =
      hI.typeAt D (as.subst θ) := by
  rw [TypeDeclaration.AsMany.typeAt, TypeDeclaration.AsMany.typeAt, Term.subst,
    InstanceArgs.boundVarying_subst]

theorem TypeDeclaration.varyingTelescope_rename {Γ Δ : Scope} (decl : TypeDeclaration)
    (α : Ren Γ Δ) (I : Instance decl.sorts decl.grades) (ls : Fin decl.levels → Level k)
    (as : InstanceArgs k Δ decl.scope) :
    (decl.varyingTelescope I ls as).rename α = decl.varyingTelescope I ls (as.rename α) := by
  rw [Telescope.rename_eq_subst, TypeDeclaration.varyingTelescope_subst,
    ← InstanceArgs.rename_eq_subst]

/-- The parameters that vary of a block at uniform arguments, at instantiated levels, are these
parameters at the levels and at the arguments instantiated. -/
theorem TypeDeclaration.varyingTelescope_substLevels {k' : Nat} {Γ : Scope}
    (ls' : Fin k → Level k') (decl : TypeDeclaration) (I : Instance decl.sorts decl.grades)
    (ls : Fin decl.levels → Level k) (as : InstanceArgs k Γ decl.scope) :
    (decl.varyingTelescope I ls as).substLevels ls' =
      decl.varyingTelescope I (fun i => (ls i).subst ls') (as.substLevels ls') := by
  unfold TypeDeclaration.varyingTelescope
  rw [Telescope.substLevels_subst_of (fun x => ?_), Telescope.substLevels_substLevels]
  rw [InstanceArgs.uniform_substLevels]
  exact InstanceArgs.toSubst_substLevels ls' _ x

/-- The substitution of the first order by arguments commutes with the instantiation of the levels,
which it gives to the arguments. -/
private theorem Args.toSubst₀_substLevels {k' : Nat} {Γ : Scope} (ls' : Fin k → Level k') :
    {ps : List Parameter} → (ts : Args k Γ ps) → ∀ {a} (x : Var (Γ.extend ps.length) a),
      (ts.toSubst₀ x).substLevels ls' = (ts.substLevels ls').toSubst₀ x
  | [], .nil, _, _ => rfl
  | _ :: ps, .cons t ts, _, x => by
    show ((Subst₀.liftN ps.length (Subst₀.single t) x).subst₀ ts.toSubst₀).substLevels ls' =
      (Subst₀.liftN ps.length (Subst₀.single (t.substLevels ls')) x).subst₀
        (ts.substLevels ls').toSubst₀
    rw [← Subst₀.liftN_substLevels_of ps.length (σ := Subst₀.single t)
      (σ' := Subst₀.single (t.substLevels ls')) (fun x => by cases x <;> rfl) x]
    cases Subst₀.liftN ps.length (Subst₀.single t) x with
    | var y => exact Args.toSubst₀_substLevels ls' ts y
    | term u =>
      exact congrArg Val.term (Term.substLevels_subst₀_of (Args.toSubst₀_substLevels ls' ts) u)

/-- A telescope at arguments, at instantiated levels, is the telescope at these levels at the
arguments at these levels. -/
theorem Telescope.substLevels_subst₀_toSubst₀ {k' : Nat} {Γ : Scope} {ps ps' : List Parameter}
    (ls' : Fin k → Level k') (S : Telescope k (Γ.extend ps.length) ps') (ts : Args k Γ ps) :
    (S.subst₀ ts.toSubst₀).substLevels ls' =
      (S.substLevels ls').subst₀ (ts.substLevels ls').toSubst₀ :=
  Telescope.substLevels_subst₀_of (Args.toSubst₀_substLevels ls' ts) S

/-- A telescope at arguments, substituted, is the telescope substituted under the variables of the
arguments, at the arguments substituted. -/
theorem Telescope.subst_subst₀_toSubst₀ {Γ Δ : Scope} {ps' : List Parameter} (θ : Subst k Γ Δ) :
    {ps : List Parameter} → (ts : Args k Δ ps) → (S : Telescope k (Δ.extend ps.length) ps') →
      (S.subst₀ ts.toSubst₀).subst θ =
        (S.subst (Subst.liftN ps.length θ)).subst₀ (ts.subst θ).toSubst₀
  | [], .nil, S =>
    (congrArg (Telescope.subst θ) (Telescope.subst₀_id_of (fun _ => rfl) S)).trans
      (Telescope.subst₀_id_of (fun _ => rfl) _).symm
  | _ :: ps, .cons t ts, S =>
    (congrArg (Telescope.subst θ) (Telescope.subst₀_subst₀_of
      (σ := Subst₀.liftN ps.length (Subst₀.single t)) (τ := ts.toSubst₀)
        (fun _ => rfl) S).symm).trans
      ((Telescope.subst_subst₀_toSubst₀ θ ts _).trans
        ((congrArg (Telescope.subst₀ (ts.subst θ).toSubst₀) (Telescope.subst_subst₀_of
          (Subst₀.Swaps.liftN ps.length (Subst₀.Swaps.single t θ)) S)).trans
          (Telescope.subst₀_subst₀_of (fun _ => rfl) _)))

/-- A context extended by the parameters that vary of a block, at instantiated levels, is the
context at these levels extended by these parameters at the levels and at the arguments
instantiated. -/
theorem Context.substLevels_append_varyingTelescope {k' : Nat} {Γ : Scope}
    (ls' : Fin k → Level k') (ctx : Context k Γ) {decl : TypeDeclaration} {qs : List Quality}
    {ls : List (Level k)} {ps : List Grade} (hI : decl.AsMany qs ls ps)
    (as : InstanceArgs k Γ decl.scope) :
    (ctx.append (hI.varyingTelescope as)).substLevels ls' =
      (ctx.substLevels ls').append
        ((hI.substLevels ls').varyingTelescope (as.substLevels ls')) := by
  rw [Context.substLevels_append, TypeDeclaration.varyingTelescope_substLevels,
    ← Level.getFin_map_subst ls' ls hI.levels]

theorem Telescope.subst_snocNames_weakenBy {Γ Δ : Scope} {e : Scope.Entry} {ps : List Parameter}
    (θ : Subst k Γ Δ) (f : Name → Term k (Γ.extend e.params.length)) (names : List Name)
    (Θ : Telescope k Δ ps) :
    (Θ.rename (Ren.weakenBy e names.length)).subst (Subst.snocNames θ f names) = Θ.subst θ :=
  Telescope.subst_rename_of (fun y => Subst.snocNames_weakenBy θ f names y) Θ

theorem Context.blockVariables_substLevels {k' : Nat} {Γ : Scope} {ps : List Parameter}
    (ls' : Fin k → Level k') (ctx : Context k Γ) (Θ : Telescope k Γ ps) (κ : Universe k) :
    (n : Nat) → (ctx.blockVariables Θ κ n).substLevels ls' =
      (ctx.substLevels ls').blockVariables (Θ.substLevels ls') (κ.substLevels ls') n
  | 0 => rfl
  | n + 1 => by
    show Context.secondOrder ((ctx.blockVariables Θ κ n).substLevels ls')
      ((Θ.rename (Ren.weakenBy _ n)).substLevels ls') ((Term.sort κ).substLevels ls') _ = _
    rw [Context.blockVariables_substLevels ls' ctx Θ κ n, Telescope.substLevels_rename]
    rfl

/-- `w̄ z. rec_{r; ς; χ} D.{s̄; l̄; p̄} (ā_u, w̄) z return C̄ : κ with ū`: the recursor of the
instance `D.{s̄; l̄; p̄} ā` at the new variables `w̄` of its `n` parameters that vary, on a new
variable `z`, the recursive result `ℱ(D, w̄, z)` of a term `z` of the type `D` of the block that the
computation of a recursor gives. -/
def Term.recursorAt {Γ Δ : Scope} {n : Nat} (r ς χ : Grade) (qs : List Quality)
    (ls : List (Level k)) (ps : List Grade) (as : InstanceArgs k Γ (Δ.extend n)) (κ : Universe k)
    (Cs : Motives k Γ) (us : Branches k Γ) (D : Name) :
    Term k ((Γ.extend (List.replicate n (⟨.zero, .zero⟩ : Parameter)).length).extend 1) :=
  .recursor r ς χ D qs ls ps ((as.boundVarying n).rename Ren.weaken) (.var .zero .nil) κ
    ((Cs.rename (Ren.weakenN _)).rename Ren.weaken) ((us.rename (Ren.weakenN _)).rename Ren.weaken)

/-- The recursive result of a recursor reads only the uniform arguments of its instance. -/
theorem Term.recursorAt_of_uniform {Γ Δ : Scope} {n : Nat} (r ς χ : Grade) (qs : List Quality)
    (ls : List (Level k)) (ps : List Grade) {as as' : InstanceArgs k Γ (Δ.extend n)}
    (κ : Universe k) (Cs : Motives k Γ) (us : Branches k Γ) (h : as.uniform n = as'.uniform n) :
    Term.recursorAt r ς χ qs ls ps as κ Cs us = Term.recursorAt r ς χ qs ls ps as' κ Cs us := by
  unfold Term.recursorAt
  rw [InstanceArgs.boundVarying_of_uniform h]

theorem Term.recursorAt_motiveAt {Γ Δ : Scope} {n : Nat} (r ς χ : Grade) (qs : List Quality)
    (ls : List (Level k)) (ps : List Grade) (as : InstanceArgs k Γ (Δ.extend n)) (κ : Universe k)
    (Cs : Motives k Γ) (us : Branches k Γ) (D : Name)
    (bs : Args k Γ (List.replicate n (⟨.zero, .zero⟩ : Parameter))) (t : Term k Γ) :
    (Term.recursorAt r ς χ qs ls ps as κ Cs us D).motiveAt bs t =
      .recursor r ς χ D qs ls ps ((as.uniform n).withVarying bs) t κ Cs us := by
  have h₁ : ∀ {a} (y : Var (Γ.extend (List.replicate n (⟨.zero, .zero⟩ : Parameter)).length) a),
      Subst₀.single (t.rename (Ren.weakenN _)) (Ren.weaken y) = Subst₀.id y := fun _ => rfl
  have h₂ : ∀ {a} (y : Var Γ a), bs.toSubst₀ (Ren.weakenN _ y) = Subst₀.id y :=
    fun y => Args.toSubst₀_weakenN bs y
  rw [Term.motiveAt, Term.instantiate_eq_subst₀, Term.recursorAt]
  simp only [Term.subst₀]
  erw [InstanceArgs.subst₀_rename_of (σ' := Subst₀.id) h₁,
    InstanceArgs.subst₀_id_of (σ := Subst₀.id) (fun _ => rfl),
    Motives.subst₀_rename_of (σ' := Subst₀.id) h₁,
    Motives.subst₀_id_of (σ := Subst₀.id) (fun _ => rfl),
    Branches.subst₀_rename_of (σ' := Subst₀.id) h₁,
    Branches.subst₀_id_of (σ := Subst₀.id) (fun _ => rfl),
    Motives.subst₀_rename_of (σ' := Subst₀.id) h₂,
    Motives.subst₀_id_of (σ := Subst₀.id) (fun _ => rfl),
    Branches.subst₀_rename_of (σ' := Subst₀.id) h₂,
    Branches.subst₀_id_of (σ := Subst₀.id) (fun _ => rfl),
    InstanceArgs.boundVarying_toSubst₀]
  congr 1
  show ((t.rename (Ren.weakenN _)).subst₀ bs.toSubst₀) = t
  rw [Term.subst₀_rename_of (σ' := Subst₀.id) h₂, Term.subst₀_id]

theorem Term.recursorAt_subst {Γ Δ Ξ : Scope} {n : Nat} (θ : Subst k Γ Δ) (r ς χ : Grade)
    (qs : List Quality) (ls : List (Level k)) (ps : List Grade)
    (as : InstanceArgs k Δ (Ξ.extend n)) (κ : Universe k) (Cs : Motives k Δ) (us : Branches k Δ)
    (D : Name) :
    (Term.recursorAt r ς χ qs ls ps as κ Cs us D).subst (Subst.lift (Subst.liftN _ θ)) =
      Term.recursorAt r ς χ qs ls ps (as.subst θ) κ (Cs.subst θ) (us.subst θ) D := by
  let m := (List.replicate n (⟨.zero, .zero⟩ : Parameter)).length
  let L : Subst k ((Γ.extend m).extend 1) ((Δ.extend m).extend 1) := Subst.lift (Subst.liftN m θ)
  let θ' : Subst k ((Γ.extend m).extend 1) Δ := fun x =>
    ((θ x).rename (Ren.liftN _ (Ren.weakenN m))).rename (Ren.liftN _ Ren.weaken)
  have h : ∀ {a} (x : Var Δ a), L (Ren.weaken (Ren.weakenN m x)) = θ' x :=
    fun x => by
      show ((Subst.liftN m θ) (Ren.weakenN m x)).rename (Ren.liftN _ Ren.weaken) = _
      exact congrArg (Term.rename (Ren.liftN _ Ren.weaken)) (Subst.liftN_weakenN m θ x)
  have hC : ((Cs.rename (Ren.weakenN m)).rename Ren.weaken).subst L =
      ((Cs.subst θ).rename (Ren.weakenN m)).rename Ren.weaken := by
    rw [Motives.rename_rename_of (α₃ := fun x => Ren.weaken (Ren.weakenN m x)) (fun _ => rfl)]
    refine (Motives.subst_rename_of (α := fun x => Ren.weaken (Ren.weakenN m x)) (θ' := θ') h
      Cs).trans ?_
    rw [Motives.rename_subst_of (fun _ => rfl), Motives.rename_subst_of (fun _ => rfl)]
    rfl
  have hu : ((us.rename (Ren.weakenN m)).rename Ren.weaken).subst L =
      ((us.subst θ).rename (Ren.weakenN m)).rename Ren.weaken := by
    rw [Branches.rename_rename_of (α₃ := fun x => Ren.weaken (Ren.weakenN m x)) (fun _ => rfl)]
    refine (Branches.subst_rename_of (α := fun x => Ren.weaken (Ren.weakenN m x)) (θ' := θ') h
      us).trans ?_
    rw [Branches.rename_subst_of (fun _ => rfl), Branches.rename_subst_of (fun _ => rfl)]
    rfl
  have ha : ((as.boundVarying n).rename Ren.weaken).subst L =
      ((as.subst θ).boundVarying n).rename Ren.weaken := by
    refine (InstanceArgs.subst_rename_of (α := Ren.weaken) (θ' := fun x => L (Ren.weaken x))
      (fun _ => rfl) _).trans ?_
    rw [← InstanceArgs.boundVarying_subst, InstanceArgs.rename_subst_of (fun _ => rfl)]
    rfl
  simp only [Term.recursorAt, Term.subst]
  erw [ha, hC, hu]
  rfl

theorem Term.recursorAt_substLevels {k' : Nat} {Γ Δ : Scope} {n : Nat} (ls' : Fin k → Level k')
    (r ς χ : Grade) (qs : List Quality) (ls : List (Level k)) (ps : List Grade)
    (as : InstanceArgs k Γ (Δ.extend n)) (κ : Universe k) (Cs : Motives k Γ) (us : Branches k Γ)
    (D : Name) :
    (Term.recursorAt r ς χ qs ls ps as κ Cs us D).substLevels ls' =
      Term.recursorAt r ς χ qs (ls.map (Level.subst ls')) ps (as.substLevels ls')
        (κ.substLevels ls') (Cs.substLevels ls') (us.substLevels ls') D := by
  simp only [Term.recursorAt, Term.substLevels, Args.substLevels]
  erw [InstanceArgs.substLevels_rename, InstanceArgs.boundVarying_substLevels,
    Motives.substLevels_rename, Motives.substLevels_rename, Branches.substLevels_rename,
    Branches.substLevels_rename]

/-! ## Observations

The observations of a term by the destructors before a position replace these destructors in the
scope of the telescope and of the result of the destructor at the position. -/

theorem Term.observation_subst {Γ Δ Ξ : Scope} (θ : Subst k Γ Δ) (D : Name) (qs : List Quality)
    (ls : List (Level k)) (ps : List Grade) (as : InstanceArgs k Δ Ξ) (t : Term k Δ) (d : Name)
    (ps' : List Parameter) :
    (t.observation D qs ls ps as d ps').subst (Subst.liftN ps'.length θ) =
      (t.subst θ).observation D qs ls ps (as.subst θ) d ps' := by
  have h : ∀ {a} (x : Var Δ a), Subst.liftN ps'.length θ (Ren.weakenN ps'.length x) =
      (θ x).rename (Ren.liftN a.params.length (Ren.weakenN ps'.length)) :=
    fun x => Subst.liftN_weakenN _ θ x
  simp only [Term.observation, Term.subst, ← Args.terms_subst, Args.bound_subst]
  rw [Term.subst_rename_of h, InstanceArgs.subst_rename_of h,
    Term.rename_subst_of (fun _ => rfl), InstanceArgs.rename_subst_of (fun _ => rfl)]

theorem Term.observation_rename {Γ Δ Ξ : Scope} (α : Ren Γ Δ) (D : Name) (qs : List Quality)
    (ls : List (Level k)) (ps : List Grade) (as : InstanceArgs k Δ Ξ) (t : Term k Δ) (d : Name)
    (ps' : List Parameter) :
    (t.observation D qs ls ps as d ps').rename (Ren.liftN ps'.length α) =
      (t.rename α).observation D qs ls ps (as.rename α) d ps' := by
  rw [Term.rename_eq_subst_of (θ := Subst.liftN ps'.length (Ren.toSubst α))
      (Subst.liftN_eta_of ps'.length (fun _ => rfl)),
    Term.observation_subst, ← Term.rename_eq_subst, ← InstanceArgs.rename_eq_subst]

theorem Term.observation_instantiate {Γ Δ : Scope} (D : Name) (qs : List Quality)
    (ls : List (Level k)) (ps : List Grade) (as : InstanceArgs k Γ Δ) (t : Term k Γ) (d : Name)
    {ps' : List Parameter} (ts : Args k Γ ps') :
    (t.observation D qs ls ps as d ps').instantiate ts = .obs D qs ls ps as t d ts.terms := by
  rw [Term.instantiate_eq_subst₀, Term.observation, Term.subst₀,
    InstanceArgs.subst₀_rename_of (α := Ren.weakenN ps'.length) (σ' := Subst₀.id)
      (fun y => Args.toSubst₀_weakenN ts y),
    InstanceArgs.subst₀_id_of (σ := Subst₀.id) (fun _ => rfl),
    Term.subst₀_rename_of (α := Ren.weakenN ps'.length) (σ' := Subst₀.id)
      (fun y => Args.toSubst₀_weakenN ts y),
    Term.subst₀_id, ← Args.terms_subst₀, Args.bound_toSubst₀]

/-- A position of a destructor in destructors, at instantiated levels. -/
def Destructors.Pos.substLevels {k' : Nat} (ls' : Fin k → Level k') {d : Name} {p q ς : Grade}
    {ps : List Parameter} :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors k Γ ns} → {Ξ : Scope} →
      {Θ : Telescope k Ξ ps} → {B : Term k (Ξ.extend ps.length)} →
      {ψ : ResultOwnership Grade ps.length} → Destructors.Pos d p q ς ds Ξ Θ B ψ →
        Destructors.Pos d p q ς (ds.substLevels ls') Ξ (Θ.substLevels ls') (B.substLevels ls') ψ
  | _, _, _, _, _, _, _, .here => .here
  | _, _, _, _, _, _, _, .there h => .there (h.substLevels ls')

/-- Each position of destructors at instantiated levels is the instantiation of a position of the
destructors. -/
@[elab_as_elim]
theorem Destructors.Pos.substLevels_rec {k k' : Nat} (L : Fin k → Level k') {d : Name}
    {p q ς : Grade} {ps : List Parameter} :
    {Γ : Scope} → {ns : List Name} → (ds : Destructors k Γ ns) →
    {motive : (Ξ : Scope) → (Θ : Telescope k' Ξ ps) → (B : Term k' (Ξ.extend ps.length)) →
      (ψ : ResultOwnership Grade ps.length) → (ds.substLevels L).Pos d p q ς Ξ Θ B ψ → Prop} →
    (∀ Ξ Θ B ψ (hpos : ds.Pos d p q ς Ξ Θ B ψ),
      motive Ξ (Θ.substLevels L) (B.substLevels L) ψ (hpos.substLevels L)) →
    ∀ Ξ Θ B ψ (hpos : (ds.substLevels L).Pos d p q ς Ξ Θ B ψ), motive Ξ Θ B ψ hpos
  | _, _, .nil, _, _, _, _, _, _, hpos => by cases hpos
  | _, _, .cons _ _ _ _ _ _ _ _ ds, motive, h, _, _, _, _, hpos => by
    cases hpos with
    | here => exact h _ _ _ _ .here
    | there hpos =>
      exact Destructors.Pos.substLevels_rec L ds
        (motive := fun Ξ Θ B ψ hp => motive Ξ Θ B ψ (.there hp))
        (fun Ξ Θ B ψ hp => h Ξ Θ B ψ (.there hp)) _ _ _ _ hpos

theorem Destructors.Pos.sort_substLevels {k' : Nat} (ls' : Fin k → Level k') {d : Name}
    {p q ς : Grade} {ps : List Parameter} :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors k Γ ns} → {Ξ : Scope} →
      {Θ : Telescope k Ξ ps} → {B : Term k (Ξ.extend ps.length)} →
      {ψ : ResultOwnership Grade ps.length} → (hpos : Destructors.Pos d p q ς ds Ξ Θ B ψ) →
        (hpos.substLevels ls').sort = hpos.sort.substLevels ls'
  | _, _, _, _, _, _, _, .here => rfl
  | _, _, _, _, _, _, _, .there h => h.sort_substLevels ls'

theorem Destructors.Pos.argumentSorts_substLevels {k' : Nat} (ls' : Fin k → Level k') {d : Name}
    {p q ς : Grade} {ps : List Parameter} :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors k Γ ns} → {Ξ : Scope} →
      {Θ : Telescope k Ξ ps} → {B : Term k (Ξ.extend ps.length)} →
      {ψ : ResultOwnership Grade ps.length} → (hpos : Destructors.Pos d p q ς ds Ξ Θ B ψ) →
        (hpos.substLevels ls').argumentSorts =
          hpos.argumentSorts.map (Universe.substLevels ls')
  | _, _, _, _, _, _, _, .here => rfl
  | _, _, _, _, _, _, _, .there h => h.argumentSorts_substLevels ls'

theorem Destructors.Pos.obsSubst_posSubstLevels {k' k'' : Nat} {Γ' : Scope}
    (ls' : Fin k' → Level k'')
    (o : Name → (ps' : List Parameter) → Term k (Γ'.extend ps'.length)) {d : Name} {p q ς : Grade}
    {ps : List Parameter} :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors k' Γ ns} → {Ξ : Scope} →
      {Θ : Telescope k' Ξ ps} → {B : Term k' (Ξ.extend ps.length)} →
      {ψ : ResultOwnership Grade ps.length} → (hd : Destructors.Pos d p q ς ds Ξ Θ B ψ) →
      (θ : Subst k Γ' Γ) → ∀ {a} (x : Var Ξ a),
        (hd.substLevels ls').obsSubst o θ x = hd.obsSubst o θ x
  | _, _, _, _, _, _, _, .here, _, _, _ => rfl
  | _, _, _, _, _, _, _, .there h, _, _, x => h.obsSubst_posSubstLevels ls' o _ x

/-- The observations at a position of destructors at instantiated levels are those at the position
that it instantiates. -/
theorem Destructors.Pos.obsSubst_posSubstLevels_eq {k' k'' : Nat} {Γ' Γ Ξ : Scope}
    {ls' : Fin k' → Level k''} {ns : List Name} {ds : Destructors k' Γ ns} {d : Name}
    {p q ς : Grade} {ps : List Parameter} {Θ : Telescope k' Ξ ps} {B : Term k' (Ξ.extend ps.length)}
    {ψ : ResultOwnership Grade ps.length} (hd : ds.Pos d p q ς Ξ Θ B ψ)
    (o : Name → (ps' : List Parameter) → Term k (Γ'.extend ps'.length)) (θ : Subst k Γ' Γ) :
    @Eq (Subst k Γ' Ξ) ((hd.substLevels ls').obsSubst o θ) (hd.obsSubst o θ) :=
  funext fun _ => funext fun x => hd.obsSubst_posSubstLevels ls' o θ x

theorem Term.observation_substLevels {k' : Nat} {Γ Δ : Scope} (ls' : Fin k → Level k') (D : Name)
    (qs : List Quality) (ls : List (Level k)) (ps : List Grade) (as : InstanceArgs k Γ Δ)
    (t : Term k Γ) (d : Name) (ps' : List Parameter) :
    (t.observation D qs ls ps as d ps').substLevels ls' =
      (t.substLevels ls').observation D qs (ls.map (Level.subst ls')) ps (as.substLevels ls') d
        ps' := by
  simp only [Term.observation, Term.substLevels, ← Args.terms_substLevels, Args.substLevels_bound,
    Term.substLevels_rename, InstanceArgs.substLevels_rename]

theorem Destructors.Pos.obsSubst_subst {k' : Nat} {Γ' Γ'' : Scope} (σ : Subst k Γ'' Γ')
    {o : Name → (ps' : List Parameter) → Term k (Γ'.extend ps'.length)}
    {o' : Name → (ps' : List Parameter) → Term k (Γ''.extend ps'.length)}
    (ho : ∀ d ps', (o d ps').subst (Subst.liftN ps'.length σ) = o' d ps') {d : Name} {p q ς : Grade}
    {ps : List Parameter} :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors k' Γ ns} → {Ξ : Scope} →
      {Θ : Telescope k' Ξ ps} → {B : Term k' (Ξ.extend ps.length)} →
      {ψ : ResultOwnership Grade ps.length} → (hd : Destructors.Pos d p q ς ds Ξ Θ B ψ) →
      {θ : Subst k Γ' Γ} → {θ' : Subst k Γ'' Γ} →
      (∀ {a} (x : Var Γ a), (θ x).subst (Subst.liftN a.params.length σ) = θ' x) →
      ∀ {a} (x : Var Ξ a),
        ((hd.obsSubst o θ) x).subst (Subst.liftN a.params.length σ) = hd.obsSubst o' θ' x
  | _, _, _, _, _, _, _, .here, _, _, h => h
  | _, _, _, _, _, _, _, .there h', _, _, h => h'.obsSubst_subst σ ho fun x =>
    match x with
    | .zero => ho _ _
    | .succ x => h x

theorem Destructors.Pos.obsSubst_substLevels {k' k'' : Nat} {Γ' : Scope} (ls' : Fin k → Level k'')
    {o : Name → (ps' : List Parameter) → Term k (Γ'.extend ps'.length)}
    {o' : Name → (ps' : List Parameter) → Term k'' (Γ'.extend ps'.length)}
    (ho : ∀ d ps', (o d ps').substLevels ls' = o' d ps') {d : Name} {p q ς : Grade}
    {ps : List Parameter} :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors k' Γ ns} → {Ξ : Scope} →
      {Θ : Telescope k' Ξ ps} → {B : Term k' (Ξ.extend ps.length)} →
      {ψ : ResultOwnership Grade ps.length} → (hd : Destructors.Pos d p q ς ds Ξ Θ B ψ) →
      {θ : Subst k Γ' Γ} → {θ' : Subst k'' Γ' Γ} →
      (∀ {a} (x : Var Γ a), (θ x).substLevels ls' = θ' x) →
      ∀ {a} (x : Var Ξ a), ((hd.obsSubst o θ) x).substLevels ls' = hd.obsSubst o' θ' x
  | _, _, _, _, _, _, _, .here, _, _, h => h
  | _, _, _, _, _, _, _, .there h', _, _, h => h'.obsSubst_substLevels ls' ho fun x =>
    match x with
    | .zero => ho _ _
    | .succ x => h x

theorem Destructors.Pos.obsSubstOf_def {k' : Nat} {Γ' Δ : Scope} {d : Name} {p q ς : Grade}
    {ps' : List Parameter} {ns : List Name} {ds : Destructors k' Δ ns} {Ξ : Scope}
    {Θ : Telescope k' Ξ ps'} {B : Term k' (Ξ.extend ps'.length)}
    {ψ : ResultOwnership Grade ps'.length} (hd : Destructors.Pos d p q ς ds Ξ Θ B ψ) (D : Name)
    (qs : List Quality) (ls : List (Level k)) (ps : List Grade) (as : InstanceArgs k Γ' Δ)
    (t : Term k Γ') :
    @Eq (Subst k Γ' Ξ) (hd.obsSubstOf D qs ls ps as t)
      (hd.obsSubst (t.observation D qs ls ps as) as.toSubst) :=
  rfl

theorem Destructors.Pos.obsSubstOf_substLevels {k' k'' : Nat} {Γ' Δ : Scope}
    (ls' : Fin k → Level k'') (D : Name) (qs : List Quality) (ls : List (Level k))
    (ps : List Grade) (as : InstanceArgs k Γ' Δ) (t : Term k Γ') {d : Name} {p q ς : Grade}
    {ps' : List Parameter} {ns : List Name} {ds : Destructors k' Δ ns} {Ξ : Scope}
    {Θ : Telescope k' Ξ ps'} {B : Term k' (Ξ.extend ps'.length)}
    {ψ : ResultOwnership Grade ps'.length} (hd : Destructors.Pos d p q ς ds Ξ Θ B ψ) :
    ∀ {a} (x : Var Ξ a),
      (hd.obsSubstOf D qs ls ps as t x).substLevels ls' =
        hd.obsSubstOf D qs (ls.map (Level.subst ls')) ps (as.substLevels ls')
          (t.substLevels ls') x :=
  hd.obsSubst_substLevels ls' (fun d ps' => Term.observation_substLevels ls' D qs ls ps as t d ps')
    (InstanceArgs.toSubst_substLevels ls' as)

theorem Destructors.Pos.obsSubstOf_subst {k' : Nat} {Γ' Γ'' Δ : Scope}
    (σ : Subst k Γ'' Γ') (D : Name) (qs : List Quality) (ls : List (Level k)) (ps : List Grade)
    (as : InstanceArgs k Γ' Δ) (t : Term k Γ') {d : Name} {p q ς : Grade} {ps' : List Parameter}
    {ns : List Name} {ds : Destructors k' Δ ns} {Ξ : Scope} {Θ : Telescope k' Ξ ps'}
    {B : Term k' (Ξ.extend ps'.length)} {ψ : ResultOwnership Grade ps'.length}
    (hd : Destructors.Pos d p q ς ds Ξ Θ B ψ) :
    ∀ {a} (x : Var Ξ a),
      (hd.obsSubstOf D qs ls ps as t x).subst
          (Subst.liftN a.params.length σ) =
        hd.obsSubstOf D qs ls ps (as.subst σ) (t.subst σ) x :=
  hd.obsSubst_subst σ (fun d ps' => Term.observation_subst σ D qs ls ps as t d ps')
    (InstanceArgs.toSubst_subst σ as)

theorem Destructors.Pos.obsSubstOf_rename {k' : Nat} {Γ' Γ'' Δ : Scope}
    (α : Ren Γ'' Γ') (D : Name) (qs : List Quality) (ls : List (Level k)) (ps : List Grade)
    (as : InstanceArgs k Γ' Δ) (t : Term k Γ') {d : Name} {p q ς : Grade} {ps' : List Parameter}
    {ns : List Name} {ds : Destructors k' Δ ns} {Ξ : Scope} {Θ : Telescope k' Ξ ps'}
    {B : Term k' (Ξ.extend ps'.length)} {ψ : ResultOwnership Grade ps'.length}
    (hd : Destructors.Pos d p q ς ds Ξ Θ B ψ) {a : Scope.Entry} (x : Var Ξ a) :
    (hd.obsSubstOf D qs ls ps as t x).rename
        (Ren.liftN a.params.length α) =
      hd.obsSubstOf D qs ls ps (as.rename α) (t.rename α) x := by
  rw [Term.rename_eq_subst_of (θ := Subst.liftN a.params.length (Ren.toSubst α))
      (Subst.liftN_eta_of a.params.length (fun _ => rfl)),
    hd.obsSubstOf_subst (Ren.toSubst α) D qs ls ps as t x, ← Term.rename_eq_subst,
    ← InstanceArgs.rename_eq_subst]

/-! ## Destructors at an Instance

The arguments and the result of a destructor at an instance of its codata type and at a term of it,
with their sorts, commute with the substitutions and the instantiation of the levels. -/

section

variable {decl : TypeDeclaration} {qs : List Quality} {ls : List (Level k)} {ps : List Grade}
  {d : Name} {p q ς : Grade} {ps' : List Parameter} {ns : List Name}
  {ds : Destructors decl.levels decl.scope ns} {Ξ : Scope} {Θ : Telescope decl.levels Ξ ps'}
  {B : Term decl.levels (Ξ.extend ps'.length)} {ψ : ResultOwnership Grade ps'.length}

theorem Destructors.Pos.argumentsAt_subst {Γ Δ : Scope} (θ : Subst k Δ Γ)
    (hd : Destructors.Pos d p q ς ds Ξ Θ B ψ) (D : Name) (hI : decl.AsMany qs ls ps)
    (as : InstanceArgs k Γ decl.scope) (u : Term k Γ) :
    (hd.argumentsAt D hI as u).subst θ = hd.argumentsAt D hI (as.subst θ) (u.subst θ) :=
  Telescope.subst_subst_of (hd.obsSubstOf_subst θ D qs ls ps as u) _

theorem Destructors.Pos.resultAt_subst {Γ Δ : Scope} (θ : Subst k Δ Γ)
    (hd : Destructors.Pos d p q ς ds Ξ Θ B ψ) (D : Name) (hI : decl.AsMany qs ls ps)
    (as : InstanceArgs k Γ decl.scope) (u : Term k Γ) :
    (hd.resultAt D hI as u).subst (Subst.liftN ps'.length θ) =
      hd.resultAt D hI (as.subst θ) (u.subst θ) :=
  Term.subst_subst_of (Subst.liftN_subst_of _ (hd.obsSubstOf_subst θ D qs ls ps as u)) _

theorem Destructors.Pos.argumentsAt_substLevels {k' : Nat} (ls' : Fin k → Level k') {Γ : Scope}
    (hd : Destructors.Pos d p q ς ds Ξ Θ B ψ) (D : Name) (hI : decl.AsMany qs ls ps)
    (as : InstanceArgs k Γ decl.scope) (u : Term k Γ) :
    (hd.argumentsAt D hI as u).substLevels ls' =
      hd.argumentsAt D (hI.substLevels ls') (as.substLevels ls') (u.substLevels ls') := by
  rw [Destructors.Pos.argumentsAt,
    Telescope.substLevels_subst_of (hd.obsSubstOf_substLevels ls' D qs ls ps as u),
    Telescope.substLevels_substLevels_getFin]
  rfl

theorem Destructors.Pos.resultAt_substLevels {k' : Nat} (ls' : Fin k → Level k') {Γ : Scope}
    (hd : Destructors.Pos d p q ς ds Ξ Θ B ψ) (D : Name) (hI : decl.AsMany qs ls ps)
    (as : InstanceArgs k Γ decl.scope) (u : Term k Γ) :
    (hd.resultAt D hI as u).substLevels ls' =
      hd.resultAt D (hI.substLevels ls') (as.substLevels ls') (u.substLevels ls') := by
  rw [Destructors.Pos.resultAt, Term.substLevels_subst_of (Subst.liftN_substLevels_of _
      (hd.obsSubstOf_substLevels ls' D qs ls ps as u)), Term.substLevels_substLevels_getFin]
  rfl

theorem Destructors.Pos.argumentSortsAt_substLevels {k' : Nat} (ls' : Fin k → Level k')
    (hd : Destructors.Pos d p q ς ds Ξ Θ B ψ) (hI : decl.AsMany qs ls ps) :
    (hd.argumentSortsAt hI).map (Universe.substLevels ls') =
      hd.argumentSortsAt (hI.substLevels ls') := by
  rw [Destructors.Pos.argumentSortsAt, List.map_map]
  exact List.map_congr_left fun κ _ => Universe.substLevels_substLevels_getFin ls' κ ls hI.levels

theorem Destructors.Pos.sortAt_substLevels {k' : Nat} (ls' : Fin k → Level k')
    (hd : Destructors.Pos d p q ς ds Ξ Θ B ψ) (hI : decl.AsMany qs ls ps) :
    (hd.sortAt hI).substLevels ls' = hd.sortAt (hI.substLevels ls') :=
  Universe.substLevels_substLevels_getFin ls' _ ls hI.levels

end

/-! ## Corecursors at Their State

The corecursor at the new variables of a state is the term whose observations the types of the
branches observe. -/

/-- `corec_r T from ȳ return Θ̄ with ḡ`: the corecursor of the instance `T = D.{s̄; l̄; p̄} ā` at
the new variables `ȳ` of a state, whose entries have the parameters `ps`, as its state, the term
whose observations the types of the branches of the type `D` observe. -/
def Term.corecAt {Γ Δ : Scope} (r : Grade) (D : Name) (qs : List Quality) (ls : List (Level k))
    (ps : List Grade) (as : InstanceArgs k Γ Δ) (Ss : States k Γ) (gs : DestructorBranches k Γ)
    (ps' : List Parameter) : Term k (Γ.extend ps'.length) :=
  .corec r D qs ls ps (as.rename (Ren.weakenN ps'.length)) (Args.bound ps').terms
    (Ss.rename (Ren.weakenN ps'.length)) (gs.rename (Ren.weakenN ps'.length))

theorem Term.corecAt_subst {Γ Δ Ξ : Scope} (θ : Subst k Γ Δ) (r : Grade) (D : Name)
    (qs : List Quality) (ls : List (Level k)) (ps : List Grade) (as : InstanceArgs k Δ Ξ)
    (Ss : States k Δ) (gs : DestructorBranches k Δ) (ps' : List Parameter) :
    (Term.corecAt r D qs ls ps as Ss gs ps').subst (Subst.liftN ps'.length θ) =
      Term.corecAt r D qs ls ps (as.subst θ) (Ss.subst θ) (gs.subst θ) ps' := by
  have h : ∀ {a} (x : Var Δ a), Subst.liftN ps'.length θ (Ren.weakenN ps'.length x) =
      (θ x).rename (Ren.liftN a.params.length (Ren.weakenN ps'.length)) :=
    fun x => Subst.liftN_weakenN _ θ x
  simp only [Term.corecAt, Term.subst, ← Args.terms_subst, Args.bound_subst]
  rw [InstanceArgs.subst_rename_of h, States.subst_rename_of h,
    DestructorBranches.subst_rename_of h,
    InstanceArgs.rename_subst_of (fun _ => rfl), States.rename_subst_of (fun _ => rfl),
    DestructorBranches.rename_subst_of (fun _ => rfl)]

theorem Term.corecAt_instantiate {Γ Δ : Scope} (r : Grade) (D : Name) (qs : List Quality)
    (ls : List (Level k)) (ps : List Grade) (as : InstanceArgs k Γ Δ) (Ss : States k Γ)
    (gs : DestructorBranches k Γ) {ps' : List Parameter} (ss : Args k Γ ps') :
    (Term.corecAt r D qs ls ps as Ss gs ps').instantiate ss =
      .corec r D qs ls ps as ss.terms Ss gs := by
  have h : ∀ {a} (y : Var Γ a), ss.toSubst₀ (Ren.weakenN ps'.length y) = Subst₀.id y :=
    fun y => Args.toSubst₀_weakenN ss y
  rw [Term.instantiate_eq_subst₀, Term.corecAt, Term.subst₀,
    InstanceArgs.subst₀_rename_of (σ' := Subst₀.id) h,
    InstanceArgs.subst₀_id_of (σ := Subst₀.id) (fun _ => rfl),
    States.subst₀_rename_of (σ' := Subst₀.id) h,
    States.subst₀_id_of (σ := Subst₀.id) (fun _ => rfl),
    DestructorBranches.subst₀_rename_of (σ' := Subst₀.id) h,
    DestructorBranches.subst₀_id_of (σ := Subst₀.id) (fun _ => rfl), ← Args.terms_subst₀,
    Args.bound_toSubst₀]

theorem Term.corecAt_substLevels {k' : Nat} {Γ Δ : Scope} (ls' : Fin k → Level k') (r : Grade)
    (D : Name) (qs : List Quality) (ls : List (Level k)) (ps : List Grade) (as : InstanceArgs k Γ Δ)
    (Ss : States k Γ) (gs : DestructorBranches k Γ) (ps' : List Parameter) :
    (Term.corecAt r D qs ls ps as Ss gs ps').substLevels ls' =
      Term.corecAt r D qs (ls.map (Level.subst ls')) ps (as.substLevels ls') (Ss.substLevels ls')
        (gs.substLevels ls') ps' := by
  simp only [Term.corecAt, Term.substLevels, ← Args.terms_substLevels, Args.substLevels_bound,
    InstanceArgs.substLevels_rename, States.substLevels_rename,
        DestructorBranches.substLevels_rename]

theorem Term.corecAt_rename {Γ Δ Ξ : Scope} (α : Ren Γ Δ) (r : Grade) (D : Name)
    (qs : List Quality) (ls : List (Level k)) (ps : List Grade) (as : InstanceArgs k Δ Ξ)
    (Ss : States k Δ) (gs : DestructorBranches k Δ) (ps' : List Parameter) :
    (Term.corecAt r D qs ls ps as Ss gs ps').rename (Ren.liftN ps'.length α) =
      Term.corecAt r D qs ls ps (as.rename α) (Ss.rename α) (gs.rename α) ps' := by
  rw [Term.rename_eq_subst_of (θ := Subst.liftN ps'.length (Ren.toSubst α))
      (Subst.liftN_eta_of ps'.length (fun _ => rfl)),
    Term.corecAt_subst, ← InstanceArgs.rename_eq_subst,
    (States.subst_id_of (θ := fun x => Var.eta x) (fun _ => rfl) (Ss.rename α)).symm.trans
      (States.subst_rename_of (fun _ => rfl) Ss),
    (DestructorBranches.subst_id_of (θ := fun x => Var.eta x) (fun _ => rfl)
      (gs.rename α)).symm.trans
      (DestructorBranches.subst_rename_of (fun _ => rfl) gs)]
  rfl

theorem Destructors.Pos.obsSubstOf_corecAt_subst {k' : Nat} {Γ' Γ'' Δ : Scope}
    (σ : Subst k Γ'' Γ') (r : Grade) (D : Name) (qs : List Quality) (ls : List (Level k))
    (ps : List Grade) (as : InstanceArgs k Γ' Δ) (Ss : States k Γ') (gs : DestructorBranches k Γ')
    (ps'' : List Parameter) {d : Name} {p q ς : Grade} {ps' : List Parameter} {ns : List Name}
    {ds : Destructors k' Δ ns} {Ξ : Scope} {Θ : Telescope k' Ξ ps'}
    {B : Term k' (Ξ.extend ps'.length)} {ψ : ResultOwnership Grade ps'.length}
    (hd : Destructors.Pos d p q ς ds Ξ Θ B ψ) :
    ∀ {a} (x : Var Ξ a),
      (hd.obsSubstOf D qs ls ps (as.rename (Ren.weakenN ps''.length))
        (Term.corecAt r D qs ls ps as Ss gs ps'') x).subst
          (Subst.liftN a.params.length (Subst.liftN ps''.length σ)) =
        hd.obsSubstOf D qs ls ps ((as.subst σ).rename (Ren.weakenN ps''.length))
          (Term.corecAt r D qs ls ps (as.subst σ) (Ss.subst σ) (gs.subst σ) ps'') x := by
  intro a x
  have h := hd.obsSubstOf_subst (Subst.liftN ps''.length σ) D qs ls ps
    (as.rename (Ren.weakenN ps''.length)) (Term.corecAt r D qs ls ps as Ss gs ps'') x
  rw [Term.corecAt_subst, InstanceArgs.subst_liftN_rename_weakenN] at h
  exact h

end Sic.Core
