module

public import Sic.Core.Substitution
import Sic.Core.Substitution.Levels
import Sic.Core.Substitution.Rules

/-!
# Entries of the Projections

This module defines what the rules of the projections and of the casts of annex 15 of RFC 36 read:
the cast of a term along the equality of two types, the proof of the equality of the two instances
of the motive of a transport, and, at a position of a telescope `Θ`, the entries `Θ_{<i}` before the
entry `i` and the type `A_i` of this entry, over them, and the casts of the terms of a telescope to
another one along the projections before each of them.
The entries, their types and the casts commute with the substitutions and the instantiation of the
levels.
The entries of a telescope are numbered from `0`, while the RFC numbers them from `1`.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {k : Nat}

/-- `transp(κ, A, B, x. x : κ, e, u)`: the cast of the term `u` of the type `A` to the type `B`,
along the proof `e` of the equality of these two types of the sort `κ`. -/
abbrev Term.cast {Γ : Scope} (κ : Universe k) (A B e u : Term k Γ) : Term k Γ :=
  .transp (.sort κ) A B (.var₀ .zero) κ e u

theorem Term.cast_subst {Γ Δ : Scope} (θ : Subst k Γ Δ) (κ : Universe k) (A B e u : Term k Δ) :
    (Term.cast κ A B e u).subst θ =
      .cast κ (A.subst θ) (B.subst θ) (e.subst θ) (u.subst θ) := rfl

theorem Term.cast_substLevels {k' : Nat} (ls : Fin k → Level k') {Γ : Scope} (κ : Universe k)
    (A B e u : Term k Γ) :
    (Term.cast κ A B e u).substLevels ls =
      .cast (κ.substLevels ls) (A.substLevels ls) (B.substLevels ls) (e.substLevels ls)
        (u.substLevels ls) := rfl

/-- `e_C`: the proof of the equality of the motive `C` of the sort `κ` at the two terms `t₁` and
`t₂` of the type `A`, which transports the proof by reflexivity of the first along the proof `t` of
the equality of the two terms. -/
abbrev Term.motiveProof {Γ : Scope} (A t₁ t₂ : Term k Γ) (C : Term k (.var :: Γ)) (κ : Universe k)
    (t : Term k Γ) : Term k Γ :=
  .transp A t₁ t₂
    (.equality .type (.succ κ.level) (.sort κ) ((C.subst₀ (Subst₀.single t₁)).rename Ren.weaken) C)
    ⟨.prop, .succ κ.level⟩ t
    (.refl .type (.succ κ.level) (.sort κ) (C.subst₀ (Subst₀.single t₁)))

theorem Term.motiveProof_subst {Γ Δ : Scope} (θ : Subst k Γ Δ) (A t₁ t₂ : Term k Δ)
    (C : Term k (.var :: Δ)) (κ : Universe k) (t : Term k Δ) :
    (Term.motiveProof A t₁ t₂ C κ t).subst θ =
      .motiveProof (A.subst θ) (t₁.subst θ) (t₂.subst θ) (C.subst (Subst.lift θ)) κ
        (t.subst θ) := by
  have h := Term.subst_subst₀_of (Subst₀.Swaps.single t₁ θ) C
  exact congr (congrArg (fun X Y => Term.transp (A.subst θ) (t₁.subst θ) (t₂.subst θ)
      (.equality .type (.succ κ.level) (.sort κ) X (C.subst (Subst.lift θ)))
      ⟨.prop, .succ κ.level⟩ (t.subst θ) (.refl .type (.succ κ.level) (.sort κ) Y))
    ((Term.subst_lift_rename_weaken θ _).trans (congrArg (Term.rename Ren.weaken) h))) h

theorem Term.motiveProof_substLevels {k' : Nat} (ls : Fin k → Level k') {Γ : Scope}
    (A t₁ t₂ : Term k Γ) (C : Term k (.var :: Γ)) (κ : Universe k) (t : Term k Γ) :
    (Term.motiveProof A t₁ t₂ C κ t).substLevels ls =
      .motiveProof (A.substLevels ls) (t₁.substLevels ls) (t₂.substLevels ls) (C.substLevels ls)
        (κ.substLevels ls) (t.substLevels ls) := by
  have h := Term.substLevels_subst₀_single C (t := t₁) (ls' := ls)
  exact congr (congrArg (fun X Y => Term.transp (A.substLevels ls) (t₁.substLevels ls)
      (t₂.substLevels ls) (.equality .type (.succ (κ.level.subst ls)) (.sort (κ.substLevels ls)) X
        (C.substLevels ls)) ⟨.prop, .succ (κ.level.subst ls)⟩ (t.substLevels ls)
      (.refl .type (.succ (κ.level.subst ls)) (.sort (κ.substLevels ls)) Y))
    ((Term.substLevels_rename ls _ _).trans (congrArg (Term.rename Ren.weaken) h))) h

/-! ## Entries of a Telescope -/

/-- `Θ_{<i}`: the entries of the telescope `Θ` before the entry `i`, all of them when it has no
entry `i`. -/
def Telescope.before : {Γ : Scope} → {ps : List Parameter} → Telescope k Γ ps → (i : Nat) →
    Telescope k Γ (ps.take i)
  | _, _, _, 0 => .nil
  | _, _, .nil, _ + 1 => .nil
  | _, _, .cons q p A Θ, i + 1 => .cons q p A (Θ.before i)

/-- `A_i`: the type of the entry `i` of the telescope `Θ`, over the entries before it, when it has
one. -/
def Telescope.entry : {Γ : Scope} → {ps : List Parameter} → Telescope k Γ ps → (i : Nat) →
    Option (Term k (Γ.extend (ps.take i).length))
  | _, _, .nil, _ => none
  | _, _, .cons _ _ A _, 0 => some A
  | _, _, .cons _ _ _ Θ, i + 1 => Θ.entry i

/-! ## Casts of the Terms of a Telescope -/

/-- `t̄'`: the terms `t̄` of the telescope `Θ` cast to the telescope `Θ'`, each term `t_j` along the
proof that `e` gives from the terms `t̄_{<j}` before it, at the sort that the list gives for its
entry.
The type of an entry is read in `Θ` at the terms before it, and in `Θ'` at their casts.
The terms whose sort the list does not give stay as they are. -/
def Args.cast {Γ : Scope} : {ps : List Parameter} → (e : Terms k Γ → Term k Γ) →
    Telescope k Γ ps → Telescope k Γ ps → List (Universe k) → Args k Γ ps → Args k Γ ps
  | _ :: _, e, .cons _ _ A Θ, .cons _ _ A' Θ', κ :: κs, .cons t ts =>
    let t' := Term.cast κ A A' (e .nil) t
    .cons t' (Args.cast (fun us => e (.cons t us)) (Θ.subst₀ (Subst₀.single t))
      (Θ'.subst₀ (Subst₀.single t')) κs ts)
  | _, _, _, _, _, ts => ts

/-! ## Substitutions -/

theorem Telescope.before_subst₀ : {Γ Δ : Scope} → {ps : List Parameter} → (σ : Subst₀ k Γ Δ) →
    (Θ : Telescope k Δ ps) → (i : Nat) → (Θ.subst₀ σ).before i = (Θ.before i).subst₀ σ
  | _, _, _, _, .nil, 0 | _, _, _, _, .cons .., 0 | _, _, _, _, .nil, _ + 1 => rfl
  | _, _, _, σ, .cons q p A Θ, i + 1 =>
    congrArg (Telescope.cons q p (A.subst₀ σ)) (Θ.before_subst₀ (Subst₀.lift σ) i)

theorem Telescope.entry_subst₀ : {Γ Δ : Scope} → {ps : List Parameter} → (σ : Subst₀ k Γ Δ) →
    (Θ : Telescope k Δ ps) → (i : Nat) →
      (Θ.subst₀ σ).entry i = (Θ.entry i).map (Term.subst₀ (Subst₀.liftN (ps.take i).length σ))
  | _, _, _, _, .nil, _ => rfl
  | _, _, _, _, .cons .., 0 => rfl
  | _, _, _, σ, .cons _ _ _ Θ, i + 1 => Θ.entry_subst₀ (Subst₀.lift σ) i

theorem Telescope.before_subst : {Γ Δ : Scope} → {ps : List Parameter} → (θ : Subst k Γ Δ) →
    (Θ : Telescope k Δ ps) → (i : Nat) → (Θ.subst θ).before i = (Θ.before i).subst θ
  | _, _, _, _, .nil, 0 | _, _, _, _, .cons .., 0 | _, _, _, _, .nil, _ + 1 => rfl
  | _, _, _, θ, .cons q p A Θ, i + 1 =>
    congrArg (Telescope.cons q p (A.subst θ)) (Θ.before_subst (Subst.lift θ) i)

theorem Telescope.entry_subst : {Γ Δ : Scope} → {ps : List Parameter} → (θ : Subst k Γ Δ) →
    (Θ : Telescope k Δ ps) → (i : Nat) →
      (Θ.subst θ).entry i = (Θ.entry i).map (Term.subst (Subst.liftN (ps.take i).length θ))
  | _, _, _, _, .nil, _ => rfl
  | _, _, _, _, .cons .., 0 => rfl
  | _, _, _, θ, .cons _ _ _ Θ, i + 1 => Θ.entry_subst (Subst.lift θ) i

/-- The casts of the terms of a telescope commute with the substitutions, when their proofs do. -/
theorem Args.cast_subst {Γ Δ : Scope} (θ : Subst k Γ Δ) :
    {ps : List Parameter} → {e : Terms k Δ → Term k Δ} → {e' : Terms k Γ → Term k Γ} →
      (∀ us, (e us).subst θ = e' (us.subst θ)) → (Θ Θ' : Telescope k Δ ps) →
      (κs : List (Universe k)) → (ts : Args k Δ ps) →
      (ts.cast e Θ Θ' κs).subst θ = (ts.subst θ).cast e' (Θ.subst θ) (Θ'.subst θ) κs
  | [], _, _, _, .nil, .nil, _, .nil => rfl
  | _ :: _, _, _, _, .cons .., .cons .., [], .cons .. => rfl
  | _ :: _, e, e', he, .cons _ _ A Θ, .cons _ _ A' Θ', κ :: κs, .cons t ts => by
    have h : (Term.cast κ A A' (e .nil) t).subst θ =
        .cast κ (A.subst θ) (A'.subst θ) (e' .nil) (t.subst θ) := by
      rw [← show (e .nil).subst θ = e' .nil from he .nil]
      rfl
    have ih := Args.cast_subst θ (e := fun us => e (.cons t us))
      (e' := fun us => e' (.cons (t.subst θ) us)) (fun us => he (.cons t us))
      (Θ.subst₀ (Subst₀.single t)) (Θ'.subst₀ (Subst₀.single (.cast κ A A' (e .nil) t))) κs ts
    rw [Telescope.subst_subst₀_of (Subst₀.Swaps.single _ _),
      Telescope.subst_subst₀_of (Subst₀.Swaps.single _ _), h] at ih
    exact congr (congrArg Args.cons h) ih

/-! ## Instantiation of the Levels -/

theorem Telescope.before_substLevels {k' : Nat} (ls : Fin k → Level k') : {Γ : Scope} →
    {ps : List Parameter} → (Θ : Telescope k Γ ps) → (i : Nat) →
      (Θ.substLevels ls).before i = (Θ.before i).substLevels ls
  | _, _, .nil, 0 | _, _, .cons .., 0 | _, _, .nil, _ + 1 => rfl
  | _, _, .cons q p A Θ, i + 1 =>
    congrArg (Telescope.cons q p (A.substLevels ls)) (Θ.before_substLevels ls i)

theorem Telescope.entry_substLevels {k' : Nat} (ls : Fin k → Level k') : {Γ : Scope} →
    {ps : List Parameter} → (Θ : Telescope k Γ ps) → (i : Nat) →
      (Θ.substLevels ls).entry i = (Θ.entry i).map (Term.substLevels ls)
  | _, _, .nil, _ => rfl
  | _, _, .cons .., 0 => rfl
  | _, _, .cons _ _ _ Θ, i + 1 => Θ.entry_substLevels ls i

/-- The casts of the terms of a telescope commute with the instantiation of the levels, when their
proofs do. -/
theorem Args.cast_substLevels {k' : Nat} (ls : Fin k → Level k') {Γ : Scope} :
    {ps : List Parameter} → {e : Terms k Γ → Term k Γ} → {e' : Terms k' Γ → Term k' Γ} →
      (∀ us, (e us).substLevels ls = e' (us.substLevels ls)) → (Θ Θ' : Telescope k Γ ps) →
      (κs : List (Universe k)) → (ts : Args k Γ ps) →
      (ts.cast e Θ Θ' κs).substLevels ls =
        (ts.substLevels ls).cast e' (Θ.substLevels ls) (Θ'.substLevels ls)
          (κs.map (Universe.substLevels ls))
  | [], _, _, _, .nil, .nil, _, .nil => rfl
  | _ :: _, _, _, _, .cons .., .cons .., [], .cons .. => rfl
  | _ :: _, e, e', he, .cons _ _ A Θ, .cons _ _ A' Θ', κ :: κs, .cons t ts => by
    have h : (Term.cast κ A A' (e .nil) t).substLevels ls =
        .cast (κ.substLevels ls) (A.substLevels ls) (A'.substLevels ls) (e' .nil)
          (t.substLevels ls) := by
      rw [← show (e .nil).substLevels ls = e' .nil from he .nil]
      rfl
    have ih := Args.cast_substLevels ls (e := fun us => e (.cons t us))
      (e' := fun us => e' (.cons (t.substLevels ls) us)) (fun us => he (.cons t us))
      (Θ.subst₀ (Subst₀.single t)) (Θ'.subst₀ (Subst₀.single (.cast κ A A' (e .nil) t))) κs ts
    rw [Telescope.substLevels_subst₀_single, Telescope.substLevels_subst₀_single, h] at ih
    exact congr (congrArg Args.cons h) ih

/-! ## Casts along the Projections -/

section

variable {Γ : Scope} {ps : List Parameter}

/-- `t̄'` of `(proj_c)` and `(transp_c)`: the fields `t̄` of the constructor `c`, of the types `Θ₁`
at the instance `T₁`, cast to their types `Θ₂` at the instance `T₂`, each along the projection at
its own field of the proof `t` of the equality of the two instances. -/
def Args.castFields (c : Name) (T₁ T₂ t : Term k Γ) (Θ₁ Θ₂ : Telescope k Γ ps)
    (κs : List (Universe k)) (ts : Args k Γ ps) : Args k Γ ps :=
  ts.cast (fun us => .proj (.field c us.length) T₁ T₂ t us) Θ₁ Θ₂ κs

/-- `t̄'` of `(proj_{d.i})`, `(proj_d)` and `(transp_d)`: the arguments `t̄` of the destructor `d`,
of the types `Θ₂` at the instance `T₂`, cast back to their types `Θ₁` at the instance `T₁`, each
along the projection at its own argument of the proof `t` of the equality of the two instances, over
the term `u` that the destructor observes. -/
def Args.castArguments (d : Name) (T₁ T₂ t u : Term k Γ) (Θ₂ Θ₁ : Telescope k Γ ps)
    (κs : List (Universe k)) (ts : Args k Γ ps) : Args k Γ ps :=
  ts.cast (fun us => .proj (.argument d us.length) T₁ T₂ t (.cons u us)) Θ₂ Θ₁ κs

theorem Args.castFields_subst {Δ : Scope} (θ : Subst k Δ Γ) (c : Name) (T₁ T₂ t : Term k Γ)
    (Θ₁ Θ₂ : Telescope k Γ ps) (κs : List (Universe k)) (ts : Args k Γ ps) :
    (ts.castFields c T₁ T₂ t Θ₁ Θ₂ κs).subst θ =
      (ts.subst θ).castFields c (T₁.subst θ) (T₂.subst θ) (t.subst θ) (Θ₁.subst θ) (Θ₂.subst θ)
        κs :=
  Args.cast_subst θ (fun us => by rw [Terms.length_subst]; rfl) Θ₁ Θ₂ κs ts

theorem Args.castArguments_subst {Δ : Scope} (θ : Subst k Δ Γ) (d : Name) (T₁ T₂ t u : Term k Γ)
    (Θ₂ Θ₁ : Telescope k Γ ps) (κs : List (Universe k)) (ts : Args k Γ ps) :
    (ts.castArguments d T₁ T₂ t u Θ₂ Θ₁ κs).subst θ =
      (ts.subst θ).castArguments d (T₁.subst θ) (T₂.subst θ) (t.subst θ) (u.subst θ) (Θ₂.subst θ)
        (Θ₁.subst θ) κs :=
  Args.cast_subst θ (fun us => by rw [Terms.length_subst]; rfl) Θ₂ Θ₁ κs ts

theorem Args.castFields_substLevels {k' : Nat} (ls : Fin k → Level k') (c : Name)
    (T₁ T₂ t : Term k Γ) (Θ₁ Θ₂ : Telescope k Γ ps) (κs : List (Universe k)) (ts : Args k Γ ps) :
    (ts.castFields c T₁ T₂ t Θ₁ Θ₂ κs).substLevels ls =
      (ts.substLevels ls).castFields c (T₁.substLevels ls) (T₂.substLevels ls) (t.substLevels ls)
        (Θ₁.substLevels ls) (Θ₂.substLevels ls) (κs.map (Universe.substLevels ls)) :=
  Args.cast_substLevels ls (fun us => by rw [Terms.length_substLevels]; rfl) Θ₁ Θ₂ κs ts

theorem Args.castArguments_substLevels {k' : Nat} (ls : Fin k → Level k') (d : Name)
    (T₁ T₂ t u : Term k Γ) (Θ₂ Θ₁ : Telescope k Γ ps) (κs : List (Universe k))
    (ts : Args k Γ ps) :
    (ts.castArguments d T₁ T₂ t u Θ₂ Θ₁ κs).substLevels ls =
      (ts.substLevels ls).castArguments d (T₁.substLevels ls) (T₂.substLevels ls)
        (t.substLevels ls) (u.substLevels ls) (Θ₂.substLevels ls) (Θ₁.substLevels ls)
        (κs.map (Universe.substLevels ls)) :=
  Args.cast_substLevels ls (fun us => by rw [Terms.length_substLevels]; rfl) Θ₂ Θ₁ κs ts

end

end Sic.Core
