module

public import Sic.Core.Nesting
public import Sic.Core.Substitution
import Sic.Core.Substitution.Nesting

/-!
# Strict Positivity in the Types of a Block

This module defines the results of the destructors of a codata type that are strictly positive in the
types of its block: each declared type that such a result goes through to an instance of the block is
marked at the parameter whose argument holds this instance.
The types of the block are not variables of the result, so that the strict positivity in a variable
does not read these parameters.

ADE have no declared types, and no strict positivity.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {k : Nat}

mutual

/-- The type `A` is strictly positive in the types of the block named `names`: each instance of
another type that the nesting of `A` reads is of a type that `marks` marks at each parameter whose
argument holds a type of the block. -/
def Term.BlockPositive (marks : Name → Nat → Prop) (names : List Name) :
    {Γ : Scope} → Term k Γ → Prop
  | _, .inst D _ _ _ as => D ∈ names ∨ InstanceArgs.BlockPositive marks names (marks D) as
  | _, _ => True

/-- Each of the arguments `ā` of an instance satisfies `Term.BlockPositive`, and `head` marks the
parameter of each one that holds a type of the block. -/
def InstanceArgs.BlockPositive (marks : Name → Nat → Prop) (names : List Name)
    (head : Nat → Prop) : {Γ Δ : Scope} → InstanceArgs k Γ Δ → Prop
  | _, _, .nil => True
  | _, _, .snoc (Δ := Δ) as B =>
    (B.blockNest names ≠ .plain → head Δ.length) ∧ B.BlockPositive marks names ∧
      InstanceArgs.BlockPositive marks names head as

end

/-- The result of each destructor of `d̄` satisfies `Term.BlockPositive`. -/
def Destructors.BlockPositive (marks : Name → Nat → Prop) (names : List Name) :
    {Γ : Scope} → {ns : List Name} → Destructors k Γ ns → Prop
  | _, _, .nil => True
  | _, _, .cons _ _ _ _ B _ _ ds => B.BlockPositive marks names ∧ ds.BlockPositive marks names

variable {marks : Name → Nat → Prop} {names : List Name}

theorem Term.BlockPositive.inst_args {Γ Δ : Scope} {D : Name} {qs : List Quality}
    {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ Δ}
    (h : (Term.inst D qs ls ps as).BlockPositive marks names) (hD : D ∉ names) :
    as.BlockPositive marks names (marks D) := by
  simp only [Term.BlockPositive] at h
  exact h.resolve_left hD

theorem InstanceArgs.BlockPositive.snoc_inv {head : Nat → Prop} {Γ Δ : Scope} {e : Scope.Entry}
    {as : InstanceArgs k Γ Δ} {B : Term k (Γ.extend e.params.length)}
    (h : (InstanceArgs.snoc as B).BlockPositive marks names head) :
    (B.blockNest names ≠ .plain → head Δ.length) ∧ B.BlockPositive marks names ∧
      as.BlockPositive marks names head := by
  simpa only [InstanceArgs.BlockPositive] using h

theorem InstanceArgs.BlockPositive.uniform {head : Nat → Prop} {Γ : Scope} :
    (n : Nat) → {Δ : Scope} → {as : InstanceArgs k Γ (Δ.extend n)} →
      as.BlockPositive marks names head → (as.uniform n).BlockPositive marks names head
  | 0, _, _, h => h
  | n + 1, Δ, as, h => by
    have h' := InstanceArgs.BlockPositive.uniform n (Δ := .var :: Δ) h
    unfold InstanceArgs.uniform at h' ⊢
    rw [InstanceArgs.split]
    generalize InstanceArgs.split (Δ := .var :: Δ) n as = q at h'
    obtain ⟨as', bs⟩ := q
    cases as' with
    | snoc as' B => exact h'.snoc_inv.2.2

mutual

theorem Term.BlockPositive.substLevels {k' : Nat} (L : Fin k → Level k') :
    {Γ : Scope} → {A : Term k Γ} → A.BlockPositive marks names →
      (A.substLevels L).BlockPositive marks names
  | _, .inst _ _ _ _ _, h => by
    simp only [Term.substLevels, Term.BlockPositive] at h ⊢
    exact h.imp_right (InstanceArgs.BlockPositive.substLevels L)
  | _, .var .., _ | _, .sort _, _ | _, .const .., _ | _, .ctor .., _ | _, .recursor .., _
  | _, .obs .., _ | _, .corec .., _ | _, .equality .., _ | _, .refl .., _ | _, .transp .., _
  | _, .propExt .., _ | _, .coind .., _ => by
    rw [Term.substLevels]
    trivial

theorem InstanceArgs.BlockPositive.substLevels {head : Nat → Prop} {k' : Nat}
    (L : Fin k → Level k') :
    {Γ Δ : Scope} → {as : InstanceArgs k Γ Δ} → as.BlockPositive marks names head →
      (as.substLevels L).BlockPositive marks names head
  | _, _, .nil, _ => by
    rw [InstanceArgs.substLevels]
    trivial
  | _, _, .snoc _ _, h => by
    simp only [InstanceArgs.substLevels, InstanceArgs.BlockPositive,
      Term.blockNest_substLevels] at h ⊢
    exact ⟨h.1, Term.BlockPositive.substLevels L h.2.1,
      InstanceArgs.BlockPositive.substLevels L h.2.2⟩

end

theorem Destructors.BlockPositive.substLevels {k' : Nat} (L : Fin k → Level k') :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors k Γ ns} → ds.BlockPositive marks names →
      (ds.substLevels L).BlockPositive marks names
  | _, _, .nil, _ => by
    rw [Destructors.substLevels]
    trivial
  | _, _, .cons .., h => by
    simp only [Destructors.substLevels, Destructors.BlockPositive] at h ⊢
    exact ⟨h.1.substLevels L, Destructors.BlockPositive.substLevels L h.2⟩

end Sic.Core
