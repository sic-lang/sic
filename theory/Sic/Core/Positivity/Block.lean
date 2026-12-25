module

public import Sic.Core.Nesting
public import Sic.Core.Substitution
import Sic.Core.Substitution.Nesting

/-!
# Strict Positivity in the Types of a Block

This module defines the results of the destructors of a codata type that are strictly positive in
the types of its block: each declared type that such a result goes through to an instance of the
block is marked at the parameter whose argument holds this instance.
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
  | _, _, .cons _ _ _ _ _ B _ _ ds => B.BlockPositive marks names ∧ ds.BlockPositive marks names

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

theorem Term.BlockPositive.mono {marks' : Name → Nat → Prop}
    (hm : ∀ D i, marks D i → marks' D i) :
    {Γ : Scope} → {A : Term k Γ} → A.BlockPositive marks names → A.BlockPositive marks' names
  | _, .inst D _ _ _ _, h => by
    simp only [Term.BlockPositive] at h ⊢
    exact h.imp_right (InstanceArgs.BlockPositive.mono hm (hm D))
  | _, .var .., _ | _, .sort _, _ | _, .const .., _ | _, .ctor .., _ | _, .recursor .., _
  | _, .obs .., _ | _, .corec .., _ | _, .equality .., _ | _, .refl .., _ | _, .transp .., _
  | _, .propExt .., _ | _, .proj .., _ | _, .coind .., _ => trivial

theorem InstanceArgs.BlockPositive.mono {marks' : Name → Nat → Prop}
    (hm : ∀ D i, marks D i → marks' D i) {head head' : Nat → Prop}
    (hh : ∀ i, head i → head' i) :
    {Γ Δ : Scope} → {as : InstanceArgs k Γ Δ} → as.BlockPositive marks names head →
      as.BlockPositive marks' names head'
  | _, _, .nil, _ => trivial
  | _, _, .snoc _ _, h => by
    simp only [InstanceArgs.BlockPositive] at h ⊢
    exact ⟨fun hB => hh _ (h.1 hB), Term.BlockPositive.mono hm h.2.1,
      InstanceArgs.BlockPositive.mono hm hh h.2.2⟩

end

theorem Destructors.BlockPositive.mono {marks' : Name → Nat → Prop}
    (hm : ∀ D i, marks D i → marks' D i) :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors k Γ ns} → ds.BlockPositive marks names →
      ds.BlockPositive marks' names
  | _, _, .nil, _ => trivial
  | _, _, .cons .., h => ⟨h.1.mono hm, Destructors.BlockPositive.mono hm h.2⟩

mutual

/-- A type that holds no type of the block is strictly positive in them at any marks. -/
theorem Term.blockPositive_of_plain (marks : Name → Nat → Prop) :
    {Γ : Scope} → {A : Term k Γ} → A.blockNest names = .plain → A.BlockPositive marks names
  | _, .inst D _ _ _ _, h => by
    simp only [Term.blockNest, Term.nest, Nest.marks] at h
    simp only [Term.BlockPositive]
    by_cases hD : D ∈ names
    · exact .inl hD
    · simp only [hD, ↓reduceIte] at h
      exact .inr (InstanceArgs.blockPositive_of_plain marks (Nest.all_isPlain_of_ofArgs h))
  | _, .var .., _ | _, .sort _, _ | _, .const .., _ | _, .ctor .., _ | _, .recursor .., _
  | _, .obs .., _ | _, .corec .., _ | _, .equality .., _ | _, .refl .., _ | _, .transp .., _
  | _, .propExt .., _ | _, .proj .., _ | _, .coind .., _ => trivial

theorem InstanceArgs.blockPositive_of_plain (marks : Name → Nat → Prop) {head : Nat → Prop} :
    {Γ Δ : Scope} → {as : InstanceArgs k Γ Δ} →
      (as.nest (Nest.marks names id) Nesting.plain).all Nest.isPlain = true →
        as.BlockPositive marks names head
  | _, _, .nil, _ => trivial
  | _, _, .snoc _ B, h => by
    rw [InstanceArgs.nest, List.all_cons, Bool.and_eq_true, Nesting.liftN_plain_eq] at h
    have hB : B.blockNest names = .plain := Nest.isPlain_iff.1 h.1
    simp only [InstanceArgs.BlockPositive]
    exact ⟨fun h => absurd hB h, Term.blockPositive_of_plain marks hB,
      InstanceArgs.blockPositive_of_plain marks h.2⟩

end

theorem Destructors.Plain.blockPositive (marks : Name → Nat → Prop) :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors k Γ ns} → ds.Plain names →
      ds.BlockPositive marks names
  | _, _, .nil, _ => trivial
  | _, _, .cons .., h => ⟨Term.blockPositive_of_plain marks h.cons_inv.1,
      Destructors.Plain.blockPositive marks h.cons_inv.2⟩

mutual

theorem Term.BlockPositive.substLevels {k' : Nat} (L : Fin k → Level k') :
    {Γ : Scope} → {A : Term k Γ} → A.BlockPositive marks names →
      (A.substLevels L).BlockPositive marks names
  | _, .inst _ _ _ _ _, h => by
    simp only [Term.substLevels, Term.BlockPositive] at h ⊢
    exact h.imp_right (InstanceArgs.BlockPositive.substLevels L)
  | _, .var .., _ | _, .sort _, _ | _, .const .., _ | _, .ctor .., _ | _, .recursor .., _
  | _, .obs .., _ | _, .corec .., _ | _, .equality .., _ | _, .refl .., _ | _, .transp .., _
  | _, .propExt .., _ | _, .proj .., _ | _, .coind .., _ => by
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

mutual

theorem Term.blockPositive_rename :
    {Γ Γ' : Scope} → {α : Ren Γ' Γ} → {A : Term k Γ} →
      ((A.rename α).BlockPositive marks names ↔ A.BlockPositive marks names)
  | _, _, _, .inst _ _ _ _ _ => by
    simp only [Term.rename, Term.BlockPositive]
    exact or_congr_right InstanceArgs.blockPositive_rename
  | _, _, _, .var .. | _, _, _, .sort _ | _, _, _, .const .. | _, _, _, .ctor ..
  | _, _, _, .recursor .. | _, _, _, .obs .. | _, _, _, .corec .. | _, _, _, .equality ..
  | _, _, _, .refl .. | _, _, _, .transp .. | _, _, _, .propExt .. | _, _, _, .proj ..
  | _, _, _, .coind .. => by
    rw [Term.rename]
    exact Iff.rfl

theorem InstanceArgs.blockPositive_rename {head : Nat → Prop} :
    {Γ Γ' Δ : Scope} → {α : Ren Γ' Γ} → {as : InstanceArgs k Γ Δ} →
      ((as.rename α).BlockPositive marks names head ↔ as.BlockPositive marks names head)
  | _, _, _, _, .nil => by
    rw [InstanceArgs.rename]
    exact Iff.rfl
  | _, _, _, _, .snoc _ _ => by
    simp only [InstanceArgs.rename, InstanceArgs.BlockPositive, Term.blockNest_rename]
    exact and_congr_right fun _ =>
      and_congr Term.blockPositive_rename InstanceArgs.blockPositive_rename

end

theorem Destructors.blockPositive_rename :
    {Γ Γ' : Scope} → {α : Ren Γ' Γ} → {ns : List Name} → {ds : Destructors k Γ ns} →
      ((ds.rename α).BlockPositive marks names ↔ ds.BlockPositive marks names)
  | _, _, _, _, .nil => Iff.rfl
  | _, _, _, _, .cons .. => by
    simp only [Destructors.rename, Destructors.BlockPositive]
    exact and_congr Term.blockPositive_rename Destructors.blockPositive_rename

mutual

theorem Term.BlockPositive.and {marks' : Name → Nat → Prop} :
    {Γ : Scope} → {A : Term k Γ} → A.BlockPositive marks names → A.BlockPositive marks' names →
      A.BlockPositive (fun D i => marks D i ∧ marks' D i) names
  | _, .inst _ _ _ _ _, h, h' => by
    simp only [Term.BlockPositive] at h h' ⊢
    exact h.elim .inl fun h => h'.imp_right (InstanceArgs.BlockPositive.and h)
  | _, .var .., _, _ | _, .sort _, _, _ | _, .const .., _, _ | _, .ctor .., _, _
  | _, .recursor .., _, _ | _, .obs .., _, _ | _, .corec .., _, _ | _, .equality .., _, _
  | _, .refl .., _, _ | _, .transp .., _, _ | _, .propExt .., _, _ | _, .proj .., _, _
  | _, .coind .., _, _ => trivial

theorem InstanceArgs.BlockPositive.and {marks' : Name → Nat → Prop} {head head' : Nat → Prop} :
    {Γ Δ : Scope} → {as : InstanceArgs k Γ Δ} → as.BlockPositive marks names head →
      as.BlockPositive marks' names head' →
        as.BlockPositive (fun D i => marks D i ∧ marks' D i) names fun i => head i ∧ head' i
  | _, _, .nil, _, _ => trivial
  | _, _, .snoc _ _, h, h' => by
    simp only [InstanceArgs.BlockPositive] at h h' ⊢
    exact ⟨fun hB => ⟨h.1 hB, h'.1 hB⟩, Term.BlockPositive.and h.2.1 h'.2.1,
      InstanceArgs.BlockPositive.and h.2.2 h'.2.2⟩

end

/-- Destructors strictly positive in the types of the block at two marks are so at the types that
both mark. -/
theorem Destructors.BlockPositive.and {marks' : Name → Nat → Prop} :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors k Γ ns} → ds.BlockPositive marks names →
      ds.BlockPositive marks' names → ds.BlockPositive (fun D i => marks D i ∧ marks' D i) names
  | _, _, .nil, _, _ => trivial
  | _, _, .cons .., h, h' => ⟨h.1.and h'.1, Destructors.BlockPositive.and h.2 h'.2⟩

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
