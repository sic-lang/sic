module

public import Sic.Core.Prelude
public import Sic.Core.Syntax.LevelEquiv
import Sic.Core.Meaning.Levels.Substitution

/-!
# Positions Equal up to Their Levels

This module states that the positions of the corecursors, and their types, are equal up to their
levels when the states, the sorts and the types that they are built from are.

A position packs the telescope of its state, and the sorts of the entries of this telescope give
the levels of the pack.
The reduction of a corecursor and the recursive results of a lifting build such positions, at the
levels of the sorts of their instances.

ADE have no declared types, and no positions of corecursors.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

theorem Telescope.packLevel_equiv {k : Nat} : {κs₁ κs₂ : List (Universe k)} →
    Universe.ListEquiv κs₁ κs₂ → {l₁ l₂ : Level k} → l₁ ≈ l₂ →
      Telescope.packLevel κs₁ l₁ ≈ Telescope.packLevel κs₂ l₂
  | _, _, .nil, _, _, h => h
  | _, _, .cons _ h hs, _, _, hl => fun ρ => by
    show Level.value ρ (.max _ (Telescope.packLevel _ _)) =
      Level.value ρ (.max _ (Telescope.packLevel _ _))
    simp only [Level.value]
    rw [h ρ, Telescope.packLevel_equiv hs hl ρ]

theorem Telescope.LevelEquiv.pack {k : Nat} : {Γ : Scope} → {ps : List Parameter} →
    {Θ₁ Θ₂ : Telescope k Γ ps} → Telescope.LevelEquiv Θ₁ Θ₂ →
    {κs₁ κs₂ : List (Universe k)} → Universe.ListEquiv κs₁ κs₂ → {l₁ l₂ : Level k} → l₁ ≈ l₂ →
      Term.LevelEquiv (Θ₁.pack κs₁ l₁) (Θ₂.pack κs₂ l₂)
  | _, [], _, _, .nil, _, _, _, _, _, hl =>
    .inst _ _ _ (.cons hl .nil) .nil
  | _, _ :: _, _, _, .cons _ _ hA hΘ, _, _, .nil, _, _, hl =>
    .inst _ _ _ (.cons hl (.cons (Telescope.packLevel_equiv .nil hl) .nil))
      (.snoc (.snoc .nil hA) (hΘ.pack .nil hl))
  | _, _ :: _, _, _, .cons _ _ hA hΘ, _, _, .cons _ h hs, _, _, hl =>
    .inst _ _ _ (.cons h (.cons (Telescope.packLevel_equiv hs hl) .nil))
      (.snoc (.snoc .nil hA) (hΘ.pack hs hl))

theorem Args.LevelEquiv.pack {k : Nat} {Γ : Scope} : {ps : List Parameter} →
    {ts₁ ts₂ : Args k Γ ps} → Args.LevelEquiv ts₁ ts₂ → {Θ₁ Θ₂ : Telescope k Γ ps} →
    Telescope.LevelEquiv Θ₁ Θ₂ → {κs₁ κs₂ : List (Universe k)} → Universe.ListEquiv κs₁ κs₂ →
    {l₁ l₂ : Level k} → l₁ ≈ l₂ → Term.LevelEquiv (ts₁.pack Θ₁ κs₁ l₁) (ts₂.pack Θ₂ κs₂ l₂)
  | [], _, _, .nil, _, _, .nil, _, _, _, _, _, hl => .ctor _ _ _ _ (.cons hl .nil) .nil .nil
  | _ :: _, _, _, .cons ht hts, _, _, .cons _ _ hA hΘ, _, _, .nil, _, _, hl =>
    .ctor _ _ _ _ (.cons hl (.cons (Telescope.packLevel_equiv .nil hl) .nil))
      (.snoc (.snoc .nil hA) (hΘ.pack .nil hl))
      (.cons ht (.cons (hts.pack (hΘ.subst₀ (Subst₀.LevelEquiv.single ht)) .nil hl) .nil))
  | _ :: _, _, _, .cons ht hts, _, _, .cons _ _ hA hΘ, _, _, .cons _ h hs, _, _, hl =>
    .ctor _ _ _ _ (.cons h (.cons (Telescope.packLevel_equiv hs hl) .nil))
      (.snoc (.snoc .nil hA) (hΘ.pack hs hl))
      (.cons ht (.cons (hts.pack (hΘ.subst₀ (Subst₀.LevelEquiv.single ht)) hs hl) .nil))

/-- The positions of new states equal up to their levels, at sorts of the same quality and of
equivalent levels, are equal up to their levels. -/
theorem Term.position_levelEquiv {k : Nat} {Γ : Scope} {ps : List Parameter}
    {κ₁ κ₂ : Universe k} (hq : κ₁.quality = κ₂.quality) (hl : κ₁.level ≈ κ₂.level) (r χ : Grade)
    {S₁ S₂ : Telescope k Γ ps} (hS : Telescope.LevelEquiv S₁ S₂) {κs₁ κs₂ : List (Universe k)}
    (hκs : Universe.ListEquiv κs₁ κs₂) {ts₁ ts₂ : Args k Γ ps} (hts : Args.LevelEquiv ts₁ ts₂)
    {T₁ T₂ : Term k Γ} (hT : Term.LevelEquiv T₁ T₂) :
    Term.LevelEquiv (Term.position κ₁ r χ S₁ κs₁ ts₁ T₁)
      (Term.position κ₂ r χ S₂ κs₂ ts₂ T₂) := by
  obtain ⟨s, l₁⟩ := κ₁
  obtain ⟨_, l₂⟩ := κ₂
  cases hq
  have h0 := Telescope.packLevel_equiv hκs (Level.equivalence.refl .zero)
  exact .ctor _ _ _ _ (.cons (Telescope.packLevel_equiv hκs h0) (.cons hl .nil))
    (.snoc (.snoc .nil (hS.pack hκs h0)) hT) (.cons (hts.pack hS hκs h0) .nil)

/-- The types of the positions of states equal up to their levels, at sorts of the same quality and
of equivalent levels, are equal up to their levels. -/
theorem Term.positions_levelEquiv {k : Nat} {Γ : Scope} {ps : List Parameter}
    {κ₁ κ₂ : Universe k} (hq : κ₁.quality = κ₂.quality) (hl : κ₁.level ≈ κ₂.level) (r χ : Grade)
    {S₁ S₂ : Telescope k Γ ps} (hS : Telescope.LevelEquiv S₁ S₂) {κs₁ κs₂ : List (Universe k)}
    (hκs : Universe.ListEquiv κs₁ κs₂) {T₁ T₂ : Term k Γ} (hT : Term.LevelEquiv T₁ T₂) :
    Term.LevelEquiv (Term.positions κ₁ r χ S₁ κs₁ T₁) (Term.positions κ₂ r χ S₂ κs₂ T₂) := by
  obtain ⟨s, l₁⟩ := κ₁
  obtain ⟨_, l₂⟩ := κ₂
  cases hq
  have h0 := Telescope.packLevel_equiv hκs (Level.equivalence.refl .zero)
  exact .inst _ _ _ (.cons (Telescope.packLevel_equiv hκs h0) (.cons hl .nil))
    (.snoc (.snoc .nil (hS.pack hκs h0)) hT)

end Sic.Core
