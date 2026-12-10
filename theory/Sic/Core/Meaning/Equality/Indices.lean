module

public import Sic.Core.Syntax
public import Sic.Math.Relation

/-!
# Relations of a Block Indexed by the Arguments That Vary

This module defines the fixed points that give the equality and the truth of the types of a block
whose parameters vary: a family of predicates for each type of the block and each closed argument of
the parameters that vary, indexed by a type `Idx` of these arguments.
The predicates hold of pairs of terms for the equality and of the unit for the truth.

The family respects a relation `E` between the arguments, which the fixed point takes as a datum
rather than from the meaning of the parameters that vary: the meaning of a parameter whose type
lives at the level of the block or above is not defined when the relations of this level are, so
that a relation read from it would make the graph of the level refer to itself in the premise of a
premise.
The least fixed point is the least family that respects `E` and is closed under one step `F` at each
argument related to itself by `E`, its support, and the greatest one is the greatest family that
respects `E` and is consistent with `F` on the support.
Neither depends on the datum: two data whose steps grow with the family and are the same at two
arguments that the datum relates, and which give the same step at an argument of both supports, give
the same fixed point at an argument of both supports, by `Family.lfp_iff` and `Family.gfp_iff`, so
that the graph keeps one relation for each type.
-/

@[expose] public section

namespace Sic.Core

open Sic.Math (IsPer)

/-! ## Families

A family gives a predicate to each type of a block at each closed argument of its parameters that
vary, and respects a relation between these arguments. -/

/-- A relation between the closed arguments of the parameters that vary of the types of a block,
for each type of the block. -/
abbrev IndexRel (Idx : Type) : Type := Name → Idx → Idx → Prop

/-- A predicate on `α` for each type of a block at each closed argument of its parameters that
vary. -/
abbrev Family (Idx α : Type) : Type := Name → Idx → α → Prop

/-- The family `X` gives the same predicate at the arguments that `E` relates. -/
def Family.Respects {Idx α : Type} (E : IndexRel Idx) (X : Family Idx α) : Prop :=
  ∀ D b b', E D b b' → ∀ a, X D b a ↔ X D b' a

/-- The equivalence that the relations `E₁` and `E₂` generate. -/
inductive IndexRel.Join {Idx : Type} (E₁ E₂ : IndexRel Idx) : IndexRel Idx where
  /-- A pair of `E₁`. -/
  | left {D : Name} {b b' : Idx} (h : E₁ D b b') : IndexRel.Join E₁ E₂ D b b'
  /-- A pair of `E₂`. -/
  | right {D : Name} {b b' : Idx} (h : E₂ D b b') : IndexRel.Join E₁ E₂ D b b'
  /-- A pair of the join, inverted. -/
  | symm {D : Name} {b b' : Idx} (h : IndexRel.Join E₁ E₂ D b b') : IndexRel.Join E₁ E₂ D b' b
  /-- Two pairs of the join, composed. -/
  | trans {D : Name} {b b' b'' : Idx} (h : IndexRel.Join E₁ E₂ D b b')
      (h' : IndexRel.Join E₁ E₂ D b' b'') : IndexRel.Join E₁ E₂ D b b''

/-- A property `Q₁` of the arguments of the support of `E₁` and a property `Q₂` of those of the
support of `E₂`, each the same at two arguments that its relation relates and both the same at an
argument of both supports, together give the same property at two arguments that the join of the
relations relates. -/
theorem IndexRel.Join.iff {Idx : Type} {E₁ E₂ : IndexRel Idx} (hE₁ : ∀ D, IsPer (E₁ D))
    (hE₂ : ∀ D, IsPer (E₂ D))
    {D : Name} {Q₁ Q₂ : Idx → Prop} (hb₁ : ∀ {b b'}, E₁ D b b' → (Q₁ b ↔ Q₁ b'))
    (hb₂ : ∀ {b b'}, E₂ D b b' → (Q₂ b ↔ Q₂ b'))
    (hag : ∀ {b}, E₁ D b b → E₂ D b b → (Q₁ b ↔ Q₂ b)) {b b' : Idx}
    (h : IndexRel.Join E₁ E₂ D b b') :
    (E₁ D b b ∧ Q₁ b ∨ E₂ D b b ∧ Q₂ b) ↔ (E₁ D b' b' ∧ Q₁ b' ∨ E₂ D b' b' ∧ Q₂ b') := by
  suffices H : ∀ {D' b b'}, IndexRel.Join E₁ E₂ D' b b' → D' = D →
      ((E₁ D b b ∧ Q₁ b ∨ E₂ D b b ∧ Q₂ b) ↔ (E₁ D b' b' ∧ Q₁ b' ∨ E₂ D b' b' ∧ Q₂ b')) from
    H h rfl
  clear h
  intro D' b b' h
  induction h with
  | left h =>
    intro hD; subst hD
    have l := (hE₁ _).left h; have r := (hE₁ _).right h
    constructor
    · rintro (⟨_, hq⟩ | ⟨h₂, hq⟩)
      · exact .inl ⟨r, (hb₁ h).1 hq⟩
      · exact .inl ⟨r, (hb₁ h).1 ((hag l h₂).2 hq)⟩
    · rintro (⟨_, hq⟩ | ⟨h₂, hq⟩)
      · exact .inl ⟨l, (hb₁ h).2 hq⟩
      · exact .inl ⟨l, (hb₁ h).2 ((hag r h₂).2 hq)⟩
  | right h =>
    intro hD; subst hD
    have l := (hE₂ _).left h; have r := (hE₂ _).right h
    constructor
    · rintro (⟨h₁, hq⟩ | ⟨_, hq⟩)
      · exact .inr ⟨r, (hb₂ h).1 ((hag h₁ l).1 hq)⟩
      · exact .inr ⟨r, (hb₂ h).1 hq⟩
    · rintro (⟨h₁, hq⟩ | ⟨_, hq⟩)
      · exact .inr ⟨l, (hb₂ h).2 ((hag h₁ r).1 hq)⟩
      · exact .inr ⟨l, (hb₂ h).2 hq⟩
  | symm _ ih => exact fun hD => (ih hD).symm
  | trans _ _ ih ih' => exact fun hD => (ih hD).trans (ih' hD)

/-! ## Fixed Points

The equality and the truth of the types of a block whose parameters vary are fixed points of a step
on the families that respect the datum, taken on its support. -/

section FixedPoints

variable {Idx α : Type}

theorem Family.Respects.of_join_left {E₁ E₂ : IndexRel Idx} {X : Family Idx α}
    (h : X.Respects (IndexRel.Join E₁ E₂)) : X.Respects E₁ :=
  fun D b b' hb => h D b b' (.left hb)

theorem Family.Respects.of_join_right {E₁ E₂ : IndexRel Idx} {X : Family Idx α}
    (h : X.Respects (IndexRel.Join E₁ E₂)) : X.Respects E₂ :=
  fun D b b' hb => h D b b' (.right hb)

/-- The step `F` grows with the family on the support of `E`, for the families that respect `E`. -/
def Family.Mono (E : IndexRel Idx) (F : Family Idx α → Family Idx α) : Prop :=
  ∀ X Y : Family Idx α, X.Respects E → Y.Respects E →
    (∀ D b, E D b b → ∀ a, X D b a → Y D b a) → ∀ D b, E D b b → ∀ a, F X D b a → F Y D b a

/-- The step `F` is the same at two arguments that `E` relates, for the families that respect
`E`. -/
def Family.Bisim (E : IndexRel Idx) (F : Family Idx α → Family Idx α) : Prop :=
  ∀ X : Family Idx α, X.Respects E → ∀ D b b', E D b b' → ∀ a, F X D b a ↔ F X D b' a

/-- The steps `F₁` and `F₂` are the same at an argument of the supports of `E₁` and `E₂`, for the
families that respect both. -/
def Family.Agree (E₁ E₂ : IndexRel Idx) (F₁ F₂ : Family Idx α → Family Idx α) : Prop :=
  ∀ X : Family Idx α, X.Respects E₁ → X.Respects E₂ → ∀ D b, E₁ D b b → E₂ D b b → ∀ a,
    F₁ X D b a ↔ F₂ X D b a

theorem Family.Agree.symm {E₁ E₂ : IndexRel Idx} {F₁ F₂ : Family Idx α → Family Idx α}
    (h : Family.Agree E₁ E₂ F₁ F₂) : Family.Agree E₂ E₁ F₂ F₁ :=
  fun X hX₂ hX₁ D b hb₂ hb₁ a => (h X hX₁ hX₂ D b hb₁ hb₂ a).symm

/-- The least family that respects `E` and is closed under the step `F` at each argument of the
support of `E`: `(eq_μ)` and `(true_μ)` at the arguments that vary. -/
def Family.lfp (E : IndexRel Idx) (F : Family Idx α → Family Idx α) : Family Idx α :=
  fun D b a => ∀ X : Family Idx α, X.Respects E →
    (∀ D b, E D b b → ∀ a, F X D b a → X D b a) → X D b a

/-- The greatest family that respects `E` and is consistent with the step `F` at each argument of
the support of `E`: `(eq_ν)` and `(true_ν)` at the arguments that vary. -/
def Family.gfp (E : IndexRel Idx) (F : Family Idx α → Family Idx α) : Family Idx α :=
  fun D b a => ∃ X : Family Idx α, X.Respects E ∧
    (∀ D b, E D b b → ∀ a, X D b a → F X D b a) ∧ X D b a

theorem Family.lfp_respects {E : IndexRel Idx} {F : Family Idx α → Family Idx α} :
    (Family.lfp E F).Respects E :=
  fun D b b' hb a =>
    ⟨fun h X hX hcl => (hX D b b' hb a).1 (h X hX hcl),
      fun h X hX hcl => (hX D b b' hb a).2 (h X hX hcl)⟩

theorem Family.lfp_least {E : IndexRel Idx} {F : Family Idx α → Family Idx α}
    {X : Family Idx α} (hX : X.Respects E) (hcl : ∀ D b, E D b b → ∀ a, F X D b a → X D b a)
    {D : Name} {b : Idx} {a : α} (h : Family.lfp E F D b a) : X D b a :=
  h X hX hcl

theorem Family.lfp_closed {E : IndexRel Idx} {F : Family Idx α → Family Idx α}
    (hm : Family.Mono E F) :
    ∀ D b, E D b b → ∀ a, F (Family.lfp E F) D b a → Family.lfp E F D b a :=
  fun D b hb a h X hX hcl =>
    hcl D b hb a (hm _ X Family.lfp_respects hX (fun _ _ _ _ h' => h' X hX hcl) D b hb a h)

theorem Family.gfp_respects {E : IndexRel Idx} {F : Family Idx α → Family Idx α} :
    (Family.gfp E F).Respects E :=
  fun D b b' hb a =>
    ⟨fun ⟨X, hX, hc, h⟩ => ⟨X, hX, hc, (hX D b b' hb a).1 h⟩,
      fun ⟨X, hX, hc, h⟩ => ⟨X, hX, hc, (hX D b b' hb a).2 h⟩⟩

theorem Family.gfp_greatest {E : IndexRel Idx} {F : Family Idx α → Family Idx α}
    {X : Family Idx α} (hX : X.Respects E) (hc : ∀ D b, E D b b → ∀ a, X D b a → F X D b a)
    {D : Name} {b : Idx} {a : α} (h : X D b a) : Family.gfp E F D b a :=
  ⟨X, hX, hc, h⟩

theorem Family.gfp_consistent {E : IndexRel Idx} {F : Family Idx α → Family Idx α}
    (hm : Family.Mono E F) :
    ∀ D b, E D b b → ∀ a, Family.gfp E F D b a → F (Family.gfp E F) D b a :=
  fun D b hb a ⟨X, hX, hc, h⟩ =>
    hm X _ hX Family.gfp_respects (fun _ _ _ _ h' => ⟨X, hX, hc, h'⟩) D b hb a (hc D b hb a h)

/-- The least fixed point given by a datum is contained in the one that a second datum gives, at an
argument of the support of the second one.
The proof turns a family closed for the second datum into one closed for the first: at each
argument, the intersection of the family at the arguments of the support of the second datum that
the join of the two relations relates to it. -/
theorem Family.lfp_le {E₁ E₂ : IndexRel Idx} {F₁ F₂ : Family Idx α → Family Idx α}
    (hE₁ : ∀ D, IsPer (E₁ D)) (hE₂ : ∀ D, IsPer (E₂ D))
    (hb₁ : Family.Bisim E₁ F₁) (hb₂ : Family.Bisim E₂ F₂)
    (hm₂ : Family.Mono E₂ F₂) (hag : Family.Agree E₁ E₂ F₁ F₂) {D : Name} {b₀ : Idx}
    (h₀ : E₂ D b₀ b₀) {a : α} (h : Family.lfp E₁ F₁ D b₀ a) : Family.lfp E₂ F₂ D b₀ a := by
  intro X hX hcl
  let X' : Family Idx α := fun D b a =>
    ∀ b', E₂ D b' b' → IndexRel.Join E₁ E₂ D b b' → X D b' a
  have hX' : X'.Respects (IndexRel.Join E₁ E₂) := fun D b b' hb a =>
    ⟨fun h b'' h₂ hj => h b'' h₂ (.trans hb hj), fun h b'' h₂ hj => h b'' h₂ (.trans (.symm hb) hj)⟩
  have hle : ∀ D b, E₂ D b b → ∀ a, X' D b a → X D b a := fun D b hb a h => h b hb (.right hb)
  refine h X' hX'.of_join_left (fun D b hb a hF b' hb' hj => ?_) b₀ h₀ (.right h₀)
  have hF' := (IndexRel.Join.iff (Q₁ := fun b => F₁ X' D b a) (Q₂ := fun b => F₂ X' D b a)
    hE₁ hE₂ (fun h => hb₁ X' hX'.of_join_left D _ _ h a)
    (fun h => hb₂ X' hX'.of_join_right D _ _ h a)
    (fun h₁ h₂ => hag X' hX'.of_join_left hX'.of_join_right D _ h₁ h₂ a) hj).1 (.inl ⟨hb, hF⟩)
  have hF₂ : F₂ X' D b' a := hF'.elim
    (fun h => (hag X' hX'.of_join_left hX'.of_join_right D b' h.1 hb' a).1 h.2) (·.2)
  exact hcl D b' hb' a (hm₂ X' X hX'.of_join_right hX hle D b' hb' a hF₂)

/-- The least fixed point does not depend on the datum, at an argument of both supports. -/
theorem Family.lfp_iff {E₁ E₂ : IndexRel Idx} {F₁ F₂ : Family Idx α → Family Idx α}
    (hE₁ : ∀ D, IsPer (E₁ D)) (hE₂ : ∀ D, IsPer (E₂ D))
    (hb₁ : Family.Bisim E₁ F₁) (hb₂ : Family.Bisim E₂ F₂)
    (hm₁ : Family.Mono E₁ F₁) (hm₂ : Family.Mono E₂ F₂) (hag : Family.Agree E₁ E₂ F₁ F₂)
    {D : Name} {b₀ : Idx} (h₁ : E₁ D b₀ b₀) (h₂ : E₂ D b₀ b₀) (a : α) :
    Family.lfp E₁ F₁ D b₀ a ↔ Family.lfp E₂ F₂ D b₀ a :=
  ⟨Family.lfp_le hE₁ hE₂ hb₁ hb₂ hm₂ hag h₂, Family.lfp_le hE₂ hE₁ hb₂ hb₁ hm₁ hag.symm h₁⟩

/-- The greatest fixed point given by a datum is contained in the one that a second datum gives, at
an argument of the support of the first one.
The proof turns a family consistent for the first datum into one consistent for the second: at each
argument, the union of the family at the arguments of the support of the first datum that the join
of the two relations relates to it. -/
theorem Family.gfp_le {E₁ E₂ : IndexRel Idx} {F₁ F₂ : Family Idx α → Family Idx α}
    (hE₁ : ∀ D, IsPer (E₁ D)) (hE₂ : ∀ D, IsPer (E₂ D))
    (hb₁ : Family.Bisim E₁ F₁) (hb₂ : Family.Bisim E₂ F₂)
    (hm₁ : Family.Mono E₁ F₁) (hag : Family.Agree E₁ E₂ F₁ F₂) {D : Name} {b₀ : Idx}
    (h₀ : E₁ D b₀ b₀) {a : α} (h : Family.gfp E₁ F₁ D b₀ a) : Family.gfp E₂ F₂ D b₀ a := by
  obtain ⟨X, hX, hcons, hx⟩ := h
  let X' : Family Idx α := fun D b a =>
    ∃ b', E₁ D b' b' ∧ IndexRel.Join E₁ E₂ D b' b ∧ X D b' a
  have hX' : X'.Respects (IndexRel.Join E₁ E₂) := fun D b b' hb a =>
    ⟨fun ⟨b'', h₁, hj, h⟩ => ⟨b'', h₁, .trans hj hb, h⟩,
      fun ⟨b'', h₁, hj, h⟩ => ⟨b'', h₁, .trans hj (.symm hb), h⟩⟩
  have hle : ∀ D b, E₁ D b b → ∀ a, X D b a → X' D b a := fun D b hb a h => ⟨b, hb, .left hb, h⟩
  refine ⟨X', hX'.of_join_right, fun D b hb a ⟨b', hb', hj, hx'⟩ => ?_, b₀, h₀, .left h₀, hx⟩
  have hF := hm₁ X X' hX hX'.of_join_left hle D b' hb' a (hcons D b' hb' a hx')
  have hF' := (IndexRel.Join.iff (Q₁ := fun b => F₁ X' D b a) (Q₂ := fun b => F₂ X' D b a)
    hE₁ hE₂ (fun h => hb₁ X' hX'.of_join_left D _ _ h a)
    (fun h => hb₂ X' hX'.of_join_right D _ _ h a)
    (fun h₁ h₂ => hag X' hX'.of_join_left hX'.of_join_right D _ h₁ h₂ a) hj).1 (.inl ⟨hb', hF⟩)
  exact hF'.elim (fun h => (hag X' hX'.of_join_left hX'.of_join_right D b h.1 hb a).1 h.2) (·.2)

/-- The greatest fixed point does not depend on the datum, at an argument of both supports. -/
theorem Family.gfp_iff {E₁ E₂ : IndexRel Idx} {F₁ F₂ : Family Idx α → Family Idx α}
    (hE₁ : ∀ D, IsPer (E₁ D)) (hE₂ : ∀ D, IsPer (E₂ D))
    (hb₁ : Family.Bisim E₁ F₁) (hb₂ : Family.Bisim E₂ F₂)
    (hm₁ : Family.Mono E₁ F₁) (hm₂ : Family.Mono E₂ F₂) (hag : Family.Agree E₁ E₂ F₁ F₂)
    {D : Name} {b₀ : Idx} (h₁ : E₁ D b₀ b₀) (h₂ : E₂ D b₀ b₀) (a : α) :
    Family.gfp E₁ F₁ D b₀ a ↔ Family.gfp E₂ F₂ D b₀ a :=
  ⟨Family.gfp_le hE₁ hE₂ hb₁ hb₂ hm₁ hag h₁, Family.gfp_le hE₂ hE₁ hb₂ hb₁ hm₂ hag.symm h₂⟩

end FixedPoints

end Sic.Core
