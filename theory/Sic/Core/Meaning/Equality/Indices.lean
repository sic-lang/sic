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

/-- The family `X` gives the same predicate at the arguments that `E` relates.
RFC: `\mathsf{resp}_{\mathcal{I}}` -/
def Family.Respects {Idx α : Type} (E : IndexRel Idx) (X : Family Idx α) : Prop :=
  ∀ D b b', E D b b' → ∀ a, X D b a ↔ X D b' a

/-- The family `X` on the support of `E`, and empty elsewhere.
RFC: `\mathsf{restrict}_{\mathcal{I}}` -/
def Family.restrict {Idx α : Type} (X : Family Idx α) (E : IndexRel Idx) : Family Idx α :=
  fun D b a => E D b b ∧ X D b a

theorem Family.Respects.restrict {Idx α : Type} {E : IndexRel Idx} {X : Family Idx α}
    (hE : ∀ D, IsPer (E D)) (hX : X.Respects E) : (X.restrict E).Respects E :=
  fun D b b' hb a => ⟨fun h => ⟨(hE D).right hb, (hX D b b' hb a).1 h.2⟩,
    fun h => ⟨(hE D).left hb, (hX D b b' hb a).2 h.2⟩⟩

theorem Family.Respects.eq {Idx α : Type} {E : IndexRel Idx} {X : Family Idx α}
    (hX : X.Respects E) {D : Name} {b b' : Idx} (hb : E D b b') : X D b = X D b' :=
  funext fun a => propext (hX D b b' hb a)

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

/-- The least fixed point is the step of itself on the support. -/
theorem Family.lfp_inv {E : IndexRel Idx} {F : Family Idx α → Family Idx α}
    (hE : ∀ D, IsPer (E D)) (hm : Family.Mono E F) (hb : Family.Bisim E F) {D : Name} {b : Idx}
    (h₀ : E D b b) {a : α} (h : Family.lfp E F D b a) : F (Family.lfp E F) D b a :=
  let X : Family Idx α := fun D b a => E D b b → F (Family.lfp E F) D b a
  have hX : X.Respects E := fun D b b' hbb a =>
    ⟨fun h _ => (hb _ Family.lfp_respects D b b' hbb a).1 (h ((hE D).left hbb)),
      fun h _ => (hb _ Family.lfp_respects D b b' hbb a).2 (h ((hE D).right hbb))⟩
  h X hX (fun D b hb' a hF _ => hm X _ hX Family.lfp_respects
    (fun D b hb a h => Family.lfp_closed hm D b hb a (h hb)) D b hb' a hF) h₀

/-- The greatest fixed point contains the step of itself on the support. -/
theorem Family.gfp_fold {E : IndexRel Idx} {F : Family Idx α → Family Idx α}
    (hE : ∀ D, IsPer (E D)) (hm : Family.Mono E F) (hb : Family.Bisim E F) {D : Name} {b : Idx}
    (h₀ : E D b b) {a : α} (h : F (Family.gfp E F) D b a) : Family.gfp E F D b a :=
  let X : Family Idx α := fun D b a => Family.gfp E F D b a ∨ E D b b ∧ F (Family.gfp E F) D b a
  have hX : X.Respects E := fun D b b' hbb a =>
    ⟨fun h => h.elim (fun h => .inl ((Family.gfp_respects D b b' hbb a).1 h))
        fun h => .inr ⟨(hE D).right hbb, (hb _ Family.gfp_respects D b b' hbb a).1 h.2⟩,
      fun h => h.elim (fun h => .inl ((Family.gfp_respects D b b' hbb a).2 h))
        fun h => .inr ⟨(hE D).left hbb, (hb _ Family.gfp_respects D b b' hbb a).2 h.2⟩⟩
  have hle : ∀ D b, E D b b → ∀ a, Family.gfp E F D b a → X D b a := fun _ _ _ _ h => .inl h
  Family.gfp_greatest hX (fun D b hb' a h => h.elim
    (fun h => hm _ X Family.gfp_respects hX hle D b hb' a (Family.gfp_consistent hm D b hb' a h))
    fun h => hm _ X Family.gfp_respects hX hle D b hb' a h.2) (.inr ⟨h₀, h⟩)

/-- The principle of coinduction up to a fixed point: a family `P` that respects `E` and is
consistent with the step up to the fixed point on the support of `E` is contained in it there. -/
theorem Family.gfp_coind {E : IndexRel Idx}
    {F : Family Idx α → Family Idx α} (hE : ∀ D, IsPer (E D)) (hm : Family.Mono E F)
    {P : Family Idx α} (hPr : P.Respects E)
    (hP : ∀ D b, E D b b → ∀ a, P D b a → F (fun D b a => Family.gfp E F D b a ∨ P D b a) D b a)
    {D : Name} {b : Idx} (hb : E D b b) {a : α} (h : P D b a) : Family.gfp E F D b a := by
  have hY : Family.Respects E (fun D b a => Family.gfp E F D b a ∨ P D b a : Family Idx α) :=
    fun D b b' hb a => or_congr (Family.gfp_respects D b b' hb a) (hPr D b b' hb a)
  let X : Family Idx α := fun D b a => Family.gfp E F D b a ∨ E D b b ∧ P D b a
  have hX : X.Respects E := fun D b b' hb a =>
    or_congr (Family.gfp_respects D b b' hb a)
      ⟨fun h => ⟨(hE D).right hb, (hPr D b b' hb a).1 h.2⟩,
        fun h => ⟨(hE D).left hb, (hPr D b b' hb a).2 h.2⟩⟩
  refine Family.gfp_greatest hX (fun D b hb a h => ?_) (.inr ⟨hb, h⟩)
  rcases h with h | ⟨-, h⟩
  · exact hm _ X Family.gfp_respects hX (fun _ _ _ _ h => .inl h) D b hb a
      (Family.gfp_consistent hm D b hb a h)
  · exact hm _ X hY hX (fun _ _ hb _ h => h.elim .inl fun h => .inr ⟨hb, h⟩) D b hb a
      (hP D b hb a h)

/-! ### Partial Equivalence Relations

The fixed points of a step on families of relations are partial equivalence relations at each
argument of the support when the step inverts and composes the families. -/

section Per

variable {β : Type}

/-- The step `F` inverts the families on the support of `E`. -/
def Family.Symm (E : IndexRel Idx) (F : Family Idx (β × β) → Family Idx (β × β)) : Prop :=
  ∀ X Y : Family Idx (β × β), X.Respects E → Y.Respects E →
    (∀ D b, E D b b → ∀ v w, X D b (v, w) → Y D b (w, v)) →
    ∀ D b, E D b b → ∀ v w, F X D b (v, w) → F Y D b (w, v)

/-- The step `F` composes the families on the support of `E` into a third one that also contains
the first one. -/
def Family.TransIncl (E : IndexRel Idx) (F : Family Idx (β × β) → Family Idx (β × β)) : Prop :=
  ∀ X Y Z : Family Idx (β × β), X.Respects E → Y.Respects E → Z.Respects E →
    (∀ D b, E D b b → ∀ u v w, X D b (u, v) → Y D b (v, w) → Z D b (u, w)) →
    (∀ D b, E D b b → ∀ u v, X D b (u, v) → Z D b (u, v)) →
    ∀ D b, E D b b → ∀ u v w, F X D b (u, v) → F Y D b (v, w) → F Z D b (u, w)

theorem Family.lfp_isPer {E : IndexRel Idx} {F : Family Idx (β × β) → Family Idx (β × β)}
    (hE : ∀ D, IsPer (E D)) (hm : Family.Mono E F) (hb : Family.Bisim E F)
    (hs : Family.Symm E F) (ht : Family.TransIncl E F) {D : Name} {b : Idx} :
    IsPer fun v w => Family.lfp E F D b (v, w) := by
  have hsymm : ∀ {v w}, Family.lfp E F D b (v, w) → Family.lfp E F D b (w, v) :=
    fun h => h (fun D b a => Family.lfp E F D b (a.2, a.1))
      (fun D b b' hbb a => Family.lfp_respects D b b' hbb (a.2, a.1))
      (fun D b hb' a hF => Family.lfp_closed hm D b hb' (a.2, a.1)
        (hs _ _ (fun D b b' hbb a => Family.lfp_respects D b b' hbb (a.2, a.1)) Family.lfp_respects
          (fun _ _ _ _ _ h => h) D b hb' a.1 a.2 hF))
  refine ⟨hsymm, fun {u v w} h₁ h₂ => ?_⟩
  let X : Family Idx (β × β) := fun D b a =>
    Family.lfp E F D b a ∧ ∀ w, Family.lfp E F D b (a.2, w) → Family.lfp E F D b (a.1, w)
  have hX : X.Respects E := fun D b b' hbb a =>
    ⟨fun ⟨h, hw⟩ => ⟨(Family.lfp_respects D b b' hbb a).1 h, fun w h' =>
        (Family.lfp_respects D b b' hbb _).1 (hw w ((Family.lfp_respects D b b' hbb _).2 h'))⟩,
      fun ⟨h, hw⟩ => ⟨(Family.lfp_respects D b b' hbb a).2 h, fun w h' =>
        (Family.lfp_respects D b b' hbb _).2 (hw w ((Family.lfp_respects D b b' hbb _).1 h'))⟩⟩
  have hle : ∀ D b, E D b b → ∀ a, X D b a → Family.lfp E F D b a := fun _ _ _ _ h => h.1
  refine (h₁ X hX (fun D b hb' a hF => ⟨Family.lfp_closed hm D b hb' a
    (hm X _ hX Family.lfp_respects hle D b hb' a hF), fun w hw => ?_⟩)).2 w h₂
  exact Family.lfp_closed hm D b hb' (a.1, w)
    (ht X _ _ hX Family.lfp_respects Family.lfp_respects (fun _ _ _ _ _ _ h h' => h.2 _ h')
      (fun D b hb u v => hle D b hb (u, v)) D b hb' a.1 a.2 w hF (Family.lfp_inv hE hm hb hb' hw))

theorem Family.gfp_isPer {E : IndexRel Idx} {F : Family Idx (β × β) → Family Idx (β × β)}
    (hs : Family.Symm E F) (hm : Family.Mono E F) (ht : Family.TransIncl E F) {D : Name}
    {b : Idx} :
    IsPer fun v w => Family.gfp E F D b (v, w) := by
  refine ⟨fun ⟨X, hX, hc, h⟩ => ?_, fun ⟨X, hX, hc, h⟩ ⟨Y, hY, hc', h'⟩ => ?_⟩
  · let X' : Family Idx (β × β) := fun D b a => X D b (a.2, a.1)
    have hX' : X'.Respects E := fun D b b' hbb a => hX D b b' hbb (a.2, a.1)
    exact ⟨X', hX', fun D b hb' a h => hs X X' hX hX' (fun _ _ _ _ _ h => h) D b hb' a.2 a.1
      (hc D b hb' (a.2, a.1) h), h⟩
  · -- The composite also contains `X`, so that the step composes the families into it.
    let Z : Family Idx (β × β) := fun D b a => (∃ v, X D b (a.1, v) ∧ Y D b (v, a.2)) ∨ X D b a
    have hZ : Z.Respects E := fun D b b' hbb a =>
      or_congr ⟨fun ⟨v, h, h'⟩ => ⟨v, (hX D b b' hbb _).1 h, (hY D b b' hbb _).1 h'⟩,
        fun ⟨v, h, h'⟩ => ⟨v, (hX D b b' hbb _).2 h, (hY D b b' hbb _).2 h'⟩⟩ (hX D b b' hbb a)
    refine ⟨Z, hZ, fun D b hb' a hz => ?_, .inl ⟨_, h, h'⟩⟩
    rcases hz with ⟨v, h, h'⟩ | h
    · exact ht X Y Z hX hY hZ (fun _ _ _ _ _ _ h h' => .inl ⟨_, h, h'⟩)
        (fun _ _ _ _ _ h => .inr h) D b hb' a.1 v a.2 (hc D b hb' _ h) (hc' D b hb' _ h')
    · exact hm X Z hX hZ (fun _ _ _ _ h => .inr h) D b hb' a (hc D b hb' a h)

end Per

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

/-! ### Arguments Related Outside the Datum

The least fixed point holds only on the support of `E`, so that it is the same at two arguments that
a symmetric relation relates when the relation keeps the support, and so is the greatest one, which
keeps what it relates at an argument for the arguments related to it. -/

theorem Family.lfp_support {E : IndexRel Idx} {F : Family Idx α → Family Idx α}
    (hE : ∀ D, IsPer (E D)) {D : Name} {b : Idx} {a : α} (h : Family.lfp E F D b a) : E D b b :=
  Family.lfp_least (X := fun D b _ => E D b b)
    (fun D _ _ hb _ => ⟨fun _ => (hE D).right hb, fun _ => (hE D).left hb⟩)
    (fun _ _ hb _ _ => hb) h

/-- The relation `r` keeps the support of `E`: it relates an argument of the support only to
arguments that `E` relates to it. -/
def IndexRel.KeepsSupport (E : IndexRel Idx) (r : Idx → Idx → Prop) : Prop :=
  ∀ D b b', r b b' → E D b b → E D b b'

/-! ### Fixed Points of Two Data Compared

The least fixed points of two or three data are compared one way at an argument of their supports,
when their steps are at each argument of all the supports, for families compared the same way.
The steps are compared at different families, each respecting its datum, so that the comparison
holds when one datum relates arguments that another one does not. -/

/-- The least fixed point given by a datum holds, at an argument `c` of the support of a second
datum, of what `ρ` relates at `c` to what it holds of at an argument `b`, in the least fixed point
that the second datum gives, when the steps do so at an argument of each support for families that
do so.
The proof is an induction on the first fixed point: at each argument of its support, the second one
at each argument of its support that `ρ` relates to an argument that the first datum relates to
it. -/
theorem Family.lfp_rel_at {E₁ E₂ : IndexRel Idx} {F₁ F₂ : Family Idx α → Family Idx α}
    (ρ : Name → Idx → Idx → α → α → Prop) (hE₁ : ∀ D, IsPer (E₁ D)) (hE₂ : ∀ D, IsPer (E₂ D))
    (hb₁ : Family.Bisim E₁ F₁) (hm₂ : Family.Mono E₂ F₂)
    (hF : ∀ X Y : Family Idx α, X.Respects E₁ → Y.Respects E₂ →
      (∀ D b c a a', X D b a → ρ D b c a a' → Y D c a') → ∀ D b c, E₁ D b b → E₂ D c c →
        ∀ a a', F₁ X D b a → ρ D b c a a' → F₂ Y D c a')
    {D : Name} {b₀ c₀ : Idx} (h₀ : E₂ D c₀ c₀) {a a' : α} (h : Family.lfp E₁ F₁ D b₀ a)
    (ha : ρ D b₀ c₀ a a') : Family.lfp E₂ F₂ D c₀ a' := by
  let X : Family Idx α := fun D b a =>
    E₁ D b b ∧ ∀ b', E₁ D b b' → ∀ c, E₂ D c c → ∀ a', ρ D b' c a a' → Family.lfp E₂ F₂ D c a'
  have hX : X.Respects E₁ := fun D b b' hb a =>
    ⟨fun h => ⟨(hE₁ D).right hb, fun b'' h₁ => h.2 b'' ((hE₁ D).trans hb h₁)⟩,
      fun h => ⟨(hE₁ D).left hb, fun b'' h₁ => h.2 b'' ((hE₁ D).trans ((hE₁ D).symm hb) h₁)⟩⟩
  let Y : Family Idx α := fun D c a => E₂ D c c → Family.lfp E₂ F₂ D c a
  have hY : Y.Respects E₂ := fun D b b' hb a =>
    ⟨fun h _ => (Family.lfp_respects D b b' hb a).1 (h ((hE₂ D).left hb)),
      fun h _ => (Family.lfp_respects D b b' hb a).2 (h ((hE₂ D).right hb))⟩
  have hx := h X hX fun D b hb a hFX => ⟨hb, fun b' hbb' c hc a' ha =>
    Family.lfp_closed hm₂ D c hc a' (hm₂ Y _ hY Family.lfp_respects
      (fun _ _ hd _ hy => hy hd) D c hc a'
      (hF X Y hX hY (fun _ d _ _ _ hx ha hd => hx.2 d hx.1 _ hd _ ha) D b' c
        ((hE₁ D).right hbb') hc a a' ((hb₁ X hX D b b' hbb' a).1 hFX) ha))⟩
  exact hx.2 b₀ hx.1 c₀ h₀ a' ha

/-- `Family.lfp_rel_at` for families the first of which is contained in the first fixed point. -/
theorem Family.lfp_rel_within {E₁ E₂ : IndexRel Idx} {F₁ F₂ : Family Idx α → Family Idx α}
    (ρ : Name → Idx → Idx → α → α → Prop) (hE₁ : ∀ D, IsPer (E₁ D))
    (hm₁ : Family.Mono E₁ F₁) (hb₁ : Family.Bisim E₁ F₁) (hm₂ : Family.Mono E₂ F₂)
    (hF : ∀ X Y : Family Idx α, X.Respects E₁ → Y.Respects E₂ →
      (∀ D b a, X D b a → Family.lfp E₁ F₁ D b a) →
      (∀ D b c a a', E₁ D b b → E₂ D c c → X D b a → ρ D b c a a' → Y D c a') →
      ∀ D b c, E₁ D b b → E₂ D c c → ∀ a a', F₁ X D b a → ρ D b c a a' → F₂ Y D c a')
    {D : Name} {b₀ c₀ : Idx} (h₀ : E₂ D c₀ c₀) {a a' : α} (h : Family.lfp E₁ F₁ D b₀ a)
    (ha : ρ D b₀ c₀ a a') : Family.lfp E₂ F₂ D c₀ a' := by
  let X : Family Idx α := fun D b a => E₁ D b b ∧ Family.lfp E₁ F₁ D b a ∧
    ∀ b', E₁ D b b' → ∀ c, E₂ D c c → ∀ a', ρ D b' c a a' → Family.lfp E₂ F₂ D c a'
  have hX : X.Respects E₁ := fun D b b' hb a =>
    ⟨fun h => ⟨(hE₁ D).right hb, (Family.lfp_respects D b b' hb a).1 h.2.1,
        fun b'' h₁ => h.2.2 b'' ((hE₁ D).trans hb h₁)⟩,
      fun h => ⟨(hE₁ D).left hb, (Family.lfp_respects D b b' hb a).2 h.2.1,
        fun b'' h₁ => h.2.2 b'' ((hE₁ D).trans ((hE₁ D).symm hb) h₁)⟩⟩
  have hx := h X hX fun D b hb a hFX => ⟨hb, Family.lfp_closed hm₁ D b hb a
      (hm₁ X _ hX Family.lfp_respects (fun _ _ _ _ h => h.2.1) D b hb a hFX),
    fun b' hbb' c hc a' ha => Family.lfp_closed hm₂ D c hc a'
      (hF X _ hX Family.lfp_respects (fun _ _ _ h => h.2.1)
        (fun _ b c _ _ hb hc h hρ => h.2.2 b hb c hc _ hρ) D b' c ((hE₁ D).right hbb') hc a a'
        ((hb₁ X hX D b b' hbb' a).1 hFX) ha)⟩
  exact hx.2.2 b₀ hx.1 c₀ h₀ a' ha

/-- An element of the least fixed point satisfies a predicate `C` at each argument of the support
of `E` related to its own, when the step does so for families whose elements do so: the induction
on the least fixed point, read at the arguments that `E` relates. -/
theorem Family.lfp_induct {E : IndexRel Idx} {F : Family Idx α → Family Idx α}
    (C : Family Idx α) (hE : ∀ D, IsPer (E D)) (hb : Family.Bisim E F)
    (hF : ∀ X : Family Idx α, X.Respects E → (∀ D b a, X D b a → C D b a) →
      ∀ D b, E D b b → ∀ a, F X D b a → C D b a)
    {D : Name} {b b' : Idx} (hbb' : E D b b') {a : α} (h : Family.lfp E F D b a) : C D b' a := by
  let X : Family Idx α := fun D b a => E D b b ∧ ∀ b', E D b b' → C D b' a
  have hX : X.Respects E := fun D b b' hb a =>
    ⟨fun h => ⟨(hE D).right hb, fun b'' h₁ => h.2 b'' ((hE D).trans hb h₁)⟩,
      fun h => ⟨(hE D).left hb, fun b'' h₁ => h.2 b'' ((hE D).trans ((hE D).symm hb) h₁)⟩⟩
  have hx := h X hX fun D b hb' a hFX => ⟨hb', fun b' hbb' =>
    hF X hX (fun _ b _ hx => hx.2 b hx.1) D b' ((hE D).right hbb') a
      ((hb X hX D b b' hbb' a).1 hFX)⟩
  exact hx.2 b' hbb'

/-- The least fixed point given by a datum holds, at an argument of the support of a second datum,
of what `ρ` relates to what it holds of, in the least fixed point that the second datum gives, when
the steps do so at an argument of both supports for families that do so: `Family.lfp_rel_at` at the
same argument. -/
theorem Family.lfp_rel {E₁ E₂ : IndexRel Idx} {F₁ F₂ : Family Idx α → Family Idx α}
    (ρ : α → α → Prop) (hE₁ : ∀ D, IsPer (E₁ D)) (hE₂ : ∀ D, IsPer (E₂ D))
    (hb₁ : Family.Bisim E₁ F₁) (hm₂ : Family.Mono E₂ F₂)
    (hF : ∀ X Y : Family Idx α, X.Respects E₁ → Y.Respects E₂ →
      (∀ D b a a', X D b a → ρ a a' → Y D b a') → ∀ D b, E₁ D b b → E₂ D b b → ∀ a a',
        F₁ X D b a → ρ a a' → F₂ Y D b a')
    {D : Name} {b₀ : Idx} (h₀ : E₂ D b₀ b₀) {a a' : α} (h : Family.lfp E₁ F₁ D b₀ a)
    (ha : ρ a a') : Family.lfp E₂ F₂ D b₀ a' :=
  Family.lfp_rel_at (fun _ b c a a' => b = c ∧ ρ a a') hE₁ hE₂ hb₁ hm₂
    (fun X Y hX hY hXY D b _ hb hc a a' hF₁ ⟨e, ha⟩ => by
      subst e
      exact hF X Y hX hY (fun D b a a' hx ha => hXY D b b a a' hx ⟨rfl, ha⟩) D b hb hc a a' hF₁ ha)
    h₀ h ⟨rfl, ha⟩

/-- The least fixed points given by two data compose into the one that a third datum gives, at an
argument of the support of the third one, when the steps compose so at an argument of the three
supports for families that compose so and the first of which is contained in the third one, and
when the first fixed point is contained in the third one.
The proof is an induction on the first fixed point, as for `Family.lfp_isPer`: at each argument of
its support, its composite with the second one at each argument that the first datum relates to it
in the support of the third datum, inverting the second one there. -/
theorem Family.lfp_trans {β : Type} {E₁ E₂ E₃ : IndexRel Idx}
    {F₁ F₂ F₃ : Family Idx (β × β) → Family Idx (β × β)}
    (hE₁ : ∀ D, IsPer (E₁ D)) (hE₂ : ∀ D, IsPer (E₂ D)) (hE₃ : ∀ D, IsPer (E₃ D))
    (hm₁ : Family.Mono E₁ F₁) (hb₁ : Family.Bisim E₁ F₁) (hm₂ : Family.Mono E₂ F₂)
    (hb₂ : Family.Bisim E₂ F₂) (hm₃ : Family.Mono E₃ F₃)
    (hincl : ∀ D b, E₃ D b b → ∀ a, Family.lfp E₁ F₁ D b a → Family.lfp E₃ F₃ D b a)
    (hF : ∀ X Y Z : Family Idx (β × β), X.Respects E₁ → Y.Respects E₂ → Z.Respects E₃ →
      (∀ D b u v w, X D b (u, v) → Y D b (v, w) → Z D b (u, w)) →
      (∀ D b u v, X D b (u, v) → Z D b (u, v)) → ∀ D b, E₁ D b b → E₂ D b b → E₃ D b b →
        ∀ u v w, F₁ X D b (u, v) → F₂ Y D b (v, w) → F₃ Z D b (u, w))
    {D : Name} {b₀ : Idx} (h₀ : E₃ D b₀ b₀) {u v w : β} (h : Family.lfp E₁ F₁ D b₀ (u, v))
    (h' : Family.lfp E₂ F₂ D b₀ (v, w)) : Family.lfp E₃ F₃ D b₀ (u, w) := by
  let X : Family Idx (β × β) := fun D b a => Family.lfp E₁ F₁ D b a ∧ ∀ b', E₁ D b b' →
    E₃ D b' b' → ∀ w, Family.lfp E₂ F₂ D b' (a.2, w) → Family.lfp E₃ F₃ D b' (a.1, w)
  have hX : X.Respects E₁ := fun D b b' hb a =>
    ⟨fun h => ⟨(Family.lfp_respects D b b' hb a).1 h.1,
        fun b'' h₁ => h.2 b'' ((hE₁ D).trans hb h₁)⟩,
      fun h => ⟨(Family.lfp_respects D b b' hb a).2 h.1,
        fun b'' h₁ => h.2 b'' ((hE₁ D).trans ((hE₁ D).symm hb) h₁)⟩⟩
  let Z : Family Idx (β × β) := fun D b a => E₃ D b b → Family.lfp E₃ F₃ D b a
  have hZ : Z.Respects E₃ := fun D b b' hb a =>
    ⟨fun h _ => (Family.lfp_respects D b b' hb a).1 (h ((hE₃ D).left hb)),
      fun h _ => (Family.lfp_respects D b b' hb a).2 (h ((hE₃ D).right hb))⟩
  have hx := h X hX fun D b hb a hFX =>
    ⟨Family.lfp_closed hm₁ D b hb a
        (hm₁ X _ hX Family.lfp_respects (fun _ _ _ _ h => h.1) D b hb a hFX),
      fun b' hbb' hb' w hw =>
        have hw₂ := Family.lfp_support hE₂ hw
        Family.lfp_closed hm₃ D b' hb' (a.1, w) (hm₃ Z _ hZ Family.lfp_respects
          (fun _ _ hd _ hz => hz hd) D b' hb' (a.1, w)
          (hF X _ Z hX Family.lfp_respects hZ
            (fun _ d _ _ _ hx hy hd => hx.2 d (Family.lfp_support hE₁ hx.1) hd _ hy)
            (fun _ d _ _ hx hd => hincl _ d hd _ hx.1) D b' ((hE₁ D).right hbb') hw₂ hb'
            a.1 a.2 w ((hb₁ X hX D b b' hbb' a).1 hFX) (Family.lfp_inv hE₂ hm₂ hb₂ hw₂ hw)))⟩
  exact hx.2 b₀ (Family.lfp_support hE₁ h) h₀ w h'

/-- The least fixed point given by a first datum holds, at an argument of the support of a third
datum, of what it holds of when `ρ` relates it to what the least fixed point given by a second datum
holds of, in the least fixed point that the third datum gives, when the steps do so at an argument
of the three supports for families that do so.
The proof is an induction on the first fixed point, as for `Family.lfp_trans`: at each argument of
its support, the third one at each argument that the first datum relates to it in the support of the
third datum, inverting the second one there. -/
theorem Family.lfp_meet {γ : Type} {E₁ E₂ E₃ : IndexRel Idx} {F₁ F₃ : Family Idx α → Family Idx α}
    {F₂ : Family Idx γ → Family Idx γ} (ρ : α → γ → Prop)
    (hE₁ : ∀ D, IsPer (E₁ D)) (hE₂ : ∀ D, IsPer (E₂ D)) (hE₃ : ∀ D, IsPer (E₃ D))
    (hb₁ : Family.Bisim E₁ F₁) (hm₂ : Family.Mono E₂ F₂) (hb₂ : Family.Bisim E₂ F₂)
    (hm₃ : Family.Mono E₃ F₃)
    (hF : ∀ (X : Family Idx α) (Y : Family Idx γ) (Z : Family Idx α), X.Respects E₁ →
      Y.Respects E₂ → Z.Respects E₃ → (∀ D b a c, X D b a → Y D b c → ρ a c → Z D b a) →
      ∀ D b, E₁ D b b → E₂ D b b → E₃ D b b → ∀ a c, F₁ X D b a → F₂ Y D b c → ρ a c →
        F₃ Z D b a)
    {D : Name} {b₀ : Idx} (h₀ : E₃ D b₀ b₀) {a : α} {c : γ} (h : Family.lfp E₁ F₁ D b₀ a)
    (h' : Family.lfp E₂ F₂ D b₀ c) (hac : ρ a c) : Family.lfp E₃ F₃ D b₀ a := by
  let X : Family Idx α := fun D b a => E₁ D b b ∧ ∀ b', E₁ D b b' → E₃ D b' b' → ∀ c,
    Family.lfp E₂ F₂ D b' c → ρ a c → Family.lfp E₃ F₃ D b' a
  have hX : X.Respects E₁ := fun D b b' hb a =>
    ⟨fun h => ⟨(hE₁ D).right hb, fun b'' h₁ => h.2 b'' ((hE₁ D).trans hb h₁)⟩,
      fun h => ⟨(hE₁ D).left hb, fun b'' h₁ => h.2 b'' ((hE₁ D).trans ((hE₁ D).symm hb) h₁)⟩⟩
  let Z : Family Idx α := fun D b a => E₃ D b b → Family.lfp E₃ F₃ D b a
  have hZ : Z.Respects E₃ := fun D b b' hb a =>
    ⟨fun h _ => (Family.lfp_respects D b b' hb a).1 (h ((hE₃ D).left hb)),
      fun h _ => (Family.lfp_respects D b b' hb a).2 (h ((hE₃ D).right hb))⟩
  have hx := h X hX fun D b hb a hFX => ⟨hb, fun b' hbb' hb' c hc hac =>
    have hc₂ := Family.lfp_support hE₂ hc
    Family.lfp_closed hm₃ D b' hb' a (hm₃ Z _ hZ Family.lfp_respects
      (fun _ _ hd _ hz => hz hd) D b' hb' a
      (hF X _ Z hX Family.lfp_respects hZ
        (fun _ d _ _ hx hy hρ hd => hx.2 d hx.1 hd _ hy hρ) D b' ((hE₁ D).right hbb') hc₂ hb'
        a c ((hb₁ X hX D b b' hbb' a).1 hFX) (Family.lfp_inv hE₂ hm₂ hb₂ hc₂ hc) hac))⟩
  exact hx.2 b₀ hx.1 h₀ c h' hac

/-- The arguments that the relation `E` relates to `c`, with `c` itself outside its support. -/
def IndexRel.Near (E : IndexRel Idx) (D : Name) (b c : Idx) : Prop :=
  b = c ∨ E D b c

theorem IndexRel.Near.respects {E : IndexRel Idx} (hE : ∀ D, IsPer (E D)) {D : Name}
    {b c c' : Idx} (hc : E D c c') : IndexRel.Near E D b c ↔ IndexRel.Near E D b c' :=
  ⟨fun h => .inr (h.elim (· ▸ hc) fun h => (hE D).trans h hc),
    fun h => .inr (h.elim (· ▸ (hE D).symm hc) fun h => (hE D).trans h ((hE D).symm hc))⟩

/-- The step `F` at an argument `c` of the support of `E` is what it is at an argument near `c`. -/
theorem IndexRel.Near.step {E : IndexRel Idx} {F : Family Idx α → Family Idx α}
    (hE : ∀ D, IsPer (E D)) (hb : Family.Bisim E F) {X : Family Idx α} (hX : X.Respects E)
    {D : Name} {b c : Idx} (h : IndexRel.Near E D b c) (hc : E D c c) {a : α}
    (hF : E D b b → F X D b a) : F X D c a :=
  h.elim (fun e => e ▸ hF (e ▸ hc)) fun h => (hb X hX D b c h a).1 (hF ((hE D).left h))

/-- What a family holds of at an argument near `c` respects the relation of the arguments. -/
theorem IndexRel.Near.exists_respects {E : IndexRel Idx} (hE : ∀ D, IsPer (E D))
    (Q : Family Idx α) :
    Family.Respects E fun D c a => ∃ b, Q D b a ∧ IndexRel.Near E D b c :=
  fun _ _ _ hc _ => ⟨fun ⟨b, hq, hn⟩ => ⟨b, hq, (IndexRel.Near.respects hE hc).1 hn⟩,
    fun ⟨b, hq, hn⟩ => ⟨b, hq, (IndexRel.Near.respects hE hc).2 hn⟩⟩

/-- The greatest fixed point holds of what a family `Q` holds of, when `Q` is consistent with the
step at each argument of the support, up to the arguments that the relation `E` relates to those of
`Q`. -/
theorem Family.gfp_near {E : IndexRel Idx} {F : Family Idx α → Family Idx α} {Q : Family Idx α}
    (hE : ∀ D, IsPer (E D)) (hb : Family.Bisim E F)
    (hQ : ∀ D b, E D b b → ∀ a, Q D b a →
      F (fun D c a => ∃ b, Q D b a ∧ IndexRel.Near E D b c) D b a)
    {D : Name} {b : Idx} {a : α} (h : Q D b a) : Family.gfp E F D b a := by
  have hX := IndexRel.Near.exists_respects hE Q
  exact Family.gfp_greatest hX (fun D c hc a ⟨b, hq, hn⟩ =>
    IndexRel.Near.step hE hb hX hn hc fun hb' => hQ D b hb' a hq) ⟨b, h, .inl rfl⟩

/-- The greatest fixed point given by a datum holds, at an argument of both supports, of what `ρ`
relates to what it holds of, in the greatest fixed point that a second datum gives, when the steps
do so at an argument of both supports for families that do so: `Family.lfp_rel` for the greatest
fixed points.
The proof is a coinduction: at each argument, what `ρ` relates to what the first fixed point holds
of at an argument of the support of the first datum near it in the second one. -/
theorem Family.gfp_rel {E₁ E₂ : IndexRel Idx} {F₁ F₂ : Family Idx α → Family Idx α}
    (ρ : α → α → Prop) (hE₁ : ∀ D, IsPer (E₁ D)) (hE₂ : ∀ D, IsPer (E₂ D))
    (hm₁ : Family.Mono E₁ F₁) (hb₂ : Family.Bisim E₂ F₂)
    (hF : ∀ X Y : Family Idx α, X.Respects E₁ → Y.Respects E₂ →
      (∀ D b a a', X D b a → ρ a a' → Y D b a') → ∀ D b, E₁ D b b → E₂ D b b → ∀ a a',
        F₁ X D b a → ρ a a' → F₂ Y D b a')
    {D : Name} {b₀ : Idx} (h₁ : E₁ D b₀ b₀) {a a' : α}
    (h : Family.gfp E₁ F₁ D b₀ a) (ha : ρ a a') : Family.gfp E₂ F₂ D b₀ a' := by
  let X : Family Idx α := fun D b a => E₁ D b b ∧ Family.gfp E₁ F₁ D b a
  have hX : X.Respects E₁ := fun D b b' hb a =>
    and_congr ⟨fun _ => (hE₁ D).right hb, fun _ => (hE₁ D).left hb⟩
      (Family.gfp_respects D b b' hb a)
  let Y : Family Idx α := fun D c a' =>
    ∃ b a, E₁ D b b ∧ Family.gfp E₁ F₁ D b a ∧ ρ a a' ∧ IndexRel.Near E₂ D b c
  have hY : Y.Respects E₂ := fun D c c' hc a' =>
    ⟨fun ⟨b, a, hb, hg, hρ, hn⟩ => ⟨b, a, hb, hg, hρ, (IndexRel.Near.respects hE₂ hc).1 hn⟩,
      fun ⟨b, a, hb, hg, hρ, hn⟩ => ⟨b, a, hb, hg, hρ, (IndexRel.Near.respects hE₂ hc).2 hn⟩⟩
  refine Family.gfp_greatest hY (fun D c hc a' ⟨b, a, hb, hg, hρ, hn⟩ => ?_)
    ⟨b₀, a, h₁, h, ha, .inl rfl⟩
  refine IndexRel.Near.step hE₂ hb₂ hY hn hc fun hb₂' => ?_
  exact hF X Y hX hY (fun D b a a' hx hρ => ⟨b, a, hx.1, hx.2, hρ, .inl rfl⟩) D b hb hb₂' a a'
    (hm₁ _ X Family.gfp_respects hX (fun _ _ hb _ h => ⟨hb, h⟩) D b hb a
      (Family.gfp_consistent hm₁ D b hb a hg)) hρ

/-- `Family.lfp_rel_within` for the greatest fixed points.
The proof is a coinduction: at each argument, what `ρ` relates, at an argument that the second datum
relates to it, to what the first fixed point holds of. -/
theorem Family.gfp_rel_within {E₁ E₂ : IndexRel Idx} {F₁ F₂ : Family Idx α → Family Idx α}
    (ρ : Name → Idx → Idx → α → α → Prop) (hE₂ : ∀ D, IsPer (E₂ D))
    (hm₁ : Family.Mono E₁ F₁) (hb₂ : Family.Bisim E₂ F₂)
    (hF : ∀ X Y : Family Idx α, X.Respects E₁ → Y.Respects E₂ →
      (∀ D b a, X D b a → Family.gfp E₁ F₁ D b a) →
      (∀ D b c a a', E₁ D b b → E₂ D c c → X D b a → ρ D b c a a' → Y D c a') →
      ∀ D b c, E₁ D b b → E₂ D c c → ∀ a a', F₁ X D b a → ρ D b c a a' → F₂ Y D c a')
    {D : Name} {b₀ c₀ : Idx} (h₁ : E₁ D b₀ b₀) (h₂ : E₂ D c₀ c₀) {a a' : α}
    (h : Family.gfp E₁ F₁ D b₀ a) (ha : ρ D b₀ c₀ a a') : Family.gfp E₂ F₂ D c₀ a' := by
  let Y : Family Idx α := fun D c a' =>
    ∃ b c' a, E₂ D c' c ∧ E₁ D b b ∧ ρ D b c' a a' ∧ Family.gfp E₁ F₁ D b a
  have hY : Y.Respects E₂ := fun D c c' hc a =>
    ⟨fun ⟨b, d, a, h₁, h⟩ => ⟨b, d, a, (hE₂ D).trans h₁ hc, h⟩,
      fun ⟨b, d, a, h₁, h⟩ => ⟨b, d, a, (hE₂ D).trans h₁ ((hE₂ D).symm hc), h⟩⟩
  refine Family.gfp_greatest hY (fun D c hc a' ⟨b, c', a, h₁, h₂, hρ, h⟩ => ?_)
    ⟨b₀, c₀, a, h₂, h₁, ha, h⟩
  exact (hb₂ Y hY D c' c h₁ a').1 (hF _ Y Family.gfp_respects hY (fun _ _ _ h => h)
    (fun _ b c a _ hb hc h hρ => ⟨b, c, a, hc, hb, hρ, h⟩) D b c' h₂ ((hE₂ D).left h₁) a a'
    (Family.gfp_consistent hm₁ D b h₂ a h) hρ)

/-- The greatest fixed points given by two data compose into the one that a third datum gives, at
an argument of the three supports, when the steps compose so at an argument of the three supports
for families that compose so and the first of which is contained in the third one, and when the
first fixed point is contained in the third one: `Family.lfp_trans` for the greatest fixed points.
The proof is a coinduction: at each argument, the composite of the two fixed points at an argument
of the first two supports near it in the third one, the first fixed point there, and the third
one. -/
theorem Family.gfp_trans {β : Type} {E₁ E₂ E₃ : IndexRel Idx}
    {F₁ F₂ F₃ : Family Idx (β × β) → Family Idx (β × β)}
    (hE₁ : ∀ D, IsPer (E₁ D)) (hE₂ : ∀ D, IsPer (E₂ D)) (hE₃ : ∀ D, IsPer (E₃ D))
    (hm₁ : Family.Mono E₁ F₁) (hm₂ : Family.Mono E₂ F₂) (hm₃ : Family.Mono E₃ F₃)
    (hb₃ : Family.Bisim E₃ F₃)
    (hincl : ∀ D b, E₁ D b b → E₃ D b b → ∀ a, Family.gfp E₁ F₁ D b a → Family.gfp E₃ F₃ D b a)
    (hF : ∀ X Y Z : Family Idx (β × β), X.Respects E₁ → Y.Respects E₂ → Z.Respects E₃ →
      (∀ D b u v w, X D b (u, v) → Y D b (v, w) → Z D b (u, w)) →
      (∀ D b u v, X D b (u, v) → Z D b (u, v)) → ∀ D b, E₁ D b b → E₂ D b b → E₃ D b b →
        ∀ u v w, F₁ X D b (u, v) → F₂ Y D b (v, w) → F₃ Z D b (u, w))
    {D : Name} {b₀ : Idx} (h₁ : E₁ D b₀ b₀) (h₂ : E₂ D b₀ b₀) {u v w : β}
    (h : Family.gfp E₁ F₁ D b₀ (u, v)) (h' : Family.gfp E₂ F₂ D b₀ (v, w)) :
    Family.gfp E₃ F₃ D b₀ (u, w) := by
  let X : Family Idx (β × β) := fun D b a => E₁ D b b ∧ Family.gfp E₁ F₁ D b a
  have hX : X.Respects E₁ := fun D b b' hb a =>
    and_congr ⟨fun _ => (hE₁ D).right hb, fun _ => (hE₁ D).left hb⟩
      (Family.gfp_respects D b b' hb a)
  let Y : Family Idx (β × β) := fun D b a => E₂ D b b ∧ Family.gfp E₂ F₂ D b a
  have hY : Y.Respects E₂ := fun D b b' hb a =>
    and_congr ⟨fun _ => (hE₂ D).right hb, fun _ => (hE₂ D).left hb⟩
      (Family.gfp_respects D b b' hb a)
  let Z : Family Idx (β × β) := fun D c a =>
    (∃ b v, X D b (a.1, v) ∧ Y D b (v, a.2) ∧ IndexRel.Near E₃ D b c) ∨
      (∃ b, X D b a ∧ IndexRel.Near E₃ D b c) ∨ Family.gfp E₃ F₃ D c a
  have hZ : Z.Respects E₃ := fun D c c' hc a =>
    or_congr
      ⟨fun ⟨b, v, hx, hy, hn⟩ => ⟨b, v, hx, hy, (IndexRel.Near.respects hE₃ hc).1 hn⟩,
        fun ⟨b, v, hx, hy, hn⟩ => ⟨b, v, hx, hy, (IndexRel.Near.respects hE₃ hc).2 hn⟩⟩
      (or_congr
        ⟨fun ⟨b, hx, hn⟩ => ⟨b, hx, (IndexRel.Near.respects hE₃ hc).1 hn⟩,
          fun ⟨b, hx, hn⟩ => ⟨b, hx, (IndexRel.Near.respects hE₃ hc).2 hn⟩⟩
        (Family.gfp_respects D c c' hc a))
  have hX₁ : ∀ D b, E₁ D b b → ∀ a, Family.gfp E₁ F₁ D b a → F₁ X D b a := fun D b hb a hg =>
    hm₁ _ X Family.gfp_respects hX (fun _ _ hb _ h => ⟨hb, h⟩) D b hb a
      (Family.gfp_consistent hm₁ D b hb a hg)
  have h₃Z : ∀ D c, E₃ D c c → ∀ a, Family.gfp E₃ F₃ D c a → F₃ Z D c a := fun D c hc a hg =>
    hm₃ _ Z Family.gfp_respects hZ (fun _ _ _ _ h => .inr (.inr h)) D c hc a
      (Family.gfp_consistent hm₃ D c hc a hg)
  refine Family.gfp_greatest hZ (fun D c hc a hz => ?_) (.inl ⟨b₀, v, ⟨h₁, h⟩, ⟨h₂, h'⟩, .inl rfl⟩)
  rcases hz with ⟨b, v, hx, hy, hn⟩ | ⟨b, hx, hn⟩ | hg
  · refine IndexRel.Near.step hE₃ hb₃ hZ hn hc fun hb₃' => ?_
    exact hF X Y Z hX hY hZ (fun D b u v w hx hy => .inl ⟨b, v, hx, hy, .inl rfl⟩)
      (fun D b u v hx => .inr (.inl ⟨b, hx, .inl rfl⟩)) D b hx.1 hy.1 hb₃' a.1 v a.2
      (hX₁ D b hx.1 _ hx.2)
      (hm₂ _ Y Family.gfp_respects hY (fun _ _ hb _ h => ⟨hb, h⟩) D b hy.1 _
        (Family.gfp_consistent hm₂ D b hy.1 _ hy.2))
  · refine IndexRel.Near.step hE₃ hb₃ hZ hn hc fun hb₃' => ?_
    exact h₃Z D b hb₃' a (hincl D b hx.1 hb₃' a hx.2)
  · exact h₃Z D c hc a hg

/-- The greatest fixed point given by a datum holds, at an argument of the three supports, of what
it holds of and is related by `ρ` to what the greatest fixed point given by a second datum holds
of, in the one that a third datum gives, when the steps do so at an argument of the three supports
for families that do so: `Family.lfp_meet` for the greatest fixed points.
The proof is a coinduction: at each argument, what the first two fixed points hold of at an argument
of their supports near it in the third one. -/
theorem Family.gfp_meet {γ : Type} {E₁ E₂ E₃ : IndexRel Idx} {F₁ F₃ : Family Idx α → Family Idx α}
    {F₂ : Family Idx γ → Family Idx γ} (ρ : α → γ → Prop)
    (hE₁ : ∀ D, IsPer (E₁ D)) (hE₂ : ∀ D, IsPer (E₂ D)) (hE₃ : ∀ D, IsPer (E₃ D))
    (hm₁ : Family.Mono E₁ F₁) (hm₂ : Family.Mono E₂ F₂) (hb₃ : Family.Bisim E₃ F₃)
    (hF : ∀ (X : Family Idx α) (Y : Family Idx γ) (Z : Family Idx α), X.Respects E₁ →
      Y.Respects E₂ → Z.Respects E₃ → (∀ D b a c, X D b a → Y D b c → ρ a c → Z D b a) →
      ∀ D b, E₁ D b b → E₂ D b b → E₃ D b b → ∀ a c, F₁ X D b a → F₂ Y D b c → ρ a c →
        F₃ Z D b a)
    {D : Name} {b₀ : Idx} (h₁ : E₁ D b₀ b₀) (h₂ : E₂ D b₀ b₀) {a : α} {c : γ}
    (h : Family.gfp E₁ F₁ D b₀ a) (h' : Family.gfp E₂ F₂ D b₀ c) (hac : ρ a c) :
    Family.gfp E₃ F₃ D b₀ a := by
  let X : Family Idx α := fun D b a => E₁ D b b ∧ Family.gfp E₁ F₁ D b a
  have hX : X.Respects E₁ := fun D b b' hb a =>
    and_congr ⟨fun _ => (hE₁ D).right hb, fun _ => (hE₁ D).left hb⟩
      (Family.gfp_respects D b b' hb a)
  let Y : Family Idx γ := fun D b c => E₂ D b b ∧ Family.gfp E₂ F₂ D b c
  have hY : Y.Respects E₂ := fun D b b' hb c =>
    and_congr ⟨fun _ => (hE₂ D).right hb, fun _ => (hE₂ D).left hb⟩
      (Family.gfp_respects D b b' hb c)
  let Z : Family Idx α := fun D c' a => ∃ b c, X D b a ∧ Y D b c ∧ ρ a c ∧ IndexRel.Near E₃ D b c'
  have hZ : Z.Respects E₃ := fun D c' c'' hc a =>
    ⟨fun ⟨b, c, hx, hy, hρ, hn⟩ => ⟨b, c, hx, hy, hρ, (IndexRel.Near.respects hE₃ hc).1 hn⟩,
      fun ⟨b, c, hx, hy, hρ, hn⟩ => ⟨b, c, hx, hy, hρ, (IndexRel.Near.respects hE₃ hc).2 hn⟩⟩
  refine Family.gfp_greatest hZ (fun D c' hc' a ⟨b, c, hx, hy, hρ, hn⟩ => ?_)
    ⟨b₀, c, ⟨h₁, h⟩, ⟨h₂, h'⟩, hac, .inl rfl⟩
  refine IndexRel.Near.step hE₃ hb₃ hZ hn hc' fun hb₃ => ?_
  exact hF X Y Z hX hY hZ (fun D b a c hx hy hρ => ⟨b, c, hx, hy, hρ, .inl rfl⟩) D b hx.1 hy.1
    hb₃ a c
    (hm₁ _ X Family.gfp_respects hX (fun _ _ hb _ h => ⟨hb, h⟩) D b hx.1 a
      (Family.gfp_consistent hm₁ D b hx.1 a hx.2))
    (hm₂ _ Y Family.gfp_respects hY (fun _ _ hb _ h => ⟨hb, h⟩) D b hy.1 c
      (Family.gfp_consistent hm₂ D b hy.1 c hy.2)) hρ

/-! ### Fixed Points at Arguments Related Across Two Data

The least fixed points of two data are the same at two arguments that a relation `R` between their
supports relates, when `R` relates the classes of the first datum to those of the second one, one to
one, and the steps are the same at the arguments that `R` relates, for families that are the same
there. -/

/-- `R` relates the classes of `E₁` to those of `E₂`, one to one: an argument that `R` relates to
one of two arguments that it relates is in the class of the other one, and `R` relates the arguments
of their classes. -/
def IndexRel.Matches (E₁ E₂ R : IndexRel Idx) : Prop :=
  ∀ D b c, R D b c → ∀ b' c',
    (R D b' c → E₁ D b b') ∧ (R D b c' → E₂ D c c') ∧ (E₁ D b b' → E₂ D c c' → R D b' c')

theorem IndexRel.Matches.symm {E₁ E₂ R : IndexRel Idx} (h : IndexRel.Matches E₁ E₂ R) :
    IndexRel.Matches E₂ E₁ fun D c b => R D b c :=
  fun D c b hR c' b' =>
    ⟨(h D b c hR b' c').2.1, (h D b c hR b' c').1, fun h₂ h₁ => (h D b c hR b' c').2.2 h₁ h₂⟩

/-- The relation `E` at the types whose names satisfy `S` only. -/
def IndexRel.on (E : IndexRel Idx) (S : Name → Prop) : IndexRel Idx :=
  fun D b b' => S D ∧ E D b b'

theorem IndexRel.on_isPer {E : IndexRel Idx} (hE : ∀ D, IsPer (E D)) (S : Name → Prop) :
    ∀ D, IsPer (E.on S D) :=
  fun D => ⟨fun ⟨hD, h⟩ => ⟨hD, (hE D).symm h⟩, fun ⟨hD, h⟩ ⟨_, h'⟩ => ⟨hD, (hE D).trans h h'⟩⟩

/-- Relations whose classes match match at the types whose names satisfy `S` only. -/
theorem IndexRel.Matches.on {E₁ E₂ R : IndexRel Idx} (h : IndexRel.Matches E₁ E₂ R)
    (S : Name → Prop) : IndexRel.Matches (E₁.on S) (E₂.on S) (R.on S) :=
  fun D b c ⟨hD, hR⟩ b' c' =>
    ⟨fun ⟨_, h'⟩ => ⟨hD, (h D b c hR b' c').1 h'⟩, fun ⟨_, h'⟩ => ⟨hD, (h D b c hR b' c').2.1 h'⟩,
      fun ⟨_, h₁⟩ ⟨_, h₂⟩ => ⟨hD, (h D b c hR b' c').2.2 h₁ h₂⟩⟩

/-- The family that gives an argument what the family `X` gives the arguments that `R` relates to
it. -/
def Family.across (X : Family Idx α) (R : IndexRel Idx) : Family Idx α :=
  fun D c a => ∃ b, R D b c ∧ X D b a

theorem Family.Respects.across {E₁ E₂ R : IndexRel Idx} (hE₂ : ∀ D, IsPer (E₂ D))
    (hR : IndexRel.Matches E₁ E₂ R) {X : Family Idx α} : (X.across R).Respects E₂ := by
  have h : ∀ D c c', E₂ D c c' → ∀ a, X.across R D c a → X.across R D c' a :=
    fun D c c' hc a ⟨b, hb, hx⟩ =>
      ⟨b, (hR D b c hb b c').2.2 ((hR D b c hb b c).1 hb) hc, hx⟩
  exact fun D c c' hc a => ⟨h D c c' hc a, h D c' c ((hE₂ D).symm hc) a⟩

/-- A family that respects `E₁` gives an argument what its family across `R` gives an argument that
`R` relates to it. -/
theorem Family.Respects.across_iff {E₁ E₂ R : IndexRel Idx} (hR : IndexRel.Matches E₁ E₂ R)
    {X : Family Idx α} (hX : X.Respects E₁) {D : Name} {b c : Idx} (hbc : R D b c) (a : α) :
    X D b a ↔ X.across R D c a :=
  ⟨fun h => ⟨b, hbc, h⟩, fun ⟨b', hb', h⟩ => (hX D b b' ((hR D b c hbc b' c).1 hb') a).2 h⟩

/-- A family across `R` reads the first family on the support of `E₁` only. -/
theorem Family.across_restrict {E₁ E₂ R : IndexRel Idx} (hR : IndexRel.Matches E₁ E₂ R)
    (X : Family Idx α) : (X.restrict E₁).across R = X.across R :=
  funext fun D => funext fun c => funext fun _ => propext
    ⟨fun ⟨b, hb, h⟩ => ⟨b, hb, h.2⟩, fun ⟨b, hb, h⟩ => ⟨b, hb, (hR D b c hb b c).1 hb, h⟩⟩

/-- The least fixed point of the first datum at an argument is contained in that of the second
datum at an argument that `R` relates to it. -/
theorem Family.lfp_le_of_matches {E₁ E₂ R : IndexRel Idx} {F₁ F₂ : Family Idx α → Family Idx α}
    (hE₁ : ∀ D, IsPer (E₁ D)) (hR : IndexRel.Matches E₁ E₂ R) (hm₂ : Family.Mono E₂ F₂)
    (hF : ∀ X₁ X₂ : Family Idx α, X₁.Respects E₁ → X₂.Respects E₂ →
      (∀ D b c, R D b c → ∀ a, X₁ D b a ↔ X₂ D c a) → ∀ D b c, R D b c → ∀ a,
        F₁ X₁ D b a → F₂ X₂ D c a)
    {D : Name} {b c : Idx} (hbc : R D b c) {a : α} (h : Family.lfp E₁ F₁ D b a) :
    Family.lfp E₂ F₂ D c a := by
  let X : Family Idx α := fun D b a => ∀ c, R D b c → Family.lfp E₂ F₂ D c a
  have hR₂ : ∀ {D b c}, R D b c → E₂ D c c := fun {D b c} h => (hR D b c h b c).2.1 h
  have hX : X.Respects E₁ := fun D b b' hb a =>
    ⟨fun h c h' => h c ((hR D b' c h' b c).2.2 ((hE₁ D).symm hb) (hR₂ h')),
      fun h c h' => h c ((hR D b c h' b' c).2.2 hb (hR₂ h'))⟩
  have hag : ∀ D b c, R D b c → ∀ a, X D b a ↔ Family.lfp E₂ F₂ D c a :=
    fun D b c hbc a => ⟨fun h => h c hbc, fun h c' hc' =>
      (Family.lfp_respects D c c' ((hR D b c hbc b c').2.1 hc') a).1 h⟩
  refine h X hX (fun D b _ a hF₁ c h' => ?_) c hbc
  exact Family.lfp_closed hm₂ D c (hR₂ h') a
    (hF X _ hX Family.lfp_respects hag D b c h' a hF₁)

/-- The least fixed points of two data are the same at two arguments that `R` relates. -/
theorem Family.lfp_iff_of_matches {E₁ E₂ R : IndexRel Idx} {F₁ F₂ : Family Idx α → Family Idx α}
    (hE₁ : ∀ D, IsPer (E₁ D)) (hE₂ : ∀ D, IsPer (E₂ D)) (hR : IndexRel.Matches E₁ E₂ R)
    (hm₁ : Family.Mono E₁ F₁) (hm₂ : Family.Mono E₂ F₂)
    (hF : ∀ X₁ X₂ : Family Idx α, X₁.Respects E₁ → X₂.Respects E₂ →
      (∀ D b c, R D b c → ∀ a, X₁ D b a ↔ X₂ D c a) → ∀ D b c, R D b c → ∀ a,
        F₁ X₁ D b a ↔ F₂ X₂ D c a)
    {D : Name} {b c : Idx} (hbc : R D b c) (a : α) :
    Family.lfp E₁ F₁ D b a ↔ Family.lfp E₂ F₂ D c a :=
  ⟨Family.lfp_le_of_matches hE₁ hR hm₂ (fun X₁ X₂ h₁ h₂ hX D b c hbc a =>
      (hF X₁ X₂ h₁ h₂ hX D b c hbc a).1) hbc,
    Family.lfp_le_of_matches hE₂ hR.symm hm₁ (fun X₂ X₁ h₂ h₁ hX D c b hbc a =>
      (hF X₁ X₂ h₁ h₂ (fun D b c hbc a => (hX D c b hbc a).symm) D b c hbc a).2) hbc⟩

/-- The greatest fixed point of the first datum at an argument is contained in that of the second
datum at an argument that `R` relates to it. -/
theorem Family.gfp_le_of_matches {E₁ E₂ R : IndexRel Idx} {F₁ F₂ : Family Idx α → Family Idx α}
    (hE₂ : ∀ D, IsPer (E₂ D)) (hR : IndexRel.Matches E₁ E₂ R) (hm₁ : Family.Mono E₁ F₁)
    (hF : ∀ X₁ X₂ : Family Idx α, X₁.Respects E₁ → X₂.Respects E₂ →
      (∀ D b c, R D b c → ∀ a, X₁ D b a ↔ X₂ D c a) → ∀ D b c, R D b c → ∀ a,
        F₁ X₁ D b a → F₂ X₂ D c a)
    {D : Name} {b c : Idx} (hbc : R D b c) {a : α} (h : Family.gfp E₁ F₁ D b a) :
    Family.gfp E₂ F₂ D c a := by
  have hY := Family.Respects.across hE₂ hR (X := Family.gfp E₁ F₁)
  refine Family.gfp_greatest hY (fun D c _ a ⟨b, hbc, h⟩ => ?_) ⟨b, hbc, h⟩
  exact hF _ _ Family.gfp_respects hY
    (fun _ _ _ h a => Family.Respects.across_iff hR Family.gfp_respects h a) D b c hbc a
    (Family.gfp_consistent hm₁ D b ((hR D b c hbc b c).1 hbc) a h)

/-- The greatest fixed points of two data are the same at two arguments that `R` relates. -/
theorem Family.gfp_iff_of_matches {E₁ E₂ R : IndexRel Idx} {F₁ F₂ : Family Idx α → Family Idx α}
    (hE₁ : ∀ D, IsPer (E₁ D)) (hE₂ : ∀ D, IsPer (E₂ D)) (hR : IndexRel.Matches E₁ E₂ R)
    (hm₁ : Family.Mono E₁ F₁) (hm₂ : Family.Mono E₂ F₂)
    (hF : ∀ X₁ X₂ : Family Idx α, X₁.Respects E₁ → X₂.Respects E₂ →
      (∀ D b c, R D b c → ∀ a, X₁ D b a ↔ X₂ D c a) → ∀ D b c, R D b c → ∀ a,
        F₁ X₁ D b a ↔ F₂ X₂ D c a)
    {D : Name} {b c : Idx} (hbc : R D b c) (a : α) :
    Family.gfp E₁ F₁ D b a ↔ Family.gfp E₂ F₂ D c a :=
  ⟨Family.gfp_le_of_matches hE₂ hR hm₁ (fun X₁ X₂ h₁ h₂ hX D b c hbc a =>
      (hF X₁ X₂ h₁ h₂ hX D b c hbc a).1) hbc,
    Family.gfp_le_of_matches hE₁ hR.symm hm₂ (fun X₂ X₁ h₂ h₁ hX D c b hbc a =>
      (hF X₁ X₂ h₁ h₂ (fun D b c hbc a => (hX D c b hbc a).symm) D b c hbc a).2) hbc⟩

end FixedPoints

end Sic.Core
