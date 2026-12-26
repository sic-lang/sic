module

public import Sic.Core.Meaning.StructuralEquality.Graph
import Sic.Core.Meaning.StructuralEquality.Terms
import Sic.Core.Meaning.StructuralEquality.Unfolding
import Sic.Core.Meaning.StructuralEqualityLaws
import Sic.Core.Soundness.Closed
import Sic.Core.Soundness.Corecursors
import Sic.Core.Syntax.Signature

/-!
# Computation of the Casts

This module states what the proof that a cast keeps the equality of the terms reads of the
computation of a cast: two closed terms compute alike when they compute to the same head normal
forms, a cast computes as the one between the head normal forms of its two types, and a cast between
two sorts as its term.
It relates two types at a sort of the graph of a level by the unfolding of the structural equality,
which the casts of the fields and of the observations are typed at, and gives the symmetry of the
unfolding of the telescopes at the same sorts, along which the arguments of an observation are cast
back.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading
open Sic.Math (IsPer)

/-! ## Terms That Compute Alike -/

/-- The closed terms `t` and `u` compute to the same head normal forms. -/
def ComputeAlike (sig : Signature) (ι : Interpretation) (t u : Term 0 []) : Prop :=
  ∀ v, Computesι sig ι t v ↔ Computesι sig ι u v

/-- `t'` computes as a cast from `A` to `B`, at the sort `κ`, of a term that computes as `t`. -/
def CastTo (sig : Signature) (ι : Interpretation) (κ : Universe 0) (A B t t' : Term 0 []) : Prop :=
  ∃ e t₀, ComputeAlike sig ι t₀ t ∧ ComputeAlike sig ι t' (.cast κ A B e t₀)

/-- `t'` computes as a cast of a term that computes as `t`, one way or the other between `A` and
`B`. -/
def CastBetween (sig : Signature) (ι : Interpretation) (κ : Universe 0) (A B t t' : Term 0 []) :
    Prop :=
  CastTo sig ι κ A B t t' ∨ CastTo sig ι κ B A t t'

variable {sig : Signature} {ι : Interpretation}

theorem ComputeAlike.refl (t : Term 0 []) : ComputeAlike sig ι t t := fun _ => .rfl

theorem ComputeAlike.symm {t u : Term 0 []} (h : ComputeAlike sig ι t u) :
    ComputeAlike sig ι u t := fun v => (h v).symm

theorem ComputeAlike.trans {t u w : Term 0 []} (h : ComputeAlike sig ι t u)
    (h' : ComputeAlike sig ι u w) : ComputeAlike sig ι t w := fun v => (h v).trans (h' v)

theorem ComputeAlike.of_redStar (hd : sig.Distinct) {t u : Term 0 []}
    (h : RedStar (sig.interpret ι) t u) : ComputeAlike sig ι t u :=
  fun _ => Computesι.redStar_iff hd h

theorem ComputeAlike.of_computes (hd : sig.Distinct) {t v : Term 0 []}
    (h : Computesι sig ι t v) : ComputeAlike sig ι t v :=
  .of_redStar hd h.1

theorem CastBetween.congr {κ : Universe 0} {A B t u t' u' : Term 0 []}
    (ht : ComputeAlike sig ι t u) (hu : ComputeAlike sig ι t' u') :
    CastBetween sig ι κ A B t t' → CastBetween sig ι κ A B u u'
  | .inl ⟨e, t₀, h₀, h⟩ => .inl ⟨e, t₀, h₀.trans ht, hu.symm.trans h⟩
  | .inr ⟨e, t₀, h₀, h⟩ => .inr ⟨e, t₀, h₀.trans ht, hu.symm.trans h⟩

theorem RedStar.castLeft {κ : Universe 0} (hκ : κ.quality = .type) {T₁ T₁' T₂ e u : Term 0 []}
    (h : RedStar sig T₁ T₁') :
    RedStar sig (.cast κ T₁ T₂ e u) (.cast κ T₁' T₂ e u) := by
  induction h with
  | refl => exact .refl _
  | step h _ ih => exact .step (.castLeft (.refl _) hκ h) ih

theorem RedStar.castRight {κ : Universe 0} (hκ : κ.quality = .type) {T₁ T₂ T₂' e u : Term 0 []}
    (h₁ : Canonical sig T₁) (h : RedStar sig T₂ T₂') :
    RedStar sig (.cast κ T₁ T₂ e u) (.cast κ T₁ T₂' e u) := by
  induction h with
  | refl => exact .refl _
  | step h _ ih => exact .step (.castRight (.refl _) hκ h₁ h) ih

/-- The canonical types of the sorts are canonical forms. -/
theorem Term.IsTypeOfSort.canonical {v : Term 0 []} {s : Quality} {k : Nat} :
    v.IsTypeOfSort sig s k → Canonical (sig.interpret ι) v
  | .univ _ _ hv => hv ▸ .sort _
  | .inst _ _ _ hv => hv ▸ .inst ..
  | .equality _ hv => hv ▸ .equality ..

/-- A cast computes as the one between the head normal forms of its two types. -/
theorem ComputeAlike.cast (hd : sig.Distinct) {κ : Universe 0} (hκ : κ.quality = .type)
    {A B v w : Term 0 []} (hA : Computesι sig ι A v) (hB : Computesι sig ι B w)
    (hv : Canonical (sig.interpret ι) v) (e t : Term 0 []) :
    ComputeAlike sig ι (.cast κ A B e t) (.cast κ v w e t) :=
  (ComputeAlike.of_redStar hd (.castLeft hκ hA.1)).trans
    (.of_redStar hd (.castRight hκ hv hB.1))

theorem CastBetween.computes (hd : sig.Distinct) {κ : Universe 0} (hκ : κ.quality = .type)
    {A B v w t t' : Term 0 []} (hA : Computesι sig ι A v) (hB : Computesι sig ι B w)
    (hv : Canonical (sig.interpret ι) v) (hw : Canonical (sig.interpret ι) w) :
    CastBetween sig ι κ A B t t' → CastBetween sig ι κ v w t t'
  | .inl ⟨e, t₀, h₀, h⟩ => .inl ⟨e, t₀, h₀, h.trans (.cast hd hκ hA hB hv e t₀)⟩
  | .inr ⟨e, t₀, h₀, h⟩ => .inr ⟨e, t₀, h₀, h.trans (.cast hd hκ hB hA hw e t₀)⟩

/-- A cast between two sorts of the same quality at equal levels computes as its term. -/
theorem CastBetween.sort (hd : sig.Distinct) {κ : Universe 0} (hκ : κ.quality = .type)
    {s : Quality} {l₁ l₂ : Level 0} (hl : l₁.closedValue = l₂.closedValue) {t t' : Term 0 []} :
    CastBetween sig ι κ (.sort ⟨s, l₁⟩) (.sort ⟨s, l₂⟩) t t' → ComputeAlike sig ι t' t
  | .inl ⟨_, _, h₀, h⟩ => (h.trans (.of_redStar hd (.step (.castSort (.refl _) hκ
      (Level.equal_closed_iff.2 hl)) (.refl _)))).trans h₀
  | .inr ⟨_, _, h₀, h⟩ => (h.trans (.of_redStar hd (.step (.castSort (.refl _) hκ
      (Level.equal_closed_iff.2 hl.symm)) (.refl _)))).trans h₀

/-! ## Types at a Sort -/

section Sorts

variable (sig ι) (n : Nat)

/-- The closed types `A` and `B` compute to structurally equal types of the sort `κ`, in the graph
of the level `n`. -/
abbrev StructTypeAt (κ : Universe 0) (A B : Term 0 []) : Prop :=
  StructAt.Computed sig ι n (fun m _ => levelRel sig ι m) (levelRel sig ι n).struct κ A B

/-- The unfolding at the level `n` relates two telescopes at the sorts `κ̄`. -/
abbrev StructTelAt (κs : List (Universe 0)) {ps : List Parameter} (Θ₁ Θ₂ : Telescope 0 [] ps) :
    Prop :=
  TelStruct sig ι n (fun m _ => levelRel sig ι m) (levelRel sig ι n).struct κs Θ₁ Θ₂

end Sorts

variable {n : Nat}

theorem StructAt.symm {κ : Universe 0} {v w : Term 0 []} :
    StructAt sig ι n (fun m _ => levelRel sig ι m) (levelRel sig ι n).struct κ v w →
      StructAt sig ι n (fun m _ => levelRel sig ι m) (levelRel sig ι n).struct κ w v
  | .univ hs hn h => .univ hs hn (levelRel_struct_iff.2 (levelRel_struct_iff.1 h).symm)
  | .univBelow hs hm h => .univBelow hs hm (levelRel_struct_iff.2 (levelRel_struct_iff.1 h).symm)
  | .prop hs hn ⟨b, b', h, h', hb⟩ => .prop hs hn ⟨b', b, h', h, hb.symm⟩
  | .propBelow hs hm ⟨b, b', h, h', hb⟩ => .propBelow hs hm ⟨b', b, h', h, hb.symm⟩

theorem StructTypeAt.symm {κ : Universe 0} {A B : Term 0 []} :
    StructTypeAt sig ι n κ A B → StructTypeAt sig ι n κ B A
  | ⟨v, w, hv, hw, h⟩ => ⟨w, v, hw, hv, h.symm⟩

/-- Two types that the unfolding relates at a universe are structurally equal types of its level,
which the level `n` bounds. -/
theorem StructAt.struct {κ : Universe 0} {v w : Term 0 []} (hκ : κ.quality = .type) :
    StructAt sig ι n (fun m _ => levelRel sig ι m) (levelRel sig ι n).struct κ v w →
      κ.level.closedValue ≤ n ∧ (levelRel sig ι κ.level.closedValue).struct v w
  | .univ _ hn h => ⟨hn ▸ Nat.le_refl _, hn ▸ h⟩
  | .univBelow _ hm h => ⟨Nat.le_of_lt hm, h⟩
  | .prop hs .. | .propBelow hs .. => nomatch hκ.symm.trans hs

/-- The first of two types that the unfolding relates at a sort is a type of the graph at the
quality of this sort. -/
theorem StructAt.fieldRel {κ : Universe 0} {v w : Term 0 []} :
    StructAt sig ι n (fun m _ => levelRel sig ι m) (levelRel sig ι n).struct κ v w →
      ∃ F, FieldRel sig ι n (fun m _ => levelRel sig ι m) κ.quality v F
  | .univ hs _ h => have ⟨_, hR⟩ := (levelRel_struct_iff.1 h).left; ⟨_, .univ hs hR⟩
  | .univBelow hs hm h =>
    have ⟨_, hR⟩ := (levelRel_struct_iff.1 h).left
    ⟨_, .univBelow hs _ hm (levelRel_univ_iff.2 hR)⟩
  | .prop _ _ ⟨_, _, h, _⟩ => ⟨_, .prop h⟩
  | .propBelow _ hm ⟨_, _, h, _⟩ => ⟨_, .propBelow _ hm h⟩

section Terms

variable (hd : sig.Distinct) (hP : ∀ m, m < n → (levelRel sig ι m).IsPer)
include hd hP

/-- The unfolding of the telescopes is symmetric at the same sorts. -/
theorem StructTelAt.symm : {κs : List (Universe 0)} → {ps : List Parameter} →
    {Θ₁ Θ₂ : Telescope 0 [] ps} → StructTelAt sig ι n κs Θ₁ Θ₂ → StructTelAt sig ι n κs Θ₂ Θ₁
  | _, _, _, _, .nil => .nil
  | _, _, _, _, .cons hA hv hF hΘ => by
    obtain ⟨v, w, hv', hw, h⟩ := hA
    obtain ⟨F', hF'⟩ := h.symm.fieldRel
    refine .cons ⟨w, v, hw, hv', h.symm⟩ hw hF' fun a₁ a₂ ha => StructTelAt.symm (hΘ a₂ a₁ ?_)
    have hs : StructType sig ι n _ _ := ⟨v, w, hv', hw, h.canonical⟩
    exact (GraphEq.iff hd hP hv hF _ _).1 ((hs.graphEq_iff hd hP _ _).2
      ((GraphEq.iff hd hP hw hF' _ _).2 ((FieldRel.isPer hd hP hF').symm ha)))

/-- The first of two telescopes that the unfolding relates is one of the graph, whose terms are
equal by the equality that the graph gives it. -/
theorem StructTelAt.telRel : {ps : List Parameter} → {κs : List (Universe 0)} →
    {Θ₁ Θ₂ : Telescope 0 [] ps} → StructTelAt sig ι n κs Θ₁ Θ₂ →
      TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain) Θ₁
        (GraphEqTel sig ι n Θ₁)
  | [], _, _, _, .nil => by
    have h : TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain) .nil .nil := .nil
    exact Math.Rel₂.ext_of_iff (GraphEqTel.iff hd hP h) ▸ h
  | p :: _, _, .cons q _ A₁ Θ₁, .cons _ _ A₂ Θ₂, .cons (κ := κ) hA hv hF hΘ => by
    have hFp := FieldRel.isPer hd hP hF
    have h : TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain)
        (.cons q p A₁ Θ₁) (FieldsRel.cons _ _) :=
      .cons hv (hF.qualityLe (by cases κ.quality <;> decide)) (fun a =>
          GraphEqTel sig ι n (Θ₁.subst₀ (Subst₀.single a)))
        (fun a ha => StructTelAt.telRel (hΘ a a ha)) (fun a₁ a₂ ha ts us => by
          have h₁ := hΘ a₁ a₂ ha
          have h₂ := hΘ a₂ a₂ (hFp.right ha)
          exact (TelRel.struct_iff hd hP (structEqBelow hd n hP) (StructTelAt.telRel h₁)
            (fun _ => rfl) (StructTelAt.telRel (StructTelAt.symm hd hP h₁)) (.inl ⟨_, h₁⟩) ts
            us).trans (TelRel.struct_iff hd hP (structEqBelow hd n hP) (StructTelAt.telRel h₂)
              (fun _ => rfl) (StructTelAt.telRel (StructTelAt.symm hd hP h₂)) (.inl ⟨_, h₂⟩) ts
              us).symm) rfl
    rw [← Math.Rel₂.ext_of_iff (GraphEqTel.iff hd hP h)] at h
    exact h

theorem StructTelAt.cons_inv {κs : List (Universe 0)} {q q' : Grade} {p : Parameter}
    {ps : List Parameter} {A₁ A₂ : Term 0 []} {Θ₁ Θ₂ : Telescope 0 [.var] ps}
    (h : StructTelAt sig ι n κs (.cons q p A₁ Θ₁) (.cons q' p A₂ Θ₂)) :
    ∃ κ κs', κs = κ :: κs' ∧ StructTypeAt sig ι n κ A₁ A₂ ∧ ∀ a₁ a₂, GraphEq sig ι n A₁ a₁ a₂ →
      StructTelAt sig ι n κs' (Θ₁.subst₀ (Subst₀.single a₁)) (Θ₂.subst₀ (Subst₀.single a₂)) := by
  cases h with
  | cons hA hv hF hΘ =>
    exact ⟨_, _, rfl, hA, fun a₁ a₂ ha => hΘ a₁ a₂ ((GraphEq.iff hd hP hv hF _ _).1 ha)⟩

/-- The terms of two related telescopes are equal by the same equality. -/
theorem StructTelAt.graphEqTel_iff {κs : List (Universe 0)} {ps : List Parameter}
    {Θ₁ Θ₂ : Telescope 0 [] ps} (h : StructTelAt sig ι n κs Θ₁ Θ₂) (ts us : Terms 0 []) :
    GraphEqTel sig ι n Θ₁ ts us ↔ GraphEqTel sig ι n Θ₂ ts us :=
  TelRel.struct_iff hd hP (structEqBelow hd n hP) (h.telRel hd hP) (fun _ => rfl)
    ((h.symm hd hP).telRel hd hP) (.inl ⟨κs, h⟩) ts us

omit hP in
/-- A cast between two types that the unfolding relates at a sort is one between the canonical types
that they compute to, which the unfolding relates. -/
theorem StructTypeAt.canonical {κ : Universe 0} {A B v : Term 0 []} (h : StructTypeAt sig ι n κ A B)
    (hv : Computesι sig ι A v) :
    ∃ w, StructAt sig ι n (fun m _ => levelRel sig ι m) (levelRel sig ι n).struct κ v w ∧
      ∀ t t', (κ.quality = .type → CastBetween sig ι κ A B t t') → κ.quality = .type →
        CastBetween sig ι κ v w t t' := by
  obtain ⟨v', w, hv', hw, h⟩ := h
  cases Computesι.det hd hv hv'
  exact ⟨w, h, fun t t' hc hκ => (hc hκ).computes hd hκ hv hw h.hasStruct.1.canonical
    h.hasStruct.2.1.canonical⟩

/-- The equality of the terms of a type related to another at a sort reads the computation of the
terms alone, unless the sort is one of propositions. -/
theorem StructTypeAt.graphEq_congr {κ : Universe 0} {A B t t' u : Term 0 []}
    (h : StructTypeAt sig ι n κ A B) (ht : κ.quality = .type → ComputeAlike sig ι t t') :
    GraphEq sig ι n A t u ↔ GraphEq sig ι n A t' u := by
  obtain ⟨v, w, hv, hw, h⟩ := h
  obtain ⟨F, hF⟩ := h.fieldRel
  rw [GraphEq.iff hd hP hv hF, GraphEq.iff hd hP hv hF]
  refine hF.congr_computes ?_
  cases hκ : κ.quality with
  | prop => exact .inl rfl
  | type => exact .inr ⟨ht hκ, fun _ => .rfl⟩

end Terms

end Sic.Core
