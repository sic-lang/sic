module

public import Sic.Core.Meaning
public import Sic.Core.Meaning.Levels
import Sic.Core.Meaning.Equality.Nesting
import Sic.Core.Meaning.Equality.Properties
import Sic.Core.Meaning.Levels.Substitution

/-!
# Unfolding of the Structural Equality

This module states what the structural equality of the types of `U_n` keeps of its unfolding: the
unfoldings grow with the relation that they read, so that the structural equality is a fixed point
of its unfolding read at both sides, the unfoldings at a level relate what those at a level below
relate, and they read the levels of the closed terms by their values.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

theorem levelRel_struct_iff {sig : Signature} {ι : Interpretation} {n : Nat} {v w : Term 0 []} :
    (levelRel sig ι n).struct v w ↔ StructRel sig ι n (fun m _ => levelRel sig ι m) v w := by
  rw [levelRel]

/-! ## Fixed Point -/

section Mono

variable {sig : Signature} {ι : Interpretation} {n : Nat} {below : LevelRel.Below n}
  {S S' : TermRel}

theorem StructAt.mono (hS : ∀ {v w}, S v w → S' v w) {κ : Universe 0} {v w : Term 0 []} :
    StructAt sig ι n below S κ v w → StructAt sig ι n below S' κ v w
  | .univ hs hn h => .univ hs hn (hS h)
  | .univBelow hs hm h => .univBelow hs hm h
  | .prop hs hn h => .prop hs hn h
  | .propBelow hs hm h => .propBelow hs hm h

theorem StructAt.Computed.mono (hS : ∀ {v w}, S v w → S' v w) {κ : Universe 0} {A B : Term 0 []} :
    StructAt.Computed sig ι n below S κ A B → StructAt.Computed sig ι n below S' κ A B
  | ⟨v, w, hv, hw, h⟩ => ⟨v, w, hv, hw, h.mono hS⟩

theorem TelStruct.mono (hS : ∀ {v w}, S v w → S' v w) {κs : List (Universe 0)}
    {ps : List Parameter} {Θ₁ Θ₂ : Telescope 0 [] ps} :
    TelStruct sig ι n below S κs Θ₁ Θ₂ → TelStruct sig ι n below S' κs Θ₁ Θ₂
  | .nil => .nil
  | .cons hA hv hF hΘ => .cons (hA.mono hS) hv hF fun a₁ a₂ ha => (hΘ a₁ a₂ ha).mono hS

theorem DesStruct.mono (hS : ∀ {v w}, S v w → S' v w) {Γ : Scope} {ns : List Name}
    {ds₁ ds₂ : Destructors 0 Γ ns} {θ₁ θ₂ : Subst 0 [] Γ} :
    DesStruct sig ι n below S ds₁ ds₂ @θ₁ @θ₂ → DesStruct sig ι n below S' ds₁ ds₂ @θ₁ @θ₂
  | .nil => .nil
  | .cons hΘ hG hB F hF hds =>
    .cons (hΘ.mono hS) hG (fun ts us h => (hB ts us h).mono hS) F hF
      fun f₁ f₂ h => (hds f₁ f₂ h).mono hS

theorem UnivStruct.mono (hS : ∀ {v w}, S v w → S' v w) {v w : Term 0 []} :
    UnivStruct sig ι n below S v w → UnivStruct sig ι n below S' v w
  | .sort hl hn => .sort hl hn
  | .data h hI₁ hI₂ h₁ h₂ hκ hΘ =>
    .data h hI₁ hI₂ h₁ h₂ hκ fun c hc => (hΘ c hc).mono hS
  | .codata h hI₁ hI₂ h₁ h₂ hκ hds => .codata h hI₁ hI₂ h₁ h₂ hκ (hds.mono hS)

theorem StructRel.symm {v w : Term 0 []} :
    StructRel sig ι n below v w → StructRel sig ι n below w v
  | ⟨S, hs, hS, h⟩ => ⟨S, hs, hS, hs h⟩

theorem StructRel.unfold {v w : Term 0 []} :
    StructRel sig ι n below v w → UnivStruct sig ι n below (StructRel sig ι n below) v w
  | ⟨S, hs, hS, h⟩ => (hS h).mono fun h => ⟨S, hs, hS, h⟩

/-- The structural equality is a fixed point of its unfolding read at both sides. -/
theorem StructRel.iff_unfold {v w : Term 0 []} :
    StructRel sig ι n below v w ↔ UnivStruct sig ι n below (StructRel sig ι n below) v w ∧
      UnivStruct sig ι n below (StructRel sig ι n below) w v := by
  refine ⟨fun h => ⟨h.unfold, h.symm.unfold⟩, fun ⟨h₁, h₂⟩ => ?_⟩
  refine ⟨fun a b => StructRel sig ι n below a b ∨ (a = v ∧ b = w) ∨ (a = w ∧ b = v), ?_, ?_,
    .inr (.inl ⟨rfl, rfl⟩)⟩
  · rintro a b (h | h | h)
    · exact .inl h.symm
    · exact .inr (.inr ⟨h.2, h.1⟩)
    · exact .inr (.inl ⟨h.2, h.1⟩)
  · rintro a b (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact h.unfold.mono .inl
    · exact h₁.mono .inl
    · exact h₂.mono .inl

/-- A structurally equal type of `U_n` is a type of `U_n`. -/
theorem StructRel.left {v w : Term 0 []} (h : StructRel sig ι n below v w) :
    ∃ R, UnivRel sig ι n below v R := by
  cases h.unfold with
  | @sort s _ _ _ hn =>
    cases s with
    | type => exact ⟨_, .univ rfl hn⟩
    | prop => exact ⟨_, .prop rfl hn⟩
  | data _ _ _ h₁ | codata _ _ _ h₁ => exact h₁

end Mono

/-! ## The Unfoldings at a Higher Level -/

section LevelLe

variable {sig : Signature} {ι : Interpretation} {m n : Nat}

theorem StructAt.levelLe (hmn : m ≤ n) {κ : Universe 0} {v w : Term 0 []}
    (h : StructAt sig ι m (fun k _ => levelRel sig ι k) (levelRel sig ι m).struct κ v w) :
    StructAt sig ι n (fun k _ => levelRel sig ι k) (levelRel sig ι n).struct κ v w := by
  rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
  · exact h
  · cases h with
    | univ hs hn h => exact .univBelow hs (hn ▸ hlt) (hn ▸ h)
    | univBelow hs hk h => exact .univBelow hs (Nat.lt_trans hk hlt) h
    | prop hs hn h =>
      obtain ⟨b₁, b₂, h₁, h₂, hb⟩ := h
      exact .propBelow hs (hn ▸ hlt)
        (hn ▸ ⟨b₁, b₂, levelRel_prop_iff.2 h₁, levelRel_prop_iff.2 h₂, hb⟩)
    | propBelow hs hk h => exact .propBelow hs (Nat.lt_trans hk hlt) h

theorem StructAt.Computed.levelLe (hmn : m ≤ n) {κ : Universe 0} {A B : Term 0 []} :
    StructAt.Computed sig ι m (fun k _ => levelRel sig ι k) (levelRel sig ι m).struct κ A B →
      StructAt.Computed sig ι n (fun k _ => levelRel sig ι k) (levelRel sig ι n).struct κ A B
  | ⟨v, w, hv, hw, h⟩ => ⟨v, w, hv, hw, h.levelLe hmn⟩

theorem TelStruct.levelLe (hmn : m ≤ n) {κs : List (Universe 0)} {ps : List Parameter}
    {Θ₁ Θ₂ : Telescope 0 [] ps} :
    TelStruct sig ι m (fun k _ => levelRel sig ι k) (levelRel sig ι m).struct κs Θ₁ Θ₂ →
      TelStruct sig ι n (fun k _ => levelRel sig ι k) (levelRel sig ι n).struct κs Θ₁ Θ₂
  | .nil => .nil
  | .cons hA hv hF hΘ =>
    .cons (hA.levelLe hmn) hv (hF.levelLe hmn) fun a₁ a₂ ha => (hΘ a₁ a₂ ha).levelLe hmn

theorem DesStruct.levelLe (hmn : m ≤ n) {Γ : Scope} {ns : List Name} {ds₁ ds₂ : Destructors 0 Γ ns}
    {θ₁ θ₂ : Subst 0 [] Γ} :
    DesStruct sig ι m (fun k _ => levelRel sig ι k) (levelRel sig ι m).struct ds₁ ds₂ @θ₁ @θ₂ →
      DesStruct sig ι n (fun k _ => levelRel sig ι k) (levelRel sig ι n).struct ds₁ ds₂ @θ₁ @θ₂
  | .nil => .nil
  | .cons hΘ hG hB F hF hds =>
    .cons (hΘ.levelLe hmn) (hG.levelLe hmn) (fun ts us h => (hB ts us h).levelLe hmn) F
      (fun ts h => have ⟨v, hv, hF⟩ := hF ts h; ⟨v, hv, hF.levelLe hmn⟩)
      fun f₁ f₂ h => (hds f₁ f₂ h).levelLe hmn

end LevelLe

/-! ## Levels by Their Values

The structural equality of a level relates the types whose levels change for equal ones, given that
the relations of the levels below do. -/

section LevelEquiv

variable {sig : Signature} {ι : Interpretation} {n : Nat}

theorem Universe.ListEquiv.append {k : Nat} {κs₁ κs₂ κs₁' κs₂' : List (Universe k)} :
    ListEquiv κs₁ κs₂ → ListEquiv κs₁' κs₂' → ListEquiv (κs₁ ++ κs₁') (κs₂ ++ κs₂')
  | .nil, h => h
  | .cons s hl h, h' => .cons s hl (h.append h')

theorem Destructors.LevelEquiv.sorts {k : Nat} : {Γ : Scope} → {ns : List Name} →
    {ds₁ ds₂ : Destructors k Γ ns} → Destructors.LevelEquiv ds₁ ds₂ →
      Universe.ListEquiv ds₁.sorts ds₂.sorts
  | _, _, _, _, .nil => .nil
  | _, _, _, _, .cons _ _ _ s _ _ hκs _ hl hds => hκs.append (.cons s hl hds.sorts)

/-- The types equal up to the values of their levels to two types that `S` relates. -/
def TermRel.levelClosure (S : TermRel) : TermRel :=
  fun v w => ∃ v' w', Term.LevelEquiv v' v ∧ Term.LevelEquiv w' w ∧ S v' w'

variable (hd : sig.Distinct) (ih : ∀ m, m < n → (levelRel sig ι m).LevelInvariant)
  (ihS : ∀ m, m < n → ∀ {v w}, (levelRel sig ι m).struct.levelClosure v w →
    (levelRel sig ι m).struct v w)
include hd ih ihS

theorem StructAt.levelEquiv {S : TermRel} {s : Quality} {l l' : Level 0} (hl : l ≈ l')
    {v v' w w' : Term 0 []} (hv : Term.LevelEquiv v v') (hw : Term.LevelEquiv w w') :
    StructAt sig ι n (fun m _ => levelRel sig ι m) S ⟨s, l⟩ v w →
      StructAt sig ι n (fun m _ => levelRel sig ι m) S.levelClosure ⟨s, l'⟩ v' w' := by
  have hl : l.closedValue = l'.closedValue := Level.equal_closed_iff.1 hl
  intro h
  cases h with
  | univ hs hn h => exact .univ hs (hl ▸ hn) ⟨v, w, hv, hw, h⟩
  | univBelow hs hm h =>
    have hm' : l'.closedValue < n := hl ▸ hm
    have : (levelRel sig ι l'.closedValue).struct v w := hl ▸ h
    exact .univBelow hs hm' (ihS _ hm' ⟨v, w, hv, hw, this⟩)
  | prop hs hn h =>
    obtain ⟨b₁, b₂, h₁, h₂, hb⟩ := h
    exact .prop hs (hl ▸ hn) ⟨b₁, b₂, h₁.levelEquiv hd ih hv, h₂.levelEquiv hd ih hw, hb⟩
  | propBelow hs hm h =>
    have hm' : l'.closedValue < n := hl ▸ hm
    obtain ⟨b₁, b₂, h₁, h₂, hb⟩ : PropStruct (levelRel sig ι l'.closedValue).prop v w := hl ▸ h
    exact .propBelow hs hm' ⟨b₁, b₂, (ih _ hm').prop h₁ hv, (ih _ hm').prop h₂ hw, hb⟩

theorem StructAt.Computed.levelEquiv {S : TermRel} {s : Quality} {l l' : Level 0} (hl : l ≈ l')
    {A A' B B' : Term 0 []} (hA : Term.LevelEquiv A A') (hB : Term.LevelEquiv B B') :
    StructAt.Computed sig ι n (fun m _ => levelRel sig ι m) S ⟨s, l⟩ A B →
      StructAt.Computed sig ι n (fun m _ => levelRel sig ι m) S.levelClosure ⟨s, l'⟩ A' B'
  | ⟨_, _, hv, hw, h⟩ =>
    have ⟨_, hv', ev⟩ := Computes.levelEquiv hd.interpret hv hA
    have ⟨_, hw', ew⟩ := Computes.levelEquiv hd.interpret hw hB
    ⟨_, _, hv', hw', h.levelEquiv hd ih ihS hl ev ew⟩

theorem TelStruct.levelEquiv {S : TermRel} {κs κs' : List (Universe 0)} {ps : List Parameter}
    {Θ₁ Θ₁' Θ₂ Θ₂' : Telescope 0 [] ps} :
    TelStruct sig ι n (fun m _ => levelRel sig ι m) S κs Θ₁ Θ₂ → Universe.ListEquiv κs κs' →
      Telescope.LevelEquiv Θ₁ Θ₁' → Telescope.LevelEquiv Θ₂ Θ₂' →
      TelStruct sig ι n (fun m _ => levelRel sig ι m) S.levelClosure κs' Θ₁' Θ₂'
  | .nil, .nil, .nil, .nil => .nil
  | .cons hA hv hF hΘ, .cons _ hl hκs, .cons _ _ e₁ h₁, .cons _ _ e₂ h₂ =>
    have ⟨_, hv', ev⟩ := Computes.levelEquiv hd.interpret hv e₁
    .cons (hA.levelEquiv hd ih ihS hl e₁ e₂) hv'
      (hF.levelEquiv hd ih ev) fun a₁ a₂ ha => TelStruct.levelEquiv (hΘ a₁ a₂ ha) hκs
        (h₁.subst₀ (Subst₀.LevelEquiv.single (.refl a₁)))
        (h₂.subst₀ (Subst₀.LevelEquiv.single (.refl a₂)))

theorem DesStruct.levelEquiv {S : TermRel} {Γ : Scope} {ns : List Name}
    {ds₁ ds₁' ds₂ ds₂' : Destructors 0 Γ ns} {θ₁ θ₁' θ₂ θ₂' : Subst 0 [] Γ} :
    DesStruct sig ι n (fun m _ => levelRel sig ι m) S ds₁ ds₂ @θ₁ @θ₂ →
      Destructors.LevelEquiv ds₁ ds₁' → Destructors.LevelEquiv ds₂ ds₂' →
      Subst.LevelEquiv θ₁ θ₁' → Subst.LevelEquiv θ₂ θ₂' →
      DesStruct sig ι n (fun m _ => levelRel sig ι m) S.levelClosure ds₁' ds₂' @θ₁' @θ₂'
  | .nil, .nil, .nil, _, _ => .nil
  | .cons hΘ hG hB F hF hds, .cons (l₂ := l₁) _ _ _ _ _ hΘ₁ hκ₁ hB₁ hl₁ hds₁,
      .cons (l₂ := l₂) _ _ _ _ _ hΘ₂ _ hB₂ _ hds₂, e₁, e₂ =>
    .cons (κ₁ := ⟨_, l₁⟩) (κ₂ := ⟨_, l₂⟩)
      (TelStruct.levelEquiv hd ih ihS hΘ hκ₁ (hΘ₁.subst e₁) (hΘ₂.subst e₂))
      (hG.levelEquiv hd ih (hΘ₁.subst e₁) fun _ => .plain)
      (fun ts us h => (hB ts us h).levelEquiv hd ih ihS hl₁
        (hB₁.subst (Subst.LevelEquiv.append e₁ (Subst.LevelEquiv.refl _)))
        (hB₂.subst (Subst.LevelEquiv.append e₂ (Subst.LevelEquiv.refl _)))) F
      (fun ts h =>
        have ⟨_, hv, hF⟩ := hF ts h
        have ⟨v, hv', ev⟩ := Computes.levelEquiv hd.interpret hv
          (hB₁.subst (Subst.LevelEquiv.append e₁ (Subst.LevelEquiv.refl _)))
        ⟨v, hv', hF.levelEquiv hd ih ev⟩)
      fun f₁ f₂ h => DesStruct.levelEquiv (hds f₁ f₂ h) hds₁ hds₂ (e₁.snoc (.refl f₁))
        (e₂.snoc (.refl f₂))

theorem UnivStruct.levelEquiv {S : TermRel} {v v' w w' : Term 0 []} :
    UnivStruct sig ι n (fun m _ => levelRel sig ι m) S v w → Term.LevelEquiv v v' →
      Term.LevelEquiv w w' →
      UnivStruct sig ι n (fun m _ => levelRel sig ι m) S.levelClosure v' w'
  | .sort hl hn, .sort _ h₁, .sort _ h₂ =>
    .sort ((Level.equal_closed_iff.1 h₁).symm.trans (hl.trans (Level.equal_closed_iff.1 h₂)))
      ((Level.equal_closed_iff.1 h₁) ▸ hn)
  | .data h hI₁ hI₂ ⟨R₁, h₁⟩ ⟨R₂, h₂⟩ hκ hΘ, e₁, e₂ => by
    have h₁ := h₁.levelEquiv e₁
    have h₂ := h₂.levelEquiv e₂
    cases e₁ with
    | inst _ _ _ hls₁ has₁ =>
    cases e₂ with
    | inst _ _ _ hls₂ has₂ =>
      have hI₁' := hI₁.levelEquiv hls₁
      have hI₂' := hI₂.levelEquiv hls₂
      have hl₁ := hls₁.getFin hI₁.levels hI₁'.levels
      have hl₂ := hls₂.getFin hI₂.levels hI₂'.levels
      refine .data h hI₁' hI₂' ⟨R₁, h₁⟩ ⟨R₂, h₂⟩ (fun c hc => ?_) fun c hc => ?_
      · exact (Universe.ListEquiv.map_subst hl₁ _).symm.trans
          ((hκ c hc).trans (Universe.ListEquiv.map_subst hl₂ _))
      · exact (hΘ c hc).levelEquiv hd ih ihS (Universe.ListEquiv.map_subst hl₁ _)
          (c.fieldsAt_levelEquiv _ hl₁ has₁) (c.fieldsAt_levelEquiv _ hl₂ has₂)
  | .codata (T := T) h hI₁ hI₂ ⟨R₁, h₁⟩ ⟨R₂, h₂⟩ hκ hds, e₁, e₂ => by
    have h₁ := h₁.levelEquiv e₁
    have h₂ := h₂.levelEquiv e₂
    cases e₁ with
    | inst _ _ _ hls₁ has₁ =>
    cases e₂ with
    | inst _ _ _ hls₂ has₂ =>
      have hI₁' := hI₁.levelEquiv hls₁
      have hI₂' := hI₂.levelEquiv hls₂
      have hb₁ := Destructors.substLevels_levelEquiv
        (hls₁.getFin hI₁.levels hI₁'.levels) (T.body hI₁.inst)
      have hb₂ := Destructors.substLevels_levelEquiv
        (hls₂.getFin hI₂.levels hI₂'.levels) (T.body hI₂.inst)
      exact .codata h hI₁' hI₂' ⟨R₁, h₁⟩ ⟨R₂, h₂⟩ (hb₁.sorts.symm.trans (hκ.trans hb₂.sorts))
        (hds.levelEquiv hd ih ihS hb₁ hb₂ has₁.toSubst has₂.toSubst)

theorem StructRel.levelEquiv {v v' w w' : Term 0 []}
    (h : StructRel sig ι n (fun m _ => levelRel sig ι m) v w) (hv : Term.LevelEquiv v v')
    (hw : Term.LevelEquiv w w') : StructRel sig ι n (fun m _ => levelRel sig ι m) v' w' :=
  ⟨TermRel.levelClosure (StructRel sig ι n fun m _ => levelRel sig ι m),
    fun ⟨_, _, h₁, h₂, h⟩ => ⟨_, _, h₂, h₁, h.symm⟩,
    fun ⟨_, _, h₁, h₂, h⟩ => h.unfold.levelEquiv hd ih ihS h₁ h₂, _, _, hv, hw, h⟩

end LevelEquiv

/-- The structural equality of the types of a level reads their levels by their values. -/
theorem levelRel_struct_levelEquiv {sig : Signature} {ι : Interpretation} (hd : sig.Distinct)
    (n : Nat) {v v' w w' : Term 0 []} (h : (levelRel sig ι n).struct v w)
    (hv : Term.LevelEquiv v v') (hw : Term.LevelEquiv w w') : (levelRel sig ι n).struct v' w' :=
  levelRel_struct_iff.2 <| (levelRel_struct_iff.1 h).levelEquiv hd (levelRel_levelInvariant_lt hd n)
    (fun m _ => fun ⟨_, _, h₁, h₂, h⟩ => levelRel_struct_levelEquiv hd m h h₁ h₂) hv hw
termination_by n
decreasing_by assumption

end Sic.Core
