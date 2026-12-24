module

public import Sic.Core.Meaning.StructuralEquality.Terms
import Sic.Core.Meaning.Levels.Results
import Sic.Core.Meaning.StructuralEquality.Unfolding
import Sic.Core.Syntax.Signature

/-!
# Transitivity of the Structural Equality

This module proves that the structural equality of the types of a level is transitive,
`(per_struct.trans)` of annex 21 of RFC 36.

The pairs of types that a third one is structurally equal to are a symmetric relation, contained in
its unfolding.
An unfolding compares two entries at two terms that the first type relates: the first pair of types
compares them at these terms, and the second one at the second term, which the third type relates to
itself since it has the same terms.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading
open Sic.Math (IsPer)

variable {sig : Signature} {ι : Interpretation} {n : Nat}

theorem Universe.ListEquiv.append_inv {k : Nat} :
    {κs₁ κs₂ κs₁' κs₂' : List (Universe k)} → κs₁.length = κs₂.length →
      ListEquiv (κs₁ ++ κs₁') (κs₂ ++ κs₂') → ListEquiv κs₁ κs₂ ∧ ListEquiv κs₁' κs₂'
  | [], [], _, _, _, h => ⟨.nil, h⟩
  | _ :: _, _ :: _, _, _, hn, h => by
    cases h with
    | cons s hl h =>
      have ⟨h₁, h₂⟩ := Universe.ListEquiv.append_inv (Nat.succ.inj hn) h
      exact ⟨.cons s hl h₁, h₂⟩

/-- The pairs of types of `U_n` to both of which a third one is structurally equal. -/
def StructVia (sig : Signature) (ι : Interpretation) (n : Nat) : TermRel :=
  fun u w => ∃ v, (levelRel sig ι n).struct u v ∧ (levelRel sig ι n).struct v w

section Unfolding

variable (hd : sig.Distinct) (hP : ∀ m, m < n → (levelRel sig ι m).IsPer)
  (ih : ∀ m, m < n → ∀ {u v w}, (levelRel sig ι m).struct u v → (levelRel sig ι m).struct v w →
    (levelRel sig ι m).struct u w)
include hd hP ih

theorem StructAt.trans {κ κ' : Universe 0} (hs : κ.quality = κ'.quality)
    (hl : κ.level.closedValue = κ'.level.closedValue) {u v w : Term 0 []}
    (h : StructAt sig ι n (fun m _ => levelRel sig ι m) (levelRel sig ι n).struct κ u v)
    (h' : StructAt sig ι n (fun m _ => levelRel sig ι m) (levelRel sig ι n).struct κ' v w) :
    StructAt sig ι n (fun m _ => levelRel sig ι m) (StructVia sig ι n) κ u w := by
  obtain ⟨s, l⟩ := κ
  obtain ⟨s', l'⟩ := κ'
  cases hs
  cases h with
  | univ hs hn h =>
    cases h' with
    | univ _ _ h' => exact .univ hs hn ⟨v, h, h'⟩
    | univBelow _ hm => exact absurd (hl.symm.trans hn) (Nat.ne_of_lt hm)
    | prop hs' | propBelow hs' => exact nomatch hs.symm.trans hs'
  | univBelow hs hm h =>
    cases h' with
    | univ _ hn => exact absurd (hl.trans hn) (Nat.ne_of_lt hm)
    | univBelow _ hm' h' =>
      have h' : (levelRel sig ι l'.closedValue).struct v w := h'
      exact .univBelow hs hm (ih _ hm h (hl ▸ h'))
    | prop hs' | propBelow hs' => exact nomatch hs.symm.trans hs'
  | prop hs hn h =>
    cases h' with
    | univ hs' | univBelow hs' => exact nomatch hs.symm.trans hs'
    | propBelow _ hm => exact absurd (hl.symm.trans hn) (Nat.ne_of_lt hm)
    | prop _ _ h' =>
      obtain ⟨b₁, b₂, h₁, h₂, hb⟩ := h
      obtain ⟨b₂', b₃, h₂', h₃, hb'⟩ := h'
      exact .prop hs hn ⟨b₁, b₃, h₁, h₃, hb.trans ((PropRel.unique hd hP h₂ _ h₂').trans hb')⟩
  | propBelow hs hm h =>
    cases h' with
    | univ hs' | univBelow hs' => exact nomatch hs.symm.trans hs'
    | prop _ hn => exact absurd (hl.trans hn) (Nat.ne_of_lt hm)
    | propBelow _ hm' h' =>
      have h' : PropStruct (levelRel sig ι l'.closedValue).prop v w := h'
      obtain ⟨b₁, b₂, h₁, h₂, hb⟩ := h
      obtain ⟨b₂', b₃, h₂', h₃, hb'⟩ := show PropStruct (levelRel sig ι l.closedValue).prop v w from
        hl ▸ h'
      exact .propBelow hs hm
        ⟨b₁, b₃, h₁, h₃, hb.trans (((hP _ hm).prop_unique h₂ h₂').trans hb')⟩

theorem StructAt.Computed.trans {κ κ' : Universe 0} (hs : κ.quality = κ'.quality)
    (hl : κ.level.closedValue = κ'.level.closedValue) {A B C : Term 0 []} :
    StructAt.Computed sig ι n (fun m _ => levelRel sig ι m) (levelRel sig ι n).struct κ A B →
    StructAt.Computed sig ι n (fun m _ => levelRel sig ι m) (levelRel sig ι n).struct κ' B C →
      StructAt.Computed sig ι n (fun m _ => levelRel sig ι m) (StructVia sig ι n) κ A C
  | ⟨u, v, hu, hv, h⟩, ⟨v', w, hv', hw, h'⟩ => by
    cases Computesι.det hd hv hv'
    exact ⟨u, w, hu, hw, h.trans hd hP ih hs hl h'⟩

theorem TelStruct.trans {κs κs' : List (Universe 0)} {ps : List Parameter}
    {Θ₁ Θ₂ Θ₃ : Telescope 0 [] ps} :
    Universe.ListEquiv κs κs' →
    TelStruct sig ι n (fun m _ => levelRel sig ι m) (levelRel sig ι n).struct κs Θ₁ Θ₂ →
    TelStruct sig ι n (fun m _ => levelRel sig ι m) (levelRel sig ι n).struct κs' Θ₂ Θ₃ →
      TelStruct sig ι n (fun m _ => levelRel sig ι m) (StructVia sig ι n) κs Θ₁ Θ₃
  | .nil, .nil, .nil => .nil
  | .cons (l₁ := l₁) (l₂ := l₂) _ hl hκs, .cons hA hv hF hΘ, .cons hA' hv' hF' hΘ' =>
    .cons (hA.trans hd hP ih (κ := ⟨_, l₁⟩) (κ' := ⟨_, l₂⟩) rfl (Level.equal_closed_iff.1 hl) hA')
      hv hF fun a₁ a₂ ha =>
      TelStruct.trans hκs (hΘ a₁ a₂ ha) (hΘ' a₂ a₂
        ((GraphEq.iff hd hP hv' hF' _ _).1 ((hA.structType.graphEq_iff hd hP _ _).1
          ((GraphEq.iff hd hP hv hF _ _).2 ((FieldRel.isPer hd hP hF).right ha)))))

theorem DesStruct.trans {k : Nat} (σ₁ σ₂ σ₃ : Fin k → Level 0) : {Γ : Scope} → {ns : List Name} →
    (ds : Destructors k Γ ns) → {θ₁ θ₂ θ₃ : Subst 0 [] Γ} →
    Universe.ListEquiv (ds.substLevels σ₁).sorts (ds.substLevels σ₂).sorts →
    DesStruct sig ι n (fun m _ => levelRel sig ι m) (levelRel sig ι n).struct (ds.substLevels σ₁)
      (ds.substLevels σ₂) @θ₁ @θ₂ →
    DesStruct sig ι n (fun m _ => levelRel sig ι m) (levelRel sig ι n).struct (ds.substLevels σ₂)
      (ds.substLevels σ₃) @θ₂ @θ₃ →
      DesStruct sig ι n (fun m _ => levelRel sig ι m) (StructVia sig ι n) (ds.substLevels σ₁)
        (ds.substLevels σ₃) @θ₁ @θ₃
  | _, _, .nil, _, _, _, _, _, _ => .nil
  | _, _, .cons _ _ _ _ κs _ κ _ ds, _, _, _, hκ, h, h' => by
    obtain ⟨hκs, hκ⟩ := Universe.ListEquiv.append_inv (by simp only [List.length_map]) hκ
    obtain ⟨hκB, hκ⟩ : _ ∧ _ := by
      cases hκ with | cons _ hl hs => exact ⟨Level.equal_closed_iff.1 hl, hs⟩
    cases h with
    | cons hΘ hG hB F hF hds =>
    cases h' with
    | cons hΘ' hG' hB' F' hF' hds' =>
      have hS := TelRel.struct_iff hd hP (structEqBelow hd n hP) hG (fun _ => rfl) hG'
        (.inl ⟨_, hΘ⟩)
      have hSp := TelRel.isPer hd hP (fun _ => .plain) hG
      refine .cons (hΘ.trans hd hP ih hκs hΘ') hG (fun ts us h => (hB ts us h).trans hd hP ih
        (κ := κ.substLevels σ₁) (κ' := κ.substLevels σ₂) rfl hκB
        (hB' us us ((hS _ _).1 (hSp.right h)))) F hF fun f₁ f₂ hf =>
          DesStruct.trans σ₁ σ₂ σ₃ ds hκ (hds f₁ f₂ hf) (hds' f₂ f₂ fun ts us hts => ?_)
      have hts := (hS _ _).2 hts
      have hl := hSp.left hts
      obtain ⟨_, hv, hF⟩ := hF ts hl
      obtain ⟨_, hv', hF'⟩ := hF' ts ((hS _ _).1 hl)
      have hp := FieldRel.isPer hd hP hF
      exact (GraphEq.iff hd hP hv' hF' _ _).1 (((hB ts ts hl).structType.graphEq_iff hd hP _ _).1
        ((GraphEq.iff hd hP hv hF _ _).2 (hp.trans (hp.symm (hf ts ts hl)) (hf ts us hts))))

theorem UnivStruct.trans {u v w : Term 0 []}
    (h : UnivStruct sig ι n (fun m _ => levelRel sig ι m) (levelRel sig ι n).struct u v)
    (h' : UnivStruct sig ι n (fun m _ => levelRel sig ι m) (levelRel sig ι n).struct v w) :
    UnivStruct sig ι n (fun m _ => levelRel sig ι m) (StructVia sig ι n) u w := by
  cases h with
  | sort hl hn =>
    cases h' with
    | sort hl' _ => exact .sort (hl.trans hl') hn
  | data h hI₁ hI₂ h₁ h₂ hκ hΘ =>
    generalize hv : Term.inst _ _ _ _ _ = v at h'
    cases h' with
    | sort => cases hv
    | codata h' => exact (hd.inst_data_codata h h' hv).elim
    | data h' _ hI₃ _ h₃ hκ' hΘ' =>
      obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.dataInst_unique h h' hv
      exact .data h hI₁ hI₃ h₁ h₃ (fun c hc => (hκ c hc).trans (hκ' c hc)) fun c hc =>
        (hΘ c hc).trans hd hP ih (hκ c hc) (hΘ' c hc)
  | codata h hI₁ hI₂ h₁ h₂ hκ hds =>
    generalize hv : Term.inst _ _ _ _ _ = v at h'
    cases h' with
    | sort => cases hv
    | data h' => exact (hd.inst_data_codata h' h hv.symm).elim
    | codata h' _ hI₃ _ h₃ hκ' hds' =>
      obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.codataInst_unique h h' hv
      exact .codata h hI₁ hI₃ h₁ h₃ (hκ.trans hκ') (hds.trans hd hP ih _ _ _ _ hκ hds')

theorem StructRel.trans {u v w : Term 0 []} (h : (levelRel sig ι n).struct u v)
    (h' : (levelRel sig ι n).struct v w) : (levelRel sig ι n).struct u w :=
  have hs : ∀ {u v}, (levelRel sig ι n).struct u v → (levelRel sig ι n).struct v u := fun h =>
    levelRel_struct_iff.2 (levelRel_struct_iff.1 h).symm
  have hu : ∀ {u v}, (levelRel sig ι n).struct u v →
      UnivStruct sig ι n (fun m _ => levelRel sig ι m) (levelRel sig ι n).struct u v := fun h =>
    (levelRel_struct_iff.1 h).unfold.mono levelRel_struct_iff.2
  levelRel_struct_iff.2 ⟨StructVia sig ι n, fun ⟨v, h, h'⟩ => ⟨v, hs h', hs h⟩,
    fun ⟨_, h, h'⟩ => (hu h).trans hd hP ih (hu h'), v, h, h'⟩

end Unfolding

/-- `(per_struct.trans)` at the types of the level `n`, given the partial equivalence relations of
the levels below it. -/
theorem levelRel_struct_trans (hd : sig.Distinct) (n : Nat)
    (hP : ∀ m, m < n → (levelRel sig ι m).IsPer) {u v w : Term 0 []}
    (h : (levelRel sig ι n).struct u v) (h' : (levelRel sig ι n).struct v w) :
    (levelRel sig ι n).struct u w :=
  StructRel.trans hd hP (fun m hm => levelRel_struct_trans hd m fun k hk =>
    hP k (Nat.lt_trans hk hm)) h h'
termination_by n
decreasing_by assumption

end Sic.Core
