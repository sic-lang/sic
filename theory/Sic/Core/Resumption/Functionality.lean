module

public import Sic.Core.Resumption
import Sic.Core.Syntax.Signature
import Sic.Core.Syntax.Terms

/-!
# Functionality of the Resumption

This module states that, in a signature whose names are distinct, the branch of a destructor has one
resumption at most: the nesting of the result tells which rule gives it, and the codata type at an
instance has one declaration.

ADE have no declared types, and no corecursor.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {k : Nat} {sig : Signature}

mutual

/-- The branch of a destructor has one resumption at most. -/
theorem Term.Resumed.unique (hd : sig.Distinct) {names : List Name} {r : Grade}
    {qs : List Quality} {ls : List (Level k)} {ps : List Grade} {κ : Universe k} {χ : Grade} :
    {Γ : Scope} → {Ss : States k Γ} → {gs : DestructorBranches k Γ} → {ν : Nest Name} →
      {T t w₁ w₂ : Term k Γ} → Term.Resumed sig names r qs ls ps κ χ Ss gs ν T t w₁ →
        Term.Resumed sig names r qs ls ps κ χ Ss gs ν T t w₂ → w₁ = w₂
  | _, _, _, _, _, _, _, _, .plain, h₂ => by cases h₂; rfl
  | _, _, _, _, _, _, _, _, .block _, h₂ => by cases h₂; rfl
  | _, _, _, _, _, _, _, _,
      .codata (decl := decl) (E := E) (qs' := qs') (ls' := ls') (ps' := ps') (as := as) h₁ _
        _ _ hgl₁ hgo₁ hgs₁ hgt₁, h₂ => by
    generalize hA : Term.inst E qs' ls' ps' as = A at h₂
    cases h₂ with
    | data h₂ =>
      injection hA with _ _ hD
      subst hD
      exact (hd.not_hasDataType_hasCodataType h₂ h₁).elim
    | codata h₂ _ _ _ hgl₂ hgo₂ hgs₂ hgt₂ =>
      injection hA with _ _ hD hqs hls hps has
      subst hD hqs hls hps
      obtain ⟨rfl, hT⟩ := hd.hasCodataType_unique h₁ h₂
      cases eq_of_heq hT
      cases eq_of_heq has
      refine congrArg _ (DestructorBranches.ext (hgl₁.trans hgl₂.symm) fun i hi => ?_)
      have hi' := hgl₁ ▸ hi
      rcases hc : decl.codataCases[i]? with _ | ⟨j, T', d⟩
      · rw [List.getElem?_eq_getElem hi'] at hc
        cases hc
      by_cases hn : T'.name = E
      · have hT' := TypeDeclaration.codataTypes_getElem?_of_codataCases (List.mem_of_getElem? hc)
        cases List.eq_of_nodup_map (TypeDeclaration.codataTypes_nodup (hd.nodup h₁.1))
          (List.mem_of_getElem? hT') h₁.2.1 (hn.trans h₁.2.2.symm)
        obtain ⟨⟨_, _, _, _, p, q, ς, ps₁, Ξ, Θ, B, ψ, hi₁, hd₁⟩, rfl, g₁, hg₁⟩ := hgs₁ i j d hc
        obtain ⟨⟨_, _, _, _, _, _, _, ps₂, _, _, _, _, hi₂, hd₂⟩, hi₂', g₂, hg₂⟩ := hgs₂ _ j d hc
        subst hi₂'
        rw [hc] at hi₁ hi₂
        cases hi₁
        cases hi₂
        obtain ⟨-, rfl⟩ := hd₁.params_unique (hd.destructors_nodup h₁) hd₂
        obtain rfl := Term.Resumed.unique hd
          (hgt₁ ⟨_, _, _, _, p, q, ς, ps₁, Ξ, Θ, B, ψ, hc, hd₁⟩ g₁ rfl hg₁)
          (hgt₂ ⟨_, _, _, _, p, q, ς, ps₁, Ξ, Θ, B, ψ, hc, hd₁⟩ g₂ rfl hg₂)
        exact hg₁.trans hg₂.symm
      · exact (hgo₁ i j T' d hc hn).trans (hgo₂ i j T' d hc hn).symm
  | _, _, _, _, _, _, _, _,
      .data (decl := decl) (E := E) (qs' := qs') (ls' := ls') (ps' := ps') (as := as)
        (Cs := Cs₁) (us := us₁) h₁ _ _ _ hCl₁ hC₁ hul₁ hus₁ hut₁, h₂ => by
    generalize hA : Term.inst E qs' ls' ps' as = A at h₂
    cases h₂ with
    | codata h₂ =>
      injection hA with _ _ hD
      subst hD
      exact (hd.not_hasDataType_hasCodataType h₁ h₂).elim
    | @data _ _ _ _ _ _ _ _ _ _ _ _ _ Cs₂ us₂ h₂ _ _ _ hCl₂ hC₂ hul₂ hus₂ hut₂ =>
      injection hA with _ _ hD hqs hls hps has
      subst hD hqs hls hps
      obtain ⟨rfl, hT⟩ := hd.hasDataType_unique h₁ h₂
      cases eq_of_heq hT
      cases eq_of_heq has
      have hCs : Cs₁ = Cs₂ := Motives.ext (hCl₁.trans hCl₂.symm) fun j hj => by
        obtain ⟨T', hT'⟩ : ∃ T', decl.dataTypes[j]? = some T' :=
          ⟨_, List.getElem?_eq_getElem (hCl₁ ▸ hj)⟩
        rw [hC₁ j T' hT', hC₂ j T' hT']
      have hus : us₁ = us₂ := Branches.ext (hul₁.trans hul₂.symm) fun i hi => by
        obtain ⟨⟨j, T', con⟩, hc⟩ : ∃ x, decl.cases[i]? = some x :=
          ⟨_, List.getElem?_eq_getElem (hul₁ ▸ hi)⟩
        obtain ⟨hg₁, ws₁, hw₁⟩ := hus₁ ⟨i, j, T', con, hc⟩
        obtain ⟨hg₂, ws₂, hw₂⟩ := hus₂ ⟨i, j, T', con, hc⟩
        obtain rfl := Terms.Resumed.unique hd (hut₁ ⟨i, j, T', con, hc⟩ ws₁ hw₁)
          (hut₂ ⟨i, j, T', con, hc⟩ ws₂ hw₂)
        exact ⟨hw₁.trans hw₂.symm, hg₁.trans hg₂.symm⟩
      subst hCs hus
      rfl

/-- The terms that rebuild a constructor are unique. -/
theorem Terms.Resumed.unique (hd : sig.Distinct) {names : List Name} {r : Grade}
    {qs : List Quality} {ls : List (Level k)} {ps : List Grade} {κ : Universe k} {nv : Nat}
    {μ : Nest Name} :
    {Γ : Scope} → {Ss : States k Γ} → {gs : DestructorBranches k Γ} → {ns νs : List (Nest Name)} →
      {As ts ys ws₁ ws₂ : Terms k Γ} →
        Terms.Resumed sig names r qs ls ps κ nv μ Ss gs ns νs As ts ys ws₁ →
        Terms.Resumed sig names r qs ls ps κ nv μ Ss gs ns νs As ts ys ws₂ → ws₁ = ws₂
  | _, _, _, _, _, _, _, _, _, _, .nil, h₂ => by cases h₂; rfl
  | _, _, _, _, _, _, _, _, _, _, .plain h₁, h₂ => by
    cases h₂ with
    | plain h₂ => rw [Terms.Resumed.unique hd h₁ h₂]
    | positioned hν => exact absurd rfl hν
  | _, _, _, _, _, _, _, _, _, _, .positioned hν h₁ hs₁, h₂ => by
    cases h₂ with
    | plain => exact absurd rfl hν
    | positioned _ h₂ hs₂ => rw [Term.Resumed.unique hd h₁ h₂, Terms.Resumed.unique hd hs₁ hs₂]
  | _, _, _, _, _, _, _, _, _, _, .recursive _ h₁, h₂ => by
    cases h₂ with
    | recursive _ h₂ => rw [Terms.Resumed.unique hd h₁ h₂]

end

end Sic.Core
