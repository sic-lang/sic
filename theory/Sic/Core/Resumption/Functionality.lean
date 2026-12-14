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

/-- The branch of a destructor has one resumption at most. -/
theorem Term.Resumed.unique (hd : sig.Distinct) {names : List Name} {r : Grade}
    {qs : List Quality} {ls : List (Level k)} {ps : List Grade} {κ : Universe k} {χ : Grade} :
    {Γ : Scope} → {Ss : States k Γ} → {gs : DestructorBranches k Γ} → {ν : Nest Name} →
      {T t w₁ w₂ : Term k Γ} → Term.Resumed sig names r qs ls ps κ χ Ss gs ν T t w₁ →
        Term.Resumed sig names r qs ls ps κ χ Ss gs ν T t w₂ → w₁ = w₂
  | _, _, _, _, _, _, _, _, .plain, h₂ => by cases h₂; rfl
  | _, _, _, _, _, _, _, _, .block _, h₂ => by cases h₂; rfl
  | _, _, _, _, _, _, _, _,
      .codata (decl := decl) (E := E) (qs' := qs') (ls' := ls') (ps' := ps') (as := as) h₁ hqp₁
        _ _ _ hgl₁ hgo₁ hgs₁ hgt₁, h₂ => by
    generalize hA : Term.inst E qs' ls' ps' as = A at h₂
    cases h₂ with
    | codata h₂ hqp₂ _ _ _ hgl₂ hgo₂ hgs₂ hgt₂ =>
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
        obtain ⟨p, q, ς, ps₁, Ξ, Θ, B, ψ, hd₁, g₁, hg₁⟩ := hgs₁ i j d hc
        obtain ⟨_, _, _, ps₂, _, _, _, _, hd₂, g₂, hg₂⟩ := hgs₂ i j d hc
        obtain ⟨-, rfl⟩ := hd₁.params_unique (hd.destructors_nodup h₁) hd₂
        obtain rfl := Term.Resumed.unique hd
          (hgt₁ i j d p q ς ps₁ Ξ Θ B ψ g₁ hc hd₁ hg₁)
          (hgt₂ i j d p q ς ps₁ Ξ Θ B ψ g₂ hc hd₁ hg₂)
        exact hg₁.trans hg₂.symm
      · exact (hgo₁ i j T' d hc hn).trans (hgo₂ i j T' d hc hn).symm

end Sic.Core
