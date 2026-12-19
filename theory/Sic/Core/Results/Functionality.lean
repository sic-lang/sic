module

public import Sic.Core.Results
import Sic.Core.Lifting.Functionality
import Sic.Core.Syntax.Signature

/-!
# Functionality of the Recursive Results

This module states that, in a signature whose names are distinct, the fields of a constructor have
one telescope of recursive results at most: the nesting of a field tells which rule gives its
result, the motive of a type of the block is the one that the lifting of the block gives its name,
and the type of a nested field has one lifting at most.

ADE have no declared types, and no recursive results of this form.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {k : Nat} {sig : Signature} {v : Lifting.Variables}

/-- Fields have one telescope of recursive results at most, and one list of factors.
RFC: `\mathsf{unique}_{\uparrow\Theta}` -/
theorem Terms.ResultTypes.unique (hd : sig.Distinct) :
    {Δ' Δ : Scope} → {ρ : Lifting k Δ' Δ} → {ns : List (Nest Name)} → {ps : List Parameter} →
      {As xs : Terms k Δ} → {ps₁ ps₂ : List Parameter} → {R₁ : Telescope k Δ' ps₁} →
      {R₂ : Telescope k Δ' ps₂} → {πs₁ πs₂ : List Grade} →
      Terms.ResultTypes sig v ρ ns ps As xs R₁ πs₁ → Terms.ResultTypes sig v ρ ns ps As xs R₂ πs₂ →
        (⟨ps₁, R₁⟩ : (ps' : List Parameter) × Telescope k Δ' ps') = ⟨ps₂, R₂⟩ ∧ πs₁ = πs₂
  | _, _, _, _, _, _, _, _, _, _, _, _, _, .nil, h₂ => by
    cases h₂
    exact ⟨rfl, rfl⟩
  | _, _, _, _, _, _, _, _, _, _, _, _, _, .plain h₁, h₂ => by
    cases h₂ with
    | plain h₂ => exact Terms.ResultTypes.unique hd h₁ h₂
  | _, _, _, _, _, _, _, _, _, _, _, _, _,
      .recursive (D := D) (qs := qs) (ls := ls) (ps₀ := ps₀) (as := as) (As := As) hD₁ h₁, h₂ => by
    generalize hA : Terms.cons (Term.inst D qs ls ps₀ as) As = A at h₂
    cases h₂ with
    | recursive hD₂ h₂ =>
      cases hD₁.symm.trans hD₂
      injection hA with _ hA₁ hA₂
      injection hA₁ with _ hΔ _ _ _ _ has
      obtain rfl := Scope.extend_inj _ hΔ
      cases eq_of_heq has
      subst hA₂
      obtain ⟨h, rfl⟩ := Terms.ResultTypes.unique hd h₁ h₂
      cases h
      exact ⟨rfl, rfl⟩
  | _, _, _, _, _, _, _, _, _, _, _, _, _, .nested hA₁ h₁, h₂ => by
    cases h₂ with
    | nested hA₂ h₂ =>
      obtain ⟨rfl, rfl⟩ := Term.Lifts.unique hd hA₁ hA₂
      obtain ⟨h, rfl⟩ := Terms.ResultTypes.unique hd h₁ h₂
      cases h
      exact ⟨rfl, rfl⟩

/-- A term has one recursive result at most, at its type and at its nesting.
RFC: `\mathsf{unique}_{\mathsf{res}}` -/
theorem Term.NestedResult.unique (hd : sig.Distinct) {nv : Nat} :
    {Γ : Scope} → {ρ : Lifting k Γ Γ} →
      {φ : Name → Term k ((Γ.extend (List.replicate nv (⟨.zero, .zero⟩ : Parameter)).length).extend
        1)} → {n : Nest Name} →
      {A t e₁ e₂ : Term k Γ} → Term.NestedResult sig v ρ φ n A t e₁ →
        Term.NestedResult sig v ρ φ n A t e₂ → e₁ = e₂
  | _, _, _, _, _, _, _, _, .block (D := D) (qs := qs) (ls := ls) (ps := ps) (as := as) _, h₂ => by
    generalize hA : Term.inst D qs ls ps as = A at h₂
    cases h₂ with
    | block =>
      injection hA with _ hΔ _ _ _ _ has
      obtain rfl := Scope.extend_inj _ hΔ
      cases eq_of_heq has
      rfl
    | inst _ hn => exact absurd rfl (hn _)
  | _, _, _, _, _, _, _, _,
      .inst (decl := decl) (D := D) (qs := qs) (ls := ls) (ps := ps) (as := as) (S := S) h₁ hn₁ _
        hνs₁ hasu₁ has₁ _ _ hL₁ hgl₁ hgs₁ hgt₁ hgp₁,
      h₂ => by
    generalize hA : Term.inst D qs ls ps as = A at h₂
    cases h₂ with
    | block =>
      injection hA with _ _ hD
      subst hD
      exact absurd rfl (hn₁ _)
    | inst h₂ _ _ hνs₂ hasu₂ has₂ _ _ hL₂ hgl₂ hgs₂ hgt₂ hgp₂ =>
      injection hA with _ _ hD hqs hls hps has
      subst hD hqs hls hps
      obtain ⟨rfl, hT⟩ := hd.hasCodataType_unique h₁ h₂
      cases eq_of_heq hT
      cases eq_of_heq has
      have hνs : _ = _ := hνs₁.symm.trans hνs₂
      have hasu : _ = _ := hasu₁.symm.trans hasu₂
      subst hνs hasu
      obtain ⟨rfl, rfl, has⟩ := InstanceArgs.Lifts.unique hd has₁ has₂
      cases has
      obtain rfl := TypeDeclaration.lifting_destructors (Entry.typeDeclaration.inj
        (hd.entry_unique hL₁ hL₂ (n := Lifting.name D S) List.mem_cons_self List.mem_cons_self))
      refine congrArg _ (DestructorBranches.ext (hgl₁.trans hgl₂.symm) fun i hi => ?_)
      have hi' := hgl₁ ▸ hi
      obtain ⟨p, q, ς, ps₁, Ξ, Θ, B, ψ, hd₁, g₁, hg₁⟩ := hgs₁ i _ (List.getElem?_eq_getElem hi')
      obtain ⟨_, _, _, ps₂, _, _, _, _, hd₂, g₂, hg₂⟩ := hgs₂ i _ (List.getElem?_eq_getElem hi')
      obtain ⟨-, rfl⟩ := hd₁.params_unique (hd.destructors_nodup h₁) hd₂
      by_cases hB : B.blockNest decl.names = .direct D
      · obtain ⟨Δ₁, _, _, _, bs₁, hR₁, rfl⟩ :=
          hgp₁ i _ p q ς ps₁ Ξ Θ B ψ g₁ (List.getElem?_eq_getElem hi') hd₁ hB hg₁
        obtain ⟨Δ₂, _, _, _, bs₂, hR₂, rfl⟩ :=
          hgp₂ i _ p q ς ps₁ Ξ Θ B ψ g₂ (List.getElem?_eq_getElem hi') hd₁ hB hg₂
        injection hR₁.symm.trans hR₂ with _ hΔ _ _ _ _ hbs
        obtain rfl := Scope.extend_inj _ hΔ
        cases eq_of_heq hbs
        exact hg₁.trans hg₂.symm
      obtain rfl := Term.NestedResult.unique hd
        (hgt₁ i _ p q ς ps₁ Ξ Θ B ψ g₁ (List.getElem?_eq_getElem hi') hd₁ hB hg₁)
        (hgt₂ i _ p q ς ps₁ Ξ Θ B ψ g₂ (List.getElem?_eq_getElem hi') hd₁ hB hg₂)
      exact hg₁.trans hg₂.symm

/-- The terms of fields have one list of recursive results at most.
RFC: `\mathsf{unique}_{\mathsf{res}\Theta}` -/
theorem Terms.ResultTerms.unique (hd : sig.Distinct) {Γ : Scope} {ρ : Lifting k Γ Γ} {nv : Nat}
    {φ : Name → Term k ((Γ.extend (List.replicate nv (⟨.zero, .zero⟩ : Parameter)).length).extend
      1)} :
    {ns : List (Nest Name)} → {ps : List Parameter} → {As ts : Terms k Γ} →
      {ps₁ ps₂ : List Parameter} → {rs₁ : Args k Γ ps₁} → {rs₂ : Args k Γ ps₂} →
      Terms.ResultTerms sig v ρ φ ns ps As ts rs₁ → Terms.ResultTerms sig v ρ φ ns ps As ts rs₂ →
        (⟨ps₁, rs₁⟩ : (ps' : List Parameter) × Args k Γ ps') = ⟨ps₂, rs₂⟩
  | _, _, _, _, _, _, _, _, .nil, h₂ => by
    cases h₂
    rfl
  | _, _, _, _, _, _, _, _, .plain h₁, h₂ => by
    cases h₂ with
    | plain h₂ => exact Terms.ResultTerms.unique hd h₁ h₂
  | _, _, _, _, _, _, _, _, .recursive (D := D) (qs := qs) (ls := ls) (ps₀ := ps₀) (as := as)
      (As := As) h₁, h₂ => by
    generalize hA : Terms.cons (Term.inst D qs ls ps₀ as) As = A at h₂
    cases h₂ with
    | recursive h₂ =>
      injection hA with _ hA₁ hA₂
      injection hA₁ with _ hΔ _ _ _ _ has
      obtain rfl := Scope.extend_inj _ hΔ
      cases eq_of_heq has
      subst hA₂
      cases Terms.ResultTerms.unique hd h₁ h₂
      rfl
  | _, _, _, _, _, _, _, _, .nested he₁ h₁, h₂ => by
    cases h₂ with
    | nested he₂ h₂ =>
      cases Term.NestedResult.unique hd he₁ he₂
      cases Terms.ResultTerms.unique hd h₁ h₂
      rfl

end Sic.Core
