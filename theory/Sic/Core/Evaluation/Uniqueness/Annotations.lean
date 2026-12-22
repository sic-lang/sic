module

public import Sic.Core.Evaluation.Claims

/-!
# Annotations

This module states what the proof of the invariant of the uniqueness at run time reads of the
annotations of the heap along a run: the extension of an annotation is a preorder, the annotation of
a new closure extends the annotation of the heap, and an annotation stays valid when the evaluation
allocates cells, values and the closure of a corecursor whose branches have their ownership and
their usage.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading Sic.Math

theorem Heap.Annotation.Extends.refl (H : Heap) (g : Heap.Annotation) :
    Heap.Annotation.Extends H g g := fun _ _ => ⟨rfl, rfl⟩

theorem Heap.Annotation.Extends.trans {H H' : Heap} {g₁ g₂ g₃ : Heap.Annotation}
    (hH : H.Extends H') (h₁ : Heap.Annotation.Extends H g₁ g₂)
    (h₂ : Heap.Annotation.Extends H' g₂ g₃) : Heap.Annotation.Extends H g₁ g₃ := fun ℓ hℓ =>
  have hℓ' : ℓ < H'.length := Nat.lt_of_lt_of_le hℓ hH.length_le
  ⟨(h₂ ℓ hℓ').1.trans (h₁ ℓ hℓ).1, (h₂ ℓ hℓ').2.trans (h₁ ℓ hℓ).2⟩

/-- The annotation `𝒜` with the ownership `φ` and the usage `ν` of the scope of `n` variables of the
closure at the address `ℓ`. -/
def Heap.Annotation.set (𝒜 : Heap.Annotation) (ℓ n : Nat) (φ ν : MultiplicityVector n) :
    Heap.Annotation where
  ownership ℓ' n' := if h : ℓ' = ℓ ∧ n' = n then h.2 ▸ φ else 𝒜.ownership ℓ' n'
  usage ℓ' n' := if h : ℓ' = ℓ ∧ n' = n then h.2 ▸ ν else 𝒜.usage ℓ' n'

theorem Heap.Annotation.set_self (g : Heap.Annotation) (ℓ n : Nat) (φ δ : MultiplicityVector n) :
    (g.set ℓ n φ δ).ownership ℓ n = φ ∧ (g.set ℓ n φ δ).usage ℓ n = δ := by
  simp [Heap.Annotation.set]

theorem Heap.Annotation.set_extends (H : Heap) (g : Heap.Annotation) (n : Nat)
    (φ δ : MultiplicityVector n) : Heap.Annotation.Extends H g (g.set H.length n φ δ) :=
  fun ℓ hℓ => by
    have hne : ℓ ≠ H.length := Nat.ne_of_lt hℓ
    constructor <;> funext n' <;> simp [Heap.Annotation.set, hne]

theorem Heap.Annotation.Valid.concat {Ω : Name → Multiplicity} {H : Heap} {g : Heap.Annotation}
    (hg : g.Valid Ω H) {v : Value} (hv : ∀ n E Ps πs ϱs as, v ≠ .corec n E Ps πs ϱs as)
    (hw : ∀ n E Ps ks j a, v ≠ .resumed n E Ps ks j a) : g.Valid Ω (H ++ [v]) := by
  have hold : ∀ ℓ w, (H ++ [v])[ℓ]? = some w → (w = v ∧ ℓ = H.length) ∨ H[ℓ]? = some w :=
    fun ℓ w h => by
      by_cases hℓ : ℓ < H.length
      · rw [List.getElem?_append_left hℓ] at h
        exact .inr h
      · have hlt := (List.getElem?_eq_some_iff.1 h).1
        obtain rfl : ℓ = H.length := by simp at hlt; omega
        rw [List.getElem?_concat_length] at h
        exact .inl ⟨(Option.some.inj h).symm, rfl⟩
  refine ⟨fun ℓ n E Ps πs ϱs as h => ?_, fun ℓ n E Ps ks j a h => ?_⟩
  · rcases hold _ _ h with ⟨he, -⟩ | h'
    · exact absurd he.symm (hv n E Ps πs ϱs as)
    · exact hg.1 ℓ n E Ps πs ϱs as h'
  · rcases hold _ _ h with ⟨he, -⟩ | h'
    · exact absurd he.symm (hw n E Ps ks j a)
    · exact hg.2 ℓ n E Ps ks j a h'

/-- A heap extended by a closure or by a value whose positions are resumed, annotated by the
ownership and the usage of its scope, at the address of the new value. -/
theorem Heap.Annotation.Valid.concat_set {Ω : Name → Multiplicity} {H : Heap}
    {g : Heap.Annotation} (hg : g.Valid Ω H) {n : Nat} {v : Value} {φ δ : MultiplicityVector n}
    (hc : ∀ n' E Ps πs ϱs as, v = .corec n' E Ps πs ϱs as →
      ∃ h : n' = n, TargetCorecBranches.Ownership Ω φ (h ▸ Ps) ∧
        TargetCorecBranches.Usage δ (h ▸ Ps))
    (hr : ∀ n' E Ps ks j a, v = .resumed n' E Ps ks j a →
      ∃ h : n' = n, TargetCorecBranches.Ownership Ω φ (h ▸ Ps) ∧
        TargetCorecBranches.ResumedUsage δ (h ▸ Ps) ks j) :
    (g.set H.length n φ δ).Valid Ω (H ++ [v]) := by
  have hold : ∀ ℓ w, (H ++ [v])[ℓ]? = some w → (w = v ∧ ℓ = H.length) ∨
      (ℓ < H.length ∧ H[ℓ]? = some w) := fun ℓ w h => by
    by_cases hℓ : ℓ < H.length
    · rw [List.getElem?_append_left hℓ] at h
      exact .inr ⟨hℓ, h⟩
    · have hlt := (List.getElem?_eq_some_iff.1 h).1
      obtain rfl : ℓ = H.length := by simp at hlt; omega
      rw [List.getElem?_concat_length] at h
      exact .inl ⟨(Option.some.inj h).symm, rfl⟩
  have hext := Heap.Annotation.set_extends H g n φ δ
  refine ⟨fun ℓ n' E Ps πs ϱs as h => ?_, fun ℓ n' E Ps ks j a h => ?_⟩
  · rcases hold _ _ h with ⟨he, rfl⟩ | ⟨hℓ, h'⟩
    · obtain ⟨rfl, hφ, hδ⟩ := hc _ _ _ _ _ _ he.symm
      rw [(Heap.Annotation.set_self g H.length _ φ δ).1,
        (Heap.Annotation.set_self g H.length _ φ δ).2]
      exact ⟨hφ, hδ⟩
    · rw [(hext ℓ hℓ).1, (hext ℓ hℓ).2]
      exact hg.1 ℓ n' E Ps πs ϱs as h'
  · rcases hold _ _ h with ⟨he, rfl⟩ | ⟨hℓ, h'⟩
    · obtain ⟨rfl, hφ, hδ⟩ := hr _ _ _ _ _ _ he.symm
      rw [(Heap.Annotation.set_self g H.length _ φ δ).1,
        (Heap.Annotation.set_self g H.length _ φ δ).2]
      exact ⟨hφ, hδ⟩
    · rw [(hext ℓ hℓ).1, (hext ℓ hℓ).2]
      exact hg.2 ℓ n' E Ps ks j a h'

theorem Heap.Annotation.Valid.concat_corec {Ω : Name → Multiplicity} {H : Heap}
    {g : Heap.Annotation} (hg : g.Valid Ω H) {n : Nat} {E : List Nat} {Ps : TargetCorecBranches n}
    {πs ϱs : List Multiplicity} {as : List Nat} {φ δ : MultiplicityVector n}
    (hφ : TargetCorecBranches.Ownership Ω φ Ps) (hδ : TargetCorecBranches.Usage δ Ps) :
    (g.set H.length n φ δ).Valid Ω (H ++ [.corec n E Ps πs ϱs as]) :=
  hg.concat_set (fun _ _ _ _ _ _ h => by cases h; exact ⟨rfl, hφ, hδ⟩) nofun

theorem Heap.Annotation.Valid.concat_resumed {Ω : Name → Multiplicity} {H : Heap}
    {g : Heap.Annotation} (hg : g.Valid Ω H) {n : Nat} {E : List Nat} {Ps : TargetCorecBranches n}
    {ks : ResumptionCases} {j a : Nat} {φ δ : MultiplicityVector n}
    (hφ : TargetCorecBranches.Ownership Ω φ Ps) (hδ : TargetCorecBranches.ResumedUsage δ Ps ks j) :
    (g.set H.length n φ δ).Valid Ω (H ++ [.resumed n E Ps ks j a]) :=
  hg.concat_set nofun (fun _ _ _ _ _ _ h => by cases h; exact ⟨rfl, hφ, hδ⟩)

theorem Heap.Annotation.Valid.bind {Ω : Name → Multiplicity} {H : Heap} {g : Heap.Annotation}
    (hg : g.Valid Ω H) (πs : List Multiplicity) (as : List Nat) : g.Valid Ω (H.bind πs as) := by
  have hold : ∀ ℓ w, (H.bind πs as)[ℓ]? = some w → (∃ π a, w = Value.cell π a) ∨ H[ℓ]? = some w :=
    fun ℓ w h => by
      by_cases hℓ : ℓ < H.length
      · rw [Heap.bind, List.getElem?_append_left hℓ] at h
        exact .inr h
      · rw [Heap.bind, List.getElem?_append_right (Nat.le_of_not_lt hℓ),
          List.getElem?_zipWith] at h
        revert h
        cases πs[ℓ - H.length]? <;> cases as[ℓ - H.length]? <;> simp
        exact fun h => .inl ⟨_, _, h.symm⟩
  refine ⟨fun ℓ n E Ps πs' ϱs as' h => ?_, fun ℓ n E Ps ks j a h => ?_⟩
  · rcases hold _ _ h with ⟨_, _, he⟩ | h'
    · cases he
    · exact hg.1 ℓ n E Ps πs' ϱs as' h'
  · rcases hold _ _ h with ⟨_, _, he⟩ | h'
    · cases he
    · exact hg.2 ℓ n E Ps ks j a h'

end Sic.Core
