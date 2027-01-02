module

public import Sic.Core.Evaluation.Claims

/-!
# Annotations

This module states what the proof of the invariant of the uniqueness at run time reads of the
annotations of the heap along a run: the extension of an annotation is a preorder, the annotation of
a new closure extends the annotation of the heap, and an annotation keeps its invariant when the
evaluation allocates cells, values, and the closure of a corecursor whose branches have their
ownership and their usage and which shares its scope when it resumes.
The empty heap has the invariant.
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

/-- The empty heap has the invariant, whatever its annotation is. -/
theorem Heap.Annotation.Invariant.empty (Ω : Name → Multiplicity) (g : Heap.Annotation) :
    g.Invariant Ω [] := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> exact fun _ _ _ _ _ _ _ h => absurd h (by simp)

/-- The invariant of a heap that extends a heap that has it, when each closure of the larger heap is
one of the smaller heap or has the properties that the invariant states. -/
theorem Heap.Annotation.Invariant.extend {Ω : Name → Multiplicity} {H H' : Heap}
    {g g' : Heap.Annotation} (hg : g.Invariant Ω H) (hgg : Heap.Annotation.Extends H g g')
    (hc : ∀ ℓ n E Ps πs ϱs as, H'[ℓ]? = some (.corec n E Ps πs ϱs as) →
      H[ℓ]? = some (.corec n E Ps πs ϱs as) ∨
        TargetCorecBranches.Ownership Ω (g'.ownership ℓ n) Ps ∧
          TargetCorecBranches.Usage (g'.usage ℓ n) Ps ∧
            Ps.ResumeShared (g'.ownership ℓ n) (g'.usage ℓ n))
    (hr : ∀ ℓ n E Ps ks j a, H'[ℓ]? = some (.resumed n E Ps ks j a) →
      H[ℓ]? = some (.resumed n E Ps ks j a) ∨
        TargetCorecBranches.Ownership Ω (g'.ownership ℓ n) Ps ∧
          TargetCorecBranches.ResumedUsage (g'.usage ℓ n) Ps ks j ∧
            Ps.ResumeShared (g'.ownership ℓ n) (g'.usage ℓ n) ∧
              ((Resumption.codata ks j).factor ≠ .zero →
                ∀ x, g'.ownership ℓ n x = .one → g'.usage ℓ n x = .zero)) :
    g'.Invariant Ω H' := by
  have old : ∀ {ℓ v}, H[ℓ]? = some v → ∀ n, g'.ownership ℓ n = g.ownership ℓ n ∧
      g'.usage ℓ n = g.usage ℓ n := fun h n =>
    have h' := hgg _ (List.getElem?_eq_some_iff.1 h).1
    ⟨congrFun h'.1 n, congrFun h'.2 n⟩
  refine ⟨⟨fun ℓ n E Ps πs ϱs as h => ?_, fun ℓ n E Ps ks j a h => ?_⟩,
    fun ℓ n E Ps πs ϱs as h => ?_, fun ℓ n E Ps ks j a h => ?_⟩
  · rcases hc _ _ _ _ _ _ _ h with h | h
    · rw [(old h n).1, (old h n).2]
      exact hg.valid.1 _ _ _ _ _ _ _ h
    · exact ⟨h.1, h.2.1⟩
  · rcases hr _ _ _ _ _ _ _ h with h | h
    · rw [(old h n).1, (old h n).2]
      exact hg.valid.2 _ _ _ _ _ _ _ h
    · exact ⟨h.1, h.2.1⟩
  · rcases hc _ _ _ _ _ _ _ h with h | h
    · rw [(old h n).1, (old h n).2]
      exact hg.shared.1 _ _ _ _ _ _ _ h
    · exact h.2.2
  · rcases hr _ _ _ _ _ _ _ h with h | h
    · rw [(old h n).1, (old h n).2]
      exact hg.shared.2 _ _ _ _ _ _ _ h
    · exact h.2.2

theorem Heap.getElem?_concat_cases {H : Heap} {v w : Value} {ℓ : Nat}
    (h : (H ++ [v])[ℓ]? = some w) : H[ℓ]? = some w ∨ w = v ∧ ℓ = H.length := by
  by_cases hℓ : ℓ < H.length
  · rw [List.getElem?_append_left hℓ] at h
    exact .inl h
  · have hlt := (List.getElem?_eq_some_iff.1 h).1
    obtain rfl : ℓ = H.length := by simp at hlt; omega
    rw [List.getElem?_concat_length] at h
    exact .inr ⟨(Option.some.inj h).symm, rfl⟩

theorem Heap.Annotation.Invariant.concat {Ω : Name → Multiplicity} {H : Heap}
    {g : Heap.Annotation} (hg : g.Invariant Ω H) {v : Value}
    (hv : ∀ n E Ps πs ϱs as, v ≠ .corec n E Ps πs ϱs as)
    (hw : ∀ n E Ps ks j a, v ≠ .resumed n E Ps ks j a) : g.Invariant Ω (H ++ [v]) :=
  hg.extend (.refl _ _)
    (fun _ _ _ _ _ _ _ h => (Heap.getElem?_concat_cases h).imp_right
      fun h => absurd h.1.symm (hv _ _ _ _ _ _))
    (fun _ _ _ _ _ _ _ h => (Heap.getElem?_concat_cases h).imp_right
      fun h => absurd h.1.symm (hw _ _ _ _ _ _))

theorem Heap.Annotation.Invariant.concat_corec {Ω : Name → Multiplicity} {H : Heap}
    {g : Heap.Annotation} (hg : g.Invariant Ω H) {n : Nat} {E : List Nat}
    {Ps : TargetCorecBranches n} {πs ϱs : List Multiplicity} {as : List Nat}
    {φ δ : MultiplicityVector n} (hφ : TargetCorecBranches.Ownership Ω φ Ps)
    (hδ : TargetCorecBranches.Usage δ Ps) (hs : Ps.ResumeShared φ δ) :
    (g.set H.length n φ δ).Invariant Ω (H ++ [.corec n E Ps πs ϱs as]) := by
  refine hg.extend (Heap.Annotation.set_extends H g n φ δ) (fun ℓ n' E' Ps' πs' ϱs' as' h => ?_)
    (fun ℓ n' E' Ps' ks j a h => (Heap.getElem?_concat_cases h).imp_right fun h => nomatch h.1)
  rcases Heap.getElem?_concat_cases h with h | ⟨he, rfl⟩
  · exact .inl h
  · cases he
    rw [(Heap.Annotation.set_self g H.length _ φ δ).1,
      (Heap.Annotation.set_self g H.length _ φ δ).2]
    exact .inr ⟨hφ, hδ, hs⟩

theorem Heap.Annotation.Invariant.concat_resumed {Ω : Name → Multiplicity} {H : Heap}
    {g : Heap.Annotation} (hg : g.Invariant Ω H) {n : Nat} {E : List Nat}
    {Ps : TargetCorecBranches n} {ks : ResumptionCases} {j a : Nat} {φ δ : MultiplicityVector n}
    (hφ : TargetCorecBranches.Ownership Ω φ Ps) (hδ : TargetCorecBranches.ResumedUsage δ Ps ks j)
    (hs : Ps.ResumeShared φ δ)
    (hf : (Resumption.codata ks j).factor ≠ .zero → ∀ x, φ x = .one → δ x = .zero) :
    (g.set H.length n φ δ).Invariant Ω (H ++ [.resumed n E Ps ks j a]) := by
  refine hg.extend (Heap.Annotation.set_extends H g n φ δ)
    (fun ℓ n' E' Ps' πs' ϱs' as' h =>
      (Heap.getElem?_concat_cases h).imp_right fun h => nomatch h.1)
    (fun ℓ n' E' Ps' ks' j' a' h => ?_)
  rcases Heap.getElem?_concat_cases h with h | ⟨he, rfl⟩
  · exact .inl h
  · cases he
    rw [(Heap.Annotation.set_self g H.length _ φ δ).1,
      (Heap.Annotation.set_self g H.length _ φ δ).2]
    exact .inr ⟨hφ, hδ, hs, hf⟩

theorem Heap.Annotation.Invariant.bind {Ω : Name → Multiplicity} {H : Heap} {g : Heap.Annotation}
    (hg : g.Invariant Ω H) (πs : List Multiplicity) (as : List Nat) :
    g.Invariant Ω (H.bind πs as) := by
  have hold : ∀ ℓ w, (H.bind πs as)[ℓ]? = some w → H[ℓ]? = some w ∨ ∃ π a, w = Value.cell π a :=
    fun ℓ w h => by
      by_cases hℓ : ℓ < H.length
      · rw [Heap.bind, List.getElem?_append_left hℓ] at h
        exact .inl h
      · rw [Heap.bind, List.getElem?_append_right (Nat.le_of_not_lt hℓ),
          List.getElem?_zipWith] at h
        revert h
        cases πs[ℓ - H.length]? <;> cases as[ℓ - H.length]? <;> simp
        exact fun h => .inr ⟨_, _, h.symm⟩
  exact hg.extend (.refl _ _)
    (fun _ _ _ _ _ _ _ h => (hold _ _ h).imp_right fun ⟨_, _, h⟩ => nomatch h)
    (fun _ _ _ _ _ _ _ h => (hold _ _ h).imp_right fun ⟨_, _, h⟩ => nomatch h)

end Sic.Core
