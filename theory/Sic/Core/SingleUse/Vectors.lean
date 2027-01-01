module

public import Sic.Core.Once

/-!
# Vectors of Grades with a Single Use

This module defines when a vector of grades allows one use of a set of variables on the axis of a
mode, and when it allows none, and proves how the operations of the rules of usage carry these
properties to the parts of a term, for the proof of the single use of annex 19 of RFC 36.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading Sic.Math

/-! ## Vectors with a Single Use

A vector of grades allows one use of a set of variables when it allows one use of a variable of the
set and none of the others, or none of them.
The operations by which the rules of usage add and scale the vectors carry these properties to their
parts. -/

/-- The vector `γ` allows one use of one variable of `X` on the axis of `μ`, and none of the
others. -/
def _root_.Sic.Grading.GradeVector.AllowsOne {n : Nat} (μ : Mode) (γ : GradeVector n)
    (X : Set (Fin n)) : Prop :=
  ∃ x, x ∈ X ∧ μ.count (γ x) = .one ∧ ∀ y, y ∈ X → y ≠ x → γ y ∈ μ.erased

/-- The vector `γ` allows no use of the variables of `X` on the axis of `μ`. -/
def _root_.Sic.Grading.GradeVector.AllowsNone {n : Nat} (μ : Mode) (γ : GradeVector n)
    (X : Set (Fin n)) : Prop :=
  ∀ y, y ∈ X → γ y ∈ μ.erased

theorem _root_.Sic.Grading.GradeVector.AllowsOne.le {n : Nat} {μ : Mode} {γ δ : GradeVector n}
    {X : Set (Fin n)} (hle : δ ≤ᶜ γ) : δ.AllowsOne μ X → γ.AllowsOne μ X
  | ⟨x, hx, h, hX⟩ => ⟨x, hx, Mode.count_eq_one_of_le μ _ _ (hle x) h, fun y hy hne =>
    μ.erasesUncounted.le _ _ (hle y) (hX y hy hne)⟩

theorem _root_.Sic.Grading.GradeVector.AllowsNone.le {n : Nat} {μ : Mode} {γ δ : GradeVector n}
    {X : Set (Fin n)} (hle : δ ≤ᶜ γ) (h : δ.AllowsNone μ X) : γ.AllowsNone μ X :=
  fun y hy => μ.erasesUncounted.le _ _ (hle y) (h y hy)

/-- A sum that allows one use of `X` has one part that allows it, the other one allowing none. -/
theorem _root_.Sic.Grading.GradeVector.AllowsOne.of_add {n : Nat} {μ : Mode} {γ δ : GradeVector n}
    {X : Set (Fin n)} (h : GradeVector.AllowsOne μ (γ +ᶜ δ) X) :
    (γ.AllowsOne μ X ∧ δ.AllowsNone μ X) ∨ (γ.AllowsNone μ X ∧ δ.AllowsOne μ X) := by
  obtain ⟨x, hx, h, hX⟩ := h
  have h₁ : ∀ y, y ∈ X → y ≠ x → γ y ∈ μ.erased := fun y hy hne =>
    μ.erasesUncounted.add _ _ (hX y hy hne)
  have h₂ : ∀ y, y ∈ X → y ≠ x → δ y ∈ μ.erased := fun y hy hne =>
    μ.erasesUncounted.add _ (γ y) (Grade.modality.semiring.add_comm (γ y) _ ▸ hX y hy hne)
  have all : ∀ {ζ : GradeVector n}, ζ x ∈ μ.erased → (∀ y, y ∈ X → y ≠ x → ζ y ∈ μ.erased) →
      ζ.AllowsNone μ X := fun h₀ h y hy =>
    if e : y = x then e ▸ h₀ else h y hy e
  rcases Mode.count_add_eq_one μ (γ x) (δ x) h with ⟨h, h₀⟩ | ⟨h₀, h⟩
  · exact .inl ⟨⟨x, hx, h, h₁⟩, all h₀ h₂⟩
  · exact .inr ⟨all h₀ h₁, ⟨x, hx, h, h₂⟩⟩

theorem _root_.Sic.Grading.GradeVector.AllowsOne.of_smul {n : Nat} {μ : Mode} {r : Grade}
    {γ : GradeVector n} {X : Set (Fin n)} (h : GradeVector.AllowsOne μ (r ·ᶜ γ) X) :
    r ∉ μ.erased ∧ γ.AllowsOne μ X := by
  obtain ⟨x, hx, h, hX⟩ := h
  obtain ⟨hr, h⟩ := Mode.count_mul_eq_one μ r (γ x) h
  have hr := Mode.not_mem_erased_of_count μ r hr
  exact ⟨hr, x, hx, h, fun y hy hne => μ.erasesUncounted.mul _ _ hr (hX y hy hne)⟩

theorem _root_.Sic.Grading.GradeVector.AllowsNone.of_smul {n : Nat} {μ : Mode} {r : Grade}
    {γ : GradeVector n} {X : Set (Fin n)} (hr : r ∉ μ.erased)
    (h : GradeVector.AllowsNone μ (r ·ᶜ γ) X) : γ.AllowsNone μ X :=
  fun y hy => μ.erasesUncounted.mul _ _ hr (h y hy)

/-! ## Grades of a Branch

The vector of grades of a branch gives the variables of the scope, those of the fields and those of
the recursive results the grades that the rule of the recursor gives them, and one use of the bound
of a recursor is one use of the variable by the branch or one use of one recursive result. -/

/-- A branch of a recursor whose bound `δ` allows one use of `X` allows one use of `X` or of its
recursive results.
The bound is below the uses `δ₁` of the branch plus itself times the grades of the recursive
results, so that its one use is one of the branch, which then uses no result that counts, or one of
a single result, which the branch then uses once, leaving the variable. -/
theorem _root_.Sic.Grading.GradeVector.AllowsOne.branch {Γ : Scope} {μ : Mode}
    {δ δ₁ : GradeVector Γ.length} {X : Set (Fin Γ.length)} (r : Grade) (vs : List Parameter)
    (g : Nat → Grade) {ns : List (Nest Name)} {ps : List Parameter} {es πs : List Grade}
    (hns : ns.length = ps.length) (hes : es.length = (Telescope.nestResultParams ns ps).length)
    (hπs : πs.length = (Telescope.nestResultParams ns ps).length)
    (hδ : δ ≤ᶜ δ₁ +ᶜ Telescope.resultSum (Telescope.resultGrades ns
      (List.zipWith (· * ·) es πs)) ns ·ᶜ δ) (h : δ.AllowsOne μ X) :
    (((δ₁.extendParams r vs).extendGrades g ps).extendResults (Telescope.resultGrades ns es) ns
      ps).AllowsOne μ (Scope.outer X vs.length ps.length (Telescope.nestResultParams ns ps).length ∪
        Scope.results Γ μ πs vs.length ps.length (Telescope.nestResultParams ns ps).length) := by
  obtain ⟨x, hx, hx₁, hX⟩ := h
  have hlen := Scope.length_extend_extend_extend Γ vs.length ps.length
    (Telescope.nestResultParams ns ps).length
  rw [Telescope.resultSum_resultGrades ns ps _ hns
    (by rw [List.length_zipWith, hes, hπs, Nat.min_self])] at hδ
  have hzip : ∀ {j : Nat} {π : Grade}, πs[j]? = some π →
      ∃ e, es[j]? = some e ∧ (List.zipWith (· * ·) es πs)[j]? = some (e * π) := fun {j π} hπ => by
    have hj : j < es.length := by
      have := (List.getElem?_eq_some_iff.1 hπ).1
      omega
    exact ⟨es[j], List.getElem?_eq_getElem hj, by
      rw [List.getElem?_zipWith, List.getElem?_eq_getElem hj, hπ]⟩
  have hresult : ∀ {j : Nat} {e : Grade}, es[j]? = some e →
      es.getD j Grade.zero = e := fun he => by
    rw [List.getD_eq_getElem?_getD, he]
    rfl
  have h₀ : ∀ y, y ∈ X → y ≠ x → δ₁ y ∈ μ.erased := fun y hy hne =>
    μ.erasesUncounted.add _ _ (μ.erasesUncounted.le _ _ (hδ y) (hX y hy hne))
  rcases Mode.count_add_eq_one μ _ _ (Mode.count_eq_one_of_le μ _ _ (hδ x) hx₁) with
    ⟨h₁, hS⟩ | ⟨h₁, hS⟩
  · have hS := Mode.mem_erased_of_mul (Mode.not_mem_erased_of_count μ _ hx₁) hS
    refine ⟨⟨x + (vs.length + ps.length + (Telescope.nestResultParams ns ps).length),
      by have := x.isLt; omega⟩, .inl ⟨x, hx, rfl⟩, ?_, ?_⟩
    · rw [GradeVector.extendResults_outer δ₁ r vs g _ ns ps rfl]
      exact h₁
    · rintro y (⟨x', hx', hy⟩ | ⟨j, π, hπ, hπμ, hy⟩) hne
      · rw [GradeVector.extendResults_outer δ₁ r vs g _ ns ps hy]
        exact h₀ x' hx' fun e => hne (Fin.ext (by rw [hy, e]))
      · obtain ⟨e, he, hz⟩ := hzip hπ
        rw [GradeVector.extendResults_result _ ns ps es hy, hresult he]
        exact Mode.mem_erased_of_mul hπμ (Mode.mem_erased_of_foldr hS hz)
  · obtain ⟨j, e', he', h₂, hothers⟩ :=
      Mode.exists_count_of_foldr (Mode.count_mul_eq_one μ _ _ hS).1
    obtain ⟨hj, -⟩ := List.getElem?_eq_some_iff.1 he'
    rw [List.length_zipWith] at hj
    obtain ⟨e, he, hz⟩ := hzip (List.getElem?_eq_getElem (show j < πs.length by omega))
    obtain rfl := Option.some.inj (he'.symm.trans hz)
    obtain ⟨h₂, hπ⟩ := Mode.count_mul_eq_one μ _ _ h₂
    refine ⟨⟨(Telescope.nestResultParams ns ps).length - (j + 1), by omega⟩,
      .inr ⟨j, _, List.getElem?_eq_getElem (by omega), Mode.not_mem_erased_of_count μ _ hπ,
        by dsimp only; omega⟩, ?_, ?_⟩
    · rw [GradeVector.extendResults_result _ ns ps es (j := j) (by dsimp only; omega), hresult he]
      exact h₂
    · rintro y (⟨x', hx', hy⟩ | ⟨j', π, hπ', hπμ, hy⟩) hne
      · rw [GradeVector.extendResults_outer δ₁ r vs g _ ns ps hy]
        exact if e : x' = x then e ▸ h₁ else h₀ x' hx' e
      · obtain ⟨e₁, he₁, hz₁⟩ := hzip hπ'
        rw [GradeVector.extendResults_result _ ns ps es hy, hresult he₁]
        exact Mode.mem_erased_of_mul hπμ (hothers j' _ (fun ej => hne (Fin.ext (by
          dsimp only
          omega))) hz₁)

end Sic.Core
