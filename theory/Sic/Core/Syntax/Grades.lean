module

public import Sic.Core.Syntax.Terms
public import Sic.Grading.GradeVector

/-!
# Grades of the Binders

This module gives the grades of the variables that the binders of the syntax of annex 08 of RFC 36
introduce, which the rules of usage of annex 17 write in their premises by the extension `•` of the
grade vectors of annex 10: each variable of a telescope at the grade of its entry, or at a grade
given for its position; the recursive results of a branch of a recursor, whose positions the
nestings of its fields give, have their grades with the recursive results, in
`Sic/Core/Results.lean`.
They read the grades that the syntax carries, and no judgment, so that the usage, which checks them,
and the relation of run time, which relates the variables that they do not erase, both read them.

ADE extend their grade vectors by one grade for each variable, by [`_∙_`][ADE] in
`Graded/Context.agda`.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

/-- `γ • (r · p₁) • … • (r · pₙ)`: the vector `γ` extended by a grade for each variable of a
telescope whose parameters are `ps`, the grade `pᵢ` of its entry multiplied by `r`, the first
variable first.

ADE: [`_∙_`][ADE], in `Graded/Context.agda`. -/
def _root_.Sic.Grading.GradeVector.extendParams {Γ : Scope} (γ : GradeVector Γ.length) (r : Grade) :
    (ps : List Parameter) → GradeVector (Γ.extend ps.length).length
  | [] => γ
  | p :: ps => extendParams (Γ := .var :: Γ) (γ ∙ (r * p.usage)) r ps

/-- `γ • (r · q₁) • … • (r · qₙ)`: the vector `γ` extended by a grade for each variable of the
telescope `Θ`, the grade `qᵢ` with which the types after its entry use it multiplied by `r`, the
first variable first.

ADE: [`_∙_`][ADE], in `Graded/Context.agda`. -/
def _root_.Sic.Grading.GradeVector.extendTelescope {k : Nat} {Γ : Scope}
    (γ : GradeVector Γ.length) (r : Grade) :
    {ps : List Parameter} → Telescope k Γ ps → GradeVector (Γ.extend ps.length).length
  | [], .nil => γ
  | _ :: _, .cons q _ _ Θ => extendTelescope (Γ := .var :: Γ) (γ ∙ (r * q)) r Θ

/-- The grades of the entries whose parameters are `ps`, the grade `p b` of the entry at each
position `b`, and `0`, erased, after them. -/
def Parameter.grades (ps : List Parameter) : Nat → Grade :=
  fun b => (ps.map (·.usage)).getD b Grade.zero

theorem Parameter.grades_of_getElem? {ps : List Parameter} {l : Nat} {p : Parameter}
    (h : ps[l]? = some p) : Parameter.grades ps l = p.usage := by
  simp [Parameter.grades, List.getD_eq_getElem?_getD, h]

theorem Parameter.map_one_mul (ps : List Parameter) :
    (ps.map fun p => (⟨Grade.one * p.usage, p.requirement⟩ : Parameter)) = ps := by
  have h : (fun p : Parameter => (⟨Grade.one * p.usage, p.requirement⟩ : Parameter)) = id :=
    funext fun p => by rw [Grade.modality.semiring.one_mul]; rfl
  rw [h, List.map_id]

/-- `γ • q₀ • … • qₙ₋₁`: the vector `γ` extended by the grade `q b` of the variable of the entry at
each position `b` of a telescope whose parameters are `ps`, the first one at `0`.

ADE: [`_∙_`][ADE], in `Graded/Context.agda`. -/
def _root_.Sic.Grading.GradeVector.extendGrades {Γ : Scope} (γ : GradeVector Γ.length)
    (q : Nat → Grade) :
    (ps : List Parameter) → GradeVector (Γ.extend ps.length).length
  | [] => γ
  | _ :: ps => extendGrades (Γ := .var :: Γ) (γ ∙ q 0) (fun b => q (b + 1)) ps

theorem _root_.Sic.Grading.GradeVector.extendParams_eq_extendGrades {Γ : Scope} :
    (γ : GradeVector Γ.length) → (r : Grade) → (ps : List Parameter) →
    γ.extendParams r ps = γ.extendGrades (fun l => r * Parameter.grades ps l) ps
  | _, _, [] => rfl
  | γ, r, p :: ps => by
    rw [GradeVector.extendParams, GradeVector.extendGrades,
      extendParams_eq_extendGrades (Γ := .var :: Γ)]
    rfl

theorem _root_.Sic.Grading.GradeVector.extendParams_addNat {Γ : Scope} (γ : GradeVector Γ.length)
    (r : Grade) :
    (ps : List Parameter) → (x : Fin Γ.length) →
      γ.extendParams r ps ((x.addNat ps.length).cast (Scope.length_extend Γ ps.length).symm) =
        γ x
  | [], _ => rfl
  | p :: ps, x => by
    have h := extendParams_addNat (Γ := .var :: Γ) (γ ∙ (r * p.usage)) r ps x.succ
    have he : ((x.addNat (p :: ps).length).cast (Scope.length_extend Γ (p :: ps).length).symm :
        Fin (Γ.extend (p :: ps).length).length) =
        (x.succ.addNat ps.length).cast (Scope.length_extend (.var :: Γ) ps.length).symm :=
      Fin.ext (by simp only [Fin.val_cast, Fin.val_addNat, Fin.val_succ, List.length_cons]; omega)
    rw [he]
    exact h

theorem _root_.Sic.Grading.GradeVector.extendGrades_addNat {Γ : Scope} (γ : GradeVector Γ.length)
    (g : Nat → Grade) :
    (ps : List Parameter) → (x : Fin Γ.length) →
      γ.extendGrades g ps ((x.addNat ps.length).cast (Scope.length_extend Γ ps.length).symm) =
        γ x
  | [], _ => rfl
  | p :: ps, x => by
    have h := extendGrades_addNat (Γ := .var :: Γ) (γ ∙ g 0) (fun l => g (l + 1)) ps
      x.succ
    have he : ((x.addNat (p :: ps).length).cast (Scope.length_extend Γ (p :: ps).length).symm :
        Fin (Γ.extend (p :: ps).length).length) =
        (x.succ.addNat ps.length).cast (Scope.length_extend (.var :: Γ) ps.length).symm :=
      Fin.ext (by simp only [Fin.val_cast, Fin.val_addNat, Fin.val_succ, List.length_cons]; omega)
    rw [he]
    exact h

theorem _root_.Sic.Grading.GradeVector.extendParams_extendParams_extendParams_addNat {Γ : Scope}
    (γ : GradeVector Γ.length) (r₀ r₁ r₂ : Grade) (ps₀ ps₁ ps₂ : List Parameter)
    (x : Fin Γ.length) :
    ((γ.extendParams r₀ ps₀).extendParams r₁ ps₁).extendParams r₂ ps₂
        ((x.addNat (ps₀.length + ps₁.length + ps₂.length)).cast
          (Scope.length_extend_extend_extend Γ _ _ _).symm) = γ x := by
  have he : ((x.addNat (ps₀.length + ps₁.length + ps₂.length)).cast
      (Scope.length_extend_extend_extend Γ _ _ _).symm :
        Fin (((Γ.extend ps₀.length).extend ps₁.length).extend ps₂.length).length) =
      ((((((x.addNat ps₀.length).cast (Scope.length_extend Γ _).symm).addNat
        ps₁.length).cast (Scope.length_extend _ _).symm).addNat ps₂.length).cast
          (Scope.length_extend _ _).symm) :=
    Fin.ext (by simp only [Fin.val_cast, Fin.val_addNat]; omega)
  rw [he, GradeVector.extendParams_addNat, GradeVector.extendParams_addNat,
    GradeVector.extendParams_addNat]

theorem _root_.Sic.Grading.GradeVector.extendParams₃_outer {Γ : Scope} (γ : GradeVector Γ.length)
    (r₀ r₁ r₂ : Grade) (ps₀ ps₁ ps₂ : List Parameter) {x : Fin Γ.length}
    {y : Fin (((Γ.extend ps₀.length).extend ps₁.length).extend ps₂.length).length}
    (hy : (y : Nat) = x + (ps₀.length + ps₁.length + ps₂.length)) :
    ((γ.extendParams r₀ ps₀).extendParams r₁ ps₁).extendParams r₂ ps₂ y = γ x := by
  rw [← GradeVector.extendParams_extendParams_extendParams_addNat γ r₀ r₁ r₂ ps₀ ps₁ ps₂ x]
  exact congrArg _ (Fin.ext hy)

theorem _root_.Sic.Grading.GradeVector.extendGrades_lt {Γ : Scope} (γ : GradeVector Γ.length)
    (g : Nat → Grade) : (ps : List Parameter) → (i : Fin (Γ.extend ps.length).length) →
      (i : Nat) < ps.length → γ.extendGrades g ps i = g (ps.length - 1 - i)
  | [], _, h => nomatch h
  | p :: ps, i, h => by
    rw [GradeVector.extendGrades]
    by_cases h₁ : (i : Nat) < ps.length
    · rw [extendGrades_lt (Γ := .var :: Γ) _ _ ps i h₁]
      congr 1
      simp only [List.length_cons]
      omega
    · have e : i = ((⟨0, Nat.zero_lt_succ _⟩ : Fin (Scope.Entry.var :: Γ).length).addNat
          ps.length).cast (Scope.length_extend (.var :: Γ) ps.length).symm :=
        Fin.ext (by simp only [Fin.val_cast, Fin.val_addNat, List.length_cons] at h ⊢; omega)
      have h₀ : (p :: ps).length - 1 - (i : Nat) = 0 := by
        simp only [List.length_cons] at h ⊢
        omega
      rw [h₀, e, GradeVector.extendGrades_addNat]
      rfl

end Sic.Core
