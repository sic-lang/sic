module

public import Sic.Core.Syntax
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

end Sic.Core
