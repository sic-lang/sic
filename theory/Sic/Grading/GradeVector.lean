module

public import Sic.Grading.Grade
public import Sic.Math.Vector

/-!
# Vectors of Grades

This module defines the vectors of grades of annex 10 of RFC 36, one grade for each entry of a
context: the vectors of `Sic/Math/Vector.lean` whose elements are grades, whose operations, order
and laws are those of the vectors at the modality of the grades, `Grade.modality`.
The entries are numbered by de Bruijn indices, the last entry of the context being `0`.
These vectors differ from the contexts of grades of ADE, [`Conₘ`][ADE], as the vectors of
`Sic/Math/Vector.lean` do.
-/

@[expose] public section

namespace Sic.Grading

/-- A vector of grades over `n` entries, which gives each entry its grade.
Its counterpart in ADE is at their modality of grades.
RFC: `\mathsf{vector}_\gamma`

ADE: [`Conₘ`][ADE], in `Graded/Context.agda`. -/
abbrev GradeVector (n : Nat) : Type := Sic.Math.Vector Grade n

/-- `𝟘ᶜ`, the zero vector of grades.
RFC: `\mathsf{zero}_\gamma`

ADE: [`𝟘ᶜ`][ADE], in `Graded/Context.agda`. -/
notation "𝟘ᶜ" => Sic.Math.Vector.zero Grade.zero

/-! ## Operations

The operations and the laws of the vectors that the core uses take the name of the vectors of
grades, so that only this module names the vectors. -/

namespace GradeVector

export Sic.Math.Vector (add add_le_add extend module smul update zero)

end GradeVector

end Sic.Grading
