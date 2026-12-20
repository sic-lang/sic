module

public import Sic.Core.Universe
public import SicFront.Syntax

/-!
# Prelude of the surface

This module defines the prelude of the surface language: the names that every file may use without
introducing them, which are pieces of the language, and the sort of the core that each of their
terms stands for.
The prelude holds the name `type`, whose term `type 0` stands for the universe `U_0` of the core.
It is no signature of the core: the core sees only the sorts that its terms stand for.

The other modules of the front name the prelude only through `Prelude.names` and
`Prelude.universe?`.
-/

@[expose] public section

namespace SicFront

open Sic.Core

/-! ## Names -/

/-- The name `type`, by its bytes in UTF-8. -/
def Prelude.type : List UInt8 := "type".toByteArray.data.toList

/-- The names of the prelude, by their bytes in UTF-8: `type`. -/
def Prelude.names : List (List UInt8) := [Prelude.type]

/-! ## Universes

A term of the prelude is a name of the prelude applied to a level, and stands for a universe. -/

/-- The universe of the core that a term of the prelude stands for: `type 0` stands for `U_0`;
`none` for every other term. -/
def Prelude.universe? (t : Term) : Option (Universe 0) :=
  match t.level with
  | some .zero => if t.name.bytes = Prelude.type then some ⟨.type, .zero⟩ else none
  | none => none

/-- A term stands for a universe exactly when its name is a name of the prelude and it is applied to
a level. -/
theorem Prelude.isSome_universe?_iff {t : Term} :
    (Prelude.universe? t).isSome ↔ t.name.bytes ∈ Prelude.names ∧ t.level.isSome := by
  obtain ⟨n, _ | ⟨⟩⟩ := t <;> by_cases h : n.bytes = Prelude.type <;>
    simp [Prelude.universe?, Prelude.names, h]

/-- The universe that a term of the prelude stands for is `U_0`. -/
theorem Prelude.universe?_eq_some {t : Term} {κ : Universe 0} (h : Prelude.universe? t = some κ) :
    κ = ⟨.type, .zero⟩ := by
  obtain ⟨n, _ | ⟨⟩⟩ := t <;> by_cases hn : n.bytes = Prelude.type <;>
    simp_all [Prelude.universe?]

end SicFront
