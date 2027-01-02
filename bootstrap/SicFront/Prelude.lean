module

public import Sic.Core.Universe
public import SicFront.Syntax

/-!
# Prelude of the surface

This module defines the prelude of the surface language: the names that every file may use without
introducing them, which are pieces of the language, and what each of them stands for.
The prelude holds two names:

- `type`, which needs a level, and whose term `type 0` stands for the universe `U_0` of the core;
- `data`, which takes no level and stands for no term of the core: as the body of an item, it says
  that the item is a declaration.

The prelude is no signature of the core: the core sees only the universes that its terms stand for.
The other modules of the front name the prelude only through the definitions of this module.
-/

@[expose] public section

namespace SicFront

open Sic.Core

/-! ## Names -/

/-- The name `type`. -/
def Prelude.type : Name :=
  { bytes := "type".toByteArray.data.toList, isName := ⟨_, _, rfl, by decide, by decide⟩ }

/-- The name `data`. -/
def Prelude.data : Name :=
  { bytes := "data".toByteArray.data.toList, isName := ⟨_, _, rfl, by decide, by decide⟩ }

/-- The names of the prelude, by their bytes in UTF-8: `type` and `data`. -/
def Prelude.names : List (List UInt8) := [Prelude.type.bytes, Prelude.data.bytes]

/-- The name is `type`, the only one that needs a level: every other name takes none. -/
def Prelude.NeedsLevel (n : Name) : Prop := n = Prelude.type

instance : DecidablePred Prelude.NeedsLevel := fun _ => by
  unfold Prelude.NeedsLevel; infer_instance

/-- A name of the prelude needs a level or is `data`. -/
theorem Prelude.mem_names_iff {n : Name} :
    n.bytes ∈ Prelude.names ↔ Prelude.NeedsLevel n ∨ n = Prelude.data := by
  have hext {m : Name} : n.bytes = m.bytes ↔ n = m := ⟨Name.ext, congrArg Name.bytes⟩
  simp [Prelude.names, Prelude.NeedsLevel, hext]

/-- The name `data` takes no level. -/
theorem Prelude.not_needsLevel_data : ¬Prelude.NeedsLevel Prelude.data := by decide

/-! ## Universes

The name `type` applied to a level stands for a universe. -/

/-- The universe of the core that a term stands for: `type 0` stands for `U_0`; `none` for every
other term. -/
def Prelude.universe? (t : Term) : Option (Universe 0) :=
  match t.level with
  | some .zero => if Prelude.NeedsLevel t.name then some ⟨.type, .zero⟩ else none
  | none => none

/-- A term stands for a universe exactly when its name needs a level and it is applied to one. -/
theorem Prelude.isSome_universe?_iff {t : Term} :
    (Prelude.universe? t).isSome ↔ Prelude.NeedsLevel t.name ∧ t.level.isSome := by
  obtain ⟨n, _ | ⟨⟩⟩ := t <;> by_cases h : Prelude.NeedsLevel n <;> simp [Prelude.universe?, h]

/-- The universe that a term stands for is `U_0`. -/
theorem Prelude.universe?_eq_some {t : Term} {κ : Universe 0} (h : Prelude.universe? t = some κ) :
    κ = ⟨.type, .zero⟩ := by
  obtain ⟨n, _ | ⟨⟩⟩ := t <;> by_cases hn : Prelude.NeedsLevel n <;>
    simp_all [Prelude.universe?]

/-- A term without a level stands for no universe. -/
theorem Prelude.universe?_eq_none {t : Term} (h : t.level = none) : Prelude.universe? t = none := by
  simp [Prelude.universe?, h]

end SicFront
