module

public import SicFront.Scope

/-!
# Well-formed files

This module states when a file is well formed: the conditions of the surface on each item, which the
core does not state, below the items above it.
-/

@[expose] public section

namespace SicFront

/-! ## Well-Formed Files

A file is well formed when each item satisfies the conditions of the surface below the items above
it, which the core does not state. -/

/-- The term has a name of the prelude or introduced by the items `above`, and is applied to a level
exactly when its name needs one. -/
def Term.WellFormed (above : File) (t : Term) : Prop :=
  t.name.bytes ∈ Prelude.names ++ above.names ∧ (t.level.isSome ↔ Prelude.NeedsLevel t.name)

/-- The conditions of the surface on an item below the items `above`: the names that it introduces
are neither names of the prelude, nor introduced above, nor introduced earlier in the item; its type
is well formed; the body of a declaration, which is `data`, has no level, its type, the sort of the
declaration, stands for a universe, and the type of each of its constructors is its name, without a
level; the body of a definition is well formed, it has no constructor, and its type neither stands
for a universe nor is `data`. -/
def Item.WellFormed (above : File) (item : Item) : Prop :=
  (∀ n ∈ item.names, n.bytes ∉ Prelude.names ++ above.names) ∧
    (item.names.map (·.bytes)).Nodup ∧ item.type.WellFormed above ∧
    if item.IsDeclaration then
      item.body.level = none ∧ (Prelude.universe? item.type).isSome ∧
        ∀ c ∈ item.constructors, c.type = { name := item.name, level := none }
    else
      item.body.WellFormed above ∧ item.constructors = [] ∧
        Prelude.universe? item.type = none ∧ item.type.name ≠ Prelude.data

/-- Each item satisfies the conditions of the surface below the items above it. -/
def File.WellFormed (file : File) : Prop :=
  ∀ i (h : i < file.length), file[i].WellFormed (file.take i)

/-! ## Validation

In a well-formed item, `data` is neither the type of the item nor the type of a constructor. -/

/-- The type of a well-formed item, the sort of a declaration or the type of a definition, is not
`data`. -/
theorem Item.WellFormed.type_ne_data {above : File} {item : Item} (h : item.WellFormed above) :
    item.type.name ≠ Prelude.data := by
  obtain ⟨-, -, -, h⟩ := h
  split at h
  · exact fun he => Prelude.not_needsLevel_data (he ▸ (Prelude.isSome_universe?_iff.1 h.2.1).1)
  · exact h.2.2.2

/-- The type of a constructor of a well-formed item is not `data`. -/
theorem Item.WellFormed.constructor_type_ne_data {above : File} {item : Item}
    (h : item.WellFormed above) : ∀ c ∈ item.constructors, c.type.name ≠ Prelude.data := by
  obtain ⟨hn, -, -, h⟩ := h
  intro c hc he
  split at h
  · rw [h.2.2 c hc] at he
    exact hn _ List.mem_cons_self (List.mem_append_left _ (Prelude.mem_names_iff.2 (.inr he)))
  · rw [h.2.1] at hc
    cases hc

end SicFront
