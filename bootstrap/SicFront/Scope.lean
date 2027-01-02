module

public import SicFront.Prelude

/-!
# Scope of a file

This module defines the names that the items of a file introduce and what each of them denotes:
a declared type, a constructor or a constant.
-/

@[expose] public section

namespace SicFront

/-! ## Declarations and Definitions -/

/-- The item is a declaration, of a data type: its body has the name `data`.
Any other item is a definition, of a constant. -/
def Item.IsDeclaration (item : Item) : Prop := item.body.name = Prelude.data

instance : DecidablePred Item.IsDeclaration := fun _ => by
  unfold Item.IsDeclaration; infer_instance

/-! ## Names -/

/-- The names that an item introduces: its own, then those of its constructors, in order. -/
def Item.names (item : Item) : List Name :=
  item.name :: item.constructors.map (·.name)

/-- The names that the items of a file introduce, by their bytes, in order. -/
def File.names (file : File) : List (List UInt8) :=
  file.flatMap fun item => item.names.map (·.bytes)

/-! ## Denotations

A name that an item introduces denotes a declared type, a constructor of a declared type, or a
constant of a type. -/

/-- What a name that an item introduces denotes. -/
inductive Denotation where
  /-- A declared type. -/
  | type
  /-- A constructor of the declared type `D`. -/
  | ctor (D : Name)
  /-- A constant of the type `A`. -/
  | const (A : Name)
  deriving DecidableEq

/-- What the name `n` denotes in an item that introduces it, and `none` in another item. -/
def Item.denotation? (n : Name) (item : Item) : Option Denotation :=
  if item.IsDeclaration then
    if item.name = n then some .type
    else if n ∈ item.constructors.map (·.name) then some (.ctor item.name)
    else none
  else if item.name = n then some (.const item.type.name)
  else none

/-- What the name `n` denotes in the first of the items `above` that introduces it. -/
def File.denotation? (above : File) (n : Name) : Option Denotation :=
  above.findSome? (Item.denotation? n)

/-- A declaration, or a definition without constructor, gives a denotation to the names that it
introduces, and to no other. -/
theorem Item.isSome_denotation?_iff {n : Name} {item : Item}
    (h : ¬item.IsDeclaration → item.constructors = []) :
    (item.denotation? n).isSome ↔ n ∈ item.names := by
  simp only [Item.denotation?, Item.names, List.mem_cons]
  by_cases hn : item.name = n
  · by_cases hd : item.IsDeclaration <;> simp [hd, hn]
  · have hn' : ¬n = item.name := fun e => hn e.symm
    by_cases hd : item.IsDeclaration
    · by_cases hc : n ∈ item.constructors.map (·.name) <;> simp [hd, hn, hn', hc]
    · simp [hd, hn, hn', h hd]

/-- A name has a denotation below the items `above`, whose definitions have no constructor, exactly
when one of them introduces it. -/
theorem File.isSome_denotation?_iff {above : File} {n : Name}
    (h : ∀ item ∈ above, ¬item.IsDeclaration → item.constructors = []) :
    (above.denotation? n).isSome ↔ n.bytes ∈ above.names := by
  simp only [File.denotation?, List.findSome?_isSome_iff, File.names, List.mem_flatMap,
    List.mem_map]
  constructor
  · rintro ⟨item, hi, hn⟩
    exact ⟨item, hi, n, (Item.isSome_denotation?_iff (h item hi)).1 hn, rfl⟩
  · rintro ⟨item, hi, m, hm, he⟩
    exact ⟨item, hi, (Item.isSome_denotation?_iff (h item hi)).2 (Name.ext he ▸ hm)⟩

/-- The denotation of a name below items that introduce it stays below more items. -/
theorem File.denotation?_append {above : File} (more : File) {n : Name}
    (h : (above.denotation? n).isSome) :
    (above ++ more).denotation? n = above.denotation? n := by
  simp only [File.denotation?, List.findSome?_append] at h ⊢
  cases hs : above.findSome? (Item.denotation? n) with
  | none => simp [hs] at h
  | some _ => rfl

/-- The item of a file that gives a name its denotation. -/
theorem File.exists_of_denotation?_eq_some {above : File} {n : Name} {x : Denotation}
    (h : above.denotation? n = some x) :
    ∃ j, ∃ hj : j < above.length, above[j].denotation? n = some x := by
  obtain ⟨item, hi, hx⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hi
  exact ⟨j, hj, hx⟩

/-- A name that denotes a declared type is the name of a declaration. -/
theorem Item.denotation?_eq_type {n : Name} {item : Item} (h : item.denotation? n = some .type) :
    item.IsDeclaration ∧ item.name = n := by
  unfold Item.denotation? at h
  repeat' split at h
  all_goals first | exact ⟨‹_›, ‹_›⟩ | cases h

/-- A name that denotes a constructor of `D` is a constructor of a declaration of the name `D`. -/
theorem Item.denotation?_eq_ctor {n D : Name} {item : Item}
    (h : item.denotation? n = some (.ctor D)) :
    item.IsDeclaration ∧ item.name = D ∧ ∃ c ∈ item.constructors, c.name = n := by
  unfold Item.denotation? at h
  repeat' split at h
  all_goals cases h
  exact ⟨‹_›, rfl, List.mem_map.1 ‹_›⟩

/-- A name that denotes a constant of the type `A` is the name of a definition of the type `A`. -/
theorem Item.denotation?_eq_const {n A : Name} {item : Item}
    (h : item.denotation? n = some (.const A)) :
    ¬item.IsDeclaration ∧ item.name = n ∧ item.type.name = A := by
  unfold Item.denotation? at h
  repeat' split at h
  all_goals cases h
  exact ⟨‹_›, ‹_›, rfl⟩

end SicFront
