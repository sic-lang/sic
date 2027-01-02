module

public import SicFront.Scope

/-!
# Typing of a file

This module states the typing rules of the surface, `Term.IsType` and `Term.HasType`, from the
denotations of the names alone, and when a file is well formed, `File.WellFormed`: each of its items
satisfies these rules and the other conditions of the surface, below the items above it.
-/

@[expose] public section

namespace SicFront

/-! ## Typing Rules

A term of a file is a name, applied to a level or not, so that its typing reduces to what its name
denotes below the items above. -/

/-- `above ⊢ t type`: the term `t` is the name of a declared type, without a level. -/
def Term.IsType (above : File) (t : Term) : Prop :=
  t.level = none ∧ above.denotation? t.name = some .type

/-- `above ⊢ t : A`: the term `t` is a term of the declared type `A`. -/
inductive Term.HasType (above : File) : Term → Name → Prop where
  /-- A constructor of the declared type `A`. -/
  | ctor {n A : Name} (h : above.denotation? n = some (.ctor A)) :
      Term.HasType above { name := n, level := none } A
  /-- A constant of the type `A`. -/
  | const {n A : Name} (h : above.denotation? n = some (.const A)) :
      Term.HasType above { name := n, level := none } A

/-- A term is a term of `A` exactly when it has no level and its name denotes a constructor of `A`
or a constant of the type `A`. -/
theorem Term.hasType_iff {above : File} {t : Term} {A : Name} :
    t.HasType above A ↔ t.level = none ∧
      (above.denotation? t.name = some (.ctor A) ∨ above.denotation? t.name = some (.const A)) := by
  constructor
  · rintro (h | h)
    · exact ⟨rfl, .inl h⟩
    · exact ⟨rfl, .inr h⟩
  · obtain ⟨n, l⟩ := t
    rintro ⟨rfl, h | h⟩
    · exact .ctor h
    · exact .const h

/-! ## Well-Formed Files

A file is well formed when each item satisfies the typing rules and the other conditions of the
surface below the items above it. -/

/-- The term has a name of the prelude or introduced by the items `above`, and is applied to a level
exactly when its name needs one. -/
def Term.WellFormed (above : File) (t : Term) : Prop :=
  t.name.bytes ∈ Prelude.names ++ above.names ∧ (t.level.isSome ↔ Prelude.NeedsLevel t.name)

/-- The conditions of the surface on an item below the items `above`: the names that it introduces
are neither names of the prelude, nor introduced above, nor introduced earlier in the item; its type
is well formed; the body of a declaration, which is `data`, has no level, its type, the sort of the
declaration, stands for a universe, and the type of each of its constructors is its name, without a
level; the body of a definition is well formed, it has no constructor, its type neither stands for a
universe nor is `data`, its type is the name of a declared type, and its body has this type. -/
def Item.WellFormed (above : File) (item : Item) : Prop :=
  (∀ n ∈ item.names, n.bytes ∉ Prelude.names ++ above.names) ∧
    (item.names.map (·.bytes)).Nodup ∧ item.type.WellFormed above ∧
    if item.IsDeclaration then
      item.body.level = none ∧ (Prelude.universe? item.type).isSome ∧
        ∀ c ∈ item.constructors, c.type = { name := item.name, level := none }
    else
      item.body.WellFormed above ∧ item.constructors = [] ∧
        Prelude.universe? item.type = none ∧ item.type.name ≠ Prelude.data ∧
        item.type.IsType above ∧ item.body.HasType above item.type.name

/-- Each item satisfies the conditions of the surface below the items above it. -/
def File.WellFormed (file : File) : Prop :=
  ∀ i (h : i < file.length), file[i].WellFormed (file.take i)

/-- A well-formed definition has no constructor, its type is the name of a declared type, and its
body has this type. -/
theorem Item.WellFormed.of_definition {above : File} {item : Item} (h : item.WellFormed above)
    (hd : ¬item.IsDeclaration) :
    item.constructors = [] ∧ item.type.IsType above ∧ item.body.HasType above item.type.name := by
  obtain ⟨-, -, -, h⟩ := h
  rw [ite_eq_right hd] at h
  exact ⟨h.2.1, h.2.2.2.2⟩

/-- The first items of a well-formed file form a well-formed file. -/
theorem File.WellFormed.take {file : File} (h : file.WellFormed) (n : Nat) :
    File.WellFormed (file.take n) := by
  intro i hi
  have hi' : i < n ∧ i < file.length := by simpa [Nat.lt_min] using hi
  rw [List.getElem_take, List.take_take, Nat.min_eq_left (Nat.le_of_lt hi'.1)]
  exact h i hi'.2

/-! ## Validation

A term has one type at most, which the file declares when it is well formed, and a term of a
declared type is no type.
In a well-formed item, `data` is neither the type of the item nor the type of a constructor. -/

/-- A term has one type at most. -/
theorem Term.HasType.unique {above : File} {t : Term} {A B : Name} (hA : t.HasType above A)
    (hB : t.HasType above B) : A = B := by
  cases hA <;> cases hB <;> simp_all

/-- A term of a declared type is no type. -/
theorem Term.HasType.not_isType {above : File} {t : Term} {A : Name} (h : t.HasType above A) :
    ¬t.IsType above := by
  cases h <;> simp_all [Term.IsType]

/-- The type of a term below the items of a well-formed file is a type that the file declares. -/
theorem Term.HasType.denotation?_eq_type {file : File} (hw : file.WellFormed) {t : Term} {A : Name}
    (h : t.HasType file A) : file.denotation? A = some .type := by
  cases h with
  | ctor h =>
    obtain ⟨j, hj, hn⟩ := File.exists_of_denotation?_eq_some h
    obtain ⟨hd, rfl, -⟩ := Item.denotation?_eq_ctor hn
    have hnew : File.denotation? (file.take j) file[j].name = none := by
      rw [← Option.not_isSome_iff_eq_none, File.isSome_denotation?_iff]
      · exact fun h => (hw j hj).1 _ List.mem_cons_self (List.mem_append_right _ h)
      · intro item hi hd
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hi
        exact ((hw.take j i _).of_definition hd).1
    have hA : File.denotation? (file.take j ++ file[j] :: file.drop (j + 1)) file[j].name =
        some .type := by
      unfold File.denotation? at hnew ⊢
      rw [List.findSome?_append, hnew, List.findSome?_cons, Item.denotation?, ite_eq_left hd,
        ite_eq_left rfl]
      rfl
    rwa [← List.drop_eq_getElem_cons hj, List.take_append_drop] at hA
  | const h =>
    obtain ⟨j, hj, hn⟩ := File.exists_of_denotation?_eq_some h
    obtain ⟨hd, -, rfl⟩ := Item.denotation?_eq_const hn
    have hA := ((hw j hj).of_definition hd).2.1.2
    have := File.denotation?_append (file.drop j) (by rw [hA]; rfl)
    rwa [List.take_append_drop, hA] at this

/-- The type of a well-formed item, the sort of a declaration or the type of a definition, is not
`data`. -/
theorem Item.WellFormed.type_ne_data {above : File} {item : Item} (h : item.WellFormed above) :
    item.type.name ≠ Prelude.data := by
  obtain ⟨-, -, -, h⟩ := h
  split at h
  · exact fun he => Prelude.not_needsLevel_data (he ▸ (Prelude.isSome_universe?_iff.1 h.2.1).1)
  · exact h.2.2.2.1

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
