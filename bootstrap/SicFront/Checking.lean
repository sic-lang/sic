module

public import SicFront.Refusal
public import SicFront.Typing

/-!
# Checking of a file

This module defines the checker of a file of declarations and definitions, `File.check`, and proves
that it decides whether the file is well formed: `File.check_eq_ok_iff`.

The checker takes the items in order, and returns the first refusal: within an item, its name, then
the presence of constructors in a definition, then its type, then its body, then each constructor,
its name before its type; within a term, its scope, then its level, then its place; each at the
offset of the first byte of the name or the term in the printing of the file, the body for the
constructors of a definition.
-/

@[expose] public section

namespace SicFront

/-! ## Checker -/

/-- Nothing when `p` holds, and the refusal `refusal` otherwise. -/
def require (p : Prop) [Decidable p] (refusal : Refusal) : Except Refusal Unit :=
  if p then .ok () else .error refusal

/-- A requirement passes exactly when it holds. -/
theorem require_eq_ok_iff {p : Prop} [Decidable p] {refusal : Refusal} :
    require p refusal = .ok () ↔ p := by
  unfold require
  split <;> simp_all

/-- A sequence of two checks passes exactly when each passes. -/
theorem bind_eq_ok_iff {x : Except Refusal Unit} {f : Unit → Except Refusal Unit} :
    x >>= f = .ok () ↔ x = .ok () ∧ f () = .ok () := by
  cases x <;> simp [bind, Except.bind]

/-- Checks the term `t` at `offset` below the items `above`: refuses it unless its name is a name
of the prelude or introduced above, then unless it is applied to a level exactly when its name
needs one. -/
def Term.check (above : File) (offset : Nat) (t : Term) : Except Refusal Unit := do
  require (t.name.bytes ∈ Prelude.names ++ above.names) ⟨.notDefinedAbove t.name, offset⟩
  if Prelude.NeedsLevel t.name then
    require t.level.isSome ⟨.needsLevel t.name, offset⟩
  else
    require (t.level.isSome = false) ⟨.takesNoLevel t.name, offset⟩

/-- A term passes the checker exactly when it is well formed. -/
theorem Term.check_eq_ok_iff {above : File} {offset : Nat} {t : Term} :
    t.check above offset = .ok () ↔ t.WellFormed above := by
  simp only [Term.check, Term.WellFormed, bind_eq_ok_iff, require_eq_ok_iff]
  by_cases h : Prelude.NeedsLevel t.name <;> simp [h, require_eq_ok_iff]

/-- Refuses the name `n` at `offset` when it is a name of the prelude, introduced by the items
`above`, or among the names `earlier` of its item. -/
def Name.checkNew (above : File) (earlier : List (List UInt8)) (offset : Nat) (n : Name) :
    Except Refusal Unit := do
  require (n.bytes ∉ Prelude.names) ⟨.definedByPrelude n, offset⟩
  require (n.bytes ∉ above.names ++ earlier) ⟨.alreadyDefined n, offset⟩

/-- A name passes the checker exactly when it is new. -/
theorem Name.checkNew_eq_ok_iff {above : File} {earlier : List (List UInt8)} {offset : Nat}
    {n : Name} :
    n.checkNew above earlier offset = .ok () ↔
      n.bytes ∉ Prelude.names ++ above.names ∧ n.bytes ∉ earlier := by
  simp only [Name.checkNew, bind_eq_ok_iff, require_eq_ok_iff, List.mem_append, not_or, and_assoc]

/-- Checks a constructor printed at `offset` of a declaration of the name `D`, below the items
`above` and after the names `earlier` of its declaration: its name, then its type.
The name starts 4 bytes after the start of the line, after `  | `, and the type 3 bytes after the
name, after ` : `, as `Constructor.print` lays them out. -/
def Constructor.check (above : File) (D : Name) (earlier : List (List UInt8)) (offset : Nat)
    (c : Constructor) : Except Refusal Unit := do
  c.name.checkNew above earlier (offset + 4)
  require (c.type = { name := D, level := none })
    ⟨.notTheDeclaredType c.type D, offset + 4 + c.name.bytes.length + 3⟩

/-- Checks the constructors `cs` printed from `offset` on, of a declaration of the name `D`, below
the items `above` and after the names `earlier` of its declaration, and returns the first
refusal. -/
def Constructor.checkAll (above : File) (D : Name) :
    List (List UInt8) → Nat → List Constructor → Except Refusal Unit
  | _, _, [] => .ok ()
  | earlier, offset, c :: cs => do
    c.check above D earlier offset
    Constructor.checkAll above D (earlier ++ [c.name.bytes]) (offset + c.print.length) cs

/-- Constructors pass the checker exactly when their names are new, distinct and not among the
names `earlier`, and their types are the declared name. -/
theorem Constructor.checkAll_eq_ok_iff {above : File} {D : Name} {earlier : List (List UInt8)}
    {offset : Nat} {cs : List Constructor} :
    Constructor.checkAll above D earlier offset cs = .ok () ↔
      (∀ c ∈ cs, c.name.bytes ∉ Prelude.names ++ above.names ∧ c.name.bytes ∉ earlier ∧
        c.type = { name := D, level := none }) ∧ (cs.map (·.name.bytes)).Nodup := by
  induction cs generalizing earlier offset with
  | nil => simp [Constructor.checkAll]
  | cons c cs ih =>
    simp only [Constructor.checkAll, Constructor.check, bind_eq_ok_iff, require_eq_ok_iff,
      Name.checkNew_eq_ok_iff, ih, List.forall_mem_cons, List.map_cons, List.nodup_cons,
      List.mem_append, List.mem_singleton, List.mem_map, not_or, not_exists, not_and]
    constructor
    · rintro ⟨⟨⟨hp, he⟩, ht⟩, hcs, hn⟩
      exact ⟨⟨⟨hp, he, ht⟩, fun c' hc' => ⟨(hcs c' hc').1, (hcs c' hc').2.1.1,
        (hcs c' hc').2.2⟩⟩, fun c' hc' h => (hcs c' hc').2.1.2 h, hn⟩
    · rintro ⟨⟨⟨hp, he, ht⟩, hcs⟩, hc, hn⟩
      exact ⟨⟨⟨hp, he⟩, ht⟩, fun c' hc' => ⟨(hcs c' hc').1, ⟨(hcs c' hc').2.1,
        fun h => hc c' hc' h⟩, (hcs c' hc').2.2⟩, hn⟩

instance {above : File} {t : Term} {A : Name} : Decidable (t.HasType above A) :=
  decidable_of_iff _ Term.hasType_iff.symm

/-- Checks an item printed at `offset`, below the items `above`, and returns the first refusal: its
name; its constructors, which a definition does not have; its type, its scope and level before its
place; its body, in the same order; then the constructors of a declaration.
The type starts 3 bytes after the name, after ` : `, the body 4 bytes after the type, after ` := `,
and the first constructor 1 byte after the body, after the line feed, as `Item.print` lays them
out. -/
def Item.check (above : File) (offset : Nat) (item : Item) : Except Refusal Unit := do
  let typeOffset := offset + item.name.bytes.length + 3
  let bodyOffset := typeOffset + item.type.print.length + 4
  item.name.checkNew above [] offset
  require (item.IsDeclaration ∨ item.constructors = [])
    ⟨.constructorsWithoutData item.body, bodyOffset⟩
  item.type.check above typeOffset
  if item.IsDeclaration then
    require (Prelude.universe? item.type).isSome ⟨.notASort item.type, typeOffset⟩
    item.body.check above bodyOffset
    Constructor.checkAll above item.name [item.name.bytes] (bodyOffset + item.body.print.length + 1)
      item.constructors
  else
    require (Prelude.universe? item.type = none) ⟨.notADataType item.type, typeOffset⟩
    require (item.type.name ≠ Prelude.data ∧ above.denotation? item.type.name = some .type)
      ⟨.notAType item.type, typeOffset⟩
    item.body.check above bodyOffset
    require (item.body.HasType above item.type.name)
      ⟨.notATermOfType item.body item.type, bodyOffset⟩

/-- The body of a declaration is well formed exactly when it has no level. -/
theorem Item.IsDeclaration.wellFormed_body_iff {above : File} {item : Item}
    (hd : item.IsDeclaration) : item.body.WellFormed above ↔ item.body.level = none := by
  have hl : ¬Prelude.NeedsLevel item.body.name := by rw [hd]; exact Prelude.not_needsLevel_data
  have hmem := List.mem_append_left above.names (Prelude.mem_names_iff.2 (.inr hd))
  simp only [Term.WellFormed, hmem, hl, true_and, iff_false, Bool.not_eq_true,
    Option.isSome_eq_false_iff, Option.isNone_iff_eq_none]

/-- A well-formed term that stands for no universe has no level. -/
theorem Term.WellFormed.level_eq_none {above : File} {t : Term} (h : t.WellFormed above)
    (hu : Prelude.universe? t = none) : t.level = none := by
  cases hl : t.level with
  | none => rfl
  | some l =>
    have := Prelude.isSome_universe?_iff.2 ⟨h.2.1 (by simp [hl]), by simp [hl]⟩
    simp [hu] at this

/-- An item passes the checker exactly when it is well formed. -/
theorem Item.check_eq_ok_iff {above : File} {offset : Nat} {item : Item} :
    item.check above offset = .ok () ↔ item.WellFormed above := by
  by_cases hd : item.IsDeclaration
  · simp only [Item.check, hd, ↓reduceIte, true_or, bind_eq_ok_iff, Name.checkNew_eq_ok_iff,
      Term.check_eq_ok_iff, Item.IsDeclaration.wellFormed_body_iff hd, require_eq_ok_iff,
      Constructor.checkAll_eq_ok_iff, Item.WellFormed, Item.names, List.forall_mem_cons,
      List.map_cons, List.nodup_cons, List.mem_map, List.not_mem_nil, not_false_eq_true, and_true,
      true_and, List.mem_singleton, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      List.map_map, Function.comp_def]
    constructor
    · rintro ⟨hn, hs, hu, hb, hcs, hnd⟩
      exact ⟨⟨hn, fun c hc => (hcs c hc).1⟩, ⟨fun ⟨c, hc, he⟩ => (hcs c hc).2.1 he, hnd⟩, hs,
        hb, hu, fun c hc => (hcs c hc).2.2⟩
    · rintro ⟨⟨hn, hcs⟩, ⟨hc, hnd⟩, hs, hb, hu, hct⟩
      exact ⟨hn, hs, hu, hb, fun c h => ⟨hcs c h, fun he => hc ⟨c, h, he⟩, hct c h⟩, hnd⟩
  · simp only [Item.check, hd, ↓reduceIte, false_or, bind_eq_ok_iff, Name.checkNew_eq_ok_iff,
      Term.check_eq_ok_iff, require_eq_ok_iff, Item.WellFormed, Item.names, List.not_mem_nil,
      not_false_eq_true, and_true]
    constructor
    · rintro ⟨hn, hc, ht, hu, ⟨hdt, hty⟩, hb, hbt⟩
      simpa [hc, ht, hb, hu, hdt, hbt, Term.IsType, ht.level_eq_none hu, hty] using hn
    · rintro ⟨hn, -, ht, hb, hc, hu, hdt, hty, hbt⟩
      exact ⟨hn _ List.mem_cons_self, hc, ht, hu, ⟨hdt, hty.2⟩, hb, hbt⟩

/-- Checks the items `file` from `offset` on, below the items `above`, and returns the first
refusal. -/
def File.checkFrom (above : File) (offset : Nat) : File → Except Refusal Unit
  | [] => .ok ()
  | item :: file => do
    item.check above offset
    File.checkFrom (above ++ [item]) (offset + item.print.length) file

/-- Checks a file: nothing when it is well formed, the first refusal otherwise. -/
def File.check (file : File) : Except Refusal Unit :=
  File.checkFrom [] 0 file

/-- The items `file`, below the items `above`, pass the checker exactly when each is well formed
below the items above it. -/
theorem File.checkFrom_eq_ok_iff {above : File} {offset : Nat} {file : File} :
    File.checkFrom above offset file = .ok () ↔
      ∀ i (hi : i < file.length), file[i].WellFormed (above ++ file.take i) := by
  induction file generalizing above offset with
  | nil => exact iff_of_true rfl nofun
  | cons item file ih =>
    rw [File.checkFrom, bind_eq_ok_iff, Item.check_eq_ok_iff, ih]
    constructor
    · rintro ⟨h₀, h⟩ (_ | i) hi
      · simpa using h₀
      · simpa using h i (by simpa using hi)
    · intro h
      refine ⟨?_, fun i hi => ?_⟩
      · have := h 0 (by simp)
        simp only [List.take_zero, List.append_nil, List.getElem_cons_zero] at this
        exact this
      · have := h (i + 1) (by simpa using hi)
        simp only [List.getElem_cons_succ] at this
        simpa using this

/-- The checker decides whether a file is well formed. -/
theorem File.check_eq_ok_iff {file : File} : file.check = .ok () ↔ file.WellFormed := by
  simp only [File.check, File.checkFrom_eq_ok_iff, List.nil_append, File.WellFormed]

end SicFront
