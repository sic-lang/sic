module

public import Sic.Core.Ownership
public import Sic.Core.Typing
public import Sic.Core.Usage
public import SicFront.Translation
import Sic.Core.Canonicity
import Sic.Core.Typing.Presuppositions
import SicFront.Checking.Signature

/-!
# Typing of the terms

This module supports `SicFront/Checking.lean` with the typing, the usage and the ownership of the
terms in the signature of a file whose definitions have declared types: what a name denotes, the
instance of a declared type, a type of the universe `U_0`, and a constructor or a constant, a term
of a declared type; and the refutations by the canonicity of the closed terms: a term of a declared
type is no type, and is a term of no other declared type.
-/

@[expose] public section

namespace SicFront

open Sic.Core Sic.Grading

/-! ## Denotations -/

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

/-! ## Declarations -/

/-- The data type of a declaration in each signature that holds its type declaration. -/
theorem Item.hasDataType {sig : Signature} {d : Item}
    (h : .typeDeclaration d.typeDeclaration ∈ sig) :
    sig.HasDataType d.name.toCore d.typeDeclaration d.dataType :=
  ⟨h, List.mem_singleton_self _, rfl⟩

/-- The instance of a declaration has no level, sort nor grade arguments, as many as its
declaration has variables. -/
theorem Item.asMany (d : Item) : d.typeDeclaration.AsMany (k := 0) [] [] [] :=
  ⟨⟨rfl, rfl⟩, rfl⟩

/-- The sort of a declaration is `U_0`. -/
theorem Item.sort_eq (d : Item)
    (ι : Instance d.typeDeclaration.sorts d.typeDeclaration.grades) :
    d.typeDeclaration.sort ι = ⟨.type, .zero⟩ := by
  simp only [Item.typeDeclaration]
  cases h : Prelude.universe? d.type with
  | none => rfl
  | some κ => exact Prelude.universe?_eq_some h

/-- The sort of the instance of a declaration is `U_0`. -/
theorem Item.asMany_sort (d : Item) :
    (Item.asMany d).sort = ⟨.type, .zero⟩ := by
  show (d.typeDeclaration.sort _).substLevels _ = _
  rw [Item.sort_eq]
  rfl

/-- The instance of a declaration is a type of the universe `U_0`. -/
theorem Item.hasType_inst {sig : Signature} (hsig : WfSig sig) {d : Item}
    (h : .typeDeclaration d.typeDeclaration ∈ sig) :
    HasType sig (.empty : Context 0 []) (.inst d.name.toCore [] [] [] .nil)
      (.sort ⟨.type, .zero⟩) := by
  have := HasType.inst (ctx := (.empty : Context 0 []))
    ⟨h, .inl ⟨_, List.mem_singleton_self _, rfl⟩⟩
    (Item.asMany d) trivial (.nil (.empty hsig))
  rwa [Item.asMany_sort] at this

/-- A constructor of a declaration is a term of its instance. -/
theorem Item.hasType_ctor {sig : Signature} (hsig : WfSig sig) {d : Item}
    (h : .typeDeclaration d.typeDeclaration ∈ sig) {c : Constructor} (hc : c ∈ d.constructors) :
    HasType sig (.empty : Context 0 []) (.ctor d.name.toCore [] [] [] .nil c.name.toCore .nil)
      (.inst d.name.toCore [] [] [] .nil) :=
  .ctor (Item.hasDataType h) (List.mem_map_of_mem hc) (Item.asMany d) trivial
    (.nil (.empty hsig)) (ts := .nil) (.nil (.empty hsig))

/-! ## Canonicity -/

/-- A closed term of the instance of a declaration in the signature of a file computes to one of
its constructors, under the interpretation of the constant declarations of the signature, which
holds none. -/
private theorem File.computes_ctor {file : File} {os : List Grade}
    (hos : os.length = file.length) {d : Item}
    (hd : .typeDeclaration d.typeDeclaration ∈ file.signature os) {t : Sic.Core.Term 0 []}
    (ht : HasType (file.signature os) .empty t (.inst d.name.toCore [] [] [] .nil)) :
    ValidInterpretation (fun _ _ => .sort ⟨.type, .zero⟩) (file.signature os) ∧
      ∃ c ∈ d.constructors, ∃ (qs : List Quality) (ls : List (Sic.Core.Level 0)) (ps : List Grade)
        (Δ : Scope) (as : InstanceArgs 0 [] Δ) (ts : Terms 0 []),
        Computesι (file.signature os) (fun _ _ => .sort ⟨.type, .zero⟩) (t.atLevels Fin.elim0)
          (.ctor d.name.toCore qs ls ps as c.name.toCore ts) := by
  have hι : ValidInterpretation (fun _ _ => .sort ⟨.type, .zero⟩) (file.signature os) :=
    fun c h => absurd h (File.not_mem_signature_constantDeclaration hos c)
  obtain ⟨c, hc, h⟩ := ht.computes_ctor hι (Item.hasDataType hd) (η := Fin.elim0)
    (Whnf.inst ..).computes (Item.asMany d) (by rw [Item.asMany_sort])
  obtain ⟨c', hc', rfl⟩ := List.mem_map.1 (show _ ∈ d.constructors.map Constructor.toCore from hc)
  exact ⟨hι, c', hc', h⟩

/-- No closed term of the instance of a declaration is a type, in the signature of a file: by the
canonicity of the closed terms, it computes to a constructor, and a term of a sort to none. -/
theorem File.not_hasType_inst_sort {file : File} {os : List Grade} (hos : os.length = file.length)
    {d : Item} (hd : .typeDeclaration d.typeDeclaration ∈ file.signature os)
    {t : Sic.Core.Term 0 []} {κ : Universe 0}
    (ht : HasType (file.signature os) .empty t (.inst d.name.toCore [] [] [] .nil))
    (hκ : HasType (file.signature os) .empty t (.sort κ)) : False := by
  obtain ⟨hι, _, _, _, _, _, _, _, _, hc⟩ := File.computes_ctor hos hd ht
  exact hκ.not_computes_ctor hι (Whnf.sort _).computes hc

/-- A closed term of the instances of two declarations, in the signature of a file, is a term of
the same declared type: by the canonicity of the closed terms, it computes to a constructor of
each. -/
theorem File.name_eq_of_hasType {file : File} {os : List Grade} (hos : os.length = file.length)
    (hsig : WfSig (file.signature os)) {d d' : Item}
    (hd : .typeDeclaration d.typeDeclaration ∈ file.signature os)
    (hd' : .typeDeclaration d'.typeDeclaration ∈ file.signature os) {t : Sic.Core.Term 0 []}
    (ht : HasType (file.signature os) .empty t (.inst d.name.toCore [] [] [] .nil))
    (ht' : HasType (file.signature os) .empty t (.inst d'.name.toCore [] [] [] .nil)) :
    d.name = d'.name := by
  obtain ⟨-, _, _, _, _, _, _, _, _, hc⟩ := File.computes_ctor hos hd ht
  obtain ⟨-, _, _, _, _, _, _, _, _, hc'⟩ := File.computes_ctor hos hd' ht'
  have he := Computesι.det hsig.distinct hc hc'
  exact Name.toCore_injective (Sic.Core.Term.ctor.inj he).2.1

/-! ## Terms

The terms below items whose definitions have declared types, in the signature of these items. -/

/-- Each definition of the items has no constructor, and a type that stands for no universe and that
denotes a declared type below the items above it. -/
def File.DefinitionsTyped (pre : File) : Prop :=
  ∀ j (hj : j < pre.length), ¬pre[j].IsDeclaration →
    pre[j].constructors = [] ∧ Prelude.universe? pre[j].type = none ∧
      File.denotation? (pre.take j) pre[j].type.name = some .type

/-- The entry of a declaration of a file is in the signature of the file. -/
theorem File.typeDeclaration_mem_signature {pre : File} {os : List Grade}
    (hos : os.length = pre.length) {j : Nat} (hj : j < pre.length) (hd : pre[j].IsDeclaration) :
    .typeDeclaration pre[j].typeDeclaration ∈ pre.signature os := by
  have he := File.entry_mem_signature hos hj
  rwa [Item.entry, ite_eq_left hd] at he

/-- The entry of a definition of a file is in the signature of the file. -/
theorem File.constantDefinition_mem_signature {pre : File} {os : List Grade}
    (hos : os.length = pre.length) {j : Nat} (hj : j < pre.length) (hd : ¬pre[j].IsDeclaration) :
    .constantDefinition (pre[j].constantDefinition (pre.take j) (os[j]'(hos ▸ hj))) ∈
      pre.signature os := by
  have he := File.entry_mem_signature hos hj
  rwa [Item.entry, ite_eq_right hd] at he

/-- The declaration of a name that denotes a declared type below the items of a file is in the
signature of the file. -/
theorem File.declaration_of_denotation?_eq_type {pre : File} {os : List Grade}
    (hos : os.length = pre.length) {n : Name} (h : pre.denotation? n = some .type) :
    ∃ d : Item, .typeDeclaration d.typeDeclaration ∈ pre.signature os ∧ d.name = n := by
  obtain ⟨j, hj, h⟩ := File.exists_of_denotation?_eq_some h
  obtain ⟨hd, rfl⟩ := Item.denotation?_eq_type h
  exact ⟨_, File.typeDeclaration_mem_signature hos hj hd, rfl⟩

/-- A term that stands for no universe and whose name denotes a declared type stands for the
instance of its declaration, a type of the universe `U_0`. -/
theorem Term.hasType_toCore_type {pre : File} {os : List Grade} (hos : os.length = pre.length)
    (hsig : WfSig (pre.signature os)) {t : Term} (hu : Prelude.universe? t = none)
    (h : pre.denotation? t.name = some .type) :
    ∃ d : Item, .typeDeclaration d.typeDeclaration ∈ pre.signature os ∧ d.name = t.name ∧
      t.toCore pre = .inst d.name.toCore [] [] [] .nil ∧
      HasType (pre.signature os) (.empty : Context 0 []) (t.toCore pre) (.sort ⟨.type, .zero⟩) :=
    by
  obtain ⟨d, hd, hn⟩ := File.declaration_of_denotation?_eq_type hos h
  have he : t.toCore pre = .inst d.name.toCore [] [] [] .nil := by
    simp [Term.toCore, hu, h, hn]
  exact ⟨d, hd, hn, he, he ▸ Item.hasType_inst hsig hd⟩

/-- A term that stands for no universe and whose name denotes a constructor of `D` or a
constant of the type `D` stands for a term of the instance of the declaration of `D`. -/
theorem Term.hasType_toCore_term {pre : File} {os : List Grade} (hos : os.length = pre.length)
    (hsig : WfSig (pre.signature os)) (htyped : pre.DefinitionsTyped) {t : Term} {D : Name}
    (hu : Prelude.universe? t = none)
    (h : pre.denotation? t.name = some (.ctor D) ∨ pre.denotation? t.name = some (.const D)) :
    ∃ d : Item, .typeDeclaration d.typeDeclaration ∈ pre.signature os ∧ d.name = D ∧
      HasType (pre.signature os) (.empty : Context 0 []) (t.toCore pre)
        (.inst d.name.toCore [] [] [] .nil) := by
  rcases h with h | h
  · obtain ⟨j, hj, hc⟩ := File.exists_of_denotation?_eq_some h
    obtain ⟨hd, rfl, c, hc, hcn⟩ := Item.denotation?_eq_ctor hc
    have he := File.typeDeclaration_mem_signature hos hj hd
    refine ⟨_, he, rfl, ?_⟩
    have ht := Item.hasType_ctor hsig he hc
    simp only [Term.toCore, hu, h]
    rw [← hcn]
    exact ht
  · obtain ⟨j, hj, hc⟩ := File.exists_of_denotation?_eq_some h
    obtain ⟨hd', hn, rfl⟩ := Item.denotation?_eq_const hc
    obtain ⟨-, hu', hty⟩ := htyped j hj hd'
    have hty' : pre.denotation? pre[j].type.name = some .type := by
      have := File.denotation?_append (pre.drop j) (by rw [hty]; rfl)
      rwa [List.take_append_drop, hty] at this
    obtain ⟨d, hdmem, hdn⟩ := File.declaration_of_denotation?_eq_type hos hty'
    have he := File.constantDefinition_mem_signature hos hj hd'
    have htype : pre[j].type.toCore (pre.take j) = .inst d.name.toCore [] [] [] .nil := by
      simp [Term.toCore, hu', hty, hdn]
    refine ⟨d, hdmem, hdn, ?_⟩
    have := HasType.const (ctx := (.empty : Context 0 [])) (.empty hsig)
      (.constantDefinition he) (qs := []) (ps := []) ⟨rfl, rfl⟩
      (ls := ([] : List (Sic.Core.Level 0))) rfl
    simp only [Item.constantDefinition, htype, hn] at this
    simp only [Term.toCore, hu, h]
    exact this

/-- A term that stands for no universe and whose name denotes a constructor or a constant
stands for a constructor of a declaration of the items, or for the constant of a definition of the
items. -/
theorem Term.toCore_of_term {pre : File} {t : Term} {D : Name} (hu : Prelude.universe? t = none)
    (h : pre.denotation? t.name = some (.ctor D) ∨ pre.denotation? t.name = some (.const D)) :
    ∃ j, ∃ hj : j < pre.length,
      (pre[j].IsDeclaration ∧ ∃ c ∈ pre[j].constructors,
        t.toCore pre = .ctor pre[j].name.toCore [] [] [] .nil c.name.toCore .nil) ∨
      ¬pre[j].IsDeclaration ∧ t.toCore pre = .const pre[j].name.toCore [] [] [] := by
  rcases h with h | h
  · obtain ⟨j, hj, hc⟩ := File.exists_of_denotation?_eq_some h
    obtain ⟨hd, rfl, c, hc, hcn⟩ := Item.denotation?_eq_ctor hc
    refine ⟨j, hj, .inl ⟨hd, c, hc, ?_⟩⟩
    simp [Term.toCore, hu, h, hcn]
  · obtain ⟨j, hj, hc⟩ := File.exists_of_denotation?_eq_some h
    obtain ⟨hd, hn, -⟩ := Item.denotation?_eq_const hc
    refine ⟨j, hj, .inr ⟨hd, ?_⟩⟩
    simp [Term.toCore, hu, h, hn]

/-- A term that stands for no universe and whose name denotes a constructor or a constant
uses no variable, in the mode `11ᵐ`. -/
theorem Term.usage_toCore {pre : File} {os : List Grade} (hos : os.length = pre.length) {t : Term}
    {D : Name} (hu : Prelude.universe? t = none)
    (h : pre.denotation? t.name = some (.ctor D) ∨ pre.denotation? t.name = some (.const D)) :
    Usage (pre.signature os) 𝟘ᶜ .oneOne (t.toCore pre) := by
  obtain ⟨j, hj, ⟨hd, c, hc, he⟩ | ⟨hd, he⟩⟩ := Term.toCore_of_term hu h <;> rw [he]
  · exact .ctor (Item.hasDataType (File.typeDeclaration_mem_signature hos hj hd))
      (List.mem_map_of_mem hc) (Item.asMany _).toAsMany (ts := .nil) .nil
  · exact .const (.constantDefinition (File.constantDefinition_mem_signature hos hj hd))
      (show Mode.oneOne ·ᵐ .oneOne = .oneOne by decide)

/-- A term that stands for no universe and whose name denotes a constructor or a constant has
the least ownership, `ωωᵖ`, which states nothing. -/
theorem Term.ownership_toCore {pre : File} {os : List Grade} (hos : os.length = pre.length)
    {t : Term} {D : Name} (hu : Prelude.universe? t = none)
    (h : pre.denotation? t.name = some (.ctor D) ∨ pre.denotation? t.name = some (.const D)) :
    Ownership (pre.signature os) (fun x : Var [] .var => nomatch x) .oneOne
      .unrestrictedUnrestricted (t.toCore pre) := by
  have hle : ∀ p : Grade, .unrestrictedUnrestricted ≤ p := by decide
  obtain ⟨j, hj, ⟨hd, c, hc, he⟩ | ⟨hd, he⟩⟩ := Term.toCore_of_term hu h <;> rw [he]
  · exact .sub (.ctor (Item.hasDataType (File.typeDeclaration_mem_signature hos hj hd))
      (List.mem_map_of_mem hc) (Item.asMany _).toAsMany (ts := .nil) .nil) (hle _)
  · exact .sub (.const (.constantDefinition (File.constantDefinition_mem_signature hos hj hd)))
      (hle _)

end SicFront
