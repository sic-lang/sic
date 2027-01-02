module

public import Sic.Core.Ownership
public import Sic.Core.Typing
public import Sic.Core.Usage
public import SicFront.Translation
import SicFront.Soundness.Declaration
import SicFront.Soundness.Signature

/-!
# Terms in a signature

This module supports `SicFront/Checking.lean` with the typing, the usage and the ownership of the
terms in the signature of a file whose definitions have declared types: what a name denotes, the
instance of a declared type, a type of the universe `U_0`, and a constructor or a constant, a term
of a declared type.
-/

@[expose] public section

namespace SicFront

open Sic.Core Sic.Grading

/-! ## Terms

The terms below items whose definitions have declared types, in the signature of these items. -/

/-- Each definition of the items has no constructor, and a type that stands for no universe and that
denotes a declared type below the items above it. -/
def File.DefinitionsTyped (pre : File) : Prop :=
  ∀ j (hj : j < pre.length), ¬pre[j].IsDeclaration →
    pre[j].constructors = [] ∧ Prelude.universe? pre[j].type = none ∧
      File.denotation? (pre.take j) pre[j].type.name = some .type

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
