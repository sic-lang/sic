module

public import Sic.Core.Ownership
public import Sic.Core.Typing
public import Sic.Core.Usage
public import SicFront.Translation
public import SicFront.Typing
import SicFront.Soundness.Declaration
import SicFront.Soundness.Signature

/-!
# Terms in a signature

This module supports `SicFront/Soundness.lean` with the terms that the surface types, in the
signature of the items below which it types them: a type stands for a type of the universe `U_0`,
and a term of a declared type for a term of the instance of this type, which uses no variable and
has the ownership `ωωᵖ`.
-/

@[expose] public section

namespace SicFront

open Sic.Core Sic.Grading

/-! ## Types -/

/-- The name of a declared type stands for the instance of this type. -/
theorem Term.IsType.toCore_eq {above : File} {t : Term} (h : t.IsType above) :
    t.toCore above = .inst t.name.toCore [] [] [] .nil := by
  simp [Term.toCore, Prelude.universe?_eq_none h.1, h.2]

/-- The name of a declared type stands for a type of the universe `U_0`. -/
theorem Term.IsType.hasType_toCore {pre : File} {os : List Grade} (hos : os.length = pre.length)
    (hsig : WfSig (pre.signature os)) {t : Term} (h : t.IsType pre) :
    Sic.Core.HasType (pre.signature os) (.empty : Context 0 []) (t.toCore pre)
      (.sort ⟨.type, .zero⟩) := by
  obtain ⟨j, hj, hd⟩ := File.exists_of_denotation?_eq_some h.2
  obtain ⟨hd, hn⟩ := Item.denotation?_eq_type hd
  rw [h.toCore_eq, ← hn]
  exact Item.hasType_inst hsig (File.typeDeclaration_mem_signature hos hj hd)

/-! ## Terms of a Declared Type -/

/-- A term of a declared type stands for a constructor of a declaration of this type, or for the
constant of a definition of this type. -/
theorem Term.HasType.exists_toCore_eq {pre : File} {t : Term} {A : Name} (h : t.HasType pre A) :
    ∃ j, ∃ hj : j < pre.length,
      (pre[j].IsDeclaration ∧ pre[j].name = A ∧ ∃ c ∈ pre[j].constructors,
        t.toCore pre = .ctor pre[j].name.toCore [] [] [] .nil c.name.toCore .nil) ∨
      ¬pre[j].IsDeclaration ∧ pre[j].type.name = A ∧
        t.toCore pre = .const pre[j].name.toCore [] [] [] := by
  cases h with
  | ctor h =>
    obtain ⟨j, hj, hn⟩ := File.exists_of_denotation?_eq_some h
    obtain ⟨hd, hD, c, hc, rfl⟩ := Item.denotation?_eq_ctor hn
    refine ⟨j, hj, .inl ⟨hd, hD, c, hc, ?_⟩⟩
    simp [Term.toCore, Prelude.universe?_eq_none, h, hD]
  | const h =>
    obtain ⟨j, hj, hn⟩ := File.exists_of_denotation?_eq_some h
    obtain ⟨hd, rfl, hA⟩ := Item.denotation?_eq_const hn
    refine ⟨j, hj, .inr ⟨hd, hA, ?_⟩⟩
    simp [Term.toCore, Prelude.universe?_eq_none, h]

/-- A term of a declared type, below the items of a well-formed file, stands for a term of the
instance of this type. -/
theorem Term.HasType.hasType_toCore {pre : File} {os : List Grade} (hos : os.length = pre.length)
    (hsig : WfSig (pre.signature os)) (hpre : pre.WellFormed) {t : Term} {A : Name}
    (h : t.HasType pre A) :
    Sic.Core.HasType (pre.signature os) (.empty : Context 0 []) (t.toCore pre)
      (.inst A.toCore [] [] [] .nil) := by
  obtain ⟨j, hj, ⟨hd, rfl, c, hc, he⟩ | ⟨hd, rfl, he⟩⟩ := h.exists_toCore_eq <;> rw [he]
  · exact Item.hasType_ctor hsig (File.typeDeclaration_mem_signature hos hj hd) hc
  · have hA := ((hpre j hj).of_definition hd).2.1
    have := Sic.Core.HasType.const (ctx := (.empty : Context 0 [])) (.empty hsig)
      (.constantDefinition (File.constantDefinition_mem_signature hos hj hd)) (qs := []) (ps := [])
      ⟨rfl, rfl⟩ (ls := ([] : List (Sic.Core.Level 0))) rfl
    simp only [Item.constantDefinition, hA.toCore_eq] at this
    exact this

/-- A term of a declared type stands for a term that uses no variable, in the mode `11ᵐ`. -/
theorem Term.HasType.usage_toCore {pre : File} {os : List Grade} (hos : os.length = pre.length)
    {t : Term} {A : Name} (h : t.HasType pre A) :
    Usage (pre.signature os) 𝟘ᶜ .oneOne (t.toCore pre) := by
  obtain ⟨j, hj, ⟨hd, -, c, hc, he⟩ | ⟨hd, -, he⟩⟩ := h.exists_toCore_eq <;> rw [he]
  · exact .ctor (Item.hasDataType (File.typeDeclaration_mem_signature hos hj hd))
      (List.mem_map_of_mem hc) (Item.asMany _).toAsMany (ts := .nil) .nil
  · exact .const (.constantDefinition (File.constantDefinition_mem_signature hos hj hd))
      (show Mode.oneOne ·ᵐ .oneOne = .oneOne by decide)

/-- A term of a declared type stands for a term of the least ownership, `ωωᵖ`, which states
nothing. -/
theorem Term.HasType.ownership_toCore {pre : File} {os : List Grade}
    (hos : os.length = pre.length) {t : Term} {A : Name} (h : t.HasType pre A) :
    Ownership (pre.signature os) (fun x : Var [] .var => nomatch x) .oneOne
      .unrestrictedUnrestricted (t.toCore pre) := by
  have hle : ∀ p : Grade, .unrestrictedUnrestricted ≤ p := by decide
  obtain ⟨j, hj, ⟨hd, -, c, hc, he⟩ | ⟨hd, -, he⟩⟩ := h.exists_toCore_eq <;> rw [he]
  · exact .sub (.ctor (Item.hasDataType (File.typeDeclaration_mem_signature hos hj hd))
      (List.mem_map_of_mem hc) (Item.asMany _).toAsMany (ts := .nil) .nil) (hle _)
  · exact .sub (.const (.constantDefinition (File.constantDefinition_mem_signature hos hj hd)))
      (hle _)

end SicFront
