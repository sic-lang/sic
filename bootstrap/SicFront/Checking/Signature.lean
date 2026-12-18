module

public import SicFront.Translation

/-!
# Signature of a file

This module supports `SicFront/Checking.lean` with the structure of the signature of a file: the
entry of its last definition first, the entries of its definitions and of the prelude, and no
constant declaration.
-/

@[expose] public section

namespace SicFront

open Sic.Core Sic.Grading

/-- The signature of a file with a last definition is the entry of this definition, then the
signature of the definitions above it. -/
theorem File.signature_append {file : File} {os : List Grade} (d : Definition) (p : Grade)
    (hos : os.length = file.length) :
    (file ++ [d]).signature (os ++ [p]) = d.entry p :: file.signature os := by
  simp [File.signature, List.zip_append hos.symm]

/-- The entries of the signature of a file are those of the prelude and of its definitions. -/
theorem File.mem_signature {file : File} {os : List Grade} {e : Entry} :
    e ∈ file.signature os ↔ e ∈ Prelude.signature ∨ ∃ dp ∈ file.zip os, e = dp.1.entry dp.2 := by
  suffices ∀ (sig : Signature) (dps : List (Definition × Grade)),
      e ∈ dps.foldl (fun sig (d, p) => d.entry p :: sig) sig ↔
        e ∈ sig ∨ ∃ dp ∈ dps, e = dp.1.entry dp.2 from this _ _
  intro sig dps
  induction dps generalizing sig with
  | nil => simp
  | cons dp dps ih =>
    rw [List.foldl_cons, ih]
    simp only [List.mem_cons]
    constructor
    · rintro ((h | h) | ⟨dp', h, he⟩)
      · exact .inr ⟨dp, .inl rfl, h⟩
      · exact .inl h
      · exact .inr ⟨dp', .inr h, he⟩
    · rintro (h | ⟨dp', rfl | h, he⟩)
      · exact .inl (.inr h)
      · exact .inl (.inl he)
      · exact .inr ⟨dp', h, he⟩

/-- The signature of a file holds no constant declaration. -/
theorem File.not_mem_signature_constantDeclaration {file : File} {os : List Grade}
    (c : ConstantDeclaration) : .constantDeclaration c ∉ file.signature os := by
  rw [File.mem_signature]
  rintro (h | ⟨_, _, h⟩)
  · simp [Prelude.signature] at h
  · cases h

/-- The signature of a file holds the declaration of the prelude. -/
theorem File.mem_signature_bool {file : File} {os : List Grade} :
    .typeDeclaration Prelude.bool ∈ file.signature os :=
  File.mem_signature.2 (.inl (List.mem_singleton_self _))

end SicFront
