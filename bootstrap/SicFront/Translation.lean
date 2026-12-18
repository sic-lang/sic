module

public import SicFront.Prelude
public import SicFront.Syntax

/-!
# Translation into the core

This module translates a file into a signature of the core: each name into the term of the core
that it stands for, each definition into a constant definition, and the file into its definitions,
the last first, after the prelude.
It also states when a file is well scoped: each definition defines a new name, and names in its type
and its body only names defined before it.

A constant definition of the core has a mode and an ownership, which the surface does not write:
the translation gives each definition the mode `11ᵐ` of the terms that run, and takes the ownership
as a parameter, so that a statement on a file can quantify over the ownerships of its definitions
rather than depend on a particular choice of them.
The translation is total: a name that is not in scope stands for a constant that the signature does
not hold.
-/

@[expose] public section

namespace SicFront

open Sic.Core Sic.Grading

/-! ## Names

A name of the surface stands for the name of the core of the same characters, and resolves to the
type `Bool` of the prelude, to one of its constructors, or to the constant of its name. -/

/-- The name of the core of a name: the string of its characters. -/
def Name.toCore (n : Name) : Sic.Core.Name :=
  .base n.toString

/-- The term of the core that a name stands for: the instance `Bool`, a constructor of `Bool`, or
the constant of its name. -/
def Name.resolve (n : Name) : Term 0 [] :=
  match n.toString with
  | "Bool" => .inst "Bool" [] [] [] .nil
  | "true" => .ctor "Bool" [] [] [] .nil "true" .nil
  | "false" => .ctor "Bool" [] [] [] .nil "false" .nil
  | _ => .const n.toCore [] [] []

/-- Distinct names stand for distinct names of the core. -/
theorem Name.toCore_injective : Function.Injective Name.toCore := by
  intro n m h
  have hb := Name.bytes_of_toString_eq (Sic.Core.Name.base.inj h)
  rw [Name.toByteArray_toString] at hb
  cases n
  cases m
  simp only [Name.mk.injEq]
  exact hb

/-- The names of the prelude are those that its declaration introduces, its type and its
constructors. -/
theorem Prelude.mem_names_iff {n : Name} :
    n.bytes ∈ Prelude.names ↔
      n.toCore ∈ Prelude.boolType.name :: Prelude.boolType.constructors.map (·.name) := by
  constructor
  · intro h
    obtain ⟨s, hs, he⟩ := List.mem_map.1 h
    simp only [Name.toCore, Name.toString, ← he]
    obtain _ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩ := hs <;> decide
  · intro h
    have hs : ∃ s ∈ ["Bool", "false", "true"], n.toString = s := by
      simp only [Prelude.boolType, Prelude.falseCtor, Prelude.trueCtor, List.map, List.mem_cons,
        List.not_mem_nil, or_false, Name.toCore, Sic.Core.Name.base.injEq] at h
      simpa using h
    obtain ⟨s, hs, he⟩ := hs
    rw [Name.bytes_of_toString_eq he]
    exact List.mem_map_of_mem hs

/-- A name that the prelude does not define resolves to the constant of its name. -/
theorem Name.resolve_of_not_mem {n : Name} (h : n.bytes ∉ Prelude.names) :
    n.resolve = .const n.toCore [] [] [] := by
  have hne (s : String) (hs : s ∈ ["Bool", "false", "true"]) : n.toString ≠ s := fun he =>
    h (by rw [Name.bytes_of_toString_eq he]; exact List.mem_map_of_mem hs)
  unfold Name.resolve
  split
  · exact absurd ‹_› (hne _ (.head _))
  · exact absurd ‹_› (hne _ (.tail _ (.tail _ (.head _))))
  · exact absurd ‹_› (hne _ (.tail _ (.head _)))
  · rfl

/-! ## Definitions and Files

A definition is a constant definition of the core, of the mode `11ᵐ` and of the sort `U_0` of
`Bool`, and a file is the signature of its definitions, the last first, after the prelude. -/

/-- `x : A : U_0 ▶ 11ᵐ ◀ p ≔ t`: the constant definition of the core of a definition, at the
ownership `p`. -/
def Definition.constantDefinition (d : Definition) (p : Grade) : ConstantDefinition :=
  { name := d.name.toCore, sorts := 0, levels := 0, grades := 0, mode := .oneOne, ownership := p,
    type := fun _ => d.type.resolve, sort := fun _ => ⟨.type, .zero⟩,
    body := fun _ => d.body.resolve }

/-- The entry of the core of a definition, at the ownership `p`: its constant definition. -/
def Definition.entry (d : Definition) (p : Grade) : Entry :=
  .constantDefinition (d.constantDefinition p)

/-- The entry of a definition introduces its name, and no other. -/
theorem Definition.entry_names (d : Definition) (p : Grade) :
    (d.entry p).names = [d.name.toCore] := rfl

/-- The signature of a file whose definitions have the ownerships `os`, in order: its definitions,
the last first, after the prelude. -/
def File.signature (file : File) (os : List Grade) : Signature :=
  (file.zip os).foldl (fun sig (d, p) => d.entry p :: sig) Prelude.signature

/-- The definition defines a name that neither the prelude nor a definition above, whose names
are `above`, defines, and names in its type and its body only names of the prelude or of the
definitions above. -/
def Definition.WellScoped (above : List (List UInt8)) (d : Definition) : Prop :=
  d.name.bytes ∉ Prelude.names ++ above ∧ d.type.bytes ∈ Prelude.names ++ above ∧
    d.body.bytes ∈ Prelude.names ++ above

/-- Each definition defines a name that neither the prelude nor a definition above it defines, and
names in its type and its body only names of the prelude or of the definitions above it. -/
def File.WellScoped (file : File) : Prop :=
  ∀ i (h : i < file.length), file[i].WellScoped ((file.take i).map (·.name.bytes))

end SicFront
