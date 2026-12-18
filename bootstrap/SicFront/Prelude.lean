module

public import Sic.Core.Ownership
public import Sic.Core.Typing
public import Sic.Core.Usage

/-!
# Prelude of the front

This module defines the temporary prelude of the front: the names `Bool`, `false` and `true`, which
every file may use without defining them, and the type declaration of the core that they stand for,
a data type `Bool` of the universe `U_0` with the constructors `false` then `true`, without fields.
The prelude is a signature of the core, well formed, well used and well owned.

The other modules of the front name the prelude only through `Prelude.names` and
`Prelude.signature`, except the translation into the core, which resolves the three names, and
the checking, which types them.
-/

@[expose] public section

namespace SicFront

open Sic.Core

/-! ## Names -/

/-- The names that the prelude defines, `Bool`, `false` and `true`, by their bytes in UTF-8. -/
def Prelude.names : List (List UInt8) :=
  ["Bool", "false", "true"].map fun s => s.toByteArray.data.toList

/-- The names of the prelude are distinct. -/
theorem Prelude.names_nodup : Prelude.names.Nodup := by decide

/-! ## Declaration of the Core -/

/-- `false : ε`, a constructor of `Bool`. -/
def Prelude.falseCtor : Constructor 0 0 0 [] :=
  { name := "false", params := fun _ => [], fields := fun _ => .nil }

/-- `true : ε`, a constructor of `Bool`. -/
def Prelude.trueCtor : Constructor 0 0 0 [] :=
  { name := "true", params := fun _ => [], fields := fun _ => .nil }

/-- `Bool ⊕ ∅ ≔ false : ε | true : ε`, strictly positive in no parameter. -/
def Prelude.boolType : DataType 0 0 0 [] :=
  { name := "Bool", positive := fun _ => false,
    constructors := [Prelude.falseCtor, Prelude.trueCtor] }

/-- `data.{;;|⊤} ε : U_0 where Bool ⊕ ∅ ≔ false : ε | true : ε`. -/
def Prelude.bool : TypeDeclaration where
  sorts := 0
  levels := 0
  grades := 0
  constraint _ := True
  uniformScope := []
  varying := 0
  params _ := .empty
  sort _ := ⟨.type, .zero⟩
  body := .data [Prelude.boolType]

/-- The instance `Bool` of the declaration of the prelude, which the name `Bool` stands for. -/
def Prelude.boolInst : Term 0 [] := .inst "Bool" [] [] [] .nil

/-- The signature of the prelude. -/
def Prelude.signature : Signature := [.typeDeclaration Prelude.bool]

/-! ## Validation

The signature of the prelude is well formed, well used and well owned. -/

/-- The prelude is well formed. -/
theorem Prelude.wfSig : WfSig Prelude.signature :=
  .typeDeclaration
    (.data (Ts := _) rfl ⟨⟨Fin.elim0, Fin.elim0⟩, trivial⟩ (fun _ _ => .empty .empty)
      (fun _ _ T hT c hc => by
        simp only [TypeDeclaration.dataTypes, Prelude.bool] at hT
        obtain _ | ⟨_, ⟨⟩⟩ := hT
        obtain _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ := hc <;> exact .nil (.empty .empty))
      (fun _ _ T hT _ _ hx => by
        simp only [TypeDeclaration.dataTypes, Prelude.bool] at hT
        obtain _ | ⟨_, ⟨⟩⟩ := hT
        exact nomatch hx)
      (fun T hT => by
        simp only [TypeDeclaration.dataTypes, Prelude.bool] at hT
        obtain _ | ⟨_, ⟨⟩⟩ := hT
        decide)
      nofun (fun _ _ _ hi _ => hi))
    (by decide) fun _ _ h => nomatch List.mem_singleton.1 h

/-- The prelude is well used. -/
theorem Prelude.usageSig : UsageSig Prelude.signature :=
  .data .empty rfl fun _ _ T hT => by
    simp only [TypeDeclaration.dataTypes, Prelude.bool] at hT
    obtain _ | ⟨_, ⟨⟩⟩ := hT
    exact ⟨_, .cons .nil (.cons .nil .nil)⟩

/-- The prelude is well owned. -/
theorem Prelude.ownershipSig : OwnershipSig Prelude.signature :=
  .data .empty rfl

end SicFront
