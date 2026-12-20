module

public import Sic.Core.Ownership
public import Sic.Core.Typing
public import Sic.Core.Usage
public import SicFront.Translation
import Sic.Core.Typing.Presuppositions

/-!
# Declarations in a signature

This module supports `SicFront/Checking.lean` with the rules of the core on the type declaration of
a declaration: a signature with it is well formed, well used and well owned exactly when the
signature is, its constructors have distinct names, and its name is fresh.
-/

@[expose] public section

namespace SicFront

open Sic.Core Sic.Grading

/-- The signature that a type declaration ends was well used before it. -/
theorem UsageSig.tail {e : Entry} {sig : Signature} : UsageSig (e :: sig) → UsageSig sig
  | .constantDefinition h _ => h
  | .constantDeclaration h => h
  | .data h _ _ => h
  | .codata h _ _ => h
  | .lifting h _ _ => h

/-- The signature that a type declaration ends was well owned before it. -/
theorem OwnershipSig.tail {e : Entry} {sig : Signature} : OwnershipSig (e :: sig) → OwnershipSig sig
  | .constantDefinition h _ => h
  | .constantDeclaration h => h
  | .data h _ => h
  | .codata h _ _ => h

/-- The data types of the type declaration of a declaration are its data type alone. -/
theorem Declaration.mem_dataTypes {d : Declaration}
    {T : DataType d.typeDeclaration.sorts d.typeDeclaration.grades d.typeDeclaration.levels
      d.typeDeclaration.scope} (h : T ∈ d.typeDeclaration.dataTypes) : T = d.dataType :=
  List.mem_singleton.1 h

/-- The names of the constructors of the data type of a declaration are those of its
constructors. -/
theorem Declaration.names_dataType (d : Declaration) :
    d.dataType.constructors.map (·.name) = d.constructors.map (·.name.toCore) := by
  simp [Declaration.dataType, Constructor.toCore, Function.comp_def]

/-- The constructors of the data type of a declaration use no variable. -/
theorem Declaration.usageConstructors (sig : Signature) (ι : Instance 0 0)
    (cs : List Constructor) :
    ∃ γ, UsageConstructors sig (k := 0) (Δ := []) ι γ .oneOne (cs.map Constructor.toCore) := by
  induction cs with
  | nil => exact ⟨_, .nil⟩
  | cons c cs ih =>
    obtain ⟨_, h⟩ := ih
    exact ⟨_, .cons .nil h⟩

/-- The signature with the type declaration of a declaration is well formed, well used and well
owned exactly when the signature is, the constructors of the declaration have distinct names, and
its name is fresh. -/
theorem Declaration.wellFormed_cons_iff {sig : Signature} {d : Declaration} :
    (WfSig (.typeDeclaration d.typeDeclaration :: sig) ∧
        UsageSig (.typeDeclaration d.typeDeclaration :: sig) ∧
        OwnershipSig (.typeDeclaration d.typeDeclaration :: sig)) ↔
      (WfSig sig ∧ UsageSig sig ∧ OwnershipSig sig) ∧
        (d.constructors.map (·.name.toCore)).Nodup ∧ ∀ e ∈ sig, d.name.toCore ∉ e.names := by
  constructor
  · rintro ⟨hw, hu, ho⟩
    refine ⟨⟨presuppositions.tail hw, UsageSig.tail hu, OwnershipSig.tail ho⟩, ?_, fun e he => ?_⟩
    · have := (hw.distinct.2.2.2).1 d.dataType (List.mem_singleton_self _)
      exact Declaration.names_dataType d ▸ this
    · exact hw.fresh e he _ (List.mem_singleton_self _)
  · rintro ⟨⟨hw, hu, ho⟩, hc, hf⟩
    refine ⟨.typeDeclaration
      (.data (Ts := [d.dataType]) rfl ⟨⟨Fin.elim0, Fin.elim0⟩, trivial⟩ (fun _ _ => .empty hw)
        (fun _ _ T hT c hc => by
          obtain rfl := Declaration.mem_dataTypes hT
          obtain ⟨c, -, rfl⟩ := List.mem_map.1 hc
          exact .nil (.empty hw))
        (fun _ _ T hT _ _ hx => by
          obtain rfl := Declaration.mem_dataTypes hT
          exact nomatch hx)
        (fun T hT => by
          obtain rfl := Declaration.mem_dataTypes hT
          exact (Declaration.names_dataType d).symm ▸ hc)
        (fun e he D hD => by
          obtain rfl := List.mem_singleton.1 hD
          exact hf e he)
        (fun T hT _ _ hi => by
          obtain rfl := Declaration.mem_dataTypes hT
          exact nomatch hi))
      (List.pairwise_singleton _ _) (fun _ _ h => nomatch List.mem_singleton.1 h),
      .data hu rfl fun _ _ T hT => by
        obtain rfl := Declaration.mem_dataTypes hT
        exact Declaration.usageConstructors _ _ d.constructors,
      .data ho rfl⟩

end SicFront
