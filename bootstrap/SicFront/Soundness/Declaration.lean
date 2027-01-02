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

/-- The signature that an entry ends was well used before it. -/
theorem UsageSig.tail {e : Entry} {sig : Signature} : UsageSig (e :: sig) → UsageSig sig
  | .constantDefinition h _ => h
  | .constantDeclaration h => h
  | .data h _ _ => h
  | .codata h _ _ => h
  | .lifting h _ _ => h

/-- The signature that an entry ends was well owned before it. -/
theorem OwnershipSig.tail {e : Entry} {sig : Signature} : OwnershipSig (e :: sig) → OwnershipSig sig
  | .constantDefinition h _ => h
  | .constantDeclaration h => h
  | .data h _ => h
  | .codata h _ _ => h

/-- The data types of the type declaration of a declaration are its data type alone. -/
theorem Item.mem_dataTypes {d : Item}
    {T : DataType d.typeDeclaration.sorts d.typeDeclaration.grades d.typeDeclaration.levels
      d.typeDeclaration.scope} (h : T ∈ d.typeDeclaration.dataTypes) : T = d.dataType :=
  List.mem_singleton.1 h

/-- The names of the constructors of the data type of a declaration are those of its
constructors. -/
theorem Item.names_dataType (d : Item) :
    d.dataType.constructors.map (·.name) = d.constructors.map (·.name.toCore) := by
  simp [Item.dataType, Constructor.toCore, Function.comp_def]

/-- The constructors of the data type of a declaration use no variable. -/
theorem Item.usageConstructors (sig : Signature) (ι : Instance 0 0)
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
theorem Item.wellFormed_typeDeclaration_cons_iff {sig : Signature} {d : Item} :
    (WfSig (.typeDeclaration d.typeDeclaration :: sig) ∧
        UsageSig (.typeDeclaration d.typeDeclaration :: sig) ∧
        OwnershipSig (.typeDeclaration d.typeDeclaration :: sig)) ↔
      (WfSig sig ∧ UsageSig sig ∧ OwnershipSig sig) ∧
        (d.constructors.map (·.name.toCore)).Nodup ∧ ∀ e ∈ sig, d.name.toCore ∉ e.names := by
  constructor
  · rintro ⟨hw, hu, ho⟩
    refine ⟨⟨presuppositions.tail hw, UsageSig.tail hu, OwnershipSig.tail ho⟩, ?_, fun e he => ?_⟩
    · have := (hw.distinct.2.2.2).1 d.dataType (List.mem_singleton_self _)
      exact Item.names_dataType d ▸ this
    · exact hw.fresh e he _ (List.mem_singleton_self _)
  · rintro ⟨⟨hw, hu, ho⟩, hc, hf⟩
    refine ⟨.typeDeclaration
      (.data (Ts := [d.dataType]) rfl ⟨⟨Fin.elim0, Fin.elim0⟩, trivial⟩ (fun _ _ => .empty hw)
        (fun _ _ T hT c hc => by
          obtain rfl := Item.mem_dataTypes hT
          obtain ⟨c, -, rfl⟩ := List.mem_map.1 hc
          exact .nil (.empty hw))
        (fun _ _ T hT _ _ hx => by
          obtain rfl := Item.mem_dataTypes hT
          exact nomatch hx)
        (fun T hT => by
          obtain rfl := Item.mem_dataTypes hT
          exact (Item.names_dataType d).symm ▸ hc)
        (fun e he D hD => by
          obtain rfl := List.mem_singleton.1 hD
          exact hf e he)
        (fun T hT _ _ hi => by
          obtain rfl := Item.mem_dataTypes hT
          exact nomatch hi))
      (List.pairwise_singleton _ _) (fun _ _ h => nomatch List.mem_singleton.1 h),
      .data hu rfl fun _ _ T hT => by
        obtain rfl := Item.mem_dataTypes hT
        exact Item.usageConstructors _ _ d.constructors,
      .data ho rfl⟩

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

end SicFront
