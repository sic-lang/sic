module

public import Sic.Core.SameRun.Shapes
import Sic.Core.SameRun.Correspondence
import Sic.Core.Syntax.Signature

/-!
# Correspondence of the Annotations of the Recursors

This module proves that the two erasures of a recursor give its branches recursive results that
correspond, and read the same multiplicities of the fields and the same requirement of the
recursion.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading Sic.Math

/-- The skeleton and the only case are those of a type of the block whose types are named `names`,
at the instance of the qualities `qs` and of the grades `ps`, in the signature `sig`. -/
def BlockType (sig : Signature) (names : List Name) (qs : List Quality) (ps : List Grade)
    (Z : Skeletal.Skeleton) (ı : Option Nat) : Prop :=
  ∃ D, D ∈ names ∧ Z = Skeletal.Signature.skeleton sig D qs ps ∧ ı = sig.onlyCase D

theorem BlockType.sameType {sig : Signature} {names : List Name} {qs : List Quality}
    {ps : List Grade} {Z : Skeletal.Skeleton} {ı : Option Nat} :
    BlockType sig names qs ps Z ı → SameType sig Z ı
  | ⟨D, _, hZ, hı⟩ => ⟨D, qs, ps, hZ, hı⟩

/-! ## Recursive Results -/

theorem Signature.blockShapes_corresponds (sig : Signature) (names : List Name)
    (qs : List Quality) (ps : List Grade) (χ : Grade) :
    Shape.BlockCorresponds (BlockType sig names qs ps)
      (Skeletal.Signature.blockShapes sig names qs ps χ) (sig.blockShapes names qs ps χ) :=
  fun D => by
    simp only [Skeletal.Signature.blockShapes, Signature.blockShapes]
    split
    · exact .some ⟨.recursor ⟨D, ‹_›, rfl, rfl⟩, rfl, rfl⟩
    · exact .none

theorem Shape.Motive.nested_corresponds {P : Skeletal.Skeleton → Option Nat → Prop}
    {μ : Option Skeletal.Shape.Motive} {μ' : Option Shape.Motive}
    (h : Option.Rel (Shape.Motive.Corresponds P) μ μ') :
    Option.Rel (Shape.Corresponds P) (Skeletal.Shape.Motive.nested μ) (Shape.Motive.nested μ') := by
  cases h with
  | none => exact .none
  | @some μ μ' h =>
    obtain ⟨Υ, π, χ⟩ := μ
    obtain ⟨Υ', π', χ'⟩ := μ'
    obtain ⟨h, -, -⟩ := h
    cases h with
    | recursor _ | self => exact .none
    | lifting h => exact .some h

theorem Telescope.nestedShapes_corresponds {P : Skeletal.Skeleton → Option Nat → Prop} {k : Nat}
    {v : Lifting.Variables} {l : Skeletal.Shape.Lookup} {l' : Shape.Lookup}
    (hl : Shape.Lookup.Corresponds P l l') {b : Name → Option Skeletal.Shape.Motive}
    {b' : Name → Option Shape.Motive} (hb : Shape.BlockCorresponds P b b') {names : List Name} :
    {Γ : Scope} → {ps : List Parameter} → (Θ : Telescope k Γ ps) →
      List.Pointwise (Option.Rel (Shape.Corresponds P))
        (Skeletal.Telescope.nestedShapes v l b names Θ) (Telescope.nestedShapes v l' b' names Θ)
  | _, [], .nil => .nil
  | _, _ :: _, .cons _ _ A Θ =>
    .cons
      (Shape.Motive.nested_corresponds
        (Term.shape_corresponds hl hb Nesting.Corresponds.plain _ A))
      (Telescope.nestedShapes_corresponds hl hb Θ)

theorem Constructor.nestedShapes_corresponds {j g k' : Nat} {Δ : Scope} (sig : Signature)
    (v : Lifting.Variables) (m : Mode) (ax : Grade → Multiplicity) (names : List Name)
    (qs : List Quality) (ps : List Grade) (χ : Grade) (con : Constructor j g k' Δ)
    (I : Instance j g) :
    List.Pointwise (Option.Rel (Shape.Corresponds (BlockType sig names qs ps)))
      (Skeletal.Constructor.nestedShapes sig v m ax names qs ps χ con I)
      (con.nestedShapes sig v m ax names qs ps χ I) :=
  Telescope.nestedShapes_corresponds (Signature.shapes_corresponds sig)
    (Signature.blockShapes_corresponds sig names qs ps χ) (con.fields I)

theorem RecursiveResult.ofField_corresponds {P : Skeletal.Skeleton → Option Nat → Prop}
    (sig : Signature) (r : Option Name) {σ : Option Skeletal.Shape} {σ' : Option Shape}
    (h : Option.Rel (Shape.Corresponds P) σ σ') (b : Nat) :
    RecursiveResult.Corresponds P (Skeletal.RecursiveResult.ofField r σ b)
      (RecursiveResult.ofField sig r σ' b) := by
  cases r with
  | some D => exact .field
  | none =>
    cases h with
    | none => exact .erased
    | some h => exact .nested h

/-- The shapes at a position of lists of shapes that correspond. -/
theorem Shape.join_corresponds {P : Skeletal.Skeleton → Option Nat → Prop}
    {σs : List (Option Skeletal.Shape)} {σs' : List (Option Shape)}
    (h : List.Pointwise (Option.Rel (Shape.Corresponds P)) σs σs') :
    (i : Nat) → Option.Rel (Shape.Corresponds P) σs[i]?.join σs'[i]?.join := by
  induction h with
  | nil => exact fun _ => .none
  | cons h _ ih =>
    intro i
    cases i with
    | zero => exact h
    | succ i => exact ih i

theorem Constructor.recursiveResults_corresponds {j g k' : Nat} {Δ : Scope} (sig : Signature)
    (v : Lifting.Variables) (names : List Name) (qs : List Quality) (ps : List Grade) (χ : Grade)
    (con : Constructor j g k' Δ) (I : Instance j g) :
    List.Pointwise (RecursiveResult.Corresponds (BlockType sig names qs ps))
      (Skeletal.Constructor.recursiveResults sig v names qs ps χ con I)
      (con.recursiveResults sig v names qs ps χ I) := by
  have h := Constructor.nestedShapes_corresponds sig v .oneOne Grade.run names qs ps χ con I
  unfold Skeletal.Constructor.recursiveResults Constructor.recursiveResults
  induction ((con.fields I).nest names).zipIdx with
  | nil => exact .nil
  | cons y ys ih =>
    simp only [List.filterMap_cons]
    by_cases hy : y.1.isPlain
    · simpa only [hy, ↓reduceIte] using ih
    · simp only [hy, Bool.false_eq_true, ↓reduceIte]
      exact .cons (RecursiveResult.ofField_corresponds sig _ (Shape.join_corresponds h y.2) y.2) ih

/-- The recursive results of the cases of the block of a data type correspond, in a signature whose
names are distinct. -/
theorem Signature.Distinct.recursiveResults_corresponds {sig : Signature} (hd : sig.Distinct)
    {D : Name} {decl : TypeDeclaration}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} (h : sig.HasDataType D decl T)
    {qs : List Quality} {ps : List Grade} (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (v : Lifting.Variables) (χ : Grade) :
    List.Pointwise (List.Pointwise (RecursiveResult.Corresponds (BlockType sig decl.names qs ps)))
      (Skeletal.Signature.recursiveResults sig D qs ps v χ) (sig.recursiveResults D qs ps v χ) := by
  have h₁ : Skeletal.Signature.recursiveResults sig D qs ps v χ =
      Skeletal.TypeDeclaration.recursiveResults decl sig v qs ps χ hqp.inst := by
    obtain ⟨hm, hT, rfl⟩ := h
    unfold Skeletal.Signature.recursiveResults Skeletal.Entry.recursiveResults
    rw [hd.findSome?_lookup hm (TypeDeclaration.name_mem_names hT)]
    simp only [hqp, ↓reduceDIte,
      List.find?_of_nodup_map (TypeDeclaration.dataTypes_nodup (hd.nodup hm)) hT, Option.map_some,
      Option.getD_some]
  rw [h₁, hd.recursiveResults h hqp]
  unfold Skeletal.TypeDeclaration.recursiveResults TypeDeclaration.recursiveResults
  induction decl.cases with
  | nil => exact .nil
  | cons x xs ih =>
    exact .cons (Constructor.recursiveResults_corresponds sig v _ qs ps χ x.2.2 hqp.inst) ih

/-! ## Multiplicities of the Fields -/

theorem Grade.fieldMultiplicity_eq {P : Skeletal.Skeleton → Option Nat → Prop} (r : Grade)
    (q : Option Grade) {ws : List Skeletal.RecursiveResult} {ws' : List RecursiveResult}
    (h : List.Pointwise (RecursiveResult.Corresponds P) ws ws') (l : Nat) (gs : List Grade) :
    Skeletal.Grade.fieldMultiplicity r q
        ((ws.zip gs).find? fun x => x.1.fieldPosition == some l) =
      r.fieldMultiplicity q ((ws'.zip gs).find? fun x => x.1.fieldPosition == some l) := by
  induction h generalizing gs with
  | nil => cases q <;> rfl
  | cons h _ ih =>
    cases gs with
    | nil => cases q <;> rfl
    | cons e gs =>
      simp only [List.zip_cons_cons, List.find?_cons, h.fieldPosition]
      split
      · cases q with
        | none => rfl
        | some q =>
          cases h with
          | erased | field => rfl
          | nested h =>
            simp only [Skeletal.Grade.fieldMultiplicity, Grade.fieldMultiplicity, h.factor]
      · exact ih gs

/-! ## Requirements of the Recursions -/

theorem Shape.Next.Corresponds.scale {P : Skeletal.Skeleton → Option Nat → Prop}
    {Υ : Skeletal.Shape.Next} {Υ' : Shape.Next} (ς : Multiplicity) :
    Shape.Next.Corresponds P Υ Υ' → Υ.scale ς = Υ'.scale ς
  | .recursor _ | .lifting _ | .self => rfl

mutual

theorem Shape.Corresponds.prefixes {P : Skeletal.Skeleton → Option Nat → Prop} (ς π : Multiplicity)
    {Ξ : Skeletal.Shape} {Ξ' : Shape} (h : Shape.Corresponds P Ξ Ξ') :
    Ξ.prefixes ς π = Ξ'.prefixes ς π :=
  match h with
  | .nil => rfl
  | .cons h hs => by
    simp only [Skeletal.Shape.prefixes, Shape.prefixes, h.scale, h.prefixes, hs.prefixes]
termination_by structural h

theorem Shape.Next.Corresponds.prefixes {P : Skeletal.Skeleton → Option Nat → Prop}
    (ς π : Multiplicity) {Υ : Skeletal.Shape.Next} {Υ' : Shape.Next}
    (h : Shape.Next.Corresponds P Υ Υ') : Υ.prefixes ς π = Υ'.prefixes ς π :=
  match h with
  | .recursor _ | .self => rfl
  | .lifting h => h.prefixes ς π
termination_by structural h

end

theorem TypeDeclaration.nestedPairs_eq (decl : TypeDeclaration) (sig : Signature)
    (v : Lifting.Variables) (m : Mode) (χ : Grade) (qs : List Quality) (ps : List Grade)
    (I : Instance decl.sorts decl.grades) (ax : Grade → Multiplicity) :
    Skeletal.TypeDeclaration.nestedPairs decl sig v m χ qs ps I ax =
      decl.nestedPairs sig v m χ qs ps I ax := by
  unfold Skeletal.TypeDeclaration.nestedPairs TypeDeclaration.nestedPairs
  refine congrArg List.flatten (List.map_congr_left fun x _ => ?_)
  have h := Constructor.nestedShapes_corresponds sig v m ax decl.names qs ps χ x.2.2 I
  generalize x.2.2.params I = ps₀
  revert h
  generalize Skeletal.Constructor.nestedShapes sig v m ax decl.names qs ps χ x.2.2 I = σs
  generalize x.2.2.nestedShapes sig v m ax decl.names qs ps χ I = σs'
  intro h
  induction h generalizing ps₀ with
  | nil => rfl
  | cons h _ ih =>
    cases ps₀ with
    | nil => rfl
    | cons p ps₀ =>
      simp only [List.zip_cons_cons, List.flatMap_cons, ih ps₀]
      cases h with
      | none => rfl
      | some h => simp only [Skeletal.Shape.recursion, Shape.recursion, h.prefixes]

theorem Signature.recursionRequirement_eq (sig : Signature) (D : Name) (qs : List Quality)
    (ps : List Grade) (v : Lifting.Variables) (χ : Grade) :
    Skeletal.Signature.recursionRequirement sig D qs ps v χ =
      sig.recursionRequirement D qs ps v χ := by
  have h : Skeletal.Entry.recursionRequirement sig D qs ps v χ =
      Entry.recursionRequirement sig D qs ps v χ := by
    unfold Skeletal.Entry.recursionRequirement Entry.recursionRequirement
    refine congrArg (Entry.lookup D) (funext fun decl => ?_)
    unfold Skeletal.TypeDeclaration.recursionRequirement TypeDeclaration.recursionRequirement
    simp only [funext (TypeDeclaration.nestedPairs_eq decl sig v .oneOne χ qs ps _)]
  unfold Skeletal.Signature.recursionRequirement Signature.recursionRequirement
  rw [h]

/-- The recursions on the types of a block have the same requirement. -/
theorem Signature.Distinct.recursionRequirement_block {sig : Signature} (hd : sig.Distinct)
    {D D' : Name} {decl : TypeDeclaration}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} (h : sig.HasDataType D decl T)
    (hD' : D' ∈ decl.names) {qs : List Quality} {ps : List Grade}
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (v : Lifting.Variables) (χ : Grade) :
    sig.recursionRequirement D qs ps v χ = sig.recursionRequirement D' qs ps v χ := by
  obtain ⟨T', hT', hn⟩ := TypeDeclaration.mem_names_of_dataTypes h.2.1 hD'
  rw [hd.recursionRequirement_eq h hqp, hd.recursionRequirement_eq ⟨h.1, hT', hn⟩ hqp]

end Sic.Core
