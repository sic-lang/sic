module

public import Sic.Core.Shape.Results
import Sic.Core.Syntax.Signature

/-!
# Recursive Results of the Branches of the Target Language

This module defines the recursive results of the branches of a recursor of the target language of
annex 19 of RFC 36, `w`: what computes each recursive result of a branch, the recursor on a
recursive field, with the only case of the type of this field, the corecursor of a lifting on a
nested field, of the shape of annex 14 of the type of the field, or nothing when the result is
erased.

The erasure of a recursor reads them from the signature, `results_Σ(T, κ_C, r, ς, χ)`, where the
quality `s_C` of the sort `κ_C` of the motives, the grade `r` of the recursor and the requirement
`ς` of the lifted destructors are the variables of the lifting, and `χ` is the ownership of the
results that are motives.
They are one for each field of each constructor of the block whose nesting has a position, in order,
as the typing binds one recursive result for each of these fields, the recursor on a recursive
field, and the corecursor of the lifting of the type of a nested field, of its shape in the mode
`11ᵐ` on the axis of the uses at run time, which the evaluation runs.
A nested field whose type has no shape, since the signature does not declare its lifting, has its
result erased, in a term that no rule types.

ADE have no nested fields.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

/-- `w`: the recursive result of a branch of a recursor of the target language.
The positions are counted from `0`, while the RFC counts them from `1`.
The trial departs from this formula of the RFC, which has no only case.
RFC: `\mathsf{syntax}_w` -/
inductive RecursiveResult where
  /-- `⊥`: the result is erased. -/
  | erased
  /-- `b_ı`: the recursor on the recursive field `b`, whose type has the only case `ı`. -/
  | field (b : Nat) (ı : Option Nat)
  /-- `b.Ξ`: the corecursor of a lifting, of the shape `Ξ`, on the nested field `b`. -/
  | nested (b : Nat) (Ξ : Shape)

/-- The position of the field on which a result recurses, by the recursor on the field itself or by
the recursors on its observations, if any. -/
def RecursiveResult.fieldPosition : RecursiveResult → Option Nat
  | .field l _ | .nested l _ => some l
  | .erased => none

/-- The factor of a result, the multiplicity by which it multiplies the uses of the scope by the
recursion that computes it.
RFC: `\mathsf{factor}_w` -/
def RecursiveResult.factor : RecursiveResult → Multiplicity
  | .erased => .zero
  | .field _ _ => .one
  | .nested _ σ => σ.factor

/-! ## Recursive Results of a Block

The recursive results of a block are read from the declaration of the block in the signature, down
to each field of each constructor. -/

/-- What computes the recursive result of the field at the position `b`, whose nesting has a
position, where the signature `sig` gives the type of a recursive field its only case. -/
def RecursiveResult.ofField (sig : Signature) (recursion : Option Name) (shape : Option Shape)
    (b : Nat) : RecursiveResult :=
  match recursion, shape with
  | some D, _ => .field b (sig.onlyCase D)
  | none, some σ => .nested b σ
  | none, none => .erased

/-- `w̄`: the recursive results of the fields of the constructor `con` at the instance `I`, in a
block whose types are named `names`, for a recursor of the variables `v` whose results that are
motives have the ownership `χ`, at the instance of the qualities `qs` and of the grades `ps`, in the
signature `sig`. -/
def Constructor.recursiveResults {j g k' : Nat} {Δ : Scope} (sig : Signature)
    (v : Lifting.Variables) (names : List Name) (qs : List Quality) (ps : List Grade) (χ : Grade)
    (con : Constructor j g k' Δ) (I : Instance j g) : List RecursiveResult :=
  ((con.fields I).nest names).zipIdx.filterMap fun y =>
    if y.1.isPlain then none
    else some (RecursiveResult.ofField sig ((con.fields I).recursionAt names y.2)
      (con.nestedShapes sig v .oneOne Grade.run names qs ps χ I)[y.2]?.join y.2)

/-- The recursive results of the fields of each constructor of the block, in the order of the cases,
for a recursor of the variables `v` whose results that are motives have the ownership `χ`, at the
instance `I` of the qualities `qs` and of the grades `ps`, in the signature `sig`. -/
def TypeDeclaration.recursiveResults (decl : TypeDeclaration) (sig : Signature)
    (v : Lifting.Variables) (qs : List Quality) (ps : List Grade) (χ : Grade)
    (I : Instance decl.sorts decl.grades) : List (List RecursiveResult) :=
  decl.cases.map fun x => x.2.2.recursiveResults sig v decl.names qs ps χ I

/-- The recursive results of the fields of each constructor of the block of the data type `D`, for a
recursor of the variables `v` whose results that are motives have the ownership `χ`, at the instance
of the qualities `qs` and of the grades `ps`, in the signature `sig`, when the entry declares them.
-/
def Entry.recursiveResults (sig : Signature) (D : Name) (qs : List Quality) (ps : List Grade)
    (v : Lifting.Variables) (χ : Grade) : Entry → Option (List (List RecursiveResult)) :=
  Entry.lookup D fun decl =>
    if hqp : Instance.AsMany decl.sorts decl.grades qs ps then
      (decl.dataTypes.find? (·.name == D)).map fun _ =>
        decl.recursiveResults sig v qs ps χ hqp.inst
    else none

/-- `results_Σ(T, κ_C, r, ς, χ)`: the recursive results `w̄̄` of the fields of each constructor of
the block of the data type `D`, in the order of the declaration, which is that of the branches of a
recursor, for a recursor of the variables `v`, which are the quality `s_C` of the sort `κ_C` of its
motives, its grade `r` and the requirement `ς` of the lifted destructors, whose results that are
motives have the ownership `χ`, at the instance of the qualities `qs` and of the grades `ps`, in the
last entry of the signature that declares the block, which the erasure of a recursor reads to tell
what computes each recursive result.
The trial departs from this formula of the RFC, which has no only case.
RFC: `\mathsf{results}_c` -/
def Signature.recursiveResults (sig : Signature) (D : Name) (qs : List Quality) (ps : List Grade)
    (v : Lifting.Variables) (χ : Grade) : List (List RecursiveResult) :=
  (sig.findSome? (Entry.recursiveResults sig D qs ps v χ)).getD []

/-! ## Properties

In a signature whose names are distinct, the recursive results of a block are those of its
declaration, field by field. -/

theorem Entry.recursiveResults_of_not_mem {sig : Signature} {D : Name} {qs : List Quality}
    {ps : List Grade} {v : Lifting.Variables} {χ : Grade} :
    {e : Entry} → D ∉ e.names → Entry.recursiveResults sig D qs ps v χ e = none :=
  fun h => Entry.lookup_of_not_mem h

theorem Signature.Distinct.findSome?_recursiveResults {sig₀ : Signature} {v : Lifting.Variables}
    {χ : Grade} : {sig : Signature} → sig.Distinct → {D : Name} →
    {decl : TypeDeclaration} → {T : DataType decl.sorts decl.grades decl.levels decl.scope} →
    sig.HasDataType D decl T → {qs : List Quality} → {ps : List Grade} →
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) →
    sig.findSome? (Entry.recursiveResults sig₀ D qs ps v χ) =
      some (decl.recursiveResults sig₀ v qs ps χ hqp.inst) := by
    intro _ hd _ _ _ ⟨hm, hT, hD⟩ _ _ hqp
    subst hD
    refine (hd.findSome?_lookup hm (TypeDeclaration.name_mem_names hT)).trans ?_
    simp only [hqp, ↓reduceDIte,
      List.find?_of_nodup_map (TypeDeclaration.dataTypes_nodup (hd.nodup hm)) hT, Option.map_some]

theorem Signature.Distinct.recursiveResults {sig : Signature} (hd : sig.Distinct) {D : Name}
    {decl : TypeDeclaration} {T : DataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasDataType D decl T) {qs : List Quality} {ps : List Grade}
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (v : Lifting.Variables)
    (χ : Grade) :
    sig.recursiveResults D qs ps v χ =
      decl.recursiveResults sig v qs ps χ hqp.inst := by
  rw [Signature.recursiveResults, hd.findSome?_recursiveResults h hqp, Option.getD_some]

theorem Constructor.recursiveResults_eq_map {j g k' : Nat} {Δ : Scope} (sig : Signature)
    (v : Lifting.Variables) (names : List Name) (qs : List Quality) (ps : List Grade) (χ : Grade)
    (con : Constructor j g k' Δ) (I : Instance j g) :
    con.recursiveResults sig v names qs ps χ I =
      (Telescope.nestPositions ((con.fields I).nest names) 0).map fun l =>
        RecursiveResult.ofField sig ((con.fields I).recursionAt names l)
          (con.nestedShapes sig v .oneOne Grade.run names qs ps χ I)[l]?.join l :=
  Telescope.filterMap_eq_map_nestPositions (fun l => RecursiveResult.ofField sig
    ((con.fields I).recursionAt names l)
    (con.nestedShapes sig v .oneOne Grade.run names qs ps χ I)[l]?.join l) _ 0

/-! ## Alignment With the Recursive Results of the Typing

The recursive results that the erasure reads are the ones that the typing binds, in the same order:
the recursor on a recursive field, the corecursor of the lifting on a nested field that has a shape,
and an erased result otherwise. -/

theorem Constructor.length_recursiveResults {j g k' : Nat} {Δ : Scope} (sig : Signature)
    (v : Lifting.Variables) (names : List Name) (qs : List Quality) (ps : List Grade) (χ : Grade)
    (con : Constructor j g k' Δ) (I : Instance j g) :
    (con.recursiveResults sig v names qs ps χ I).length =
      (con.nestResultParams I names).length := by
  rw [Constructor.recursiveResults_eq_map, List.length_map]
  exact Telescope.length_nestPositions _ _ (Telescope.length_nest names (con.fields I)) 0

theorem Constructor.getElem?_recursiveResults {j g k' : Nat} {Δ : Scope} (sig : Signature)
    (v : Lifting.Variables) (names : List Name) (qs : List Quality) (ps : List Grade) (χ : Grade)
    (con : Constructor j g k' Δ) (I : Instance j g) (i : Nat) :
    (con.recursiveResults sig v names qs ps χ I)[i]? =
      ((Telescope.nestPositions ((con.fields I).nest names) 0)[i]?).map fun l =>
        RecursiveResult.ofField sig ((con.fields I).recursionAt names l)
          (con.nestedShapes sig v .oneOne Grade.run names qs ps χ I)[l]?.join l := by
  rw [Constructor.recursiveResults_eq_map, List.getElem?_map]

theorem RecursiveResult.ofField_eq_field {sig : Signature} {r : Option Name} {s : Option Shape}
    {l l' : Nat} {ı : Option Nat} :
    RecursiveResult.ofField sig r s l = .field l' ı ↔
      l' = l ∧ ∃ D, r = some D ∧ ı = sig.onlyCase D := by
  cases r <;> cases s <;> simp [RecursiveResult.ofField, eq_comm]

theorem RecursiveResult.ofField_eq_erased {sig : Signature} {r : Option Name} {s : Option Shape}
    {l : Nat} : RecursiveResult.ofField sig r s l = .erased ↔ r = none ∧ s = none := by
  cases r <;> cases s <;> simp [RecursiveResult.ofField]

theorem RecursiveResult.ofField_eq_nested {sig : Signature} {r : Option Name} {s : Option Shape}
    {l l' : Nat} {σ : Shape} :
    RecursiveResult.ofField sig r s l = .nested l' σ ↔ l' = l ∧ r = none ∧ s = some σ := by
  cases r <;> cases s <;> simp [RecursiveResult.ofField, eq_comm]

theorem Constructor.recursiveResults_eq_nested {j g k' : Nat} {Δ : Scope} {sig : Signature}
    {v : Lifting.Variables} {names : List Name} {qs : List Quality} {ps : List Grade} {χ : Grade}
    {con : Constructor j g k' Δ} {I : Instance j g} {i l : Nat}
    (hl : (Telescope.nestPositions ((con.fields I).nest names) 0)[i]? = some l) (σ : Shape) :
    (con.recursiveResults sig v names qs ps χ I)[i]? = some (.nested l σ) ↔
      (con.fields I).recursionAt names l = none ∧
        (con.nestedShapes sig v .oneOne Grade.run names qs ps χ I)[l]? = some (some σ) := by
  rw [Constructor.getElem?_recursiveResults, hl, Option.map_some, Option.some.injEq,
    RecursiveResult.ofField_eq_nested, Option.join_eq_some_iff]
  simp

theorem Constructor.inst_of_recursiveResults_eq_nested {j g k' : Nat} {Δ : Scope}
    {sig : Signature} {v : Lifting.Variables} {names : List Name} {qs : List Quality}
    {ps : List Grade} {χ : Grade} {con : Constructor j g k' Δ} {I : Instance j g} {i l : Nat}
    {σ : Shape} (h : (con.recursiveResults sig v names qs ps χ I)[i]? = some (.nested l σ)) :
    (∃ ms, ((con.fields I).nest names)[l]? = some (.inst ms)) ∧
      (con.nestedShapes sig v .oneOne Grade.run names qs ps χ I)[l]? = some (some σ) := by
  rw [Constructor.getElem?_recursiveResults] at h
  obtain ⟨l', hl', he⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨rfl, hr, hs⟩ := RecursiveResult.ofField_eq_nested.1 he
  refine ⟨?_, Option.join_eq_some_iff.1 hs⟩
  obtain ⟨n, hn, hp⟩ := Telescope.mem_nestPositions.1
    ((Nat.zero_add l).symm ▸ List.mem_of_getElem? hl' : 0 + l ∈ _)
  rw [Telescope.recursionAt, Telescope.recursion_eq_map_nest, List.getElem?_map, hn] at hr
  cases n with
  | plain => cases hp
  | direct _ => cases hr
  | inst ms => exact ⟨ms, hn⟩

end Sic.Core
