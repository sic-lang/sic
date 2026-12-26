module

public import Sic.Core.Evaluation
public import Sic.Core.Meaning.Equality.Indices
public import Sic.Core.Meaning.Interpretation

/-!
# Equality of the Canonical Terms

This module defines the equality of the canonical terms of the closed canonical types of annex 21 of
RFC 36, by the graphs of the relations of the sorts of each level.
A closed canonical type is known by the equality of its canonical terms, a partial equivalence
relation `eq(v)`, which the sorts, the data types and the codata types give: the universe `U_n` has
the types of the level below it as terms, equal when they are structurally equal and have, for each
program, a relation of run time in common, the universe of propositions `Ω_n` has the propositions
of the level below it, equal when they have the same truth, an instance of a data type has its
constructors, equal when they are the same constructor with equal fields, and an instance of a
codata type has its corecursors and the casts between two of its instances with the same head, equal
when their observations at equal arguments are equal, as the partial equivalence relations of the
types of functions relate the functions.
A proposition declared as a data type is true when one of its constructors has terms for its fields,
one declared as a codata type when each of its destructors has a result, and an equality
`t ∼.{s; l}_A u` when `A` is a type of the sort of the quality `s` at the level of `l` whose
equality of terms relates `t` and `u`.

The universes are defined one level after the other, and at each level by a least relation, which
gives each type of the level together with the equality of its terms: this induction-recursion is
encoded by its graph, an inductive relation between a type and the equality of its terms, as the
formalization of the logical relation by Pujet encodes its own, [`_⊩LR_▸_▸_▸_`][Pujet].
The graph gives one type at a time, rather than two equal types, so that the fields of a
constructor, whose types depend on the fields before them, need only the condition that equal fields
before them give the same equality of terms, as the partial equivalence relations of the types of
functions do.
The fields of an instance in `U_n` have types of `U_n` or of a sort below it, so that the graph of a
level is given by the relations of all the levels below it, defined before it.
The levels of a closed term need not be numerals, since an instance of a definition may give `l ⊔ 0`
to its body, so that the sorts and the instances are related by the values of their levels.
Each level also gives each of its types a relation of run time, which
`Sic/Core/Meaning/RunTime.lean` defines on the graph of the same level, and relates its types by
their structural equality, which `Sic/Core/Meaning/StructuralEquality.lean` defines on this graph
too, so that the relations of a level, `LevelRel`, gather the four of them.

A type below which the types of a block are nested, such as a type of functions to a type of the
block, has no equality before the block does: its equality is given from the relations of these
types, by the graph of the nestings, which follows the nesting of the type, read once on the
declaration, and takes the given relations at its positions.

The graph of Pujet relates a type in a context to three relations, the equality of the types, the
terms and their equality, by the typed reduction, at two levels, and has the universe of the level
below, the natural numbers, the types of functions, quantified over the weakenings of the context,
the neutral types, and the types of the level below, embedded in the level.
The graph here relates a closed canonical type to the equality of its terms alone, at every level:
its terms are those that the equality relates to themselves, and the equality of the types is the
structural equality of `Sic/Core/Meaning/StructuralEquality.lean`.
The canonical terms are those that the computation gives, without typing, and the closed types need
no weakenings and no neutral types.
Its types are the universes of the level below, of types and of propositions, and the instances of
the declared types, the functions being codata.
A type has one level, without embedding of the levels below, whose types enter a level only as the
types of the fields of its instances.
Each level also has the truth of its propositions and the relations of run time of its types, which
the graph of Pujet has no counterpart for.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading
open Sic.Math (IsPer)

/-! ## Relations

The relations of the meaning relate closed terms, the terms of fields, or closed terms and addresses
at run time.
The positions of a nesting hold them with the instances of the types of a block, and `LevelRel`
gathers those of the sorts of a level. -/

/-- A relation between closed terms. -/
abbrev TermRel : Type := Term 0 [] → Term 0 [] → Prop

/-- A relation between the terms of the fields of two constructors. -/
abbrev FieldsRel : Type := Terms 0 [] → Terms 0 [] → Prop

/-- A relation of run time, between a closed term of the source and the address of a value in a
heap. -/
abbrev RunRel : Type := Heap → Term 0 [] → Nat → Prop

/-- The relation given for the terms of each closed instance of a type of a block, which a nesting
holds at each of its positions, and reads at the instance that the position holds. -/
abbrev NestLeaf : Type := Term 0 [] → TermRel

/-- The relations of the sorts of one level, given by their graphs.

Pujet: [`LogRelKit`][Pujet], in `Definition/LogicalRelation.agda`. -/
structure LevelRel where
  /-- `(v, R) ∈ ty(U_n)`: `v` is a type of `U_n`, whose canonical terms are equal by `R`. -/
  univ : Term 0 [] → TermRel → Prop
  /-- `(v, τ) ∈ ty(Ω_n)`: `v` is a proposition of `Ω_n`, whose truth is `τ`. -/
  prop : Term 0 [] → Prop → Prop
  /-- `(v, Q) ∈ rt(U_n)`: `v` is a type of `U_n`, whose terms are related at run time by `Q` to the
  addresses of the values that the program `𝒫` computes. -/
  run : Program → Term 0 [] → RunRel → Prop
  /-- `(v, w) ∈ struct(U_n)`: `v` and `w` are two types of `U_n` that have the same structure. -/
  struct : TermRel

/-- The relations of the sorts of the levels below `n`.

Pujet: [`LogRel`][Pujet], in `Definition/LogicalRelation.agda`. -/
abbrev LevelRel.Below (n : Nat) : Type := (m : Nat) → m < n → LevelRel

/-! ## Relations of the Declared Types

The equalities and the truths of the declared types are built from those of the terms of their
fields and of the abstractions for their destructors, which the graph of the sorts gives, and the
equality of the closed terms from that of their canonical forms. -/

/-- `eq⇓(R)`: the equality of the closed terms of a type that is not a proposition, whose canonical
terms are equal by `R`.
RFC: `\mathsf{eq}_\Downarrow` -/
def TermRel.computed (sig : Signature) (ι : Interpretation) (R : TermRel) : TermRel :=
  fun t u => ∃ v w, Computesι sig ι t v ∧ Computesι sig ι u w ∧ R v w

/-- The equality of the terms of the fields of the empty telescope. -/
def FieldsRel.nil : FieldsRel
  | .nil, .nil => True
  | _, _ => False

/-- The equality of the terms of the fields of a telescope `x : A, Θ`, where `F` is the equality of
the terms of `A`, and `G a` that of the terms of `Θ[a / x]`, which the first terms instantiate. -/
def FieldsRel.cons (F : TermRel) (G : Term 0 [] → FieldsRel) : FieldsRel
  | .cons t ts, .cons u us => F t u ∧ G t ts us
  | _, _ => False

/-- `v = T.c(t̄)`: the closed term `v` is the constructor named `c` of the declared type `D`, at
some instance, applied to the terms `t̄`. -/
def Term.IsCtor (D c : Name) (ts : Terms 0 []) (v : Term 0 []) : Prop :=
  ∃ (qs : List Quality) (ls : List (Level 0)) (ps : List Grade) (Δ : Scope)
    (as : InstanceArgs 0 [] Δ), v = .ctor D qs ls ps as c ts

/-- `(eq_c)`: the equality of the canonical terms of an instance of the data type `T`, named `D`,
given the equality `G c` of the terms of the fields of each constructor `c`.
The instance that a constructor carries only determines the type of the term.
RFC: `\mathsf{eq}_c` -/
def DataType.ctorRel {j g k : Nat} {Δ : Scope} (D : Name) (T : DataType j g k Δ)
    (G : Constructor j g k Δ → FieldsRel) : TermRel :=
  fun v w => ∃ c ∈ T.constructors, ∃ ts us, v.IsCtor D c.name ts ∧ w.IsCtor D c.name us ∧ G c ts us

/-- `(true_D)`: the truth of a proposition declared as the data type `T`, given the equality `G c`
of the terms of the fields of each constructor `c`.
RFC: `\mathsf{true}_D` -/
def DataType.truth {j g k : Nat} {Δ : Scope} (T : DataType j g k Δ)
    (G : Constructor j g k Δ → FieldsRel) : Prop :=
  ∃ c ∈ T.constructors, ∃ ts, G c ts ts

/-- The equalities of the canonical terms of the types of a block, a relation for each type and
each closed instance of it, which gives the arguments of the parameters that vary. -/
abbrev BlockFamily : Type := Family (Term 0 []) (Term 0 [] × Term 0 [])

/-- The truths of the propositions of a block, one for each type and each closed instance of it. -/
abbrev BlockTruths : Type := Family (Term 0 []) Unit

/-- The relation that a nesting holds at the positions of the type named `D`: at a closed instance
`A`, the equality `X D A` of its terms, computed.
It is read at every instance equal to `A` up to the values of its levels, so that the relation at a
position does not depend on how its levels are written, whatever the family. -/
def BlockFamily.leaf (sig : Signature) (ι : Interpretation) (X : BlockFamily) (D : Name) :
    NestLeaf :=
  fun A t u => ∀ A', Term.LevelEquiv A A' → TermRel.computed sig ι (fun v w => X D A' (v, w)) t u

/-- The relation that a nesting holds at the positions of the proposition named `D`: at a closed
instance `A`, its truth `B D A`, read at every instance equal to `A` up to the values of its levels
as `BlockFamily.leaf` reads it. -/
def BlockTruths.leaf (B : BlockTruths) (D : Name) : NestLeaf :=
  fun A _ _ => ∀ A', Term.LevelEquiv A A' → B D A' ()

/-- `(eq_c)` at each type of the data types `Ts` of a block and each closed instance `A`, where the
equality `G X c A` of the terms of the fields of each constructor `c` relates its recursive fields
by the family `X`. -/
def DataType.blockStep {j g k : Nat} {Δ : Scope} (Ts : List (DataType j g k Δ))
    (G : BlockFamily → Constructor j g k Δ → Term 0 [] → FieldsRel) :
    BlockFamily → BlockFamily :=
  fun X D A a => ∃ T ∈ Ts, T.name = D ∧ T.ctorRel D (fun c => G X c A) a.1 a.2

/-- `(eq_μ)`: the equality of the canonical terms of the instance `A` of the data type named `D` of
the block `Ts`, the least family that respects `E` and is closed under `(eq_c)` on its support.
RFC: `\mathsf{eq}_\mu` -/
def DataType.blockRel {j g k : Nat} {Δ : Scope} (Ts : List (DataType j g k Δ))
    (E : IndexRel (Term 0 [])) (G : BlockFamily → Constructor j g k Δ → Term 0 [] → FieldsRel)
    (D : Name) (A : Term 0 []) : TermRel :=
  fun v w => Family.lfp E (DataType.blockStep Ts G) D A (v, w)

/-- `(true_D)` at each proposition of the data types `Ts` of a block and each closed instance `A`,
where the equality `G B c A` of the terms of the fields of each constructor `c` reads the truths `B`
of its recursive fields. -/
def DataType.blockTruthStep {j g k : Nat} {Δ : Scope} (Ts : List (DataType j g k Δ))
    (G : BlockTruths → Constructor j g k Δ → Term 0 [] → FieldsRel) :
    BlockTruths → BlockTruths :=
  fun B D A _ => ∃ T ∈ Ts, T.name = D ∧ T.truth fun c => G B c A

/-- `(true_μ)`: the truth of the instance `A` of the proposition named `D` declared in the block of
data types `Ts`, the least truths that respect `E` and are closed under `(true_D)` on its support.
RFC: `\mathsf{true}_\mu` -/
def DataType.blockTruth {j g k : Nat} {Δ : Scope} (Ts : List (DataType j g k Δ))
    (E : IndexRel (Term 0 [])) (G : BlockTruths → Constructor j g k Δ → Term 0 [] → FieldsRel)
    (D : Name) (A : Term 0 []) : Prop :=
  Family.lfp E (DataType.blockTruthStep Ts G) D A ()

/-- Closed abstractions, one for each destructor, found by its name and the parameters of its
arguments: the observations of a closed term of a codata type, or what the destructors of the type
relate. -/
abbrev Observations : Type := Name → (ps : List Parameter) → Term 0 (Scope.extend [] ps.length)

/-- A relation between closed abstractions for the destructors of a codata type. -/
abbrev ObsRel : Type := Observations → Observations → Prop

/-- The observations `f` compute as the observations `o` by each destructor of `d̄` whose result
it records in a universe, unless the quality `s` is that of the propositions, whose proofs need not
compute: an observation by a destructor whose result it records as a proposition takes no step. -/
def ObsEquiv (sig : Signature) (ι : Interpretation) (s : Quality) {k : Nat} {Γ : Scope}
    {ns : List Name} (ds : Destructors k Γ ns) (f o : Observations) : Prop :=
  s = .prop ∨ ∀ {d : Name} {p q ς : Grade} {ps : List Parameter} {Ξ : Scope}
    {Θ : Telescope k Ξ ps} {B : Term k (Ξ.extend ps.length)} {ψ : ResultOwnership Grade ps.length}
    (hpos : ds.Pos d p q ς Ξ Θ B ψ), hpos.sort.quality = .type →
    ∀ (τ : Subst 0 [] (Scope.extend [] ps.length)) v,
      Computesι sig ι ((f d ps).subst τ) v ↔ Computesι sig ι ((o d ps).subst τ) v

/-- `(canonical_d)`: the closed term `v` is a canonical term of an instance of the codata type named
`D`, whose observations at the instance that it carries are `o`: a corecursor, or a cast between two
instances of the type with the same head, which carries its second type.
RFC: `\mathsf{canonical}_d` -/
inductive Term.CanonicalObservations (sig : Signature) (D : Name) :
    Term 0 [] → Observations → Prop where
  /-- A corecursor. -/
  | corec (r : Grade) (qs : List Quality) (ls : List (Level 0)) (ps : List Grade) {Δ : Scope}
      (as : InstanceArgs 0 [] Δ) (ss : Terms 0 []) (Ss : States 0 [])
      (gs : DestructorBranches 0 []) :
      CanonicalObservations sig D (.corec r D qs ls ps as ss Ss gs)
        ((Term.corec r D qs ls ps as ss Ss gs).observation D qs ls ps as)
  /-- A cast between two instances with the same head, observed at the second one. -/
  | cast {κ₀ κ : Universe 0} {decl : TypeDeclaration}
      {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls₁ ls₂ : List (Level 0)} {ps : List Grade} {as₁ as₂ : InstanceArgs 0 [] decl.scope}
      (e u : Term 0 []) (hκ₀ : Universe.LevelEquiv κ₀ κ) (hκ : κ.quality = .type)
      (hT : sig.HasCodataType D decl T)
      (hh : Term.SameHead sig κ (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂)) :
      CanonicalObservations sig D
        (.transp (.sort κ₀) (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂) (.var .zero .nil) κ e u)
        ((Term.transp (.sort κ₀) (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂) (.var .zero .nil) κ
          e u).observation D qs ls₂ ps as₂)

/-- `(eq_d)`: the equality of the canonical terms of an instance of the codata type named `D`, given
the equality `G` of the abstractions for its destructors.
The instance that a canonical term carries only determines the type of the term, as for `(eq_c)`.
RFC: `\mathsf{eq}_d` -/
def canonicalRel (sig : Signature) (D : Name) (G : ObsRel) : TermRel :=
  fun v w => ∃ o₁ o₂, v.CanonicalObservations sig D o₁ ∧ w.CanonicalObservations sig D o₂ ∧ G o₁ o₂

/-- `(true_d)`: the truth of a proposition declared as a codata type, given the equality `G` of the
abstractions for its destructors.
RFC: `\mathsf{true}_d` -/
def ObsRel.truth (G : ObsRel) : Prop :=
  ∃ o, G o o

/-- The equality of the closed abstractions for a destructor whose arguments have the equality `GΘ`
and whose result type has the equality `F t̄` of its terms at the arguments `t̄`. -/
def AbstractionRel {ps : List Parameter} (GΘ : FieldsRel) (F : Terms 0 [] → TermRel)
    (f₁ f₂ : Term 0 (Scope.extend [] ps.length)) : Prop :=
  ∀ ts us : Args 0 [] ps, GΘ ts.terms us.terms →
    F ts.terms (f₁.subst ts.toSubst) (f₂.subst us.toSubst)

/-- `canonicalRel` at each type of the codata types `Ts` of a block and each closed instance `A`,
where the equality `G X T A` of the destructors of each type `T` relates the results of its
recursive destructors by the family `X`. -/
def CodataType.blockStep {j g k : Nat} {Δ : Scope} (sig : Signature)
    (Ts : List (CodataType j g k Δ))
    (G : BlockFamily → CodataType j g k Δ → Term 0 [] → ObsRel) : BlockFamily → BlockFamily :=
  fun X D A a => ∃ T ∈ Ts, T.name = D ∧ canonicalRel sig D (G X T A) a.1 a.2

/-- `(eq_ν)`: the equality of the canonical terms of the instance `A` of the codata type named `D`
of the block `Ts`, the greatest family that respects `E` and is consistent with `canonicalRel` on
its support.
RFC: `\mathsf{eq}_\nu` -/
def CodataType.blockRel {j g k : Nat} {Δ : Scope} (sig : Signature)
    (Ts : List (CodataType j g k Δ)) (E : IndexRel (Term 0 []))
    (G : BlockFamily → CodataType j g k Δ → Term 0 [] → ObsRel) (D : Name) (A : Term 0 []) :
    TermRel :=
  fun v w => Family.gfp E (CodataType.blockStep sig Ts G) D A (v, w)

/-- `(true_d)` at each proposition of the codata types `Ts` of a block and each closed instance `A`,
where the equality `G B T A` of the destructors of each type `T` reads the truths `B` of its
recursive destructors. -/
def CodataType.blockTruthStep {j g k : Nat} {Δ : Scope} (Ts : List (CodataType j g k Δ))
    (G : BlockTruths → CodataType j g k Δ → Term 0 [] → ObsRel) : BlockTruths → BlockTruths :=
  fun B D A _ => ∃ T ∈ Ts, T.name = D ∧ (G B T A).truth

/-- `(true_ν)`: the truth of the instance `A` of the proposition named `D` declared in the block of
codata types `Ts`, the greatest truths that respect `E` and are consistent with `(true_d)` on its
support.
RFC: `\mathsf{true}_\nu` -/
def CodataType.blockTruth {j g k : Nat} {Δ : Scope} (Ts : List (CodataType j g k Δ))
    (E : IndexRel (Term 0 [])) (G : BlockTruths → CodataType j g k Δ → Term 0 [] → ObsRel)
    (D : Name) (A : Term 0 []) : Prop :=
  Family.gfp E (CodataType.blockTruthStep Ts G) D A ()

/-! ## Sort of a Canonical Type

The sort `κ[v]` of a closed canonical type `v` is given by its form and by the signature, without
the relations, so that the clauses of the graph can ask for the quality of the sort of a type. -/

/-- The closed canonical type `v` is a type of the sort of the quality `s` at the level `n`, by its
form and the declaration of its type in the signature, as the clauses of `ty(U_n)`, `ty(Ω_n)` and
`rt(U_n)` read it.
The level and the quality of a type are read from it and from the signature alone, without the
relations, so that `Term.IsTypeOfSort.unique` gives them once for all these relations. -/
inductive Term.IsTypeOfSort (sig : Signature) (v : Term 0 []) : Quality → Nat → Prop where
  /-- The universe `U_k` or `Ω_k`, a type of `U_{k + 1}`. -/
  | univ {l : Level 0} {k : Nat} (s : Quality) (hl : l.closedValue = k) (hv : v = .sort ⟨s, l⟩) :
      Term.IsTypeOfSort sig v .type (k + 1)
  /-- An instance `D.{s̄; l̄; p̄} ā` of a declared type of the signature, of its sort `κ[T]`. -/
  | inst {decl : TypeDeclaration} {D : Name} {qs : List Quality} {ls : List (Level 0)}
      {ps : List Grade} {as : InstanceArgs 0 [] decl.scope} (h : .typeDeclaration decl ∈ sig)
      (hD : D ∈ decl.names) (hI : decl.AsMany qs ls ps)
      (hv : v = .inst D qs ls ps as) :
      Term.IsTypeOfSort sig v
        hI.sort.quality
        hI.sort.level.closedValue
  /-- An equality `t ∼.{s; l}_A u`, a proposition of `Ω_⟦l⟧`. -/
  | equality (s : Quality) {l : Level 0} {A t u : Term 0 []} (hv : v = .equality s l A t u) :
      Term.IsTypeOfSort sig v .prop l.closedValue

/-- The closed type `A` computes only to types of sorts of the quality `type`, as the relation of
run time asks of the type of a field or of a result that run time uses. -/
def Term.ComputesToType (sig : Signature) (ι : Interpretation) (A : Term 0 []) : Prop :=
  ∀ v, Computesι sig ι A v → ∃ k, v.IsTypeOfSort sig .type k

/-! ## Data of a Block

The clauses of a block take, with the equalities of the fields, a relation between the closed
instances of its types, whose support holds the instances at which the clause gives the equality of
the terms. -/

/-- `E` is a partial equivalence relation at each type of the block `decl`, whose support holds
instances of the type at the qualities `qs`, the grades `ps` and levels of the values of `ls`, and
which reads the levels of the instances by their values. -/
structure TypeDeclaration.IndexData (decl : TypeDeclaration) (qs : List Quality)
    (ls : List (Level 0)) (ps : List Grade) (E : IndexRel (Term 0 [])) : Prop where
  /-- `E` is a partial equivalence relation at each type.
  RFC: `\mathsf{idx}.\mathsf{per}` -/
  isPer : ∀ D, IsPer (E D)
  /-- The support of `E` at a type holds instances of it.
  RFC: `\mathsf{idx}.\mathsf{support}` -/
  support : ∀ D A, E D A A → ∃ (ls' : List (Level 0)) (as' : InstanceArgs 0 [] decl.scope),
    Level.ListEquiv ls' ls ∧ A = .inst D qs ls' ps as'
  /-- `E` relates an instance to the instances whose levels are those of an instance that it
  relates, up to their values.
  RFC: `\mathsf{idx}.\mathsf{levels}` -/
  levelEquiv : ∀ D A B B', E D A B → Term.LevelEquiv B B' → E D A B'

/-! ## Graph of the Sorts

The graph gives, at the level `n`, the types, the propositions, the telescopes, the destructors and
the nestings of its sorts, with the equality of their terms or their truth, given the relations of
the levels below `n`. -/

mutual

/--
`ty(U_n)`: the types of `U_n`, with the equality of their terms, given the relations `below` of the
levels below `n`.

Pujet: [`_⊩LR_▸_▸_▸_`][Pujet], in `Definition/LogicalRelation.agda`.
-/
inductive UnivRel (sig : Signature) (ι : Interpretation) (n : Nat) (below : LevelRel.Below n) :
    Term 0 [] → TermRel → Prop where
  /-- `(ty_U)`: the universe `U_k` of the level below `n`, whose terms are its types, equal when
  they are structurally equal and have, in each program, a common relation of run time.
  RFC: `\mathsf{ty}_U` -/
  | univ {l : Level 0} {k : Nat} (hl : l.closedValue = k) (hk : k + 1 = n) :
      UnivRel sig ι n below (.sort ⟨.type, l⟩) fun A B =>
        (below k (hk ▸ Nat.lt_succ_self k)).struct A B ∧
        ∀ P, ∃ Q, (below k (hk ▸ Nat.lt_succ_self k)).run P A Q ∧
          (below k (hk ▸ Nat.lt_succ_self k)).run P B Q
  /-- `(ty_Ω)`: the universe of propositions `Ω_k` of the level below `n`, whose terms are its
  propositions, equal when they have the same truth.
  RFC: `\mathsf{ty}_\Omega` -/
  | prop {l : Level 0} {k : Nat} (hl : l.closedValue = k) (hk : k + 1 = n) :
      UnivRel sig ι n below (.sort ⟨.prop, l⟩) fun P Q =>
        ∃ b₁ b₂, (below k (hk ▸ Nat.lt_succ_self k)).prop P b₁ ∧
          (below k (hk ▸ Nat.lt_succ_self k)).prop Q b₂ ∧ (b₁ ↔ b₂)
  /-- `(ty_D)`: an instance of a data type of the signature in `U_n`, whose canonical terms are
  equal by `(eq_μ)`, when the fields of the constructors of its block are telescopes in `U_n` at
  each instance of the support of a relation `E` between the instances of the block, whatever the
  family that respects `E` given at their positions, which they read on the support of `E` only,
  and have the same equalities at two instances that `E` relates.
  The clause also asks that `(eq_c)` grow with the family on the support of `E`, which the
  telescopes in `U_n` imply, so that the uniqueness of the relation needs no induction on a second
  derivation.
  The clause also asks that the constraint of the block admit the instance, which the RFC does not
  write.
  RFC: `\mathsf{ty}_D` -/
  | data {decl : TypeDeclaration} {D : Name}
      {T : DataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls : List (Level 0)} {ps : List Grade} {as : InstanceArgs 0 [] decl.scope} {v : Term 0 []}
      (h : sig.HasDataType D decl T) (hI : decl.AsMany qs ls ps)
      (hv : v = .inst D qs ls ps as) (hadm : decl.constraint hI.inst)
      (hs : hI.sort.quality = .type)
      (hn : hI.sort.level.closedValue = n)
      (E : IndexRel (Term 0 [])) (hE : decl.IndexData qs ls ps E) (hv₀ : E D v v)
      (S : BlockFamily → Constructor decl.sorts decl.grades decl.levels decl.scope → Term 0 [] →
        FieldsRel)
      (hS : ∀ X : BlockFamily, X.Respects E → ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors,
        ∀ (ls' : List (Level 0)) (hI' : decl.AsMany qs ls' ps)
          (as' : InstanceArgs 0 [] decl.scope),
        E T'.name (.inst T'.name qs ls' ps as') (.inst T'.name qs ls' ps as') →
        TelRel sig ι n below .type
          (fun i => ((c.fields hI.inst).nestAt decl.names i).map (X.leaf sig ι))
          (c.fieldsAt hI.inst hI'.levelSubst as') (S X c (.inst T'.name qs ls' ps as')))
      (hr : ∀ X : BlockFamily, X.Respects E → ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors,
        ∀ A, E T'.name A A → ∀ ts us, S X c A ts us ↔ S (X.restrict E) c A ts us)
      (hb : ∀ X : BlockFamily, X.Respects E → ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors,
        ∀ A A', E T'.name A A' → ∀ ts us, S X c A ts us ↔ S X c A' ts us)
      (hm : Family.Mono E (DataType.blockStep decl.dataTypes S)) :
      UnivRel sig ι n below v (DataType.blockRel decl.dataTypes E S D v)
  /-- `(ty_d)`: an instance of a codata type of the signature in `U_n`, whose canonical terms are
  equal by `(eq_ν)`, when the destructors of its block are in `U_n` at each instance of the support
  of a relation `E` between the instances of the block, whatever the family that respects `E` given
  at their recursive destructors, which they read on the support of `E` only, and have the same
  equalities at two instances that `E` relates.
  The clause also asks that `canonicalRel` grow with the family on the support of `E`, which the
  destructors in `U_n` imply, so that the uniqueness of the relation needs no induction on a second
  derivation.
  The clause also asks that the constraint of the block admit the instance, which the RFC does not
  write.
  RFC: `\mathsf{ty}_d` -/
  | codata {decl : TypeDeclaration} {D : Name}
      {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls : List (Level 0)} {ps : List Grade} {as : InstanceArgs 0 [] decl.scope} {v : Term 0 []}
      (h : sig.HasCodataType D decl T) (hI : decl.AsMany qs ls ps)
      (hv : v = .inst D qs ls ps as) (hadm : decl.constraint hI.inst)
      (hs : hI.sort.quality = .type)
      (hn : hI.sort.level.closedValue = n)
      (E : IndexRel (Term 0 [])) (hE : decl.IndexData qs ls ps E) (hv₀ : E D v v)
      (S : BlockFamily → CodataType decl.sorts decl.grades decl.levels decl.scope → Term 0 [] →
        ObsRel)
      (hS : ∀ X : BlockFamily, X.Respects E → ∀ T' ∈ decl.codataTypes,
        ∀ (ls' : List (Level 0)) (hI' : decl.AsMany qs ls' ps)
          (as' : InstanceArgs 0 [] decl.scope),
        E T'.name (.inst T'.name qs ls' ps as') (.inst T'.name qs ls' ps as') →
        DesRel sig ι n below .type
          (fun i => ((T'.body hI.inst).nestAt decl.names i).map (X.leaf sig ι))
          ((T'.body hI.inst).substLevels hI'.levelSubst) as'.toSubst
          (S X T' (.inst T'.name qs ls' ps as')))
      (hr : ∀ X : BlockFamily, X.Respects E → ∀ T' ∈ decl.codataTypes, ∀ A, E T'.name A A →
        ∀ o₁ o₂, S X T' A o₁ o₂ ↔ S (X.restrict E) T' A o₁ o₂)
      (hb : ∀ X : BlockFamily, X.Respects E → ∀ T' ∈ decl.codataTypes,
        ∀ A A', E T'.name A A' → ∀ o₁ o₂, S X T' A o₁ o₂ ↔ S X T' A' o₁ o₂)
      (hm : Family.Mono E (CodataType.blockStep sig decl.codataTypes S)) :
      UnivRel sig ι n below v (CodataType.blockRel sig decl.codataTypes E S D v)

/--
`ty(Ω_n)`: the propositions of `Ω_n`, with their truths, given the relations `below` of the levels
below `n`.
-/
inductive PropRel (sig : Signature) (ι : Interpretation) (n : Nat) (below : LevelRel.Below n) :
    Term 0 [] → Prop → Prop where
  /-- `(ty_DΩ)`: an instance of a data type of the signature in `Ω_n`, whose truth is `(true_μ)`,
  when the fields of the constructors of its block are telescopes in `Ω_n` at each instance of the
  support of a relation `E` between the instances of the block, whatever the truths that respect `E`
  given at their positions, which they read on the support of `E` only, and have the same
  equalities at two instances that `E` relates.
  The clause also asks that `(true_D)` grow with the truths on the support of `E`, which the
  telescopes in `Ω_n` imply, so that the uniqueness of the truth needs no induction on a second
  derivation.
  The clause also asks that the constraint of the block admit the instance, which the RFC does not
  write.
  RFC: `\mathsf{ty}_{D\Omega}` -/
  | data {decl : TypeDeclaration} {D : Name}
      {T : DataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls : List (Level 0)} {ps : List Grade} {as : InstanceArgs 0 [] decl.scope} {v : Term 0 []}
      (h : sig.HasDataType D decl T) (hI : decl.AsMany qs ls ps)
      (hv : v = .inst D qs ls ps as) (hadm : decl.constraint hI.inst)
      (hs : hI.sort.quality = .prop)
      (hn : hI.sort.level.closedValue = n)
      (E : IndexRel (Term 0 [])) (hE : decl.IndexData qs ls ps E) (hv₀ : E D v v)
      (S : BlockTruths → Constructor decl.sorts decl.grades decl.levels decl.scope → Term 0 [] →
        FieldsRel)
      (hS : ∀ B : BlockTruths, B.Respects E → ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors,
        ∀ (ls' : List (Level 0)) (hI' : decl.AsMany qs ls' ps)
          (as' : InstanceArgs 0 [] decl.scope),
        E T'.name (.inst T'.name qs ls' ps as') (.inst T'.name qs ls' ps as') →
        TelRel sig ι n below .prop
          (fun i => ((c.fields hI.inst).nestAt decl.names i).map (B.leaf))
          (c.fieldsAt hI.inst hI'.levelSubst as') (S B c (.inst T'.name qs ls' ps as')))
      (hr : ∀ B : BlockTruths, B.Respects E → ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors,
        ∀ A, E T'.name A A → ∀ ts us, S B c A ts us ↔ S (B.restrict E) c A ts us)
      (hb : ∀ B : BlockTruths, B.Respects E → ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors,
        ∀ A A', E T'.name A A' → ∀ ts us, S B c A ts us ↔ S B c A' ts us)
      (hm : Family.Mono E (DataType.blockTruthStep decl.dataTypes S)) :
      PropRel sig ι n below v (DataType.blockTruth decl.dataTypes E S D v)
  /-- `(ty_dΩ)`: an instance of a codata type of the signature in `Ω_n`, whose truth is `(true_ν)`,
  when the destructors of its block are in `Ω_n` at each instance of the support of a relation `E`
  between the instances of the block, whatever the truths that respect `E` given at their recursive
  destructors, which they read on the support of `E` only, and have the same equalities at two
  instances that `E` relates.
  The clause also asks that `(true_d)` grow with the truths on the support of `E`, which the
  destructors in `Ω_n` imply, so that the uniqueness of the truth needs no induction on a second
  derivation.
  The clause also asks that the constraint of the block admit the instance, which the RFC does not
  write.
  RFC: `\mathsf{ty}_{d\Omega}` -/
  | codata {decl : TypeDeclaration} {D : Name}
      {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls : List (Level 0)} {ps : List Grade} {as : InstanceArgs 0 [] decl.scope} {v : Term 0 []}
      (h : sig.HasCodataType D decl T) (hI : decl.AsMany qs ls ps)
      (hv : v = .inst D qs ls ps as) (hadm : decl.constraint hI.inst)
      (hs : hI.sort.quality = .prop)
      (hn : hI.sort.level.closedValue = n)
      (E : IndexRel (Term 0 [])) (hE : decl.IndexData qs ls ps E) (hv₀ : E D v v)
      (S : BlockTruths → CodataType decl.sorts decl.grades decl.levels decl.scope → Term 0 [] →
        ObsRel)
      (hS : ∀ B : BlockTruths, B.Respects E → ∀ T' ∈ decl.codataTypes,
        ∀ (ls' : List (Level 0)) (hI' : decl.AsMany qs ls' ps)
          (as' : InstanceArgs 0 [] decl.scope),
        E T'.name (.inst T'.name qs ls' ps as') (.inst T'.name qs ls' ps as') →
        DesRel sig ι n below .prop
          (fun i => ((T'.body hI.inst).nestAt decl.names i).map (B.leaf))
          ((T'.body hI.inst).substLevels hI'.levelSubst) as'.toSubst
          (S B T' (.inst T'.name qs ls' ps as')))
      (hr : ∀ B : BlockTruths, B.Respects E → ∀ T' ∈ decl.codataTypes, ∀ A, E T'.name A A →
        ∀ o₁ o₂, S B T' A o₁ o₂ ↔ S (B.restrict E) T' A o₁ o₂)
      (hb : ∀ B : BlockTruths, B.Respects E → ∀ T' ∈ decl.codataTypes,
        ∀ A A', E T'.name A A' → ∀ o₁ o₂, S B T' A o₁ o₂ ↔ S B T' A' o₁ o₂)
      (hm : Family.Mono E (CodataType.blockTruthStep decl.codataTypes S)) :
      PropRel sig ι n below v (CodataType.blockTruth decl.codataTypes E S D v)
  /-- `(ty_∼)`, for a type of `U_n`: the equality `t ∼.{U; l}_A u` at the level `n`, true when `t`
  and `u` are equal terms of `A`.
  RFC: `\mathsf{ty}_\sim` -/
  | equalityUniv {l : Level 0} {A t u w : Term 0 []} {R : TermRel}
      (hl : l.closedValue = n) (hA : Computesι sig ι A w) (hR : UnivRel sig ι n below w R) :
      PropRel sig ι n below (.equality .type l A t u) (R.computed sig ι t u)
  /-- `(ty_∼)`, for a proposition of `Ω_n`: the equality `t ∼.{Ω; l}_A u` of two proofs at the level
  `n`, true when the proposition `A` is.
  RFC: `\mathsf{ty}_\sim` -/
  | equalityProp {l : Level 0} {A t u w : Term 0 []} {b : Prop}
      (hl : l.closedValue = n) (hA : Computesι sig ι A w) (hP : PropRel sig ι n below w b) :
      PropRel sig ι n below (.equality .prop l A t u) b

/--
`ty(s_n)` for the telescopes: `Θ` is a closed telescope in the sort of the quality `s` at the level
`n`, the terms of whose entries are equal by `G`.
The entry at the position `i` has the nesting `rs i`, which gives, at each of its positions, the
relation of the terms of each closed instance of a type of a block, given rather than computed.
A telescope that is not the fields of a constructor has no position, `rs` being `fun _ => .plain`.
-/
inductive TelRel (sig : Signature) (ι : Interpretation) (n : Nat) (below : LevelRel.Below n) :
    Quality → (Nat → Nest NestLeaf) → {ps : List Parameter} → Telescope 0 [] ps →
      FieldsRel → Prop where
  /-- `(ty_Θε)`: the empty telescope.
  RFC: `\mathsf{ty}_{\Theta\varepsilon}` -/
  | nil {s : Quality} {rs : Nat → Nest NestLeaf} :
      TelRel sig ι n below s rs .nil FieldsRel.nil
  /-- `(ty_Θ,)`: a first type without position, that computes to a type of a sort that `s_n` bounds,
  whose terms are equal by `F`, and a rest that is a telescope for each term of it.
  RFC: `\mathsf{ty}_{\Theta,}` -/
  | cons {s : Quality} {rs : Nat → Nest NestLeaf} {q : Grade} {p : Parameter}
      {ps : List Parameter} {A v : Term 0 []} {Θ : Telescope 0 [.var] ps} {F : TermRel}
      (hA : Computesι sig ι A v) (hF : FieldRel sig ι n below s v F) (G : Term 0 [] → FieldsRel)
      (hG : ∀ a, F a a → TelRel sig ι n below s (fun i => rs (i + 1)) (Θ.subst₀ (Subst₀.single a))
        (G a))
      (hresp : ∀ a₁ a₂, F a₁ a₂ → ∀ ts us, G a₁ ts us ↔ G a₂ ts us) (hrs : rs 0 = .plain) :
      TelRel sig ι n below s rs (.cons q p A Θ) (FieldsRel.cons F G)
  /-- `(ty_Θλ)`: a first type whose nesting has a position, which is, at this nesting, a type of a
  sort that `s_n` bounds, whose terms are equal by `F`, and a rest that is the same telescope, with
  the same equality, for every term.
  RFC: `\mathsf{ty}_{\Theta\lambda}` -/
  | nested {s : Quality} {rs : Nat → Nest NestLeaf} {q : Grade} {p : Parameter}
      {ps : List Parameter} {A : Term 0 []} {Θ : Telescope 0 [.var] ps} {F : TermRel}
      (hrs : rs 0 ≠ .plain) (hF : NestRel sig ι n below s (rs 0) A F) (G : FieldsRel)
      (hG : ∀ a, TelRel sig ι n below s (fun i => rs (i + 1)) (Θ.subst₀ (Subst₀.single a)) G) :
      TelRel sig ι n below s rs (.cons q p A Θ) (FieldsRel.cons F fun _ => G)

/--
`ty(s_n)` for the destructors: the destructors `d̄`, at the closed substitution `θ` of their scope,
are in the sort of the quality `s` at the level `n`, and the abstractions for them are equal by `G`.
The destructors at the positions `i` where `rs i` is `.direct Y` are recursive, and their results
are equal by `Y` at the closed instance of their result type, given rather than computed.
The destructors at the positions `i` where `rs i` is an instance are nested, and their results are
equal by the relation that this nesting gives their result type, with the relations of its
positions given rather than computed.
The Lean carries the closed substitution of the scope of the destructors, rather than the closed
destructors `d̄[θ]` of the RFC, as the closed judgments of the contexts do, so that the substitution
of the destructors, their instance `d̄ⱼ[T]` at the arguments of the parameters and the sorts that
this instance records need no definition of their own.
RFC: `\mathsf{subst}_\theta.\bar d`
RFC: `\mathsf{inst}_{\bar d}`
-/
inductive DesRel (sig : Signature) (ι : Interpretation) (n : Nat) (below : LevelRel.Below n) :
    Quality → (Nat → Nest NestLeaf) → {Γ : Scope} → {ns : List Name} → Destructors 0 Γ ns →
      Subst 0 [] Γ → ObsRel → Prop where
  /-- `(ty_d̄ε)`: no destructor.
  RFC: `\mathsf{ty}_{\bar d\varepsilon}` -/
  | nil {s : Quality} {rs : Nat → Nest NestLeaf} {Γ : Scope} {θ : Subst 0 [] Γ} :
      DesRel sig ι n below s rs .nil @θ fun _ _ => True
  /-- `(ty_d̄|)`: a destructor `d : (Θ : κ̄ ⊢ B : κ_B ◀ ψ)` that is not recursive, whose arguments
  `Θ[θ]` are a telescope in `U_n` and whose result type `B[θ, t̄]` computes, at equal arguments
  `t̄`, to types of sorts of exactly the quality of `κ_B`, which the sort of this quality at the
  level `n` bounds, a quality that `s` bounds, followed by destructors in the sort for each
  abstraction for `d`.
  RFC: `\mathsf{ty}_{\bar d|}` -/
  | cons {s : Quality} {rs : Nat → Nest NestLeaf} {Γ : Scope} {d : Name} {ns : List Name}
      {ps : List Parameter} {p q : Grade}
      {Θ : Telescope 0 Γ ps} {κs : List (Universe 0)}
      {B : Term 0 (Γ.extend ps.length)} {ψ : ResultOwnership Grade ps.length}
      {κ : Universe 0} {ς : Grade}
      {ds : Destructors 0 (.secondOrder ps ψ :: Γ) ns} {θ : Subst 0 [] Γ} {SΘ : FieldsRel}
      (hΘ : TelRel sig ι n below .type (fun _ => .plain) (Θ.subst θ) SΘ) (F : Terms 0 [] → TermRel)
      (hB : ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms →
        ∃ v, Computesι sig ι (B.subst (Subst.append θ ts.toSubst)) v)
      (hF : ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms → ∀ v,
        Computesι sig ι (B.subst (Subst.append θ ts.toSubst)) v →
        FieldRel sig ι n below κ.quality v (F ts.terms)) (hκ : κ.quality ≤ s)
      (hBresp : ∀ ts us, SΘ ts us → ∀ t u, F ts t u ↔ F us t u)
      (G : Term 0 (Scope.extend [] ps.length) → ObsRel)
      (hG : ∀ f, AbstractionRel SΘ F f f →
        DesRel sig ι n below s (fun i => rs (i + 1)) ds (Subst.snoc θ f) (G f))
      (hresp : ∀ f₁ f₂, AbstractionRel SΘ F f₁ f₂ → ∀ o₁ o₂, G f₁ o₁ o₂ ↔ G f₂ o₁ o₂)
      (hrs : rs 0 = .plain)
      (hκB : ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms → ∀ v,
        Computesι sig ι (B.subst (Subst.append θ ts.toSubst)) v →
          ∃ k, v.IsTypeOfSort sig κ.quality k) :
      DesRel sig ι n below s rs (.cons (d := d) p q ς Θ κs B κ ψ ds) @θ fun o₁ o₂ =>
        AbstractionRel SΘ F (o₁ d ps) (o₂ d ps) ∧ G (o₁ d ps) o₁ o₂
  /-- `(ty_d̄rec)`: a recursive destructor `d : (Θ : κ̄ ⊢ B : κ_B ◀ ψ)`, whose arguments `Θ[θ]` are
  a telescope in `U_n` and whose results are equal, at equal arguments `t̄`, by the relation that
  `rs` gives it at the instance `B[θ, t̄]`, followed by destructors in the sort that do not depend
  on `d`.
  RFC: `\mathsf{ty}_{\bar d\mathsf{rec}}` -/
  | recursive {s : Quality} {rs : Nat → Nest NestLeaf} {Γ : Scope} {d : Name} {ns : List Name}
      {ps : List Parameter} {p q : Grade}
      {Θ : Telescope 0 Γ ps} {κs : List (Universe 0)}
      {B : Term 0 (Γ.extend ps.length)} {ψ : ResultOwnership Grade ps.length}
      {κ : Universe 0} {ς : Grade}
      {ds : Destructors 0 (.secondOrder ps ψ :: Γ) ns} {θ : Subst 0 [] Γ} {SΘ : FieldsRel}
      {Y : NestLeaf} (hrs : rs 0 = .direct Y)
      (hΘ : TelRel sig ι n below .type (fun _ => .plain) (Θ.subst θ) SΘ) (F : Terms 0 [] → TermRel)
      (hF : ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms →
        ∀ t u, F ts.terms t u ↔ Y (B.subst (Subst.append θ ts.toSubst)) t u)
      (hBresp : ∀ ts us, SΘ ts us → ∀ t u, F ts t u ↔ F us t u) (G : ObsRel)
      (hG : ∀ f, DesRel sig ι n below s (fun i => rs (i + 1)) ds (Subst.snoc θ f) G) :
      DesRel sig ι n below s rs (.cons (d := d) p q ς Θ κs B κ ψ ds) @θ fun o₁ o₂ =>
        AbstractionRel SΘ F (o₁ d ps) (o₂ d ps) ∧ G o₁ o₂
  /-- A nested destructor `d : (Θ : κ̄ ⊢ B : κ_B ◀ ψ)`, whose result type holds instances of the
  types of the block below declared types, whose arguments `Θ[θ]` are a telescope in `U_n` and whose
  results are equal, at equal arguments `t̄`, by the relation of `B[θ, t̄]` at the nesting that `rs`
  gives it, a type of a sort that `s_n` bounds, followed by destructors in the sort that do not
  depend on `d`.
  RFC: `\mathsf{ty}_{\bar d\lambda}` -/
  | nested {s : Quality} {rs : Nat → Nest NestLeaf} {Γ : Scope} {d : Name} {ns : List Name}
      {ps : List Parameter} {p q : Grade}
      {Θ : Telescope 0 Γ ps} {κs : List (Universe 0)}
      {B : Term 0 (Γ.extend ps.length)} {ψ : ResultOwnership Grade ps.length}
      {κ : Universe 0} {ς : Grade}
      {ds : Destructors 0 (.secondOrder ps ψ :: Γ) ns} {θ : Subst 0 [] Γ} {SΘ : FieldsRel}
      {νs : List (Nest NestLeaf)} (hrs : rs 0 = .inst νs)
      (hΘ : TelRel sig ι n below .type (fun _ => .plain) (Θ.subst θ) SΘ) (F : Terms 0 [] → TermRel)
      (hF : ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms →
        NestRel sig ι n below s (rs 0) (B.subst (Subst.append θ ts.toSubst)) (F ts.terms))
      (hBresp : ∀ ts us, SΘ ts us → ∀ t u, F ts t u ↔ F us t u) (G : ObsRel)
      (hG : ∀ f, DesRel sig ι n below s (fun i => rs (i + 1)) ds (Subst.snoc θ f) G) :
      DesRel sig ι n below s rs (.cons (d := d) p q ς Θ κs B κ ψ ds) @θ fun o₁ o₂ =>
        AbstractionRel SΘ F (o₁ d ps) (o₂ d ps) ∧ G o₁ o₂

/--
The canonical type `v` of a field is a type of a sort that the sort of the quality `s` at the level
`n` bounds, whose closed terms are equal by `F`.
It is `(ty_⇓)` read at every sort `κ₁` that the sort bounds, which the formulas write
`∃ κ₁ ≼ s_n. (v, F) ∈ ty_⇓(κ₁)`, rather than `ty_⇓(s_n)` alone, which `(ty_∼)` reads without the
bound.
RFC: `\mathsf{ty}_\Downarrow`
-/
inductive FieldRel (sig : Signature) (ι : Interpretation) (n : Nat) (below : LevelRel.Below n) :
    Quality → Term 0 [] → TermRel → Prop where
  /-- A type of `U_n`. -/
  | univ {s : Quality} {v : Term 0 []} {R : TermRel} (hs : s = .type)
      (h : UnivRel sig ι n below v R) :
      FieldRel sig ι n below s v (R.computed sig ι)
  /-- A type of `U_m`, for `m < n`. -/
  | univBelow {s : Quality} {v : Term 0 []} {R : TermRel} (hs : s = .type) (m : Nat) (hm : m < n)
      (h : (below m hm).univ v R) : FieldRel sig ι n below s v (R.computed sig ι)
  /-- A proposition of `Ω_n`. -/
  | prop {s : Quality} {v : Term 0 []} {b : Prop} (h : PropRel sig ι n below v b) :
      FieldRel sig ι n below s v fun _ _ => b
  /-- A proposition of `Ω_m`, for `m < n`. -/
  | propBelow {s : Quality} {v : Term 0 []} {b : Prop} (m : Nat) (hm : m < n)
      (h : (below m hm).prop v b) :
      FieldRel sig ι n below s v fun _ _ => b

/--
`ty(s_n)[λ]`: the closed type `A`, whose nesting is `λ`, is a type of a sort that the sort of the
quality `s` at the level `n` bounds, whose closed terms are equal by `F`, where the nesting gives,
at each of its positions, the relation of the terms of each closed instance of a type of a block,
given rather than computed.
-/
inductive NestRel (sig : Signature) (ι : Interpretation) (n : Nat) (below : LevelRel.Below n) :
    Quality → Nest NestLeaf → Term 0 [] → TermRel → Prop where
  /-- `(ty_λ⊥)`: a type without position, which computes to a type of a sort that `s_n` bounds.
  RFC: `\mathsf{ty}_{\lambda\bot}` -/
  | plain {s : Quality} {A v : Term 0 []} {F : TermRel} (hA : Computesι sig ι A v)
      (hF : FieldRel sig ι n below s v F) : NestRel sig ι n below s .plain A F
  /-- `(ty_λT)`: an instance `A` of a type of the block, whose sort `κ[A]`, read in the signature,
  is of the quality `s`, and whose terms are equal by the relation that the nesting gives it at
  `A`.
  RFC: `\mathsf{ty}_{\lambda T}` -/
  | direct {s : Quality} {Y : NestLeaf} {A : Term 0 []} (hs : ∃ k, A.IsTypeOfSort sig s k) :
      NestRel sig ι n below s (.direct Y) A (Y A)
  /-- `(ty_λD)`: an instance of a codata type of the signature that the constraint of its block
  admits, in a universe of types that `U_n` bounds, whose canonical terms are equal by `(eq_ν)`, as
  `(ty_d)` gives them, with the destructors of its block read at the nestings `λ̄` of the arguments
  of its parameters as well as at the positions of the block.
  The instance may live below `U_n`, when no result of its destructors holds the parameters whose
  arguments have positions, and its destructors are then read in `U_n`, which bounds what its own
  universe bounds.
  RFC: `\mathsf{ty}_{\lambda D}` -/
  | codata {s : Quality} {decl : TypeDeclaration} {D : Name}
      {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls : List (Level 0)} {ps : List Grade} {as : InstanceArgs 0 [] decl.scope}
      {A : Term 0 []} {νs : List (Nest NestLeaf)}
      (h : sig.HasCodataType D decl T) (hI : decl.AsMany qs ls ps)
      (hA : A = .inst D qs ls ps as) (hadm : decl.constraint hI.inst) (hs : s = .type)
      (hκ : hI.sort.quality = .type)
      (hn : hI.sort.level.closedValue ≤ n)
      (E : IndexRel (Term 0 [])) (hE : decl.IndexData qs ls ps E) (hA₀ : E D A A)
      (S : BlockFamily → CodataType decl.sorts decl.grades decl.levels decl.scope → Term 0 [] →
        ObsRel)
      (hS : ∀ X : BlockFamily, X.Respects E → ∀ T' ∈ decl.codataTypes,
        ∀ (ls' : List (Level 0)) (hI' : decl.AsMany qs ls' ps)
          (as' : InstanceArgs 0 [] decl.scope),
        E T'.name (.inst T'.name qs ls' ps as') (.inst T'.name qs ls' ps as') →
        NestDesRel sig ι n below .type (Nest.marks decl.names (X.leaf sig ι)) (Nesting.ofArgs νs)
          ((T'.body hI.inst).substLevels hI'.levelSubst) as'.toSubst
          (S X T' (.inst T'.name qs ls' ps as')))
      (hr : ∀ X : BlockFamily, X.Respects E → ∀ T' ∈ decl.codataTypes, ∀ A', E T'.name A' A' →
        ∀ o₁ o₂, S X T' A' o₁ o₂ ↔ S (X.restrict E) T' A' o₁ o₂)
      (hb : ∀ X : BlockFamily, X.Respects E → ∀ T' ∈ decl.codataTypes,
        ∀ A₁ A₂, E T'.name A₁ A₂ → ∀ o₁ o₂, S X T' A₁ o₁ o₂ ↔ S X T' A₂ o₁ o₂)
      (hm : Family.Mono E (CodataType.blockStep sig decl.codataTypes S)) :
      NestRel sig ι n below s (.inst νs) A
        ((CodataType.blockRel sig decl.codataTypes E S D A).computed sig ι)
  /-- `(ty_λDΩ)`: an instance of a codata type of the signature that the constraint of its block
  admits, in a universe of propositions that `Ω_n` bounds, whose truth is `(true_ν)`, as `(ty_dΩ)`
  gives it, with the destructors of its block read at the nestings `λ̄` of the arguments of its
  parameters as well as at the positions of the block.
  RFC: `\mathsf{ty}_{\lambda D\Omega}` -/
  | codataProp {s : Quality} {decl : TypeDeclaration} {D : Name}
      {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls : List (Level 0)} {ps : List Grade} {as : InstanceArgs 0 [] decl.scope}
      {A : Term 0 []} {νs : List (Nest NestLeaf)}
      (h : sig.HasCodataType D decl T) (hI : decl.AsMany qs ls ps)
      (hA : A = .inst D qs ls ps as) (hadm : decl.constraint hI.inst)
      (hκ : hI.sort.quality = .prop)
      (hn : hI.sort.level.closedValue ≤ n)
      (E : IndexRel (Term 0 [])) (hE : decl.IndexData qs ls ps E) (hA₀ : E D A A)
      (S : BlockTruths → CodataType decl.sorts decl.grades decl.levels decl.scope → Term 0 [] →
        ObsRel)
      (hS : ∀ B : BlockTruths, B.Respects E → ∀ T' ∈ decl.codataTypes,
        ∀ (ls' : List (Level 0)) (hI' : decl.AsMany qs ls' ps)
          (as' : InstanceArgs 0 [] decl.scope),
        E T'.name (.inst T'.name qs ls' ps as') (.inst T'.name qs ls' ps as') →
        NestDesRel sig ι n below .prop (Nest.marks decl.names B.leaf) (Nesting.ofArgs νs)
          ((T'.body hI.inst).substLevels hI'.levelSubst) as'.toSubst
          (S B T' (.inst T'.name qs ls' ps as')))
      (hr : ∀ B : BlockTruths, B.Respects E → ∀ T' ∈ decl.codataTypes, ∀ A', E T'.name A' A' →
        ∀ o₁ o₂, S B T' A' o₁ o₂ ↔ S (B.restrict E) T' A' o₁ o₂)
      (hb : ∀ B : BlockTruths, B.Respects E → ∀ T' ∈ decl.codataTypes,
        ∀ A₁ A₂, E T'.name A₁ A₂ → ∀ o₁ o₂, S B T' A₁ o₁ o₂ ↔ S B T' A₂ o₁ o₂)
      (hm : Family.Mono E (CodataType.blockTruthStep decl.codataTypes S)) :
      NestRel sig ι n below s (.inst νs) A fun _ _ => CodataType.blockTruth decl.codataTypes E S D A
  /-- An instance of a data type of the signature that the constraint of its block admits, in a
  universe of types that `U_n` bounds, whose canonical terms are equal by `(eq_μ)`, as `(ty_D)`
  gives them, with the fields of the constructors of its block read at the nestings `λ̄` of the
  arguments of its parameters as well as at the positions of the block.
  RFC: `\mathsf{ty}_{\lambda\mu}` -/
  | data {s : Quality} {decl : TypeDeclaration} {D : Name}
      {T : DataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls : List (Level 0)} {ps : List Grade} {as : InstanceArgs 0 [] decl.scope}
      {A : Term 0 []} {νs : List (Nest NestLeaf)}
      (h : sig.HasDataType D decl T) (hI : decl.AsMany qs ls ps)
      (hA : A = .inst D qs ls ps as) (hadm : decl.constraint hI.inst) (hs : s = .type)
      (hκ : hI.sort.quality = .type)
      (hn : hI.sort.level.closedValue ≤ n)
      (E : IndexRel (Term 0 [])) (hE : decl.IndexData qs ls ps E) (hA₀ : E D A A)
      (S : BlockFamily → Constructor decl.sorts decl.grades decl.levels decl.scope → Term 0 [] →
        FieldsRel)
      (hS : ∀ X : BlockFamily, X.Respects E → ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors,
        ∀ (ls' : List (Level 0)) (hI' : decl.AsMany qs ls' ps)
          (as' : InstanceArgs 0 [] decl.scope),
        E T'.name (.inst T'.name qs ls' ps as') (.inst T'.name qs ls' ps as') →
        TelRel sig ι n below .type
          ((c.fields hI.inst).nestInAt (Nest.marks decl.names (X.leaf sig ι))
            (Nesting.ofArgs νs))
          (c.fieldsAt hI.inst hI'.levelSubst as') (S X c (.inst T'.name qs ls' ps as')))
      (hr : ∀ X : BlockFamily, X.Respects E → ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors,
        ∀ A', E T'.name A' A' → ∀ ts us, S X c A' ts us ↔ S (X.restrict E) c A' ts us)
      (hb : ∀ X : BlockFamily, X.Respects E → ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors,
        ∀ A₁ A₂, E T'.name A₁ A₂ → ∀ ts us, S X c A₁ ts us ↔ S X c A₂ ts us)
      (hm : Family.Mono E (DataType.blockStep decl.dataTypes S)) :
      NestRel sig ι n below s (.inst νs) A
        ((DataType.blockRel decl.dataTypes E S D A).computed sig ι)
  /-- An instance of a data type of the signature that the constraint of its block admits, in a
  universe of propositions that `Ω_n` bounds, whose truth is `(true_μ)`, as `(ty_DΩ)` gives it, with
  the fields of the constructors of its block read at the nestings `λ̄` of the arguments of its
  parameters as well as at the positions of the block.
  RFC: `\mathsf{ty}_{\lambda\mu\Omega}` -/
  | dataProp {s : Quality} {decl : TypeDeclaration} {D : Name}
      {T : DataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls : List (Level 0)} {ps : List Grade} {as : InstanceArgs 0 [] decl.scope}
      {A : Term 0 []} {νs : List (Nest NestLeaf)}
      (h : sig.HasDataType D decl T) (hI : decl.AsMany qs ls ps)
      (hA : A = .inst D qs ls ps as) (hadm : decl.constraint hI.inst)
      (hκ : hI.sort.quality = .prop)
      (hn : hI.sort.level.closedValue ≤ n)
      (E : IndexRel (Term 0 [])) (hE : decl.IndexData qs ls ps E) (hA₀ : E D A A)
      (S : BlockTruths → Constructor decl.sorts decl.grades decl.levels decl.scope → Term 0 [] →
        FieldsRel)
      (hS : ∀ B : BlockTruths, B.Respects E → ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors,
        ∀ (ls' : List (Level 0)) (hI' : decl.AsMany qs ls' ps)
          (as' : InstanceArgs 0 [] decl.scope),
        E T'.name (.inst T'.name qs ls' ps as') (.inst T'.name qs ls' ps as') →
        TelRel sig ι n below .prop
          ((c.fields hI.inst).nestInAt (Nest.marks decl.names B.leaf) (Nesting.ofArgs νs))
          (c.fieldsAt hI.inst hI'.levelSubst as') (S B c (.inst T'.name qs ls' ps as')))
      (hr : ∀ B : BlockTruths, B.Respects E → ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors,
        ∀ A', E T'.name A' A' → ∀ ts us, S B c A' ts us ↔ S (B.restrict E) c A' ts us)
      (hb : ∀ B : BlockTruths, B.Respects E → ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors,
        ∀ A₁ A₂, E T'.name A₁ A₂ → ∀ ts us, S B c A₁ ts us ↔ S B c A₂ ts us)
      (hm : Family.Mono E (DataType.blockTruthStep decl.dataTypes S)) :
      NestRel sig ι n below s (.inst νs) A fun _ _ => DataType.blockTruth decl.dataTypes E S D A

/--
`ty(s_n)[Λ]` for the destructors: the destructors `d̄`, at the closed substitution `θ` of their
scope, are in the sort of the quality `s` at the level `n`, and the abstractions for them are equal
by `G`, where `mark` gives the types of the block what their positions hold and `Λ` the nestings of
the variables of their scope, those of the arguments of the parameters.
The destructors after a destructor whose result has a position do not depend on it, as those after a
recursive destructor, since the relations given at the positions are any relations: an abstraction
that the equality of the result relates to another need not be related to itself, and the
destructors after it would have no equality at it.
-/
inductive NestDesRel (sig : Signature) (ι : Interpretation) (n : Nat) (below : LevelRel.Below n) :
    Quality → (Name → Option NestLeaf) → {Γ : Scope} → Nesting NestLeaf Γ → {ns : List Name} →
      Destructors 0 Γ ns → Subst 0 [] Γ → ObsRel → Prop where
  /-- `(ty_λε)`: no destructor.
  RFC: `\mathsf{ty}_{\lambda\varepsilon}` -/
  | nil {s : Quality} {mark : Name → Option NestLeaf} {Γ : Scope} {ν : Nesting NestLeaf Γ}
      {θ : Subst 0 [] Γ} :
      NestDesRel sig ι n below s mark @ν .nil @θ fun _ _ => True
  /-- `(ty_λ|)`: a destructor `d : (Θ : κ̄ ⊢ B : κ_B ◀ ψ)` whose result has no position, whose
  arguments `Θ[θ]` are a telescope in `U_n` and whose result type `B[θ, t̄]` computes, at equal
  arguments `t̄`, to types of sorts of exactly the quality of `κ_B`, which the sort of this quality
  at the level `n` bounds, a quality that `s` bounds, followed by destructors in the sort for each
  abstraction for `d`.
  RFC: `\mathsf{ty}_{\lambda|}` -/
  | cons {s : Quality} {mark : Name → Option NestLeaf} {Γ : Scope} {ν : Nesting NestLeaf Γ}
      {d : Name} {ns : List Name}
      {ps : List Parameter} {p q : Grade}
      {Θ : Telescope 0 Γ ps} {κs : List (Universe 0)}
      {B : Term 0 (Γ.extend ps.length)} {ψ : ResultOwnership Grade ps.length}
      {κ : Universe 0} {ς : Grade}
      {ds : Destructors 0 (.secondOrder ps ψ :: Γ) ns} {θ : Subst 0 [] Γ} {SΘ : FieldsRel}
      (hν : B.nest mark (Nesting.liftN ps.length @ν) = .plain)
      (hΘ : TelRel sig ι n below .type (fun _ => .plain) (Θ.subst θ) SΘ) (F : Terms 0 [] → TermRel)
      (hF : ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms →
        NestRel sig ι n below κ.quality .plain (B.subst (Subst.append θ ts.toSubst))
          (F ts.terms)) (hκ : κ.quality ≤ s)
      (hBresp : ∀ ts us, SΘ ts us → ∀ t u, F ts t u ↔ F us t u)
      (G : Term 0 (Scope.extend [] ps.length) → ObsRel)
      (hG : ∀ f, AbstractionRel SΘ F f f →
        NestDesRel sig ι n below s mark (Nesting.lift @ν) ds (Subst.snoc θ f) (G f))
      (hresp : ∀ f₁ f₂, AbstractionRel SΘ F f₁ f₂ → ∀ o₁ o₂, G f₁ o₁ o₂ ↔ G f₂ o₁ o₂)
      (hκB : ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms → ∀ v,
        Computesι sig ι (B.subst (Subst.append θ ts.toSubst)) v →
          ∃ k, v.IsTypeOfSort sig κ.quality k) :
      NestDesRel sig ι n below s mark @ν (.cons (d := d) p q ς Θ κs B κ ψ ds) @θ fun o₁ o₂ =>
        AbstractionRel SΘ F (o₁ d ps) (o₂ d ps) ∧ G (o₁ d ps) o₁ o₂
  /-- `(ty_λ|λ)`: a destructor `d : (Θ : κ̄ ⊢ B : κ_B ◀ ψ)` whose result has a position, whose
  arguments `Θ[θ]` are a telescope in `U_n` and whose result type `B[θ, t̄]` is, at equal arguments
  `t̄`, a type whose sort `κ[B[θ, t̄]]`, read in the signature, is of the quality of `κ_B`, and, at
  the nesting of `B`, a type of a sort that the sort of the quality of `κ_B` at the level `n`
  bounds, a quality that `s` bounds, followed by destructors in the sort that do not depend on `d`.
  A recursive destructor, whose result is an instance of a type of the block, is one of them: the
  nesting of its result is the position that `mark` gives the type, and its results are equal by
  the relation of this position at the instance `B[θ, t̄]`, by `(ty_λT)`.
  RFC: `\mathsf{ty}_{\lambda|\lambda}` -/
  | nested {s : Quality} {mark : Name → Option NestLeaf} {Γ : Scope} {ν : Nesting NestLeaf Γ}
      {d : Name} {ns : List Name}
      {ps : List Parameter} {p q : Grade}
      {Θ : Telescope 0 Γ ps} {κs : List (Universe 0)}
      {B : Term 0 (Γ.extend ps.length)} {ψ : ResultOwnership Grade ps.length}
      {κ : Universe 0} {ς : Grade}
      {ds : Destructors 0 (.secondOrder ps ψ :: Γ) ns} {θ : Subst 0 [] Γ} {SΘ : FieldsRel}
      (hν : B.nest mark (Nesting.liftN ps.length @ν) ≠ .plain)
      (hΘ : TelRel sig ι n below .type (fun _ => .plain) (Θ.subst θ) SΘ) (F : Terms 0 [] → TermRel)
      (hF : ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms →
        NestRel sig ι n below κ.quality (B.nest mark (Nesting.liftN ps.length @ν))
          (B.subst (Subst.append θ ts.toSubst)) (F ts.terms)) (hκ : κ.quality ≤ s)
      (hBresp : ∀ ts us, SΘ ts us → ∀ t u, F ts t u ↔ F us t u) (G : ObsRel)
      (hG : ∀ f, NestDesRel sig ι n below s mark (Nesting.lift @ν) ds (Subst.snoc θ f) G)
      (hκB : ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms →
        ∃ k, (B.subst (Subst.append θ ts.toSubst)).IsTypeOfSort sig κ.quality k) :
      NestDesRel sig ι n below s mark @ν (.cons (d := d) p q ς Θ κs B κ ψ ds) @θ fun o₁ o₂ =>
        AbstractionRel SΘ F (o₁ d ps) (o₂ d ps) ∧ G o₁ o₂

end

end Sic.Core
