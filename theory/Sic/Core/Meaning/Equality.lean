module

public import Sic.Core.Evaluation
public import Sic.Core.Meaning.Interpretation
public import Sic.Core.Syntax.LevelEquiv

/-!
# Equality of the Canonical Terms

This module defines the equality of the canonical terms of the closed canonical types of annex 21 of
RFC 36, by the graphs of the relations of the sorts of each level.
A closed canonical type is known by the equality of its canonical terms, a partial equivalence
relation `eq(v)`, which the sorts, the data types and the codata types give: the universe `U_n` has
the types of the level below it as terms, equal when they have the same equality of terms and, for
each program, the same relation of run time, the universe of propositions `Ω_n` has the propositions
of the level below it, equal when they have the same truth, an instance of a data type has its
constructors, equal when they are the same constructor with equal fields, and an instance of a
codata type has its corecursors, equal when their observations at equal arguments are equal, as the
partial equivalence relations of the types of functions relate the functions.
A proposition declared as a data type is true when one of its constructors has terms for its fields,
one declared as a codata type when each of its destructors has a result, and an equality
`t ∼.{s; l}_A u` when `A` is a type of the sort of the quality `s` at the level of `l` whose
equality of terms relates `t` and `u`.

The universes are defined one level after the other, and at each level by a least relation, which
gives each type of the level together with the equality of its terms: this induction-recursion is
encoded by its graph, an inductive relation between a type and the equality of its terms, as the
formalization of the logical relation by Pujet encodes its own, [`_⊩LR_▸_▸_▸_`][Pujet].
The graph gives one type at a time, rather than two equal types, and two types are equal when they
have the same equality of terms, so that the fields of a constructor, whose types depend on the
fields before them, need only the condition that equal fields before them give the same equality of
terms, as the partial equivalence relations of the types of functions do.
The fields of an instance in `U_n` have types of `U_n` or of a sort below it, so that the graph of a
level is given by the relations of all the levels below it, defined before it.
The levels of a closed term need not be numerals, since an instance of a definition may give `l ⊔ 0`
to its body, so that the sorts and the instances are related by the values of their levels.
Each level also gives each of its types a relation of run time, which
`Sic/Core/Meaning/RunTime.lean` defines on the graph of the same level, so that the relations of a
level, `LevelRel`, gather the three of them.

A type below which the types of a block are nested, such as a type of functions to a type of the
block, has no equality before the block does: its equality is given from the relations of these
types, by the graph of the nestings, which follows the nesting of the type, read once on the
declaration, and takes the given relations at its positions.

The graph of Pujet relates a type in a context to three relations, the equality of the types, the
terms and their equality, by the typed reduction, at two levels, and has the universe of the level
below, the natural numbers, the types of functions, quantified over the weakenings of the context,
the neutral types, and the types of the level below, embedded in the level.
The graph here relates a closed canonical type to the equality of its terms alone, at every level:
its terms are those that the equality relates to themselves, and two types are equal when they have
the same equality of terms.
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

/-- The closed instance of a type of a block and the relation given for its terms, which a nesting
holds at each of its positions. -/
abbrev NestLeaf : Type := Term 0 [] × TermRel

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

/-- `(eq_μ)`: the equality of the canonical terms of the instances of the data types `Ts` of a
block, the least relations closed under `(eq_c)`, where the equality `G R c` of the terms of the
fields of each constructor `c` relates its recursive fields by the relations `R`.
RFC: `\mathsf{eq}_\mu` -/
def DataType.blockRel {j g k : Nat} {Δ : Scope} (Ts : List (DataType j g k Δ))
    (G : (Name → TermRel) → Constructor j g k Δ → FieldsRel) (D : Name) : TermRel :=
  fun v w => ∀ R : Name → TermRel,
    (∀ T ∈ Ts, ∀ v w, T.ctorRel T.name (G R) v w → R T.name v w) → R D v w

/-- `(true_μ)`: the truth of the propositions declared as the data types `Ts` of a block, the least
truths closed under `(true_D)`, where the equality `G b c` of the terms of the fields of each
constructor `c` reads the truths `b` of its recursive fields.
RFC: `\mathsf{true}_\mu` -/
def DataType.blockTruth {j g k : Nat} {Δ : Scope} (Ts : List (DataType j g k Δ))
    (G : (Name → Prop) → Constructor j g k Δ → FieldsRel) (D : Name) : Prop :=
  ∀ b : Name → Prop, (∀ T ∈ Ts, T.truth (G b) → b T.name) → b D

/-- Closed abstractions, one for each destructor, found by its name and the parameters of its
arguments: the observations of a closed term of a codata type, or what the destructors of the type
relate. -/
abbrev Observations : Type := Name → (ps : List Parameter) → Term 0 (Scope.extend [] ps.length)

/-- A relation between closed abstractions for the destructors of a codata type. -/
abbrev ObsRel : Type := Observations → Observations → Prop

/-- The closed term `v` is a corecursor of the declared type `D`, whose observations at the instance
it carries are `o`. -/
def Term.CorecObservations (D : Name) (v : Term 0 []) (o : Observations) : Prop :=
  ∃ (r : Grade) (qs : List Quality) (ls : List (Level 0)) (ps : List Grade) (Δ : Scope)
    (as : InstanceArgs 0 [] Δ) (ss : Terms 0 []) (Ss : States 0 []) (gs : DestructorBranches 0 []),
    v = .corec r D qs ls ps as ss Ss gs ∧ o = v.observation D qs ls ps as

/-- `(eq_d)`: the equality of the canonical terms of an instance of the codata type named `D`, given
the equality `G` of the abstractions for its destructors.
The instance that a corecursor carries only determines the type of the term, as for `(eq_c)`.
RFC: `\mathsf{eq}_d` -/
def corecRel (D : Name) (G : ObsRel) : TermRel :=
  fun v w => ∃ o₁ o₂, v.CorecObservations D o₁ ∧ w.CorecObservations D o₂ ∧ G o₁ o₂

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

/-- `(eq_ν)`: the equality of the canonical terms of the instances of the codata types `Ts` of a
block, the greatest relations consistent with `(eq_d)`, where the equality `G R T` of the
destructors of each type `T` relates the results of its recursive destructors by the relations `R`.
RFC: `\mathsf{eq}_\nu` -/
def CodataType.blockRel {j g k : Nat} {Δ : Scope} (Ts : List (CodataType j g k Δ))
    (G : (Name → TermRel) → CodataType j g k Δ → ObsRel) (D : Name) : TermRel :=
  fun v w => ∃ R : Name → TermRel,
    (∀ T ∈ Ts, ∀ v w, R T.name v w → corecRel T.name (G R T) v w) ∧ R D v w

/-- `(true_ν)`: the truth of the propositions declared as the codata types `Ts` of a block, the
greatest truths consistent with `(true_d)`, where the equality `G b T` of the destructors of each
type `T` reads the truths `b` of its recursive destructors.
RFC: `\mathsf{true}_\nu` -/
def CodataType.blockTruth {j g k : Nat} {Δ : Scope} (Ts : List (CodataType j g k Δ))
    (G : (Name → Prop) → CodataType j g k Δ → ObsRel) (D : Name) : Prop :=
  ∃ b : Name → Prop, (∀ T ∈ Ts, b T.name → (G b T).truth) ∧ b D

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
      (hD : D ∈ decl.names) (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
      (hl : ls.length = decl.levels)
      (hv : v = .inst D qs ls ps as) :
      Term.IsTypeOfSort sig v
        (decl.sortAt hqp.inst (ls.getFin hl)).quality
        (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
  /-- An equality `t ∼.{s; l}_A u`, a proposition of `Ω_⟦l⟧`. -/
  | equality (s : Quality) {l : Level 0} {A t u : Term 0 []} (hv : v = .equality s l A t u) :
      Term.IsTypeOfSort sig v .prop l.closedValue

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
  they have the same equality of their terms and the same relations of run time.
  RFC: `\mathsf{ty}_U` -/
  | univ {l : Level 0} {k : Nat} (hl : l.closedValue = k) (hk : k + 1 = n) :
      UnivRel sig ι n below (.sort ⟨.type, l⟩) fun A B =>
        (∃ R, (below k (hk ▸ Nat.lt_succ_self k)).univ A R ∧
          (below k (hk ▸ Nat.lt_succ_self k)).univ B R) ∧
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
  equal by `(eq_μ)`, when the fields of the constructors of its block are telescopes in `U_n`
  whatever the relations given at their positions.
  RFC: `\mathsf{ty}_D` -/
  | data {decl : TypeDeclaration} {D : Name}
      {T : DataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls : List (Level 0)} {ps : List Grade} {as : InstanceArgs 0 [] decl.scope} {v : Term 0 []}
      (h : sig.HasDataType D decl T) (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
      (hl : ls.length = decl.levels)
      (hv : v = .inst D qs ls ps as)
      (hs : (decl.sortAt hqp.inst (ls.getFin hl)).quality = .type)
      (hn : (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue = n)
      (S : (Name → TermRel) → Constructor decl.sorts decl.grades decl.levels decl.scope → FieldsRel)
      (hS : ∀ X, ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors,
        TelRel sig ι n below .type
          (fun i => ((c.fields hqp.inst).nestAt decl.names i).map
            fun D' => (.inst D' qs ls ps as, (X D').computed sig ι))
          (c.fieldsAt hqp.inst (ls.getFin hl) as) (S X c)) :
      UnivRel sig ι n below v (DataType.blockRel decl.dataTypes S D)
  /-- `(ty_d)`: an instance of a codata type of the signature in `U_n`, whose canonical terms are
  equal by `(eq_ν)`, when the destructors of its block are in `U_n` whatever the relations given at
  their recursive destructors.
  RFC: `\mathsf{ty}_d` -/
  | codata {decl : TypeDeclaration} {D : Name}
      {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls : List (Level 0)} {ps : List Grade} {as : InstanceArgs 0 [] decl.scope} {v : Term 0 []}
      (h : sig.HasCodataType D decl T) (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
      (hl : ls.length = decl.levels)
      (hv : v = .inst D qs ls ps as)
      (hs : (decl.sortAt hqp.inst (ls.getFin hl)).quality = .type)
      (hn : (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue = n)
      (S : (Name → TermRel) → CodataType decl.sorts decl.grades decl.levels decl.scope → ObsRel)
      (hS : ∀ X, ∀ T' ∈ decl.codataTypes,
        DesRel sig ι n below .type
          (fun i => ((T'.body hqp.inst).recursionAt decl.names i).map
            fun D' => (X D').computed sig ι)
          ((T'.body hqp.inst).substLevels (ls.getFin hl)) as.toSubst (S X T')) :
      UnivRel sig ι n below v (CodataType.blockRel decl.codataTypes S D)

/--
`ty(Ω_n)`: the propositions of `Ω_n`, with their truths, given the relations `below` of the levels
below `n`.
-/
inductive PropRel (sig : Signature) (ι : Interpretation) (n : Nat) (below : LevelRel.Below n) :
    Term 0 [] → Prop → Prop where
  /-- `(ty_DΩ)`: an instance of a data type of the signature in `Ω_n`, whose truth is `(true_μ)`,
  when the fields of the constructors of its block are telescopes in `Ω_n` whatever the truths given
  at their positions.
  RFC: `\mathsf{ty}_{D\Omega}` -/
  | data {decl : TypeDeclaration} {D : Name}
      {T : DataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls : List (Level 0)} {ps : List Grade} {as : InstanceArgs 0 [] decl.scope} {v : Term 0 []}
      (h : sig.HasDataType D decl T) (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
      (hl : ls.length = decl.levels)
      (hv : v = .inst D qs ls ps as)
      (hs : (decl.sortAt hqp.inst (ls.getFin hl)).quality = .prop)
      (hn : (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue = n)
      (S : (Name → Prop) → Constructor decl.sorts decl.grades decl.levels decl.scope → FieldsRel)
      (hS : ∀ B, ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors,
        TelRel sig ι n below .prop
          (fun i => ((c.fields hqp.inst).nestAt decl.names i).map
            fun D' => (.inst D' qs ls ps as, fun _ _ => B D'))
          (c.fieldsAt hqp.inst (ls.getFin hl) as) (S B c)) :
      PropRel sig ι n below v (DataType.blockTruth decl.dataTypes S D)
  /-- `(ty_dΩ)`: an instance of a codata type of the signature in `Ω_n`, whose truth is `(true_ν)`,
  when the destructors of its block are in `Ω_n` whatever the truths given at their recursive
  destructors.
  RFC: `\mathsf{ty}_{d\Omega}` -/
  | codata {decl : TypeDeclaration} {D : Name}
      {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls : List (Level 0)} {ps : List Grade} {as : InstanceArgs 0 [] decl.scope} {v : Term 0 []}
      (h : sig.HasCodataType D decl T) (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
      (hl : ls.length = decl.levels)
      (hv : v = .inst D qs ls ps as)
      (hs : (decl.sortAt hqp.inst (ls.getFin hl)).quality = .prop)
      (hn : (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue = n)
      (S : (Name → Prop) → CodataType decl.sorts decl.grades decl.levels decl.scope → ObsRel)
      (hS : ∀ B, ∀ T' ∈ decl.codataTypes,
        DesRel sig ι n below .prop
          (fun i => ((T'.body hqp.inst).recursionAt decl.names i).map
            fun D' => fun _ _ => B D')
          ((T'.body hqp.inst).substLevels (ls.getFin hl)) as.toSubst (S B T')) :
      PropRel sig ι n below v (CodataType.blockTruth decl.codataTypes S D)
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
closed instance of a type of a block and the relation of its terms, given rather than computed.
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
      (hrs : rs 0 ≠ .plain) (hF : NestRel sig ι n below s s (rs 0) A F) (G : FieldsRel)
      (hG : ∀ a, TelRel sig ι n below s (fun i => rs (i + 1)) (Θ.subst₀ (Subst₀.single a)) G) :
      TelRel sig ι n below s rs (.cons q p A Θ) (FieldsRel.cons F fun _ => G)

/--
`ty(s_n)` for the destructors: the destructors `d̄`, at the closed substitution `θ` of their scope,
are in the sort of the quality `s` at the level `n`, and the abstractions for them are equal by `G`.
The destructors at the positions `i` where `rs i` is `R` are recursive, and their results are equal
by `R`, given rather than computed.
The Lean carries the closed substitution of the scope of the destructors, rather than the closed
destructors `d̄[θ]` of the RFC, as the closed judgments of the contexts do, so that the substitution
of the destructors and their instance `d̄ⱼ[T]` at the arguments of the parameters need no definition
of their own.
RFC: `\mathsf{subst}_\theta.\bar d`
RFC: `\mathsf{inst}_{\bar d}`
-/
inductive DesRel (sig : Signature) (ι : Interpretation) (n : Nat) (below : LevelRel.Below n) :
    Quality → (Nat → Option TermRel) → {Γ : Scope} → {ns : List Name} → Destructors 0 Γ ns →
      Subst 0 [] Γ → ObsRel → Prop where
  /-- `(ty_d̄ε)`: no destructor.
  RFC: `\mathsf{ty}_{\bar d\varepsilon}` -/
  | nil {s : Quality} {rs : Nat → Option TermRel} {Γ : Scope} {θ : Subst 0 [] Γ} :
      DesRel sig ι n below s rs .nil @θ fun _ _ => True
  /-- `(ty_d̄|)`: a destructor `d : (Θ ⊢ B : κ_B ◀ ψ)` that is not recursive, whose arguments `Θ[θ]`
  are a telescope in `U_n` and whose result type `B[θ, t̄]` computes, at equal arguments `t̄`, to
  types of sorts of exactly the quality of `κ_B`, which the sort of this quality at the level `n`
  bounds, a quality that `s` bounds, followed by destructors in the sort for each abstraction for
  `d`.
  RFC: `\mathsf{ty}_{\bar d|}` -/
  | cons {s : Quality} {rs : Nat → Option TermRel} {Γ : Scope} {d : Name} {ns : List Name}
      {ps : List Parameter} {p q : Grade}
      {Θ : Telescope 0 Γ ps} {B : Term 0 (Γ.extend ps.length)} {ψ : ResultOwnership Grade ps.length}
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
      (hrs : rs 0 = none)
      (hκB : ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms → ∀ v,
        Computesι sig ι (B.subst (Subst.append θ ts.toSubst)) v →
          ∃ k, v.IsTypeOfSort sig κ.quality k) :
      DesRel sig ι n below s rs (.cons (d := d) p q ς Θ B κ ψ ds) @θ fun o₁ o₂ =>
        AbstractionRel SΘ F (o₁ d ps) (o₂ d ps) ∧ G (o₁ d ps) o₁ o₂
  /-- `(ty_d̄rec)`: a recursive destructor `d : (Θ ⊢ B ◀ ψ)`, whose arguments `Θ[θ]` are a telescope
  in `U_n` and whose results are equal by the relation that `rs` gives it, followed by destructors
  in the sort that do not depend on `d`.
  RFC: `\mathsf{ty}_{\bar d\mathsf{rec}}` -/
  | recursive {s : Quality} {rs : Nat → Option TermRel} {Γ : Scope} {d : Name} {ns : List Name}
      {ps : List Parameter} {p q : Grade}
      {Θ : Telescope 0 Γ ps} {B : Term 0 (Γ.extend ps.length)} {ψ : ResultOwnership Grade ps.length}
      {κ : Universe 0} {ς : Grade}
      {ds : Destructors 0 (.secondOrder ps ψ :: Γ) ns} {θ : Subst 0 [] Γ} {SΘ : FieldsRel}
      {R : TermRel} (hrs : rs 0 = some R)
      (hΘ : TelRel sig ι n below .type (fun _ => .plain) (Θ.subst θ) SΘ) (G : ObsRel)
      (hG : ∀ f, DesRel sig ι n below s (fun i => rs (i + 1)) ds (Subst.snoc θ f) G) :
      DesRel sig ι n below s rs (.cons (d := d) p q ς Θ B κ ψ ds) @θ fun o₁ o₂ =>
        AbstractionRel SΘ (fun _ => R) (o₁ d ps) (o₂ d ps) ∧ G o₁ o₂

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
at each of its positions, the closed instance of a type of a block and the relation of its terms,
given rather than computed.
The types that the positions hold are those of one block, of sorts of one quality `sT`, which the
Lean carries beside `s`, rather than reading the sort `κ[T]` of each of them in the signature, so
that the pairs at the positions stay any closed terms and any relations.
-/
inductive NestRel (sig : Signature) (ι : Interpretation) (n : Nat) (below : LevelRel.Below n) :
    Quality → Quality → Nest NestLeaf → Term 0 [] → TermRel → Prop where
  /-- `(ty_λ⊥)`: a type without position, which computes to a type of a sort that `s_n` bounds.
  RFC: `\mathsf{ty}_{\lambda\bot}` -/
  | plain {sT s : Quality} {A v : Term 0 []} {F : TermRel} (hA : Computesι sig ι A v)
      (hF : FieldRel sig ι n below s v F) : NestRel sig ι n below sT s .plain A F
  /-- `(ty_λT)`: the instance `T` of a type of the block, of a sort of the quality `s`, whose terms
  are equal by the relation `R` that the nesting gives it.
  The levels of the RFC are equal when their values are, so that the type is `T` up to the values of
  its levels.
  RFC: `\mathsf{ty}_{\lambda T}` -/
  | direct {sT s : Quality} {T A : Term 0 []} {R : TermRel} (hs : s = sT)
      (hA : Term.LevelEquiv T A) :
      NestRel sig ι n below sT s (.direct (T, R)) A R
  /-- `(ty_λD)`: an instance of a codata type of the signature in a universe that `U_n` bounds, none
  of whose destructors is recursive, whose destructors are in `U_n` at its arguments, read at their
  nestings `λ̄`, and whose canonical terms are equal by `(eq_d)`, since no relation of the block
  changes the equality of its destructors.
  The instance may live below `U_n`, when no result of its destructors holds the parameters whose
  arguments have positions, and its destructors are then read in `U_n`, which bounds what its own
  universe bounds.
  The clause reads the destructors of the type alone, and not those of the other types of its block,
  which need not be strictly positive in the parameters whose arguments have positions.
  RFC: `\mathsf{ty}_{\lambda D}` -/
  | codata {sT s : Quality} {decl : TypeDeclaration} {D : Name}
      {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls : List (Level 0)} {ps : List Grade} {as : InstanceArgs 0 [] decl.scope}
      {A : Term 0 []} {νs : List (Nest NestLeaf)}
      (h : sig.HasCodataType D decl T) (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
      (hl : ls.length = decl.levels)
      (hA : A = .inst D qs ls ps as) (hs : s = .type)
      (hκ : (decl.sortAt hqp.inst (ls.getFin hl)).quality = .type)
      (hn : (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue ≤ n)
      (hrec : ∀ r ∈ (T.body hqp.inst).recursion decl.names, r = none)
      (S : ObsRel)
      (hS : NestDesRel sig ι n below sT .type (Nesting.ofArgs νs)
        ((T.body hqp.inst).substLevels (ls.getFin hl)) as.toSubst S) :
      NestRel sig ι n below sT s (.inst νs) A ((corecRel D S).computed sig ι)
  /-- `(ty_λDΩ)`: an instance of a codata type of the signature in a universe of propositions that
  `Ω_n` bounds, none of whose destructors is recursive, whose destructors are in `Ω_n` at its
  arguments, read at their nestings `λ̄`, and whose truth is `(true_d)`.
  RFC: `\mathsf{ty}_{\lambda D\Omega}` -/
  | codataProp {sT s : Quality} {decl : TypeDeclaration} {D : Name}
      {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls : List (Level 0)} {ps : List Grade} {as : InstanceArgs 0 [] decl.scope}
      {A : Term 0 []} {νs : List (Nest NestLeaf)}
      (h : sig.HasCodataType D decl T) (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
      (hl : ls.length = decl.levels)
      (hA : A = .inst D qs ls ps as)
      (hκ : (decl.sortAt hqp.inst (ls.getFin hl)).quality = .prop)
      (hn : (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue ≤ n)
      (hrec : ∀ r ∈ (T.body hqp.inst).recursion decl.names, r = none)
      (S : ObsRel)
      (hS : NestDesRel sig ι n below sT .prop (Nesting.ofArgs νs)
        ((T.body hqp.inst).substLevels (ls.getFin hl)) as.toSubst S) :
      NestRel sig ι n below sT s (.inst νs) A fun _ _ => S.truth

/--
`ty(s_n)[Λ]` for the destructors: the destructors `d̄`, none of which is recursive, at the closed
substitution `θ` of their scope, are in the sort of the quality `s` at the level `n`, and the
abstractions for them are equal by `G`, where `Λ` gives the nestings of the variables of their
scope, those of the arguments of the parameters.
The destructors after a destructor whose result has a position do not depend on it, as those after a
recursive destructor, since the relations given at the positions are any relations: an abstraction
that the equality of the result relates to another need not be related to itself, and the
destructors after it would have no equality at it.
The quality `sT` is that of the sorts of the types that the positions hold, as for the types.
-/
inductive NestDesRel (sig : Signature) (ι : Interpretation) (n : Nat) (below : LevelRel.Below n) :
    Quality → Quality → {Γ : Scope} → Nesting NestLeaf Γ → {ns : List Name} → Destructors 0 Γ ns →
      Subst 0 [] Γ → ObsRel → Prop where
  /-- `(ty_λε)`: no destructor.
  RFC: `\mathsf{ty}_{\lambda\varepsilon}` -/
  | nil {sT s : Quality} {Γ : Scope} {ν : Nesting NestLeaf Γ} {θ : Subst 0 [] Γ} :
      NestDesRel sig ι n below sT s @ν .nil @θ fun _ _ => True
  /-- `(ty_λ|)`: a destructor `d : (Θ ⊢ B : κ_B ◀ ψ)` whose result has no position, whose arguments
  `Θ[θ]` are a telescope in `U_n` and whose result type `B[θ, t̄]` computes, at equal arguments
  `t̄`, to types of sorts of exactly the quality of `κ_B`, which the sort of this quality at the
  level `n` bounds, a quality that `s` bounds, followed by destructors in the sort for each
  abstraction for `d`.
  RFC: `\mathsf{ty}_{\lambda|}` -/
  | cons {sT s : Quality} {Γ : Scope} {ν : Nesting NestLeaf Γ} {d : Name} {ns : List Name}
      {ps : List Parameter} {p q : Grade}
      {Θ : Telescope 0 Γ ps} {B : Term 0 (Γ.extend ps.length)} {ψ : ResultOwnership Grade ps.length}
      {κ : Universe 0} {ς : Grade}
      {ds : Destructors 0 (.secondOrder ps ψ :: Γ) ns} {θ : Subst 0 [] Γ} {SΘ : FieldsRel}
      (hν : B.nest (fun _ => none) (Nesting.liftN ps.length @ν) = .plain)
      (hΘ : TelRel sig ι n below .type (fun _ => .plain) (Θ.subst θ) SΘ) (F : Terms 0 [] → TermRel)
      (hF : ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms →
        NestRel sig ι n below sT κ.quality .plain (B.subst (Subst.append θ ts.toSubst))
          (F ts.terms)) (hκ : κ.quality ≤ s)
      (hBresp : ∀ ts us, SΘ ts us → ∀ t u, F ts t u ↔ F us t u)
      (G : Term 0 (Scope.extend [] ps.length) → ObsRel)
      (hG : ∀ f, AbstractionRel SΘ F f f →
        NestDesRel sig ι n below sT s (Nesting.lift @ν) ds (Subst.snoc θ f) (G f))
      (hresp : ∀ f₁ f₂, AbstractionRel SΘ F f₁ f₂ → ∀ o₁ o₂, G f₁ o₁ o₂ ↔ G f₂ o₁ o₂)
      (hκB : ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms → ∀ v,
        Computesι sig ι (B.subst (Subst.append θ ts.toSubst)) v →
          ∃ k, v.IsTypeOfSort sig κ.quality k) :
      NestDesRel sig ι n below sT s @ν (.cons (d := d) p q ς Θ B κ ψ ds) @θ fun o₁ o₂ =>
        AbstractionRel SΘ F (o₁ d ps) (o₂ d ps) ∧ G (o₁ d ps) o₁ o₂
  /-- `(ty_λ|λ)`: a destructor `d : (Θ ⊢ B : κ_B ◀ ψ)` whose result has a position, whose arguments
  `Θ[θ]` are a telescope in `U_n` and whose result type `B[θ, t̄]` is, at equal arguments `t̄`
  and at the nesting of `B`, a type of a sort that the sort of the quality of `κ_B` at the level `n`
  bounds, a quality that `s` bounds, followed by destructors in the sort that do not depend on `d`.
  RFC: `\mathsf{ty}_{\lambda|\lambda}` -/
  | nested {sT s : Quality} {Γ : Scope} {ν : Nesting NestLeaf Γ} {d : Name} {ns : List Name}
      {ps : List Parameter} {p q : Grade}
      {Θ : Telescope 0 Γ ps} {B : Term 0 (Γ.extend ps.length)} {ψ : ResultOwnership Grade ps.length}
      {κ : Universe 0} {ς : Grade}
      {ds : Destructors 0 (.secondOrder ps ψ :: Γ) ns} {θ : Subst 0 [] Γ} {SΘ : FieldsRel}
      (hν : B.nest (fun _ => none) (Nesting.liftN ps.length @ν) ≠ .plain)
      (hΘ : TelRel sig ι n below .type (fun _ => .plain) (Θ.subst θ) SΘ) (F : Terms 0 [] → TermRel)
      (hF : ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms →
        NestRel sig ι n below sT κ.quality (B.nest (fun _ => none) (Nesting.liftN ps.length @ν))
          (B.subst (Subst.append θ ts.toSubst)) (F ts.terms)) (hκ : κ.quality ≤ s)
      (hBresp : ∀ ts us, SΘ ts us → ∀ t u, F ts t u ↔ F us t u) (G : ObsRel)
      (hG : ∀ f, NestDesRel sig ι n below sT s (Nesting.lift @ν) ds (Subst.snoc θ f) G) :
      NestDesRel sig ι n below sT s @ν (.cons (d := d) p q ς Θ B κ ψ ds) @θ fun o₁ o₂ =>
        AbstractionRel SΘ F (o₁ d ps) (o₂ d ps) ∧ G o₁ o₂

end

end Sic.Core
