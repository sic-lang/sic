module

public import Sic.Core.Evaluation.Heap
public import Sic.Core.Meaning.Equality
public import Sic.Grading.GradeSet

/-!
# Relations of Run Time

This module defines the relations of run time of the closed canonical types of annex 21 of RFC 36,
between a closed term of the source and the address of a value of the target language in a heap,
which state that the value at the address is what the erasure by `S^{11ᵐ}` of the term computes at
run time.
The terms of a universe and those of a proposition are related to every address, since their
positions are erased or used by no computation at run time.
A term of an instance of a data type is related to a constructor of the same case, whose fields of a
grade that run time uses are related to the fields of the term, and a term of an instance of a
codata type to a value whose observations by the destructors of a grade that run time uses, at
related arguments, give results related to the observations of the term.

The relation of a type is defined as its equality of terms, by the graph of the relations of the
types of each level, a least relation between a type and its relation of run time, whose relations
of the data types are least fixed points and those of the codata types greatest fixed points.
The graph of a level is given by the relations of all the levels below it, those of `LevelRel`.
It reads the equality of the terms of the same level: the rest of a telescope of fields, and the
destructors after a destructor, are given for each term that the equality gives to the field or to
the destructor, since a field erased at run time says nothing at run time of its term, on which the
types after it depend.
The heap of an observation extends the heap in which the closure is related, since its arguments may
be computed after the closure is: the relation of the codata types is stated in each heap that
extends `H`, while those of the data types read only the values of `H`, which every heap that
extends `H` keeps.

A type below which the types of a block are nested has no relation of run time before the block
does: its relation is given from the relations of these types, by the graph of the nestings of run
time, which follows the nesting of the type as the graph of the nestings of the equality does, and
takes the given relations at its positions.
The fields of a telescope are read at their nestings: the fields of a constructor have a position at
each recursive field, which holds the relation given for the instances of its type, and
a telescope that is not the fields of a constructor has no position.
A position holds no equality: the relation of run time reads the equality of a field or of an
observation for what depends on it, and nothing depends on a field or on a result whose nesting has
a position.

The program `𝒫` gives the constants of the target language their bodies, the erasure of the
signature, and the interpretation `ι` the constants of the source, as in the equality, so that the
relation holds for the programs that realize the declared constants as `ι` interprets them.

ADE relate a term to the term of the target language that it extracts to, by recursion on the proof
that its type is reducible, in `Graded/Erasure/LogicalRelation.agda`, after the reduction of the
target language, without heap, while the relation here relates a term to an address of the heap of
an evaluation.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

/-! ## Relations of Run Time

These relations relate the terms of the source to the addresses of values of the target language in
a heap, and those of the declared types are built from those of their fields and of the observations
by their destructors, which the graph gives. -/

/-- A relation of run time between the terms of the fields of a constructor, or of the arguments of
a destructor, and the addresses of their values in a heap. -/
abbrev RunFieldsRel : Type := Heap → Terms 0 [] → List Nat → Prop

/-- A relation of run time between the observations of a closed term of a codata type and the
address of a value in a heap. -/
abbrev RunObsRel : Type := Heap → Observations → Nat → Prop

/-- The relations of run time of the types of a level, given by their graph. -/
abbrev RunLevelRel : Type := Term 0 [] → RunRel → Prop

/-- What a position of a nesting holds at run time: the relation of run time of the terms of each
closed instance of a type of a block. -/
abbrev RunNestLeaf : Type := Term 0 [] → RunRel

/-- `®⇓(Q)`: the relation of run time of the closed terms of a type whose canonical terms are
related at run time by `Q`.
RFC: `\circledR_\Downarrow` -/
def RunRel.computed (sig : Signature) (ι : Interpretation) (Q : RunRel) : RunRel :=
  fun H t a => ∃ v, Computesι sig ι t v ∧ Q H v a

/-- `Q^p`: the relation `Q` at the grade `p`, which relates every term and address when run time
does not use `p`, since the erasure replaces by `↯` a position of this grade.
RFC: `\circledR_p` -/
def RunRel.atGrade (p : Grade) (Q : RunRel) : RunRel :=
  fun H t a => p ∉ Mode.oneOne.erased → Q H t a

/-- The relation of run time of the terms of the fields of the empty telescope. -/
def RunFieldsRel.nil : RunFieldsRel
  | _, .nil, [] => True
  | _, _, _ => False

/-- The relation of run time of the terms of the fields of a telescope `x : A, Θ`, where `Q` relates
the first term to the first address, and `J a` the other terms, those of `Θ[a / x]`, to the other
addresses. -/
def RunFieldsRel.cons (Q : RunRel) (J : Term 0 [] → RunFieldsRel) : RunFieldsRel
  | H, .cons t ts, a :: as => Q H t a ∧ J t H ts as
  | _, _, _ => False

/-- `(®_c)`: the relation of run time of the canonical terms of the instance `I` of the data type
`T`, named `D`, given the relation `J c` of the fields of each constructor `c`, which relates a
constructor of `D` to a constructor of the target language of the same case.
RFC: `\circledR_c` -/
def DataType.runCtorRel {j g k : Nat} {Δ : Scope} (sig : Signature) (I : Instance j g) (D : Name)
    (T : DataType j g k Δ) (J : Constructor j g k Δ → RunFieldsRel) : RunRel :=
  fun H v a => ∃ c ∈ T.constructors, ∃ i ts as, v.IsCtor D c.name ts ∧
    sig.constructorCase D c.name = some i ∧
      H[a]? = some (.ctor i ((c.params I).map (·.usage.run)) ((c.params I).map (·.requirement.run))
        as) ∧ J c H ts as

/-- The relations of run time of the canonical terms of the types of a block, a relation for each
type and each closed instance of it. -/
abbrev RunBlockFamily : Type := Family (Term 0 []) (Heap × Term 0 [] × Nat)

/-- The relation of run time that a nesting holds at the positions of the type named `D`: at a
closed instance `A`, the relation `X D A`, computed, read at every instance equal to `A` up to the
values of its levels as `BlockFamily.leaf` reads it. -/
def RunBlockFamily.leaf (sig : Signature) (ι : Interpretation) (X : RunBlockFamily) (D : Name) :
    RunNestLeaf :=
  fun A H t a => ∀ A', Term.LevelEquiv A A' → RunRel.computed sig ι (fun H v a => X D A' (H, v, a))
    H t a

/-- `(®_c)` at each type of the data types `Ts` of a block and each closed instance `A`, where the
relation `J X c A` of the fields of each constructor `c` relates its recursive fields by the family
`X`. -/
def DataType.runBlockStep {j g k : Nat} {Δ : Scope} (sig : Signature) (I : Instance j g)
    (Ts : List (DataType j g k Δ))
    (J : RunBlockFamily → Constructor j g k Δ → Term 0 [] → RunFieldsRel) :
    RunBlockFamily → RunBlockFamily :=
  fun X D A x => ∃ T ∈ Ts, T.name = D ∧ T.runCtorRel sig I D (fun c => J X c A) x.1 x.2.1 x.2.2

/-- `(®_μ)`: the relation of run time of the canonical terms of the instance `A` of the data type
named `D` of the block `Ts`, the least family that respects `E` and is closed under `(®_c)` on its
support.
RFC: `\circledR_\mu` -/
def DataType.runBlockRel {j g k : Nat} {Δ : Scope} (sig : Signature) (I : Instance j g)
    (Ts : List (DataType j g k Δ)) (E : IndexRel (Term 0 []))
    (J : RunBlockFamily → Constructor j g k Δ → Term 0 [] → RunFieldsRel) (D : Name)
    (A : Term 0 []) : RunRel :=
  fun H v a => Family.lfp E (DataType.runBlockStep sig I Ts J) D A (H, v, a)

/-- `(®_d)`: the relation of run time of the canonical terms of an instance of the codata type named
`D`, given the relation `J` of the observations by its destructors.
RFC: `\circledR_d` -/
def runCorecRel (D : Name) (J : RunObsRel) : RunRel :=
  fun H v a => ∃ o, v.CorecObservations D o ∧ J H o a

/-- `(®_d)` at each type of the codata types `Ts` of a block and each closed instance `A`, where the
relation `J X T A` of the destructors of each type `T` relates the results of its recursive
destructors by the family `X`. -/
def CodataType.runBlockStep {j g k : Nat} {Δ : Scope} (Ts : List (CodataType j g k Δ))
    (J : RunBlockFamily → CodataType j g k Δ → Term 0 [] → RunObsRel) :
    RunBlockFamily → RunBlockFamily :=
  fun X D A x => ∃ T ∈ Ts, T.name = D ∧ runCorecRel D (J X T A) x.1 x.2.1 x.2.2

/-- `(®_ν)`: the relation of run time of the canonical terms of the instance `A` of the codata type
named `D` of the block `Ts`, the greatest family that respects `E` and is consistent with `(®_d)`
on its support.
RFC: `\circledR_\nu` -/
def CodataType.runBlockRel {j g k : Nat} {Δ : Scope} (Ts : List (CodataType j g k Δ))
    (E : IndexRel (Term 0 []))
    (J : RunBlockFamily → CodataType j g k Δ → Term 0 [] → RunObsRel) (D : Name)
    (A : Term 0 []) : RunRel :=
  fun H v a => Family.gfp E (CodataType.runBlockStep Ts J) D A (H, v, a)

/-- `(®_x̄)`: the closed abstraction `x̄. B` for the destructor of the case `i` is related at run
time to the value at the address `ℓ` of the heap `H` when, in each heap that extends `H`, the
observation of the value by the destructor, at arguments that `JΘ` relates, gives a value that the
relation `Q t̄` of the result type relates to `B[t̄ / x̄]`.
The destructor gives its result the ownership `ψ`, and requires the ownership `ς` of the value that
it observes.
RFC: `\circledR_{\bar x}` -/
def RunAbstractionRel (P : Program) {ps : List Parameter} (i : Nat)
    (ψ : ResultOwnership Grade ps.length) (ς : Grade) (JΘ : RunFieldsRel)
    (Q : Terms 0 [] → RunRel) (f : Term 0 (Scope.extend [] ps.length)) (H : Heap) (ℓ : Nat) :
    Prop :=
  ∀ H', H.Extends H' → ∀ (ts : Args 0 [] ps) (bs : List Nat), JΘ H' ts.terms bs →
    ∀ ϖ, ∃ w H'' R, EvalObs P ϖ H' ℓ i (ψ.map Grade.run) ς.run (ps.map (·.usage.run))
      (ps.map (·.requirement.run)) bs w H'' R ∧ Q ts.terms H'' (f.subst ts.toSubst) w

/-- Each type of the closed telescope `Θ` at the terms `t̄` of its entries, whose entry run time
uses, computes only to types of sorts of the quality `type`, as the rules of the fields of a
constructor ask of a field that run time uses. -/
def Telescope.UsedTypes (sig : Signature) (ι : Interpretation) :
    {ps : List Parameter} → Telescope 0 [] ps → Terms 0 [] → Prop
  | _, .cons _ p A Θ, .cons t ts =>
    (p.usage ∉ Mode.oneOne.erased → A.ComputesToType sig ι) ∧
      Telescope.UsedTypes sig ι (Θ.subst₀ (Subst₀.single t)) ts
  | _, _, _ => True

/-- The support of the relation `E` between the instances of a block holds, at the codata type `D`,
the result of each destructor of `D` whose result is an instance of `D`, at an instance of this
support, observed on observations that compute as observations that the equality of the
destructors relates, at the level `n` with the relations `below` of the levels below it, and at
arguments that the equality of its telescope relates: the support holds every instance of `D` that
its destructors reach. -/
def CodataType.SupportClosed (sig : Signature) (ι : Interpretation) {decl : TypeDeclaration}
    (D : Name) (T : CodataType decl.sorts decl.grades decl.levels decl.scope) {qs : List Quality}
    {ps : List Grade} (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (n : Nat)
    (below : LevelRel.Below n) (E : IndexRel (Term 0 [])) : Prop :=
  ∀ (ls' : List (Level 0)) (hI' : decl.AsMany qs ls' ps) (as' : InstanceArgs 0 [] decl.scope),
    E D (.inst D qs ls' ps as') (.inst D qs ls' ps as') →
    ∀ (rs : Nat → Nest NestLeaf),
      (∀ i, ((T.body hqp.inst).substLevels hI'.levelSubst).nestAt decl.names i = .plain →
        rs i = .plain) →
    ∀ SE : ObsRel,
      DesRel sig ι n below .type rs ((T.body hqp.inst).substLevels hI'.levelSubst) as'.toSubst SE →
    ∀ f g : Observations, SE g g →
      ObsEquiv sig ι .type ((T.body hqp.inst).substLevels hI'.levelSubst) f g →
    ∀ {d : Name} {p q ς : Grade} {ps₁ : List Parameter} {Ξ : Scope}
      {Θ : Telescope 0 Ξ ps₁} {B : Term 0 (Ξ.extend ps₁.length)}
      {ψ : ResultOwnership Grade ps₁.length}
      (hpos : ((T.body hqp.inst).substLevels hI'.levelSubst).Pos d p q ς Ξ Θ B ψ),
      B.blockNest decl.names = .direct D →
    ∀ SΘ : FieldsRel,
      TelRel sig ι n below .type (fun _ => .plain) (Θ.subst (hpos.obsSubst f as'.toSubst)) SΘ →
    ∀ ts : Args 0 [] ps₁, SΘ ts.terms ts.terms →
      E D (B.subst (Subst.append (hpos.obsSubst f as'.toSubst) ts.toSubst))
        (B.subst (Subst.append (hpos.obsSubst f as'.toSubst) ts.toSubst))

/-! ## Graph of the Relations of Run Time

The graph gives, at the level `n`, the types, the telescopes, the destructors and the nestings of
`U_n` with the relations of run time of their terms, given the relations of the levels below `n`. -/

mutual

/--
`rt(U_n)`: the types of `U_n`, with the relations of run time of their terms, given the relations
`below` of the levels below `n`.
-/
inductive RunUnivRel (sig : Signature) (ι : Interpretation) (P : Program) (n : Nat)
    (below : LevelRel.Below n) : Term 0 [] → RunRel → Prop where
  /-- `(rt_U)`: the universe `U_k` of the level below `n`, whose terms, types, are erased.
  RFC: `\mathsf{rt}_U` -/
  | univ {l : Level 0} {k : Nat} (hl : l.closedValue = k) (hk : k + 1 = n) :
      RunUnivRel sig ι P n below (.sort ⟨.type, l⟩) fun _ _ _ => True
  /-- `(rt_Ω)`: the universe of propositions `Ω_k` of the level below `n`, whose terms,
  propositions, are erased.
  RFC: `\mathsf{rt}_\Omega` -/
  | prop {l : Level 0} {k : Nat} (hl : l.closedValue = k) (hk : k + 1 = n) :
      RunUnivRel sig ι P n below (.sort ⟨.prop, l⟩) fun _ _ _ => True
  /-- `(rt_D)`: an instance of a data type of the signature in `U_n`, whose relation of run time is
  `(®_μ)`, when the fields of the constructors of its block are telescopes of run time in `U_n` at
  each instance of the support of a relation `E` between the instances of the block, whatever the
  family that respects `E` given at their positions, which they read on the support of `E` only,
  and have the same relations at two instances that `E` relates.
  The Lean also asks that `(®_c)` grow with the family on the support of `E`, which the telescopes
  of run time in `U_n` imply, so that the uniqueness of the relation needs no induction on a second
  derivation.
  A field that run time uses has, at each instance of the support of `E` and at the terms that its
  relation relates, a type that computes only to types of sorts of the quality `type`, as the rules
  of the fields ask, so that the relation gives the value of each such field.
  RFC: `\mathsf{rt}_D` -/
  | data {decl : TypeDeclaration} {D : Name}
      {T : DataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls : List (Level 0)} {ps : List Grade} {as : InstanceArgs 0 [] decl.scope} {v : Term 0 []}
      (h : sig.HasDataType D decl T) (hI : decl.AsMany qs ls ps)
      (hv : v = .inst D qs ls ps as)
      (hs : hI.sort.quality = .type)
      (hn : hI.sort.level.closedValue = n)
      (E : IndexRel (Term 0 [])) (hE : decl.IndexData qs ls ps E) (hv₀ : E D v v)
      (S : RunBlockFamily → Constructor decl.sorts decl.grades decl.levels decl.scope →
        Term 0 [] → RunFieldsRel)
      (hS : ∀ X : RunBlockFamily, X.Respects E → ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors,
        ∀ (ls' : List (Level 0)) (hI' : decl.AsMany qs ls' ps)
          (as' : InstanceArgs 0 [] decl.scope),
        E T'.name (.inst T'.name qs ls' ps as') (.inst T'.name qs ls' ps as') →
        RunTelRel sig ι P n below
          (fun i => ((c.fields hI.inst).nestAt decl.names i).map (X.leaf sig ι))
          (c.fieldsAt hI.inst hI'.levelSubst as') (S X c (.inst T'.name qs ls' ps as')))
      (hr : ∀ X : RunBlockFamily, X.Respects E → ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors,
        ∀ A, E T'.name A A → ∀ H ts as, S X c A H ts as ↔ S (X.restrict E) c A H ts as)
      (hb : ∀ X : RunBlockFamily, X.Respects E → ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors,
        ∀ A A', E T'.name A A' → ∀ H ts as, S X c A H ts as ↔ S X c A' H ts as)
      (hm : Family.Mono E (DataType.runBlockStep sig hI.inst decl.dataTypes S))
      (hq : ∀ X : RunBlockFamily, X.Respects E → ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors,
        ∀ (ls' : List (Level 0)) (hI' : decl.AsMany qs ls' ps)
          (as' : InstanceArgs 0 [] decl.scope),
        E T'.name (.inst T'.name qs ls' ps as') (.inst T'.name qs ls' ps as') →
        ∀ H ts bs, S X c (.inst T'.name qs ls' ps as') H ts bs →
          (c.fieldsAt hI.inst hI'.levelSubst as').UsedTypes sig ι ts) :
      RunUnivRel sig ι P n below v
        (DataType.runBlockRel sig hI.inst decl.dataTypes E S D v)
  /-- `(rt_d)`: an instance of a codata type of the signature in `U_n`, whose relation of run time
  is `(®_ν)`, when the destructors of its block are of run time in `U_n` at each instance of the
  support of a relation `E` between the instances of the block, whatever the family that respects
  `E` given at their recursive destructors, which they read on the support of `E` only, and have
  the same relations at two instances that `E` relates.
  The Lean also asks that `(®_d)` grow with the family on the support of `E`, which the destructors
  of run time in `U_n` imply, so that the uniqueness of the relation needs no induction on a second
  derivation.
  RFC: `\mathsf{rt}_d` -/
  | codata {decl : TypeDeclaration} {D : Name}
      {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls : List (Level 0)} {ps : List Grade} {as : InstanceArgs 0 [] decl.scope} {v : Term 0 []}
      (h : sig.HasCodataType D decl T) (hI : decl.AsMany qs ls ps)
      (hv : v = .inst D qs ls ps as)
      (hs : hI.sort.quality = .type)
      (hn : hI.sort.level.closedValue = n)
      (E : IndexRel (Term 0 [])) (hE : decl.IndexData qs ls ps E) (hv₀ : E D v v)
      (S : RunBlockFamily → CodataType decl.sorts decl.grades decl.levels decl.scope →
        Term 0 [] → RunObsRel)
      (hS : ∀ X : RunBlockFamily, X.Respects E → ∀ T' ∈ decl.codataTypes,
        ∀ (ls' : List (Level 0)) (hI' : decl.AsMany qs ls' ps)
          (as' : InstanceArgs 0 [] decl.scope),
        E T'.name (.inst T'.name qs ls' ps as') (.inst T'.name qs ls' ps as') →
        RunDesRel sig ι P n below T'.name
          (fun i => ((T'.body hI.inst).nestAt decl.names i).map (X.leaf sig ι))
          ((T'.body hI.inst).substLevels hI'.levelSubst) as'.toSubst
          (S X T' (.inst T'.name qs ls' ps as')))
      (hr : ∀ X : RunBlockFamily, X.Respects E → ∀ T' ∈ decl.codataTypes, ∀ A, E T'.name A A →
        ∀ H o a, S X T' A H o a ↔ S (X.restrict E) T' A H o a)
      (hb : ∀ X : RunBlockFamily, X.Respects E → ∀ T' ∈ decl.codataTypes,
        ∀ A A', E T'.name A A' → ∀ H o a, S X T' A H o a ↔ S X T' A' H o a)
      (hm : Family.Mono E (CodataType.runBlockStep decl.codataTypes S)) :
      RunUnivRel sig ι P n below v (CodataType.runBlockRel decl.codataTypes E S D v)

/--
`rt(U_n)` for the telescopes: `Θ` is a closed telescope in `U_n`, whose terms of the entries are
related to addresses by `J` at run time, where `rs` gives the nesting of each entry.
A telescope that is not the fields of a constructor has no position, `rs` being `fun _ => .plain`.
-/
inductive RunTelRel (sig : Signature) (ι : Interpretation) (P : Program) (n : Nat)
    (below : LevelRel.Below n) :
    (Nat → Nest RunNestLeaf) → {ps : List Parameter} → Telescope 0 [] ps → RunFieldsRel →
      Prop where
  /-- `(rt_Θε)`: the empty telescope.
  RFC: `\mathsf{rt}_{\Theta\varepsilon}` -/
  | nil {rs : Nat → Nest RunNestLeaf} : RunTelRel sig ι P n below rs .nil RunFieldsRel.nil
  /-- `(rt_Θ,)`: a first type `A ▶ p` without position, which computes to a type of a sort that
  `U_n` bounds, whose first term is one that the equality gives to `A`, related at run time when `p`
  is used at run time, and a rest that is a telescope of run time for each term that the equality
  gives to `A`, since the rest depends on the first term even when it is erased.
  RFC: `\mathsf{rt}_{\Theta,}` -/
  | cons {rs : Nat → Nest RunNestLeaf} {q : Grade} {p : Parameter} {ps : List Parameter}
      {A v : Term 0 []} {Θ : Telescope 0 [.var] ps} {F : TermRel} {R : RunRel}
      (hA : Computesι sig ι A v) (hF : FieldRel sig ι n below .type v F)
      (hR : RunFieldRel sig ι P n below v R) (G : Term 0 [] → RunFieldsRel)
      (hG : ∀ a, F a a →
        RunTelRel sig ι P n below (fun i => rs (i + 1)) (Θ.subst₀ (Subst₀.single a)) (G a))
      (hrs : rs 0 = .plain) :
      RunTelRel sig ι P n below rs (.cons q p A Θ)
        (RunFieldsRel.cons (fun H t a => F t t ∧ RunRel.atGrade p.usage R H t a) G)
  /-- `(rt_Θλ)`: a first type `A ▶ p` whose nesting has a position, which is, at this nesting, a
  type of a sort that `U_n` bounds, whose terms are related by `Q` at run time when `p` is used at
  run time, and a rest that is the same telescope, with the same relation, for every term.
  When the nesting is that of an instance and `p` is used at run time, `A` computes only to types
  of sorts of the quality `type`, as `(rt_λ|λ)` asks of the result of a destructor.
  RFC: `\mathsf{rt}_{\Theta\lambda}` -/
  | nested {rs : Nat → Nest RunNestLeaf} {q : Grade} {p : Parameter} {ps : List Parameter}
      {A : Term 0 []} {Θ : Telescope 0 [.var] ps} {Q : RunRel} (hrs : rs 0 ≠ .plain)
      (hR : RunNestRel sig ι P n below (rs 0) A Q) (G : RunFieldsRel)
      (hG : ∀ a, RunTelRel sig ι P n below (fun i => rs (i + 1)) (Θ.subst₀ (Subst₀.single a)) G)
      (hκ : (∃ νs, rs 0 = .inst νs) → p.usage ∉ Mode.oneOne.erased → A.ComputesToType sig ι) :
      RunTelRel sig ι P n below rs (.cons q p A Θ)
        (RunFieldsRel.cons (RunRel.atGrade p.usage Q) fun _ => G)

/--
`rt(U_n)` for the destructors: the destructors `d̄` of the codata type `D`, at the closed
substitution `θ` of their scope, are of run time in `U_n`, and the observations of a term and an
address are related by `J`.
The destructors at the positions `i` where `rs i` is `.direct Y` are recursive, and their results
are related by `Y` at the closed instance of their result type, given rather than computed.
The destructors at the positions `i` where `rs i` is an instance are nested, and their results are
related by the relation of run time that this nesting gives their result type.
The Lean carries the closed substitution of the scope of the destructors, as the equality does.
-/
inductive RunDesRel (sig : Signature) (ι : Interpretation) (P : Program) (n : Nat)
    (below : LevelRel.Below n) :
    Name → (Nat → Nest RunNestLeaf) → {Γ : Scope} → {ns : List Name} → Destructors 0 Γ ns →
      Subst 0 [] Γ → RunObsRel → Prop where
  /-- `(rt_d̄ε)`: no destructor.
  RFC: `\mathsf{rt}_{\bar d\varepsilon}` -/
  | nil {D : Name} {rs : Nat → Nest RunNestLeaf} {Γ : Scope} {θ : Subst 0 [] Γ} :
      RunDesRel sig ι P n below D rs .nil @θ fun _ _ _ => True
  /-- `(rt_d̄|)`: a destructor `d : (Θ ⊢ B : κ_B ◀ ψ) ▶ p` that is not recursive, whose arguments
  `Θ[θ]` are a telescope of run time in `U_n` and whose result type `B[θ, t̄]` computes, at the
  arguments `t̄` that the equality gives, to types of sorts of exactly the quality of `κ_B`, which
  the sort of this quality at the level `n` bounds, followed by destructors of run time for each
  abstraction that the equality gives to `d`, with the same relation at two abstractions that it
  relates.
  The observation of a term by `d` is one that the equality gives to `d`, related by `(®_x̄)` when
  `p` is used at run time.
  RFC: `\mathsf{rt}_{\bar d|}` -/
  | cons {D : Name} {rs : Nat → Nest RunNestLeaf} {Γ : Scope} {d : Name} {ns : List Name}
      {ps : List Parameter} {p q ς : Grade} {κ : Universe 0}
      {Θ : Telescope 0 Γ ps} {B : Term 0 (Γ.extend ps.length)} {ψ : ResultOwnership Grade ps.length}
      {ds : Destructors 0 (.secondOrder ps ψ :: Γ) ns} {θ : Subst 0 [] Γ} {SΘ : FieldsRel}
      {RΘ : RunFieldsRel} {i : Nat} (hi : sig.destructorCase D d = some i)
      (hΘ : TelRel sig ι n below .type (fun _ => .plain) (Θ.subst θ) SΘ)
      (hRΘ : RunTelRel sig ι P n below (fun _ => .plain) (Θ.subst θ) RΘ)
      (F : Terms 0 [] → TermRel) (R : Terms 0 [] → RunRel)
      (hB : ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms →
        ∃ v, Computesι sig ι (B.subst (Subst.append θ ts.toSubst)) v)
      (hF : ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms → ∀ v,
        Computesι sig ι (B.subst (Subst.append θ ts.toSubst)) v →
          FieldRel sig ι n below κ.quality v (F ts.terms))
      (hR : ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms → ∀ v,
        Computesι sig ι (B.subst (Subst.append θ ts.toSubst)) v →
          RunFieldRel sig ι P n below v (R ts.terms))
      (G : Term 0 (Scope.extend [] ps.length) → RunObsRel)
      (hG : ∀ f, AbstractionRel SΘ F f f →
        RunDesRel sig ι P n below D (fun i => rs (i + 1)) ds (Subst.snoc θ f) (G f))
      (hresp : ∀ f₁ f₂, AbstractionRel SΘ F f₁ f₂ → ∀ H o a, G f₁ H o a ↔ G f₂ H o a)
      (hrs : rs 0 = .plain)
      (hκB : ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms → ∀ v,
        Computesι sig ι (B.subst (Subst.append θ ts.toSubst)) v →
          ∃ k, v.IsTypeOfSort sig κ.quality k) :
      RunDesRel sig ι P n below D rs (.cons (d := d) p q ς Θ B κ ψ ds) @θ fun H o a =>
        AbstractionRel SΘ F (o d ps) (o d ps) ∧
          (p ∉ Mode.oneOne.erased → RunAbstractionRel P i ψ ς RΘ R (o d ps) H a) ∧ G (o d ps) H o a
  /-- `(rt_d̄rec)`: a recursive destructor `d : (Θ ⊢ B : κ_B ◀ ψ) ▶ p`, whose arguments `Θ[θ]` are
  a telescope of run time in `U_n` and whose results are related, at the arguments `t̄` that the
  telescope relates, by the relation that `rs` gives it at the instance `B[θ, t̄]`, followed by
  destructors of run time that do not depend on `d`.
  The observation of a term by `d` is related by `(®_x̄)` when `p` is used at run time.
  RFC: `\mathsf{rt}_{\bar d\mathsf{rec}}` -/
  | recursive {D : Name} {rs : Nat → Nest RunNestLeaf} {Γ : Scope} {d : Name} {ns : List Name}
      {ps : List Parameter} {p q ς : Grade} {κ : Universe 0}
      {Θ : Telescope 0 Γ ps} {B : Term 0 (Γ.extend ps.length)} {ψ : ResultOwnership Grade ps.length}
      {ds : Destructors 0 (.secondOrder ps ψ :: Γ) ns} {θ : Subst 0 [] Γ} {RΘ : RunFieldsRel}
      {Y : RunNestLeaf} {i : Nat} (hi : sig.destructorCase D d = some i) (hrs : rs 0 = .direct Y)
      (hRΘ : RunTelRel sig ι P n below (fun _ => .plain) (Θ.subst θ) RΘ)
      (R : Terms 0 [] → RunRel)
      (hR : ∀ (ts : Args 0 [] ps) H bs, RΘ H ts.terms bs → ∀ H' t a,
        R ts.terms H' t a ↔ Y (B.subst (Subst.append θ ts.toSubst)) H' t a) (G : RunObsRel)
      (hG : ∀ f, RunDesRel sig ι P n below D (fun i => rs (i + 1)) ds (Subst.snoc θ f) G) :
      RunDesRel sig ι P n below D rs (.cons (d := d) p q ς Θ B κ ψ ds) @θ fun H o a =>
        (p ∉ Mode.oneOne.erased → RunAbstractionRel P i ψ ς RΘ R (o d ps) H a) ∧ G H o a
  /-- A nested destructor `d : (Θ ⊢ B : κ_B ◀ ψ) ▶ p`, whose arguments `Θ[θ]` are a telescope of
  run time in `U_n` and whose results are related, at the arguments `t̄` that the telescope relates,
  by the relation of run time of `B[θ, t̄]` at the nesting that `rs` gives it, followed by
  destructors of run time that do not depend on `d`.
  The observation of a term by `d` is related by `(®_x̄)` when `p` is used at run time. -/
  | nested {D : Name} {rs : Nat → Nest RunNestLeaf} {Γ : Scope} {d : Name} {ns : List Name}
      {ps : List Parameter} {p q ς : Grade} {κ : Universe 0}
      {Θ : Telescope 0 Γ ps} {B : Term 0 (Γ.extend ps.length)} {ψ : ResultOwnership Grade ps.length}
      {ds : Destructors 0 (.secondOrder ps ψ :: Γ) ns} {θ : Subst 0 [] Γ} {RΘ : RunFieldsRel}
      {νs : List (Nest RunNestLeaf)} {i : Nat} (hi : sig.destructorCase D d = some i)
      (hrs : rs 0 = .inst νs)
      (hRΘ : RunTelRel sig ι P n below (fun _ => .plain) (Θ.subst θ) RΘ)
      (R : Terms 0 [] → RunRel)
      (hR : ∀ (ts : Args 0 [] ps) H bs, RΘ H ts.terms bs →
        RunNestRel sig ι P n below (rs 0) (B.subst (Subst.append θ ts.toSubst)) (R ts.terms))
      (G : RunObsRel)
      (hG : ∀ f, RunDesRel sig ι P n below D (fun i => rs (i + 1)) ds (Subst.snoc θ f) G) :
      RunDesRel sig ι P n below D rs (.cons (d := d) p q ς Θ B κ ψ ds) @θ fun H o a =>
        (p ∉ Mode.oneOne.erased → RunAbstractionRel P i ψ ς RΘ R (o d ps) H a) ∧ G H o a

/--
The canonical type `v` of a field, or of the result of a destructor, is a type of a sort that `U_n`
bounds, whose closed terms are related at run time by `Q`.
RFC: `\mathsf{rt}_\Downarrow`
-/
inductive RunFieldRel (sig : Signature) (ι : Interpretation) (P : Program) (n : Nat)
    (below : LevelRel.Below n) : Term 0 [] → RunRel → Prop where
  /-- A type of `U_n`. -/
  | univ {v : Term 0 []} {R : RunRel} (h : RunUnivRel sig ι P n below v R) :
      RunFieldRel sig ι P n below v (R.computed sig ι)
  /-- A type of `U_m`, for `m < n`. -/
  | univBelow {v : Term 0 []} {R : RunRel} (m : Nat) (hm : m < n) (h : (below m hm).run P v R) :
      RunFieldRel sig ι P n below v (R.computed sig ι)
  /-- A proposition of `Ω_n`. -/
  | prop {v : Term 0 []} {b : Prop} (h : PropRel sig ι n below v b) :
      RunFieldRel sig ι P n below v fun _ _ _ => True
  /-- A proposition of `Ω_m`, for `m < n`. -/
  | propBelow {v : Term 0 []} {b : Prop} (m : Nat) (hm : m < n) (h : (below m hm).prop v b) :
      RunFieldRel sig ι P n below v fun _ _ _ => True

/--
`rt(U_n)[λ]`: the closed type `A`, whose nesting is `λ`, is a type of a sort that `U_n` bounds,
whose closed terms are related at run time by `Q`, where the nesting gives, at each of its
positions, the relation of run time of the terms of each closed instance of a type of a block, given
rather than computed.
-/
inductive RunNestRel (sig : Signature) (ι : Interpretation) (P : Program) (n : Nat)
    (below : LevelRel.Below n) : Nest RunNestLeaf → Term 0 [] → RunRel → Prop where
  /-- `(rt_λ⊥)`: a type without position, which computes to a type of a sort that `U_n` bounds.
  RFC: `\mathsf{rt}_{\lambda\bot}` -/
  | plain {A v : Term 0 []} {R : RunRel} (hA : Computesι sig ι A v)
      (hR : RunFieldRel sig ι P n below v R) : RunNestRel sig ι P n below .plain A R
  /-- `(rt_λT)`: an instance `A` of a type of the block, whose terms are related by the relation
  that the nesting gives it at `A`.
  RFC: `\mathsf{rt}_{\lambda T}` -/
  | direct {Y : RunNestLeaf} {A : Term 0 []} :
      RunNestRel sig ι P n below (.direct Y) A (Y A)
  /-- `(rt_λD)`: an instance of a codata type of the signature that the constraint of its block
  admits, in a universe of types that `U_n` bounds, whose canonical terms are related by `(®_ν)`,
  as `(rt_d)` gives them, with the destructors of its block read at the nestings `λ̄` of the
  arguments of its parameters as well as at the positions of the block.
  The clause reads the destructors of the whole block, as `(ty_λD)` does.
  When the destructors of `D` are not plain, the support of `E` at `D` holds every instance of `D`
  that its destructors reach, at the level of the instance.
  RFC: `\mathsf{rt}_{\lambda D}` -/
  | codata {decl : TypeDeclaration} {D : Name}
      {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls : List (Level 0)} {ps : List Grade} {as : InstanceArgs 0 [] decl.scope}
      {A : Term 0 []} {νs : List (Nest RunNestLeaf)}
      (h : sig.HasCodataType D decl T) (hI : decl.AsMany qs ls ps)
      (hA : A = .inst D qs ls ps as) (hadm : decl.constraint hI.inst)
      (hκ : hI.sort.quality = .type)
      (hn : hI.sort.level.closedValue ≤ n)
      (E : IndexRel (Term 0 [])) (hE : decl.IndexData qs ls ps E) (hA₀ : E D A A)
      (S : RunBlockFamily → CodataType decl.sorts decl.grades decl.levels decl.scope →
        Term 0 [] → RunObsRel)
      (hS : ∀ X : RunBlockFamily, X.Respects E → ∀ T' ∈ decl.codataTypes,
        ∀ (ls' : List (Level 0)) (hI' : decl.AsMany qs ls' ps)
          (as' : InstanceArgs 0 [] decl.scope),
        E T'.name (.inst T'.name qs ls' ps as') (.inst T'.name qs ls' ps as') →
        RunNestDesRel sig ι P n below T'.name (Nest.marks decl.names (X.leaf sig ι))
          (Nesting.ofArgs νs) ((T'.body hI.inst).substLevels hI'.levelSubst) as'.toSubst
          (S X T' (.inst T'.name qs ls' ps as')))
      (hr : ∀ X : RunBlockFamily, X.Respects E → ∀ T' ∈ decl.codataTypes, ∀ A', E T'.name A' A' →
        ∀ H o a, S X T' A' H o a ↔ S (X.restrict E) T' A' H o a)
      (hb : ∀ X : RunBlockFamily, X.Respects E → ∀ T' ∈ decl.codataTypes,
        ∀ A₁ A₂, E T'.name A₁ A₂ → ∀ H o a, S X T' A₁ H o a ↔ S X T' A₂ H o a)
      (hm : Family.Mono E (CodataType.runBlockStep decl.codataTypes S))
      (hcl : ¬ (T.body hI.inst).Plain decl.names →
        CodataType.SupportClosed sig ι D T hI.toAsMany hI.sort.level.closedValue
          (fun m hm => below m (Nat.lt_of_lt_of_le hm hn)) E) :
      RunNestRel sig ι P n below (.inst νs) A
        ((CodataType.runBlockRel decl.codataTypes E S D A).computed sig ι)
  /-- `(rt_λDΩ)`: an instance of a codata type of the signature that the constraint of its block
  admits, in a universe of propositions that `Ω_n` bounds, and whose terms, proofs, are erased.
  RFC: `\mathsf{rt}_{\lambda D\Omega}` -/
  | codataProp {decl : TypeDeclaration} {D : Name}
      {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls : List (Level 0)} {ps : List Grade} {as : InstanceArgs 0 [] decl.scope}
      {A : Term 0 []} {νs : List (Nest RunNestLeaf)}
      (h : sig.HasCodataType D decl T) (hI : decl.AsMany qs ls ps)
      (hA : A = .inst D qs ls ps as)
      (hadm : decl.constraint hI.inst)
      (hκ : hI.sort.quality = .prop)
      (hn : hI.sort.level.closedValue ≤ n) :
      RunNestRel sig ι P n below (.inst νs) A fun _ _ _ => True
  /-- An instance of a data type of the signature that the constraint of its block admits, in a
  universe of types that `U_n` bounds, whose canonical terms are related by `(®_μ)`, as `(rt_D)`
  gives them, with the fields of the constructors of its block read at the nestings `λ̄` of the
  arguments of its parameters as well as at the positions of the block, and a field that run time
  uses at a type that computes only to types of sorts of the quality `type`, as `(rt_D)` asks. -/
  | data {decl : TypeDeclaration} {D : Name}
      {T : DataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls : List (Level 0)} {ps : List Grade} {as : InstanceArgs 0 [] decl.scope}
      {A : Term 0 []} {νs : List (Nest RunNestLeaf)}
      (h : sig.HasDataType D decl T) (hI : decl.AsMany qs ls ps)
      (hA : A = .inst D qs ls ps as) (hadm : decl.constraint hI.inst)
      (hκ : hI.sort.quality = .type)
      (hn : hI.sort.level.closedValue ≤ n)
      (E : IndexRel (Term 0 [])) (hE : decl.IndexData qs ls ps E) (hA₀ : E D A A)
      (S : RunBlockFamily → Constructor decl.sorts decl.grades decl.levels decl.scope →
        Term 0 [] → RunFieldsRel)
      (hS : ∀ X : RunBlockFamily, X.Respects E → ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors,
        ∀ (ls' : List (Level 0)) (hI' : decl.AsMany qs ls' ps)
          (as' : InstanceArgs 0 [] decl.scope),
        E T'.name (.inst T'.name qs ls' ps as') (.inst T'.name qs ls' ps as') →
        RunTelRel sig ι P n below
          ((c.fields hI.inst).nestInAt (Nest.marks decl.names (X.leaf sig ι))
            (Nesting.ofArgs νs))
          (c.fieldsAt hI.inst hI'.levelSubst as') (S X c (.inst T'.name qs ls' ps as')))
      (hr : ∀ X : RunBlockFamily, X.Respects E → ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors,
        ∀ A', E T'.name A' A' → ∀ H ts as, S X c A' H ts as ↔ S (X.restrict E) c A' H ts as)
      (hb : ∀ X : RunBlockFamily, X.Respects E → ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors,
        ∀ A₁ A₂, E T'.name A₁ A₂ → ∀ H ts as, S X c A₁ H ts as ↔ S X c A₂ H ts as)
      (hm : Family.Mono E (DataType.runBlockStep sig hI.inst decl.dataTypes S))
      (hq : ∀ X : RunBlockFamily, X.Respects E → ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors,
        ∀ (ls' : List (Level 0)) (hI' : decl.AsMany qs ls' ps)
          (as' : InstanceArgs 0 [] decl.scope),
        E T'.name (.inst T'.name qs ls' ps as') (.inst T'.name qs ls' ps as') →
        ∀ H ts bs, S X c (.inst T'.name qs ls' ps as') H ts bs →
          (c.fieldsAt hI.inst hI'.levelSubst as').UsedTypes sig ι ts) :
      RunNestRel sig ι P n below (.inst νs) A
        ((DataType.runBlockRel sig hI.inst decl.dataTypes E S D A).computed sig ι)
  /-- An instance of a data type of the signature that the constraint of its block admits, in a
  universe of propositions that `Ω_n` bounds, whose terms, proofs, are erased. -/
  | dataProp {decl : TypeDeclaration} {D : Name}
      {T : DataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls : List (Level 0)} {ps : List Grade} {as : InstanceArgs 0 [] decl.scope}
      {A : Term 0 []} {νs : List (Nest RunNestLeaf)}
      (h : sig.HasDataType D decl T) (hI : decl.AsMany qs ls ps)
      (hA : A = .inst D qs ls ps as) (hadm : decl.constraint hI.inst)
      (hκ : hI.sort.quality = .prop)
      (hn : hI.sort.level.closedValue ≤ n) :
      RunNestRel sig ι P n below (.inst νs) A fun _ _ _ => True

/--
`rt_D(U_n)[Λ]` for the destructors: the destructors `d̄` of the codata type `D`, at the closed
substitution `θ` of their scope, are of run time in `U_n`, and the observations of a term and an
address are related by `J`, where `mark` gives the types of the block what their positions hold and
`Λ` the nestings of the variables of their scope, those of the arguments of the parameters.
The destructors after a destructor whose result has a position do not depend on it, as those after a
recursive destructor, and the relation does not read the equality of its observation, which the
equality of the result, given at the positions, does not relate to itself.
-/
inductive RunNestDesRel (sig : Signature) (ι : Interpretation) (P : Program) (n : Nat)
    (below : LevelRel.Below n) :
    Name → (Name → Option RunNestLeaf) → {Γ : Scope} → Nesting RunNestLeaf Γ →
      {ns : List Name} → Destructors 0 Γ ns → Subst 0 [] Γ → RunObsRel → Prop where
  /-- `(rt_λε)`: no destructor.
  RFC: `\mathsf{rt}_{\lambda\varepsilon}` -/
  | nil {D : Name} {mark : Name → Option RunNestLeaf} {Γ : Scope} {ν : Nesting RunNestLeaf Γ}
      {θ : Subst 0 [] Γ} :
      RunNestDesRel sig ι P n below D mark @ν .nil @θ fun _ _ _ => True
  /-- `(rt_λ|)`: a destructor `d : (Θ ⊢ B : κ_B ◀ ψ) ▶ p` whose result has no position, whose
  arguments `Θ[θ]` are a telescope of run time in `U_n` and whose result type `B[θ, t̄]` computes,
  at the arguments `t̄` that the equality gives, to types of sorts of exactly the quality of `κ_B`,
  which the sort of this quality at the level `n` bounds, followed by destructors of run time for
  each abstraction that the equality gives to `d`.
  The observation of a term by `d` is one that the equality gives to `d`, related by `(®_x̄)` when
  `p` is used at run time.
  RFC: `\mathsf{rt}_{\lambda|}` -/
  | cons {D : Name} {mark : Name → Option RunNestLeaf} {Γ : Scope}
      {ν : Nesting RunNestLeaf Γ} {d : Name} {ns : List Name}
      {ps : List Parameter} {p q ς : Grade} {κ : Universe 0}
      {Θ : Telescope 0 Γ ps} {B : Term 0 (Γ.extend ps.length)} {ψ : ResultOwnership Grade ps.length}
      {ds : Destructors 0 (.secondOrder ps ψ :: Γ) ns} {θ : Subst 0 [] Γ} {SΘ : FieldsRel}
      {RΘ : RunFieldsRel} {i : Nat} (hi : sig.destructorCase D d = some i)
      (hν : B.nest mark (Nesting.liftN ps.length @ν) = .plain)
      (hΘ : TelRel sig ι n below .type (fun _ => .plain) (Θ.subst θ) SΘ)
      (hRΘ : RunTelRel sig ι P n below (fun _ => .plain) (Θ.subst θ) RΘ)
      (F : Terms 0 [] → TermRel) (R : Terms 0 [] → RunRel)
      (hF : ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms →
        NestRel sig ι n below κ.quality .plain (B.subst (Subst.append θ ts.toSubst))
          (F ts.terms))
      (hR : ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms →
        RunNestRel sig ι P n below .plain (B.subst (Subst.append θ ts.toSubst)) (R ts.terms))
      (G : Term 0 (Scope.extend [] ps.length) → RunObsRel)
      (hG : ∀ f, AbstractionRel SΘ F f f →
        RunNestDesRel sig ι P n below D mark (Nesting.lift @ν) ds (Subst.snoc θ f) (G f))
      (hresp : ∀ f₁ f₂, AbstractionRel SΘ F f₁ f₂ → ∀ H o a, G f₁ H o a ↔ G f₂ H o a)
      (hκB : ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms → ∀ v,
        Computesι sig ι (B.subst (Subst.append θ ts.toSubst)) v →
          ∃ k, v.IsTypeOfSort sig κ.quality k) :
      RunNestDesRel sig ι P n below D mark @ν (.cons (d := d) p q ς Θ B κ ψ ds) @θ fun H o a =>
        AbstractionRel SΘ F (o d ps) (o d ps) ∧
          (p ∉ Mode.oneOne.erased → RunAbstractionRel P i ψ ς RΘ R (o d ps) H a) ∧ G (o d ps) H o a
  /-- `(rt_λ|λ)`: a destructor `d : (Θ ⊢ B : κ_B ◀ ψ) ▶ p` whose result has a position, whose
  arguments `Θ[θ]` are a telescope of run time in `U_n` and whose result type `B[θ, t̄]` is, at the
  arguments `t̄` that the equality gives, a type whose sort `κ[B[θ, t̄]]`, read in the signature, is
  of the quality of `κ_B`, and, at the nesting of `B`, a type of a sort that `U_n` bounds, followed
  by destructors of run time that do not depend on `d`.
  The observation of a term by `d` is related by `(®_x̄)` when `p` is used at run time.
  A recursive destructor, whose result is an instance of a type of the block, is one of them: the
  nesting of its result is the position that `mark` gives the type, and its results are related by
  the relation of this position at the instance `B[θ, t̄]`, by `(rt_λT)`.
  RFC: `\mathsf{rt}_{\lambda|\lambda}` -/
  | nested {D : Name} {mark : Name → Option RunNestLeaf} {Γ : Scope}
      {ν : Nesting RunNestLeaf Γ} {d : Name} {ns : List Name}
      {ps : List Parameter} {p q ς : Grade} {κ : Universe 0}
      {Θ : Telescope 0 Γ ps} {B : Term 0 (Γ.extend ps.length)} {ψ : ResultOwnership Grade ps.length}
      {ds : Destructors 0 (.secondOrder ps ψ :: Γ) ns} {θ : Subst 0 [] Γ} {SΘ : FieldsRel}
      {RΘ : RunFieldsRel} {i : Nat} (hi : sig.destructorCase D d = some i)
      (hν : B.nest mark (Nesting.liftN ps.length @ν) ≠ .plain)
      (hΘ : TelRel sig ι n below .type (fun _ => .plain) (Θ.subst θ) SΘ)
      (hRΘ : RunTelRel sig ι P n below (fun _ => .plain) (Θ.subst θ) RΘ)
      (R : Terms 0 [] → RunRel)
      (hR : ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms →
        RunNestRel sig ι P n below (B.nest mark (Nesting.liftN ps.length @ν))
          (B.subst (Subst.append θ ts.toSubst)) (R ts.terms))
      (G : RunObsRel)
      (hG : ∀ f, RunNestDesRel sig ι P n below D mark (Nesting.lift @ν) ds (Subst.snoc θ f) G)
      (hκB : ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms →
        ∃ k, (B.subst (Subst.append θ ts.toSubst)).IsTypeOfSort sig κ.quality k) :
      RunNestDesRel sig ι P n below D mark @ν (.cons (d := d) p q ς Θ B κ ψ ds) @θ fun H o a =>
        (p ∉ Mode.oneOne.erased → RunAbstractionRel P i ψ ς RΘ R (o d ps) H a) ∧ G H o a

end

end Sic.Core
