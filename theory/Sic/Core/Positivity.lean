module

public import Sic.Core.Positivity.Block
import Sic.Core.Syntax.Signature

/-!
# Strict Positivity

This module defines the strict positivity of annex 15 of RFC 36: a type is strictly positive in a
variable when the variable occurs in it only as the type itself, or as an argument of an instance of
a declared type at a parameter in which this type is declared strictly positive, and never in a
term.
Each type of a type declaration declares the parameters in which it is strictly positive, which the
formation of the declaration checks on its fields or on its destructors.

The judgment reads the syntax alone: the positions that the types of the block declare, and those
at which it marks the types of the signature, and no typing, so that the meaning of the instances
may use it.
For the result of a nested destructor in the types of its block, and for the fields of a data type
and the destructors of a codata type in its parameters, it marks the types of the signature that
have a map.
For the type of a nested field in the types of its block, it marks the codata types of the signature
without recursive or nested destructor, the types through which the meaning of a nested field goes.
Such a type is marked at a parameter below which its destructors nest it through such types only, so
that the marks hold at every depth.
The type of a nested field may also have at its head a codata type of the signature that has a
lifting, whose destructors nest its parameter, and itself, through such types only, and whose
arguments the judgment reads at the same positions.

The RFC names the variables, and says that a variable does not occur in a term.
With de Bruijn indices, a term in which a variable does not occur is a term of the scope without
this variable, renamed by the renaming that skips it.

ADE have no declared types, and no strict positivity.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {k : Nat}

/-! ## Variables That Do Not Occur

A variable does not occur in a term, in arguments or in a telescope that is the renaming of one of
the scope without this variable, by the renaming that skips it. -/

/-- The scope `Γ` without its variable `x`. -/
def Scope.remove : (Γ : Scope) → {e : Scope.Entry} → Var Γ e → Scope
  | _ :: Γ, _, .zero => Γ
  | e' :: Γ, _, .succ x => e' :: Scope.remove Γ x

/-- The renaming of the scope without the variable `x` that skips `x`, and so reaches every variable
but `x`. -/
def Var.skip : {Γ : Scope} → {e : Scope.Entry} → (x : Var Γ e) → Ren Γ (Scope.remove Γ x)
  | _ :: _, _, .zero => Ren.weaken
  | _ :: _, _, .succ x => Ren.lift (Var.skip x)

/-- `x ∉ t`: the variable `x` does not occur in the term `t`, which is a term of the scope without
`x`. -/
def Term.Avoids {Γ : Scope} {e : Scope.Entry} (t : Term k Γ) (x : Var Γ e) : Prop :=
  ∃ t' : Term k (Scope.remove Γ x), t = t'.rename x.skip

/-- `x ∉ t̄`: the variable `x` does not occur in the arguments `t̄`. -/
def Args.Avoids {Γ : Scope} {e : Scope.Entry} {ps : List Parameter} (ts : Args k Γ ps)
    (x : Var Γ e) : Prop :=
  ∃ ts' : Args k (Scope.remove Γ x) ps, ts = ts'.rename x.skip

/-- `x ∉ Θ`: the variable `x` does not occur in the telescope `Θ`. -/
def Telescope.Avoids {Γ : Scope} {e : Scope.Entry} {ps : List Parameter} (Θ : Telescope k Γ ps)
    (x : Var Γ e) : Prop :=
  ∃ Θ' : Telescope k (Scope.remove Γ x) ps, Θ = Θ'.rename x.skip

/-! ## Strictly Positive Types

The judgments of the strict positivity of the types, of the arguments of the instances, of the
fields and of the destructors are defined together, those of the types and of the arguments of the
instances reading each other. -/

mutual

/--
`Σ ⊢ A ⊕ X`: the type `A` is strictly positive in the variable `X`, where `marks` gives the
parameters in which each declared type of the signature is strictly positive, by their positions.
-/
inductive Term.Positive (marks : Name → Nat → Prop) :
    {Γ : Scope} → {e : Scope.Entry} → Var Γ e → Term k Γ → Prop where
  /-- A type in which the variable does not occur.
  RFC: `\oplus_{\notin}` -/
  | absent {Γ : Scope} {e : Scope.Entry} {x : Var Γ e} {A : Term k Γ} (h : A.Avoids x) :
      Term.Positive marks x A
  /-- The variable itself, applied to arguments in which it does not occur.
  RFC: `\oplus_X` -/
  | var {Γ : Scope} {e : Scope.Entry} {x : Var Γ e} {ts : Args k Γ e.params} (h : ts.Avoids x) :
      Term.Positive marks x (.var x ts)
  /-- An instance of a declared type, whose arguments are strictly positive in the variable.
  RFC: `\oplus_D` -/
  | inst {Γ Δ : Scope} {e : Scope.Entry} {x : Var Γ e} {D : Name} {qs : List Quality}
      {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ Δ}
      (h : InstanceArgs.Positive marks (marks D) x as) :
      Term.Positive marks x (.inst D qs ls ps as)

/-- `Σ ⊢_D ā ⊕ X`: the arguments `ā` of an instance of a declared type are strictly positive in the
variable `X`, where `head` gives the parameters of this type in which it is strictly positive, by
their positions, and `marks` those of the types in the arguments. -/
inductive InstanceArgs.Positive (marks : Name → Nat → Prop) :
    (Nat → Prop) → {Γ Δ : Scope} → {e : Scope.Entry} → Var Γ e → InstanceArgs k Γ Δ → Prop where
  /-- No argument.
  RFC: `\oplus_{\bar a\varepsilon}` -/
  | nil {head : Nat → Prop} {Γ : Scope} {e : Scope.Entry} {x : Var Γ e} :
      InstanceArgs.Positive marks head x .nil
  /-- The argument of a parameter in which the type is strictly positive.
  RFC: `\oplus_{\bar a,}` -/
  | positive {head : Nat → Prop} {Γ Δ : Scope} {e e' : Scope.Entry} {x : Var Γ e}
      {as : InstanceArgs k Γ Δ} {B : Term k (Γ.extend e'.params.length)} (hm : head Δ.length)
      (has : InstanceArgs.Positive marks head x as)
      (hB : Term.Positive marks (x.weakenN e'.params.length) B) :
      InstanceArgs.Positive marks head x (.snoc as B)
  /-- The argument of any parameter, in which the variable does not occur.
  RFC: `\oplus_{\bar a\notin}` -/
  | absent {head : Nat → Prop} {Γ Δ : Scope} {e e' : Scope.Entry} {x : Var Γ e}
      {as : InstanceArgs k Γ Δ} {B : Term k (Γ.extend e'.params.length)}
      (has : InstanceArgs.Positive marks head x as) (hB : B.Avoids (x.weakenN e'.params.length)) :
      InstanceArgs.Positive marks head x (.snoc as B)

end

/-- `Σ ⊢ Θ ⊕ X`: the fields `Θ` of a constructor are strictly positive in the variable `X`. -/
inductive Telescope.Positive (marks : Name → Nat → Prop) :
    {Γ : Scope} → {e : Scope.Entry} → Var Γ e →
    {ps : List Parameter} → Telescope k Γ ps → Prop where
  /-- No field.
  RFC: `\oplus_\varepsilon` -/
  | nil {Γ : Scope} {e : Scope.Entry} {x : Var Γ e} : Telescope.Positive marks x .nil
  /-- A field, followed by the fields after it.
  RFC: `\oplus_{\Theta,}` -/
  | cons {Γ : Scope} {e : Scope.Entry} {x : Var Γ e} {ps : List Parameter} {q : Grade}
      {p : Parameter} {A : Term k Γ} {Θ : Telescope k (.var :: Γ) ps}
      (hA : Term.Positive marks x A) (hΘ : Telescope.Positive marks (.succ x) Θ) :
      Telescope.Positive marks x (.cons q p A Θ)

theorem Telescope.Positive.cons_inv {marks : Name → Nat → Prop} {Γ : Scope} {e : Scope.Entry}
    {x : Var Γ e} {ps : List Parameter} {q : Grade} {p : Parameter} {A : Term k Γ}
    {Θ : Telescope k (.var :: Γ) ps} (h : Telescope.Positive marks x (.cons q p A Θ)) :
    Term.Positive marks x A ∧ Telescope.Positive marks (.succ x) Θ := by
  cases h with
  | cons hA hΘ => exact ⟨hA, hΘ⟩

/-- `Σ; 𝒟 ⊢ d̄ ⊕ X`: the destructors `d̄` of a codata type are strictly positive in the variable
`X`.
The formation of the destructors checks that no destructor depends on a destructor in whose result
such a variable occurs. -/
inductive Destructors.Positive (marks : Name → Nat → Prop) :
    {Γ : Scope} → {e : Scope.Entry} → Var Γ e → {ns : List Name} → Destructors k Γ ns → Prop where
  /-- No destructor.
  RFC: `\oplus_{\bar d\varepsilon}` -/
  | nil {Γ : Scope} {e : Scope.Entry} {x : Var Γ e} : Destructors.Positive marks x .nil
  /-- A destructor whose result is strictly positive in the variable, followed by the destructors
  after it.
  RFC: `\oplus_{\bar d|}` -/
  | cons {Γ : Scope} {e : Scope.Entry} {x : Var Γ e} {d : Name} {ns : List Name}
      {ps : List Parameter} {p q ς : Grade} {Θ : Telescope k Γ ps} {κs : List (Universe k)}
      {B : Term k (Γ.extend ps.length)} {κ : Universe k} {ψ : ResultOwnership Grade ps.length}
      {ds : Destructors k (.secondOrder ps ψ :: Γ) ns} (hΘ : Θ.Avoids x)
      (hB : Term.Positive marks (x.weakenN ps.length) B)
      (hds : Destructors.Positive marks (.succ x) ds) :
      Destructors.Positive marks x (.cons (d := d) p q ς Θ κs B κ ψ ds)

theorem Destructors.Positive.cons_inv {marks : Name → Nat → Prop} {Γ : Scope} {e : Scope.Entry}
    {x : Var Γ e} {d : Name} {ns : List Name} {ps : List Parameter} {p q ς : Grade}
    {Θ : Telescope k Γ ps} {κs : List (Universe k)}
    {B : Term k (Γ.extend ps.length)} {κ : Universe k}
    {ψ : ResultOwnership Grade ps.length} {ds : Destructors k (.secondOrder ps ψ :: Γ) ns}
    (h : Destructors.Positive marks x (.cons (d := d) p q ς Θ κs B κ ψ ds)) :
    Θ.Avoids x ∧ Term.Positive marks (x.weakenN ps.length) B ∧
      Destructors.Positive marks (.succ x) ds := by
  cases h with
  | cons hΘ hB hds => exact ⟨hΘ, hB, hds⟩

/-! ## Independence of the Positions

The formation of a block types the fields after a recursive or nested field, or after a field that
holds a parameter in which the type is strictly positive, without this field, and the destructors
after such a destructor likewise.
The types of these entries are thus the same, whatever the term that the entry with a position
has. -/

/-- No field of the fields `Θ`, whose variables of the scope have the nestings `Λ`, depends on a
field before it whose nesting has a position, where `mark` marks the types of a block: the fields
after such a field are a weakening. -/
def Telescope.Independent {α : Type} (mark : Name → Option α) : {Γ : Scope} → Nesting α Γ →
    {ps : List Parameter} → Telescope k Γ ps → Prop
  | _, _, _, .nil => True
  | _, Λ, _, .cons _ _ A Θ =>
    (A.nest mark @Λ ≠ .plain → ∃ Θ', Θ = Telescope.rename Ren.weaken Θ') ∧
      Θ.Independent mark (Nesting.lift @Λ)

/-- No destructor of the destructors `d̄`, whose variables of the scope have the nestings `Λ`,
depends on a destructor before it whose result has a position, where `mark` marks the types of a
block: the destructors after such a destructor are a weakening. -/
def Destructors.Independent {α : Type} (mark : Name → Option α) : {Γ : Scope} → Nesting α Γ →
    {ns : List Name} → Destructors k Γ ns → Prop
  | _, _, _, .nil => True
  | _, Λ, _, .cons (ps := ps) _ _ _ _ _ B _ _ ds =>
    (B.nest mark (Nesting.liftN ps.length @Λ) ≠ .plain →
      ∃ ds', ds = Destructors.rename Ren.weaken ds') ∧ ds.Independent mark (Nesting.lift @Λ)

/-- The fields and the destructors of the types of a signature, at an instance that the constraint
of their block admits, do not depend on those before them that have a position, at the positions of
the types of the block and at nestings of the parameters without position where the type does not
declare that it is strictly positive. -/
structure Signature.Independent (sig : Signature) : Prop where
  /-- The fields of the constructors of the data types. -/
  data : ∀ {decl : TypeDeclaration} {D : Name}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope}, sig.HasDataType D decl T →
    ∀ I, decl.constraint I → ∀ c ∈ T.constructors, ∀ {α : Type} (f : Name → α)
      (Λ : Nesting α decl.scope),
      (∀ {e : Scope.Entry} (x : Var decl.scope e), T.positive x.level = false → Λ x = .plain) →
      (c.fields I).Independent (Nest.marks decl.names f) @Λ
  /-- The destructors of the codata types. -/
  codata : ∀ {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}, sig.HasCodataType D decl T →
    ∀ I, decl.constraint I → ∀ {α : Type} (f : Name → α) (Λ : Nesting α decl.scope),
      (∀ {e : Scope.Entry} (x : Var decl.scope e), T.positive x.level = false → Λ x = .plain) →
      (T.body I).Independent (Nest.marks decl.names f) @Λ

/-! ## Placement of the Positions

A type goes through an instance of a declared type only at the parameters in which this type
declares that it is strictly positive, at every depth: the formation of a block checks it for the
parameters of the type and for the types of the block, on each field and on each destructor.
A type of the block at a position is at the uniform parameters themselves, so that what it nests is
placed as the parameters are. -/

mutual

/-- Each position of the type `A` lies, at every depth, at a parameter that `declared` holds of,
where `mark` marks the types of a block, `Λ` gives the nestings of the variables and `λ̄` those of
the parameters of the block: an instance of another declared type has its arguments with a position
at such parameters, and an instance of a type of the block has, at each of its parameters to which
`λ̄` gives a position, a variable of the nesting of this parameter, and is itself declared strictly
positive in it. -/
def Term.WellPlaced {α : Type} (declared : Name → Nat → Prop) (mark : Name → Option α)
    (νs : List (Nest α)) : {Γ : Scope} → Nesting α Γ → Term k Γ → Prop
  | Γ, Λ, .inst (Δ := Δ) D _ _ _ as =>
    match mark D with
    | some _ => ∀ (e : Scope.Entry) (y : Var Δ e), Nesting.ofArgs νs y ≠ .plain →
      declared D y.level ∧ ∃ x : Var Γ e, as.toSubst y = Var.eta x ∧ Λ x = Nesting.ofArgs νs y
    | none => (∀ (e : Scope.Entry) (y : Var Δ e), Nesting.ofArgs (as.nest mark @Λ) y ≠ .plain →
      declared D y.level) ∧ InstanceArgs.WellPlaced declared mark νs @Λ as
  | _, _, _ => True

/-- Each of the arguments `ā` satisfies `Term.WellPlaced`. -/
def InstanceArgs.WellPlaced {α : Type} (declared : Name → Nat → Prop) (mark : Name → Option α)
    (νs : List (Nest α)) : {Γ Δ : Scope} → Nesting α Γ → InstanceArgs k Γ Δ → Prop
  | _, _, _, .nil => True
  | _, _, Λ, .snoc (e := e) as B =>
    Term.WellPlaced declared mark νs (Nesting.liftN e.params.length @Λ) B ∧
      InstanceArgs.WellPlaced declared mark νs @Λ as

end

/-- The type of each field of `Θ` satisfies `Term.WellPlaced`. -/
def Telescope.WellPlaced {α : Type} (declared : Name → Nat → Prop) (mark : Name → Option α)
    (νs : List (Nest α)) : {Γ : Scope} → Nesting α Γ → {ps : List Parameter} → Telescope k Γ ps →
      Prop
  | _, _, _, .nil => True
  | _, Λ, _, .cons _ _ A Θ =>
    A.WellPlaced declared mark νs @Λ ∧ Θ.WellPlaced declared mark νs (Nesting.lift @Λ)

/-- The type of the result of each destructor of `d̄` satisfies `Term.WellPlaced`. -/
def Destructors.WellPlaced {α : Type} (declared : Name → Nat → Prop) (mark : Name → Option α)
    (νs : List (Nest α)) : {Γ : Scope} → Nesting α Γ → {ns : List Name} → Destructors k Γ ns →
      Prop
  | _, _, _, .nil => True
  | _, Λ, _, .cons (ps := ps) _ _ _ _ _ B _ _ ds =>
    B.WellPlaced declared mark νs (Nesting.liftN ps.length @Λ) ∧
      ds.WellPlaced declared mark νs (Nesting.lift @Λ)

/-! ## Declared Positions

The strict positivity of a block reads the parameters in which its own types are declared strictly
positive, and those in which either the codata types of the signature without recursive or nested
destructor are, at every depth, or the types of the signature have a map. -/

/-- The type `D` of the type declaration declares that it is strictly positive in its parameter at
the position `i`. -/
def TypeDeclaration.Positive (decl : TypeDeclaration) (D : Name) (i : Nat) : Prop :=
  (∃ T ∈ decl.dataTypes, T.name = D ∧ T.positive i) ∨
    ∃ T ∈ decl.codataTypes, T.name = D ∧ T.positive i

/-- The type `D` of the signature declares that it is strictly positive in its parameter at the
position `i`. -/
def Signature.Declares (sig : Signature) (D : Name) (i : Nat) : Prop :=
  ∃ decl, .typeDeclaration decl ∈ sig ∧ decl.Positive D i

/-- The positions of the fields and of the destructors of the types of a signature, at an instance
that the constraint of their block admits, lie at every depth at the parameters in which their
types are declared strictly positive, at the types of the block and at nestings of the parameters
without position where the type does not declare that it is strictly positive. -/
structure Signature.WellPlaced (sig : Signature) : Prop where
  /-- The fields of the constructors of the data types. -/
  data : ∀ {decl : TypeDeclaration} {D : Name}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope}, sig.HasDataType D decl T →
    ∀ I, decl.constraint I → ∀ c ∈ T.constructors, ∀ {α : Type} (f : Name → α)
      (νs : List (Nest α)),
      (∀ {e : Scope.Entry} (x : Var decl.scope e), T.positive x.level = false →
        Nesting.ofArgs νs x = .plain) →
      (c.fields I).WellPlaced sig.Declares (Nest.marks decl.names f) νs (Nesting.ofArgs νs)
  /-- The destructors of the codata types. -/
  codata : ∀ {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}, sig.HasCodataType D decl T →
    ∀ I, decl.constraint I → ∀ {α : Type} (f : Name → α) (νs : List (Nest α)),
      (∀ {e : Scope.Entry} (x : Var decl.scope e), T.positive x.level = false →
        Nesting.ofArgs νs x = .plain) →
      (T.body I).WellPlaced sig.Declares (Nest.marks decl.names f) νs (Nesting.ofArgs νs)

/-- What the casts read of the positions of a signature: the fields and the destructors after a
position do not depend on it, and the positions lie, at every depth, at the parameters in which the
types are declared strictly positive.
The formation of the signature checks both. -/
structure Signature.Positions (sig : Signature) : Prop where
  /-- The fields and the destructors do not depend on those before them that have a position. -/
  independent : sig.Independent
  /-- The positions lie at the parameters declared strictly positive. -/
  wellPlaced : sig.WellPlaced

/-- The codata type `D` of the signature is plain and strictly positive in its parameter at the
position `i`, at every depth: it declares it, none of its destructors is recursive or nested, at any
instance, and the declared types through which its destructors hold the parameter are such types.
RFC: `\mathsf{flat}_D` -/
inductive Signature.PlainAt (sig : Signature) : Name → Nat → Prop where
  /-- The marks `marks`, at which the destructors are strictly positive in the parameter at each
  admissible instance, are those of such types. -/
  | intro {D : Name} {i : Nat} {decl : TypeDeclaration}
      {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {marks : Name → Nat → Prop}
      (hT : sig.HasCodataType D decl T) (hi : T.positive i)
      (hplain : ∀ I, (T.body I).Plain decl.names) (hmarks : ∀ E j, marks E j → sig.PlainAt E j)
      (hpos : ∀ I, decl.constraint I → ∀ {e : Scope.Entry} (x : Var decl.scope e), x.level = i →
        (T.body I).Positive marks x) :
      sig.PlainAt D i

/-- `D ⊕ X ∈ Σ; 𝒟`: the strict positivity of the types of the nested fields of a block `𝒟` in the
types of the block reads in the signature `Σ` that the type `D` is strictly positive in its
parameter at the position `i`: a type of the block declares it, or a plain codata type of the
signature is so at every depth.
RFC: `\in_{\oplus\mathcal{D}}` -/
def Signature.PositiveIn (sig : Signature) (decl : TypeDeclaration) (D : Name) (i : Nat) : Prop :=
  decl.Positive D i ∨ sig.PlainAt D i

/-- The destructors `d̄` of a codata type `D` of a block of types named `names` may be lifted: they
hold no other type of the block than `D`, and hold it below plain codata types of the signature
only, each at a parameter in which it is strictly positive at every depth.
The lifting of several types needs type parameters of its own for each of them.
The branch of a nested destructor in a corecursor of the lifting is a corecursor of the lifting of
each type above the position, which computes its fields from the observations of the term lifted.
Below a type with a recursive destructor, the results of this destructor would be corecursors of the
inner lifting, beside those of the outer one, which the shape of a lifting does not tell apart. -/
structure Destructors.Liftable (sig : Signature) (names : List Name) (D : Name) {Γ : Scope}
    {ns : List Name} (ds : Destructors k Γ ns) : Prop where
  /-- The destructors hold no other type of the block. -/
  holdsOnly : ds.HoldsOnly names D
  /-- The declared types that hold the type are plain codata types. -/
  blockPositive : ds.BlockPositive sig.PlainAt names

/-- The codata type `D` of the block has a lifting: at any instance, its destructors may be lifted,
so that the lifting is a block of one type that the evaluation computes.
RFC: `\mathsf{liftable}_D` -/
def TypeDeclaration.LiftableCodata (sig : Signature) (decl : TypeDeclaration) (D : Name) : Prop :=
  ∀ T ∈ decl.codataTypes, T.name = D → ∀ I, (T.body I).Liftable sig decl.names D

/-- The block of data types of the type declaration has a map at its parameter at the position `i`:
each of its types is strictly positive in it, and the fields of each of its constructors, at any
instance, are recursive or hold no type of the block.
The map of a type of the block is the recursor of the block, which rebuilds each of its
constructors.
The formation of a type strictly positive in the parameter types the fields after a field in which
it occurs without this field, which the map may then change alone.
A block with a nested field has none, while the RFC gives one to a block whose nested fields hold
its types below plain codata types only. -/
def TypeDeclaration.DataMapAt (decl : TypeDeclaration) (i : Nat) : Prop :=
  ∀ T ∈ decl.dataTypes, T.positive i ∧ ∀ (I : Instance decl.sorts decl.grades),
    ∀ c ∈ T.constructors, ∀ ν ∈ (c.fields I).nest decl.names, ∀ νs, ν ≠ .inst νs

/-- The codata type `D` of the type declaration has a map at its parameter at the position `i`: each
type of its block that it reaches, at any instance, is strictly positive in it.
The map is the corecursor of `D`, which resumes the types that `D` reaches at the positions that the
results of their destructors hold, and leaves the other types of the block as they are. -/
def TypeDeclaration.CodataMapAt (decl : TypeDeclaration) (D : Name) (i : Nat) : Prop :=
  ∀ (I : Instance decl.sorts decl.grades), ∀ T ∈ decl.codataTypes, decl.Reaches I D T.name →
    T.positive i

/-- The codata type `D` of the signature has a lifting at its parameter at the position `i`, so that
the head of the type of a nested field may be one of its instances: it declares that it is strictly
positive in it, it has a lifting, and its destructors hold the parameter, at any admissible
instance, below itself and plain codata types only.
RFC: `\mathsf{heads}_D` -/
def Signature.RecursiveAt (sig : Signature) (D : Name) (i : Nat) : Prop :=
  ∃ (decl' : TypeDeclaration) (T : CodataType decl'.sorts decl'.grades decl'.levels decl'.scope),
    sig.HasCodataType D decl' T ∧ T.positive i ∧ decl'.LiftableCodata sig D ∧
      ∀ I, decl'.constraint I → ∀ {e : Scope.Entry} (x : Var decl'.scope e), x.level = i →
        (T.body I).Positive (sig.PositiveIn decl') x

/-- The declared type `D` of the signature has a map at its parameter at the position `i`, through
which a destructor may nest the types of its block: a codata type that has a map at it in its
declaration, or a data type whose block has one. -/
def Signature.HasMapAt (sig : Signature) (D : Name) (i : Nat) : Prop :=
  (∃ (decl' : TypeDeclaration)
    (T : CodataType decl'.sorts decl'.grades decl'.levels decl'.scope),
    sig.HasCodataType D decl' T ∧ decl'.CodataMapAt D i) ∨
  ∃ (decl' : TypeDeclaration) (T : DataType decl'.sorts decl'.grades decl'.levels decl'.scope),
    sig.HasDataType D decl' T ∧ decl'.DataMapAt i

/-- The strict positivity of the types that a block `𝒟` nests in its destructors, and of the fields
of its data types and the destructors of its codata types in their parameters, reads that the type
`D` is strictly positive in its parameter at the position `i`: a type of the block declares it, or
`D` has a map at it.
RFC: `\in_{\oplus\mathcal{D}}` -/
def Signature.MapsIn (sig : Signature) (decl : TypeDeclaration) (D : Name) (i : Nat) : Prop :=
  decl.Positive D i ∨ sig.HasMapAt D i

/-- `Σ; 𝒟 ⊢ A ⊕_λ X`: the type `A` of a nested field of the block `𝒟` is strictly positive in the
variable `X`: it is so at the marks of the block, or it is an instance of a codata type whose
arguments are so at the parameters at which this type has a lifting.
A codata type whose destructors are recursive or nested is thus admitted at the head of the type of
the field only, and no lifting of such a type lies below another lifting. -/
inductive Term.NestedPositive (sig : Signature) (decl : TypeDeclaration) {Γ : Scope}
    {e : Scope.Entry} (x : Var Γ e) : Term k Γ → Prop where
  /-- A type strictly positive in the variable at the marks of the block.
  RFC: `\oplus_\lambda` -/
  | positive {A : Term k Γ} (h : Term.Positive (sig.PositiveIn decl) x A) :
      Term.NestedPositive sig decl x A
  /-- An instance of a codata type that has a lifting.
  RFC: `\oplus_{\lambda D}` -/
  | recursive {Δ : Scope} {D : Name} {qs : List Quality} {ls : List (Level k)} {ps : List Grade}
      {as : InstanceArgs k Γ Δ}
      (h : InstanceArgs.Positive (sig.PositiveIn decl) (sig.RecursiveAt D) x as) :
      Term.NestedPositive sig decl x (.inst D qs ls ps as)

/-! ## Monotonicity

The strict positivity holds for all marks that hold where the marks that it reads do, such as those
of a signature with more entries. -/

mutual

theorem Term.Positive.mono {marks marks' : Name → Nat → Prop}
    (hm : ∀ D i, marks D i → marks' D i) :
    {Γ : Scope} → {e : Scope.Entry} → {x : Var Γ e} → {A : Term k Γ} →
      Term.Positive marks x A → Term.Positive marks' x A
  | _, _, _, _, .absent h => .absent h
  | _, _, _, _, .var h => .var h
  | _, _, _, _, .inst h => .inst (InstanceArgs.Positive.mono hm (hm _) h)

theorem InstanceArgs.Positive.mono {marks marks' : Name → Nat → Prop}
    (hm : ∀ D i, marks D i → marks' D i) {head head' : Nat → Prop}
    (hh : ∀ i, head i → head' i) :
    {Γ Δ : Scope} → {e : Scope.Entry} → {x : Var Γ e} → {as : InstanceArgs k Γ Δ} →
      InstanceArgs.Positive marks head x as → InstanceArgs.Positive marks' head' x as
  | _, _, _, _, _, .nil => .nil
  | _, _, _, _, _, .positive hD has hB =>
    .positive (hh _ hD) (InstanceArgs.Positive.mono hm hh has) (Term.Positive.mono hm hB)
  | _, _, _, _, _, .absent has hB => .absent (InstanceArgs.Positive.mono hm hh has) hB

end

theorem Destructors.Positive.mono {marks marks' : Name → Nat → Prop}
    (hm : ∀ D i, marks D i → marks' D i) {Γ : Scope} {e : Scope.Entry} {x : Var Γ e}
    {ns : List Name} {ds : Destructors k Γ ns} :
    Destructors.Positive marks x ds → Destructors.Positive marks' x ds
  | .nil => .nil
  | .cons hΘ hB hds => .cons hΘ (hB.mono hm) (Destructors.Positive.mono hm hds)

theorem Telescope.Positive.mono {marks marks' : Name → Nat → Prop}
    (hm : ∀ D i, marks D i → marks' D i) {Γ : Scope} {e : Scope.Entry} {x : Var Γ e}
    {ps : List Parameter} {Θ : Telescope k Γ ps} :
    Telescope.Positive marks x Θ → Telescope.Positive marks' x Θ
  | .nil => .nil
  | .cons hA hΘ => .cons (hA.mono hm) (Telescope.Positive.mono hm hΘ)

theorem Signature.PlainAt.mono {sig sig' : Signature} (hs : sig ⊆ sig') {D : Name} {i : Nat}
    (h : sig.PlainAt D i) : sig'.PlainAt D i := by
  induction h with
  | intro hT hi hplain _ hpos ih => exact .intro ⟨hs hT.1, hT.2⟩ hi hplain ih hpos

theorem Signature.PositiveIn.mono {sig sig' : Signature} (hs : sig ⊆ sig')
    {decl : TypeDeclaration} {D : Name} {i : Nat} (h : sig.PositiveIn decl D i) :
    sig'.PositiveIn decl D i :=
  h.imp_right (Signature.PlainAt.mono hs)

theorem Destructors.Liftable.mono {sig sig' : Signature} (hs : sig ⊆ sig') {names : List Name}
    {D : Name} {Γ : Scope} {ns : List Name} {ds : Destructors k Γ ns}
    (h : ds.Liftable sig names D) : ds.Liftable sig' names D :=
  ⟨h.holdsOnly, h.blockPositive.mono fun _ _ => Signature.PlainAt.mono hs⟩

/-- A codata type that has a lifting in a signature has one in a signature with more entries. -/
theorem TypeDeclaration.LiftableCodata.mono {sig sig' : Signature} (hs : sig ⊆ sig')
    {decl : TypeDeclaration} {D : Name} (h : decl.LiftableCodata sig D) :
    decl.LiftableCodata sig' D :=
  fun T hT hn I => (h T hT hn I).mono hs

theorem Signature.RecursiveAt.mono {sig sig' : Signature} (hs : sig ⊆ sig') {D : Name} {i : Nat}
    (h : sig.RecursiveAt D i) : sig'.RecursiveAt D i :=
  let ⟨decl', T, hT, hp, hl, hpos⟩ := h
  ⟨decl', T, ⟨hs hT.1, hT.2⟩, hp, hl.mono hs, fun I hI _ x hx =>
    (hpos I hI x hx).mono fun _ _ => Signature.PositiveIn.mono hs⟩

theorem Term.NestedPositive.mono {sig sig' : Signature} (hs : sig ⊆ sig') {decl : TypeDeclaration}
    {Γ : Scope} {e : Scope.Entry} {x : Var Γ e} {A : Term k Γ} :
    Term.NestedPositive sig decl x A → Term.NestedPositive sig' decl x A
  | .positive h => .positive (h.mono fun _ _ => Signature.PositiveIn.mono hs)
  | .recursive h => .recursive (h.mono (fun _ _ => Signature.PositiveIn.mono hs)
      fun _ => Signature.RecursiveAt.mono hs)

/-- The type of a nested field is strictly positive in a variable at the marks of the block or at
the codata types that have a lifting. -/
theorem Term.NestedPositive.toPositive {sig : Signature} {decl : TypeDeclaration} {Γ : Scope}
    {e : Scope.Entry} {x : Var Γ e} {A : Term k Γ} :
    Term.NestedPositive sig decl x A →
      Term.Positive (fun D i => sig.PositiveIn decl D i ∨ sig.RecursiveAt D i) x A
  | .positive h => h.mono fun _ _ => .inl
  | .recursive h => .inst (h.mono (fun _ _ => .inl) fun _ => .inr)

/-- The type of a nested field that is not an instance is strictly positive at the marks of the
block in each variable in which it is so as the type of a nested field. -/
theorem Term.NestedPositive.inst_or_positive (sig : Signature) (decl : TypeDeclaration)
    {Γ : Scope} (A : Term k Γ) :
    (∃ (D : Name) (qs : List Quality) (ls : List (Level k)) (ps : List Grade) (Δ : Scope)
      (as : InstanceArgs k Γ Δ), A = .inst D qs ls ps as) ∨
      ∀ {e : Scope.Entry} (x : Var Γ e), Term.NestedPositive sig decl x A →
        Term.Positive (sig.PositiveIn decl) x A := by
  cases A with
  | inst D qs ls ps as => exact .inl ⟨D, qs, ls, ps, _, as, rfl⟩
  | _ => exact .inr fun _ h => by cases h; assumption

theorem TypeDeclaration.Positive.mem_names {decl : TypeDeclaration} {D : Name} {i : Nat}
    (h : decl.Positive D i) : D ∈ decl.names := by
  rcases h with ⟨T, hT, rfl, -⟩ | ⟨T, hT, rfl, -⟩
  · exact TypeDeclaration.name_mem_names hT
  · exact TypeDeclaration.codata_name_mem_names hT

/-- A type that the strict positivity of a block of a signature with distinct names reads at a
parameter is a type of the block, or a codata type that may be at the head of the type of a nested
field. -/
theorem Signature.PositiveIn.positive_or_recursiveAt {sig : Signature} (hd : sig.Distinct)
    {decl : TypeDeclaration} {D : Name} {i : Nat} (h : sig.PositiveIn decl D i) :
    decl.Positive D i ∨ sig.RecursiveAt D i :=
  h.imp_right fun
    | .intro (decl := decl') (T := T) hT hi hplain hmarks hpos =>
      ⟨decl', T, hT, hi, fun T' hT' hn I => by
        obtain ⟨-, hTT⟩ := hd.hasCodataType_unique ⟨hT.1, hT', hn⟩ hT
        cases hTT
        exact ⟨(hplain I).holdsOnly D, (hplain I).blockPositive _⟩,
      fun I hI _ x hx => (hpos I hI x hx).mono fun E j h => .inr (hmarks E j h)⟩

/-- A codata type of a signature with distinct names, out of a block, that the strict positivity of
the block reads at a parameter, may be at the head of the type of a nested field. -/
theorem Signature.PositiveIn.recursiveAt {sig : Signature} (hd : sig.Distinct)
    {decl : TypeDeclaration} {D : Name} (hD : D ∉ decl.names) {i : Nat}
    (h : sig.PositiveIn decl D i) : sig.RecursiveAt D i :=
  (h.positive_or_recursiveAt hd).resolve_left fun h => hD h.mem_names

/-- The declaration of a codata type that may be at the head of the type of a nested field gives its
condition. -/
theorem Signature.RecursiveAt.inv {sig : Signature} (hd : sig.Distinct)
    {D : Name} {i : Nat} (h : sig.RecursiveAt D i) {decl : TypeDeclaration}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (hT : sig.HasCodataType D decl T) :
    decl.LiftableCodata sig D ∧
      ∀ I, decl.constraint I → ∀ {e : Scope.Entry} (x : Var decl.scope e), x.level = i →
        (T.body I).Positive (sig.PositiveIn decl) x := by
  obtain ⟨decl', T', hT', -, h⟩ := h
  obtain ⟨rfl, hTT⟩ := hd.hasCodataType_unique hT hT'
  cases hTT
  exact h

/-- The codata type that may be at the head of the type of a nested field has a map, since it
reaches itself only. -/
theorem Signature.RecursiveAt.codataMapAt {sig : Signature} (hd : sig.Distinct)
    {D : Name} {i : Nat} (h : sig.RecursiveAt D i) {decl : TypeDeclaration}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (hT : sig.HasCodataType D decl T) : decl.CodataMapAt D i := by
  obtain ⟨decl', T', hT', hp, hl, -⟩ := h
  obtain ⟨rfl, -⟩ := hd.hasCodataType_unique hT hT'
  intro I T₁ hT₁ hR
  have hn := (TypeDeclaration.reaches_iff_of_holdsOnly fun T₂ h₂ e =>
    (hl T₂ h₂ e I).holdsOnly).1 hR
  obtain ⟨-, hTT⟩ := hd.hasCodataType_unique ⟨hT.1, hT₁, hn⟩ hT'
  cases hTT
  exact hp

/-- A codata type of the signature that has a map has it in its declaration. -/
theorem Signature.HasMapAt.codataMapAt {sig : Signature} (hd : sig.Distinct)
    {D : Name} {i : Nat} (h : sig.HasMapAt D i) {decl : TypeDeclaration}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (hT : sig.HasCodataType D decl T) : decl.CodataMapAt D i := by
  rcases h with ⟨decl', T', hT', hm⟩ | ⟨decl', T', hT', -⟩
  · obtain ⟨rfl, -⟩ := hd.hasCodataType_unique hT hT'
    exact hm
  · exact (hd.not_hasDataType_hasCodataType hT' hT).elim

/-- A data type of the signature that has a map has it in its block. -/
theorem Signature.HasMapAt.dataMapAt {sig : Signature} (hd : sig.Distinct)
    {D : Name} {i : Nat} (h : sig.HasMapAt D i) {decl : TypeDeclaration}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope}
    (hT : sig.HasDataType D decl T) : decl.DataMapAt i := by
  rcases h with ⟨decl', T', hT', -⟩ | ⟨decl', T', hT', hm⟩
  · exact (hd.not_hasDataType_hasCodataType hT hT').elim
  · obtain ⟨rfl, -⟩ := hd.hasDataType_unique hT hT'
    exact hm

/-- The codata type that may be at the head of the type of a nested field has a map in the
signature. -/
theorem Signature.RecursiveAt.hasMapAt {sig : Signature} (hd : sig.Distinct) {D : Name} {i : Nat}
    (h : sig.RecursiveAt D i) : sig.HasMapAt D i :=
  let ⟨decl, T, hT, _⟩ := h
  .inl ⟨decl, T, hT, h.codataMapAt hd hT⟩

theorem Signature.HasMapAt.mono {sig sig' : Signature} (hs : sig ⊆ sig') {D : Name} {i : Nat}
    (h : sig.HasMapAt D i) : sig'.HasMapAt D i :=
  h.imp (fun ⟨decl', T, hT, hm⟩ => ⟨decl', T, ⟨hs hT.1, hT.2⟩, hm⟩)
    fun ⟨decl', T, hT, hm⟩ => ⟨decl', T, ⟨hs hT.1, hT.2⟩, hm⟩

/-- A type that has a map is a type of an entry of the signature. -/
theorem Signature.HasMapAt.hasDeclaredType {sig : Signature} {D : Name} {i : Nat}
    (h : sig.HasMapAt D i) : ∃ decl, sig.HasDeclaredType D decl := by
  rcases h with ⟨decl, T, hT, -⟩ | ⟨decl, T, hT, -⟩
  · exact ⟨decl, hT.1, .inr ⟨T, hT.2⟩⟩
  · exact ⟨decl, hT.1, .inl ⟨T, hT.2⟩⟩

/-- A type of a block whose names are fresh, strictly positive in a parameter at the marks of the
maps, declares it. -/
theorem Signature.MapsIn.positive {sig : Signature} {decl : TypeDeclaration}
    (fresh : ∀ e ∈ sig, ∀ D ∈ decl.names, D ∉ e.names) {D : Name} (hD : D ∈ decl.names) {i : Nat}
    (h : sig.MapsIn decl D i) : decl.Positive D i :=
  h.resolve_right fun hm =>
    let ⟨_, hT⟩ := hm.hasDeclaredType
    fresh _ hT.1 D hD hT.mem_names

theorem Signature.MapsIn.mono {sig sig' : Signature} (hs : sig ⊆ sig') {decl : TypeDeclaration}
    {D : Name} {i : Nat} (h : sig.MapsIn decl D i) : sig'.MapsIn decl D i :=
  h.imp_right (Signature.HasMapAt.mono hs)

theorem Signature.PositiveIn.mapsIn {sig : Signature} (hd : sig.Distinct) {decl : TypeDeclaration}
    {D : Name} {i : Nat} (h : sig.PositiveIn decl D i) : sig.MapsIn decl D i :=
  (h.positive_or_recursiveAt hd).imp_right fun h => h.hasMapAt hd

end Sic.Core
