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
It also defines the condition on the positions of a signature of annex 21, that they are independent
and placed, which the equality of a cast with its term asks for.

The judgment reads the syntax alone: the positions that the types of the block declare, and those
at which it marks the types of the signature, and no typing, so that the meaning of the instances
may use it.
For the result of a nested destructor in the types of its block, and for the fields of a data type
and the destructors of a codata type in its parameters, it marks the types of the signature that
have a map.
For the type of a nested field in the types of its block, it marks the codata types of the signature
without recursive or nested destructor, the types through which the meaning of a nested field goes.
Such a type is marked at a parameter below which its destructors nest it through such types only, so
that the marks hold at every depth, and whose type is written as a sort, over its telescope, which
the lifting of the type asks for.
The type of a nested field may also have at its head a codata type of the signature that has a
lifting, whose destructors nest its parameter, and itself, through such types only, whose arguments
the judgment reads at the same positions, and whose parameter has a type written as a sort too.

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
after such a field are a weakening.
RFC: `\mathsf{independent}_\Theta` -/
def Telescope.Independent {α : Type} (mark : Name → Option α) : {Γ : Scope} → Nesting α Γ →
    {ps : List Parameter} → Telescope k Γ ps → Prop
  | _, _, _, .nil => True
  | _, Λ, _, .cons _ _ A Θ =>
    (A.nest mark @Λ ≠ .plain → ∃ Θ', Θ = Telescope.rename Ren.weaken Θ') ∧
      Θ.Independent mark (Nesting.lift @Λ)

/-- No destructor of the destructors `d̄`, whose variables of the scope have the nestings `Λ`,
depends on a destructor before it whose result has a position, where `mark` marks the types of a
block: the destructors after such a destructor are a weakening.
RFC: `\mathsf{independent}_{\bar d}` -/
def Destructors.Independent {α : Type} (mark : Name → Option α) : {Γ : Scope} → Nesting α Γ →
    {ns : List Name} → Destructors k Γ ns → Prop
  | _, _, _, .nil => True
  | _, Λ, _, .cons (ps := ps) _ _ _ _ _ B _ _ ds =>
    (B.nest mark (Nesting.liftN ps.length @Λ) ≠ .plain →
      ∃ ds', ds = Destructors.rename Ren.weaken ds') ∧ ds.Independent mark (Nesting.lift @Λ)

/-! ## Placement of the Positions

A type goes through an instance of a declared type only at the parameters in which this type
declares that it is strictly positive, at every depth: the formation of a block checks it for the
parameters of the type and for the types of the block, on each field and on each destructor.
A type of the block at a position has these parameters themselves as arguments, so that its own
fields or destructors have their positions at the same parameters. -/

mutual

/-- The type `A` is placed: its positions lie, at every depth, at parameters that `declared` holds
of, where `mark` marks the types of a block of scope `Δ₀`, `Λ` gives the nestings of the variables
and `positive` holds of the positions of the parameters `Π` of the block that have one.
An instance of a type of the block has each parameter of `Π` itself as its argument, at a parameter
in which it is declared strictly positive too: this argument is the variable of the same level,
since the variables of `A` are those of the block, then those bound after them.
An instance of another declared type has its arguments with a position at such parameters, and its
arguments are placed.
Any other type is placed.
The RFC takes an instance of a type of the block at the parameters of the block, which `Δ = Δ₀`
states since the syntax admits an instance at any scope.
RFC: `\mathsf{placed}_A` -/
def Term.WellPlaced {α : Type} (declared : Name → Nat → Prop) (Δ₀ : Scope) (positive : Nat → Bool)
    (mark : Name → Option α) : {Γ : Scope} → Nesting α Γ → Term k Γ → Prop
  | Γ, Λ, .inst (Δ := Δ) D _ _ _ as =>
    match mark D with
    | some _ => Δ = Δ₀ ∧ ∀ (e : Scope.Entry) (y : Var Δ e), positive y.level = true →
      declared D y.level ∧ ∃ x : Var Γ e, as.toSubst y = Var.eta x ∧ x.level = y.level
    | none => (∀ (e : Scope.Entry) (y : Var Δ e), Nesting.ofArgs (as.nest mark @Λ) y ≠ .plain →
      declared D y.level) ∧ InstanceArgs.WellPlaced declared Δ₀ positive mark @Λ as
  | _, _, _ => True

/-- Each of the arguments `ā` is placed. -/
def InstanceArgs.WellPlaced {α : Type} (declared : Name → Nat → Prop) (Δ₀ : Scope)
    (positive : Nat → Bool) (mark : Name → Option α) :
    {Γ Δ : Scope} → Nesting α Γ → InstanceArgs k Γ Δ → Prop
  | _, _, _, .nil => True
  | _, _, Λ, .snoc (e := e) as B =>
    Term.WellPlaced declared Δ₀ positive mark (Nesting.liftN e.params.length @Λ) B ∧
      InstanceArgs.WellPlaced declared Δ₀ positive mark @Λ as

end

/-- The type of each field of `Θ` is placed.
RFC: `\mathsf{placed}_\Theta` -/
def Telescope.WellPlaced {α : Type} (declared : Name → Nat → Prop) (Δ₀ : Scope)
    (positive : Nat → Bool) (mark : Name → Option α) :
    {Γ : Scope} → Nesting α Γ → {ps : List Parameter} → Telescope k Γ ps → Prop
  | _, _, _, .nil => True
  | _, Λ, _, .cons _ _ A Θ =>
    A.WellPlaced declared Δ₀ positive mark @Λ ∧
      Θ.WellPlaced declared Δ₀ positive mark (Nesting.lift @Λ)

/-- The type of the result of each destructor of `d̄` is placed.
RFC: `\mathsf{placed}_{\bar d}` -/
def Destructors.WellPlaced {α : Type} (declared : Name → Nat → Prop) (Δ₀ : Scope)
    (positive : Nat → Bool) (mark : Name → Option α) :
    {Γ : Scope} → Nesting α Γ → {ns : List Name} → Destructors k Γ ns → Prop
  | _, _, _, .nil => True
  | _, Λ, _, .cons (ps := ps) _ _ _ _ _ B _ _ ds =>
    B.WellPlaced declared Δ₀ positive mark (Nesting.liftN ps.length @Λ) ∧
      ds.WellPlaced declared Δ₀ positive mark (Nesting.lift @Λ)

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

/-- What the positions of `nest_{𝒟; Π}` hold at the types of the block `𝒟`: the names of these
types.
RFC: `\mathsf{nest}_{\mathcal{D};\Pi}` -/
abbrev TypeDeclaration.marks (decl : TypeDeclaration) : Name → Option (Name ⊕ Nat) :=
  Nest.marks decl.names .inl

/-- The nestings that `nest_{𝒟; Π}` gives the variables, those of `nest_Π`, whose positions are not
types of the block.
RFC: `\mathsf{nest}_{\mathcal{D};\Pi}` -/
def Nesting.ofParameters {Γ : Scope} (positive : Nat → Bool) : Nesting (Name ⊕ Nat) Γ :=
  Nesting.map .inr (Nesting.ofPositive positive)

/-- The positions of the signature are independent and placed: the fields and the destructors of the
types of its blocks are, in their block and in the parameters in which their type declares that it
is strictly positive, at each instance that the constraint of the block admits.
The casts read it, and the formation of the signature checks it.
RFC: `\mathsf{positions}` -/
structure Signature.Positions (sig : Signature) : Prop where
  /-- The fields of the constructors of the data types. -/
  data : ∀ {decl : TypeDeclaration} {D : Name}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope}, sig.HasDataType D decl T →
    ∀ I, decl.constraint I → ∀ c ∈ T.constructors,
      (c.fields I).Independent decl.marks (Nesting.ofParameters T.positive) ∧
        (c.fields I).WellPlaced sig.Declares decl.scope T.positive decl.marks
          (Nesting.ofParameters T.positive)
  /-- The destructors of the codata types. -/
  codata : ∀ {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}, sig.HasCodataType D decl T →
    ∀ I, decl.constraint I →
      (T.body I).Independent decl.marks (Nesting.ofParameters T.positive) ∧
        (T.body I).WellPlaced sig.Declares decl.scope T.positive decl.marks
          (Nesting.ofParameters T.positive)

/-- The type of the parameter of the context at the position `i`, the first parameter at `0`, is
written as a sort, over its telescope, so that the parameter is a type at the variables of this
telescope.
The lifting of a type at a parameter has a motive over a term of this parameter, which thus has to
be a type.
The strict positivity does not give it: a parameter that occurs in no destructor is strictly
positive whatever its type is, and a parameter may be a type at the arguments that a destructor
gives it and not at the variables of its telescope.
The condition excludes both, at the cost of a parameter whose type is equal to a sort and not
written as one, such as a constant defined as a sort, since it reads the syntax alone. -/
def Context.SortAt (i : Nat) : {Δ : Scope} → Context k Δ → Prop
  | _, .empty => True
  | _, .var (Γ := Δ) ctx A => ctx.SortAt i ∧ (Δ.length = i → ∃ κ, A = .sort κ)
  | _, .secondOrder (Γ := Δ) ctx _ A _ => ctx.SortAt i ∧ (Δ.length = i → ∃ κ, A = .sort κ)

/-- The codata type `D` of the signature is plain and strictly positive in its parameter at the
position `i`, at every depth: it declares it, none of its destructors is recursive or nested, at any
instance, and the declared types through which its destructors hold the parameter are such types.
The type of this parameter is written as a sort, over its telescope, at any admissible instance, as
`Context.SortAt` states with what it excludes, so that `D` may be lifted at the parameter, and these
declared types at theirs.
RFC: `\mathsf{flat}_D` -/
inductive Signature.PlainAt (sig : Signature) : Name → Nat → Prop where
  /-- The marks `marks`, at which the destructors are strictly positive in the parameter at each
  admissible instance, are those of such types. -/
  | intro {D : Name} {i : Nat} {decl : TypeDeclaration}
      {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {marks : Name → Nat → Prop}
      (hT : sig.HasCodataType D decl T) (hi : T.positive i)
      (hplain : ∀ I, (T.body I).Plain decl.names) (hmarks : ∀ E j, marks E j → sig.PlainAt E j)
      (hpos : ∀ I, decl.constraint I → ∀ {e : Scope.Entry} (x : Var decl.scope e), x.level = i →
        (T.body I).Positive marks x)
      (hsort : ∀ I, decl.constraint I → (decl.params I).SortAt i) :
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
inner lifting, beside those of the outer one, which the shape of a lifting does not tell apart.
RFC: `\mathsf{liftable}_{\bar d}` -/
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
A block with a nested field has none: to rebuild such a field, the map would need a term that reads
the field and its recursive result together. -/
def TypeDeclaration.DataMapAt (decl : TypeDeclaration) (i : Nat) : Prop :=
  ∀ T ∈ decl.dataTypes, T.positive i ∧ ∀ (I : Instance decl.sorts decl.grades),
    ∀ c ∈ T.constructors, ∀ ν ∈ (c.fields I).nest decl.names, ∀ νs, ν ≠ .inst νs

/-- The block of codata types of the type declaration has a map at its parameter at the position
`i`: each of its types is strictly positive in it.
The map of a type of the block is the corecursor of the block, which resumes the results of the
destructors of its types at the positions that they hold. -/
def TypeDeclaration.CodataMapAt (decl : TypeDeclaration) (i : Nat) : Prop :=
  ∀ T ∈ decl.codataTypes, T.positive i

/-- The codata type `D` of the signature has a lifting at its parameter at the position `i`, so that
the head of the type of a nested field may be one of its instances: it declares that it is strictly
positive in it, its destructors may be lifted, and hold the parameter, at any admissible instance,
below itself and plain codata types only, and the type of the parameter is written as a sort, over
its telescope, at any such instance, as `Context.SortAt` states with what it excludes.
RFC: `\mathsf{heads}_D` -/
def Signature.RecursiveAt (sig : Signature) (D : Name) (i : Nat) : Prop :=
  ∃ (decl' : TypeDeclaration) (T : CodataType decl'.sorts decl'.grades decl'.levels decl'.scope),
    sig.HasCodataType D decl' T ∧ T.positive i ∧ decl'.LiftableCodata sig D ∧
      (∀ I, decl'.constraint I → ∀ {e : Scope.Entry} (x : Var decl'.scope e), x.level = i →
        (T.body I).Positive (sig.PositiveIn decl') x) ∧
      ∀ I, decl'.constraint I → (decl'.params I).SortAt i

/-- The declared type `D` of the signature has a map at its parameter at the position `i`, through
which a destructor may nest the types of its block: a codata type or a data type whose block has a
map at it.
RFC: `\mathsf{maps}_D` -/
def Signature.HasMapAt (sig : Signature) (D : Name) (i : Nat) : Prop :=
  (∃ (decl' : TypeDeclaration)
    (T : CodataType decl'.sorts decl'.grades decl'.levels decl'.scope),
    sig.HasCodataType D decl' T ∧ decl'.CodataMapAt i) ∨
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
  | intro hT hi hplain _ hpos hsort ih => exact .intro ⟨hs hT.1, hT.2⟩ hi hplain ih hpos hsort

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
  let ⟨decl', T, hT, hp, hl, hpos, hsort⟩ := h
  ⟨decl', T, ⟨hs hT.1, hT.2⟩, hp, hl.mono hs, fun I hI _ x hx =>
    (hpos I hI x hx).mono fun _ _ => Signature.PositiveIn.mono hs, hsort⟩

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

/-- A codata type of a signature with distinct names, out of a block, that the strict positivity of
the block reads at a parameter, may be at the head of the type of a nested field. -/
theorem Signature.PositiveIn.recursiveAt {sig : Signature} (hd : sig.Distinct)
    {decl : TypeDeclaration} {D : Name} (hD : D ∉ decl.names) {i : Nat}
    (h : sig.PositiveIn decl D i) : sig.RecursiveAt D i :=
  match h.resolve_left fun h => hD h.mem_names with
  | .intro (decl := decl') (T := T) hT hi hplain hmarks hpos hsort =>
    ⟨decl', T, hT, hi, fun T' hT' hn I => by
      obtain ⟨-, hTT⟩ := hd.hasCodataType_unique ⟨hT.1, hT', hn⟩ hT
      cases hTT
      exact ⟨(hplain I).holdsOnly D, (hplain I).blockPositive _⟩,
    fun I hI _ x hx => (hpos I hI x hx).mono fun E j h => .inr (hmarks E j h), hsort⟩

/-- The declaration of a codata type that may be at the head of the type of a nested field gives its
condition. -/
theorem Signature.RecursiveAt.inv {sig : Signature} (hd : sig.Distinct)
    {D : Name} {i : Nat} (h : sig.RecursiveAt D i) {decl : TypeDeclaration}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (hT : sig.HasCodataType D decl T) :
    decl.LiftableCodata sig D ∧
      ∀ I, decl.constraint I → ∀ {e : Scope.Entry} (x : Var decl.scope e), x.level = i →
        (T.body I).Positive (sig.PositiveIn decl) x := by
  obtain ⟨decl', T', hT', -, hl, hpos, -⟩ := h
  obtain ⟨rfl, hTT⟩ := hd.hasCodataType_unique hT hT'
  cases hTT
  exact ⟨hl, hpos⟩

/-- The codata type that may be at the head of the type of a nested field declares that it is
strictly positive in the parameter. -/
theorem Signature.RecursiveAt.positive {sig : Signature} (hd : sig.Distinct)
    {D : Name} {i : Nat} (h : sig.RecursiveAt D i) {decl : TypeDeclaration}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (hT : sig.HasCodataType D decl T) : T.positive i := by
  obtain ⟨decl', T', hT', hp, -⟩ := h
  obtain ⟨rfl, hTT⟩ := hd.hasCodataType_unique hT hT'
  cases hTT
  exact hp

/-- The codata type that may be at the head of the type of a nested field has a sort as the type of
the parameter, over its telescope, at each admissible instance. -/
theorem Signature.RecursiveAt.sortAt {sig : Signature} (hd : sig.Distinct)
    {D : Name} {i : Nat} (h : sig.RecursiveAt D i) {decl : TypeDeclaration}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (hT : sig.HasCodataType D decl T) :
    ∀ I, decl.constraint I → (decl.params I).SortAt i := by
  obtain ⟨decl', T', hT', -, -, -, hsort⟩ := h
  obtain ⟨rfl, -⟩ := hd.hasCodataType_unique hT hT'
  exact hsort

/-- A codata type of the signature that has a map has it in its block. -/
theorem Signature.HasMapAt.codataMapAt {sig : Signature} (hd : sig.Distinct)
    {D : Name} {i : Nat} (h : sig.HasMapAt D i) {decl : TypeDeclaration}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (hT : sig.HasCodataType D decl T) : decl.CodataMapAt i := by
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

theorem Signature.HasMapAt.mono {sig sig' : Signature} (hs : sig ⊆ sig') {D : Name} {i : Nat}
    (h : sig.HasMapAt D i) : sig'.HasMapAt D i :=
  h.imp (fun ⟨decl', T, hT, hm⟩ => ⟨decl', T, ⟨hs hT.1, hT.2⟩, hm⟩)
    fun ⟨decl', T, hT, hm⟩ => ⟨decl', T, ⟨hs hT.1, hT.2⟩, hm⟩

theorem Signature.Declares.mono {sig sig' : Signature} (hs : sig ⊆ sig') {D : Name} {i : Nat}
    (h : sig.Declares D i) : sig'.Declares D i :=
  let ⟨decl, hdecl, hp⟩ := h
  ⟨decl, hs hdecl, hp⟩

/-- A type that has a map at a parameter declares it. -/
theorem Signature.HasMapAt.declares {sig : Signature} {D : Name} {i : Nat}
    (h : sig.HasMapAt D i) : sig.Declares D i := by
  rcases h with ⟨decl, T, hT, hm⟩ | ⟨decl, T, hT, hm⟩
  · exact ⟨decl, hT.1, .inr ⟨T, hT.2.1, hT.2.2, hm T hT.2.1⟩⟩
  · exact ⟨decl, hT.1, .inl ⟨T, hT.2.1, hT.2.2, (hm T hT.2.1).1⟩⟩

/-- A type that has a map is a type of an entry of the signature. -/
theorem Signature.HasMapAt.hasDeclaredType {sig : Signature} {D : Name} {i : Nat}
    (h : sig.HasMapAt D i) : ∃ decl, sig.HasDeclaredType D decl := by
  rcases h with ⟨decl, T, hT, -⟩ | ⟨decl, T, hT, -⟩
  · exact ⟨decl, hT.1, .inr ⟨T, hT.2⟩⟩
  · exact ⟨decl, hT.1, .inl ⟨T, hT.2⟩⟩

/-- A codata type that may be at the head of the type of a nested field at a parameter declares
it. -/
theorem Signature.RecursiveAt.declares {sig : Signature} {D : Name} {i : Nat}
    (h : sig.RecursiveAt D i) : sig.Declares D i :=
  let ⟨decl, T, hT, hp, _⟩ := h
  ⟨decl, hT.1, .inr ⟨T, hT.2.1, hT.2.2, hp⟩⟩

/-- A plain codata type of the signature strictly positive in a parameter at every depth declares
it. -/
theorem Signature.PlainAt.declares {sig : Signature} {D : Name} {i : Nat}
    (h : sig.PlainAt D i) : sig.Declares D i := by
  cases h with
  | intro hT hi _ _ _ _ => exact ⟨_, hT.1, .inr ⟨_, hT.2.1, hT.2.2, hi⟩⟩

/-- A type of a block whose names are fresh declares each parameter that it or a type of the
signature of its name declares. -/
theorem Signature.Declares.positive {sig : Signature} {decl : TypeDeclaration}
    (fresh : ∀ e ∈ sig, ∀ D ∈ decl.names, D ∉ e.names) {D : Name} (hD : D ∈ decl.names) {i : Nat}
    (h : decl.Positive D i ∨ sig.Declares D i) : decl.Positive D i :=
  h.resolve_right fun ⟨_, hdecl, hp⟩ => fresh _ hdecl D hD hp.mem_names

/-- A type out of a block, strictly positive in a parameter at the marks of the maps, has a map at
this parameter. -/
theorem Signature.MapsIn.hasMapAt {sig : Signature} {decl : TypeDeclaration} {D : Name}
    (hD : D ∉ decl.names) {i : Nat} (h : sig.MapsIn decl D i) : sig.HasMapAt D i :=
  h.resolve_left fun h => hD h.mem_names

/-- A type of a block whose names are fresh, strictly positive in a parameter at the marks of the
maps, declares it. -/
theorem Signature.MapsIn.positive {sig : Signature} {decl : TypeDeclaration}
    (fresh : ∀ e ∈ sig, ∀ D ∈ decl.names, D ∉ e.names) {D : Name} (hD : D ∈ decl.names) {i : Nat}
    (h : sig.MapsIn decl D i) : decl.Positive D i :=
  Signature.Declares.positive fresh hD (h.imp_right Signature.HasMapAt.declares)

/-- A type of a block whose names are fresh, strictly positive in a parameter at the marks of the
nested fields, declares it. -/
theorem Signature.PositiveIn.positive {sig : Signature} {decl : TypeDeclaration}
    (fresh : ∀ e ∈ sig, ∀ D ∈ decl.names, D ∉ e.names) {D : Name} (hD : D ∈ decl.names) {i : Nat}
    (h : sig.PositiveIn decl D i) : decl.Positive D i :=
  Signature.Declares.positive fresh hD (h.imp_right Signature.PlainAt.declares)

theorem Signature.MapsIn.mono {sig sig' : Signature} (hs : sig ⊆ sig') {decl : TypeDeclaration}
    {D : Name} {i : Nat} (h : sig.MapsIn decl D i) : sig'.MapsIn decl D i :=
  h.imp_right (Signature.HasMapAt.mono hs)

end Sic.Core
