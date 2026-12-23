module

public import Sic.Core.Nesting.Relation
public import Sic.Core.Positivity
public import Sic.Core.Prelude
import Sic.Core.Syntax.Signature

/-!
# Resumption

This module defines the resumption of the branch of a destructor of a corecursor: the term that an
observation of the corecursor gives from the term of its branch, whose type holds the types of the
positions of the states of the block at the positions of the nesting of the result of the
destructor, `Term.branchResult`.
Each position holds what the resumption does at it, `Position`: at a position of the corecursor, the
resumption is `Term.observed`, which unpacks a new state into the corecursor or gives a term already
built; at an instance of a codata type that has a map, the corecursor from the term itself, whose
state of each type of the block is a term of this type, and whose branch of each destructor of the
type resumes the observation of the state by it, at the nesting of its result, whose positions at
the types of the block give a new state of this corecursor.

The map of a declared type is not a term of its own: the resumption derives it from the declaration,
by the eliminators of the type, as the recursive results of the nested fields of a data type do,
`Term.NestedResult`.
The destructors of a codata type that has a map reach no other type of its block, so that the
branches of the destructors of the other types are never observed, and hold the state itself.

ADE have no declared types, and no corecursor.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {k : Nat}

/-! ## Positions

The nesting at which a term is resumed holds at each position what the resumption does at it.
The type `T` of the resumption stands for two types: the term has the type `T` at the positions of
the states of the corecursor, which `Nest.source` gives, and its resumption the type `T` at the
positions of the new states of the maps, `Term.targetIn`. -/

/-- What a resumption does at a position. -/
inductive Position where
  /-- Resumes the position into the corecursor, at the type `D` of its block. -/
  | corec (D : Name) : Position
  /-- Gives the term as a new state of the map of a type of the block of `decl`, at an instance
  whose arguments have the nestings `λ̄`. -/
  | next (decl : TypeDeclaration) (νs : List (Nest Position)) : Position

mutual

/-- The nesting of an instance at a position, whose positions hold the types of the block of the
corecursor. -/
def Position.source : Position → Nest Name
  | .corec D => .direct D
  | .next _ νs => .inst (Nest.sources νs)

/-- The nesting `λ`, whose positions hold the types of the block of the corecursor. -/
def Nest.source : Nest Position → Nest Name
  | .plain => .plain
  | .direct b => b.source
  | .inst νs => .inst (Nest.sources νs)

/-- The nestings `λ̄`, whose positions hold the types of the block of the corecursor. -/
def Nest.sources : List (Nest Position) → List (Nest Name)
  | [] => []
  | ν :: νs => ν.source :: Nest.sources νs

end

mutual

/-- The type `T` whose instances at the positions of `λ` that give a new state of a map are replaced
by the types of the positions of this map, whose states are the terms of `T` at the positions of the
states `Ss`, `Term.positionsIn`.
The positions below an instance require the ownership `11ᵖ` of their terms already built. -/
def Term.targetIn (names : List Name) (κ : Universe k) (r χ : Grade) :
    {Γ : Scope} → States k Γ → Nest Position → Term k Γ → Term k Γ
  | _, Ss, .direct (.next decl νs), T =>
    match T with
    | .inst E qs ls ps as =>
      if hI : decl.AsMany qs ls ps then
        .positions hI.sort Grade.one χ
          (.cons .zero ⟨Grade.one, Grade.one⟩ (.inst E qs ls ps
            (InstanceArgs.positionsIn names κ r Ss (Nest.sources νs) as)) .nil) [hI.sort]
          (.inst E qs ls ps (InstanceArgs.targetIn names κ r Ss νs as))
      else .inst E qs ls ps as
    | T => T
  | _, Ss, .inst νs, T =>
    match T with
    | .inst E qs ls ps as => .inst E qs ls ps (InstanceArgs.targetIn names κ r Ss νs as)
    | T => T
  | _, _, _, T => T
termination_by structural _ _ _ T => T

/-- The arguments `ā` of an instance, each at the positions of its nesting in `λ̄` that give a new
state of a map, `Term.targetIn`, the last one first. -/
def InstanceArgs.targetIn (names : List Name) (κ : Universe k) (r : Grade) :
    {Γ Δ : Scope} → States k Γ → List (Nest Position) → InstanceArgs k Γ Δ → InstanceArgs k Γ Δ
  | _, _, _, [], as => as
  | _, _, _, _ :: _, .nil => .nil
  | _, _, Ss, ν :: νs, .snoc (e := e) as B =>
    .snoc (InstanceArgs.targetIn names κ r Ss νs as)
      (Term.targetIn names κ r Grade.one (Ss.rename (Ren.weakenN e.params.length)) ν B)
termination_by structural _ _ _ _ as => as

end

/-! ## Map of a Codata Type

The map of a codata type at an instance `D ā` takes a term of the type at the types of the
positions, whose arguments are `ā'`, to a term of `D ā`: it is the corecursor of the block whose
state of each type `D'` is a term `z` of `D'(ā'_u, x̄)`, at the variables `x̄` of the parameters
that vary. -/

namespace TypeDeclaration.AsMany

variable {decl : TypeDeclaration} {qs : List Quality} {ls : List (Level k)} {ps : List Grade}
  {Γ : Scope}

/-- `(x̄. (z : D'(ā'_u, x̄)) : κ)`: the states of the map of a codata type, for the types of the
block whose names are given, at the arguments `ā'` of the term mapped. -/
def mapStates (hI : decl.AsMany qs ls ps) (as : InstanceArgs k Γ decl.scope) :
    List Name → States k Γ
  | [] => .nil
  | D :: Ds => .cons decl.varyingParams.length
      (.cons .zero ⟨Grade.one, Grade.one⟩ (hI.typeAt D as) .nil) [hI.sort] (hI.mapStates as Ds)

/-- `(ā_u, x̄)`: the arguments `ā` of an instance of the block at the variables `x̄` of the
parameters that vary, in the scope of the state of a map. -/
abbrev mapArgs (_ : decl.AsMany qs ls ps) (as : InstanceArgs k Γ decl.scope) :
    InstanceArgs k ((Γ.extend decl.varyingParams.length).extend 1) decl.scope :=
  (as.boundVarying decl.varying).rename (Ren.weakenN 1)

/-- `z.d(ȳ)`: the observation of the state `z` of a map by the destructor of the case `c`, at the
arguments `ā'` of the term mapped. -/
abbrev mapObservation (hI : decl.AsMany qs ls ps) (c : decl.CodataCase hI.inst)
    (as : InstanceArgs k Γ decl.scope) :
    Term k (((Γ.extend decl.varyingParams.length).extend 1).extend c.ps₁.length) :=
  Term.observation c.T'.name qs ls ps (hI.mapArgs as) (.var₀ .zero) c.d c.ps₁

/-- `B[(ā_u, x̄) / Δ, z.T' / d̄₁]`: the result of the destructor of the case `c` at the arguments
`ā` and at the observations of the state `z` of a map by the destructors before it. -/
abbrev mapResult (hI : decl.AsMany qs ls ps) (c : decl.CodataCase hI.inst)
    (as : InstanceArgs k Γ decl.scope) :
    Term k (((Γ.extend decl.varyingParams.length).extend 1).extend c.ps₁.length) :=
  (c.B.substLevels hI.levelSubst).subst
    (Subst.liftN _ (c.hd.obsSubstOf c.T'.name qs ls ps (hI.mapArgs as) (.var₀ .zero)))

/-- The nesting of the result of the destructor of the case `c`, at arguments whose nestings are
`λ̄`: its positions at the types of the block give a new state of the map. -/
abbrev mapNest (hI : decl.AsMany qs ls ps) (c : decl.CodataCase hI.inst)
    (νs : List (Nest Position)) : Nest Position :=
  c.B.nest (Nest.marks decl.names fun _ => .next decl νs)
    (Nesting.liftN c.ps₁.length (c.hd.nesting (Nesting.ofArgs νs)))

/-- The constant of the ownership of the positions of the result of the destructor of the case `c`:
that of its result when it is a type of the block, and `11ᵖ` below an instance. -/
def mapOwnership (hI : decl.AsMany qs ls ps) (c : decl.CodataCase hI.inst) : Grade :=
  match c.B.blockNest decl.names with
  | .direct _ => c.ψ.constant.getD .unrestrictedUnrestricted
  | _ => Grade.one

end TypeDeclaration.AsMany

mutual

/--
`resume_λ(t) ⇝ t'`: the term `t'` of the type `T`, at `Term.targetIn`, that resumes the term `t` of
the type `T` with the types of the positions of the states `Ss` at `Nest.source λ`, by what the
nesting `λ` holds at each position, for a corecursor
of the grade `r` of the block whose names are `names`, at the instance `qs`, `ls`, `ps`, of the sort
`κ`, with the branches `gs`, and the constant `χ` of the ownership of the result, in a signature.
-/
inductive Term.Resumed (sig : Signature) (names : List Name) (r : Grade) (qs : List Quality)
    (ls : List (Level k)) (ps : List Grade) (κ : Universe k) :
    Grade → {Γ : Scope} → States k Γ → DestructorBranches k Γ → Nest Position → Term k Γ →
      Term k Γ → Term k Γ → Prop where
  /-- No position: the term itself. -/
  | plain {χ : Grade} {Γ : Scope} {Ss : States k Γ} {gs : DestructorBranches k Γ} {T t : Term k Γ} :
      Term.Resumed sig names r qs ls ps κ χ Ss gs .plain T t t
  /-- A position of the corecursor, at the type `D` of its block: the resumption of the position
  into the corecursor of `D` at the arguments of the instance `T`, `Term.observed`.
  RFC: `\mathsf{resume}` -/
  | block {χ : Grade} {Γ : Scope} {Ss : States k Γ} {gs : DestructorBranches k Γ} {T t : Term k Γ}
      {D : Name} (hT : T.IsInst) :
      Term.Resumed sig names r qs ls ps κ χ Ss gs (.direct (.corec D)) T t
        (Term.observed names (some D) r qs ls ps T Ss gs κ χ t)
  /-- A position of a map, at an instance of a type of its block: the term as a new state of the
  map. -/
  | next {χ : Grade} {Γ : Scope} {Ss : States k Γ} {gs : DestructorBranches k Γ} {t : Term k Γ}
      {decl : TypeDeclaration} {E : Name} {qs' : List Quality} {ls' : List (Level k)}
      {ps' : List Grade} {as : InstanceArgs k Γ decl.scope} {νs : List (Nest Position)}
      (hI : decl.AsMany qs' ls' ps') (has : as.InstancesAt (Nest.sources νs)) :
      Term.Resumed sig names r qs ls ps κ χ Ss gs (.direct (.next decl νs))
        (.inst E qs' ls' ps' as) t
        (.position hI.sort Grade.one χ
          (.cons .zero ⟨Grade.one, Grade.one⟩ (.inst E qs' ls' ps'
            (InstanceArgs.positionsIn names κ r Ss (Nest.sources νs) as)) .nil) [hI.sort]
          (.cons t .nil) (.inst E qs' ls' ps' (InstanceArgs.targetIn names κ r Ss νs as)))
  /-- An instance of a codata type that has a map, whose nesting is not a position, and whose
  destructors are strictly positive in the parameters whose arguments have positions, which are
  uniform, and are plain or recursive to the type itself, at the nestings of its arguments, and do
  not depend on a destructor before them whose result has a position: the corecursor of this
  instance from the term, whose state `z` of each type of the block is a term of this type at the
  types of the positions.
  Its branch of each destructor of a type that the type reaches, `TypeDeclaration.Reaches`, resumes
  the observation of `z` by this destructor, at the nesting of its result, whose variables are the
  parameters of the type, at the nestings of their arguments, and whose types of the block give a
  new state; and its branch of each destructor of the other types of the block is `z`.
  The positions below the instance require the ownership `11ᵖ`, as `Term.positionsIn` gives them.
  -/
  | codata {χ : Grade} {Γ : Scope} {Ss : States k Γ} {gs : DestructorBranches k Γ} {t : Term k Γ}
      {decl : TypeDeclaration} {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
      {E : Name} {qs' : List Quality} {ls' : List (Level k)} {ps' : List Grade}
      {as : InstanceArgs k Γ decl.scope} {νs : List (Nest Position)}
      {gs' : DestructorBranches k Γ}
      (h : sig.HasCodataType E decl T)
      (hI : decl.AsMany qs' ls' ps')
      (has : as.InstancesAt (Nest.sources νs))
      (hdir : decl.DirectCodata E)
      (hpos : ∀ (e : Scope.Entry) (x : Var decl.scope e),
        Nesting.ofArgs (Nest.sources νs) x ≠ .plain → x.level < decl.uniformScope.length ∧
          Destructors.Positive (fun _ _ => True) x (T.body hI.inst))
      (hind : (T.body hI.inst).Independent (Nesting.ofArgs (Nest.sources νs)))
      (hnest : ∀ c : decl.CodataCase hI.inst, decl.Reaches hI.inst E c.T'.name →
        c.B.blockNest decl.names = .direct E →
        c.B.nest (fun _ => none)
          (Nesting.liftN c.ps₁.length (c.hd.nesting (Nesting.ofArgs (Nest.sources νs)))) =
            .inst (Nest.sources νs))
      (hgl : gs'.length = decl.codataCases.length)
      (hgs : ∀ c : decl.CodataCase hI.inst, ∃ g,
        gs'.get c.i = some ⟨decl.varyingParams.length, 1, c.ps₁.length, g⟩)
      (hgo : ∀ (c : decl.CodataCase hI.inst)
        (g : Term k (((Γ.extend decl.varyingParams.length).extend 1).extend c.ps₁.length)),
        ¬decl.Reaches hI.inst E c.T'.name →
        gs'.get c.i = some ⟨decl.varyingParams.length, 1, c.ps₁.length, g⟩ →
        g = (Term.var₀ .zero).rename (Ren.weakenN c.ps₁.length))
      (hgt : ∀ (c : decl.CodataCase hI.inst)
        (g : Term k (((Γ.extend decl.varyingParams.length).extend 1).extend c.ps₁.length)),
        decl.Reaches hI.inst E c.T'.name →
        gs'.get c.i = some ⟨decl.varyingParams.length, 1, c.ps₁.length, g⟩ →
        Term.Resumed sig names r qs ls ps κ (hI.mapOwnership c)
          (((Ss.rename (Ren.weakenN _)).rename (Ren.weakenN 1)).rename (Ren.weakenN _))
          (((gs.rename (Ren.weakenN _)).rename (Ren.weakenN 1)).rename (Ren.weakenN _))
          (hI.mapNest c νs) (hI.mapResult c as)
          (hI.mapObservation c (InstanceArgs.positionsIn names κ r Ss (Nest.sources νs) as)) g) :
      Term.Resumed sig names r qs ls ps κ χ Ss gs (.inst νs) (.inst E qs' ls' ps' as) t
        (.corec Grade.one E qs' ls' ps' (InstanceArgs.targetIn names κ r Ss νs as) (.cons t .nil)
          (hI.mapStates (InstanceArgs.positionsIn names κ r Ss (Nest.sources νs) as) decl.names)
          gs')
  /-- An instance of a data type whose block has a map at the parameters whose arguments have
  positions, whose nesting is not a position: the recursor at the instance itself as the motive of
  each type of the block, over the parameters that vary, whose branch of each constructor rebuilds
  it from its fields, at the resumptions of the fields with a position and at the recursive results
  of the recursive fields.
  The parameters whose arguments have positions are uniform, so that the recursive fields keep
  them. -/
  | data {χ : Grade} {Γ : Scope} {Ss : States k Γ} {gs : DestructorBranches k Γ} {t : Term k Γ}
      {decl : TypeDeclaration} {T : DataType decl.sorts decl.grades decl.levels decl.scope}
      {E : Name} {qs' : List Quality} {ls' : List (Level k)} {ps' : List Grade}
      {as : InstanceArgs k Γ decl.scope} {νs : List (Nest Position)} {Cs : Motives k Γ}
      {us : Branches k Γ}
      (h : sig.HasDataType E decl T) (hI : decl.AsMany qs' ls' ps')
      (has : as.InstancesAt (Nest.sources νs))
      (hpos : ∀ (e : Scope.Entry) (x : Var decl.scope e),
        Nesting.ofArgs (Nest.sources νs) x ≠ .plain →
        x.level < decl.uniformScope.length ∧ decl.DataMapAt x.level ∧
        ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors, (c.fields hI.inst).Positive
          (fun _ _ => True) x)
      (hCl : Cs.length = decl.dataTypes.length)
      (hC : ∀ j (T' : DataType decl.sorts decl.grades decl.levels decl.scope),
        decl.dataTypes[j]? = some T' → Cs.get j = some ⟨decl.varyingParams.length,
          (hI.typeAt T'.name (InstanceArgs.targetIn names κ r Ss νs as)).rename Ren.weaken⟩)
      (hul : us.length = decl.cases.length)
      (hus : ∀ c : decl.DataCase,
        us.grades c.i = (c.con.nestResultParams hI.inst decl.names).map Parameter.usage ∧ ∃ ws,
        us.get c.i = some ⟨decl.varyingParams.length, (c.con.params hI.inst).length,
          (c.con.nestResultParams hI.inst decl.names).length,
          .ctor c.T'.name qs' ls' ps'
            ((((InstanceArgs.targetIn names κ r Ss νs as).boundVarying decl.varying).rename
              (Ren.weakenN _)).rename (Ren.weakenN _))
            c.con.name ws⟩)
      (hut : ∀ (c : decl.DataCase) ws,
        us.get c.i = some ⟨decl.varyingParams.length, (c.con.params hI.inst).length,
          (c.con.nestResultParams hI.inst decl.names).length,
          .ctor c.T'.name qs' ls' ps'
            ((((InstanceArgs.targetIn names κ r Ss νs as).boundVarying decl.varying).rename
              (Ren.weakenN _)).rename (Ren.weakenN _))
            c.con.name ws⟩ →
        Terms.Resumed sig names r qs ls ps κ decl.varying (Nest.ofArgs νs)
          (((Ss.rename (Ren.weakenN _)).rename (Ren.weakenN _)).rename (Ren.weakenN _))
          (((gs.rename (Ren.weakenN _)).rename (Ren.weakenN _)).rename (Ren.weakenN _))
          ((c.con.fields hI.inst).nest decl.names)
          ((c.con.fields hI.inst).nestIn (fun _ => none) (Nesting.ofArgs νs))
          ((((c.con.fieldsAt hI.inst hI.levelSubst (as.boundVarying decl.varying)).rename
            (Ren.weakenN (c.con.params hI.inst).length)).typesAt (Args.bound _)).rename
            (Ren.weakenN (c.con.nestResultParams hI.inst decl.names).length))
          ((Args.bound (c.con.params hI.inst)).terms.rename (Ren.weakenN _))
          (Args.bound (c.con.nestResultParams hI.inst decl.names)).terms ws) :
      Term.Resumed sig names r qs ls ps κ χ Ss gs (.inst νs) (.inst E qs' ls' ps' as) t
        (.recursor Grade.one Grade.one Grade.one E qs' ls' ps'
          (InstanceArgs.positionsIn names κ r Ss (Nest.sources νs) as) t hI.sort Cs us)

/-- The terms `w̄` that rebuild a constructor from the terms `t̄` of its fields, whose types are
`Ā`, whose nestings in the block are `λ̄` and whose nestings at the positions of the arguments are
`ν̄`, and from the recursive results `ȳ` of its recursive fields, instances whose last `nv`
parameters vary, at the nesting `μ`: each field without position itself, the resumption of each
field with a position, and the recursive result of each recursive field. -/
inductive Terms.Resumed (sig : Signature) (names : List Name) (r : Grade) (qs : List Quality)
    (ls : List (Level k)) (ps : List Grade) (κ : Universe k) :
    Nat → Nest Position → {Γ : Scope} → States k Γ → DestructorBranches k Γ → List (Nest Name) →
      List (Nest Position) → Terms k Γ → Terms k Γ → Terms k Γ → Terms k Γ → Prop where
  /-- No field. -/
  | nil {nv : Nat} {μ : Nest Position} {Γ : Scope} {Ss : States k Γ}
      {gs : DestructorBranches k Γ} :
      Terms.Resumed sig names r qs ls ps κ nv μ Ss gs [] [] .nil .nil .nil .nil
  /-- A field without position, kept. -/
  | plain {nv : Nat} {μ : Nest Position} {Γ : Scope} {Ss : States k Γ} {gs : DestructorBranches k Γ}
      {ns : List (Nest Name)} {νs : List (Nest Position)} {A t : Term k Γ} {As ts ys ws : Terms k Γ}
      (h : Terms.Resumed sig names r qs ls ps κ nv μ Ss gs ns νs As ts ys ws) :
      Terms.Resumed sig names r qs ls ps κ nv μ Ss gs (.plain :: ns) (.plain :: νs) (.cons A As)
        (.cons t ts) ys (.cons t ws)
  /-- A field with a position, resumed at its nesting. -/
  | positioned {nv : Nat} {μ : Nest Position} {Γ : Scope} {Ss : States k Γ}
      {gs : DestructorBranches k Γ}
      {ns : List (Nest Name)} {νs : List (Nest Position)} {ν : Nest Position} {A t w : Term k Γ}
      {As ts ys ws : Terms k Γ}
      (hν : ν ≠ .plain) (hw : Term.Resumed sig names r qs ls ps κ Grade.one Ss gs ν A t w)
      (h : Terms.Resumed sig names r qs ls ps κ nv μ Ss gs ns νs As ts ys ws) :
      Terms.Resumed sig names r qs ls ps κ nv μ Ss gs (.plain :: ns) (ν :: νs) (.cons A As)
        (.cons t ts) ys (.cons w ws)
  /-- A recursive field, an instance whose last `nv` parameters vary, at the nesting `μ`, whose
  recursive result rebuilds it. -/
  | recursive {nv : Nat} {μ : Nest Position} {Γ : Scope} {Ss : States k Γ}
      {gs : DestructorBranches k Γ}
      {ns : List (Nest Name)} {νs : List (Nest Position)} {D : Name} {qs₀ : List Quality}
      {ls₀ : List (Level k)} {ps₀ : List Grade} {Δ : Scope} {as₀ : InstanceArgs k Γ Δ}
      {t y : Term k Γ} {As ts ys ws : Terms k Γ} (hΔ : ∃ Ξ : Scope, Δ = Ξ.extend nv)
      (h : Terms.Resumed sig names r qs ls ps κ nv μ Ss gs ns νs As ts ys ws) :
      Terms.Resumed sig names r qs ls ps κ nv μ Ss gs (.direct D :: ns) (μ :: νs)
        (.cons (.inst D qs₀ ls₀ ps₀ as₀) As) (.cons t ts) (.cons y ys) (.cons y ws)

end

/-! ## Resumed Nestings

The resumed nesting of a type reads its nesting through the maps of the declared types that hold
positions, with the grades of the destructors of a codata type and of the fields of the
constructors of a data type: the usage of a corecursor reads the factor of its
uses from it, and its erasure the resumption at run time.
It is computed by the declarations of the signature, each map reading the declarations before its
own, so that the computation is finite.
A map resumes the types of its own block by itself, so that its resumed nesting names them, by the
number of maps between them and it, as a de Bruijn index does. -/

mutual

/-- `ϰ`: the resumed nesting of a type, no position, a position that holds the type of the block at
the index `j`, an instance of a codata type that has a map, with the resumed nestings of the results
of the destructors of its block, or an instance of a data type that has a map, with the resumed
nestings of the fields of the constructors of its block. -/
inductive ResumedNest where
  /-- No position. -/
  | plain
  /-- A position, which holds the type of the block at the index `j`. -/
  | direct (j : Nat)
  /-- An instance of the type at the index `j` of a block of codata types that has a map, with the
  resumed nestings of the results of the destructors of the block. -/
  | codata (ds : ResumedNestCases) (j : Nat)
  /-- An instance of the type at the index `j` of a block of data types that has a map, with the
  resumed nestings of the fields of the constructors of the block. -/
  | data (cs : ResumedNestCtors) (j : Nat)
  /-- An instance of the type at the index `j` of the block of a map around it, below `i` other
  maps, which this map resumes by itself. -/
  | self (i j : Nat)

/-- The resumed nestings of the results of the destructors of a block of codata types that has a
map, in the order of the block: each destructor with the index of its type in the block and its
grade. -/
inductive ResumedNestCases where
  /-- No destructor. -/
  | nil
  /-- A destructor of the type at the index `j`, of the grade `p`, whose result has the resumed
  nesting `ϰ`, and the destructors after it. -/
  | cons (j : Nat) (p : Grade) (ϰ : ResumedNest) (ds : ResumedNestCases)

/-- The resumed nestings of the fields of the constructors of a block of data types that has a map,
in the order of the block: each constructor with the index of its type in the block. -/
inductive ResumedNestCtors where
  /-- No constructor. -/
  | nil
  /-- A constructor of the type at the index `j`, whose fields have the resumed nestings `fs`, and
  the constructors after it. -/
  | cons (j : Nat) (fs : ResumedNestFields) (cs : ResumedNestCtors)

/-- The resumed nestings of the fields of a constructor, in order, each with its grade. -/
inductive ResumedNestFields where
  /-- No field. -/
  | nil
  /-- A field of the grade `p`, whose type has the resumed nesting `ϰ`, and the fields after it. -/
  | cons (p : Grade) (ϰ : ResumedNest) (fs : ResumedNestFields)

end

/-- The resumed nesting has no position. -/
def ResumedNest.isPlain : ResumedNest → Bool
  | .plain => true
  | _ => false

mutual

/-- `factor(ϰ)`: the factor of a resumed nesting, the grade by which the resumption of a value of
its type multiplies the uses of the corecursor that it resumes: `00ᵖ` without position, `11ᵖ` at a
position, and at a map the meet over the destructors of the type of their grades times the factors
of their results, since an observation runs one of them.
At a data type that has a map, it is the meet over the constructors of the type of the sums over
their fields of their grades times their factors, since a value is one of them.
An instance of a type of the block of a map around it has the factor `ωωᵖ`, since a value may hold
any number of them, and any number of observations may follow one another. -/
def ResumedNest.factor : ResumedNest → Grade
  | .plain => .zero
  | .direct _ => .one
  | .codata ds j => (ResumedNestCases.factor j ds).getD .zero
  | .data cs j => (ResumedNestCtors.factor j cs).getD .zero
  | .self _ _ => .unrestrictedUnrestricted

/-- The meet over the destructors of the type at the index `j` of their grades times the factors of
their results, none without destructor. -/
def ResumedNestCases.factor (j : Nat) : ResumedNestCases → Option Grade
  | .nil => none
  | .cons j' p ϰ ds =>
    if j' = j then some (match ResumedNestCases.factor j ds with
      | none => p * ϰ.factor
      | some g => (p * ϰ.factor) ⊓ g)
    else ResumedNestCases.factor j ds

/-- The meet over the constructors of the type at the index `j` of the sums over their fields of
their grades times their factors, none without constructor. -/
def ResumedNestCtors.factor (j : Nat) : ResumedNestCtors → Option Grade
  | .nil => none
  | .cons j' fs cs =>
    if j' = j then some (match ResumedNestCtors.factor j cs with
      | none => ResumedNestFields.factor fs
      | some g => ResumedNestFields.factor fs ⊓ g)
    else ResumedNestCtors.factor j cs

/-- The sum over the fields of their grades times their factors. -/
def ResumedNestFields.factor : ResumedNestFields → Grade
  | .nil => .zero
  | .cons p ϰ fs => p * ϰ.factor + ResumedNestFields.factor fs

end

/-- The index of the type, the grade and the resumed nesting of the result of the destructor of the
case `i`. -/
def ResumedNestCases.get : ResumedNestCases → Nat → Option (Nat × Grade × ResumedNest)
  | .nil, _ => none
  | .cons j p ϰ _, 0 => some (j, p, ϰ)
  | .cons _ _ _ ds, i + 1 => ds.get i

/-- The index of the type and the resumed nestings of the fields of the constructor of the case `i`.
-/
def ResumedNestCtors.get : ResumedNestCtors → Nat → Option (Nat × ResumedNestFields)
  | .nil, _ => none
  | .cons j fs _, 0 => some (j, fs)
  | .cons _ _ cs, i + 1 => cs.get i

mutual

/-- The resumed nesting `ϰ` below one more map: the types of the blocks of the maps around it are
one map further, where `c` counts the maps of `ϰ` itself that have been crossed. -/
def ResumedNest.shift (ϰ : ResumedNest) (c : Nat := 0) : ResumedNest :=
  match ϰ with
  | .plain => .plain
  | .direct j => .direct j
  | .codata ds j => .codata (ResumedNestCases.shift ds (c + 1)) j
  | .data cs j => .data (ResumedNestCtors.shift cs (c + 1)) j
  | .self i j => .self (if i < c then i else i + 1) j

/-- `ResumedNest.shift` of the result of each destructor. -/
def ResumedNestCases.shift (ds : ResumedNestCases) (c : Nat) : ResumedNestCases :=
  match ds with
  | .nil => .nil
  | .cons j p ϰ ds => .cons j p (ResumedNest.shift ϰ c) (ResumedNestCases.shift ds c)

/-- `ResumedNest.shift` of the fields of each constructor. -/
def ResumedNestCtors.shift (cs : ResumedNestCtors) (c : Nat) : ResumedNestCtors :=
  match cs with
  | .nil => .nil
  | .cons j fs cs => .cons j (ResumedNestFields.shift fs c) (ResumedNestCtors.shift cs c)

/-- `ResumedNest.shift` of each field. -/
def ResumedNestFields.shift (fs : ResumedNestFields) (c : Nat) : ResumedNestFields :=
  match fs with
  | .nil => .nil
  | .cons p ϰ fs => .cons p (ResumedNest.shift ϰ c) (ResumedNestFields.shift fs c)

end

/-- The resumed nesting `ϰ` holds the types of the blocks of `c` maps around it at most: the maps
beyond them do not change it. -/
def ResumedNest.ClosedAt (ϰ : ResumedNest) (c : Nat) : Prop := ϰ.shift c = ϰ

/-- The resumed nestings of the variables of the scope `Γ`. -/
abbrev ResumedNesting (Γ : Scope) : Type := ∀ {e : Scope.Entry}, Var Γ e → ResumedNest

namespace ResumedNesting

/-- The resumed nestings of the variables of a scope none of which has a position. -/
def plain {Γ : Scope} : ResumedNesting Γ := fun _ => .plain

/-- The resumed nestings `Λ` under a new entry, which has no position. -/
def lift {Γ : Scope} {e : Scope.Entry} (Λ : ResumedNesting Γ) : ResumedNesting (e :: Γ) := fun x =>
  match x with
  | .zero => .plain
  | .succ x => Λ x

/-- The resumed nestings `Λ` under `n` new variables. -/
def liftN {Γ : Scope} : (n : Nat) → ResumedNesting Γ → ResumedNesting (Γ.extend n)
  | 0, Λ => Λ
  | n + 1, Λ => liftN n (lift Λ)

/-- The resumed nestings of the parameters of a declared type at an instance whose arguments have
the resumed nestings `ϰs`, the last one first. -/
def ofArgs : {Δ : Scope} → List ResumedNest → ResumedNesting Δ
  | _ :: _, ϰ :: _, _, .zero => ϰ
  | _ :: _, _ :: ϰs, _, .succ x => ofArgs ϰs x
  | _, _, _, _ => .plain

/-- The resumed nestings `Λ` below one more map, as `ResumedNest.shift`. -/
def shift {Γ : Scope} (Λ : ResumedNesting Γ) (c : Nat := 0) : ResumedNesting Γ :=
  fun x => (Λ x).shift c

end ResumedNesting

/-- The resumed nesting of an instance of a declared type that has a map, at the qualities, the
grades and the resumed nestings of its arguments, the last one first. -/
abbrev ResumedMaps : Type := Name → List Quality → List Grade → List ResumedNest → ResumedNest

/-- What the types named `names` of the block of a corecursor give: a position that holds the
type. -/
abbrev ResumedNest.positions (names : List Name) : Name → Option ResumedNest :=
  Nest.marks names fun D => .direct (names.idxOf D)

/-- What the types named `names` of the block of a map give: the type, which the map resumes by
itself. -/
abbrev ResumedNest.recursions (names : List Name) : Name → Option ResumedNest :=
  Nest.marks names fun D => .self 0 (names.idxOf D)

section

variable (maps : ResumedMaps) (mark : Name → Option ResumedNest)

mutual

/-- The resumed nesting of the type `A`, where `mark` gives the resumed nesting of an instance of
each type of the block, as `Term.nest` reads its nesting, `Λ` gives the resumed nestings of the
variables, and `maps` the resumed nesting of an instance of a declared type that has a map at the
resumed nestings of its arguments.
An instance of a declared type whose arguments have positions has a map, the one that `maps` gives
it. -/
def Term.resumedNest {Γ : Scope} (Λ : ResumedNesting Γ) : Term k Γ → ResumedNest
  | .var x _ => Λ x
  | .inst D qs _ ps as =>
    match mark D with
    | some ϰ => ϰ
    | none =>
      if (InstanceArgs.resumedNests Λ as).all ResumedNest.isPlain then .plain
      else maps D qs ps (InstanceArgs.resumedNests Λ as)
  | _ => .plain

/-- The resumed nesting of each of the arguments `ā` of an instance, the last one first, under the
variables that its abstraction binds. -/
def InstanceArgs.resumedNests {Γ Δ : Scope} (Λ : ResumedNesting Γ) :
    InstanceArgs k Γ Δ → List ResumedNest
  | .nil => []
  | .snoc as B => Term.resumedNest (Λ.liftN _) B :: InstanceArgs.resumedNests Λ as

end

/-- The resumed nesting of the result of the destructor `d`, when the destructors have it, where `Λ`
gives the resumed nestings of the variables of their scope; no position otherwise. -/
def Destructors.resultResumedNest : {Γ : Scope} → {ns : List Name} → ResumedNesting Γ →
    Destructors k Γ ns → Name → ResumedNest
  | _, [], _, .nil, _ => .plain
  | _, d' :: _, Λ, .cons _ _ _ _ B _ _ ds, d =>
    if d' = d then Term.resumedNest maps mark (Λ.liftN _) B
    else Destructors.resultResumedNest Λ.lift ds d

/-- The resumed nestings of the types of the fields of the telescope `Θ` of a constructor, each with
its grade, where `Λ` gives the resumed nestings of the variables of its scope; the fields bind
variables without position. -/
def Telescope.resumedNestFields {Γ : Scope} :
    ResumedNesting Γ → {ps : List Parameter} → Telescope k Γ ps → ResumedNestFields
  | _, [], .nil => .nil
  | Λ, p :: _, .cons _ _ A Θ =>
    .cons p.usage (Term.resumedNest maps mark Λ A)
      (Telescope.resumedNestFields (ResumedNesting.lift Λ) Θ)

end

/-- The resumed nestings of the variables of the scope `Ξ` of a destructor at its position in
destructors of the scope `Γ`, whose variables have the resumed nestings `Λ`. -/
def Destructors.Pos.resumedNesting {k' : Nat} {d : Name} {p q ς : Grade} {ps : List Parameter} :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors k' Γ ns} → {Ξ : Scope} →
      {Θ : Telescope k' Ξ ps} → {B : Term k' (Ξ.extend ps.length)} →
      {ψ : ResultOwnership Grade ps.length} → Destructors.Pos d p q ς ds Ξ Θ B ψ →
        ResumedNesting Γ → ResumedNesting Ξ
  | _, _, _, _, _, _, _, .here, Λ => Λ
  | _, _, _, _, _, _, _, .there h, Λ => h.resumedNesting (ResumedNesting.lift Λ)

/-- The declaration of the codata type `D`, with the instance of its sort and grade variables at the
qualities `qs` and the grades `ps`, when the entry declares it. -/
def Entry.codataInstance (D : Name) (qs : List Quality) (ps : List Grade) :
    Entry → Option ((decl : TypeDeclaration) ×' Instance.AsMany decl.sorts decl.grades qs ps) :=
  Entry.lookup D fun decl =>
    if hqp : Instance.AsMany decl.sorts decl.grades qs ps then
      (decl.codataTypes.find? (·.name == D)).map fun _ => ⟨decl, hqp⟩
    else none

/-- The declaration of the declared type `D`, with the instance of its sort and grade variables at
the qualities `qs` and the grades `ps`, when the entry declares it. -/
def Entry.typeInstance (D : Name) (qs : List Quality) (ps : List Grade) :
    Entry → Option ((decl : TypeDeclaration) ×' Instance.AsMany decl.sorts decl.grades qs ps) :=
  Entry.lookup D fun decl =>
    if hqp : Instance.AsMany decl.sorts decl.grades qs ps then some ⟨decl, hqp⟩ else none

/-- The resumed nestings of the results of the cases `cs` of a block of codata types, below the map
of the block, at the instance of `hqp`, whose parameters have there the resumed nestings `ϰs`, the
last one first: the map resumes the types of the block by itself. -/
def TypeDeclaration.resumedNestCases (maps : ResumedMaps) (decl : TypeDeclaration)
    {qs : List Quality} {ps : List Grade}
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (ϰs : List ResumedNest) :
    List (Nat × CodataType decl.sorts decl.grades decl.levels decl.scope × Name) →
      ResumedNestCases
  | [] => .nil
  | (j, T, d) :: cs =>
    .cons j (((T.body hqp.inst).grade d).getD .zero)
      ((T.body hqp.inst).resultResumedNest maps (ResumedNest.recursions decl.names)
        (ResumedNesting.ofArgs ϰs) d)
      (TypeDeclaration.resumedNestCases maps decl hqp ϰs cs)

/-- The resumed nestings of the fields of the constructors of the cases `cs` of a block of data
types, below the map of the block, at the instance of `hqp`, whose parameters have there the resumed
nestings `ϰs`, the last one first: the map resumes the types of the block by itself. -/
def TypeDeclaration.resumedNestCtors (maps : ResumedMaps) (decl : TypeDeclaration)
    {qs : List Quality} {ps : List Grade} (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (ϰs : List ResumedNest) :
    List (Nat × DataType decl.sorts decl.grades decl.levels decl.scope ×
      Constructor decl.sorts decl.grades decl.levels decl.scope) → ResumedNestCtors
  | [] => .nil
  | (j, _, c) :: cs =>
    .cons j ((c.fields hqp.inst).resumedNestFields maps (ResumedNest.recursions decl.names)
        (ResumedNesting.ofArgs ϰs))
      (TypeDeclaration.resumedNestCtors maps decl hqp ϰs cs)

/-- The resumed nesting of an instance of the type `D` of the declaration, at the instance of `hqp`,
whose parameters have the resumed nestings `ϰs`, the last one first: the resumed nestings of the
results of the cases of its block, for a codata type, or of the fields of the constructors of its
block, for a data type, where those of the parameters are below its map. -/
def TypeDeclaration.resumedMap (maps : ResumedMaps) (decl : TypeDeclaration) {qs : List Quality}
    {ps : List Grade} (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (D : Name)
    (ϰs : List ResumedNest) : ResumedNest :=
  match decl.body with
  | .data _ =>
    .data (decl.resumedNestCtors maps hqp (ϰs.map (·.shift)) decl.cases) (decl.names.idxOf D)
  | .codata _ =>
    .codata (decl.resumedNestCases maps hqp (ϰs.map (·.shift)) decl.codataCases)
      (decl.names.idxOf D)

/-- The resumed nesting of an instance of the declared type `D` at the qualities `qs` and the grades
`ps`, whose arguments have the resumed nestings `ϰs`, the last one first, in the last entry of the
signature that declares it, whose declaration reads the entries before it; a map without case when
no entry declares it. -/
def Signature.resumedMaps : Signature → ResumedMaps
  | [], _, _, _, _ => .codata .nil 0
  | e :: sig, D, qs, ps, ϰs =>
    match Entry.typeInstance D qs ps e with
    | some ⟨decl, hqp⟩ => decl.resumedMap (Signature.resumedMaps sig) hqp D ϰs
    | none => Signature.resumedMaps sig D qs ps ϰs

/-- The resumed nesting of the result of each case of the block of the codata type `D`, at the
instance of the qualities `qs` and of the grades `ps`, in the order of the declaration, which is
that of the branches of a corecursor, in the last entry of the signature that declares it, whose
declaration reads the entries before it.
A corecursor reads the factor of the uses of its branches from it, and its erasure the resumption
at run time.
RFC: `\mathsf{resumed}_d` -/
def Signature.resumedNests : Signature → Name → List Quality → List Grade →
    Option (List ResumedNest)
  | [], _, _, _ => none
  | e :: sig, D, qs, ps =>
    match Entry.codataInstance D qs ps e with
    | some ⟨decl, hqp⟩ => some (decl.codataCases.map fun x =>
      (x.2.1.body hqp.inst).resultResumedNest (Signature.resumedMaps sig)
        (ResumedNest.positions decl.names) ResumedNesting.plain x.2.2)
    | none => Signature.resumedNests sig D qs ps

/-- The resumed nesting of the result of the case `i` of the block of the codata type `D`, no
position past its cases. -/
def Signature.resumedNestAt (sig : Signature) (D : Name) (qs : List Quality) (ps : List Grade)
    (i : Nat) : ResumedNest :=
  ((sig.resumedNests D qs ps).getD []).getD i .plain

theorem ResumedNesting.ext {Γ : Scope} {Λ₁ Λ₂ : ResumedNesting Γ}
    (h : ∀ {e : Scope.Entry} (x : Var Γ e), Λ₁ x = Λ₂ x) :
    (@Λ₁ : ResumedNesting Γ) = @Λ₂ :=
  funext fun _ => funext h

theorem ResumedNesting.lift_plain {Γ : Scope} {e₀ : Scope.Entry} :
    ∀ {e : Scope.Entry} (x : Var (e₀ :: Γ) e),
      ResumedNesting.lift (ResumedNesting.plain (Γ := Γ)) x = .plain
  | _, .zero | _, .succ _ => rfl

theorem ResumedNesting.liftN_plain {Γ : Scope} :
    (n : Nat) → {Λ : ResumedNesting Γ} → (∀ {e : Scope.Entry} (x : Var Γ e), Λ x = .plain) →
      ∀ {e : Scope.Entry} (x : Var (Γ.extend n) e), ResumedNesting.liftN n Λ x = .plain
  | 0, _, h, _, x => h x
  | n + 1, _, h, _, x => ResumedNesting.liftN_plain (Γ := .var :: Γ) n
      (fun y => match y with
        | .zero => rfl
        | .succ y => h y) x

section

variable {maps : ResumedMaps} {mark : Name → Option ResumedNest}

theorem Destructors.Pos.resultResumedNest {k' : Nat} {d : Name} {p q ς : Grade}
    {ps : List Parameter} :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors k' Γ ns} → {Ξ : Scope} →
      {Θ : Telescope k' Ξ ps} → {B : Term k' (Ξ.extend ps.length)} →
      {ψ : ResultOwnership Grade ps.length} → ns.Nodup →
      (hpos : Destructors.Pos d p q ς ds Ξ Θ B ψ) → (Λ : ResumedNesting Γ) →
        ds.resultResumedNest maps mark Λ d =
          B.resumedNest maps mark (ResumedNesting.liftN ps.length (hpos.resumedNesting @Λ))
  | _, _, _, _, _, _, _, _, .here, _ => by
    simp only [Destructors.resultResumedNest, ↓reduceIte]
    rfl
  | _, d' :: _, _, _, _, _, _, hn, .there h, Λ => by
    have hne : d' ≠ d := fun he => (List.nodup_cons.1 hn).1 (he ▸ h.mem)
    simp only [Destructors.resultResumedNest, hne, ↓reduceIte]
    exact h.resultResumedNest (List.nodup_cons.1 hn).2 _

/-- The resumed nesting of a type reads the resumed nestings of its variables only. -/
theorem Term.resumedNest_congr {Γ : Scope} {Λ₁ Λ₂ : ResumedNesting Γ}
    (h : ∀ {e : Scope.Entry} (x : Var Γ e), Λ₁ x = Λ₂ x) (A : Term k Γ) :
    A.resumedNest maps mark Λ₁ = A.resumedNest maps mark Λ₂ :=
  congrArg (fun Λ : ResumedNesting Γ => A.resumedNest maps mark @Λ) (ResumedNesting.ext h)

end

section

variable {maps : ResumedMaps} {names : List Name}

mutual

/-- A type that holds no type of the block has the same resumed nesting at any marks of the block.
-/
theorem Term.resumedNest_marks_of_blockNest (f : Name → ResumedNest) :
    {Γ : Scope} → {Λ₀ : Nesting Name Γ} → (∀ (e : Scope.Entry) (x : Var Γ e), Λ₀ x = .plain) →
      (Λ : ResumedNesting Γ) → (A : Term k Γ) → A.nest (Nest.marks names id) @Λ₀ = .plain →
        A.resumedNest maps (Nest.marks names f) Λ = A.resumedNest maps (fun _ => none) Λ
  | _, _, _, _, .var _ _, _ => rfl
  | _, _, h₀, Λ, .inst D _ _ _ as, hA => by
    by_cases hD : D ∈ names
    · simp only [Term.nest, Nest.marks, hD, ↓reduceIte] at hA
      cases hA
    · simp only [Term.nest, Nest.marks, hD, ↓reduceIte] at hA
      simp only [Term.resumedNest, Nest.marks, hD, ↓reduceIte,
        InstanceArgs.resumedNests_marks_of_blockNest f h₀ Λ as (Nest.all_isPlain_of_ofArgs hA)]
  | _, _, _, _, .sort _, _ | _, _, _, _, .const .., _ | _, _, _, _, .ctor .., _
  | _, _, _, _, .recursor .., _ | _, _, _, _, .obs .., _ | _, _, _, _, .corec .., _
  | _, _, _, _, .equality .., _ | _, _, _, _, .refl .., _ | _, _, _, _, .transp .., _
  | _, _, _, _, .propExt .., _ | _, _, _, _, .coind .., _ => rfl

theorem InstanceArgs.resumedNests_marks_of_blockNest (f : Name → ResumedNest) :
    {Γ Δ : Scope} → {Λ₀ : Nesting Name Γ} → (∀ (e : Scope.Entry) (x : Var Γ e), Λ₀ x = .plain) →
      (Λ : ResumedNesting Γ) → (as : InstanceArgs k Γ Δ) →
        (as.nest (Nest.marks names id) @Λ₀).all Nest.isPlain = true →
        as.resumedNests maps (Nest.marks names f) Λ = as.resumedNests maps (fun _ => none) Λ
  | _, _, _, _, _, .nil, _ => rfl
  | _, _, _, h₀, Λ, .snoc as B, h => by
    simp only [InstanceArgs.nest, List.all_cons, Bool.and_eq_true] at h
    rw [InstanceArgs.resumedNests, InstanceArgs.resumedNests,
      Term.resumedNest_marks_of_blockNest f (Nesting.liftN_plain _ h₀) _ B
        (Nest.isPlain_iff.1 h.1),
      InstanceArgs.resumedNests_marks_of_blockNest f h₀ Λ as h.2]

end

mutual

/-- The resumed nesting of a type has a position exactly when its nesting has one, when those of
its variables do. -/
theorem Term.resumedNest_isPlain
    (hm : ∀ D qs ps ϰs, (maps D qs ps ϰs).isPlain = false) :
    {Γ : Scope} → {Λ : ResumedNesting Γ} → {Λ' : Nesting Name Γ} →
      (∀ (e : Scope.Entry) (x : Var Γ e), (Λ x).isPlain = (Λ' x).isPlain) → (A : Term k Γ) →
        (A.resumedNest maps (ResumedNest.positions names) Λ).isPlain =
          (A.nest (Nest.marks names id) @Λ').isPlain
  | _, _, _, h, .var x _ => h _ x
  | _, _, _, h, .inst D _ _ _ as => by
    have has := InstanceArgs.resumedNests_isPlain hm h as
    by_cases hD : D ∈ names
    · simp only [Term.resumedNest, Term.nest, Nest.marks, hD, ↓reduceIte]
      rfl
    · simp only [Term.resumedNest, Term.nest, Nest.marks, hD, ↓reduceIte, Nest.ofArgs, ← has]
      split
      · rfl
      · exact hm _ _ _ _
  | _, _, _, _, .sort _ | _, _, _, _, .const .. | _, _, _, _, .ctor .. | _, _, _, _, .recursor ..
  | _, _, _, _, .obs .. | _, _, _, _, .corec .. | _, _, _, _, .equality .. | _, _, _, _, .refl ..
  | _, _, _, _, .propExt .. | _, _, _, _, .coind .. | _, _, _, _, .transp .. => rfl

theorem InstanceArgs.resumedNests_isPlain
    (hm : ∀ D qs ps ϰs, (maps D qs ps ϰs).isPlain = false) :
    {Γ Δ : Scope} → {Λ : ResumedNesting Γ} → {Λ' : Nesting Name Γ} →
      (∀ (e : Scope.Entry) (x : Var Γ e), (Λ x).isPlain = (Λ' x).isPlain) →
      (as : InstanceArgs k Γ Δ) →
        (as.resumedNests maps (ResumedNest.positions names) Λ).all ResumedNest.isPlain =
          (as.nest (Nest.marks names id) @Λ').all Nest.isPlain
  | _, _, _, _, _, .nil => rfl
  | _, _, _, _, h, .snoc as B => by
    simp only [InstanceArgs.resumedNests, InstanceArgs.nest, List.all_cons]
    rw [Term.resumedNest_isPlain hm (Λ' := Nesting.liftN _ @_) (liftN_isPlain h _) B,
      InstanceArgs.resumedNests_isPlain hm h as]
where
  liftN_isPlain {Γ : Scope} {Λ : ResumedNesting Γ} {Λ' : Nesting Name Γ}
      (h : ∀ (e : Scope.Entry) (x : Var Γ e), (Λ x).isPlain = (Λ' x).isPlain) :
      (n : Nat) → ∀ (e : Scope.Entry) (x : Var (Γ.extend n) e),
        (Λ.liftN n x).isPlain = (Nesting.liftN n @Λ' x).isPlain
    | 0 => h
    | n + 1 => liftN_isPlain (Γ := .var :: Γ) (fun _ x => match x with
        | .zero => rfl
        | .succ x => h _ x) n

end

/-- The resumed nesting of the result of a destructor has a position exactly when its nesting in
the block has one. -/
theorem Term.resumedNest_plain_isPlain (hm : ∀ D qs ps ϰs, (maps D qs ps ϰs).isPlain = false)
    {Γ : Scope} (A : Term k Γ) :
    (A.resumedNest maps (ResumedNest.positions names) ResumedNesting.plain).isPlain =
      (A.blockNest names).isPlain :=
  Term.resumedNest_isPlain hm (fun _ _ => rfl) A

/-- The result of a destructor without position in the block has no resumed nesting. -/
theorem Term.resumedNest_eq_plain (hm : ∀ D qs ps ϰs, (maps D qs ps ϰs).isPlain = false)
    {Γ : Scope} {A : Term k Γ} (h : A.blockNest names = .plain) :
    A.resumedNest maps (ResumedNest.positions names) ResumedNesting.plain = .plain := by
  have hX := Term.resumedNest_plain_isPlain (names := names) hm A
  rw [h] at hX
  generalize A.resumedNest maps (ResumedNest.positions names) ResumedNesting.plain = X at hX
  cases X <;> first | rfl | cases hX

/-- The resumed nesting of an instance of a type of the block is the mark of this type. -/
theorem Term.resumedNest_of_blockName {f : Name → ResumedNest} {Γ : Scope} {Λ : ResumedNesting Γ}
    {D : Name} : {A : Term k Γ} → A.blockName names = some D →
      A.resumedNest maps (Nest.marks names f) Λ = f D
  | .inst D' .., h => by
    simp only [Term.blockName] at h
    split at h
    · cases h
      simp only [Term.resumedNest, Nest.marks, ↓reduceIte, *]
    · cases h

/-- A type whose resumed nesting is a position, when its variables have none, is an instance of a
type of the block. -/
theorem Term.blockName_of_resumedNest_direct
    (hm : ∀ D qs ps ϰs j, maps D qs ps ϰs ≠ .direct j) {Γ : Scope} {j : Nat} {A : Term k Γ}
    (h : A.resumedNest maps (ResumedNest.positions names) ResumedNesting.plain = .direct j) :
    A.blockName names ≠ none := by
  cases A
  case inst D qs ls ps as =>
    by_cases hD : D ∈ names
    · simp [Term.blockName, hD]
    · simp only [Term.resumedNest, Nest.marks, hD, ↓reduceIte] at h
      split at h
      · cases h
      · exact absurd h (hm _ _ _ _ _)
  all_goals cases h

end

theorem Signature.resumedNests_append {D : Name} {qs : List Quality} {ps : List Grade}
    {sig : Signature} : (pre : Signature) → (∀ e ∈ pre, D ∉ e.names) →
      (pre ++ sig).resumedNests D qs ps = sig.resumedNests D qs ps
  | [], _ => rfl
  | e :: pre, h => by
    have he : Entry.codataInstance D qs ps e = none :=
      Entry.lookup_of_not_mem (h e List.mem_cons_self)
    simp only [List.cons_append, Signature.resumedNests, he]
    exact Signature.resumedNests_append pre fun e' he' => h e' (List.mem_cons_of_mem _ he')

theorem Signature.Distinct.not_mem_prefix {sig : Signature} {e₀ : Entry} (he₀ : e₀ ∈ sig)
    {D : Name} (hD : D ∈ e₀.names) :
    (pre : Signature) → (pre ++ sig).Distinct → ∀ e ∈ pre, D ∉ e.names
  | [], _, _, he, _ => nomatch he
  | e :: pre, hd, e', he', hn => by
    rcases List.mem_cons.1 he' with rfl | he'
    · exact hd.2.2.1 e₀ (List.mem_append_right pre he₀) D hn hD
    · exact Signature.Distinct.not_mem_prefix he₀ hD pre hd.1 e' he' hn

/-- In a signature of distinct names, the resumed nestings of the results of a block are the same
in a signature with more entries before theirs. -/
theorem Signature.Distinct.resumedNestAt_append {sig pre : Signature} (hd : (pre ++ sig).Distinct)
    {e₀ : Entry} (he₀ : e₀ ∈ sig) {D : Name} (hD : D ∈ e₀.names) (qs : List Quality)
    (ps : List Grade) (i : Nat) :
    (pre ++ sig).resumedNestAt D qs ps i = sig.resumedNestAt D qs ps i := by
  unfold Signature.resumedNestAt
  rw [Signature.resumedNests_append pre (Signature.Distinct.not_mem_prefix he₀ hD pre hd)]

/-- In a signature of distinct names, a declaration gives the instances of its codata types. -/
theorem Signature.Distinct.codataInstance_head {sig : Signature} {decl : TypeDeclaration}
    (hd : Signature.Distinct (.typeDeclaration decl :: sig))
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} (hT : T ∈ decl.codataTypes)
    {qs : List Quality} {ps : List Grade} (hqp : Instance.AsMany decl.sorts decl.grades qs ps) :
    Entry.codataInstance T.name qs ps (.typeDeclaration decl) = some ⟨decl, hqp⟩ := by
  simp only [Entry.codataInstance,
    Entry.lookup_typeDeclaration (TypeDeclaration.codata_name_mem_names hT), hqp, ↓reduceDIte,
    List.find?_of_nodup_map (TypeDeclaration.codataTypes_nodup hd.2.1) hT, Option.map_some]

/-- In a signature of distinct names, the resumed nesting of the result of a case of the block of a
codata type is that of the type of its result, through the maps of a part of the signature. -/
theorem Signature.Distinct.resumedNests {D : Name} {decl : TypeDeclaration}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
    {ps : List Grade} (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (hT : T ∈ decl.codataTypes) (hD : T.name = D) :
    {sig : Signature} → sig.Distinct → .typeDeclaration decl ∈ sig →
    ∃ sig' : Signature,
      sig.resumedNests D qs ps = some (decl.codataCases.map fun x =>
        (x.2.1.body hqp.inst).resultResumedNest (Signature.resumedMaps sig')
          (ResumedNest.positions decl.names) ResumedNesting.plain x.2.2)
  | e :: sig, hd, hm => by
    subst hD
    have hDm := TypeDeclaration.codata_name_mem_names hT
    rcases List.mem_cons.1 hm with rfl | hm'
    · refine ⟨sig, ?_⟩
      simp only [Signature.resumedNests, Signature.Distinct.codataInstance_head hd hT hqp]
    · have he : Entry.codataInstance T.name qs ps e = none :=
        Entry.lookup_of_not_mem fun hn => hd.2.2.1 _ hm' _ hn hDm
      simp only [Signature.resumedNests, he]
      exact Signature.Distinct.resumedNests hqp hT rfl hd.1 hm'

theorem Destructors.Pos.resumedNesting_plain {k' : Nat} {d : Name} {p q ς : Grade}
    {ps : List Parameter} :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors k' Γ ns} → {Ξ : Scope} →
      {Θ : Telescope k' Ξ ps} → {B : Term k' (Ξ.extend ps.length)} →
      {ψ : ResultOwnership Grade ps.length} → (hpos : Destructors.Pos d p q ς ds Ξ Θ B ψ) →
      {Λ : ResumedNesting Γ} → (∀ {e : Scope.Entry} (x : Var Γ e), Λ x = .plain) →
        ∀ {e : Scope.Entry} (x : Var Ξ e), hpos.resumedNesting @Λ x = .plain
  | _, _, _, _, _, _, _, .here, _, h, _, x => h x
  | _, _, _, _, _, _, _, .there hpos, Λ, h, _, x =>
    hpos.resumedNesting_plain (Λ := ResumedNesting.lift Λ) (fun y => match y with
      | .zero => rfl
      | .succ y => h y) x

/-- In a signature of distinct names, the resumed nesting of the result of a case of the block of a
codata type is that of the type of the result of its destructor, through the maps of a part of the
signature. -/
theorem Signature.Distinct.resumedNestCase {sig : Signature} (hd : sig.Distinct) {D : Name}
    {decl : TypeDeclaration} {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) {qs : List Quality} {ps : List Grade}
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) {i j : Nat}
    {T' : CodataType decl.sorts decl.grades decl.levels decl.scope} {d : Name} {p q ς : Grade}
    {ps₁ : List Parameter} {Ξ : Scope} {Θ : Telescope decl.levels Ξ ps₁}
    {B : Term decl.levels (Ξ.extend ps₁.length)} {ψ : ResultOwnership Grade ps₁.length}
    (hc : decl.codataCases[i]? = some (j, T', d))
    (hpos : (T'.body hqp.inst).Pos d p q ς Ξ Θ B ψ) :
    ∃ sig' : Signature,
      ((sig.resumedNests D qs ps).getD [])[i]? =
        some (B.resumedNest (Signature.resumedMaps sig') (ResumedNest.positions decl.names)
          ResumedNesting.plain) := by
  obtain ⟨sig', hm⟩ := Signature.Distinct.resumedNests hqp h.2.1 h.2.2 hd h.1
  refine ⟨sig', ?_⟩
  have hT' := (TypeDeclaration.mem_casesFrom (List.mem_of_getElem? hc)).1
  have hnd := hd.destructors_nodup ⟨h.1, hT', rfl⟩
  simp only [hm, Option.getD_some, List.getElem?_map, hc, Option.map_some]
  rw [hpos.resultResumedNest hnd]
  exact congrArg some (Term.resumedNest_congr (ResumedNesting.liftN_plain _
    (hpos.resumedNesting_plain fun _ => rfl)) B)

/-- In a signature of distinct names, the resumed nesting of the result of a case of the block of a
codata type is that of the type of the result of its destructor, through the maps of a part of the
signature. -/
theorem Signature.Distinct.resumedNestAt {sig : Signature} (hd : sig.Distinct) {D : Name}
    {decl : TypeDeclaration} {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) {qs : List Quality} {ps : List Grade}
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) {i j : Nat}
    {T' : CodataType decl.sorts decl.grades decl.levels decl.scope} {d : Name} {p q ς : Grade}
    {ps₁ : List Parameter} {Ξ : Scope} {Θ : Telescope decl.levels Ξ ps₁}
    {B : Term decl.levels (Ξ.extend ps₁.length)} {ψ : ResultOwnership Grade ps₁.length}
    (hc : decl.codataCases[i]? = some (j, T', d))
    (hpos : (T'.body hqp.inst).Pos d p q ς Ξ Θ B ψ) :
    ∃ sig' : Signature,
      sig.resumedNestAt D qs ps i =
        B.resumedNest (Signature.resumedMaps sig') (ResumedNest.positions decl.names)
          ResumedNesting.plain := by
  obtain ⟨sig', hm⟩ := hd.resumedNestCase h hqp hc hpos
  exact ⟨sig', by simp only [Signature.resumedNestAt, List.getD_eq_getElem?_getD, hm,
    Option.getD_some]⟩

/-- The resumed nesting of an instance through the maps of a signature is a map. -/
theorem Signature.resumedMaps_isPlain :
    (sig : Signature) → ∀ D qs ps ϰs, (sig.resumedMaps D qs ps ϰs).isPlain = false
  | [], _, _, _, _ => rfl
  | e :: sig, D, qs, ps, ϰs => by
    simp only [Signature.resumedMaps]
    split
    · simp only [TypeDeclaration.resumedMap]
      split <;> rfl
    · exact Signature.resumedMaps_isPlain sig D qs ps ϰs

/-- The resumed nesting of an instance through the maps of a signature is not a position. -/
theorem Signature.resumedMaps_ne_direct :
    (sig : Signature) → ∀ D qs ps ϰs j, sig.resumedMaps D qs ps ϰs ≠ .direct j
  | [], _, _, _, _, _ => nofun
  | e :: sig, D, qs, ps, ϰs, j => by
    simp only [Signature.resumedMaps]
    split
    · simp only [TypeDeclaration.resumedMap]
      split <;> nofun
    · exact Signature.resumedMaps_ne_direct sig D qs ps ϰs j

theorem Entry.typeInstance_typeDeclaration {D : Name} {decl : TypeDeclaration}
    (hD : D ∈ decl.names) {qs : List Quality} {ps : List Grade}
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) :
    Entry.typeInstance D qs ps (.typeDeclaration decl) = some ⟨decl, hqp⟩ := by
  simp only [Entry.typeInstance, Entry.lookup_typeDeclaration hD, hqp, ↓reduceDIte]

theorem Signature.resumedMaps_append {D : Name} {qs : List Quality} {ps : List Grade}
    {ϰs : List ResumedNest} {sig : Signature} : (pre : Signature) → (∀ e ∈ pre, D ∉ e.names) →
      (pre ++ sig).resumedMaps D qs ps ϰs = sig.resumedMaps D qs ps ϰs
  | [], _ => rfl
  | e :: pre, h => by
    have he : Entry.typeInstance D qs ps e = none :=
      Entry.lookup_of_not_mem (h e List.mem_cons_self)
    simp only [List.cons_append, Signature.resumedMaps, he]
    exact Signature.resumedMaps_append pre fun e' he' => h e' (List.mem_cons_of_mem _ he')

/-- In a signature of distinct names, the resumed nestings of the cases of a codata type that has a
map are those of its declaration, through the maps of the entries before it. -/
theorem Signature.Distinct.resumedMaps {sig sig' : Signature} (hd : sig.Distinct)
    {decl : TypeDeclaration} (hs : (.typeDeclaration decl :: sig') <:+ sig)
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} (hT : T ∈ decl.codataTypes)
    {qs : List Quality} {ps : List Grade} (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (ϰs : List ResumedNest) :
    sig.resumedMaps T.name qs ps ϰs =
      .codata (decl.resumedNestCases (Signature.resumedMaps sig') hqp (ϰs.map (·.shift))
        decl.codataCases) (decl.names.idxOf T.name) := by
  obtain ⟨pre, rfl⟩ := hs
  have hDm := TypeDeclaration.codata_name_mem_names hT
  rw [Signature.resumedMaps_append pre
    (Signature.Distinct.not_mem_prefix List.mem_cons_self (e₀ := .typeDeclaration decl) hDm pre hd)]
  simp only [Signature.resumedMaps, Entry.typeInstance_typeDeclaration hDm hqp,
    TypeDeclaration.resumedMap]
  cases hb : decl.body with
  | data _ => simp [TypeDeclaration.codataTypes, hb] at hT
  | codata _ => rfl

/-- In a signature of distinct names, the resumed nesting of an instance of a data type that has a
map gives the fields of the constructors of its block, through the maps of the entries before it.
-/
theorem Signature.Distinct.resumedMaps_data {sig sig' : Signature} (hd : sig.Distinct)
    {decl : TypeDeclaration} (hs : (.typeDeclaration decl :: sig') <:+ sig)
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} (hT : T ∈ decl.dataTypes)
    {qs : List Quality} {ps : List Grade} (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (ϰs : List ResumedNest) :
    sig.resumedMaps T.name qs ps ϰs =
      .data (decl.resumedNestCtors (Signature.resumedMaps sig') hqp (ϰs.map (·.shift)) decl.cases)
        (decl.names.idxOf T.name) := by
  obtain ⟨pre, rfl⟩ := hs
  have hDm := TypeDeclaration.name_mem_names hT
  rw [Signature.resumedMaps_append pre
    (Signature.Distinct.not_mem_prefix List.mem_cons_self (e₀ := .typeDeclaration decl) hDm pre hd)]
  simp only [Signature.resumedMaps, Entry.typeInstance_typeDeclaration hDm hqp,
    TypeDeclaration.resumedMap]
  cases hb : decl.body with
  | data _ => rfl
  | codata _ => simp [TypeDeclaration.dataTypes, hb] at hT

/-- In a signature of distinct names, the resumed nestings of the results of a block read the maps
of the entries before its declaration. -/
theorem Signature.Distinct.resumedNests_of_suffix {sig sig' : Signature} (hd : sig.Distinct)
    {decl : TypeDeclaration} (hs : (.typeDeclaration decl :: sig') <:+ sig)
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} (hT : T ∈ decl.codataTypes)
    {qs : List Quality} {ps : List Grade} (hqp : Instance.AsMany decl.sorts decl.grades qs ps) :
    sig.resumedNests T.name qs ps = some (decl.codataCases.map fun x =>
      (x.2.1.body hqp.inst).resultResumedNest (Signature.resumedMaps sig')
        (ResumedNest.positions decl.names) ResumedNesting.plain x.2.2) := by
  obtain ⟨pre, rfl⟩ := hs
  have hDm := TypeDeclaration.codata_name_mem_names hT
  rw [Signature.resumedNests_append pre
    (Signature.Distinct.not_mem_prefix List.mem_cons_self (e₀ := .typeDeclaration decl) hDm pre hd)]
  have hd' : Signature.Distinct (Entry.typeDeclaration decl :: sig') :=
    Signature.Distinct.suffix pre hd
  have hi := Signature.Distinct.codataInstance_head hd' hT hqp
  simp only [Signature.resumedNests, hi]

/-- The case `i` of the resumed nestings of the cases `cs` of the block, a destructor `d` of the
codata type `T` at the index `j`, has this index, the grade of `d` and the resumed nesting of its
result. -/
theorem TypeDeclaration.resumedNestCases_get {maps : ResumedMaps} {decl : TypeDeclaration}
    {qs : List Quality} {ps : List Grade} (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (ϰs : List ResumedNest)
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {d : Name} :
    (cs : List (Nat × CodataType decl.sorts decl.grades decl.levels decl.scope × Name)) →
      ∀ {i j : Nat}, cs[i]? = some (j, T, d) →
        (decl.resumedNestCases maps hqp ϰs cs).get i =
          some (j, (((T.body hqp.inst).grade d).getD .zero),
            (T.body hqp.inst).resultResumedNest maps (ResumedNest.recursions decl.names)
              (ResumedNesting.ofArgs ϰs) d)
  | [], _, _, h => nomatch h
  | _ :: _, 0, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    rfl
  | _ :: cs, i + 1, _, h => by
    simp only [List.getElem?_cons_succ] at h
    exact TypeDeclaration.resumedNestCases_get hqp ϰs cs h

/-- The case `i` of the resumed nestings of the constructors of the cases `cs` of the block, a
constructor `c` of the type at the index `j`, has the resumed nestings of the fields of `c`. -/
theorem TypeDeclaration.resumedNestCtors_get {maps : ResumedMaps} {decl : TypeDeclaration}
    {qs : List Quality} {ps : List Grade} (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (ϰs : List ResumedNest) {T : DataType decl.sorts decl.grades decl.levels decl.scope}
    {c : Constructor decl.sorts decl.grades decl.levels decl.scope} :
    (cs : List (Nat × DataType decl.sorts decl.grades decl.levels decl.scope ×
      Constructor decl.sorts decl.grades decl.levels decl.scope)) →
      ∀ {i j : Nat}, cs[i]? = some (j, T, c) →
        (decl.resumedNestCtors maps hqp ϰs cs).get i =
          some (j, (c.fields hqp.inst).resumedNestFields maps (ResumedNest.recursions decl.names)
            (ResumedNesting.ofArgs ϰs))
  | [], _, _, h => nomatch h
  | _ :: _, 0, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    rfl
  | _ :: cs, i + 1, _, h => by
    simp only [List.getElem?_cons_succ] at h
    exact TypeDeclaration.resumedNestCtors_get hqp ϰs cs h

/-- A resumption at the constant `χ` of the ownership of the result gives one at every other
constant, since only a position that its nesting holds directly reads `χ`. -/
theorem Term.Resumed.regrade {sig : Signature} {names : List Name} {r : Grade}
    {qs : List Quality} {ls : List (Level k)} {ps : List Grade} {κ : Universe k} {χ : Grade}
    {Γ : Scope} {Ss : States k Γ} {gs : DestructorBranches k Γ} {ν : Nest Position}
    {T t w : Term k Γ} (h : Term.Resumed sig names r qs ls ps κ χ Ss gs ν T t w) (χ' : Grade) :
    ∃ w', Term.Resumed sig names r qs ls ps κ χ' Ss gs ν T t w' := by
  cases h with
  | plain => exact ⟨_, .plain⟩
  | block hT => exact ⟨_, .block hT⟩
  | next hI has => exact ⟨_, .next hI has⟩
  | codata h hI has hdir hpos hind hnest hgl hgs hgo hgt =>
    exact ⟨_, .codata h hI has hdir hpos hind hnest hgl hgs hgo hgt⟩
  | data h hI has hpos hCl hC hul hus hut =>
    exact ⟨_, .data h hI has hpos hCl hC hul hus hut⟩

/-- The type of a resumption is an instance at the positions of its nesting. -/
theorem Term.Resumed.instancesAt {sig : Signature} {names : List Name} {r : Grade}
    {qs : List Quality} {ls : List (Level k)} {ps : List Grade} {κ : Universe k} {χ : Grade}
    {Γ : Scope} {Ss : States k Γ} {gs : DestructorBranches k Γ} {ν : Nest Position}
    {T t w : Term k Γ} (h : Term.Resumed sig names r qs ls ps κ χ Ss gs ν T t w) :
    T.InstancesAt ν.source := by
  cases h with
  | plain => trivial
  | block hT => exact hT
  | next _ has | codata _ _ has | data _ _ has => exact has

/-! ## Agreement of the Resumed Nestings

The resumed nesting of a type, which the erasure reads, agrees with the nesting at which a term of
the type resumes its positions: both have no position, or a position that holds the same type of
the block, or the same type of the block of a map around them, or the instance of a codata type of
the signature that has a map, whose cases give each destructor of the type its index, its grade and
a resumed nesting that agrees with the nesting of its result, or the instance of a data type whose
block has a map, whose constructors give each field its grade and a resumed nesting that agrees with
its nesting, or its type of the block when it is recursive. -/

mutual

/-- The resumed nesting `ϰ` agrees with the nesting `λ` of the closed type `T`, where `names` are
the types of the block of the corecursor and `blocks` those of the block of each map around `ϰ`, the
nearest one first, in the signature.
At an instance of a codata type that has a map, the resumed nesting of the result of each destructor
of the types `S` of the block, which hold the type and every type that their destructors reach,
agrees with its nesting at each observed term and each substitution of its arguments, at the uniform
arguments of the instance and any arguments of the parameters that vary, since the recursive
destructors give these types at other such arguments.
The resumed nesting `ϰ c` of a result that holds no type of the block of this instance agrees out of
its map, which holds its shift; a recursive destructor resumes its type of the block; and that of a
nested destructor agrees below the map, at the nesting whose positions hold the types of the block
beside those of the arguments.
At an instance of a data type whose block has a map, the resumed nestings of the fields of each
constructor of the block agree with their nestings at each term of these fields, at the uniform
arguments of the instance and any arguments of the parameters that vary, since the recursive fields
read the block at other such arguments. -/
inductive ResumedNest.Agrees (sig : Signature) (names : List Name) :
    List (List Name) → ResumedNest → Nest Name → Term 0 [] → Prop where
  /-- No position. -/
  | plain {blocks : List (List Name)} {T : Term 0 []} :
      ResumedNest.Agrees sig names blocks .plain .plain T
  /-- A position, which holds the type `D` of the block of the corecursor, when no map around it has
  this type in its block. -/
  | direct {blocks : List (List Name)} {D : Name} {T : Term 0 []}
      (hn : ∀ names' ∈ blocks, D ∉ names') :
      ResumedNest.Agrees sig names blocks (.direct (names.idxOf D)) (.direct D) T
  /-- A type `D` of the block of the nearest map around it that has this type in its block, below
  `i` others. -/
  | self {blocks : List (List Name)} {i : Nat} {names' : List Name} {D : Name} {T : Term 0 []}
      (h : blocks[i]? = some names') (hD : D ∈ names')
      (hn : ∀ names'' ∈ blocks.take i, D ∉ names'') :
      ResumedNest.Agrees sig names blocks (.self i (names'.idxOf D)) (.direct D) T
  /-- An instance of a codata type that has a map, which resumes the types `S` of its block. -/
  | codata {blocks : List (List Name)} {decl : TypeDeclaration}
      {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
      {E : Name} {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
      {as : InstanceArgs 0 [] decl.scope} {νs : List (Nest Name)} {ds : ResumedNestCases}
      (h : sig.HasCodataType E decl T) (hI : decl.AsMany qs ls ps)
      (ϰ : decl.CodataCase hI.inst → ResumedNest)
      (S : Name → Prop) (hE : S E)
      (hS : ∀ c : decl.CodataCase hI.inst, S c.T'.name → (c.B.blockNest decl.names).All S)
      (hclosed : (ResumedNest.codata ds (decl.names.idxOf E)).ClosedAt blocks.length)
      (hplain : ∀ c : decl.CodataCase hI.inst, S c.T'.name → c.B.blockNest decl.names = .plain →
        ds.get c.i = some (c.j, c.p, (ϰ c).shift))
      (hagree : ∀ c : decl.CodataCase hI.inst, S c.T'.name → c.B.blockNest decl.names = .plain →
        ∀ (bs : Args 0 [] decl.varyingParams) (t : Term 0 [])
          (θ : Subst 0 [] (Scope.extend [] c.ps₁.length)),
          ResumedNest.Agrees sig names blocks (ϰ c)
            (c.B.nest (fun _ => none)
              (Nesting.liftN c.ps₁.length (c.hd.nesting (Nesting.ofArgs νs))))
            (((c.B.substLevels hI.levelSubst).subst
              (Subst.liftN _ (c.hd.obsSubstOf c.T'.name qs ls ps
                ((as.uniform decl.varying).withVarying bs) t))).subst θ))
      (hself : ∀ (c : decl.CodataCase hI.inst) (D : Name), S c.T'.name →
        c.B.blockNest decl.names = .direct D →
          ds.get c.i = some (c.j, c.p, .self 0 (decl.names.idxOf D)))
      (hnested : ∀ (c : decl.CodataCase hI.inst) (μs : List (Nest Name)), S c.T'.name →
        c.B.blockNest decl.names = .inst μs → ds.get c.i = some (c.j, c.p, ϰ c))
      (hbelow : ∀ (c : decl.CodataCase hI.inst) (μs : List (Nest Name)), S c.T'.name →
        c.B.blockNest decl.names = .inst μs →
        ∀ (bs : Args 0 [] decl.varyingParams) (t : Term 0 [])
          (θ : Subst 0 [] (Scope.extend [] c.ps₁.length)),
          ResumedNest.Agrees sig names (decl.names :: blocks) (ϰ c)
            (c.B.nest (Nest.marks decl.names id)
              (Nesting.liftN c.ps₁.length (c.hd.nesting (Nesting.ofArgs νs))))
            (((c.B.substLevels hI.levelSubst).subst
              (Subst.liftN _ (c.hd.obsSubstOf c.T'.name qs ls ps
                ((as.uniform decl.varying).withVarying bs) t))).subst θ)) :
      ResumedNest.Agrees sig names blocks (.codata ds (decl.names.idxOf E)) (.inst νs)
        (.inst E qs ls ps as)
  /-- An instance of a data type whose block has a map. -/
  | data {blocks : List (List Name)} {decl : TypeDeclaration}
      {T : DataType decl.sorts decl.grades decl.levels decl.scope} {E : Name}
      {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
      {as : InstanceArgs 0 [] decl.scope} {νs : List (Nest Name)} {cs : ResumedNestCtors}
      (h : sig.HasDataType E decl T) (hI : decl.AsMany qs ls ps)
      (hclosed : (ResumedNest.data cs (decl.names.idxOf E)).ClosedAt blocks.length)
      (hcs : ∀ c : decl.DataCase, ∃ fs, cs.get c.i = some (c.j, fs))
      (hagree : ∀ (c : decl.DataCase) (fs : ResumedNestFields), cs.get c.i = some (c.j, fs) →
        ∀ (bs : Args 0 [] decl.varyingParams) (ts : Args 0 [] (c.con.params hI.inst)),
          ResumedNestFields.Agrees sig names blocks decl.names fs (c.con.params hI.inst)
            ((c.con.fields hI.inst).nest decl.names)
            ((c.con.fields hI.inst).nestIn (fun _ => none) (Nesting.ofArgs νs))
            ((c.con.fieldsAt hI.inst hI.levelSubst
              ((as.uniform decl.varying).withVarying bs)).typesAt ts)) :
      ResumedNest.Agrees sig names blocks (.data cs (decl.names.idxOf E)) (.inst νs)
        (.inst E qs ls ps as)

/-- The resumed nestings `ϰ̄` of the fields of a constructor of the block whose types are named
`names'`, whose entries have the parameters `ps`, below the map of this block, agree with their
nestings in the block `λ̄` and at the positions of the arguments `ν̄`, at their closed types `Ā`:
each field without position in the block has a resumed nesting that agrees with its nesting out of
the map, with its grade, and each recursive field resumes its type of the block, with its grade. -/
inductive ResumedNestFields.Agrees (sig : Signature) (names : List Name) :
    List (List Name) → List Name → ResumedNestFields → List Parameter → List (Nest Name) →
      List (Nest Name) → Terms 0 [] → Prop where
  /-- No field. -/
  | nil {blocks : List (List Name)} {names' : List Name} :
      ResumedNestFields.Agrees sig names blocks names' .nil [] [] [] .nil
  /-- A field without position in the block. -/
  | field {blocks : List (List Name)} {names' : List Name} {p : Parameter} {ps : List Parameter}
      {ϰ : ResumedNest} {fs : ResumedNestFields} {ν : Nest Name} {ns νs : List (Nest Name)}
      {A : Term 0 []} {As : Terms 0 []} (ha : ResumedNest.Agrees sig names blocks ϰ ν A)
      (h : ResumedNestFields.Agrees sig names blocks names' fs ps ns νs As) :
      ResumedNestFields.Agrees sig names blocks names' (.cons p.usage ϰ.shift fs) (p :: ps)
        (.plain :: ns) (ν :: νs) (.cons A As)
  /-- A recursive field, an instance of the type `D` of the block. -/
  | recursive {blocks : List (List Name)} {names' : List Name} {p : Parameter}
      {ps : List Parameter} {fs : ResumedNestFields} {D : Name} {μ : Nest Name}
      {ns νs : List (Nest Name)} {A : Term 0 []} {As : Terms 0 []}
      (h : ResumedNestFields.Agrees sig names blocks names' fs ps ns νs As) :
      ResumedNestFields.Agrees sig names blocks names' (.cons p.usage (.self 0 (names'.idxOf D)) fs)
        (p :: ps) (.direct D :: ns) (μ :: νs) (.cons A As)

end

/-- A resumed nesting that agrees with a nesting holds the types of the blocks of the maps around it
at most. -/
theorem ResumedNest.Agrees.closedAt {sig : Signature} {names : List Name}
    {blocks : List (List Name)} {ϰ : ResumedNest} {ν : Nest Name} {T : Term 0 []}
    (h : ResumedNest.Agrees sig names blocks ϰ ν T) : ϰ.ClosedAt blocks.length := by
  cases h with
  | plain | direct => rfl
  | self h =>
    exact congrArg (ResumedNest.self · _) (ite_eq_left (List.getElem?_eq_some_iff.1 h).1)
  | codata _ _ _ _ _ _ hclosed | data _ _ hclosed => exact hclosed

/-- The resumed nesting `ϰ`, below maps whose blocks are `blocks`, agrees with the nesting `λ` of
the type `T` at each closed substitution of its variables. -/
def ResumedNest.Agreeable (sig : Signature) (names : List Name) (blocks : List (List Name))
    (ϰ : ResumedNest) (ν : Nest Name) {Γ : Scope} (T : Term 0 Γ) : Prop :=
  ∀ θ : Subst 0 [] Γ, ResumedNest.Agrees sig names blocks ϰ ν (T.subst θ)

/-- Each of the arguments `ā` of an instance satisfies `ResumedNest.Agreeable` at its resumed
nesting in `ϰs` and its nesting in `λ̄`, the last one first, one of each per argument. -/
def InstanceArgs.Agreeable (sig : Signature) (names : List Name) (blocks : List (List Name)) :
    {Γ Δ : Scope} → List ResumedNest → List (Nest Name) → InstanceArgs 0 Γ Δ → Prop
  | _, _, [], [], .nil => True
  | _, _, ϰ :: ϰs, ν :: νs, .snoc as B =>
    ResumedNest.Agreeable sig names blocks ϰ ν B ∧
      InstanceArgs.Agreeable sig names blocks ϰs νs as
  | _, _, _, _, _ => False

/-- The resumed nesting of the result of each case of the block of the codata type `D`, at the
instance of `hqp`, which the erasure of its corecursors reads, agrees with the nesting of the result
of its destructor, at any values of its levels and any substitution of its variables. -/
def Signature.ResumedNestsAgree (sig : Signature) (D : Name) (decl : TypeDeclaration)
    {qs : List Quality} {ps : List Grade} (hqp : Instance.AsMany decl.sorts decl.grades qs ps) :
    Prop :=
  ∀ (c : decl.CodataCase hqp.inst) (L : Fin decl.levels → Level 0) {Γ' : Scope}
    (φ : Subst 0 Γ' (c.Ξ.extend c.ps₁.length)),
    ResumedNest.Agreeable sig decl.names [] (sig.resumedNestAt D qs ps c.i)
      (c.B.blockNest decl.names) ((c.B.substLevels L).subst φ)

/-- The branch of each destructor of the block of `decl` has a resumption at the nesting of its
result, in the signature `sig`, at the instance of `hI`, at the closed levels `ls`, for a
corecursor of the grade `r`, at every closed substitution of the variables of the result, every
states, branches and term, as the observation of a corecursor of the block asks. -/
def TypeDeclaration.Resumes (sig : Signature) (decl : TypeDeclaration) {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} (hI : decl.AsMany qs ls ps) (r : Grade) : Prop :=
  ∀ {j : Nat} {T' : CodataType decl.sorts decl.grades decl.levels decl.scope},
    decl.codataTypes[j]? = some T' → ∀ {d : Name} {p q ς : Grade} {ps₁ : List Parameter}
    {Ξ : Scope} {Θ : Telescope decl.levels Ξ ps₁} {B : Term decl.levels (Ξ.extend ps₁.length)}
    {ψ : ResultOwnership Grade ps₁.length}, (T'.body hI.inst).Pos d p q ς Ξ Θ B ψ →
    ∀ (φ : Subst 0 [] (Ξ.extend ps₁.length)) (Ss : States 0 []) (gs : DestructorBranches 0 [])
      (t : Term 0 []), ∃ w, Term.Resumed sig decl.names r qs ls ps hI.sort
        (ψ.constant.getD .unrestrictedUnrestricted) Ss gs ((B.blockNest decl.names).map .corec)
        ((B.substLevels hI.levelSubst).subst φ) t w

end Sic.Core
