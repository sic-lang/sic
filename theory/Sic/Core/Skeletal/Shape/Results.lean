module

public import Sic.Core.Lifting
public import Sic.Core.Skeletal.Shape

/-!
# Shapes of the Recursive Results

This module defines the shape of annex 14 that the erasure of a recursor gives the recursive result
of a field of a constructor, read from the signature.
The definitions are those of RFC 36, with the skeletons, beside those of
`Sic/Core/Shape/Results.lean`.
-/

@[expose] public section

namespace Sic.Core.Skeletal

open Sic.Grading

variable {k : Nat}

/-- What a type lifted gives the recursive result that it is the type of, as the lifting gives it.
-/
structure Shape.Motive where
  /-- The shape `Υ` of the recursive result. -/
  next : Shape.Next
  /-- The factor `π` of the recursive result. -/
  factor : Grade
  /-- The ownership `χ'` of the recursive result. -/
  ownership : Grade

/-- The shape and the factor of the lifting of the type `D` at the instance of the qualities `qs`
and of the grades `ps`, whose parameters at the positions of `ms` are lifted, each with the shape,
the factor and the ownership of its motive, when the signature declares this lifting. -/
abbrev Shape.Lookup : Type :=
  Name → List Quality → List Grade → List (Nat × Shape.Motive) → Option (Shape × Grade)

/-- The shape of a variable whose nesting is `λ`. -/
def Nest.motive : Nest Shape.Motive → Option Shape.Motive
  | .direct m => some m
  | _ => none

/-- The lifting at the shapes `ms` of its arguments is at the top: none of them holds a position
`self` of a lifting around it. -/
def Shape.motivesTop (ms : List (Nat × Shape.Motive)) : Bool :=
  ms.all fun m => !m.2.next.isOpen

mutual

/-- The shape of the recursive result of a term of the type `A`, whose nesting is `λ`, where
`lookup` gives the shapes of the liftings, `block` the shapes of the types of the block and `Λ`
those of the variables lifted, as `Term.Lifts` lifts it.
The binder `n` stands for `λ`.
RFC: `\mathsf{shape}_A` -/
def Term.shape (v : Lifting.Variables) (lookup : Shape.Lookup) (block : Name → Option Shape.Motive)
    {Γ : Scope} (Λ : Nesting Shape.Motive Γ) (n : Nest Name) : Term k Γ → Option Shape.Motive
  | .var x _ => Nest.motive (Λ x)
  | .inst D qs _ ps as =>
    match n with
    | .direct E => block E
    | _ =>
      match InstanceArgs.shapes v lookup block Λ n.args as with
      | some (m :: ms) =>
        (lookup D qs ps (m :: ms)).map fun σ =>
          ⟨.lifting (Shape.motivesTop (m :: ms)) σ.1, σ.2, .linearLinear⟩
      | _ => none
  | _ => none
termination_by structural A => A

/-- The positions and the shapes of the arguments `ā` of an instance that are lifted, whose nestings
are `λ̄`, the last one first, the first argument first, as `InstanceArgs.Lifts` lifts them.
The position of an argument is the number of the arguments before it.
RFC: `\mathsf{shape}_{\bar a}` -/
def InstanceArgs.shapes (v : Lifting.Variables) (lookup : Shape.Lookup)
    (block : Name → Option Shape.Motive) {Γ : Scope} (ν : Nesting Shape.Motive Γ) :
    List (Nest Name) → {Δ : Scope} → InstanceArgs k Γ Δ → Option (List (Nat × Shape.Motive))
  | _, _, .nil => some []
  | ns, _, .snoc (Δ := Δ) as B =>
    match InstanceArgs.shapes v lookup block ν ns.tail as,
      Term.shape v lookup block (Nesting.liftN _ ν) (ns.headD .plain) B with
    | some l, some m => some (l ++ [(Δ.length, m)])
    | some l, none => if (ns.headD .plain).isPlain then some l else none
    | none, _ => none
termination_by structural _ _ as => as

end

/-- The shapes of the types of the block of the lifting of the type `D`, as its lifting gives them:
`D` itself, the result of a recursive destructor or a type below this result, has the shape `self`,
of the factor `ωωᵖ` and the ownership `11ᵖ` of its block motive, and the other types none. -/
def Shape.selfBlock (D : Name) : Name → Option Shape.Motive :=
  fun E => if E = D then some ⟨.self, .unrestrictedUnrestricted, .linearLinear⟩ else none

/-- The shape of the lifting of the type `D` of the block whose types are named `names`, whose
destructors are `d̄`, checked in the mode `m`, on the axis `ax` of the grades, where `Λ` gives the
shapes of the variables lifted, and the meet of the grades of its destructors times the factors of
their results, absent without destructor, as `Destructors.Lifts` and `Destructors.Factor` give them.
The axis `β` of the grades is the function `ax : Grade → Multiplicity`, `Grade.run` or
`Grade.total`: an axis reads each grade on one of its multiplicities, which is what a projection of
a grade does, so the walk applies the projection itself, with no name of the axis to decode.
RFC: `\mathsf{shape}_{\bar d}` -/
def Destructors.shape (sig : Signature) (v : Lifting.Variables) (m : Mode)
    (ax : Grade → Multiplicity) (lookup : Shape.Lookup) (names : List Name) (D : Name) :
    {Γ : Scope} → Nesting Shape.Motive Γ → {ns : List Name} → Destructors k Γ ns →
      Shape × Option Grade
  | _, _, [], .nil => (.nil, none)
  | _, Λ, d :: _, .cons (ps := ps) p _ ς₀ _ _ B _ ψ₀ ds =>
    let rest := Destructors.shape sig v m ax lookup names D (Nesting.lift Λ) ds
    match Term.shape v lookup (Shape.selfBlock D) (Nesting.liftN ps.length Λ)
        (B.blockNest names) B with
    | none => rest
    | some μ =>
      let p' := Lifting.resultGrade v.quality p
      ⟨.cons ((sig.destructorCase D d).getD 0) ps.length (ax p')
        (fun j => ax ps[j].usage) (fun j => ax ps[j].requirement)
        (fun j => ax ((m ⊙ p').grade * (ps[j].scale (v.recursion * μ.factor)).usage))
        (fun j => ax ps[j].requirement)
        ((Lifting.resultOwnership μ.ownership _).map ax) (ax v.requirement)
        (ψ₀.map ax) (ax ς₀) μ.next rest.1,
        some ((p' * μ.factor).meetWith rest.2)⟩
termination_by structural _ _ ds => ds

/-- The shapes of the parameters of a type declaration, the parameter at each position of `ms`
lifted with its shape, and the others not. -/
def Shape.motives {Δ : Scope} (ms : List (Nat × Shape.Motive)) : Nesting Shape.Motive Δ :=
  fun x =>
    match ms.lookup x.level with
    | some m => .direct m
    | none => .plain

/-- The shapes of the liftings that the entries of a signature declare, checked in the mode `m`, on
the axis `ax` of the grades, each read from the entries before its lifting, so that it does not
depend on the entries after it.
RFC: `\mathsf{shape}_\Sigma` -/
def Signature.shapes (v : Lifting.Variables) (m : Mode) (ax : Grade → Multiplicity) :
    Signature → Shape.Lookup
  | [] => fun _ _ _ _ => none
  | .typeDeclaration L :: sig' => fun D qs ps ms =>
    if L.names = [Lifting.name D (ms.map (·.1))] then
      sig'.findSome? fun
        | .typeDeclaration decl =>
          if hqp : Instance.AsMany decl.sorts decl.grades qs ps then
            (decl.codataTypes.find? (·.name == D)).map fun T =>
              let σ := Destructors.shape sig' v m ax
                (Signature.shapes v m ax sig') decl.names D (Shape.motives ms) (T.body hqp.inst)
              (σ.1, σ.2.getD .noneNone)
          else none
        | _ => none
    else Signature.shapes v m ax sig' D qs ps ms
  | _ :: sig' => Signature.shapes v m ax sig'
termination_by structural sig => sig

/-- The shapes of the types of the block whose names are `names`, for a recursor whose results that
are motives have the ownership `χ`, at the instance of the qualities `qs` and of the grades `ps`:
the recursor itself, as the lifting of the block gives it.
RFC: `\mathsf{shape}_{\mathcal{D}}` -/
def Signature.blockShapes (sig : Signature) (names : List Name) (qs : List Quality)
    (ps : List Grade) (χ : Grade) : Name → Option Shape.Motive :=
  fun D =>
    if D ∈ names then some ⟨.recursor (Signature.skeleton sig D qs ps), .linearLinear, χ⟩ else none

/-- The shape of the nested result of a field, from the shape of its type. -/
def Shape.Motive.nested : Option Shape.Motive → Option Shape
  | some ⟨.lifting _ σ, _, _⟩ => some σ
  | _ => none

/-- The shapes of the nested results of the fields of a telescope, the first one first, at the
nestings of their types in the block whose names are `names`, where `lookup` gives the shapes of the
liftings and `block` those of the types of the block.
The variables of the fields have no shape, since the lifting of a block lifts no variable.
RFC: `\mathsf{shapes}_\Theta` -/
def Telescope.nestedShapes (v : Lifting.Variables) (lookup : Shape.Lookup)
    (block : Name → Option Shape.Motive) (names : List Name) :
    {Γ : Scope} → {ps : List Parameter} → Telescope k Γ ps → List (Option Shape)
  | _, [], .nil => []
  | _, _ :: _, .cons _ _ A Θ =>
    Shape.Motive.nested (Term.shape v lookup block Nesting.plain (A.blockNest names) A) ::
      Telescope.nestedShapes v lookup block names Θ

/-- The shapes of the nested results of the fields of the constructor `con` at the instance `I`, in
a block whose types are named `names`, of a recursor of the variables `v` whose results that are
motives have the ownership `χ`, at the instance of the qualities `qs` and of the grades `ps`,
computed in the mode `m` on the axis `ax` of the grades, in the signature `sig`.
RFC: `\mathsf{shapes}_c` -/
def Constructor.nestedShapes {j g k' : Nat} {Δ : Scope} (sig : Signature) (v : Lifting.Variables)
    (m : Mode) (ax : Grade → Multiplicity) (names : List Name) (qs : List Quality)
    (ps : List Grade) (χ : Grade) (con : Constructor j g k' Δ) (I : Instance j g) :
    List (Option Shape) :=
  Telescope.nestedShapes v (Signature.shapes v m ax sig)
    (Signature.blockShapes sig names qs ps χ) names (con.fields I)

end Sic.Core.Skeletal
