module

public import Sic.Core.Skeletal.Evaluation

/-!
# Same Run

This module defines when a run with the skeletons of annex 14 of RFC 36 and a run with the recursors
that run on `↯` are the same.
The two runs are on two heaps, `H` and `H'`, since only the first allocates the constructors of the
skeletons, so that a relation `β` between their addresses says which addresses stand for each other.
The runs are the same when they give related values, read related cells in the same order, and
differ, at the addresses that `β` does not relate, by values without use at run time.

The terms of the two target languages correspond when they are equal up to the only cases, which the
first language does not have, and up to the recursors whose term is erased, which run on the term of
the skeleton of a data type in the first language, and on `↯` in the second, with the only case of
the same type and the requirement of its recursion.
The first argument of each relation is of the first language, whose definitions have the namespace
`Skeletal`.

The correspondence of the terms takes as a parameter `E` what it asks of the skeleton, of the only
case and of the requirement of a recursor whose term is erased, with the branches of this recursor:
the comparison asks that they be those of the same type, and its proof asks more.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading Sic.Math

/-! ## Terms

The correspondence of the terms, of the shapes and of the recursive results follows their
structure. -/

/-- The skeleton `Z` and the only case `ı` are those of the same data type. -/
def SameType (sig : Signature) (Z : Skeletal.Skeleton) (ı : Option Nat) : Prop :=
  ∃ D qs ps, Z = Skeletal.Signature.skeleton sig D qs ps ∧ ı = sig.onlyCase D

/-- The skeleton `Z`, the only case `ı` and the requirement `ϱ` are those of the same data type, of
which `ϱ` is the requirement `r̂` of the recursion, of a recursor whose grade has the multiplicity
`0`. -/
def SameRecursion (sig : Signature) (Z : Skeletal.Skeleton) (ı : Option Nat) (ϱ : Multiplicity) :
    Prop :=
  ∃ D qs ps v χ, v.recursion.run = .zero ∧ Z = Skeletal.Signature.skeleton sig D qs ps ∧
    ı = sig.onlyCase D ∧ ϱ = (sig.recursionRequirement D qs ps v χ).run

mutual

/-- Two shapes correspond when they are equal up to the skeletons and the only cases of their
motives, which `P` relates. -/
inductive Shape.Corresponds (P : Skeletal.Skeleton → Option Nat → Prop) :
    Skeletal.Shape → Shape → Prop where
  /-- No destructor. -/
  | nil : Shape.Corresponds P .nil .nil
  /-- A destructor and the others. -/
  | cons {i c : Nat} {ρ : Multiplicity} {πs ϱs πs' ϱs' : Fin c → Multiplicity}
      {ψ : ResultOwnership Multiplicity c} {ς : Multiplicity} {ψ₀ : ResultOwnership Multiplicity c}
      {ς₀ : Multiplicity} {Υ : Skeletal.Shape.Next} {Υ' : Shape.Next} {Ξ : Skeletal.Shape}
      {Ξ' : Shape} (h : Shape.Next.Corresponds P Υ Υ') (hs : Shape.Corresponds P Ξ Ξ') :
      Shape.Corresponds P (.cons i c ρ πs ϱs πs' ϱs' ψ ς ψ₀ ς₀ Υ Ξ)
        (.cons i c ρ πs ϱs πs' ϱs' ψ ς ψ₀ ς₀ Υ' Ξ')

/-- The shapes of two results correspond. -/
inductive Shape.Next.Corresponds (P : Skeletal.Skeleton → Option Nat → Prop) :
    Skeletal.Shape.Next → Shape.Next → Prop where
  /-- The recursor itself, with a skeleton and an only case that `P` relates. -/
  | recursor {Z : Skeletal.Skeleton} {ı : Option Nat} (h : P Z ı) :
      Shape.Next.Corresponds P (.recursor Z) (.recursor ı)
  /-- The next lifting. -/
  | lifting {top : Bool} {Ξ : Skeletal.Shape} {Ξ' : Shape} (h : Shape.Corresponds P Ξ Ξ') :
      Shape.Next.Corresponds P (.lifting top Ξ) (.lifting top Ξ')
  /-- The lifting that holds the result. -/
  | self : Shape.Next.Corresponds P .self .self

end

/-- Two recursive results correspond when they are equal up to the only case of a recursive field
and to the skeletons and the only cases of the shape of a nested field, which `P` relates. -/
inductive RecursiveResult.Corresponds (P : Skeletal.Skeleton → Option Nat → Prop) :
    Skeletal.RecursiveResult → RecursiveResult → Prop where
  /-- An erased result. -/
  | erased : RecursiveResult.Corresponds P .erased .erased
  /-- The recursor on the same field. -/
  | field {b : Nat} {ı : Option Nat} : RecursiveResult.Corresponds P (.field b) (.field b ı)
  /-- The corecursor of a lifting on the same field. -/
  | nested {b : Nat} {Ξ : Skeletal.Shape} {Ξ' : Shape} (h : Shape.Corresponds P Ξ Ξ') :
      RecursiveResult.Corresponds P (.nested b Ξ) (.nested b Ξ')

/-- What the correspondence of the terms asks of a recursor whose term is erased: a property of its
branches in the two languages, of its skeleton, of its only case and of its requirement. -/
abbrev ErasedRecursors : Type :=
  ∀ n : Nat, Skeletal.TargetBranches n → TargetBranches n → Skeletal.Skeleton → Option Nat →
    Multiplicity → Prop

mutual

/-- Two terms correspond when they are equal up to the only cases and to the recursors whose term is
erased, of which `E` holds. -/
inductive Target.Corresponds (sig : Signature) (E : ErasedRecursors) :
    {n : Nat} → Skeletal.Target n → Target n → Prop where
  /-- The same variable. -/
  | var {n : Nat} {x : Fin n} : Target.Corresponds sig E (.var x) (.var x)
  /-- The same constant. -/
  | const {n : Nat} {f : Name} {qs : List Quality} {ps : List Grade} :
      Target.Corresponds sig E (n := n) (.const f qs ps) (.const f qs ps)
  /-- `↯`. -/
  | erased {n : Nat} : Target.Corresponds sig E (n := n) .erased .erased
  /-- The same constructor of fields that correspond. -/
  | ctor {n i : Nat} {Ms : Skeletal.Targets n} {Ms' : Targets n}
      (hs : Targets.Corresponds sig E Ms Ms') : Target.Corresponds sig E (.ctor i Ms) (.ctor i Ms')
  /-- The recursor that uses its term, on terms that correspond. -/
  | recursor {n : Nat} {ı : Option Nat} {ρ ϱ : Multiplicity} {M : Skeletal.Target n} {M' : Target n}
      {Ns : Skeletal.TargetBranches n} {Ns' : TargetBranches n} (hρ : ρ ≠ .zero)
      (h : Target.Corresponds sig E M M') (hs : TargetBranches.Corresponds sig E Ns Ns') :
      Target.Corresponds sig E (.recursor ρ ϱ M Ns) (.recursor ı ρ ϱ M' Ns')
  /-- The recursor whose term is erased, on the term of a skeleton, with the requirement `ω`, and on
  `↯`, with the requirement `ϱ`. -/
  | recursorErased {n : Nat} {Z : Skeletal.Skeleton} {ı : Option Nat} {ϱ : Multiplicity}
      {Ns : Skeletal.TargetBranches n} {Ns' : TargetBranches n} (hE : E n Ns Ns' Z ı ϱ)
      (hs : TargetBranches.Corresponds sig E Ns Ns') :
      Target.Corresponds sig E (.recursor .zero .omega Z.target Ns)
        (.recursor ı .zero ϱ .erased Ns')
  /-- The same observation of terms that correspond. -/
  | obs {n : Nat} {M : Skeletal.Target n} {M' : Target n} {i c : Nat}
      {ψ : ResultOwnership Multiplicity c} {ς : Multiplicity} {Ms : Skeletal.Targets n}
      {Ms' : Targets n} (h : Target.Corresponds sig E M M')
      (hs : Targets.Corresponds sig E Ms Ms') :
      Target.Corresponds sig E (.obs M i ψ ς Ms) (.obs M' i ψ ς Ms')
  /-- The corecursor of states and of branches that correspond. -/
  | corec {n : Nat} {Ms : Skeletal.Targets n} {Ms' : Targets n}
      {Ps : Skeletal.TargetCorecBranches n} {Ps' : TargetCorecBranches n}
      (h : Targets.Corresponds sig E Ms Ms') (hs : TargetCorecBranches.Corresponds sig E Ps Ps') :
      Target.Corresponds sig E (.corec Ms Ps) (.corec Ms' Ps')

/-- The terms correspond one by one, at the same multiplicities and requirements. -/
inductive Targets.Corresponds (sig : Signature) (E : ErasedRecursors) :
    {n : Nat} → Skeletal.Targets n → Targets n → Prop where
  /-- No term. -/
  | nil {n : Nat} : Targets.Corresponds sig E (n := n) .nil .nil
  /-- The first term and the others. -/
  | cons {n : Nat} {π ϱ : Multiplicity} {M : Skeletal.Target n} {M' : Target n}
      {Ms : Skeletal.Targets n} {Ms' : Targets n} (h : Target.Corresponds sig E M M')
      (hs : Targets.Corresponds sig E Ms Ms') :
      Targets.Corresponds sig E (.cons π ϱ M Ms) (.cons π ϱ M' Ms')

/-- The branches of a recursor correspond one by one, with the same annotations and recursive
results that correspond. -/
inductive TargetBranches.Corresponds (sig : Signature) (E : ErasedRecursors) :
    {n : Nat} → Skeletal.TargetBranches n → TargetBranches n → Prop where
  /-- No branch. -/
  | nil {n : Nat} : TargetBranches.Corresponds sig E (n := n) .nil .nil
  /-- The first branch and the others. -/
  | cons {n a b : Nat} {πs κs : Fin a → Multiplicity} {πs' : Fin b → Multiplicity}
      {ks : Fin b → Skeletal.RecursiveResult} {ks' : Fin b → RecursiveResult}
      {N : Skeletal.Target (n + (a + b))} {N' : Target (n + (a + b))}
      {Ns : Skeletal.TargetBranches n} {Ns' : TargetBranches n}
      (hk : ∀ j, RecursiveResult.Corresponds (SameType sig) (ks j) (ks' j))
      (h : Target.Corresponds sig E N N') (hs : TargetBranches.Corresponds sig E Ns Ns') :
      TargetBranches.Corresponds sig E (.cons a b πs κs πs' ks N Ns)
        (.cons a b πs κs πs' ks' N' Ns')

/-- The branches of a corecursor correspond one by one, with the same resumptions and annotations.
-/
inductive TargetCorecBranches.Corresponds (sig : Signature) (E : ErasedRecursors) :
    {n : Nat} → Skeletal.TargetCorecBranches n → TargetCorecBranches n → Prop where
  /-- No branch. -/
  | nil {n : Nat} : TargetCorecBranches.Corresponds sig E (n := n) .nil .nil
  /-- The first branch and the others. -/
  | cons {n : Nat} {o : Resumption} {b c : Nat} {πs ϱs : Fin b → Multiplicity}
      {πs' ϱs' : Fin c → Multiplicity} {ψ : ResultOwnership Multiplicity c} {ς : Multiplicity}
      {N : Skeletal.Target (n + (b + c))} {N' : Target (n + (b + c))}
      {Ps : Skeletal.TargetCorecBranches n} {Ps' : TargetCorecBranches n}
      (h : Target.Corresponds sig E N N') (hs : TargetCorecBranches.Corresponds sig E Ps Ps') :
      TargetCorecBranches.Corresponds sig E (.cons o b c πs ϱs πs' ϱs' ψ ς N Ps)
        (.cons o b c πs ϱs πs' ϱs' ψ ς N' Ps')

end

/-! ## Values

The values at related addresses are of the same kind, and hold related addresses. -/

/-- The environments `E` and `E'` give each variable of the set `X` related cells. -/
def RelatedCells (β : Nat → Nat → Prop) {n : Nat} (X : Set (Fin n)) (E E' : List Nat) : Prop :=
  ∀ x, x ∈ X → ∃ c c', E[(x : Nat)]? = some c ∧ E'[(x : Nat)]? = some c' ∧ β c c'

/-- Two values correspond when they are of the same kind, with the same multiplicities, requirements
and resumptions, with related addresses, and for the closures with branches that correspond, and
related cells for each variable of their scope that occurs in the branches.
The occurrences are read in the branches of the second language: the terms that correspond differ by
terms that read no variable only. -/
inductive Value.Corresponds (sig : Signature) (E : ErasedRecursors) (β : Nat → Nat → Prop) :
    Skeletal.Value → Value → Prop where
  /-- `↯`. -/
  | erased : Value.Corresponds sig E β .erased .erased
  /-- The same constructor of related fields. -/
  | ctor {i : Nat} {πs ϱs : List Multiplicity} {as as' : List Nat} (hs : List.Pointwise β as as') :
      Value.Corresponds sig E β (.ctor i πs ϱs as) (.ctor i πs ϱs as')
  /-- The closures of branches that correspond, of related entries of the state. -/
  | corec {n : Nat} {C C' : List Nat} {Ps : Skeletal.TargetCorecBranches n}
      {Ps' : TargetCorecBranches n} {πs ϱs : List Multiplicity} {as as' : List Nat}
      (h : TargetCorecBranches.Corresponds sig E Ps Ps')
      (hC : RelatedCells β { x | Ps'.Occurs x } C C') (hs : List.Pointwise β as as') :
      Value.Corresponds sig E β (.corec n C Ps πs ϱs as) (.corec n C' Ps' πs ϱs as')
  /-- The cells of the same multiplicity that bind related addresses. -/
  | cell {π : Multiplicity} {a a' : Nat} (h : β a a') :
      Value.Corresponds sig E β (.cell π a) (.cell π a')
  /-- The related values whose positions closures of branches that correspond resume, by the same
  resumptions. -/
  | resumed {n : Nat} {C C' : List Nat} {Ps : Skeletal.TargetCorecBranches n}
      {Ps' : TargetCorecBranches n} {ks : ResumptionCases} {j a a' : Nat}
      (h : TargetCorecBranches.Corresponds sig E Ps Ps')
      (hC : RelatedCells β { x | Ps'.Occurs x } C C') (ha : β a a') :
      Value.Corresponds sig E β (.resumed n C Ps ks j a) (.resumed n C' Ps' ks j a')

/-- The value of a run with the skeletons has no use at run time: `↯`, a constructor whose positions
all have the multiplicity `0`, or a cell of the multiplicity `0`. -/
def Skeletal.Value.Unused : Skeletal.Value → Prop
  | .erased => True
  | .ctor _ πs _ _ => ∀ π ∈ πs, π = .zero
  | .cell π _ => π = .zero
  | .corec .. | .resumed .. => False

/-- The value of a run with the only cases has no use at run time: `↯`, a constructor whose
positions all have the multiplicity `0`, or a cell of the multiplicity `0`. -/
def Value.Unused : Value → Prop
  | .erased => True
  | .ctor _ πs _ _ => ∀ π ∈ πs, π = .zero
  | .cell π _ => π = .zero
  | .corec .. | .resumed .. => False

/-! ## Runs

Two runs are the same when a relation between the addresses of their heaps relates their values and
the cells that they read. -/

/-- The run that gives the value at the address `a` of the heap `H` and reads the cells `R`, with
the skeletons, and the one that gives the value at the address `a'` of the heap `H'` and reads the
cells `R'`, with the only cases, are the same, where `β` relates their addresses. -/
structure SameRun (sig : Signature) (β : Nat → Nat → Prop) (a : Nat) (H : Skeletal.Heap)
    (R : List Nat) (a' : Nat) (H' : Heap) (R' : List Nat) : Prop where
  /-- Each address of `H` is related to one address of `H'` at most. -/
  right_unique : ∀ b b' c', β b b' → β b c' → b' = c'
  /-- Each address of `H'` is related to one address of `H` at most. -/
  left_unique : ∀ b c b', β b b' → β c b' → b = c
  /-- The values of the runs are related. -/
  value : β a a'
  /-- The cells read are related one by one, so that related cells are read as many times, in the
  same order. -/
  reads : List.Pointwise β R R'
  /-- The values at related addresses correspond. -/
  values : ∀ b b', β b b' → ∃ v v', H[b]? = some v ∧ H'[b']? = some v' ∧
    Value.Corresponds sig (fun _ _ _ Z ı ϱ => SameRecursion sig Z ı ϱ) β v v'
  /-- The value of `H` at an address that is not related has no use at run time. -/
  left_unused : ∀ b v, H[b]? = some v → (∃ b', β b b') ∨ v.Unused
  /-- The value of `H'` at an address that is not related has no use at run time. -/
  right_unused : ∀ b' v', H'[b']? = some v' → (∃ b, β b b') ∨ v'.Unused

end Sic.Core
