module

public import Sic.Core.Erasure
public import Sic.Core.Skeletal.Erasure.Results
public import Sic.Core.Skeletal.Shape.Recursion

/-!
# Erasure

This module defines the target language and the erasure of annex 19, which runs a recursor whose
term is erased on the term of the skeleton of its type.
The definitions are those of RFC 36, with the skeletons, beside those of `Sic/Core/Erasure.lean`.
-/

@[expose] public section

namespace Sic.Core.Skeletal

open Sic.Grading Sic.Math

mutual

/-- A term `M` of the target language over `n` variables.
RFC: `\mathsf{syntax}_M`

ADE: [`Term`][ADE], in `Graded/Erasure/Target.agda`. -/
inductive Target : Nat → Type where
  /-- A variable. -/
  | var {n : Nat} (x : Fin n) : Target n
  /-- `f.{s̄; p̄}`: the constant `f` at the qualities `s̄` and the grades `p̄`. -/
  | const {n : Nat} (f : Name) (qs : List Quality) (ps : List Grade) : Target n
  /-- `↯`, what was erased. -/
  | erased {n : Nat} : Target n
  /-- `cᵢ(M̄)`: the constructor of the case `i` of its block applied to a term for each of its
  fields, each at the multiplicity of its field. -/
  | ctor {n : Nat} (i : Nat) (Ms : Targets n) : Target n
  /-- `rec_ρ M ◀ ϱ with N̄`: the recursor of the multiplicity `ρ` on `M`, with the requirement `ϱ`
  of its recursion at run time, with a branch for each constructor, in order. -/
  | recursor {n : Nat} (ρ ϱ : Multiplicity) (M : Target n) (Ns : TargetBranches n) : Target n
  /-- `M.dᵢ(M̄) ◀ ψ ◀ ς`: the observation of `M` by the destructor of the case `i` of its block,
  applied to a term for each of its `c` arguments, each at the multiplicity and the requirement of
  its argument, with the ownership `ψ` of the result of the destructor and the ownership `ς` that
  the destructor requires of the value that it observes, at run time. -/
  | obs {n : Nat} (M : Target n) (i : Nat) {c : Nat} (ψ : ResultOwnership Multiplicity c)
      (ς : Multiplicity) (Ms : Targets n) : Target n
  /-- `corec from M̄ with P̄`: the corecursor from the state `M̄`, each entry at the multiplicity of
  its entry, with a branch for each destructor, in order. -/
  | corec {n : Nat} (Ms : Targets n) (Ns : TargetCorecBranches n) : Target n

/-- `M̄ = (M₁ ▶ π₁ ◀ ϱ₁, …, Mₙ ▶ πₙ ◀ ϱₙ)`: terms of the target language, the first one first, each
stored at the multiplicity `π` of the position that holds its value, a field, an argument or an
entry of a state, which bounds the uses of the value through this position, and with the requirement
`ϱ` of the position on the ownership of the value, at run time.
RFC: `\mathsf{syntax}_{\bar M}` -/
inductive Targets : Nat → Type where
  /-- `()`. -/
  | nil {n : Nat} : Targets n
  /-- `(M ▶ π ◀ ϱ, M̄)`. -/
  | cons {n : Nat} (π ϱ : Multiplicity) (M : Target n) (Ms : Targets n) : Targets n

/-- `N̄`: the branches of a recursor of the target language, in order.
The branch `(x̄ ▶ π̄ ◀ χ̄; ȳ ▶ π̄' ← w̄). N` is a term over a new variable for each of the `a`
fields and of the `b` recursive results, of the multiplicities `π̄` and `π̄'` at run time, each
variable of a field with the coefficient `χ` of its ownership, which multiplies the ownership of the
term of the recursor, at run time, and `w̄` gives, for each recursive result, the result that it
computes: the recursor on a recursive field, the corecursor of a lifting on a nested field, with its
shape, or nothing when the result is erased.
RFC: `\mathsf{syntax}_{\bar N}` -/
inductive TargetBranches : Nat → Type where
  /-- `()`. -/
  | nil {n : Nat} : TargetBranches n
  /-- `((x̄ ▶ π̄ ◀ χ̄; ȳ ▶ π̄' ← w̄). N, N̄)`. -/
  | cons {n : Nat} (a b : Nat) (πs κs : Fin a → Multiplicity) (πs' : Fin b → Multiplicity)
      (ks : Fin b → RecursiveResult) (N : Target (n + (a + b))) (Ns : TargetBranches n) :
      TargetBranches n

/-- `P̄`: the branches of a corecursor of the target language, in order.
The branch `(ȳ ▶ π̄ ◀ ϱ̄; z̄ ▶ π̄' ◀ ϱ̄' ↻ ϰ ◀ ψ ◀ ς). P` is a term over a new variable for each of
the `b` entries of the state and of the `c` arguments, of the multiplicities `π̄` and `π̄'` and of
the requirements `ϱ̄` and `ϱ̄'` of their entries at run time, `ϰ` is its resumption, `ψ` the
ownership of the result of its destructor and `ς` the ownership that its destructor requires of the
value that it observes, at run time.
RFC: `\mathsf{syntax}_{\bar P}` -/
inductive TargetCorecBranches : Nat → Type where
  /-- `()`. -/
  | nil {n : Nat} : TargetCorecBranches n
  /-- `((ȳ ▶ π̄ ◀ ϱ̄; z̄ ▶ π̄' ◀ ϱ̄' ↻ ϰ ◀ ψ ◀ ς). P, P̄)`. -/
  | cons {n : Nat} (o : Resumption) (b c : Nat) (πs ϱs : Fin b → Multiplicity)
      (πs' ϱs' : Fin c → Multiplicity) (ψ : ResultOwnership Multiplicity c) (ς : Multiplicity)
      (N : Target (n + (b + c))) (Ns : TargetCorecBranches n) : TargetCorecBranches n

end

mutual

/-- The term `M` with its variables renamed by `α`.

ADE: [`wk`][ADE], in `Graded/Erasure/Target.agda`. -/
def Target.rename {n m : Nat} (α : TargetRen n m) : Target m → Target n
  | .var x =>
    match α x with
    | some y => .var y
    | none => .erased
  | .const f qs ps => .const f qs ps
  | .erased => .erased
  | .ctor i Ms => .ctor i (Ms.rename α)
  | .recursor ρ ϱ M Ns => .recursor ρ ϱ (M.rename α) (Ns.rename α)
  | .obs M i ψ ς Ms => .obs (M.rename α) i ψ ς (Ms.rename α)
  | .corec Ms Ps => .corec (Ms.rename α) (Ps.rename α)

/-- The terms with their variables renamed by `α`. -/
def Targets.rename {n m : Nat} (α : TargetRen n m) : Targets m → Targets n
  | .nil => .nil
  | .cons π ϱ M Ms => .cons π ϱ (M.rename α) (Ms.rename α)

/-- The branches of a recursor with the variables of the scope renamed by `α`, under the new
variables of each branch. -/
def TargetBranches.rename {n m : Nat} (α : TargetRen n m) : TargetBranches m → TargetBranches n
  | .nil => .nil
  | .cons a b πs κs πs' ks N Ns => .cons a b πs κs πs' ks (N.rename (α.lift (a + b))) (Ns.rename α)

/-- The branches of a corecursor with the variables of the scope renamed by `α`, under the new
variables of each branch. -/
def TargetCorecBranches.rename {n m : Nat} (α : TargetRen n m) :
    TargetCorecBranches m → TargetCorecBranches n
  | .nil => .nil
  | .cons o b c πs ϱs πs' ϱs' ψ ς P Ps =>
    .cons o b c πs ϱs πs' ϱs' ψ ς (P.rename (α.lift (b + c))) (Ps.rename α)

end

mutual

/-- `target(Z)`: the term of the target language that the skeleton `Z` stands for, in every scope,
since it mentions no variable.
RFC: `\mathsf{target}_Z` -/
def Skeleton.target {n : Nat} : Skeleton → Target n
  | .empty => .erased
  | .ctor i ks => .ctor i (Skeleton.targets ks)

/-- The terms that skeletons stand for, the first one first, each at the multiplicity `0`, since a
skeleton holds no value that a use at run time reads, and at the requirement `ω`, which states
nothing. -/
def Skeleton.targets {n : Nat} : List Skeleton → Targets n
  | [] => .nil
  | k :: ks => .cons .zero .omega k.target (Skeleton.targets ks)

end

/-- `π̄(M̄)`: the multiplicities at which the terms are stored, the first one first.
RFC: `\mathsf{multiplicities}_{\bar M}` -/
def Targets.multiplicities {n : Nat} : Targets n → List Multiplicity
  | .nil => []
  | .cons π _ _ Ms => π :: Ms.multiplicities

/-- `ϱ̄(M̄)`: the requirements of the positions at which the terms are stored, the first one first.
RFC: `\mathsf{requirements}_{\bar M}` -/
def Targets.requirements {n : Nat} : Targets n → List Multiplicity
  | .nil => []
  | .cons _ ϱ _ Ms => ϱ :: Ms.requirements

/-- `π_b`: the multiplicity at run time of the variable of a field of grade `q` in a branch of a
recursor of grade `r`, given the recursive result that names the field, with its grade `e`: the uses
at run time of the field that the recursor gives minus those of the recursion on the field, the
least multiplicity that the usage allows the variable.
A field without grade, in a term that no declaration types, has `ω`, which states nothing.
RFC: `\mathsf{erase}_{\bar u}.\pi` -/
def Grade.fieldMultiplicity (r : Grade) :
    Option Grade → Option (RecursiveResult × Grade) → Multiplicity
  | some q, some (.field _, e) => (r * q).run - (e * r).run
  | some q, some (.nested _ σ, e) => (r * q).run - e.run * (σ.factor * r.run)
  | some q, some (.erased, _) | some q, none => (r * q).run
  | none, _ => .omega

mutual

/--
`⌊t⌋_S`: the erasure of a term of a scope of variables, which replaces by `↯` the positions whose
grade is in `S`.
A second-order variable has no erasure, since the scope has none.
The cases, the parameters of the fields, of the arguments and of the entries of the state, the
ownerships of the results of the destructors, the recursive results of the branches, with the shapes
of the nested fields, and the states that the branches resume are those of the declarations in the
signature `sig`.
A constructor or an observation whose case the signature does not give, and a field, an argument or
an entry whose parameter it does not give, in a term that no declaration types, are erased.
Whether a grade is in `S` decides the erasure of its position, so that `S` is decidable, as the sets
`S^m` are.
RFC: `\mathsf{erase}_t`

ADE: [`erase′`][ADE], in `Graded/Erasure/Extraction.agda`.
-/
def Term.erase (sig : Signature) (S : Set Grade) [DecidablePred (· ∈ S)] {k : Nat} {Γ : Scope}
    (hΓ : Γ.FirstOrder) : Term k Γ → Target Γ.length
  | .var (e := .var) x _ => .var x.toFin
  | .var (e := .secondOrder ..) x _ => nomatch hΓ _ x.mem
  | .sort _ => .erased
  | .const f qs _ ps => .const f qs ps
  | .inst .. => .erased
  | .ctor D qs _ ps _ c ts =>
    match sig.constructorCase D c with
    | some i => .ctor i (Terms.erase sig S hΓ ts ((sig.fieldParams D c qs ps).getD []))
    | none => .erased
  | .recursor r ς χ D qs _ ps _ t κ _ us =>
    .recursor r.run
      (if r ∈ S then .omega else
        (Signature.recursionRequirement sig D qs ps ⟨κ.quality, r, ς⟩ χ).run)
      (if r ∈ S then (Signature.skeleton sig D qs ps).target else Term.erase sig S hΓ t)
      (Branches.erase sig S hΓ r us (Signature.recursiveResults sig D qs ps ⟨κ.quality, r, ς⟩ χ)
        ((sig.caseFieldParams D qs ps).getD []))
  | .obs D qs _ ps _ t d bs =>
    match sig.destructorCase D d with
    | some i =>
      .obs (Term.erase sig S hΓ t) i
        (((sig.argumentParams D d qs ps).getD ResultOwnership.noArguments).2.1.map Grade.run)
        ((sig.argumentParams D d qs ps).getD ResultOwnership.noArguments).2.2.run
        (Terms.erase sig S hΓ bs
          ((sig.argumentParams D d qs ps).getD ResultOwnership.noArguments).1)
    | none => .erased
  | .corec r D qs _ ps _ ss Ss vs =>
    .corec (Terms.erase sig S hΓ ss (((sig.position D).bind Ss.get).elim []
      fun ⟨_, ps, _⟩ => ps.map fun p => ⟨r * p.usage, p.requirement⟩))
      (DestructorBranches.erase sig S hΓ vs ((sig.destructorGrades D qs ps).getD [])
        (((sig.resumedNests D qs ps).getD []).map
          (·.erase fun j => Resumption.ofArity (decide (r ∈ S)) (some ((Ss.arity j).getD 0))))
        (((sig.destructorArguments D qs ps).getD []).map fun ⟨j, as⟩ =>
          ((Ss.get j).elim [] fun ⟨_, ps, _⟩ => ps.map fun p => ⟨r * p.usage, p.requirement⟩,
            as)))
  | .equality .. | .refl .. | .propExt .. | .proj .. | .coind .. => .erased
  | .transp _ _ _ _ _ _ u => Term.erase sig S hΓ u

/-- `⌊t̄⌋_{S, p̄}`: the erasure of the fields of a constructor, of the arguments of an observation
or of the state of a corecursor, each at its parameter in `ps`.
A term without parameter is erased, and stored at the multiplicity and the requirement `ω`, which
state nothing.
RFC: `\mathsf{erase}_{\bar t}` -/
def Terms.erase (sig : Signature) (S : Set Grade) [DecidablePred (· ∈ S)] {k : Nat} {Γ : Scope}
    (hΓ : Γ.FirstOrder) : Terms k Γ → List Parameter → Targets Γ.length
  | .nil, _ => .nil
  | .cons _ ts, [] => .cons .omega .omega .erased (Terms.erase sig S hΓ ts [])
  | .cons t ts, p :: ps =>
    .cons p.usage.run p.requirement.run (if p.usage ∈ S then .erased else Term.erase sig S hΓ t)
      (Terms.erase sig S hΓ ts ps)

/-- `⌊ū⌋_{S, r, w̄̄, q̄̄ ◀ r̄̄}`: the erasure of the branches of a recursor of grade `r`, under
their new variables, each with what computes each of its recursive results, in the recursive results
`ws` of its constructor.
A result whose grade is in `S` is not computed, `⊥`, nor one that its constructor does not give, in
a term that no declaration types.
RFC: `\mathsf{erase}_{\bar u}` -/
def Branches.erase (sig : Signature) (S : Set Grade) [DecidablePred (· ∈ S)] {k : Nat} {Γ : Scope}
    (hΓ : Γ.FirstOrder) (r : Grade) :
    Branches k Γ → List (List RecursiveResult) → List (List Parameter) → TargetBranches Γ.length
  | .nil, _, _ => .nil
  | .cons v a b gs u us, ws, fs =>
    .cons a b
      (fun l => Grade.fieldMultiplicity r (((fs.headD [])[(l : Nat)]?).map (·.usage))
        (((ws.headD []).zip gs.toList).find? fun x => x.1.fieldPosition == some (l : Nat)))
      (fun l => r.fieldCoefficient (fs.headD [])[(l : Nat)]?)
      (fun j => gs[j].run)
      (fun j => if gs[j] ∈ S then .erased else ((ws.headD [])[(j : Nat)]?).getD .erased)
      ((Scope.length_extend_extend (Γ.extend v) a b ▸
        Term.erase sig S (((hΓ.extend v).extend a).extend b) u).rename
          ((TargetRen.drop Γ v).lift (a + b)))
      (Branches.erase sig S hΓ r us ws.tail fs.tail)

/-- `⌊ḡ⌋_{S, p̄, ϰ̄, ō̄}`: the erasure of the branches of a corecursor, under their new variables,
each at the grade `p` of its destructor in `p̄`, with its resumption in `ϰ̄`.
The variable of an entry of its state or of an argument of the grade `o` has the multiplicity
`run(⌜11ᵐ ⊙ p⌝ · o)`, the grade that the usage gives it at run time, which is `0` when `p` has no
use at run time, since no observation then runs the branch.
A branch without grade is erased, and states nothing of its variables, of its result and of the
value that it observes.
The variables of the parameters that vary, which only the erased parts of a branch use, are
dropped.
RFC: `\mathsf{erase}_{\bar g}` -/
def DestructorBranches.erase (sig : Signature) (S : Set Grade) [DecidablePred (· ∈ S)] {k : Nat}
    {Γ : Scope} (hΓ : Γ.FirstOrder) :
    DestructorBranches k Γ → List Grade → List Resumption →
      List (List Parameter × Σ ps : List Parameter, ResultOwnership Grade ps.length × Grade) →
      TargetCorecBranches Γ.length
  | .nil, _, _, _ => .nil
  | .cons nv b c v vs, p :: ps, ks, pss =>
    .cons (ks.headD .none) b c
      (fun j => (((pss.headD ([], ResultOwnership.noArguments)).1[(j : Nat)]?).map
        fun q => ((Mode.oneOne ⊙ p).grade * q.usage).run).getD .omega)
      (fun j => (((pss.headD ([], ResultOwnership.noArguments)).1[(j : Nat)]?).map
        (·.requirement.run)).getD .omega)
      (fun j => (((pss.headD ([], ResultOwnership.noArguments)).2.1[(j : Nat)]?).map
        fun q => ((Mode.oneOne ⊙ p).grade * q.usage).run).getD .omega)
      (fun j => (((pss.headD ([], ResultOwnership.noArguments)).2.1[(j : Nat)]?).map
        (·.requirement.run)).getD .omega)
      (((pss.headD ([], ResultOwnership.noArguments)).2.2.1.toArity c).map Grade.run)
      (pss.headD ([], ResultOwnership.noArguments)).2.2.2.run
      (if p ∈ S then .erased else (Scope.length_extend_extend (Γ.extend nv) b c ▸
        Term.erase sig S (((hΓ.extend nv).extend b).extend c) v).rename
          ((TargetRen.drop Γ nv).lift (b + c)))
      (DestructorBranches.erase sig S hΓ vs ps ks.tail pss.tail)
  | .cons _ b c _ vs, [], ks, pss => .cons (ks.headD .none) b c (fun _ => .omega)
      (fun _ => .omega) (fun _ => .omega) (fun _ => .omega) ⟨none, fun _ => none⟩ .omega .erased
      (DestructorBranches.erase sig S hΓ vs [] ks.tail pss.tail)

end

end Sic.Core.Skeletal
