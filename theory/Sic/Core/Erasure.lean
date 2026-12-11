module

public import Sic.Core.Erasure.Results
public import Sic.Core.Shape.Recursion
public import Sic.Core.Syntax.Terms
public import Sic.Math.Set

/-!
# Erasure

This module defines the erasure of annex 19 of RFC 36, which compiles a term to an untyped target
language.
The erasure `⌊t⌋_S` replaces by `↯` the positions of `t` whose grade is in the set `S`.
The set `S^m` of the grades that a term checked in the mode `m` does not count gives the extraction,
`⌊t⌋_{S^{11ᵐ}}`, and the program that the proofs see, `⌊t⌋_{S^{01ᵐ}}`.
The target language has variables, the constants with their qualities and their grades,
`f.{s̄; p̄}`, a value `↯` that stands for what was erased, the constructors and the recursors of the
data types, and the observations and the corecursors of the codata types, whose fields, terms,
arguments and states are positions, erased by their grades.
It keeps only what its evaluation reads: a constructor and an observation keep the case of their
constructor and of their destructor in its block, which chooses a branch, since the names are only
distinct in their type.
A branch of a recursor keeps the field of each of its recursive results, with the shape of the
corecursor that a nested field gives, or none when the result is erased, and a branch of a
corecursor the number of the entries of the state it resumes, when its destructor is recursive.

The translation is defined on the terms in a scope of variables only, which the hypothesis
`Γ.FirstOrder` states: the programs are closed, and the branches of a recursor or of a corecursor
bind variables, while a second-order variable only appears in the contexts in which the declarations
are checked.
A variable thus has no arguments, and the target language has no second-order variables: the clause
of a second-order variable discharges it by `Γ.FirstOrder`, so that the clauses are those of the
RFC.
The new variables of a branch extend the scope, whose length the target language counts, so that the
erasure of a branch casts its number of variables by `Scope.length_extend_extend`.
The variables of the parameters that vary of a branch, which only its erased parts use, have no
variables in the target language: the erasure of a branch drops them by `TargetRen.drop`.

ADE extract the terms of their type theory, in which the definitions are names, and replace each
erased part by [`↯`][ADE] or by a term that does not terminate, as its strictness requires.
They erase the grade [`𝟘`][ADE] only, in the mode [`𝟙ᵐ`][ADE], while the erasure here is stated for
every set of grades.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading Sic.Math

/-- The scope `Γ` declares variables only, and no second-order variable. -/
def Scope.FirstOrder (Γ : Scope) : Prop := ∀ e ∈ Γ, e = .var

theorem Var.mem {Γ : Scope} {e : Scope.Entry} : Var Γ e → e ∈ Γ
  | .zero => List.mem_cons_self
  | .succ x => List.mem_cons_of_mem _ x.mem

/-- `ϰ`: the resumption of a branch of a corecursor of the target language.
RFC: `\mathsf{syntax}_\varkappa` -/
inductive Resumption where
  /-- `⊥`: the destructor of the branch is not recursive. -/
  | none
  /-- `n`: the branch resumes a state of `n` entries, which it unpacks from the new state that its
  position packs. -/
  | unpack (n : Nat)
  /-- `↯ₙ`: the branch resumes a state of `n` entries that the erasure erases, the corecursor having
  a grade in the erased set, so that its new state is not read. -/
  | erased (n : Nat)

/-- `ϰ₁ ⊑ ϰ₂`: a resumption is less defined than another, itself or, for an erased state, the
resumption that unpacks a state of as many entries. -/
def Resumption.LessDefined (ϰ₁ ϰ₂ : Resumption) : Prop :=
  ϰ₁ = ϰ₂ ∨ ∃ n, ϰ₁ = .erased n ∧ ϰ₂ = .unpack n

/-- The resumption of a branch whose destructor resumes, when it is recursive, a state of `n`
entries, erased when `e` holds. -/
def Resumption.ofArity (e : Bool) : Option Nat → Resumption
  | .none => .none
  | .some n => if e then .erased n else .unpack n

theorem Resumption.headD_lessDefined {ks₁ ks₂ : List Resumption}
    (hk : ∀ i, Resumption.LessDefined (ks₂.getD i .none) (ks₁.getD i .none)) :
    Resumption.LessDefined (ks₂.headD .none) (ks₁.headD .none) := by
  have h := hk 0
  cases ks₁ <;> cases ks₂ <;> exact h

theorem Resumption.tail_lessDefined {ks₁ ks₂ : List Resumption}
    (hk : ∀ i, Resumption.LessDefined (ks₂.getD i .none) (ks₁.getD i .none)) :
    ∀ i, Resumption.LessDefined (ks₂.tail.getD i .none) (ks₁.tail.getD i .none) := fun i => by
  have h := hk (i + 1)
  cases ks₁ <;> cases ks₂ <;> exact h

theorem Resumption.ofArity_lessDefined {e₁ e₂ : Bool} (h : e₁ = true → e₂ = true) :
    (o : Option Nat) → Resumption.LessDefined (Resumption.ofArity e₂ o) (Resumption.ofArity e₁ o)
  | .none => .inl rfl
  | .some n => by
    cases e₂ <;> cases e₁
    · exact .inl rfl
    · exact absurd (h rfl) (by decide)
    · exact .inr ⟨n, rfl, rfl⟩
    · exact .inl rfl

theorem Resumption.map_ofArity_lessDefined {α : Type} {e₁ e₂ : Bool} (h : e₁ = true → e₂ = true)
    (f : α → Option Nat) : (os : List α) → ∀ i, Resumption.LessDefined
      ((os.map fun o => Resumption.ofArity e₂ (f o)).getD i .none)
      ((os.map fun o => Resumption.ofArity e₁ (f o)).getD i .none)
  | [], _ => .inl rfl
  | o :: _, 0 => Resumption.ofArity_lessDefined h (f o)
  | _ :: os, i + 1 => Resumption.map_ofArity_lessDefined h f os i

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

/-- The variable `x` occurs in the term of the target language.

ADE: [`HasX`][ADE], in `Graded/Erasure/Target.agda`. -/
inductive Target.Occurs : {n : Nat} → Fin n → Target n → Prop where
  /-- The variable `x` itself.
  RFC: `\mathsf{occurs}_M.x` -/
  | var {n : Nat} {x : Fin n} : Target.Occurs x (.var x)
  /-- In a field of a constructor.
  RFC: `\mathsf{occurs}_M.c` -/
  | ctor {n : Nat} {x : Fin n} {i : Nat} {Ms : Targets n} (h : Targets.Occurs x Ms) :
      Target.Occurs x (.ctor i Ms)
  /-- In the term of a recursor.
  RFC: `\mathsf{occurs}_M.\mathsf{rec}` -/
  | recursor {n : Nat} {x : Fin n} {ρ ϱ : Multiplicity} {M : Target n} {Ns : TargetBranches n}
      (h : Target.Occurs x M) : Target.Occurs x (.recursor ρ ϱ M Ns)
  /-- In a branch of a recursor.
  RFC: `\mathsf{occurs}_M.\mathsf{with}` -/
  | branch {n : Nat} {x : Fin n} {ρ ϱ : Multiplicity} {M : Target n} {Ns : TargetBranches n}
      (h : TargetBranches.Occurs x Ns) : Target.Occurs x (.recursor ρ ϱ M Ns)
  /-- In the term of an observation.
  RFC: `\mathsf{occurs}_M.\mathsf{obs}` -/
  | obs {n : Nat} {x : Fin n} {M : Target n} {i c : Nat} {ψ : ResultOwnership Multiplicity c}
      {ς : Multiplicity} {Ms : Targets n} (h : Target.Occurs x M) :
      Target.Occurs x (.obs M i ψ ς Ms)
  /-- In an argument of an observation.
  RFC: `\mathsf{occurs}_M.\mathsf{args}` -/
  | arg {n : Nat} {x : Fin n} {M : Target n} {i c : Nat} {ψ : ResultOwnership Multiplicity c}
      {ς : Multiplicity} {Ms : Targets n} (h : Targets.Occurs x Ms) :
      Target.Occurs x (.obs M i ψ ς Ms)
  /-- In the state of a corecursor.
  RFC: `\mathsf{occurs}_M.\mathsf{from}` -/
  | corec {n : Nat} {x : Fin n} {Ms : Targets n} {Ns : TargetCorecBranches n}
      (h : Targets.Occurs x Ms) : Target.Occurs x (.corec Ms Ns)
  /-- In a branch of a corecursor.
  RFC: `\mathsf{occurs}_M.\mathsf{with}_{\bar P}` -/
  | cobranch {n : Nat} {x : Fin n} {Ms : Targets n} {Ns : TargetCorecBranches n}
      (h : TargetCorecBranches.Occurs x Ns) : Target.Occurs x (.corec Ms Ns)

/-- The variable `x` occurs in one of the terms. -/
inductive Targets.Occurs : {n : Nat} → Fin n → Targets n → Prop where
  /-- In the first term.
  RFC: `\mathsf{occurs}_{\bar M}.M` -/
  | head {n : Nat} {x : Fin n} {π ϱ : Multiplicity} {M : Target n} {Ms : Targets n}
      (h : Target.Occurs x M) : Targets.Occurs x (.cons π ϱ M Ms)
  /-- In the others.
  RFC: `\mathsf{occurs}_{\bar M}.\bar M` -/
  | tail {n : Nat} {x : Fin n} {π ϱ : Multiplicity} {M : Target n} {Ms : Targets n}
      (h : Targets.Occurs x Ms) : Targets.Occurs x (.cons π ϱ M Ms)

/-- The variable `x` occurs in one of the branches, under their new variables, which shift it. -/
inductive TargetBranches.Occurs : {n : Nat} → Fin n → TargetBranches n → Prop where
  /-- In the first branch.
  RFC: `\mathsf{occurs}_{\bar N}.N` -/
  | head {n : Nat} {x : Fin n} {a b : Nat} {πs κs : Fin a → Multiplicity}
      {πs' : Fin b → Multiplicity} {ks : Fin b → RecursiveResult} {N : Target (n + (a + b))}
      {Ns : TargetBranches n} (h : Target.Occurs (x.addNat (a + b)) N) :
      TargetBranches.Occurs x (.cons a b πs κs πs' ks N Ns)
  /-- In the others.
  RFC: `\mathsf{occurs}_{\bar N}.\bar N` -/
  | tail {n : Nat} {x : Fin n} {a b : Nat} {πs κs : Fin a → Multiplicity}
      {πs' : Fin b → Multiplicity} {ks : Fin b → RecursiveResult} {N : Target (n + (a + b))}
      {Ns : TargetBranches n} (h : TargetBranches.Occurs x Ns) :
      TargetBranches.Occurs x (.cons a b πs κs πs' ks N Ns)

/-- The variable `x` occurs in one of the branches of a corecursor, under their new variables, which
shift it. -/
inductive TargetCorecBranches.Occurs : {n : Nat} → Fin n → TargetCorecBranches n → Prop where
  /-- In the first branch.
  RFC: `\mathsf{occurs}_{\bar P}.P` -/
  | head {n : Nat} {x : Fin n} {o : Resumption} {b c : Nat} {πs ϱs : Fin b → Multiplicity}
      {πs' ϱs' : Fin c → Multiplicity} {ψ : ResultOwnership Multiplicity c} {ς : Multiplicity}
      {N : Target (n + (b + c))} {Ns : TargetCorecBranches n}
      (h : Target.Occurs (x.addNat (b + c)) N) :
      TargetCorecBranches.Occurs x (.cons o b c πs ϱs πs' ϱs' ψ ς N Ns)
  /-- In the others.
  RFC: `\mathsf{occurs}_{\bar P}.\bar P` -/
  | tail {n : Nat} {x : Fin n} {o : Resumption} {b c : Nat} {πs ϱs : Fin b → Multiplicity}
      {πs' ϱs' : Fin c → Multiplicity} {ψ : ResultOwnership Multiplicity c} {ς : Multiplicity}
      {N : Target (n + (b + c))} {Ns : TargetCorecBranches n}
      (h : TargetCorecBranches.Occurs x Ns) :
      TargetCorecBranches.Occurs x (.cons o b c πs ϱs πs' ϱs' ψ ς N Ns)

end

mutual

/-- The term of the target language is data. -/
inductive Target.IsData : {n : Nat} → Target n → Prop where
  /-- `↯` is data.
  RFC: `\mathsf{data}_M.\text{↯}` -/
  | erased {n : Nat} : Target.IsData (n := n) .erased
  /-- A constructor whose fields are data is data.
  RFC: `\mathsf{data}_M.c` -/
  | ctor {n : Nat} {i : Nat} {Ms : Targets n} (h : Targets.IsData Ms) :
      Target.IsData (.ctor i Ms)

/-- The terms are data, one by one. -/
inductive Targets.IsData : {n : Nat} → Targets n → Prop where
  /-- `()`.
  RFC: `\mathsf{data}_{\bar M}.\varepsilon` -/
  | nil {n : Nat} : Targets.IsData (n := n) .nil
  /-- `(M, M̄)`.
  RFC: `\mathsf{data}_{\bar M}.{,}` -/
  | cons {n : Nat} {π ϱ : Multiplicity} {M : Target n} {Ms : Targets n}
      (h : Target.IsData M) (hs : Targets.IsData Ms) : Targets.IsData (.cons π ϱ M Ms)

end

mutual

/-- `M ⊑ N`: the term `M` of the target language is `N` with some subterms replaced by `↯`. -/
inductive Target.LessDefined : {n : Nat} → Target n → Target n → Prop where
  /-- `↯` is less defined than every term.
  RFC: `{\sqsubseteq}.\text{↯}` -/
  | erased {n : Nat} {N : Target n} : Target.LessDefined .erased N
  /-- A variable is less defined than itself.
  RFC: `{\sqsubseteq}.x` -/
  | var {n : Nat} {x : Fin n} : Target.LessDefined (.var x) (.var x)
  /-- A constant is less defined than itself.
  RFC: `{\sqsubseteq}.f` -/
  | const {n : Nat} {f : Name} {qs : List Quality} {ps : List Grade} :
      Target.LessDefined (n := n) (.const f qs ps) (.const f qs ps)
  /-- A constructor is less defined than the same constructor of more defined fields.
  RFC: `{\sqsubseteq}.c` -/
  | ctor {n : Nat} {i : Nat} {Ms Ns : Targets n} (h : Targets.LessDefined Ms Ns) :
      Target.LessDefined (.ctor i Ms) (.ctor i Ns)
  /-- A recursor is less defined than a recursor of a more defined term and branches.
  RFC: `{\sqsubseteq}.\mathsf{rec}` -/
  | recursor {n : Nat} {ρ ϱ : Multiplicity} {M N : Target n} {Ms Ns : TargetBranches n}
      (h : Target.LessDefined M N) (hs : TargetBranches.LessDefined Ms Ns) :
      Target.LessDefined (.recursor ρ ϱ M Ms) (.recursor ρ ϱ N Ns)
  /-- A recursor on data whose recursion requires `ω`, which states nothing, such as a recursor on
  the term of the skeleton of the type of its term, which holds nothing but what this type gives, is
  less defined than a recursor on any term, of more defined branches, whatever the requirement of
  its recursion.
  RFC: `{\sqsubseteq}.\mathsf{rec}_{\mathsf{data}}` -/
  | data {n : Nat} {ρ ϱ : Multiplicity} {M N : Target n} {Ms Ns : TargetBranches n}
      (h : Target.IsData M) (hs : TargetBranches.LessDefined Ms Ns) :
      Target.LessDefined (.recursor ρ .omega M Ms) (.recursor ρ ϱ N Ns)
  /-- An observation is less defined than the same observation of a more defined term and arguments.
  RFC: `{\sqsubseteq}.d` -/
  | obs {n : Nat} {M N : Target n} {i c : Nat} {ψ : ResultOwnership Multiplicity c}
      {ς : Multiplicity} {Ms Ns : Targets n} (h : Target.LessDefined M N)
      (hs : Targets.LessDefined Ms Ns) :
      Target.LessDefined (.obs M i ψ ς Ms) (.obs N i ψ ς Ns)
  /-- A corecursor is less defined than a corecursor of a more defined state and branches.
  RFC: `{\sqsubseteq}.\mathsf{corec}` -/
  | corec {n : Nat} {Ms Ns : Targets n} {Ms' Ns' : TargetCorecBranches n}
      (h : Targets.LessDefined Ms Ns) (hs : TargetCorecBranches.LessDefined Ms' Ns') :
      Target.LessDefined (.corec Ms Ms') (.corec Ns Ns')

/-- The terms are less defined, one by one. -/
inductive Targets.LessDefined : {n : Nat} → Targets n → Targets n → Prop where
  /-- `()`.
  RFC: `{\sqsubseteq}_{\bar M}.\varepsilon` -/
  | nil {n : Nat} : Targets.LessDefined (n := n) .nil .nil
  /-- `(M ▶ π ◀ ϱ, M̄) ⊑ (N ▶ π ◀ ϱ, N̄)`.
  RFC: `{\sqsubseteq}_{\bar M}.{,}` -/
  | cons {n : Nat} {π ϱ : Multiplicity} {M N : Target n} {Ms Ns : Targets n}
      (h : Target.LessDefined M N) (hs : Targets.LessDefined Ms Ns) :
      Targets.LessDefined (.cons π ϱ M Ms) (.cons π ϱ N Ns)

/-- The branches are less defined, one by one. -/
inductive TargetBranches.LessDefined : {n : Nat} → TargetBranches n → TargetBranches n → Prop where
  /-- `()`.
  RFC: `{\sqsubseteq}_{\bar N}.\varepsilon` -/
  | nil {n : Nat} : TargetBranches.LessDefined (n := n) .nil .nil
  /-- `((x̄ ▶ π̄ ◀ χ̄; ȳ ▶ π̄' ← w̄₁). M, M̄) ⊑ ((x̄ ▶ π̄ ◀ χ̄; ȳ ▶ π̄' ← w̄₂). N, N̄)`, where each
  recursive result of `w̄₁` is not computed or has the field it has in `w̄₂`.
  RFC: `{\sqsubseteq}_{\bar N}.{,}` -/
  | cons {n a b : Nat} {πs κs : Fin a → Multiplicity} {πs' : Fin b → Multiplicity}
      {ks₁ ks₂ : Fin b → RecursiveResult} {M N : Target (n + (a + b))}
      {Ms Ns : TargetBranches n} (hk : ∀ j : Fin b, ks₁ j = .erased ∨ ks₁ j = ks₂ j)
      (h : Target.LessDefined M N) (hs : TargetBranches.LessDefined Ms Ns) :
      TargetBranches.LessDefined (.cons a b πs κs πs' ks₁ M Ms) (.cons a b πs κs πs' ks₂ N Ns)

/-- The branches of a corecursor are less defined, one by one. -/
inductive TargetCorecBranches.LessDefined :
    {n : Nat} → TargetCorecBranches n → TargetCorecBranches n → Prop where
  /-- `()`.
  RFC: `{\sqsubseteq}_{\bar P}.\varepsilon` -/
  | nil {n : Nat} : TargetCorecBranches.LessDefined (n := n) .nil .nil
  /-- `((ȳ ▶ π̄ ◀ ϱ̄; z̄ ▶ π̄' ◀ ϱ̄' ↻ ϰ₁ ◀ ψ). P₁, P̄₁) ⊑
  ((ȳ ▶ π̄ ◀ ϱ̄; z̄ ▶ π̄' ◀ ϱ̄' ↻ ϰ₂ ◀ ψ). P₂, P̄₂)`.
  RFC: `{\sqsubseteq}_{\bar P}.{,}` -/
  | cons {n : Nat} {o₁ o₂ : Resumption} {b c : Nat} {πs ϱs : Fin b → Multiplicity}
      {πs' ϱs' : Fin c → Multiplicity} {ψ : ResultOwnership Multiplicity c} {ς : Multiplicity}
      {M N : Target (n + (b + c))} {Ms Ns : TargetCorecBranches n}
      (ho : Resumption.LessDefined o₁ o₂) (h : Target.LessDefined M N)
      (hs : TargetCorecBranches.LessDefined Ms Ns) :
      TargetCorecBranches.LessDefined (.cons o₁ b c πs ϱs πs' ϱs' ψ ς M Ms)
        (.cons o₂ b c πs ϱs πs' ϱs' ψ ς N Ns)

end

@[inherit_doc] infix:50 " ⊑ " => Target.LessDefined

theorem Scope.FirstOrder.extend {Γ : Scope} (hΓ : Γ.FirstOrder) :
    (a : Nat) → (Γ.extend a).FirstOrder
  | 0 => hΓ
  | a + 1 => Scope.FirstOrder.extend (Γ := .var :: Γ)
      (fun e he => by
        rcases List.mem_cons.mp he with rfl | he
        · rfl
        · exact hΓ e he) a

/-! ## Renamings

A renaming of the target language gives each variable of a term a variable, or drops it. -/

/-- A renaming of the `m` variables of a term of the target language into `n` variables, which
gives a variable none when it drops it, the renamed term having `↯` in its place.

ADE: [`Wk`][ADE], in `Definition/Untyped/NotParametrised.agda`. -/
abbrev TargetRen (n m : Nat) : Type := Fin m → Option (Fin n)

/-- The renaming `α` under `k` new variables, which keep their indices, below those that `α`
renames.

ADE: [`lift`][ADE], in `Definition/Untyped/NotParametrised.agda`. -/
def TargetRen.lift {n m : Nat} (α : TargetRen n m) (k : Nat) : TargetRen (n + k) (m + k) :=
  fun i =>
    if h : (i : Nat) < k then some ⟨i, by omega⟩
    else
      have hi := i.isLt
      (α ⟨i - k, by omega⟩).map fun (y : Fin n) => ⟨y + k, by have := y.isLt; omega⟩

/-- The renaming of the `n` variables of a term placed under `k` new variables, which shifts their
indices above them.
Its counterpart in ADE, [`step id`][ADE], is for one variable.

ADE: [`step`][ADE], in `Definition/Untyped/NotParametrised.agda`. -/
def TargetRen.shift (n k : Nat) : TargetRen (n + k) n :=
  fun x => some (x.addNat k)

/-- The renaming of a term over the scope `Γ` extended by `v` new variables that drops them, the
variables of `Γ` keeping their indices: the erasure of the branches drops the variables of the
parameters that vary, which only the erased parts of a branch use. -/
def TargetRen.drop (Γ : Scope) (v : Nat) : TargetRen Γ.length (Γ.extend v).length :=
  fun i =>
    if h : (i : Nat) < v then none
    else some ⟨i - v, by have := i.isLt; have := Scope.length_extend Γ v; omega⟩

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

/-- The number of the entries of the state at the position `j` of the states of a corecursor. -/
def States.arity {k : Nat} {Γ : Scope} (Ss : States k Γ) (j : Nat) : Option Nat :=
  (Ss.get j).map fun S => S.2.1.length

/-- The terms `(M₁ ▶ π₁ ◀ ω, …, Mₖ ▶ πₖ ◀ ω)` of a list of terms and of their multiplicities, the
first one first, each at the requirement `ω`, which states nothing. -/
def Targets.ofList {n : Nat} : List (Multiplicity × Target n) → Targets n
  | [] => .nil
  | (π, M) :: Ms => .cons π .omega M (Targets.ofList Ms)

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

theorem Skeleton.targets_eq_ofList {n : Nat} :
    (ks : List Skeleton) →
      (Skeleton.targets ks : Targets n) = Targets.ofList (ks.map fun k => (.zero, k.target))
  | [] => rfl
  | k :: ks => by
    simp only [Skeleton.targets, List.map_cons, Targets.ofList, Skeleton.targets_eq_ofList ks]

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
def _root_.Sic.Grading.Grade.fieldMultiplicity (r : Grade) :
    Option Grade → Option (RecursiveResult × Grade) → Multiplicity
  | some q, some (.field _, e) => (r * q).run - (e * r).run
  | some q, some (.nested _ σ, e) => (r * q).run - e.run * (σ.factor * r.run)
  | some q, some (.erased, _) | some q, none => (r * q).run
  | none, _ => .omega

/-- `χ_b`: the coefficient at run time of the ownership of the variable of a field of the parameter
`p` in a branch of a recursor of grade `r`, which multiplies the ownership of the term of the
recursor.
A field without parameter, in a term that no declaration types, has `ω`, which states nothing.
RFC: `\mathsf{erase}_{\bar u}.\chi` -/
def _root_.Sic.Grading.Grade.fieldCoefficient (r : Grade) : Option Parameter → Multiplicity
  | some p => (p.requirement * (r * p.usage)).run
  | none => .omega

/-- The ownership `ψ` of the result of a destructor read for `c` arguments. -/
def ResultOwnership.toArity {α : Type} {n : Nat} (ψ : ResultOwnership α n) (c : Nat) :
    ResultOwnership α c :=
  ⟨ψ.constant, fun j => if h : (j : Nat) < n then ψ.coefficient ⟨j, h⟩ else none⟩

/-- The parameters of no argument, the ownership of a result that has no constant and no factor, and
the requirement `ωω` on the value observed, which states nothing, which a destructor that the
signature does not give has. -/
def ResultOwnership.noArguments :
    Σ ps : List Parameter, ResultOwnership Grade ps.length × Grade :=
  ⟨[], ⟨none, fun _ => none⟩, .unrestrictedUnrestricted⟩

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
    | some i => .ctor i (ts.erase sig S hΓ ((sig.fieldParams D c qs ps).getD []))
    | none => .erased
  | .recursor r ς χ D qs _ ps _ t κ _ us =>
    .recursor r.run
      (if r ∈ S then .omega else (sig.recursionRequirement D qs ps ⟨κ.quality, r, ς⟩ χ).run)
      (if r ∈ S then (sig.skeleton D qs ps).target else t.erase sig S hΓ)
      (us.erase sig S hΓ r (sig.recursiveResults D qs ps ⟨κ.quality, r, ς⟩ χ)
        ((sig.caseFieldParams D qs ps).getD []))
  | .obs D qs _ ps _ t d bs =>
    match sig.destructorCase D d with
    | some i =>
      .obs (t.erase sig S hΓ) i
        (((sig.argumentParams D d qs ps).getD ResultOwnership.noArguments).2.1.map Grade.run)
        ((sig.argumentParams D d qs ps).getD ResultOwnership.noArguments).2.2.run
        (bs.erase sig S hΓ ((sig.argumentParams D d qs ps).getD ResultOwnership.noArguments).1)
    | none => .erased
  | .corec r D qs _ ps _ ss Ss vs =>
    .corec (ss.erase sig S hΓ (((sig.position D).bind Ss.get).elim []
      fun ⟨_, ps, _⟩ => ps.map fun p => ⟨r * p.usage, p.requirement⟩))
      (vs.erase sig S hΓ ((sig.destructorGrades D qs ps).getD [])
        (((sig.resumedTypes D qs ps).getD []).map
          fun h => Resumption.ofArity (decide (r ∈ S)) (h.bind Ss.arity))
        (((sig.destructorArguments D qs ps).getD []).map fun ⟨j, as⟩ =>
          ((Ss.get j).elim [] fun ⟨_, ps, _⟩ => ps.map fun p => ⟨r * p.usage, p.requirement⟩,
            as)))
  | .equality .. | .refl .. | .propExt .. | .coind .. => .erased
  | .transp _ _ _ _ _ _ u => u.erase sig S hΓ

/-- `⌊t̄⌋_{S, p̄}`: the erasure of the fields of a constructor, of the arguments of an observation
or of the state of a corecursor, each at its parameter in `ps`.
A term without parameter is erased, and stored at the multiplicity and the requirement `ω`, which
state nothing.
RFC: `\mathsf{erase}_{\bar t}` -/
def Terms.erase (sig : Signature) (S : Set Grade) [DecidablePred (· ∈ S)] {k : Nat} {Γ : Scope}
    (hΓ : Γ.FirstOrder) : Terms k Γ → List Parameter → Targets Γ.length
  | .nil, _ => .nil
  | .cons _ ts, [] => .cons .omega .omega .erased (ts.erase sig S hΓ [])
  | .cons t ts, p :: ps =>
    .cons p.usage.run p.requirement.run (if p.usage ∈ S then .erased else t.erase sig S hΓ)
      (ts.erase sig S hΓ ps)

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
      (fun l => r.fieldMultiplicity (((fs.headD [])[(l : Nat)]?).map (·.usage))
        (((ws.headD []).zip gs.toList).find? fun x => x.1.fieldPosition == some (l : Nat)))
      (fun l => r.fieldCoefficient (fs.headD [])[(l : Nat)]?)
      (fun j => gs[j].run)
      (fun j => if gs[j] ∈ S then .erased else ((ws.headD [])[(j : Nat)]?).getD .erased)
      ((Scope.length_extend_extend (Γ.extend v) a b ▸
        u.erase sig S (((hΓ.extend v).extend a).extend b)).rename
          ((TargetRen.drop Γ v).lift (a + b)))
      (us.erase sig S hΓ r ws.tail fs.tail)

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
        v.erase sig S (((hΓ.extend nv).extend b).extend c)).rename
          ((TargetRen.drop Γ nv).lift (b + c)))
      (vs.erase sig S hΓ ps ks.tail pss.tail)
  | .cons _ b c _ vs, [], ks, pss => .cons (ks.headD .none) b c (fun _ => .omega)
      (fun _ => .omega) (fun _ => .omega) (fun _ => .omega) ⟨none, fun _ => none⟩ .omega .erased
      (vs.erase sig S hΓ [] ks.tail pss.tail)

end

/-! ## Data

A renaming keeps data. -/

mutual

theorem Target.IsData.rename {n m : Nat} (α : TargetRen n m) :
    {M : Target m} → M.IsData → (M.rename α).IsData
  | _, .erased => .erased
  | _, .ctor h => .ctor (h.rename α)

theorem Targets.IsData.rename {n m : Nat} (α : TargetRen n m) :
    {Ms : Targets m} → Ms.IsData → (Ms.rename α).IsData
  | _, .nil => .nil
  | _, .cons h hs => .cons (h.rename α) (hs.rename α)

end

/-! ## Definedness

A renaming keeps the order of definedness, a dropped variable becoming `↯` on both sides. -/

mutual

theorem Target.LessDefined.rename {n m : Nat} (α : TargetRen n m) :
    {M N : Target m} → M ⊑ N → M.rename α ⊑ N.rename α
  | _, _, .erased => .erased
  | _, _, .var (x := x) => by
    simp only [Target.rename]
    cases α x with
    | none => exact .erased
    | some _ => exact .var
  | _, _, .const => .const
  | _, _, .ctor h => .ctor (Targets.LessDefined.rename α h)
  | _, _, .recursor h hs =>
    .recursor (Target.LessDefined.rename α h) (TargetBranches.LessDefined.rename α hs)
  | _, _, .data h hs => .data (h.rename α) (TargetBranches.LessDefined.rename α hs)
  | _, _, .obs h hs => .obs (Target.LessDefined.rename α h) (Targets.LessDefined.rename α hs)
  | _, _, .corec h hs =>
    .corec (Targets.LessDefined.rename α h) (TargetCorecBranches.LessDefined.rename α hs)

theorem Targets.LessDefined.rename {n m : Nat} (α : TargetRen n m) :
    {Ms Ns : Targets m} → Targets.LessDefined Ms Ns →
      Targets.LessDefined (Ms.rename α) (Ns.rename α)
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons (Target.LessDefined.rename α h) (Targets.LessDefined.rename α hs)

theorem TargetBranches.LessDefined.rename {n m : Nat} (α : TargetRen n m) :
    {Ms Ns : TargetBranches m} → TargetBranches.LessDefined Ms Ns →
      TargetBranches.LessDefined (Ms.rename α) (Ns.rename α)
  | _, _, .nil => .nil
  | _, _, .cons hk h hs =>
    .cons hk (Target.LessDefined.rename _ h) (TargetBranches.LessDefined.rename α hs)

theorem TargetCorecBranches.LessDefined.rename {n m : Nat} (α : TargetRen n m) :
    {Ms Ns : TargetCorecBranches m} → TargetCorecBranches.LessDefined Ms Ns →
      TargetCorecBranches.LessDefined (Ms.rename α) (Ns.rename α)
  | _, _, .nil => .nil
  | _, _, .cons ho h hs =>
    .cons ho (Target.LessDefined.rename _ h) (TargetCorecBranches.LessDefined.rename α hs)

end

/-! ## Occurrences

A variable occurs in a renamed term only as the image of a variable that occurs in the term. -/

theorem TargetRen.lift_eq_some_addNat {n m : Nat} {α : TargetRen n m} {k : Nat} {x' : Fin (m + k)}
    {y : Fin n} (h : α.lift k x' = some (y.addNat k)) :
    ∃ x : Fin m, α x = some y ∧ x' = x.addNat k := by
  unfold TargetRen.lift at h
  split at h
  · have he := congrArg Fin.val (Option.some.inj h)
    simp only [Fin.val_addNat] at he
    omega
  · obtain ⟨y', hy', he⟩ := Option.map_eq_some_iff.mp h
    have he' := congrArg Fin.val he
    simp only [Fin.val_addNat] at he'
    have hy : y' = y := Fin.ext (by omega)
    subst hy
    exact ⟨_, hy', Fin.ext (by simp only [Fin.val_addNat]; omega)⟩

theorem TargetRen.drop_eq_some {Γ : Scope} {v : Nat} {x : Fin (Γ.extend v).length}
    {y : Fin Γ.length} (h : TargetRen.drop Γ v x = some y) : (x : Nat) = y + v := by
  unfold TargetRen.drop at h
  split at h
  · exact nomatch h
  · have he := congrArg Fin.val (Option.some.inj h)
    simp only at he
    omega

mutual

theorem Target.occurs_rename {n m : Nat} (α : TargetRen n m) {y : Fin n} :
    {M : Target m} → (M.rename α).Occurs y → ∃ x, α x = some y ∧ M.Occurs x
  | .var x, h => by
    simp only [Target.rename] at h
    split at h
    · rename_i y' hy
      cases h
      exact ⟨x, hy, .var⟩
    · exact nomatch h
  | .const .., h => nomatch h
  | .erased, h => nomatch h
  | .ctor _ _, h => by
    rw [Target.rename] at h
    cases h with
    | ctor h =>
      obtain ⟨x, hx, ho⟩ := Targets.occurs_rename α h
      exact ⟨x, hx, .ctor ho⟩
  | .recursor _ _ _ _, h => by
    rw [Target.rename] at h
    cases h with
    | recursor h =>
      obtain ⟨x, hx, ho⟩ := Target.occurs_rename α h
      exact ⟨x, hx, .recursor ho⟩
    | branch h =>
      obtain ⟨x, hx, ho⟩ := TargetBranches.occurs_rename α h
      exact ⟨x, hx, .branch ho⟩
  | .obs _ _ _ _ _, h => by
    rw [Target.rename] at h
    cases h with
    | obs h =>
      obtain ⟨x, hx, ho⟩ := Target.occurs_rename α h
      exact ⟨x, hx, .obs ho⟩
    | arg h =>
      obtain ⟨x, hx, ho⟩ := Targets.occurs_rename α h
      exact ⟨x, hx, .arg ho⟩
  | .corec _ _, h => by
    rw [Target.rename] at h
    cases h with
    | corec h =>
      obtain ⟨x, hx, ho⟩ := Targets.occurs_rename α h
      exact ⟨x, hx, .corec ho⟩
    | cobranch h =>
      obtain ⟨x, hx, ho⟩ := TargetCorecBranches.occurs_rename α h
      exact ⟨x, hx, .cobranch ho⟩

theorem Targets.occurs_rename {n m : Nat} (α : TargetRen n m) {y : Fin n} :
    {Ms : Targets m} → (Ms.rename α).Occurs y → ∃ x, α x = some y ∧ Ms.Occurs x
  | .nil, h => nomatch h
  | .cons _ _ _ _, h => by
    rw [Targets.rename] at h
    cases h with
    | head h =>
      obtain ⟨x, hx, ho⟩ := Target.occurs_rename α h
      exact ⟨x, hx, .head ho⟩
    | tail h =>
      obtain ⟨x, hx, ho⟩ := Targets.occurs_rename α h
      exact ⟨x, hx, .tail ho⟩

theorem TargetBranches.occurs_rename {n m : Nat} (α : TargetRen n m) {y : Fin n} :
    {Ns : TargetBranches m} → (Ns.rename α).Occurs y → ∃ x, α x = some y ∧ Ns.Occurs x
  | .nil, h => nomatch h
  | .cons _ _ _ _ _ _ _ _, h => by
    rw [TargetBranches.rename] at h
    cases h with
    | head h =>
      obtain ⟨x', hx', ho⟩ := Target.occurs_rename _ h
      obtain ⟨x, hx, rfl⟩ := TargetRen.lift_eq_some_addNat hx'
      exact ⟨x, hx, .head ho⟩
    | tail h =>
      obtain ⟨x, hx, ho⟩ := TargetBranches.occurs_rename α h
      exact ⟨x, hx, .tail ho⟩

theorem TargetCorecBranches.occurs_rename {n m : Nat} (α : TargetRen n m) {y : Fin n} :
    {Ps : TargetCorecBranches m} → (Ps.rename α).Occurs y → ∃ x, α x = some y ∧ Ps.Occurs x
  | .nil, h => nomatch h
  | .cons _ _ _ _ _ _ _ _ _ _ _, h => by
    rw [TargetCorecBranches.rename] at h
    cases h with
    | head h =>
      obtain ⟨x', hx', ho⟩ := Target.occurs_rename _ h
      obtain ⟨x, hx, rfl⟩ := TargetRen.lift_eq_some_addNat hx'
      exact ⟨x, hx, .head ho⟩
    | tail h =>
      obtain ⟨x, hx, ho⟩ := TargetCorecBranches.occurs_rename α h
      exact ⟨x, hx, .tail ho⟩

end

/-! ## Casts

A cast of the number of variables keeps the order of definedness of the target language. -/

theorem Target.LessDefined.cast {n n' : Nat} (h : n = n') {M N : Target n} (hMN : M ⊑ N) :
    (h ▸ M : Target n') ⊑ h ▸ N := by
  subst h
  exact hMN

/-! ## Multiplicities and Requirements

The positions that the erasure builds from a list or from the arguments of a term have the
multiplicities and the requirements at run time that their source gives them. -/

theorem Targets.multiplicities_ofList {n : Nat} :
    (Ms : List (Multiplicity × Target n)) → (Targets.ofList Ms).multiplicities = Ms.map (·.1)
  | [] => rfl
  | _ :: Ms => congrArg (_ :: ·) (Targets.multiplicities_ofList Ms)

theorem Targets.requirements_ofList {n : Nat} :
    (Ms : List (Multiplicity × Target n)) →
      (Targets.ofList Ms).requirements = Ms.map fun _ => .omega
  | [] => rfl
  | _ :: Ms => congrArg (_ :: ·) (Targets.requirements_ofList Ms)

theorem Args.multiplicities_erase (sig : Signature) (S : Set Grade) [DecidablePred (· ∈ S)]
    {k : Nat} {Γ : Scope} (hΓ : Γ.FirstOrder) :
    {ps : List Parameter} → (ts : Args k Γ ps) →
      (ts.terms.erase sig S hΓ ps).multiplicities = ps.map (·.usage.run)
  | [], .nil => rfl
  | _ :: _, .cons _ ts => congrArg (_ :: ·) (Args.multiplicities_erase sig S hΓ ts)

theorem Args.requirements_erase (sig : Signature) (S : Set Grade) [DecidablePred (· ∈ S)]
    {k : Nat} {Γ : Scope} (hΓ : Γ.FirstOrder) :
    {ps : List Parameter} → (ts : Args k Γ ps) →
      (ts.terms.erase sig S hΓ ps).requirements = ps.map (·.requirement.run)
  | [], .nil => rfl
  | _ :: _, .cons _ ts => congrArg (_ :: ·) (Args.requirements_erase sig S hΓ ts)

theorem Args.multiplicities_erase_map (sig : Signature) (S : Set Grade) [DecidablePred (· ∈ S)]
    {k : Nat} {Γ : Scope} (hΓ : Γ.FirstOrder) (f : Grade → Grade) :
    {ps : List Parameter} → (ts : Args k Γ ps) →
      (ts.terms.erase sig S hΓ (ps.map fun p => ⟨f p.usage, p.requirement⟩)).multiplicities =
        ps.map fun p => (f p.usage).run
  | [], .nil => rfl
  | _ :: _, .cons _ ts => congrArg (_ :: ·) (Args.multiplicities_erase_map sig S hΓ f ts)

theorem Args.requirements_erase_map (sig : Signature) (S : Set Grade) [DecidablePred (· ∈ S)]
    {k : Nat} {Γ : Scope} (hΓ : Γ.FirstOrder) (f : Grade → Grade) :
    {ps : List Parameter} → (ts : Args k Γ ps) →
      (ts.terms.erase sig S hΓ (ps.map fun p => ⟨f p.usage, p.requirement⟩)).requirements =
        ps.map (·.requirement.run)
  | [], .nil => rfl
  | _ :: _, .cons _ ts => congrArg (_ :: ·) (Args.requirements_erase_map sig S hΓ f ts)

/-! ## Arities

An ownership of the results keeps its own arity. -/

theorem ResultOwnership.toArity_self {α : Type} {n : Nat} (ψ : ResultOwnership α n) :
    ψ.toArity n = ψ := by
  cases ψ
  simp only [ResultOwnership.toArity, Fin.is_lt, ↓reduceDIte]

/-! ## Data

The terms of the skeletons are data, and data reads no variable. -/

mutual

theorem Skeleton.target_isData {n : Nat} : (k : Skeleton) → (k.target : Target n).IsData
  | .empty => .erased
  | .ctor _ ks => .ctor (Skeleton.targets_isData ks)

theorem Skeleton.targets_isData {n : Nat} :
    (ks : List Skeleton) → (Skeleton.targets ks : Targets n).IsData
  | [] => .nil
  | k :: ks => .cons k.target_isData (Skeleton.targets_isData ks)

end

mutual

theorem Target.IsData.not_occurs {n : Nat} {x : Fin n} :
    {M : Target n} → M.IsData → ¬M.Occurs x
  | _, .erased, h => nomatch h
  | _, .ctor hs, .ctor h => Targets.IsData.not_occurs hs h

theorem Targets.IsData.not_occurs {n : Nat} {x : Fin n} :
    {Ms : Targets n} → Ms.IsData → ¬Ms.Occurs x
  | _, .nil, h => nomatch h
  | _, .cons h _, .head ho => Target.IsData.not_occurs h ho
  | _, .cons _ hs, .tail ho => Targets.IsData.not_occurs hs ho

end

/-! ## Erasure by More Grades

The erasure by more grades replaces more positions by `↯`, which gives a less defined term of the
target language. -/

mutual

/-- The erasure by a larger set of grades is less defined.
RFC: `\sqsubseteq_S` -/
theorem Term.erase_lessDefined (sig : Signature) {S₁ S₂ : Set Grade} [DecidablePred (· ∈ S₁)]
    [DecidablePred (· ∈ S₂)] (h : S₁ ⊆ S₂) {k : Nat} {Γ : Scope} (hΓ : Γ.FirstOrder) :
    (t : Term k Γ) → t.erase sig S₂ hΓ ⊑ t.erase sig S₁ hΓ
  | .var (e := .var) .. => by simp only [Term.erase]; constructor
  | .var (e := .secondOrder ..) x _ => nomatch hΓ _ x.mem
  | .sort _ | .inst .. | .equality .. | .refl .. | .propExt .. | .coind .. => .erased
  | .const .. => .const
  | .ctor D _ _ _ _ c ts => by
    simp only [Term.erase]
    cases sig.constructorCase D c with
    | some _ => exact .ctor (Terms.erase_lessDefined sig h hΓ ts _)
    | none => exact .erased
  | .recursor r ς χ _ _ _ _ _ t κ _ us => by
    simp only [Term.erase]
    by_cases h₂ : r ∈ S₂
    · simp only [h₂, ↓reduceIte]
      exact .data (sig.skeleton _ _ _).target_isData (Branches.erase_lessDefined sig h hΓ _ us _ _)
    · have h₁ : r ∉ S₁ := fun h₁ => h₂ (h r h₁)
      simp only [h₂, h₁, ↓reduceIte]
      exact .recursor (Term.erase_lessDefined sig h hΓ t)
        (Branches.erase_lessDefined sig h hΓ _ us _ _)
  | .obs D _ _ _ _ t d bs => by
    simp only [Term.erase]
    cases sig.destructorCase D d with
    | some _ =>
      exact .obs (Term.erase_lessDefined sig h hΓ t) (Terms.erase_lessDefined sig h hΓ bs _)
    | none => exact .erased
  | .corec r _ _ _ _ _ ss _ vs => .corec (Terms.erase_lessDefined sig h hΓ ss _)
      (DestructorBranches.erase_lessDefined sig h hΓ vs _ _ _ _
        (Resumption.map_ofArity_lessDefined
          (fun h₁ => decide_eq_true (h r (of_decide_eq_true h₁))) _ _))
  | .transp _ _ _ _ _ _ u => Term.erase_lessDefined sig h hΓ u

theorem Terms.erase_lessDefined (sig : Signature) {S₁ S₂ : Set Grade} [DecidablePred (· ∈ S₁)]
    [DecidablePred (· ∈ S₂)] (h : S₁ ⊆ S₂) {k : Nat} {Γ : Scope} (hΓ : Γ.FirstOrder) :
    (ts : Terms k Γ) → (ps : List Parameter) →
      Targets.LessDefined (ts.erase sig S₂ hΓ ps) (ts.erase sig S₁ hΓ ps)
  | .nil, _ => .nil
  | .cons _ ts, [] => .cons .erased (Terms.erase_lessDefined sig h hΓ ts [])
  | .cons t ts, p :: ps => by
    simp only [Terms.erase]
    refine .cons ?_ (Terms.erase_lessDefined sig h hΓ ts ps)
    by_cases h₂ : p.usage ∈ S₂
    · simp only [h₂, ↓reduceIte]; exact .erased
    · have h₁ : p.usage ∉ S₁ := fun h₁ => h₂ (h _ h₁)
      simp only [h₂, h₁, ↓reduceIte]
      exact Term.erase_lessDefined sig h hΓ t

theorem Branches.erase_lessDefined (sig : Signature) {S₁ S₂ : Set Grade}
    [DecidablePred (· ∈ S₁)] [DecidablePred (· ∈ S₂)] (h : S₁ ⊆ S₂) {k : Nat} {Γ : Scope}
    (hΓ : Γ.FirstOrder) (r : Grade) : (us : Branches k Γ) → (ws : List (List RecursiveResult)) →
      (fs : List (List Parameter)) →
      TargetBranches.LessDefined (us.erase sig S₂ hΓ r ws fs) (us.erase sig S₁ hΓ r ws fs)
  | .nil, _, _ => .nil
  | .cons v a b gs u us, ws, fs => .cons (fun j => by
      by_cases h₂ : gs[j] ∈ S₂
      · exact .inl (by simp only [h₂, ↓reduceIte])
      · have h₁ : gs[j] ∉ S₁ := fun h₁ => h₂ (h _ h₁)
        exact .inr (by simp only [h₁, h₂, ↓reduceIte]))
      (Target.LessDefined.rename _ (Target.LessDefined.cast _
        (Term.erase_lessDefined sig h (((hΓ.extend v).extend a).extend b) u)))
      (Branches.erase_lessDefined sig h hΓ r us ws.tail fs.tail)

theorem DestructorBranches.erase_lessDefined (sig : Signature) {S₁ S₂ : Set Grade}
    [DecidablePred (· ∈ S₁)] [DecidablePred (· ∈ S₂)] (h : S₁ ⊆ S₂) {k : Nat} {Γ : Scope}
    (hΓ : Γ.FirstOrder) : (vs : DestructorBranches k Γ) → (ps : List Grade) →
      (pss : List (List Parameter ×
        Σ ps : List Parameter, ResultOwnership Grade ps.length × Grade)) →
      (ks₁ ks₂ : List Resumption) →
      (∀ i, Resumption.LessDefined (ks₂.getD i .none) (ks₁.getD i .none)) →
      TargetCorecBranches.LessDefined (vs.erase sig S₂ hΓ ps ks₂ pss)
        (vs.erase sig S₁ hΓ ps ks₁ pss)
  | .nil, _, _, _, _, _ => .nil
  | .cons nv b c v vs, p :: ps, pss, ks₁, ks₂, hk => by
    simp only [DestructorBranches.erase]
    refine .cons (Resumption.headD_lessDefined hk) ?_
      (DestructorBranches.erase_lessDefined sig h hΓ vs ps pss.tail ks₁.tail ks₂.tail
        (Resumption.tail_lessDefined hk))
    by_cases h₂ : p ∈ S₂
    · simp only [h₂, ↓reduceIte]; exact .erased
    · have h₁ : p ∉ S₁ := fun h₁ => h₂ (h p h₁)
      simp only [h₂, h₁, ↓reduceIte]
      exact Target.LessDefined.rename _ (Target.LessDefined.cast _
        (Term.erase_lessDefined sig h (((hΓ.extend nv).extend b).extend c) v))
  | .cons _ _ _ _ vs, [], pss, ks₁, ks₂, hk => by
    simp only [DestructorBranches.erase]
    exact .cons (Resumption.headD_lessDefined hk) .erased
      (DestructorBranches.erase_lessDefined sig h hΓ vs _ pss.tail ks₁.tail ks₂.tail
        (Resumption.tail_lessDefined hk))

end

end Sic.Core
