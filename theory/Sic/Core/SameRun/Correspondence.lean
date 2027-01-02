module

public import Sic.Core.SameRun

/-!
# Correspondence of the Terms

This module proves what the comparison of the runs reads of the correspondence of the terms of the
two target languages: it weakens with what it asks of the erased recursors, the renamings keep it,
the branches that correspond correspond at each position, and the results that correspond have the
same field and the same factor.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading Sic.Math

/-! ## Weakening -/

mutual

theorem Shape.Corresponds.mono {P Q : Skeletal.Skeleton → Option Nat → Prop}
    (hPQ : ∀ Z ı, P Z ı → Q Z ı) {Ξ : Skeletal.Shape} {Ξ' : Shape} :
    Shape.Corresponds P Ξ Ξ' → Shape.Corresponds Q Ξ Ξ'
  | .nil => .nil
  | .cons h hs => .cons (h.mono hPQ) (hs.mono hPQ)

theorem Shape.Next.Corresponds.mono {P Q : Skeletal.Skeleton → Option Nat → Prop}
    (hPQ : ∀ Z ı, P Z ı → Q Z ı) {Υ : Skeletal.Shape.Next} {Υ' : Shape.Next} :
    Shape.Next.Corresponds P Υ Υ' → Shape.Next.Corresponds Q Υ Υ'
  | .recursor h => .recursor (hPQ _ _ h)
  | .lifting h => .lifting (h.mono hPQ)
  | .self => .self

end

theorem RecursiveResult.Corresponds.mono {P Q : Skeletal.Skeleton → Option Nat → Prop}
    (hPQ : ∀ Z ı, P Z ı → Q Z ı) {w : Skeletal.RecursiveResult} {w' : RecursiveResult} :
    RecursiveResult.Corresponds P w w' → RecursiveResult.Corresponds Q w w'
  | .erased => .erased
  | .field => .field
  | .nested h => .nested (h.mono hPQ)

/-- `E` implies `F` on every recursor whose term is erased. -/
abbrev ErasedRecursors.Implies (E F : ErasedRecursors) : Prop :=
  ∀ n Ns Ns' Z ı ϱ, E n Ns Ns' Z ı ϱ → F n Ns Ns' Z ı ϱ

mutual

theorem Target.Corresponds.mono {sig : Signature} {E F : ErasedRecursors} (hEF : E.Implies F)
    {n : Nat} {M : Skeletal.Target n} {M' : Target n} :
    Target.Corresponds sig E M M' → Target.Corresponds sig F M M'
  | .var => .var
  | .const => .const
  | .erased => .erased
  | .ctor hs => .ctor (hs.mono hEF)
  | .recursor hρ h hs => .recursor hρ (h.mono hEF) (hs.mono hEF)
  | .recursorErased hE hs => .recursorErased (hEF _ _ _ _ _ _ hE) (hs.mono hEF)
  | .obs h hs => .obs (h.mono hEF) (hs.mono hEF)
  | .corec h hs => .corec (h.mono hEF) (hs.mono hEF)

theorem Targets.Corresponds.mono {sig : Signature} {E F : ErasedRecursors} (hEF : E.Implies F)
    {n : Nat} {Ms : Skeletal.Targets n} {Ms' : Targets n} :
    Targets.Corresponds sig E Ms Ms' → Targets.Corresponds sig F Ms Ms'
  | .nil => .nil
  | .cons h hs => .cons (h.mono hEF) (hs.mono hEF)

theorem TargetBranches.Corresponds.mono {sig : Signature} {E F : ErasedRecursors}
    (hEF : E.Implies F) {n : Nat} {Ns : Skeletal.TargetBranches n} {Ns' : TargetBranches n} :
    TargetBranches.Corresponds sig E Ns Ns' → TargetBranches.Corresponds sig F Ns Ns'
  | .nil => .nil
  | .cons hk h hs => .cons hk (h.mono hEF) (hs.mono hEF)

theorem TargetCorecBranches.Corresponds.mono {sig : Signature} {E F : ErasedRecursors}
    (hEF : E.Implies F) {n : Nat} {Ps : Skeletal.TargetCorecBranches n}
    {Ps' : TargetCorecBranches n} :
    TargetCorecBranches.Corresponds sig E Ps Ps' → TargetCorecBranches.Corresponds sig F Ps Ps'
  | .nil => .nil
  | .cons h hs => .cons (h.mono hEF) (hs.mono hEF)

end

/-! ## Renamings -/

mutual

theorem Skeletal.Skeleton.rename_target {n m : Nat} (α : TargetRen n m) :
    (Z : Skeletal.Skeleton) → (Z.target : Skeletal.Target m).rename α = Z.target
  | .empty => rfl
  | .ctor _ Zs => by
    simp only [Skeletal.Skeleton.target, Skeletal.Target.rename,
      Skeletal.Skeleton.rename_targets α Zs]

theorem Skeletal.Skeleton.rename_targets {n m : Nat} (α : TargetRen n m) :
    (Zs : List Skeletal.Skeleton) →
      (Skeletal.Skeleton.targets Zs : Skeletal.Targets m).rename α = Skeletal.Skeleton.targets Zs
  | [] => rfl
  | Z :: Zs => by
    simp only [Skeletal.Skeleton.targets, Skeletal.Targets.rename,
      Skeletal.Skeleton.rename_target α Z, Skeletal.Skeleton.rename_targets α Zs]

end

/-- The renamings keep `E`. -/
abbrev ErasedRecursors.Renames (E : ErasedRecursors) : Prop :=
  ∀ (n m : Nat) (α : TargetRen n m) (Ns : Skeletal.TargetBranches m) (Ns' : TargetBranches m)
    (Z : Skeletal.Skeleton) (ı : Option Nat) (ϱ : Multiplicity),
    E m Ns Ns' Z ı ϱ → E n (Ns.rename α) (Ns'.rename α) Z ı ϱ

mutual

theorem Target.Corresponds.rename {sig : Signature} {E : ErasedRecursors} (hE : E.Renames)
    {n m : Nat} (α : TargetRen n m) {M : Skeletal.Target m} {M' : Target m} :
    Target.Corresponds sig E M M' → Target.Corresponds sig E (M.rename α) (M'.rename α)
  | .var (x := x) => by
    simp only [Skeletal.Target.rename, Target.rename]
    cases α x with
    | some _ => exact .var
    | none => exact .erased
  | .const => .const
  | .erased => .erased
  | .ctor hs => .ctor (hs.rename hE α)
  | .recursor hρ h hs => .recursor hρ (h.rename hE α) (hs.rename hE α)
  | .recursorErased (Z := Z) h hs => by
    simp only [Skeletal.Target.rename, Skeletal.Skeleton.rename_target, Target.rename]
    exact .recursorErased (hE _ _ α _ _ _ _ _ h) (hs.rename hE α)
  | .obs h hs => .obs (h.rename hE α) (hs.rename hE α)
  | .corec h hs => .corec (h.rename hE α) (hs.rename hE α)

theorem Targets.Corresponds.rename {sig : Signature} {E : ErasedRecursors} (hE : E.Renames)
    {n m : Nat} (α : TargetRen n m) {Ms : Skeletal.Targets m} {Ms' : Targets m} :
    Targets.Corresponds sig E Ms Ms' → Targets.Corresponds sig E (Ms.rename α) (Ms'.rename α)
  | .nil => .nil
  | .cons h hs => .cons (h.rename hE α) (hs.rename hE α)

theorem TargetBranches.Corresponds.rename {sig : Signature} {E : ErasedRecursors}
    (hE : E.Renames) {n m : Nat} (α : TargetRen n m) {Ns : Skeletal.TargetBranches m}
    {Ns' : TargetBranches m} : TargetBranches.Corresponds sig E Ns Ns' →
      TargetBranches.Corresponds sig E (Ns.rename α) (Ns'.rename α)
  | .nil => .nil
  | .cons hk h hs => .cons hk (h.rename hE _) (hs.rename hE α)

theorem TargetCorecBranches.Corresponds.rename {sig : Signature} {E : ErasedRecursors}
    (hE : E.Renames) {n m : Nat} (α : TargetRen n m) {Ps : Skeletal.TargetCorecBranches m}
    {Ps' : TargetCorecBranches m} : TargetCorecBranches.Corresponds sig E Ps Ps' →
      TargetCorecBranches.Corresponds sig E (Ps.rename α) (Ps'.rename α)
  | .nil => .nil
  | .cons h hs => .cons (h.rename hE _) (hs.rename hE α)

end

theorem Target.Corresponds.cast {sig : Signature} {E : ErasedRecursors} {n m : Nat} (h : n = m)
    {M : Skeletal.Target n} {M' : Target n} (hM : Target.Corresponds sig E M M') :
    Target.Corresponds sig E (h ▸ M) (h ▸ M') := by
  subst h
  exact hM

theorem Skeletal.TargetBranches.get_rename {n m : Nat} (α : TargetRen n m) :
    (Ns : Skeletal.TargetBranches m) → (i : Nat) →
      (Ns.rename α).get i = (Ns.get i).map fun ⟨a, b, πs, κs, πs', ks, N⟩ =>
        ⟨a, b, πs, κs, πs', ks, N.rename (α.lift (a + b))⟩
  | .nil, _ => rfl
  | .cons .., 0 => rfl
  | .cons _ _ _ _ _ _ _ Ns, i + 1 => Skeletal.TargetBranches.get_rename α Ns i

/-! ## Branches at a Position -/

/-- The branches that correspond correspond at each position of the branches of the first
language. -/
theorem TargetBranches.Corresponds.get {sig : Signature} {E : ErasedRecursors} {n : Nat}
    {Ns : Skeletal.TargetBranches n} {Ns' : TargetBranches n} :
    TargetBranches.Corresponds sig E Ns Ns' → {i a b : Nat} → {πs κs : Fin a → Multiplicity} →
      {πs' : Fin b → Multiplicity} → {ks : Fin b → Skeletal.RecursiveResult} →
      {N : Skeletal.Target (n + (a + b))} → Ns.get i = some ⟨a, b, πs, κs, πs', ks, N⟩ →
      ∃ ks' N', Ns'.get i = some ⟨a, b, πs, κs, πs', ks', N'⟩ ∧
        (∀ j, RecursiveResult.Corresponds (SameType sig) (ks j) (ks' j)) ∧
        Target.Corresponds sig E N N'
  | .nil, _, _, _, _, _, _, _, _, h => nomatch h
  | .cons hk h _, 0, _, _, _, _, _, _, _, hg => by
    cases hg
    exact ⟨_, _, rfl, hk, h⟩
  | .cons _ _ hs, _ + 1, _, _, _, _, _, _, _, hg => hs.get hg

/-- The branches that correspond correspond at each position of the branches of the second
language. -/
theorem TargetBranches.Corresponds.get' {sig : Signature} {E : ErasedRecursors} {n : Nat}
    {Ns : Skeletal.TargetBranches n} {Ns' : TargetBranches n} :
    TargetBranches.Corresponds sig E Ns Ns' → {i a b : Nat} → {πs κs : Fin a → Multiplicity} →
      {πs' : Fin b → Multiplicity} → {ks' : Fin b → RecursiveResult} →
      {N' : Target (n + (a + b))} → Ns'.get i = some ⟨a, b, πs, κs, πs', ks', N'⟩ →
      ∃ ks N, Ns.get i = some ⟨a, b, πs, κs, πs', ks, N⟩ ∧
        (∀ j, RecursiveResult.Corresponds (SameType sig) (ks j) (ks' j)) ∧
        Target.Corresponds sig E N N'
  | .nil, _, _, _, _, _, _, _, _, h => nomatch h
  | .cons hk h _, 0, _, _, _, _, _, _, _, hg => by
    cases hg
    exact ⟨_, _, rfl, hk, h⟩
  | .cons _ _ hs, _ + 1, _, _, _, _, _, _, _, hg => hs.get' hg

theorem TargetCorecBranches.Corresponds.get {sig : Signature} {E : ErasedRecursors} {n : Nat}
    {Ps : Skeletal.TargetCorecBranches n} {Ps' : TargetCorecBranches n} :
    TargetCorecBranches.Corresponds sig E Ps Ps' → {i : Nat} → {o : Resumption} → {b c : Nat} →
      {πs ϱs : Fin b → Multiplicity} → {πs' ϱs' : Fin c → Multiplicity} →
      {ψ : ResultOwnership Multiplicity c} → {ς : Multiplicity} →
      {N : Skeletal.Target (n + (b + c))} →
      Ps.get i = some (o, ⟨b, c, πs, ϱs, πs', ϱs', ψ, ς, N⟩) →
      ∃ N', Ps'.get i = some (o, ⟨b, c, πs, ϱs, πs', ϱs', ψ, ς, N'⟩) ∧
        Target.Corresponds sig E N N'
  | .nil, _, _, _, _, _, _, _, _, _, _, _, h => nomatch h
  | .cons h _, 0, _, _, _, _, _, _, _, _, _, _, hg => by
    cases hg
    exact ⟨_, rfl, h⟩
  | .cons _ hs, _ + 1, _, _, _, _, _, _, _, _, _, _, hg => hs.get hg

theorem TargetCorecBranches.Corresponds.get' {sig : Signature} {E : ErasedRecursors} {n : Nat}
    {Ps : Skeletal.TargetCorecBranches n} {Ps' : TargetCorecBranches n} :
    TargetCorecBranches.Corresponds sig E Ps Ps' → {i : Nat} → {o : Resumption} → {b c : Nat} →
      {πs ϱs : Fin b → Multiplicity} → {πs' ϱs' : Fin c → Multiplicity} →
      {ψ : ResultOwnership Multiplicity c} → {ς : Multiplicity} → {N' : Target (n + (b + c))} →
      Ps'.get i = some (o, ⟨b, c, πs, ϱs, πs', ϱs', ψ, ς, N'⟩) →
      ∃ N, Ps.get i = some (o, ⟨b, c, πs, ϱs, πs', ϱs', ψ, ς, N⟩) ∧
        Target.Corresponds sig E N N'
  | .nil, _, _, _, _, _, _, _, _, _, _, _, h => nomatch h
  | .cons h _, 0, _, _, _, _, _, _, _, _, _, _, hg => by
    cases hg
    exact ⟨_, rfl, h⟩
  | .cons _ hs, _ + 1, _, _, _, _, _, _, _, _, _, _, hg => hs.get' hg

/-- The variables of the scope that occur in a branch occur in the branches. -/
theorem TargetBranches.occurs_of_get {n : Nat} : {Ns : TargetBranches n} → {i a b : Nat} →
    {πs κs : Fin a → Multiplicity} → {πs' : Fin b → Multiplicity} →
    {ks : Fin b → RecursiveResult} → {N : Target (n + (a + b))} →
    Ns.get i = some ⟨a, b, πs, κs, πs', ks, N⟩ → {x : Fin n} → N.Occurs (x.addNat (a + b)) →
    Ns.Occurs x
  | .cons .., 0, _, _, _, _, _, _, _, hg, _, h => by
    cases hg
    exact .head h
  | .cons _ _ _ _ _ _ _ Ns, _ + 1, _, _, _, _, _, _, _, hg, _, h =>
    .tail (TargetBranches.occurs_of_get (Ns := Ns) hg h)

/-- The variables of the scope that occur in a branch occur in the branches. -/
theorem TargetCorecBranches.occurs_of_get {n : Nat} : {Ps : TargetCorecBranches n} → {i : Nat} →
    {o : Resumption} → {b c : Nat} → {πs ϱs : Fin b → Multiplicity} →
    {πs' ϱs' : Fin c → Multiplicity} → {ψ : ResultOwnership Multiplicity c} →
    {ς : Multiplicity} → {N : Target (n + (b + c))} →
    Ps.get i = some (o, ⟨b, c, πs, ϱs, πs', ϱs', ψ, ς, N⟩) → {x : Fin n} →
    N.Occurs (x.addNat (b + c)) → Ps.Occurs x
  | .cons .., 0, _, _, _, _, _, _, _, _, _, _, hg, _, h => by
    cases hg
    exact .head h
  | .cons _ _ _ _ _ _ _ _ _ _ Ps, _ + 1, _, _, _, _, _, _, _, _, _, _, hg, _, h =>
    .tail (TargetCorecBranches.occurs_of_get (Ps := Ps) hg h)

/-! ## Recursors -/

/-- A term of the second language that corresponds to a recursor is a recursor. -/
theorem Target.Corresponds.recursor_left {sig : Signature} {E : ErasedRecursors} {n : Nat}
    {ρ ϱ : Multiplicity} {M : Skeletal.Target n} {Ns : Skeletal.TargetBranches n} {M' : Target n}
    (h : Target.Corresponds sig E (.recursor ρ ϱ M Ns) M') :
    ∃ ı ϱ' M₁' Ns', M' = .recursor ı ρ ϱ' M₁' Ns' ∧ TargetBranches.Corresponds sig E Ns Ns' ∧
      ((ρ ≠ .zero ∧ ϱ = ϱ' ∧ Target.Corresponds sig E M M₁') ∨
        (ρ = .zero ∧ ϱ = .omega ∧ ∃ Z, M = Z.target ∧ M₁' = .erased ∧ E n Ns Ns' Z ı ϱ')) := by
  cases h with
  | recursor hρ h hs => exact ⟨_, _, _, _, rfl, hs, .inl ⟨hρ, rfl, h⟩⟩
  | recursorErased hE hs => exact ⟨_, _, _, _, rfl, hs, .inr ⟨rfl, rfl, _, rfl, rfl, hE⟩⟩

/-- A term of the first language that corresponds to a recursor is a recursor. -/
theorem Target.Corresponds.recursor_right {sig : Signature} {E : ErasedRecursors} {n : Nat}
    {ı : Option Nat} {ρ ϱ' : Multiplicity} {M : Skeletal.Target n} {Ns' : TargetBranches n}
    {M' : Target n} (h : Target.Corresponds sig E M (.recursor ı ρ ϱ' M' Ns')) :
    ∃ ϱ M₁ Ns, M = .recursor ρ ϱ M₁ Ns ∧ TargetBranches.Corresponds sig E Ns Ns' ∧
      ((ρ ≠ .zero ∧ ϱ = ϱ' ∧ Target.Corresponds sig E M₁ M') ∨
        (ρ = .zero ∧ ϱ = .omega ∧ ∃ Z, M₁ = Z.target ∧ M' = .erased ∧ E n Ns Ns' Z ı ϱ')) := by
  cases h with
  | recursor hρ h hs => exact ⟨_, _, _, rfl, hs, .inl ⟨hρ, rfl, h⟩⟩
  | recursorErased hE hs => exact ⟨_, _, _, rfl, hs, .inr ⟨rfl, rfl, _, rfl, rfl, hE⟩⟩

/-! ## Annotations

The parts that the correspondence does not compare are the same in the two languages. -/

theorem Targets.Corresponds.multiplicities {sig : Signature} {E : ErasedRecursors} {n : Nat}
    {Ms : Skeletal.Targets n} {Ms' : Targets n} :
    Targets.Corresponds sig E Ms Ms' → Ms.multiplicities = Ms'.multiplicities
  | .nil => rfl
  | .cons _ hs => congrArg (_ :: ·) hs.multiplicities

theorem Targets.Corresponds.requirements {sig : Signature} {E : ErasedRecursors} {n : Nat}
    {Ms : Skeletal.Targets n} {Ms' : Targets n} :
    Targets.Corresponds sig E Ms Ms' → Ms.requirements = Ms'.requirements
  | .nil => rfl
  | .cons _ hs => congrArg (_ :: ·) hs.requirements

theorem Shape.Next.Corresponds.isOpen {P : Skeletal.Skeleton → Option Nat → Prop}
    {Υ : Skeletal.Shape.Next} {Υ' : Shape.Next} :
    Shape.Next.Corresponds P Υ Υ' → Υ.isOpen = Υ'.isOpen
  | .recursor _ | .lifting _ | .self => rfl

mutual

theorem Shape.Corresponds.factor {P : Skeletal.Skeleton → Option Nat → Prop} {Ξ : Skeletal.Shape}
    {Ξ' : Shape} : Shape.Corresponds P Ξ Ξ' → Ξ.factor = Ξ'.factor
  | .nil => rfl
  | .cons h hs => by
    have h₁ := h.factor
    have h₂ := hs.factor
    cases hs with
    | nil => rw [Skeletal.Shape.factor, Shape.factor, h₁]
    | cons h' hs' => rw [Skeletal.Shape.factor, Shape.factor, h₁, h₂]

theorem Shape.Next.Corresponds.factor {P : Skeletal.Skeleton → Option Nat → Prop}
    {Υ : Skeletal.Shape.Next} {Υ' : Shape.Next} :
    Shape.Next.Corresponds P Υ Υ' → Υ.factor = Υ'.factor
  | .recursor _ | .self => rfl
  | .lifting h => h.factor

end

theorem RecursiveResult.Corresponds.factor {P : Skeletal.Skeleton → Option Nat → Prop}
    {w : Skeletal.RecursiveResult} {w' : RecursiveResult} :
    RecursiveResult.Corresponds P w w' → w.factor = w'.factor
  | .erased | .field => rfl
  | .nested h => h.factor

theorem RecursiveResult.Corresponds.fieldPosition {P : Skeletal.Skeleton → Option Nat → Prop}
    {w : Skeletal.RecursiveResult} {w' : RecursiveResult} :
    RecursiveResult.Corresponds P w w' → w.fieldPosition = w'.fieldPosition
  | .erased | .field | .nested _ => rfl

theorem recursionsAt_eq {P : Skeletal.Skeleton → Option Nat → Prop}
    {ks : List Skeletal.RecursiveResult} {ks' : List RecursiveResult}
    (h : List.Pointwise (RecursiveResult.Corresponds P) ks ks') (l : Nat) :
    ∀ πs, Skeletal.recursionsAt ks πs l = recursionsAt ks' πs l := by
  induction h with
  | nil => intro πs; rfl
  | cons h _ ih =>
    intro πs
    cases πs with
    | nil => rfl
    | cons π πs => simp only [Skeletal.recursionsAt, recursionsAt, h.fieldPosition, h.factor, ih]

mutual

theorem Shape.Corresponds.cases {P : Skeletal.Skeleton → Option Nat → Prop} {Ξ : Skeletal.Shape}
    {Ξ' : Shape} : Shape.Corresponds P Ξ Ξ' → Ξ.cases = Ξ'.cases
  | .nil => rfl
  | .cons h hs => by simp only [Skeletal.Shape.cases, Shape.cases, h.resumption, hs.cases]

theorem Shape.Next.Corresponds.resumption {P : Skeletal.Skeleton → Option Nat → Prop}
    {Υ : Skeletal.Shape.Next} {Υ' : Shape.Next} :
    Shape.Next.Corresponds P Υ Υ' → Υ.resumption = Υ'.resumption
  | .recursor _ | .self => rfl
  | .lifting (top := true) _ => rfl
  | .lifting (top := false) h => by
    simp only [Skeletal.Shape.Next.resumption, Shape.Next.resumption, h.cases]

end

/-! ## Nested Results

The corecursors of the nested results of branches that correspond correspond, when the erased
recursors that they build are those that `E` holds of. -/

/-- The recursors of the multiplicity `ρ`, of the requirements `ϱ` and `ϱ'` and of the branches `Ns`
and `Ns'`, on a field whose skeleton and whose only case `P` relates, correspond: they keep their
term and have the same requirement, or `E` holds of them. -/
def Recursors (E : ErasedRecursors) (ρ ϱ ϱ' : Multiplicity) {n : Nat}
    (Ns : Skeletal.TargetBranches n) (Ns' : TargetBranches n)
    (P : Skeletal.Skeleton → Option Nat → Prop) : Prop :=
  (ρ ≠ .zero ∧ ϱ = ϱ') ∨ (ρ = .zero ∧ ϱ = .omega ∧ ∀ Z ı, P Z ı → E n Ns Ns' Z ı ϱ')

theorem Recursors.rename {E : ErasedRecursors} (hE : E.Renames) {ρ ϱ ϱ' : Multiplicity}
    {n m : Nat} (α : TargetRen n m) {Ns : Skeletal.TargetBranches m} {Ns' : TargetBranches m}
    {P : Skeletal.Skeleton → Option Nat → Prop} (h : Recursors E ρ ϱ ϱ' Ns Ns' P) :
    Recursors E ρ ϱ ϱ' (Ns.rename α) (Ns'.rename α) P :=
  h.imp id fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂, fun Z ı h => hE _ _ α _ _ _ _ _ (h₃ Z ı h)⟩

theorem Targets.Corresponds.ofVars {sig : Signature} {E : ErasedRecursors} {n : Nat} :
    {c : Nat} → (πs ϱs : Fin c → Multiplicity) → (xs : Fin c → Fin n) →
      Targets.Corresponds sig E (Skeletal.Targets.ofVars πs ϱs xs) (Targets.ofVars πs ϱs xs)
  | 0, _, _, _ => .nil
  | _ + 1, πs, ϱs, xs => .cons (by
      split
      · exact .erased
      · exact .var)
      (Targets.Corresponds.ofVars (fun k => πs k.succ) (fun k => ϱs k.succ) (fun k => xs k.succ))

mutual

theorem Shape.Corresponds.branches {sig : Signature} {E : ErasedRecursors} (hE : E.Renames)
    {P : Skeletal.Skeleton → Option Nat → Prop} {ρ ϱ ϱ' : Multiplicity} {top : Bool} {m : Nat}
    {Ξ : Skeletal.Shape} {Ξ' : Shape} {M : Skeletal.Target m} {M' : Target m}
    {Ns : Skeletal.TargetBranches m} {Ns' : TargetBranches m} (h : Shape.Corresponds P Ξ Ξ')
    (hr : Recursors E ρ ϱ ϱ' Ns Ns' P) (hM : ρ ≠ .zero → Target.Corresponds sig E M M')
    (hN : TargetBranches.Corresponds sig E Ns Ns') :
    TargetCorecBranches.Corresponds sig E (Ξ.branches top ρ ϱ M Ns) (Ξ'.branches top ρ ϱ' M' Ns') :=
  match h with
  | .nil => .nil
  | .cons h hs => by
    simp only [Skeletal.Shape.branches, Shape.branches, h.resumption]
    refine .cons ?_ (hs.branches hE hr hM hN)
    split
    · exact .erased
    · exact h.body hE (hr.rename hE _)
        (fun hρ => .obs ((hM hρ).rename hE _) (.ofVars _ _ _)) (hN.rename hE _)
termination_by structural h

theorem Shape.Next.Corresponds.body {sig : Signature} {E : ErasedRecursors} (hE : E.Renames)
    {P : Skeletal.Skeleton → Option Nat → Prop} {ρ ϱ ϱ' : Multiplicity} {m : Nat}
    {Υ : Skeletal.Shape.Next} {Υ' : Shape.Next} {M : Skeletal.Target m} {M' : Target m}
    {Ns : Skeletal.TargetBranches m} {Ns' : TargetBranches m} (h : Shape.Next.Corresponds P Υ Υ')
    (hr : Recursors E ρ ϱ ϱ' Ns Ns' P) (hM : ρ ≠ .zero → Target.Corresponds sig E M M')
    (hN : TargetBranches.Corresponds sig E Ns Ns') :
    Target.Corresponds sig E (Υ.body ρ ϱ M Ns) (Υ'.body ρ ϱ' M' Ns') :=
  match h with
  | .recursor h => by
    simp only [Skeletal.Shape.Next.body, Shape.Next.body]
    rcases hr with ⟨hρ, rfl⟩ | ⟨rfl, rfl, hP⟩
    · simp only [hρ, ↓reduceIte]
      exact .recursor hρ (hM hρ) hN
    · simp only [↓reduceIte]
      exact .recursorErased (hP _ _ h) hN
  | .lifting h => .corec .nil (h.branches hE hr hM hN)
  | .self => by
    simp only [Skeletal.Shape.Next.body, Shape.Next.body]
    refine .ctor (.cons ?_ .nil)
    split
    · exact .erased
    · exact hM ‹_›
termination_by structural h

end

theorem Target.Corresponds.nested {sig : Signature} {E : ErasedRecursors} (hE : E.Renames)
    {P : Skeletal.Skeleton → Option Nat → Prop} {ρ ϱ ϱ' : Multiplicity} {n : Nat}
    {Ξ : Skeletal.Shape} {Ξ' : Shape} {Ns : Skeletal.TargetBranches n} {Ns' : TargetBranches n}
    (h : Shape.Corresponds P Ξ Ξ') (hr : Recursors E ρ ϱ ϱ' Ns Ns' P)
    (hN : TargetBranches.Corresponds sig E Ns Ns') :
    Target.Corresponds sig E (Skeletal.Target.nested ρ ϱ Ξ Ns) (Target.nested ρ ϱ' Ξ' Ns') :=
  .corec .nil (h.branches hE (hr.rename hE _) (fun _ => .var) (hN.rename hE _))

/-! ## Occurrences in the Nested Results -/

theorem Targets.occurs_ofVars {n : Nat} {y : Fin n} : {c : Nat} → {πs ϱs : Fin c → Multiplicity} →
    {xs : Fin c → Fin n} → (Targets.ofVars πs ϱs xs).Occurs y → ∃ k, xs k = y
  | 0, _, _, _, h => nomatch h
  | _ + 1, πs, _, _, h => by
    rw [Targets.ofVars] at h
    cases h with
    | head h =>
      split at h
      · exact nomatch h
      · cases h
        exact ⟨0, rfl⟩
    | tail h =>
      obtain ⟨k, hk⟩ := Targets.occurs_ofVars h
      exact ⟨k.succ, hk⟩

/-- The variable of an argument of a built branch is none of those of the scope. -/
theorem Shape.argVar_ne {m c : Nat} (k : Fin c) (x : Fin m) :
    (Shape.argVar m c k : Nat) ≠ x + (0 + c) := by
  simp only [Shape.argVar]
  omega

theorem TargetRen.shift_eq_some {n k : Nat} {x : Fin n} {y : Fin (n + k)}
    (h : TargetRen.shift n k x = some y) : y = x.addNat k := by
  cases h
  rfl

mutual

/-- A variable that occurs in the branches built from a shape occurs in those of the recursor, or in
the term observed when the recursor keeps its term. -/
theorem Shape.occurs_branches {ρ ϱ : Multiplicity} {top : Bool} {m : Nat} {M : Target m}
    {Ns : TargetBranches m} {x : Fin m} : (Ξ : Shape) →
    (Ξ.branches top ρ ϱ M Ns).Occurs x → Ns.Occurs x ∨ (ρ ≠ .zero ∧ M.Occurs x)
  | .nil, h => nomatch h
  | .cons i c ρᵢ πs ϱs πs' ϱs' ψ ς ψ₀ ς₀ next rest, h => by
    simp only [Shape.branches] at h
    cases h with
    | head h =>
      split at h
      · exact nomatch h
      · rcases Shape.Next.occurs_body next h with h | ⟨hρ, h⟩
        · obtain ⟨y, hy, h⟩ := TargetBranches.occurs_rename _ h
          exact .inl (Fin.ext (Nat.add_right_cancel
            (congrArg Fin.val (TargetRen.shift_eq_some hy))) ▸ h)
        · cases h with
          | obs h =>
            obtain ⟨y, hy, h⟩ := Target.occurs_rename _ h
            exact .inr ⟨hρ, Fin.ext (Nat.add_right_cancel
              (congrArg Fin.val (TargetRen.shift_eq_some hy))) ▸ h⟩
          | arg h =>
            obtain ⟨k, hk⟩ := Targets.occurs_ofVars h
            exact absurd (congrArg Fin.val hk) (Shape.argVar_ne k x)
    | tail h => exact Shape.occurs_branches rest h

/-- A variable that occurs in the result of a shape occurs in the branches of the recursor, or in
the term observed when the recursor keeps its term. -/
theorem Shape.Next.occurs_body {ρ ϱ : Multiplicity} {m : Nat} {M : Target m}
    {Ns : TargetBranches m} {x : Fin m} : (Υ : Shape.Next) →
    (Υ.body ρ ϱ M Ns).Occurs x → Ns.Occurs x ∨ (ρ ≠ .zero ∧ M.Occurs x)
  | .recursor _, h => by
    simp only [Shape.Next.body] at h
    cases h with
    | recursor h =>
      split at h
      · exact nomatch h
      · exact .inr ⟨‹_›, h⟩
    | branch h => exact .inl h
  | .lifting _ σ, h => by
    simp only [Shape.Next.body] at h
    cases h with
    | corec h => exact nomatch h
    | cobranch h => exact Shape.occurs_branches σ h
  | .self, h => by
    simp only [Shape.Next.body] at h
    cases h with
    | ctor h =>
      cases h with
      | head h =>
        split at h
        · exact nomatch h
        · exact .inr ⟨‹_›, h⟩
      | tail h => exact nomatch h

end

/-- A variable of the scope that occurs in the corecursor of a nested result occurs in the branches
of the recursor, and the variable `0`, that of the field, occurs only when the recursor keeps its
term. -/
theorem Target.occurs_nested {ρ ϱ : Multiplicity} {n : Nat} {Ξ : Shape} {Ns : TargetBranches n}
    {x : Fin (n + 1)} (h : (Target.nested ρ ϱ Ξ Ns).Occurs x) :
    (∃ y : Fin n, (x : Nat) = y + 1 ∧ Ns.Occurs y) ∨ (ρ ≠ .zero ∧ (x : Nat) = 0) := by
  cases h with
  | corec h => exact nomatch h
  | cobranch h =>
    rcases Shape.occurs_branches Ξ h with h | ⟨hρ, h⟩
    · obtain ⟨y, hy, h⟩ := TargetBranches.occurs_rename _ h
      exact .inl ⟨y, congrArg Fin.val (TargetRen.shift_eq_some hy), h⟩
    · cases h
      exact .inr ⟨hρ, rfl⟩

end Sic.Core
