module

public import Sic.Core.Lifting
public import Sic.Core.Lifting.Outline
import Sic.Core.Substitution.Levels

/-!
# Conditions of the Existence of the Liftings

This module defines what the existence of the lifting of a codata type asks beside its strict
positivity: the levels of the declared types that its destructors go through, the uniformity of
their results over the instances of the declaration, and the liftings that the signature declares.
Each condition reads the declared types and the positions of their arguments, and supposes no
lifting of a result.

ADE have no declared types, and no liftings.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {k : Nat}

/-! ## Levels of the Types Crossed -/

mutual

/-- Each declared type out of the block that the type `A` goes through down to a position, a type of
the block or a variable whose level satisfies `p`, has a sort of a level at most `l` at its instance
there. -/
def Term.LevelsBelow (sig : Signature) (names : List Name) (p : Nat → Bool) (l : Level k) :
    {Γ : Scope} → Term k Γ → Prop
  | _, .inst D qs ls ps as => D ∉ names →
      (Outline.allPlain names p as.outline = false →
        ∀ decl, .typeDeclaration decl ∈ sig → D ∈ decl.names → ∀ hI : decl.AsMany qs ls ps,
          hI.sort.level ≤ l) ∧ as.LevelsBelow sig names p l
  | _, _ => True

/-- Each of the arguments `ā` satisfies `Term.LevelsBelow`. -/
def InstanceArgs.LevelsBelow (sig : Signature) (names : List Name) (p : Nat → Bool) (l : Level k) :
    {Γ Δ : Scope} → InstanceArgs k Γ Δ → Prop
  | _, _, .nil => True
  | _, _, .snoc as B => B.LevelsBelow sig names p l ∧ as.LevelsBelow sig names p l

end

/-- The result of each destructor of `d̄` satisfies `Term.LevelsBelow`. -/
def Destructors.LevelsBelow (sig : Signature) (names : List Name) (p : Nat → Bool) (l : Level k) :
    {Γ : Scope} → {ns : List Name} → Destructors k Γ ns → Prop
  | _, _, .nil => True
  | _, _, .cons _ _ _ _ _ B _ _ ds =>
    B.LevelsBelow sig names p l ∧ ds.LevelsBelow sig names p l

mutual

theorem Term.LevelsBelow.mono {sig : Signature} {names : List Name}
    {p : Nat → Bool} {l l' : Level k} (hl : l ≤ l') :
    {Γ : Scope} → {A : Term k Γ} → A.LevelsBelow sig names p l → A.LevelsBelow sig names p l'
  | _, .inst D qs ls ps as, h => by
    simp only [Term.LevelsBelow] at h ⊢
    exact fun hD => ⟨fun ho decl hd hn hI ρ =>
      Nat.le_trans ((h hD).1 ho decl hd hn hI ρ) (hl ρ),
      (h hD).2.mono hl⟩
  | _, .var .., _ | _, .sort _, _ | _, .const .., _ | _, .ctor .., _ | _, .recursor .., _
  | _, .obs .., _ | _, .corec .., _ | _, .equality .., _ | _, .refl .., _ | _, .transp .., _
  | _, .propExt .., _ | _, .proj .., _ | _, .coind .., _ => by
    simp only [Term.LevelsBelow]

theorem InstanceArgs.LevelsBelow.mono {sig : Signature} {names : List Name}
    {p : Nat → Bool} {l l' : Level k} (hl : l ≤ l') :
    {Γ Δ : Scope} → {as : InstanceArgs k Γ Δ} → as.LevelsBelow sig names p l →
      as.LevelsBelow sig names p l'
  | _, _, .nil, _ => by simp only [InstanceArgs.LevelsBelow]
  | _, _, .snoc _ _, h => by
    simp only [InstanceArgs.LevelsBelow] at h ⊢
    exact ⟨h.1.mono hl, h.2.mono hl⟩

end

theorem Destructors.LevelsBelow.mono {sig : Signature} {names : List Name}
    {p : Nat → Bool} {l l' : Level k} (hl : l ≤ l') :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors k Γ ns} → ds.LevelsBelow sig names p l →
      ds.LevelsBelow sig names p l'
  | _, _, .nil, _ => trivial
  | _, _, .cons .., h => ⟨h.1.mono hl, Destructors.LevelsBelow.mono hl h.2⟩

mutual

theorem Term.LevelsBelow.substLevels {k' : Nat} {sig : Signature} {names : List Name}
    {p : Nat → Bool} {l : Level k} (L : Fin k → Level k') :
    {Γ : Scope} → {A : Term k Γ} → A.LevelsBelow sig names p l →
      (A.substLevels L).LevelsBelow sig names p (l.subst L)
  | _, .inst D qs ls ps as, h => by
    simp only [Term.substLevels, Term.LevelsBelow] at h ⊢
    refine fun hD => ⟨fun ho decl hd hn hI => ?_, (h hD).2.substLevels L⟩
    rw [InstanceArgs.outline_substLevels] at ho
    have hI₀ : decl.AsMany qs ls ps := ⟨hI.toAsMany, (List.length_map _).symm.trans hI.levels⟩
    have := Level.subst_le L ((h hD).1 ho decl hd hn hI₀)
    show ((decl.sort hI.inst).substLevels hI.levelSubst).level ≤ _
    have he := Universe.substLevels_substLevels_getFin L (decl.sort hI₀.inst) ls hI₀.levels
    rw [← he]
    exact this
  | _, .var .., _ | _, .sort _, _ | _, .const .., _ | _, .ctor .., _ | _, .recursor .., _
  | _, .obs .., _ | _, .corec .., _ | _, .equality .., _ | _, .refl .., _ | _, .transp .., _
  | _, .propExt .., _ | _, .proj .., _ | _, .coind .., _ => by
    simp only [Term.substLevels, Term.LevelsBelow]

theorem InstanceArgs.LevelsBelow.substLevels {k' : Nat} {sig : Signature} {names : List Name}
    {p : Nat → Bool} {l : Level k} (L : Fin k → Level k') :
    {Γ Δ : Scope} → {as : InstanceArgs k Γ Δ} → as.LevelsBelow sig names p l →
      (as.substLevels L).LevelsBelow sig names p (l.subst L)
  | _, _, .nil, _ => trivial
  | _, _, .snoc _ _, h => by
    simp only [InstanceArgs.substLevels, InstanceArgs.LevelsBelow] at h ⊢
    exact ⟨h.1.substLevels L, h.2.substLevels L⟩

end

theorem Destructors.LevelsBelow.substLevels {k' : Nat} {sig : Signature} {names : List Name}
    {p : Nat → Bool} {l : Level k} (L : Fin k → Level k') :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors k Γ ns} → ds.LevelsBelow sig names p l →
      (ds.substLevels L).LevelsBelow sig names p (l.subst L)
  | _, _, .nil, _ => trivial
  | _, _, .cons .., h => ⟨h.1.substLevels L, Destructors.LevelsBelow.substLevels L h.2⟩

mutual

/-- A type whose outline has no position satisfies `Term.LevelsBelow`. -/
theorem Term.LevelsBelow.of_plain {sig : Signature} {names : List Name} {p : Nat → Bool}
    {l : Level k} : {Γ : Scope} → (A : Term k Γ) → A.outline.isPlain names p = true →
      A.LevelsBelow sig names p l
  | _, .inst D _ _ _ as, h => by
    simp only [Term.outline, Outline.isPlain, Bool.and_eq_true] at h
    simp only [Term.LevelsBelow]
    exact fun _ => ⟨fun h' => (nomatch h.2.symm.trans h'),
      InstanceArgs.LevelsBelow.of_plain as h.2⟩
  | _, .var .., _ | _, .sort _, _ | _, .const .., _ | _, .ctor .., _ | _, .recursor .., _
  | _, .obs .., _ | _, .corec .., _ | _, .equality .., _ | _, .refl .., _ | _, .transp .., _
  | _, .propExt .., _ | _, .proj .., _ | _, .coind .., _ => by simp only [Term.LevelsBelow]

theorem InstanceArgs.LevelsBelow.of_plain {sig : Signature} {names : List Name} {p : Nat → Bool}
    {l : Level k} : {Γ Δ : Scope} → (as : InstanceArgs k Γ Δ) →
      Outline.allPlain names p as.outline = true → as.LevelsBelow sig names p l
  | _, _, .nil, _ => by simp only [InstanceArgs.LevelsBelow]
  | _, _, .snoc as B, h => by
    simp only [InstanceArgs.outline, Outline.allPlain, Bool.and_eq_true] at h
    simp only [InstanceArgs.LevelsBelow]
    exact ⟨Term.LevelsBelow.of_plain B h.1, InstanceArgs.LevelsBelow.of_plain as h.2⟩

end

/-- An instance of a type of the block satisfies `Term.LevelsBelow`. -/
theorem Term.LevelsBelow.of_mem {sig : Signature} {names : List Name} {p : Nat → Bool}
    {l : Level k} {Γ : Scope} {A : Term k Γ} {D : Name} {a b c : Nat} {Δ : Scope}
    {os : List Outline} (h : A.outline = .inst D a b c Δ os) (hD : D ∈ names) :
    A.LevelsBelow sig names p l := by
  cases A <;> simp only [Term.outline, Outline.inst.injEq, reduceCtorEq] at h
  simp only [Term.LevelsBelow]
  exact fun h' => absurd (h.1 ▸ hD) h'

/-! ## Liftings Declared -/

mutual

/-- The signature declares the lifting of each declared type out of the block that the outline goes
through down to a position, at the parameters whose arguments have one. -/
def Outline.Declared (sig : Signature) (names : List Name) (p : Nat → Bool) : Outline → Prop
  | .inst D _ _ _ _ as => D ∉ names →
      (Outline.allPlain names p as = false → ∃ (decl : TypeDeclaration) (ns : List Name)
        (body : decl.LiftingBody (Outline.positions names p as) ns),
          .typeDeclaration decl ∈ sig ∧ D ∈ decl.names ∧
            .typeDeclaration (decl.lifting D (Outline.positions names p as) ns body) ∈ sig) ∧
      Outline.AllDeclared sig names p as
  | _ => True

/-- Each of the outlines satisfies `Outline.Declared`. -/
def Outline.AllDeclared (sig : Signature) (names : List Name) (p : Nat → Bool) :
    List Outline → Prop
  | [] => True
  | o :: os => o.Declared sig names p ∧ Outline.AllDeclared sig names p os

end

/-! ## Conditions of a Type Declaration -/

/-- At every instance, each declared type out of the block that a result of a destructor of a type
of the block goes through, down to a type of the block or to a parameter that the type marks as
strictly positive, has there a sort of a level at most that of the block.
It excludes a type whose destructors hold such a parameter below a declared type of a higher level,
which the cumulativity of the universes types.
The lifting of this declared type is in a sort of at least its level, while the destructors of the
lifting of the type are of the sort of this lifting, whose level is that of the block joined to
those of the motives alone.
The instances that the constraint excludes count, since the lifting is defined at them too.
The marks count at the positions of the parameters alone, since the variables that a destructor
binds have the positions after them. -/
def TypeDeclaration.LevelsBelow (sig : Signature) (decl : TypeDeclaration) : Prop :=
  ∀ T ∈ decl.codataTypes, ∀ I, (T.body I).LevelsBelow sig decl.names
    (fun l => T.positive l && decide (l < decl.scope.length)) (decl.sort I).level

/-- The destructors of each type of the block have the same numbers of arguments at every instance,
and results of the same outlines.
It excludes a type whose destructors hold a parameter at some instances only, or under arguments at
some instances only, since the lifting has the same destructors, those whose results have a
position, at every instance, and is a type like any other, which may be lifted in turn.
The instances that the constraint excludes count, since the lifting is defined at them too.
The representation of the declarations needs it, since it gives the destructors apart at each
instance: a declaration of RFC 0036 is one expression over its variables, which has the same
arguments and the same outlines at all of them, so that the RFC does not state this premise. -/
def TypeDeclaration.UniformDestructors (decl : TypeDeclaration) : Prop :=
  ∀ T ∈ decl.codataTypes, ∀ I J, (T.body I).arities = (T.body J).arities ∧
    (T.body I).outline = (T.body J).outline

/-- Whether the parameter at the position `l` of `decl` is among those lifted: a uniform parameter
whose position is in `S`.
The variables that a destructor binds have the positions after those of the parameters, which `S`
may hold without lifting them. -/
def TypeDeclaration.liftedAt (decl : TypeDeclaration) (S : List Nat) (l : Nat) : Bool :=
  decide (l ∈ S) && decide (l < decl.uniformScope.length)

theorem TypeDeclaration.liftedAt_iff {decl : TypeDeclaration} {S : List Nat} {l : Nat} :
    decl.liftedAt S l = true ↔ l ∈ S ∧ l < decl.uniformScope.length := by
  simp [TypeDeclaration.liftedAt]

/-- At every instance, each declared type that a result of a destructor of `F` goes through, down to
a parameter lifted or to a type of the block, has a sort of a level at most that of the block.
It excludes a type whose destructors hold a parameter below a declared type of a higher level, which
the cumulativity of the universes types.
The lifting of this declared type is in a sort of at least its level, while the destructors of the
lifting of `F` are of the sort of this lifting, whose level is that of the block joined to those of
the motives alone. -/
def TypeDeclaration.LiftingLevels (sig : Signature) (decl : TypeDeclaration) (F : Name)
    (S : List Nat) : Prop :=
  ∀ T ∈ decl.codataTypes, T.name = F → ∀ I,
    (T.body I).LevelsBelow sig decl.names (decl.liftedAt S) (decl.sort I).level

/-- The results of the destructors of `F` have the same outlines at every instance.
It excludes a type whose destructors hold a parameter at some instances only, since the lifting has
the same destructors, those whose results have a position, at every instance.
The instances that the constraint excludes count, since the lifting is defined at them too. -/
def TypeDeclaration.UniformResults (decl : TypeDeclaration) (F : Name) : Prop :=
  ∀ T ∈ decl.codataTypes, T.name = F → ∀ I J, (T.body I).outline = (T.body J).outline

/-- The signature declares the liftings of the declared types that the results of the destructors of
`F` go through down to a parameter lifted, at each admissible instance.
It excludes a signature that declares `F` and no lifting of a type that its destructors nest the
parameter in, since the lifting of a result is an instance of this lifting, which only the signature
gives. -/
def TypeDeclaration.LiftingsDeclared (sig : Signature) (decl : TypeDeclaration) (F : Name)
    (S : List Nat) : Prop :=
  ∀ T ∈ decl.codataTypes, T.name = F → ∀ I, decl.constraint I →
    Outline.AllDeclared sig decl.names (decl.liftedAt S) (T.body I).outline

end Sic.Core
