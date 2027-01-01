module

public import Sic.Core.Lifting
public import Sic.Core.Lifting.Outline
import Sic.Core.Substitution.Levels

/-!
# Conditions of the Liftings

This module defines the three conditions of annex 15 of RFC 36 under which a liftable codata type
has a lifting: its levels are bounded, the results of its destructors have one outline, and the
signature declares the liftings of these results.
A type goes through an instance of a declared type out of the block when it has a position below
this instance, of a type of the block or of a parameter lifted.
Each condition reads the declared types and the positions of their arguments, and supposes no
lifting of a result.

The RFC quantifies over the instances that a type goes through, while the conditions here follow the
type, or its outline, down to its positions.

ADE have no declared types, and no liftings.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {k : Nat}

/-! ## Bounded Levels -/

mutual

/-- Each instance of a declared type that the type `A` goes through has a sort of a level at most
`l`, where the types of the block are named `names` and the variables with a position are those
whose level satisfies `p`. -/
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

/-! ## Liftings Declared -/

mutual

/-- The signature declares the lifting of each declared type that a type of this outline goes
through, at the parameters whose arguments have a position. -/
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

/-- Whether the parameter at the position `l` of `decl` is among those lifted: a uniform parameter
whose position is in `S`.
The variables that a destructor binds have the positions after those of the parameters, which `S`
may hold without lifting them. -/
def TypeDeclaration.liftedAt (decl : TypeDeclaration) (S : List Nat) (l : Nat) : Bool :=
  decide (l ∈ S) && decide (l < decl.uniformScope.length)

theorem TypeDeclaration.liftedAt_iff {decl : TypeDeclaration} {S : List Nat} {l : Nat} :
    decl.liftedAt S l = true ↔ l ∈ S ∧ l < decl.uniformScope.length := by
  simp [TypeDeclaration.liftedAt]

/-- The levels of `F` are bounded: at every instance, each instance of a declared type that a result
of a destructor of `F` goes through has a sort of a level at most that of the block.
It excludes a type whose destructors hold a parameter lifted, or the type itself, below a declared
type of a higher level, which the cumulativity of the universes types.
The lifting of this declared type is in a sort of at least its level, while the destructors of the
lifting of `F` are of the sort of this lifting, whose level is that of the block joined to those of
the motives alone.
RFC: `\mathsf{bounded}_D` -/
def TypeDeclaration.LiftingLevels (sig : Signature) (decl : TypeDeclaration) (F : Name)
    (S : List Nat) : Prop :=
  ∀ T ∈ decl.codataTypes, T.name = F → ∀ I,
    (T.body I).LevelsBelow sig decl.names (decl.liftedAt S) (decl.sort I).level

/-- The results of the destructors of `F` have one outline each, the same at every instance.
It excludes a type whose destructors hold a parameter at some instances only, since the lifting has
the same destructors, those whose results have a position, at every instance.
The instances that the constraint excludes count, since the lifting is defined at them too.
RFC: `\mathsf{outlined}_D` -/
def TypeDeclaration.UniformResults (decl : TypeDeclaration) (F : Name) : Prop :=
  ∀ T ∈ decl.codataTypes, T.name = F → ∀ I J, (T.body I).outline = (T.body J).outline

/-- The signature declares the liftings of the results of the destructors of `F`: at each admissible
instance, the lifting of each declared type that one of them goes through.
It excludes a signature that declares `F` and not the lifting of a type below which its destructors
hold a parameter lifted or the type itself, since the lifting of a result is an instance of this
lifting, which only the signature gives.
RFC: `\mathsf{declared}_D` -/
def TypeDeclaration.LiftingsDeclared (sig : Signature) (decl : TypeDeclaration) (F : Name)
    (S : List Nat) : Prop :=
  ∀ T ∈ decl.codataTypes, T.name = F → ∀ I, decl.constraint I →
    Outline.AllDeclared sig decl.names (decl.liftedAt S) (T.body I).outline

end Sic.Core
