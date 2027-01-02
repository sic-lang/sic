module

public import Sic.Core.Lifting.Outline
import Sic.Core.Substitution.Levels

/-!
# Conditions of the Liftings

This module defines three conditions under which a liftable codata type has a lifting: its levels
are bounded, as annex 15 of RFC 36 states it, its destructors are uniform over the instances of its
declaration, and the signature declares the liftings of their results.
The first two are premises of the formation of a block of codata types, in `Sic.Core.Typing`.
The RFC has the first one as a premise too, while the representation of the declarations alone needs
the second.
The third is a hypothesis of the existence of the lifting in this signature, and holds in an
extension of it by liftings alone, as `Sic.Core.WfSig.exists_liftingExtension` shows.
A type goes through an instance of a declared type out of the block when it has a position below
this instance, of a type of the block or of a parameter lifted.
Each condition reads the declared types and the positions of their arguments, and supposes no
lifting of a result.

The RFC bounds the levels of one type of a block at a set of parameters, which the formation takes
to be those that this type marks as strictly positive, and quantifies over the instances that a
result goes through.
The condition here bounds the levels of every type of the block, each at the parameters that this
type marks, and follows each result down to the positions of this result.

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
def Term.LevelsBounded (sig : Signature) (names : List Name) (p : Nat → Bool) (l : Level k) :
    {Γ : Scope} → Term k Γ → Prop
  | _, .inst D qs ls ps as => D ∉ names →
      (Outline.allPlain names p as.outline = false →
        ∀ decl, .typeDeclaration decl ∈ sig → D ∈ decl.names → ∀ hI : decl.AsMany qs ls ps,
          hI.sort.level ≤ l) ∧ as.LevelsBounded sig names p l
  | _, _ => True

/-- Each of the arguments `ā` satisfies `Term.LevelsBounded`. -/
def InstanceArgs.LevelsBounded (sig : Signature) (names : List Name) (p : Nat → Bool)
    (l : Level k) : {Γ Δ : Scope} → InstanceArgs k Γ Δ → Prop
  | _, _, .nil => True
  | _, _, .snoc as B => B.LevelsBounded sig names p l ∧ as.LevelsBounded sig names p l

end

/-- The result of each destructor of `d̄` satisfies `Term.LevelsBounded`. -/
def Destructors.LevelsBounded (sig : Signature) (names : List Name) (p : Nat → Bool) (l : Level k) :
    {Γ : Scope} → {ns : List Name} → Destructors k Γ ns → Prop
  | _, _, .nil => True
  | _, _, .cons _ _ _ _ _ B _ _ ds =>
    B.LevelsBounded sig names p l ∧ ds.LevelsBounded sig names p l

mutual

theorem Term.LevelsBounded.mono {sig : Signature} {names : List Name}
    {p : Nat → Bool} {l l' : Level k} (hl : l ≤ l') :
    {Γ : Scope} → {A : Term k Γ} → A.LevelsBounded sig names p l → A.LevelsBounded sig names p l'
  | _, .inst D qs ls ps as, h => by
    simp only [Term.LevelsBounded] at h ⊢
    exact fun hD => ⟨fun ho decl hd hn hI ρ =>
      Nat.le_trans ((h hD).1 ho decl hd hn hI ρ) (hl ρ),
      (h hD).2.mono hl⟩
  | _, .var .., _ | _, .sort _, _ | _, .const .., _ | _, .ctor .., _ | _, .recursor .., _
  | _, .obs .., _ | _, .corec .., _ | _, .equality .., _ | _, .refl .., _ | _, .transp .., _
  | _, .propExt .., _ | _, .proj .., _ | _, .coind .., _ => by
    simp only [Term.LevelsBounded]

theorem InstanceArgs.LevelsBounded.mono {sig : Signature} {names : List Name}
    {p : Nat → Bool} {l l' : Level k} (hl : l ≤ l') :
    {Γ Δ : Scope} → {as : InstanceArgs k Γ Δ} → as.LevelsBounded sig names p l →
      as.LevelsBounded sig names p l'
  | _, _, .nil, _ => by simp only [InstanceArgs.LevelsBounded]
  | _, _, .snoc _ _, h => by
    simp only [InstanceArgs.LevelsBounded] at h ⊢
    exact ⟨h.1.mono hl, h.2.mono hl⟩

end

theorem Destructors.LevelsBounded.mono {sig : Signature} {names : List Name}
    {p : Nat → Bool} {l l' : Level k} (hl : l ≤ l') :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors k Γ ns} → ds.LevelsBounded sig names p l →
      ds.LevelsBounded sig names p l'
  | _, _, .nil, _ => trivial
  | _, _, .cons .., h => ⟨h.1.mono hl, Destructors.LevelsBounded.mono hl h.2⟩

mutual

theorem Term.LevelsBounded.substLevels {k' : Nat} {sig : Signature} {names : List Name}
    {p : Nat → Bool} {l : Level k} (L : Fin k → Level k') :
    {Γ : Scope} → {A : Term k Γ} → A.LevelsBounded sig names p l →
      (A.substLevels L).LevelsBounded sig names p (l.subst L)
  | _, .inst D qs ls ps as, h => by
    simp only [Term.substLevels, Term.LevelsBounded] at h ⊢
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
    simp only [Term.substLevels, Term.LevelsBounded]

theorem InstanceArgs.LevelsBounded.substLevels {k' : Nat} {sig : Signature} {names : List Name}
    {p : Nat → Bool} {l : Level k} (L : Fin k → Level k') :
    {Γ Δ : Scope} → {as : InstanceArgs k Γ Δ} → as.LevelsBounded sig names p l →
      (as.substLevels L).LevelsBounded sig names p (l.subst L)
  | _, _, .nil, _ => trivial
  | _, _, .snoc _ _, h => by
    simp only [InstanceArgs.substLevels, InstanceArgs.LevelsBounded] at h ⊢
    exact ⟨h.1.substLevels L, h.2.substLevels L⟩

end

theorem Destructors.LevelsBounded.substLevels {k' : Nat} {sig : Signature} {names : List Name}
    {p : Nat → Bool} {l : Level k} (L : Fin k → Level k') :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors k Γ ns} → ds.LevelsBounded sig names p l →
      (ds.substLevels L).LevelsBounded sig names p (l.subst L)
  | _, _, .nil, _ => trivial
  | _, _, .cons .., h => ⟨h.1.substLevels L, Destructors.LevelsBounded.substLevels L h.2⟩

mutual

/-- A type whose outline has no position satisfies `Term.LevelsBounded`. -/
theorem Term.LevelsBounded.of_plain {sig : Signature} {names : List Name} {p : Nat → Bool}
    {l : Level k} : {Γ : Scope} → (A : Term k Γ) → A.outline.isPlain names p = true →
      A.LevelsBounded sig names p l
  | _, .inst D _ _ _ as, h => by
    simp only [Term.outline, Outline.isPlain, Bool.and_eq_true] at h
    simp only [Term.LevelsBounded]
    exact fun _ => ⟨fun h' => (nomatch h.2.symm.trans h'),
      InstanceArgs.LevelsBounded.of_plain as h.2⟩
  | _, .var .., _ | _, .sort _, _ | _, .const .., _ | _, .ctor .., _ | _, .recursor .., _
  | _, .obs .., _ | _, .corec .., _ | _, .equality .., _ | _, .refl .., _ | _, .transp .., _
  | _, .propExt .., _ | _, .proj .., _ | _, .coind .., _ => by simp only [Term.LevelsBounded]

theorem InstanceArgs.LevelsBounded.of_plain {sig : Signature} {names : List Name} {p : Nat → Bool}
    {l : Level k} : {Γ Δ : Scope} → (as : InstanceArgs k Γ Δ) →
      Outline.allPlain names p as.outline = true → as.LevelsBounded sig names p l
  | _, _, .nil, _ => by simp only [InstanceArgs.LevelsBounded]
  | _, _, .snoc as B, h => by
    simp only [InstanceArgs.outline, Outline.allPlain, Bool.and_eq_true] at h
    simp only [InstanceArgs.LevelsBounded]
    exact ⟨Term.LevelsBounded.of_plain B h.1, InstanceArgs.LevelsBounded.of_plain as h.2⟩

end

/-- An instance of a type of the block satisfies `Term.LevelsBounded`. -/
theorem Term.LevelsBounded.of_mem {sig : Signature} {names : List Name} {p : Nat → Bool}
    {l : Level k} {Γ : Scope} {A : Term k Γ} {D : Name} {a b c : Nat} {Δ : Scope}
    {os : List Outline} (h : A.outline = .inst D a b c Δ os) (hD : D ∈ names) :
    A.LevelsBounded sig names p l := by
  cases A <;> simp only [Term.outline, Outline.inst.injEq, reduceCtorEq] at h
  simp only [Term.LevelsBounded]
  exact fun h' => absurd (h.1 ▸ hD) h'

theorem InstanceArgs.LevelsBounded.withVarying {sig : Signature} {names : List Name}
    {p : Nat → Bool} {l : Level k} {Γ : Scope} : {n : Nat} → {Δ : Scope} →
    {as : InstanceArgs k Γ Δ} → {bs : Args k Γ (List.replicate n ⟨.zero, .zero⟩)} →
    as.LevelsBounded sig names p l → Outline.allPlain names p bs.outline = true →
      (as.withVarying bs).LevelsBounded sig names p l
  | 0, _, _, .nil, h, _ => h
  | n + 1, Δ, as, .cons B bs, h, hb => by
    simp only [Args.outline, Outline.allPlain, Bool.and_eq_true] at hb
    exact InstanceArgs.LevelsBounded.withVarying (n := n) (Δ := .var :: Δ)
      (as := .snoc (e := .var) as B) (by
        simp only [InstanceArgs.LevelsBounded]
        exact ⟨Term.LevelsBounded.of_plain B hb.1, h⟩) hb.2

theorem Term.LevelsBounded.cast {sig : Signature} {names : List Name} {p : Nat → Bool} {l : Level k}
    {Γ₁ Γ₂ : Scope} (h : Γ₁ = Γ₂) {B : Term k Γ₁} (hB : B.LevelsBounded sig names p l) :
    (h ▸ B : Term k Γ₂).LevelsBounded sig names p l := by
  subst h
  exact hB

theorem Term.LevelsBounded.cast_extend {sig : Signature} {names : List Name} {p : Nat → Bool}
    {l : Level k} {Γ : Scope} {n m : Nat} (h : n = m) {B : Term k (Γ.extend n)}
    (hB : B.LevelsBounded sig names p l) :
    (h ▸ B : Term k (Γ.extend m)).LevelsBounded sig names p l := by
  subst h
  exact hB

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

mutual

theorem Outline.Declared.mono {sig sig' : Signature} (hs : sig ⊆ sig') {names : List Name}
    {p : Nat → Bool} : {o : Outline} → o.Declared sig names p → o.Declared sig' names p
  | .inst .., h => by
    simp only [Outline.Declared] at h ⊢
    exact fun hD => ⟨fun hA =>
      let ⟨decl, ns, body, hd, hn, hL⟩ := (h hD).1 hA
      ⟨decl, ns, body, hs hd, hn, hs hL⟩, Outline.AllDeclared.mono hs (h hD).2⟩
  | .var .., _ | .other, _ => by simp only [Outline.Declared]

theorem Outline.AllDeclared.mono {sig sig' : Signature} (hs : sig ⊆ sig') {names : List Name}
    {p : Nat → Bool} :
    {os : List Outline} → Outline.AllDeclared sig names p os → Outline.AllDeclared sig' names p os
  | [], _ => by simp only [Outline.AllDeclared]
  | _ :: _, h => by
    simp only [Outline.AllDeclared] at h ⊢
    exact ⟨h.1.mono hs, Outline.AllDeclared.mono hs h.2⟩

end

/-! ## Conditions of a Type Declaration -/

/-- The levels of the types of the block are bounded: at every instance, each instance of a
declared type that a result of a destructor of one of them goes through, where the parameters that
this type marks as strictly positive have a position, has a sort of a level at most that of the
block.
It excludes a type whose destructors hold such a parameter, or a type of the block, below a declared
type of a higher level, which the cumulativity of the universes types.
The lifting of this declared type is in a sort of at least its level, while the destructors of the
lifting of the type are of the sort of this lifting, whose level is that of the block joined to
those of the motives alone.
The instances that the constraint excludes count, since the lifting is defined at them too.
The marks count at the positions of the parameters alone, since the variables that a destructor
binds have the positions after them.
RFC: `\mathsf{bounded}_D` -/
def TypeDeclaration.LevelsBounded (sig : Signature) (decl : TypeDeclaration) : Prop :=
  ∀ T ∈ decl.codataTypes, ∀ I, (T.body I).LevelsBounded sig decl.names
    (fun l => T.positive l && decide (l < decl.scope.length)) (decl.sort I).level

/-- The results of the destructors of each type of the block have one outline each, the same at
every instance, and these destructors the same numbers of arguments.
It excludes a type whose destructors hold a parameter at some instances only, or under arguments at
some instances only, since the lifting has the same destructors, those whose results have a
position, at every instance, and is a type like any other, which may be lifted in turn.
The instances that the constraint excludes count, since the lifting is defined at them too.
The representation of the declarations needs it, since it gives the destructors apart at each
instance: a declaration of RFC 36 is one expression over its variables, which has the same
arguments and the same outlines at all of them, so that no rule of the RFC asks it. -/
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

/-- The signature declares the liftings of the results of the destructors of `F`: at each admissible
instance, the lifting of each declared type that one of them goes through.
It excludes a signature that declares `F` and not the lifting of a type below which its destructors
hold a parameter lifted or the type itself, since the lifting of a result is an instance of this
lifting, which only the signature gives.
No rule makes a signature declare a lifting, and `Sic.Core.WfSig.exists_liftingExtension` extends it
by those that it lacks. -/
def TypeDeclaration.LiftingsDeclared (sig : Signature) (decl : TypeDeclaration) (F : Name)
    (S : List Nat) : Prop :=
  ∀ T ∈ decl.codataTypes, T.name = F → ∀ I, decl.constraint I →
    Outline.AllDeclared sig decl.names (decl.liftedAt S) (T.body I).outline

end Sic.Core
