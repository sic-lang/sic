module

public import Sic.Core.Erasure.Results
public import Sic.Core.Resumption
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
corecursor the resumption of its result: the number of the entries of the state that each of its
positions resumes, through the maps of the codata types that hold them.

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

mutual

/-- `ϰ`: the resumption of a branch of a corecursor of the target language.
RFC: `\mathsf{syntax}_\varkappa` -/
inductive Resumption where
  /-- `⊥`: the result of the destructor of the branch has no position. -/
  | none
  /-- `n`: the branch resumes a state of `n` entries, which it unpacks from the new state that its
  position packs. -/
  | unpack (n : Nat)
  /-- `↯ₙ`: the branch resumes a state of `n` entries that the erasure erases, the corecursor having
  a grade in the erased set, so that its new state is not read. -/
  | erased (n : Nat)
  /-- The result is an instance of the type at the index `j` of a block of codata types that has a
  map, whose positions an observation of it resumes by the resumption of the result of its
  destructor. -/
  | codata (ks : ResumptionCases) (j : Nat)
  /-- The result is an instance of the type at the index `j` of a block of data types that has a
  map, whose constructors resume the positions of their fields by their resumptions. -/
  | data (ks : ResumptionCtors) (j : Nat)
  /-- An instance of the type at the index `j` of the block of a map around it, below `i` other
  maps, which this map resumes by itself. -/
  | self (i j : Nat)
  /-- The branch of a corecursor without state of a nested result resumes the same corecursor, its
  field rebound to the value that the position `next` holds: the result of a recursive destructor of
  the lifting, at the observation of the field. -/
  | rebind

/-- The resumptions of the results of the destructors of a block of codata types that has a map, in
the order of the block: each destructor with the index of its type in the block and its multiplicity
at run time. -/
inductive ResumptionCases where
  /-- No destructor. -/
  | nil
  /-- A destructor of the type at the index `j`, of the multiplicity `ρ` at run time, whose result
  has the resumption `ϰ`, and the destructors after it. -/
  | cons (j : Nat) (ρ : Multiplicity) (ϰ : Resumption) (ks : ResumptionCases)

/-- The resumptions of the fields of the constructors of a block of data types that has a map, in
the order of the block: each constructor with the index of its type in the block. -/
inductive ResumptionCtors where
  /-- No constructor. -/
  | nil
  /-- A constructor of the type at the index `j`, whose fields have the resumptions `fs`, and the
  constructors after it. -/
  | cons (j : Nat) (fs : ResumptionFields) (ks : ResumptionCtors)

/-- The resumptions of the fields of a constructor, in order, each with its multiplicity at run
time. -/
inductive ResumptionFields where
  /-- No field. -/
  | nil
  /-- A field of the multiplicity `ρ` at run time, whose type has the resumption `ϰ`, and the fields
  after it. -/
  | cons (ρ : Multiplicity) (ϰ : Resumption) (fs : ResumptionFields)

end

/-- The index of the type and the resumptions of the fields of the constructor `i`. -/
def ResumptionCtors.get : ResumptionCtors → Nat → Option (Nat × ResumptionFields)
  | .nil, _ => none
  | .cons j fs _, 0 => some (j, fs)
  | .cons _ _ ks, i + 1 => ks.get i

/-- The multiplicity at run time and the resumption of the field `l`. -/
def ResumptionFields.get : ResumptionFields → Nat → Option (Multiplicity × Resumption)
  | .nil, _ => none
  | .cons ρ ϰ _, 0 => some (ρ, ϰ)
  | .cons _ _ fs, l + 1 => fs.get l

/-- The index of the type, the multiplicity at run time and the resumption of the result of the
destructor of the case `i`. -/
def ResumptionCases.get : ResumptionCases → Nat → Option (Nat × Multiplicity × Resumption)
  | .nil, _ => none
  | .cons j ρ ϰ _, 0 => some (j, ρ, ϰ)
  | .cons _ _ _ ks, i + 1 => ks.get i

/-- The resumption of a position that holds a type of the block of the corecursor, which resumes a
state: the only resumptions that may end in a term already built. -/
inductive Resumption.IsLeaf : Resumption → Prop where
  /-- A state of `n` entries, which the branch unpacks. -/
  | unpack (n : Nat) : Resumption.IsLeaf (.unpack n)
  /-- A state of `n` entries that the erasure erases. -/
  | erased (n : Nat) : Resumption.IsLeaf (.erased n)

mutual

/-- The resumption `ϰ` of a field of a constructor, or of the result of a destructor, of a block
that has a map, read out of this map: each type of the block in `ϰ`, at every depth, is resumed by
its map in `maps`, and the types of the blocks of the maps around are one map nearer, where `d`
counts the maps of `ϰ` itself that have been crossed.
The maps `maps` are placed at every depth as they are, so that they must hold no type of the block
of a map around them. -/
def Resumption.unfold (maps : Nat → Resumption) (ϰ : Resumption) (d : Nat := 0) : Resumption :=
  match ϰ with
  | .none => .none
  | .unpack n => .unpack n
  | .erased n => .erased n
  | .codata ks j => .codata (ResumptionCases.unfold maps ks (d + 1)) j
  | .data ks j => .data (ResumptionCtors.unfold maps ks (d + 1)) j
  | .self i j => if i < d then .self i j else if i = d then maps j else .self (i - 1) j
  | .rebind => .rebind

/-- `Resumption.unfold` of the result of each destructor. -/
def ResumptionCases.unfold (maps : Nat → Resumption) (ks : ResumptionCases) (d : Nat) :
    ResumptionCases :=
  match ks with
  | .nil => .nil
  | .cons j ρ ϰ ks => .cons j ρ (Resumption.unfold maps ϰ d) (ResumptionCases.unfold maps ks d)

/-- `Resumption.unfold` of the fields of each constructor. -/
def ResumptionCtors.unfold (maps : Nat → Resumption) (ks : ResumptionCtors) (d : Nat) :
    ResumptionCtors :=
  match ks with
  | .nil => .nil
  | .cons j fs ks => .cons j (ResumptionFields.unfold maps fs d) (ResumptionCtors.unfold maps ks d)

/-- `Resumption.unfold` of each field. -/
def ResumptionFields.unfold (maps : Nat → Resumption) (fs : ResumptionFields) (d : Nat) :
    ResumptionFields :=
  match fs with
  | .nil => .nil
  | .cons ρ ϰ fs => .cons ρ (Resumption.unfold maps ϰ d) (ResumptionFields.unfold maps fs d)

end

theorem ResumptionCases.get_unfold (maps : Nat → Resumption) (d : Nat) :
    (ks : ResumptionCases) → (i : Nat) →
      (ks.unfold maps d).get i = (ks.get i).map fun x => (x.1, x.2.1, x.2.2.unfold maps d)
  | .nil, _ => rfl
  | .cons _ _ _ _, 0 => rfl
  | .cons _ _ _ ks, i + 1 => ks.get_unfold maps d i

theorem ResumptionCtors.get_unfold (maps : Nat → Resumption) (d : Nat) :
    (ks : ResumptionCtors) → (i : Nat) →
      (ks.unfold maps d).get i = (ks.get i).map fun x => (x.1, x.2.unfold maps d)
  | .nil, _ => rfl
  | .cons _ _ _, 0 => rfl
  | .cons _ _ ks, i + 1 => ks.get_unfold maps d i

theorem ResumptionFields.get_unfold (maps : Nat → Resumption) (d : Nat) :
    (fs : ResumptionFields) → (l : Nat) →
      (fs.unfold maps d).get l = (fs.get l).map fun x => (x.1, x.2.unfold maps d)
  | .nil, _ => rfl
  | .cons _ _ _, 0 => rfl
  | .cons _ _ fs, l + 1 => fs.get_unfold maps d l

mutual

/-- `factor(ϰ)`: the factor of a resumption, the multiplicity of the closures of the corecursor that
the resumption of a value builds when the value is used once: `0` without position, `1` at a
position, and through a map the meet over the destructors of the type of their multiplicities times
the factors of their results, `0` without destructor.
Through a map of a data type, it is the meet over the constructors of the type of the sums over
their fields of their multiplicities times their factors, `0` without constructor.
It is `ω` at a type of the block of a map around it.
A rebound corecursor of a nested result, which each recursive observation resumes again, has the
factor `ω`. -/
def Resumption.factor : Resumption → Multiplicity
  | .none => .zero
  | .unpack _ | .erased _ => .one
  | .codata ks j => (ResumptionCases.factor j ks).getD .zero
  | .data ks j => (ResumptionCtors.factor j ks).getD .zero
  | .self _ _ | .rebind => .omega

/-- The meet over the destructors of the type at the index `j` of their multiplicities times the
factors of their results, none without destructor. -/
def ResumptionCases.factor (j : Nat) : ResumptionCases → Option Multiplicity
  | .nil => none
  | .cons j' ρ ϰ ks =>
    if j' = j then some (match ResumptionCases.factor j ks with
      | none => ρ * ϰ.factor
      | some π => (ρ * ϰ.factor) ⊓ π)
    else ResumptionCases.factor j ks

/-- The meet over the constructors of the type at the index `j` of the sums over their fields of
their multiplicities times their factors, none without constructor. -/
def ResumptionCtors.factor (j : Nat) : ResumptionCtors → Option Multiplicity
  | .nil => none
  | .cons j' fs ks =>
    if j' = j then some (match ResumptionCtors.factor j ks with
      | none => ResumptionFields.factor fs
      | some π => ResumptionFields.factor fs ⊓ π)
    else ResumptionCtors.factor j ks

/-- The sum over the fields of their multiplicities times their factors. -/
def ResumptionFields.factor : ResumptionFields → Multiplicity
  | .nil => .zero
  | .cons ρ ϰ fs => ρ * ϰ.factor + ResumptionFields.factor fs

end

/-- Through a map, the resumption of the result of each destructor, or of each field, is
well-formed, and a destructor of the multiplicity `0` at run time, which the run never observes, or
a field of this multiplicity, which the run never reads, resumes no position. -/
inductive Resumption.Wf : Resumption → Prop where
  /-- A resumption that does not go through a map. -/
  | leaf {ϰ : Resumption} (h : ∀ ks j, ϰ ≠ .codata ks j) (hd : ∀ ks j, ϰ ≠ .data ks j) :
      Resumption.Wf ϰ
  /-- Through a map of a codata type, the result of each destructor of which has a well-formed
  resumption, none when its multiplicity is `0`. -/
  | codata {ks : ResumptionCases} {j : Nat}
      (hz : ∀ i j' ρ ϰ, ks.get i = some (j', ρ, ϰ) → ρ = .zero → ϰ = .none)
      (h : ∀ i j' ρ ϰ, ks.get i = some (j', ρ, ϰ) → Resumption.Wf ϰ) :
      Resumption.Wf (.codata ks j)
  /-- Through a map of a data type, each field of which has a well-formed resumption, none when its
  multiplicity is `0`. -/
  | data {ks : ResumptionCtors} {j : Nat}
      (hz : ∀ i j' fs, ks.get i = some (j', fs) → ∀ l ρ ϰ, fs.get l = some (ρ, ϰ) →
        ρ = .zero → ϰ = .none)
      (h : ∀ i j' fs, ks.get i = some (j', fs) → ∀ l ρ ϰ, fs.get l = some (ρ, ϰ) →
        Resumption.Wf ϰ) :
      Resumption.Wf (.data ks j)

/-- The destructors of the type at the index `j` of a map of a codata type have a meet, below each
of them. -/
theorem ResumptionCases.factor_le_get : (ks : ResumptionCases) → {i j : Nat} →
    {ρ : Multiplicity} → {ϰ : Resumption} → ks.get i = some (j, ρ, ϰ) →
      ∃ m, ResumptionCases.factor j ks = some m ∧ m ≤ ρ * ϰ.factor
  | .nil, _, _, _, _, h => nomatch h
  | .cons j' ρ' ϰ' ks, 0, j, _, _, h => by
    simp only [ResumptionCases.get, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp only [ResumptionCases.factor, ↓reduceIte]
    cases ResumptionCases.factor j' ks with
    | none => exact ⟨_, rfl, Multiplicity.le_refl' _⟩
    | some π => exact ⟨_, rfl, (by decide : ∀ a b : Multiplicity, a ⊓ b ≤ a) _ _⟩
  | .cons j' ρ' ϰ' ks, i + 1, j, _, _, h => by
    obtain ⟨m, hm, hle⟩ := ks.factor_le_get (i := i) h
    simp only [ResumptionCases.factor]
    split
    · subst j'
      rw [hm]
      exact ⟨_, rfl, Multiplicity.le_trans' _ _ _
        ((by decide : ∀ a b : Multiplicity, a ⊓ b ≤ b) _ _) hle⟩
    · exact ⟨m, hm, hle⟩

/-- The constructors of the type at the index `j` of a map of a data type have a meet, below each
of them. -/
theorem ResumptionCtors.factor_le_get : (ks : ResumptionCtors) → {i j : Nat} →
    {fs : ResumptionFields} → ks.get i = some (j, fs) →
      ∃ m, ResumptionCtors.factor j ks = some m ∧ m ≤ fs.factor
  | .nil, _, _, _, h => nomatch h
  | .cons j' fs' ks, 0, j, _, h => by
    simp only [ResumptionCtors.get, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [ResumptionCtors.factor, ↓reduceIte]
    cases ResumptionCtors.factor j' ks with
    | none => exact ⟨_, rfl, Multiplicity.le_refl' _⟩
    | some π => exact ⟨_, rfl, (by decide : ∀ a b : Multiplicity, a ⊓ b ≤ a) _ _⟩
  | .cons j' fs' ks, i + 1, j, _, h => by
    obtain ⟨m, hm, hle⟩ := ks.factor_le_get (i := i) h
    simp only [ResumptionCtors.factor]
    split
    · subst j'
      rw [hm]
      exact ⟨_, rfl, Multiplicity.le_trans' _ _ _
        ((by decide : ∀ a b : Multiplicity, a ⊓ b ≤ b) _ _) hle⟩
    · exact ⟨m, hm, hle⟩

/-- Each field of a constructor whose fields sum to the factor `0` has the factor `0`, times its
multiplicity. -/
theorem ResumptionFields.mul_factor_eq_zero_of_get : (fs : ResumptionFields) → {l : Nat} →
    {ρ : Multiplicity} → {ϰ : Resumption} → fs.factor = .zero → fs.get l = some (ρ, ϰ) →
      ρ * ϰ.factor = .zero
  | .nil, _, _, _, _, h => nomatch h
  | .cons ρ' ϰ' fs, l, ρ, ϰ, h0, h => by
    have h0' := (by decide : ∀ a b : Multiplicity, a + b = .zero → a = .zero ∧ b = .zero) _ _ h0
    cases l with
    | zero =>
      simp only [ResumptionFields.get, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact h0'.1
    | succ l => exact fs.mul_factor_eq_zero_of_get h0'.2 h

/-- A well-formed map of a data type is well-formed at each type of its block. -/
theorem Resumption.Wf.data_at {ks : ResumptionCtors} {j : Nat} (hk : (Resumption.data ks j).Wf)
    (j' : Nat) : (Resumption.data ks j').Wf := by
  cases hk with
  | leaf _ hd => exact (hd _ _ rfl).elim
  | data hz hs => exact .data hz hs

/-- A well-formed resumption is well-formed once unfolded, when the map of each type of the block
is. -/
theorem Resumption.Wf.unfold {maps : Nat → Resumption} (hm : ∀ j, (maps j).Wf) {ϰ : Resumption}
    (h : ϰ.Wf) (d : Nat := 0) : (ϰ.unfold maps d).Wf := by
  induction h generalizing d with
  | @leaf ϰ h hd =>
    cases ϰ with
    | codata ks j => exact (h ks j rfl).elim
    | data ks j => exact (hd ks j rfl).elim
    | self i j =>
      simp only [Resumption.unfold]
      split
      · exact .leaf nofun nofun
      · split
        · exact hm j
        · exact .leaf nofun nofun
    | none | unpack _ | erased _ | rebind => exact .leaf nofun nofun
  | codata hz _ ih =>
    refine .codata (fun i j ρ ϰ hi hρ => ?_) (fun i j ρ ϰ hi => ?_) <;>
      rw [ResumptionCases.get_unfold] at hi <;>
      obtain ⟨⟨_, _, ϰ'⟩, hi', he⟩ := Option.map_eq_some_iff.1 hi <;> cases he
    · rw [hz _ _ _ _ hi' hρ]
      rfl
    · exact ih _ _ _ _ hi' _
  | data hz _ ih =>
    refine .data (fun i j fs hi l ρ ϰ hl hρ => ?_) (fun i j fs hi l ρ ϰ hl => ?_) <;>
      rw [ResumptionCtors.get_unfold] at hi <;>
      obtain ⟨⟨_, fs'⟩, hi', he⟩ := Option.map_eq_some_iff.1 hi <;> cases he <;>
      rw [ResumptionFields.get_unfold] at hl <;>
      obtain ⟨⟨_, ϰ'⟩, hl', he⟩ := Option.map_eq_some_iff.1 hl <;> cases he
    · rw [hz _ _ _ hi' _ _ _ hl' hρ]
      rfl
    · exact ih _ _ _ hi' _ _ _ hl' _

/-- The meet of a multiplicity and of an optional one, none for the empty meet, grows with both. -/
theorem ResumptionCases.meet_rel {a b : Multiplicity} (h : a ≤ b) {o₁ o₂ : Option Multiplicity} :
    Option.Rel (· ≤ ·) o₁ o₂ → Option.Rel (· ≤ ·)
      (some (match o₁ with | none => a | some π => a ⊓ π))
      (some (match o₂ with | none => b | some π => b ⊓ π)) := fun ho => by
  cases ho with
  | none => exact .some h
  | some h' =>
    exact .some
      ((by decide : ∀ a b c e : Multiplicity, a ≤ b → c ≤ e → a ⊓ c ≤ b ⊓ e) _ _ _ _ h h')

mutual

/-- The factor of a resumption is below that of its unfolding, since a type of the block has the
least one and the factor of a map grows with those of its results or of its fields. -/
theorem Resumption.factor_le_unfold (maps : Nat → Resumption) :
    (ϰ : Resumption) → (d : Nat := 0) → ϰ.factor ≤ (ϰ.unfold maps d).factor
  | .self _ _, _ => (by decide : ∀ f : Multiplicity, .omega ≤ f) _
  | .none, _ | .unpack _, _ | .erased _, _ | .rebind, _ => Multiplicity.le_refl' _
  | .codata ks j, d => by
    have h := ks.factor_le_unfold maps (d + 1) j
    simp only [Resumption.factor, Resumption.unfold]
    revert h
    cases ks.factor j <;> cases (ks.unfold maps (d + 1)).factor j <;> intro h <;> cases h
    · exact Multiplicity.le_refl' _
    · assumption
  | .data ks j, d => by
    have h := ks.factor_le_unfold maps (d + 1) j
    simp only [Resumption.factor, Resumption.unfold]
    revert h
    cases ks.factor j <;> cases (ks.unfold maps (d + 1)).factor j <;> intro h <;> cases h
    · exact Multiplicity.le_refl' _
    · assumption

theorem ResumptionCases.factor_le_unfold (maps : Nat → Resumption) (d j : Nat) :
    (ks : ResumptionCases) → Option.Rel (· ≤ ·) (ks.factor j) ((ks.unfold maps d).factor j)
  | .nil => .none
  | .cons j' ρ ϰ ks => by
    have hϰ := (by decide : ∀ a b c : Multiplicity, b ≤ c → a * b ≤ a * c) ρ _ _
      (ϰ.factor_le_unfold maps d)
    have hks := ks.factor_le_unfold maps d j
    simp only [ResumptionCases.factor, ResumptionCases.unfold]
    split
    · exact ResumptionCases.meet_rel hϰ hks
    · exact hks

theorem ResumptionCtors.factor_le_unfold (maps : Nat → Resumption) (d j : Nat) :
    (ks : ResumptionCtors) → Option.Rel (· ≤ ·) (ks.factor j) ((ks.unfold maps d).factor j)
  | .nil => .none
  | .cons j' fs ks => by
    have hks := ks.factor_le_unfold maps d j
    simp only [ResumptionCtors.factor, ResumptionCtors.unfold]
    split
    · exact ResumptionCases.meet_rel (fs.factor_le_unfold maps d) hks
    · exact hks

theorem ResumptionFields.factor_le_unfold (maps : Nat → Resumption) (d : Nat) :
    (fs : ResumptionFields) → fs.factor ≤ (fs.unfold maps d).factor
  | .nil => Multiplicity.le_refl' _
  | .cons ρ ϰ fs =>
    (by decide : ∀ r a b c e : Multiplicity, a ≤ b → c ≤ e → r * a + c ≤ r * b + e) ρ _ _ _ _
      (ϰ.factor_le_unfold maps d) (fs.factor_le_unfold maps d)

end

/-- A well-formed map of a codata type is well-formed at each type of its block. -/
theorem Resumption.Wf.codata_at {ks : ResumptionCases} {j : Nat}
    (hk : (Resumption.codata ks j).Wf) (j' : Nat) : (Resumption.codata ks j').Wf := by
  cases hk with
  | leaf h _ => exact (h _ _ rfl).elim
  | codata hz hs => exact .codata hz hs

/-- The result of each destructor of the type of a well-formed resumption through a map of a codata
type has a well-formed resumption once unfolded, of a factor above that of the map. -/
theorem Resumption.Wf.codata_case {ks : ResumptionCases} {i j : Nat} {ρ : Multiplicity}
    {ϰ : Resumption} (hk : (Resumption.codata ks j).Wf) (hi : ks.get i = some (j, ρ, ϰ)) :
    (Resumption.codata ks j).factor ≤ (ϰ.unfold (.codata ks)).factor ∧
      (ϰ.unfold (.codata ks)).Wf := by
  obtain ⟨hz, hw⟩ : (ρ = .zero → ϰ = .none) ∧ ϰ.Wf := by
    cases hk with
    | leaf h _ => exact (h _ _ rfl).elim
    | codata hz h => exact ⟨hz _ _ _ _ hi, h _ _ _ _ hi⟩
  refine ⟨Multiplicity.le_trans' _ _ _ ?_ (ϰ.factor_le_unfold _), .unfold hk.codata_at hw⟩
  obtain ⟨m, hm, hle⟩ := ks.factor_le_get hi
  simp only [Resumption.factor, hm, Option.getD_some]
  by_cases hρ : ρ = .zero
  · rw [hz hρ, hρ] at hle
    rw [hz hρ]
    exact hle
  · exact (by decide : ∀ m ρ x : Multiplicity, ρ ≠ .zero → m ≤ ρ * x → m ≤ x) _ _ _ hρ hle

/-- Each field of a constructor of the type of a well-formed resumption through a map of a data
type has a well-formed resumption once unfolded, whose factor is above `π` times `ω`, for a `π`
below the factor of the map.
A field of the multiplicity `0` resumes no position, and the fields of a map of the factor `0` have
the factor `0`. -/
theorem Resumption.data_fields {ks : ResumptionCtors} {i j : Nat} {fs : ResumptionFields}
    {π : Multiplicity} (ho : (Resumption.data ks j).Wf) (hπ : π ≤ (Resumption.data ks j).factor)
    (hi : ks.get i = some (j, fs)) (l : Nat) (ρ : Multiplicity) (ϰ : Resumption)
    (hl : fs.get l = some (ρ, ϰ)) :
    (ϰ.unfold (.data ks)).Wf ∧ π * .omega ≤ (ϰ.unfold (.data ks)).factor := by
  have hϰ : ϰ.Wf ∧ (ρ = .zero → ϰ = .none) := by
    cases ho with
    | leaf _ hd => exact (hd _ _ rfl).elim
    | data hz hwf => exact ⟨hwf _ _ _ hi l ρ ϰ hl, hz _ _ _ hi l ρ ϰ hl⟩
  refine ⟨.unfold ho.data_at hϰ.1, ?_⟩
  by_cases hπ0 : π = .zero
  · subst hπ0
    have zero_le : ∀ f : Multiplicity, .zero ≤ f → f = .zero := by decide
    obtain ⟨m, hm, hle⟩ := ks.factor_le_get hi
    simp only [Resumption.factor, hm, Option.getD_some] at hπ
    rw [zero_le _ hπ] at hle
    rcases (by decide : ∀ a b : Multiplicity, a * b = .zero → a = .zero ∨ b = .zero) _ _
      (fs.mul_factor_eq_zero_of_get (zero_le _ hle) hl) with hρ | hf
    · rw [hϰ.2 hρ]
      exact Multiplicity.le_refl' .zero
    · have hle := ϰ.factor_le_unfold (.data ks)
      rw [hf] at hle
      rw [zero_le _ hle]
      exact Multiplicity.le_refl' .zero
  · rw [(by decide : ∀ π : Multiplicity, π ≠ .zero → π * .omega = .omega) π hπ0]
    exact (by decide : ∀ f : Multiplicity, .omega ≤ f) _

mutual

/-- `ϰ₁ ⊑ ϰ₂`: a resumption is less defined than another, itself, for an erased state the
resumption that unpacks a state of as many entries, or through a map, at each destructor. -/
inductive Resumption.LessDefined : Resumption → Resumption → Prop where
  /-- The resumption itself. -/
  | refl (ϰ : Resumption) : Resumption.LessDefined ϰ ϰ
  /-- An erased state of `n` entries, below the state of `n` entries that it erases. -/
  | erased (n : Nat) : Resumption.LessDefined (.erased n) (.unpack n)
  /-- Through a map of a codata type, at each destructor. -/
  | codata {ks₁ ks₂ : ResumptionCases} {j : Nat} (h : ResumptionCases.LessDefined ks₁ ks₂) :
      Resumption.LessDefined (.codata ks₁ j) (.codata ks₂ j)
  /-- Through a map of a data type, at each field. -/
  | data {ks₁ ks₂ : ResumptionCtors} {j : Nat} (h : ResumptionCtors.LessDefined ks₁ ks₂) :
      Resumption.LessDefined (.data ks₁ j) (.data ks₂ j)

/-- The resumptions of the results of the destructors of a map of a codata type are less defined,
one by one, at the same multiplicities. -/
inductive ResumptionCases.LessDefined : ResumptionCases → ResumptionCases → Prop where
  /-- No destructor. -/
  | nil : ResumptionCases.LessDefined .nil .nil
  /-- A destructor, and the destructors after it. -/
  | cons {j : Nat} {ρ : Multiplicity} {ϰ₁ ϰ₂ : Resumption} {ks₁ ks₂ : ResumptionCases}
      (h : Resumption.LessDefined ϰ₁ ϰ₂) (hs : ResumptionCases.LessDefined ks₁ ks₂) :
      ResumptionCases.LessDefined (.cons j ρ ϰ₁ ks₁) (.cons j ρ ϰ₂ ks₂)

/-- The resumptions of the fields of the constructors of a map of a data type are less defined, one
by one, at the same multiplicities. -/
inductive ResumptionCtors.LessDefined : ResumptionCtors → ResumptionCtors → Prop where
  /-- No constructor. -/
  | nil : ResumptionCtors.LessDefined .nil .nil
  /-- A constructor, and the constructors after it. -/
  | cons {j : Nat} {fs₁ fs₂ : ResumptionFields} {ks₁ ks₂ : ResumptionCtors}
      (h : ResumptionFields.LessDefined fs₁ fs₂) (hs : ResumptionCtors.LessDefined ks₁ ks₂) :
      ResumptionCtors.LessDefined (.cons j fs₁ ks₁) (.cons j fs₂ ks₂)

/-- The resumptions of the fields of a constructor are less defined, one by one, at the same
multiplicities. -/
inductive ResumptionFields.LessDefined : ResumptionFields → ResumptionFields → Prop where
  /-- No field. -/
  | nil : ResumptionFields.LessDefined .nil .nil
  /-- A field, and the fields after it. -/
  | cons {ρ : Multiplicity} {ϰ₁ ϰ₂ : Resumption} {fs₁ fs₂ : ResumptionFields}
      (h : Resumption.LessDefined ϰ₁ ϰ₂) (hs : ResumptionFields.LessDefined fs₁ fs₂) :
      ResumptionFields.LessDefined (.cons ρ ϰ₁ fs₁) (.cons ρ ϰ₂ fs₂)

end

/-- The resumption of a branch whose destructor resumes, when it is recursive, a state of `n`
entries, erased when `e` holds. -/
def Resumption.ofArity (e : Bool) : Option Nat → Resumption
  | .none => .none
  | .some n => if e then .erased n else .unpack n

mutual

/-- The resumption of a result of the resumed nesting `ϰ`, where `leaf` gives the resumption of a
position that holds the type of the block at each index.
A destructor of a map whose multiplicity at run time is `0` resumes no position, since the run
never observes it. -/
def ResumedNest.erase (leaf : Nat → Resumption) : ResumedNest → Resumption
  | .plain => .none
  | .direct j => leaf j
  | .codata ds j => .codata (ResumedNestCases.erase leaf ds) j
  | .data cs j => .data (ResumedNestCtors.erase leaf cs) j
  | .self i j => .self i j

/-- The resumptions of the results of the destructors of a map of a codata type of the resumed
nestings `ds`. -/
def ResumedNestCases.erase (leaf : Nat → Resumption) : ResumedNestCases → ResumptionCases
  | .nil => .nil
  | .cons j p ϰ ds =>
    .cons j p.run (if p.run = .zero then .none else ResumedNest.erase leaf ϰ)
      (ResumedNestCases.erase leaf ds)

/-- The resumptions of the fields of the constructors of a map of a data type of the resumed
nestings `cs`. -/
def ResumedNestCtors.erase (leaf : Nat → Resumption) : ResumedNestCtors → ResumptionCtors
  | .nil => .nil
  | .cons j fs cs => .cons j (ResumedNestFields.erase leaf fs) (ResumedNestCtors.erase leaf cs)

/-- The resumptions of the fields of the resumed nestings `fs`: a field whose multiplicity at run
time is `0` resumes no position, since the run never reads it. -/
def ResumedNestFields.erase (leaf : Nat → Resumption) : ResumedNestFields → ResumptionFields
  | .nil => .nil
  | .cons p ϰ fs =>
    .cons p.run (if p.run = .zero then .none else ResumedNest.erase leaf ϰ)
      (ResumedNestFields.erase leaf fs)

end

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
  | .none => .refl _
  | .some n => by
    cases e₂ <;> cases e₁
    · exact .refl _
    · exact absurd (h rfl) (by decide)
    · exact .erased n
    · exact .refl _

mutual

/-- The resumption of a resumed nesting whose positions have less defined resumptions is less
defined. -/
theorem ResumedNest.erase_lessDefined {leaf₁ leaf₂ : Nat → Resumption}
    (h : ∀ j, Resumption.LessDefined (leaf₂ j) (leaf₁ j)) :
    (ϰ : ResumedNest) → Resumption.LessDefined (ϰ.erase leaf₂) (ϰ.erase leaf₁)
  | .plain => .refl _
  | .direct j => h j
  | .codata ds _ => .codata (ResumedNestCases.erase_lessDefined h ds)
  | .data cs _ => .data (ResumedNestCtors.erase_lessDefined h cs)
  | .self _ _ => .refl _

theorem ResumedNestCases.erase_lessDefined {leaf₁ leaf₂ : Nat → Resumption}
    (h : ∀ j, Resumption.LessDefined (leaf₂ j) (leaf₁ j)) :
    (ds : ResumedNestCases) → ResumptionCases.LessDefined (ds.erase leaf₂) (ds.erase leaf₁)
  | .nil => .nil
  | .cons _ p ϰ ds => by
    simp only [ResumedNestCases.erase]
    split
    · exact .cons (.refl _) (ResumedNestCases.erase_lessDefined h ds)
    · exact .cons (ResumedNest.erase_lessDefined h ϰ) (ResumedNestCases.erase_lessDefined h ds)

theorem ResumedNestCtors.erase_lessDefined {leaf₁ leaf₂ : Nat → Resumption}
    (h : ∀ j, Resumption.LessDefined (leaf₂ j) (leaf₁ j)) :
    (cs : ResumedNestCtors) → ResumptionCtors.LessDefined (cs.erase leaf₂) (cs.erase leaf₁)
  | .nil => .nil
  | .cons _ fs cs =>
    .cons (ResumedNestFields.erase_lessDefined h fs) (ResumedNestCtors.erase_lessDefined h cs)

theorem ResumedNestFields.erase_lessDefined {leaf₁ leaf₂ : Nat → Resumption}
    (h : ∀ j, Resumption.LessDefined (leaf₂ j) (leaf₁ j)) :
    (fs : ResumedNestFields) → ResumptionFields.LessDefined (fs.erase leaf₂) (fs.erase leaf₁)
  | .nil => .nil
  | .cons p ϰ fs => by
    simp only [ResumedNestFields.erase]
    split
    · exact .cons (.refl _) (ResumedNestFields.erase_lessDefined h fs)
    · exact .cons (ResumedNest.erase_lessDefined h ϰ) (ResumedNestFields.erase_lessDefined h fs)

end

theorem Resumption.map_erase_lessDefined {leaf₁ leaf₂ : Nat → Resumption}
    (h : ∀ j, Resumption.LessDefined (leaf₂ j) (leaf₁ j)) : (ϰs : List ResumedNest) → ∀ i,
      Resumption.LessDefined ((ϰs.map (·.erase leaf₂)).getD i .none)
        ((ϰs.map (·.erase leaf₁)).getD i .none)
  | [], _ => .refl _
  | ϰ :: _, 0 => ϰ.erase_lessDefined h
  | _ :: ϰs, i + 1 => Resumption.map_erase_lessDefined h ϰs i

theorem Resumption.wf_ofArity (e : Bool) (o : Option Nat) : (Resumption.ofArity e o).Wf := by
  cases o with
  | none => exact .leaf nofun nofun
  | some n => cases e <;> exact .leaf nofun nofun

mutual

/-- The resumption of a resumed nesting is well-formed when the resumption of each position is,
and does not go through a map. -/
theorem ResumedNest.erase_wf {leaf : Nat → Resumption}
    (h : ∀ j ks j', leaf j ≠ .codata ks j') (hd : ∀ j ks j', leaf j ≠ .data ks j') :
    (ϰ : ResumedNest) → (ϰ.erase leaf).Wf
  | .plain => .leaf nofun nofun
  | .direct j => .leaf (h j) (hd j)
  | .codata ds _ =>
    .codata (fun i j ρ ϰ hi => (ResumedNestCases.erase_get h hd ds i j ρ ϰ hi).1)
      (fun i j ρ ϰ hi => (ResumedNestCases.erase_get h hd ds i j ρ ϰ hi).2)
  | .data cs _ =>
    .data (fun i j fs hi l ρ ϰ hl => (ResumedNestCtors.erase_get h hd cs i j fs hi l ρ ϰ hl).1)
      (fun i j fs hi l ρ ϰ hl => (ResumedNestCtors.erase_get h hd cs i j fs hi l ρ ϰ hl).2)
  | .self _ _ => .leaf nofun nofun

theorem ResumedNestCases.erase_get {leaf : Nat → Resumption}
    (h : ∀ j ks j', leaf j ≠ .codata ks j') (hd : ∀ j ks j', leaf j ≠ .data ks j') :
    (ds : ResumedNestCases) → ∀ i j ρ ϰ,
      (ds.erase leaf).get i = some (j, ρ, ϰ) → (ρ = .zero → ϰ = .none) ∧ ϰ.Wf
  | .nil, _, _, _, _, h' => nomatch h'
  | .cons _ _ ϰ' _, 0, _, _, _, h' => by
    simp only [ResumedNestCases.erase, ResumptionCases.get, Option.some.injEq,
      Prod.mk.injEq] at h'
    obtain ⟨-, rfl, rfl⟩ := h'
    split
    · exact ⟨fun _ => rfl, .leaf nofun nofun⟩
    · exact ⟨fun h0 => absurd h0 ‹_›, ResumedNest.erase_wf h hd ϰ'⟩
  | .cons _ _ _ ds, i + 1, j, ρ, ϰ, h' => ResumedNestCases.erase_get h hd ds i j ρ ϰ h'

theorem ResumedNestCtors.erase_get {leaf : Nat → Resumption}
    (h : ∀ j ks j', leaf j ≠ .codata ks j') (hd : ∀ j ks j', leaf j ≠ .data ks j') :
    (cs : ResumedNestCtors) → ∀ i j fs, (cs.erase leaf).get i = some (j, fs) →
      ∀ l ρ ϰ, fs.get l = some (ρ, ϰ) → (ρ = .zero → ϰ = .none) ∧ ϰ.Wf
  | .nil, _, _, _, h' => nomatch h'
  | .cons _ fs' _, 0, _, _, h' => by
    simp only [ResumedNestCtors.erase, ResumptionCtors.get, Option.some.injEq,
      Prod.mk.injEq] at h'
    obtain ⟨-, rfl⟩ := h'
    exact ResumedNestFields.erase_get h hd fs'
  | .cons _ _ cs, i + 1, j, fs, h' => ResumedNestCtors.erase_get h hd cs i j fs h'

theorem ResumedNestFields.erase_get {leaf : Nat → Resumption}
    (h : ∀ j ks j', leaf j ≠ .codata ks j') (hd : ∀ j ks j', leaf j ≠ .data ks j') :
    (fs : ResumedNestFields) → ∀ l ρ ϰ, (fs.erase leaf).get l = some (ρ, ϰ) →
      (ρ = .zero → ϰ = .none) ∧ ϰ.Wf
  | .nil, _, _, _, h' => nomatch h'
  | .cons _ ϰ' _, 0, _, _, h' => by
    simp only [ResumedNestFields.erase, ResumptionFields.get, Option.some.injEq,
      Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    split
    · exact ⟨fun _ => rfl, .leaf nofun nofun⟩
    · exact ⟨fun h0 => absurd h0 ‹_›, ResumedNest.erase_wf h hd ϰ'⟩
  | .cons _ _ fs, l + 1, ρ, ϰ, h' => ResumedNestFields.erase_get h hd fs l ρ ϰ h'

end

/-- The resumption of the case `i` of a map is the erasure of its resumed nesting, none when its
grade has no use at run time. -/
theorem ResumedNestCases.get_erase {leaf : Nat → Resumption} :
    (ds : ResumedNestCases) → (i : Nat) →
      (ds.erase leaf).get i = (ds.get i).map fun x =>
        (x.1, x.2.1.run, if x.2.1.run = .zero then .none else x.2.2.erase leaf)
  | .nil, _ => rfl
  | .cons _ _ _ _, 0 => rfl
  | .cons _ _ _ ds, i + 1 => ResumedNestCases.get_erase ds i

/-- The resumptions of the fields of the constructor `i` of a map of a data type are the erasures of
their resumed nestings. -/
theorem ResumedNestCtors.get_erase {leaf : Nat → Resumption} :
    (cs : ResumedNestCtors) → (i : Nat) →
      (cs.erase leaf).get i = (cs.get i).map fun x => (x.1, x.2.erase leaf)
  | .nil, _ => rfl
  | .cons _ _ _, 0 => rfl
  | .cons _ _ cs, i + 1 => ResumedNestCtors.get_erase cs i

/-- A resumption that may end in a term already built unfolds to itself. -/
theorem Resumption.IsLeaf.unfold {o : Resumption} (h : o.IsLeaf) (maps : Nat → Resumption)
    (d : Nat := 0) : o.unfold maps d = o := by
  cases h <;> rfl

mutual

/-- The resumption of a resumed nesting below one more map unfolds to its resumption out of this
map, when each position resumes a state. -/
theorem ResumedNest.unfold_erase_shift {leaf : Nat → Resumption} (hleaf : ∀ j, (leaf j).IsLeaf)
    (maps : Nat → Resumption) : (ϰ : ResumedNest) → (d : Nat := 0) →
      ((ϰ.shift d).erase leaf).unfold maps d = ϰ.erase leaf
  | .plain, _ => rfl
  | .direct j, d => (hleaf j).unfold maps d
  | .codata ds j, d =>
    congrArg (Resumption.codata · j) (ds.unfold_erase_shift hleaf maps (d + 1))
  | .data cs j, d => congrArg (Resumption.data · j) (cs.unfold_erase_shift hleaf maps (d + 1))
  | .self i j, d => by
    by_cases h : i < d
    · simp only [ResumedNest.shift, ResumedNest.erase, Resumption.unfold, h, ↓reduceIte]
    · have h₁ : ¬i + 1 < d := fun h' => h (Nat.lt_of_succ_lt h')
      have h₂ : i + 1 ≠ d := fun h' => h (h' ▸ Nat.lt_succ_self i)
      simp only [ResumedNest.shift, ResumedNest.erase, Resumption.unfold, h, h₁, h₂, ↓reduceIte,
        Nat.add_sub_cancel]

theorem ResumedNestCases.unfold_erase_shift {leaf : Nat → Resumption}
    (hleaf : ∀ j, (leaf j).IsLeaf) (maps : Nat → Resumption) :
    (ds : ResumedNestCases) → (d : Nat) → ((ds.shift d).erase leaf).unfold maps d = ds.erase leaf
  | .nil, _ => rfl
  | .cons _ p ϰ ds, d => by
    simp only [ResumedNestCases.shift, ResumedNestCases.erase, ResumptionCases.unfold,
      ds.unfold_erase_shift hleaf maps d]
    split
    · rfl
    · rw [ϰ.unfold_erase_shift hleaf maps d]

theorem ResumedNestCtors.unfold_erase_shift {leaf : Nat → Resumption}
    (hleaf : ∀ j, (leaf j).IsLeaf) (maps : Nat → Resumption) :
    (cs : ResumedNestCtors) → (d : Nat) → ((cs.shift d).erase leaf).unfold maps d = cs.erase leaf
  | .nil, _ => rfl
  | .cons _ fs cs, d => by
    simp only [ResumedNestCtors.shift, ResumedNestCtors.erase, ResumptionCtors.unfold,
      fs.unfold_erase_shift hleaf maps d, cs.unfold_erase_shift hleaf maps d]

theorem ResumedNestFields.unfold_erase_shift {leaf : Nat → Resumption}
    (hleaf : ∀ j, (leaf j).IsLeaf) (maps : Nat → Resumption) :
    (fs : ResumedNestFields) → (d : Nat) → ((fs.shift d).erase leaf).unfold maps d = fs.erase leaf
  | .nil, _ => rfl
  | .cons p ϰ fs, d => by
    simp only [ResumedNestFields.shift, ResumedNestFields.erase, ResumptionFields.unfold,
      fs.unfold_erase_shift hleaf maps d]
    split
    · rfl
    · rw [ϰ.unfold_erase_shift hleaf maps d]

end

/-- The resumption of a resumed nesting that holds no type of the block of a map around it unfolds
to itself, when each position resumes a state. -/
theorem ResumedNest.unfold_erase {leaf : Nat → Resumption} (hleaf : ∀ j, (leaf j).IsLeaf)
    (maps : Nat → Resumption) {ϰ : ResumedNest} (h : ϰ.ClosedAt 0) :
    (ϰ.erase leaf).unfold maps = ϰ.erase leaf := by
  have h' := ϰ.unfold_erase_shift hleaf maps
  rwa [show ϰ.shift = ϰ from h] at h'

/-- The resumption of a resumed nesting resumes no state only without position, when each position
resumes one. -/
theorem ResumedNest.erase_eq_none {leaf : Nat → Resumption} (h : ∀ j, leaf j ≠ .none) :
    {ϰ : ResumedNest} → ϰ.erase leaf = .none → ϰ = .plain
  | .plain, _ => rfl
  | .direct j, he => absurd he (h j)
  | .codata _ _, he | .data _ _, he | .self _ _, he => nomatch he

theorem Resumption.ofArity_ne_none (e : Bool) (n : Nat) :
    Resumption.ofArity e (some n) ≠ .none := by
  cases e <;> exact nofun

theorem Resumption.ofArity_ne_codata (e : Bool) (n : Nat) (ks : ResumptionCases) (j : Nat) :
    Resumption.ofArity e (some n) ≠ .codata ks j := by
  cases e <;> exact nofun

theorem Resumption.ofArity_ne_data (e : Bool) (n : Nat) (ks : ResumptionCtors) (j : Nat) :
    Resumption.ofArity e (some n) ≠ .data ks j := by
  cases e <;> exact nofun

theorem Resumption.isLeaf_ofArity (e : Bool) (n : Nat) :
    (Resumption.ofArity e (some n)).IsLeaf := by
  cases e
  · exact .unpack n
  · exact .erased n

theorem Resumption.factor_ofArity (e : Bool) (n : Nat) :
    (Resumption.ofArity e (some n)).factor = .one := by
  cases e <;> rfl

mutual

/-- The factor of the resumption of a resumed nesting is the multiplicity at run time of its factor,
when each position has the factor `1`. -/
theorem ResumedNest.factor_erase {leaf : Nat → Resumption} (h : ∀ j, (leaf j).factor = .one) :
    (ϰ : ResumedNest) → (ϰ.erase leaf).factor = ϰ.factor.run
  | .plain => rfl
  | .direct j => h j
  | .codata ds j => by
    simp only [ResumedNest.erase, Resumption.factor, ResumedNest.factor,
      ResumedNestCases.factor_erase h j ds]
    cases ResumedNestCases.factor j ds <;> rfl
  | .data cs j => by
    simp only [ResumedNest.erase, Resumption.factor, ResumedNest.factor,
      ResumedNestCtors.factor_erase h j cs]
    cases ResumedNestCtors.factor j cs <;> rfl
  | .self _ _ => rfl

theorem ResumedNestCases.factor_erase {leaf : Nat → Resumption} (h : ∀ j, (leaf j).factor = .one)
    (j : Nat) : (ds : ResumedNestCases) → (ds.erase leaf).factor j = (ds.factor j).map Grade.run
  | .nil => rfl
  | .cons j' p ϰ ds => by
    have hϰ : p.run * (if p.run = .zero then Resumption.none else ϰ.erase leaf).factor =
        (p * ϰ.factor).run := by
      rw [(Grade.run_op _ _).2.1]
      split
      · rename_i hp
        rw [hp]
        rfl
      · rw [ResumedNest.factor_erase h ϰ]
    simp only [ResumedNestCases.erase, ResumptionCases.factor, ResumedNestCases.factor,
      ResumedNestCases.factor_erase h j ds]
    split
    · cases ResumedNestCases.factor j ds with
      | none => exact congrArg some hϰ
      | some g =>
        simp only [Option.map_some]
        rw [hϰ, (Grade.run_op _ _).2.2.1]
    · rfl

theorem ResumedNestCtors.factor_erase {leaf : Nat → Resumption} (h : ∀ j, (leaf j).factor = .one)
    (j : Nat) : (cs : ResumedNestCtors) → (cs.erase leaf).factor j = (cs.factor j).map Grade.run
  | .nil => rfl
  | .cons j' fs cs => by
    simp only [ResumedNestCtors.erase, ResumptionCtors.factor, ResumedNestCtors.factor,
      ResumedNestCtors.factor_erase h j cs, ResumedNestFields.factor_erase h fs]
    split
    · cases ResumedNestCtors.factor j cs with
      | none => rfl
      | some g =>
        simp only [Option.map_some]
        rw [(Grade.run_op _ _).2.2.1]
    · rfl

theorem ResumedNestFields.factor_erase {leaf : Nat → Resumption}
    (h : ∀ j, (leaf j).factor = .one) :
    (fs : ResumedNestFields) → (fs.erase leaf).factor = fs.factor.run
  | .nil => rfl
  | .cons p ϰ fs => by
    have hϰ : p.run * (if p.run = .zero then Resumption.none else ϰ.erase leaf).factor =
        (p * ϰ.factor).run := by
      rw [(Grade.run_op _ _).2.1]
      split
      · rename_i hp
        rw [hp]
        rfl
      · rw [ResumedNest.factor_erase h ϰ]
    simp only [ResumedNestFields.erase, ResumptionFields.factor, ResumedNestFields.factor,
      ResumedNestFields.factor_erase h fs]
    rw [hϰ, (Grade.run_op _ _).1]

end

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
        (((sig.resumedNests D qs ps).getD []).map
          (·.erase fun j => Resumption.ofArity (decide (r ∈ S)) (some ((Ss.arity j).getD 0))))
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
        (Resumption.map_erase_lessDefined (fun _ => Resumption.ofArity_lessDefined
          (fun h₁ => decide_eq_true (h r (of_decide_eq_true h₁))) _) _))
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
