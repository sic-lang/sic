module

public import Sic.Core.Nesting

/-!
# Decision of the Types Reached

This module decides whether a codata type of a block reaches another one, `TypeDeclaration.Reaches`,
so that a case on it needs no choice.
A codata type reaches another one when a path of types of the block leads from the one to the other,
each of which has a destructor whose result holds the next one.
The decision allows the types of the block one after the other between the two ends of the path: a
path through one more type goes through it or not, and in the first case leads from the first end to
it, and from it to the last end, through the types before it.

ADE have no declared types, and no nesting.
-/

@[expose] public section

namespace Sic.Core

/-! ## Positions of a Nesting -/

mutual

/-- Whether a nesting holds a position is decided by its structure. -/
def Nest.decidableHolds {α : Type} [DecidableEq α] (a : α) :
    (ν : Nest α) → Decidable (Nest.Holds a ν)
  | .plain => isFalse nofun
  | .direct b =>
    if h : a = b then isTrue (h ▸ .direct) else isFalse fun h' => by cases h'; exact h rfl
  | .inst νs =>
    match Nest.decidableHoldsIn a νs with
    | isTrue h => isTrue (have ⟨_, hν, h⟩ := h; .inst hν h)
    | isFalse h => isFalse fun h' => by cases h' with | inst hν h' => exact h ⟨_, hν, h'⟩

/-- Whether one of some nestings holds a position is decided by their structure. -/
def Nest.decidableHoldsIn {α : Type} [DecidableEq α] (a : α) :
    (νs : List (Nest α)) → Decidable (∃ ν ∈ νs, Nest.Holds a ν)
  | [] => isFalse fun ⟨_, h, _⟩ => nomatch h
  | ν :: νs =>
    match Nest.decidableHolds a ν, Nest.decidableHoldsIn a νs with
    | isTrue h, _ => isTrue ⟨ν, .head _, h⟩
    | _, isTrue h => isTrue (have ⟨μ, hμ, h⟩ := h; ⟨μ, .tail _ hμ, h⟩)
    | isFalse h, isFalse h' => isFalse fun ⟨μ, hμ, hh⟩ => by
      cases hμ with
      | head => exact h hh
      | tail _ hμ => exact h' ⟨μ, hμ, hh⟩

end

instance {α : Type} [DecidableEq α] (a : α) (ν : Nest α) : Decidable (Nest.Holds a ν) :=
  ν.decidableHolds a

/-! ## Paths of a Block -/

variable {decl : TypeDeclaration} {I : Instance decl.sorts decl.grades}

/-- The codata type `E` of the block has, at the instance `I`, a destructor whose result holds the
type `D`, directly or nested. -/
def TypeDeclaration.Observes (decl : TypeDeclaration) (I : Instance decl.sorts decl.grades)
    (E D : Name) : Prop :=
  ∃ T ∈ decl.codataTypes, T.name = E ∧ ∃ ν ∈ (T.body I).nest decl.names, ν.Holds D

instance (E D : Name) : Decidable (decl.Observes I E D) :=
  inferInstanceAs (Decidable (∃ T ∈ decl.codataTypes, T.name = E ∧
    ∃ ν ∈ (T.body I).nest decl.names, ν.Holds D))

/-- A path leads from the type `E` to the type `D`, at the instance `I`, whose types between these
two ends are among `F̄`. -/
def TypeDeclaration.ReachesThrough (decl : TypeDeclaration)
    (I : Instance decl.sorts decl.grades) : List Name → Name → Name → Prop
  | [], E, D => D = E ∨ decl.Observes I E D
  | F :: Fs, E, D =>
    decl.ReachesThrough I Fs E D ∨ decl.ReachesThrough I Fs E F ∧ decl.ReachesThrough I Fs F D

instance TypeDeclaration.decidableReachesThrough (decl : TypeDeclaration)
    (I : Instance decl.sorts decl.grades) :
    (Fs : List Name) → (E D : Name) → Decidable (decl.ReachesThrough I Fs E D)
  | [], E, D => inferInstanceAs (Decidable (D = E ∨ decl.Observes I E D))
  | F :: Fs, E, D =>
    have := decl.decidableReachesThrough I Fs
    inferInstanceAs (Decidable (decl.ReachesThrough I Fs E D ∨
      decl.ReachesThrough I Fs E F ∧ decl.ReachesThrough I Fs F D))

theorem TypeDeclaration.Reaches.trans {E F D : Name} (h : decl.Reaches I E F)
    (h' : decl.Reaches I F D) : decl.Reaches I E D := by
  induction h' with
  | refl => exact h
  | step _ hT hν hD ih => exact .step ih hT hν hD

theorem TypeDeclaration.ReachesThrough.reaches :
    {Fs : List Name} → {E D : Name} → decl.ReachesThrough I Fs E D → decl.Reaches I E D
  | [], _, _, .inl h => h ▸ .refl
  | [], _, _, .inr ⟨_, hT, rfl, _, hν, h⟩ => .step .refl hT hν h
  | _ :: _, _, _, .inl h => h.reaches
  | _ :: _, _, _, .inr ⟨h, h'⟩ => h.reaches.trans h'.reaches

/-- Two paths that meet at one of the types that they go through make one path. -/
theorem TypeDeclaration.ReachesThrough.trans {F : Name} :
    {Fs : List Name} → F ∈ Fs → {E D : Name} → decl.ReachesThrough I Fs E F →
      decl.ReachesThrough I Fs F D → decl.ReachesThrough I Fs E D
  | F' :: Fs, hF, E, D, h, h' => by
    rcases List.mem_cons.1 hF with rfl | hF
    · exact .inr ⟨h.elim id (·.1), h'.elim id (·.2)⟩
    · rcases h with h | ⟨h₁, h₂⟩ <;> rcases h' with h' | ⟨h₁', h₂'⟩
      · exact .inl (h.trans hF h')
      · exact .inr ⟨h.trans hF h₁', h₂'⟩
      · exact .inr ⟨h₁, h₂.trans hF h'⟩
      · exact .inr ⟨h₁, h₂'⟩

theorem TypeDeclaration.ReachesThrough.of_observes :
    (Fs : List Name) → {E D : Name} → D = E ∨ decl.Observes I E D → decl.ReachesThrough I Fs E D
  | [], _, _, h => h
  | _ :: Fs, _, _, h => .inl (.of_observes Fs h)

theorem TypeDeclaration.reaches_iff_through {E D : Name} :
    decl.Reaches I E D ↔ decl.ReachesThrough I (decl.codataTypes.map (·.name)) E D := by
  refine ⟨fun h => ?_, fun h => h.reaches⟩
  induction h with
  | refl => exact .of_observes _ (.inl rfl)
  | step _ hT hν hD ih =>
    exact ih.trans (List.mem_map_of_mem hT) (.of_observes _ (.inr ⟨_, hT, rfl, _, hν, hD⟩))

/-- Whether a codata type of a block reaches another one is decided by the paths of the block. -/
instance TypeDeclaration.decidableReaches (E D : Name) : Decidable (decl.Reaches I E D) :=
  decidable_of_iff _ TypeDeclaration.reaches_iff_through.symm

end Sic.Core
