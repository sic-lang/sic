module

public import Sic.Core.Lifting
public import Sic.Core.Prelude
import Sic.Core.Lifting.Substitution

/-!
# Liftings at the Types of Positions

This module states that a type lifted at the types of the positions of the empty state, in place of
the motives of the types of the block, is the type lifted at these motives with the types of its
positions, of the same level, factor and ownership.
The result of a nested destructor of a lifting holds the lifting itself below another type, so that
the branch of this destructor in a corecursor of the lifting is of this result at the types of its
positions, while the recursive result that computes the branch is of the type lifted at the types
of the positions.

ADE have no declared types, no liftings and no positions.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {k : Nat} {sig : Signature} {v : Lifting.Variables}

/-! ## Types of the Positions

A position of the empty state holds a value of the motive or the empty state, so that it is of the
type of the values and of the states that a corecursor resumes. -/

/-- The motive `b` whose type is that of the positions of the empty state at it, in the sort `κ`,
where `r` is the grade of the corecursor. -/
def Lifting.BlockMotive.positions (κ : Universe k) (r : Grade) {Γ' Γ : Scope}
    (b : Lifting.BlockMotive k Γ' Γ) : Lifting.BlockMotive k Γ' Γ :=
  { b with motive := Term.positions κ r Grade.one .nil [] b.motive }

/-- The lifting `ρ` whose motives of the types of the block are the types of their positions. -/
def Lifting.positions (κ : Universe k) (r : Grade) {Γ' Γ : Scope} (ρ : Lifting k Γ' Γ) :
    Lifting k Γ' Γ :=
  { ρ with block := fun D => (ρ.block D).map (Lifting.BlockMotive.positions κ r) }

theorem Lifting.positions_lift (κ : Universe k) (r : Grade) {Γ' Γ : Scope} {e : Scope.Entry}
    (ρ : Lifting k Γ' Γ) : (ρ.lift (e := e)).positions κ r = (ρ.positions κ r).lift := by
  simp only [Lifting.positions, Lifting.lift, Option.map_map]
  rfl

theorem Lifting.positions_liftN (κ : Universe k) (r : Grade) : {Γ' Γ : Scope} → (n : Nat) →
    (ρ : Lifting k Γ' Γ) → (ρ.liftN n).positions κ r = (ρ.positions κ r).liftN n
  | _, _, 0, _ => rfl
  | _, _, n + 1, ρ => (Lifting.positions_liftN κ r n ρ.lift).trans
      (congrArg (Lifting.liftN n) (Lifting.positions_lift κ r ρ))

theorem Lifting.positions_weaken (κ : Universe k) (r : Grade) {Γ' Γ : Scope} {e : Scope.Entry}
    (ρ : Lifting k Γ' Γ) : (ρ.weaken (e := e)).positions κ r = (ρ.positions κ r).weaken := by
  simp only [Lifting.positions, Lifting.weaken, Option.map_map]
  rfl

/-! ## Types with the Types of Their Positions

A type with the types of its positions differs from it at some instances, itself or below other
instances, in place of which it has the types of the positions of the empty state at them. -/

mutual

/-- `A'` is `A` with the types of the positions of the empty state in place of some instances. -/
inductive Term.AtPositions (κ : Universe k) (r : Grade) :
    {Γ : Scope} → Term k Γ → Term k Γ → Prop where
  /-- The type itself, without position. -/
  | refl {Γ : Scope} (A : Term k Γ) : Term.AtPositions κ r A A
  /-- A position: the type of the positions at the type. -/
  | block {Γ : Scope} (A : Term k Γ) :
      Term.AtPositions κ r A (Term.positions κ r Grade.one .nil [] A)
  /-- An instance whose arguments have positions. -/
  | inst {Γ Δ : Scope} {D : Name} {qs : List Quality} {ls : List (Level k)} {ps : List Grade}
      {as as' : InstanceArgs k Γ Δ} (h : InstanceArgs.AtPositions κ r as as') :
      Term.AtPositions κ r (.inst D qs ls ps as) (.inst D qs ls ps as')

/-- `ā'` is `ā` with the types of the positions of the empty state in place of some instances. -/
inductive InstanceArgs.AtPositions (κ : Universe k) (r : Grade) :
    {Γ Δ : Scope} → InstanceArgs k Γ Δ → InstanceArgs k Γ Δ → Prop where
  /-- No argument. -/
  | nil {Γ : Scope} : InstanceArgs.AtPositions κ r (.nil : InstanceArgs k Γ _) .nil
  /-- One more argument. -/
  | snoc {Γ Δ : Scope} {e : Scope.Entry} {as as' : InstanceArgs k Γ Δ}
      {B B' : Term k (Γ.extend e.params.length)} (h : InstanceArgs.AtPositions κ r as as')
      (hB : Term.AtPositions κ r B B') :
      InstanceArgs.AtPositions κ r (.snoc (e := e) as B) (.snoc as' B')

end

theorem InstanceArgs.AtPositions.withVarying {κ : Universe k} {r : Grade} {Γ : Scope} :
    {n : Nat} → {Δ : Scope} → {as as' : InstanceArgs k Γ Δ} → InstanceArgs.AtPositions κ r as as' →
      (bs : Args k Γ (List.replicate n ⟨.zero, .zero⟩)) →
        InstanceArgs.AtPositions κ r (as.withVarying bs) (as'.withVarying bs)
  | 0, _, _, _, h, .nil => h
  | _ + 1, _, _, _, h, .cons _ bs => InstanceArgs.AtPositions.withVarying (.snoc h (.refl _)) bs

theorem Term.AtPositions.cast {κ : Universe k} {r : Grade} {Γ Γ' : Scope} (h : Γ = Γ')
    {A A' : Term k Γ} (hA : Term.AtPositions κ r A A') : Term.AtPositions κ r (h ▸ A) (h ▸ A') := by
  subst h
  exact hA

/-! ## Liftings at the Types of the Positions

The lifting reads the motives of the types of the block at the positions only, and the factor of an
instance of a lifting does not read its arguments. -/

theorem Term.positions_instantiate (κ : Universe k) (r : Grade) {Γ : Scope} :
    {ps : List Parameter} → (A : Term k (Γ.extend ps.length)) → (bs : Args k Γ ps) →
      (Term.positions κ r Grade.one .nil [] A).instantiate bs =
        Term.positions κ r Grade.one .nil [] (A.instantiate bs)
  | [], _, .nil => rfl
  | _ :: _, A, .cons _ bs => Term.positions_instantiate κ r (A.subst₀ _) bs

theorem Term.positions_motiveAt (κ : Universe k) (r : Grade) {Γ : Scope} {ps : List Parameter}
    (C : Term k ((Γ.extend ps.length).extend 1)) (bs : Args k Γ ps) (t : Term k Γ) :
    (Term.positions κ r Grade.one .nil [] C).motiveAt bs t =
      Term.positions κ r Grade.one .nil [] (C.motiveAt bs t) :=
  Term.positions_instantiate κ r _ bs

mutual

/-- A type lifted at the types of the positions of the motives of the block is the type lifted at
these motives with the types of its positions, of the same level, factor and ownership: the result
of a nested destructor of a lifting at the positions of its corecursor is the type of the recursive
result that computes its branch. -/
theorem Term.Lifts.positions (κ : Universe k) (r : Grade) {Γ' Γ : Scope} {ρ : Lifting k Γ' Γ}
    {ν : Nest Name} {u : Term k Γ'} {A : Term k Γ} {A' : Term k Γ'} {m : Lifting.Result k} :
    Term.Lifts sig v ρ ν u A A' m →
      ∃ A'', Term.AtPositions κ r A' A'' ∧ Term.Lifts sig v (ρ.positions κ r) ν u A A'' m
  | .var hx hts => ⟨_, .refl _, .var (ρ := ρ.positions κ r) hx hts⟩
  | .block hE =>
    have h := Term.Lifts.block (sig := sig) (v := v) (ρ := ρ.positions κ r) (u := u) (qs := _)
      (ls := _) (ps := _) (b := Lifting.BlockMotive.positions κ r _)
      (congrArg (Option.map (Lifting.BlockMotive.positions κ r)) hE)
    ⟨_, .block _, Term.positions_motiveAt κ r _ _ u ▸ h⟩
  | .inst h hD hn hI hνs hasu has hv hvn hS hq hL hπ =>
    have ⟨_, hp, has'⟩ := InstanceArgs.Lifts.positions κ r has
    ⟨_, .inst (hp.withVarying _), .inst (ρ := ρ.positions κ r) h hD hn hI hνs hasu has' hv hvn hS
      hq hL (hπ.inst_congr _ _ _ fun _ => rfl)⟩

theorem InstanceArgs.Lifts.positions (κ : Universe k) (r : Grade) {Γ' Γ : Scope}
    {ρ : Lifting k Γ' Γ} {ns : List (Nest Name)} {Δ : Scope} {as : InstanceArgs k Γ Δ}
    {S : List Nat} {ms : List (Lifting.Result k)} {Δ' : Scope} {as' : InstanceArgs k Γ' Δ'} :
    InstanceArgs.Lifts sig v ρ ns as S ms as' →
      ∃ as'', InstanceArgs.AtPositions κ r as' as'' ∧
        InstanceArgs.Lifts sig v (ρ.positions κ r) ns as S ms as''
  | .nil => ⟨_, .nil, .nil⟩
  | .lifted (a := a) has hB =>
    have ⟨_, hp, has'⟩ := InstanceArgs.Lifts.positions κ r has
    have ⟨_, hq, hB'⟩ := Term.Lifts.positions κ r hB
    ⟨_, .snoc (.snoc hp (.refl _)) (hq.cast _), .lifted (ρ := ρ.positions κ r) has'
      (by rwa [Lifting.positions_weaken, Lifting.positions_liftN] at hB')⟩
  | .absent (a := a) has hB hn =>
    have ⟨_, hp, has'⟩ := InstanceArgs.Lifts.positions κ r has
    ⟨_, .snoc hp (.refl _), .absent (ρ := ρ.positions κ r) has'
      (by rw [← Lifting.positions_liftN]; exact hB) hn⟩

end

end Sic.Core
