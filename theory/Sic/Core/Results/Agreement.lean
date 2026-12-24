module

public import Sic.Core.Lifting.Agreement
public import Sic.Core.Results

/-!
# Recursive Results That Agree on the Positions of a Type

This module states that the recursive result of a term of a type reads the motives and the results
of the types of the block at the positions of the nesting of this type only.
The branch of the corecursor of a lifting whose observation holds no position of the type lifted is
thus the recursive result of the observation in the outer lifting, and the position that the
branches add for this type is read by the positions of the lifting alone.

ADE have no declared types, and no recursive results of this form.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {k : Nat} {sig : Signature} {v : Lifting.Variables}

/-! ## What a Nesting Holds

A nesting of a type holds the marks of the types named in it and what the nestings of its variables
hold. -/

/-- The nesting of a variable among `Λ` holds the position `a`. -/
def Nesting.Holds {α : Type} {Γ : Scope} (a : α) (Λ : Nesting α Γ) : Prop :=
  ∃ (e : Scope.Entry) (x : Var Γ e), (Λ x).Holds a

theorem Nesting.Holds.of_lift {α : Type} {Γ : Scope} {e₀ : Scope.Entry} {a : α} {Λ : Nesting α Γ} :
    Nesting.Holds a (Nesting.lift (e := e₀) @Λ) → Nesting.Holds a @Λ
  | ⟨_, .zero, h⟩ => nomatch h
  | ⟨e, .succ x, h⟩ => ⟨e, x, h⟩

theorem Nesting.Holds.of_liftN {α : Type} {a : α} : (n : Nat) → {Γ : Scope} → {Λ : Nesting α Γ} →
    Nesting.Holds a (Nesting.liftN n @Λ) → Nesting.Holds a @Λ
  | 0, _, _, h => h
  | n + 1, Γ, _, h => (Nesting.Holds.of_liftN (Γ := .var :: Γ) n h).of_lift

theorem Nesting.Holds.of_ofArgs {α : Type} {a : α} : {Δ : Scope} → {νs : List (Nest α)} →
    Nesting.Holds a (Nesting.ofArgs (Δ := Δ) νs) → ∃ ν ∈ νs, ν.Holds a
  | _ :: _, ν :: _, ⟨_, .zero, h⟩ => ⟨ν, .head _, h⟩
  | _ :: Δ, _ :: νs, ⟨e, .succ x, h⟩ =>
    have ⟨ν, hν, h'⟩ := Nesting.Holds.of_ofArgs (Δ := Δ) (νs := νs) ⟨e, x, h⟩
    ⟨ν, .tail _ hν, h'⟩
  | _ :: _, [], ⟨_, .zero, h⟩ | _ :: _, [], ⟨_, .succ _, h⟩ => nomatch h

theorem Nesting.Holds.of_pos {α : Type} {a : α} {k' : Nat} {d : Name} {p q ς : Grade}
    {ps : List Parameter} :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors k' Γ ns} → {Ξ : Scope} →
      {Θ : Telescope k' Ξ ps} → {B : Term k' (Ξ.extend ps.length)} →
      {ψ : ResultOwnership Grade ps.length} → (h : Destructors.Pos d p q ς ds Ξ Θ B ψ) →
      {Λ : Nesting α Γ} → Nesting.Holds a (h.nesting @Λ) → Nesting.Holds a @Λ
  | _, _, _, _, _, _, _, .here, _, ha => ha
  | _, _, _, _, _, _, _, .there h, _, ha => (Nesting.Holds.of_pos h ha).of_lift

theorem Nest.Holds.of_ofArgs {α : Type} {a : α} {νs : List (Nest α)}
    (h : (Nest.ofArgs νs).Holds a) : ∃ ν ∈ νs, ν.Holds a := by
  unfold Nest.ofArgs at h
  split at h
  · cases h
  · cases h with
    | inst hν h => exact ⟨_, hν, h⟩

mutual

/-- A nesting of a type holds the marks of the types and what the nestings of the variables
hold. -/
theorem Term.holds_nest {α : Type} {a : α} {mark : Name → Option α} :
    {Γ : Scope} → {Λ : Nesting α Γ} → (A : Term k Γ) → (A.nest mark @Λ).Holds a →
      (∃ D, mark D = some a) ∨ Nesting.Holds a @Λ
  | _, _, .var x _, h => .inr ⟨_, x, h⟩
  | _, _, .inst D _ _ _ as, h => by
    cases hD : mark D with
    | some b =>
      simp only [Term.nest, hD] at h
      cases h
      exact .inl ⟨D, hD⟩
    | none =>
      simp only [Term.nest, hD] at h
      obtain ⟨ν, hν, h⟩ := h.of_ofArgs
      exact InstanceArgs.holds_nest as hν h
  | _, _, .sort _, h | _, _, .const .., h | _, _, .ctor .., h | _, _, .recursor .., h
  | _, _, .obs .., h | _, _, .corec .., h | _, _, .equality .., h | _, _, .refl .., h
  | _, _, .transp .., h | _, _, .propExt .., h | _, _, .coind .., h => nomatch h

theorem InstanceArgs.holds_nest {α : Type} {a : α} {mark : Name → Option α} :
    {Γ Δ : Scope} → {Λ : Nesting α Γ} → (as : InstanceArgs k Γ Δ) → {ν : Nest α} →
      ν ∈ as.nest mark @Λ → ν.Holds a → (∃ D, mark D = some a) ∨ Nesting.Holds a @Λ
  | _, _, _, .nil, _, hν, _ => nomatch hν
  | _, _, _, .snoc as B, _, hν, h => by
    rw [InstanceArgs.nest] at hν
    rcases List.mem_cons.1 hν with rfl | hν
    · exact (Term.holds_nest B h).imp_right (Nesting.Holds.of_liftN _)
    · exact InstanceArgs.holds_nest as hν h

end

/-- The nesting of a type in a block holds names of this block only. -/
theorem Term.mem_names_of_blockNest {Γ : Scope} {names : List Name} {A : Term k Γ} {E : Name}
    (h : (A.blockNest names).Holds E) : E ∈ names := by
  rcases Term.holds_nest A h with ⟨D, hD⟩ | ⟨_, _, h⟩
  · unfold Nest.marks at hD
    split at hD
    · next hN => exact Option.some.inj hD ▸ hN
    · cases hD
  · cases h

/-- The nestings of the fields of a constructor in a block hold names of this block only. -/
theorem Telescope.mem_names_of_nest {names : List Name} {E : Name} :
    {Γ : Scope} → {ps : List Parameter} → (Θ : Telescope k Γ ps) → {μ : Nest Name} →
      μ ∈ Θ.nest names → μ.Holds E → E ∈ names
  | _, [], .nil, _, hμ, _ => nomatch hμ
  | _, _ :: _, .cons _ _ _ Θ, _, hμ, h => by
    rcases List.mem_cons.1 hμ with rfl | hμ
    · exact Term.mem_names_of_blockNest h
    · exact Θ.mem_names_of_nest hμ h

/-- The nesting of the result of a destructor of a type, at an instance whose uniform arguments have
the nestings `λ̄`, where the type `D` alone is marked, by `N`, holds `N` and what `λ̄` hold. -/
theorem Destructors.Pos.holds_nest {k' : Nat} {d : Name} {p q ς : Grade} {ps : List Parameter}
    {Δ Ξ : Scope} {n : Nat} {ns : List Name} {ds : Destructors k' (Δ.extend n) ns}
    {Θ : Telescope k' Ξ ps} {B : Term k' (Ξ.extend ps.length)}
    {ψ : ResultOwnership Grade ps.length} (h : Destructors.Pos d p q ς ds Ξ Θ B ψ) {D N E : Name}
    {νs : List (Nest Name)}
    (hE : (B.nest (Nest.marks [D] fun _ => N) (Nesting.liftN ps.length (h.nesting
      (Nesting.liftN n (Nesting.ofArgs νs))))).Holds E) : E = N ∨ ∃ ν ∈ νs, ν.Holds E := by
  rcases Term.holds_nest B hE with ⟨D', hD'⟩ | hE
  · unfold Nest.marks at hD'
    split at hD' <;> cases hD'
    exact .inl rfl
  · exact .inr (Nesting.Holds.of_pos h (hE.of_liftN _) |>.of_liftN _).of_ofArgs

/-- The nesting of the result of a destructor of a type, at an instance whose arguments have the
nestings `λ̄`, holds the marks of the types and what `λ̄` hold. -/
theorem Destructors.Pos.holds_nest_args {k' : Nat} {d : Name} {p q ς : Grade}
    {ps : List Parameter} {Δ Ξ : Scope} {ns : List Name} {ds : Destructors k' Δ ns}
    {Θ : Telescope k' Ξ ps} {B : Term k' (Ξ.extend ps.length)}
    {ψ : ResultOwnership Grade ps.length} (h : Destructors.Pos d p q ς ds Ξ Θ B ψ) {α : Type}
    {a : α} {mark : Name → Option α} {νs : List (Nest α)}
    (ha : (B.nest mark (Nesting.liftN ps.length (h.nesting (Nesting.ofArgs νs)))).Holds a) :
    (∃ D, mark D = some a) ∨ ∃ ν ∈ νs, ν.Holds a :=
  (Term.holds_nest B ha).imp_right fun ha => (Nesting.Holds.of_pos h (ha.of_liftN _)).of_ofArgs

/-! ## Agreement

Two liftings and two results that agree on the names that a nesting holds agree on those that the
nestings of the branches hold, with the result of the type lifted, which both take from the
instance. -/

theorem Lifting.AgreesOn.set {Γ' Γ : Scope} {P : Name → Prop} {ρ ρ' : Lifting k Γ' Γ}
    (h : Lifting.AgreesOn P ρ ρ') (N : Name) (b : Lifting.BlockMotive k Γ' Γ) :
    Lifting.AgreesOn (fun E => E = N ∨ P E) (ρ.set N b) (ρ'.set N b) where
  ren := h.ren
  motive := h.motive
  block := fun E hE => by
    show (if E = N then some b else ρ'.block E) = if E = N then some b else ρ.block E
    split
    · rfl
    · next hN => exact h.block E (hE.resolve_left hN)

theorem BlockResults.weakenN_congr {Γ : Scope} (m : Nat) {ℱ ℱ' : BlockResults k Γ} {E : Name}
    (h : ℱ' E = ℱ E) : ℱ'.weakenN m E = ℱ.weakenN m E := by
  unfold BlockResults.weakenN
  rw [h]

theorem BlockResults.set_congr {Γ : Scope} {ℱ ℱ' : BlockResults k Γ} {E : Name} (N : Name) (n : Nat)
    (e : Term k ((Γ.extend (List.replicate n (⟨.zero, .zero⟩ : Parameter)).length).extend 1))
    (h : E ≠ N → ℱ' E = ℱ E) : ℱ'.set N n e E = ℱ.set N n e E := by
  unfold BlockResults.set
  split
  · rfl
  · next hE => exact h hE

/-- A lifting agrees with itself with one more motive on the names other than that of this
motive. -/
theorem Lifting.AgreesOn.of_set {Γ' Γ : Scope} (ρ : Lifting k Γ' Γ) (N : Name)
    (b : Lifting.BlockMotive k Γ' Γ) : Lifting.AgreesOn (· ≠ N) ρ (ρ.set N b) :=
  ⟨rfl, fun _ => rfl, fun _ hE => ite_eq_right hE⟩

/-- Liftings and results that agree on the positions of a type give a term of it the same recursive
result. -/
theorem Term.NestedResult.agree :
    {Γ : Scope} → {ρ : Lifting k Γ Γ} → {ℱ : BlockResults k Γ} → {n : Nest Name} →
      {A t e : Term k Γ} → Term.NestedResult sig v ρ ℱ n A t e → {P : Name → Prop} →
      (∀ E, n.Holds E → P E) → ∀ {ρ' : Lifting k Γ Γ} {ℱ' : BlockResults k Γ},
        Lifting.AgreesOn P ρ ρ' → (∀ E, P E → ℱ' E = ℱ E) → Term.NestedResult sig v ρ' ℱ' n A t e
  | _, _, ℱ, _, _, _, _, .block (E := E) hE, _, hP, _, ℱ', h, hℱ => by
    exact .block_of ((h.block E (hP E .direct)).trans hE) (hℱ E (hP E .direct))
  | _, _, _, n, _, _, _,
      .inst (νs := νs) h hn hI hνs hasu has hvn hS hL hgl hgs hN hgt, P, hP, _, _, hρ, hℱ => by
    have hP' : ∀ μ ∈ νs, ∀ E, μ.Holds E → P E := fun μ hμ E hE =>
      hP E (Nest.Holds.of_args (hνs ▸ hμ) hE)
    refine .inst h hn hI hνs hasu (has.agree hP' hρ) hvn hS hL hgl hgs hN
      fun i d p q ς ps₁ Ξ Θ B ψ g hi hd hg => ?_
    refine (hgt i d p q ς ps₁ Ξ Θ B ψ g hi hd hg).agree
      (P := fun E => E = _ ∨ P E) (fun E hE => ?_) (((hρ.liftN _).set _ _).liftN _) fun E hE => ?_
    · exact (hd.holds_nest hE).imp_right fun ⟨ν, hν, h⟩ => hP' ν hν E h
    · exact BlockResults.weakenN_congr _ (BlockResults.set_congr _ _ _ fun hEN =>
        BlockResults.weakenN_congr _ (hℱ E (hE.resolve_left hEN)))

end Sic.Core
