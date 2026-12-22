module

public import Sic.Core.Syntax

/-!
# Properties of the Terms

This module states properties of the terms of annex 08 of RFC 36: the terms of the arguments
determine them, the recursive occurrences of the types of a block in a telescope, the positions of
the branches and of the states, and the lengths of the scopes extended.

ADE have no telescopes, no blocks and no second-order variables.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

/-! ## Terms

The terms of the arguments determine them, the recursive fields of a telescope are instances of
types of the block, the branches at a position are unique, and the branches of the destructors are
determined by their branches at each position, and built from them, as the motives and the branches
of a recursor are built from their entries at each position. -/

theorem Args.terms_inj {k : Nat} {Γ : Scope} :
    {ps : List Parameter} → {ts us : Args k Γ ps} → ts.terms = us.terms → ts = us
  | [], .nil, .nil, _ => rfl
  | _ :: _, .cons _ _, .cons _ _, h => by
    simp only [Args.terms, Terms.cons.injEq] at h
    obtain ⟨rfl, h₂⟩ := h
    rw [Args.terms_inj h₂]

theorem Term.blockName_mem {k : Nat} {Γ : Scope} {names : List Name} {D : Name} :
    {A : Term k Γ} → A.blockName names = some D → D ∈ names
  | .inst D' _ _ _ _, h => by
    by_cases hm : D' ∈ names
    · simp only [Term.blockName, hm, ↓reduceIte, Option.some.injEq] at h
      exact h ▸ hm
    · simp only [Term.blockName, hm, ↓reduceIte, reduceCtorEq] at h
  | .var .., h | .sort _, h | .const .., h | .ctor .., h | .recursor .., h | .obs .., h
  | .corec .., h => by cases h

theorem Term.blockName_cast {k : Nat} {Γ : Scope} (names : List Name) {n m : Nat} (h : n = m)
    (B : Term k (Γ.extend n)) : (h ▸ B).blockName names = B.blockName names := by
  subst h
  rfl

theorem Telescope.length_recursion {k : Nat} {Γ : Scope} (names : List Name) :
    {ps : List Parameter} → (Θ : Telescope k Γ ps) → (Θ.recursion names).length = ps.length
  | [], .nil => rfl
  | _ :: _, .cons _ _ _ Θ => congrArg (· + 1) (Telescope.length_recursion names Θ)

theorem Telescope.mem_positions_of_recursionAt {k' : Nat} {Γ : Scope} {ps : List Parameter}
    {names : List Name} {Θ : Telescope k' Γ ps} {l : Nat} {D : Name}
    (h : Θ.recursionAt names l = some D) :
    l ∈ (Θ.recursion names).zipIdx.filterMap (fun y => y.1.map fun _ => y.2) ∧ l < ps.length := by
  unfold Telescope.recursionAt at h
  cases hx : (Θ.recursion names)[l]? with
  | none => rw [hx] at h; cases h
  | some x =>
    rw [hx] at h
    cases h
    refine ⟨List.mem_filterMap.2 ⟨(some D, l), List.mem_zipIdx_iff_getElem?.2 hx, rfl⟩, ?_⟩
    rw [← Telescope.length_recursion names Θ]
    exact (List.getElem?_eq_some_iff.1 hx).1

theorem Telescope.mem_recursion {k : Nat} {Γ : Scope} {names : List Name} {D : Name} :
    {ps : List Parameter} → {Θ : Telescope k Γ ps} → some D ∈ Θ.recursion names → D ∈ names
  | [], .nil, h => nomatch h
  | _ :: _, .cons _ _ A Θ, h => by
    rcases List.mem_cons.1 h with h | h
    · exact Term.blockName_mem h.symm
    · exact Telescope.mem_recursion h

theorem Branches.get_inj {k : Nat} {Γ : Scope} {us : Branches k Γ} {i v n m : Nat}
    {u₁ u₂ : Term k (((Γ.extend v).extend n).extend m)} (h₁ : us.get i = some ⟨v, n, m, u₁⟩)
    (h₂ : us.get i = some ⟨v, n, m, u₂⟩) : u₁ = u₂ := by
  have h := Option.some.inj (h₁.symm.trans h₂)
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h
  exact h

theorem DestructorBranches.get_inj {k : Nat} {Γ : Scope} {vs : DestructorBranches k Γ}
    {i n m a : Nat}
    {v₁ v₂ : Term k (((Γ.extend n).extend m).extend a)} (h₁ : vs.get i = some ⟨n, m, a, v₁⟩)
    (h₂ : vs.get i = some ⟨n, m, a, v₂⟩) : v₁ = v₂ := by
  have h := Option.some.inj (h₁.symm.trans h₂)
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h
  exact h

theorem DestructorBranches.ext {k : Nat} {Γ : Scope} :
    {vs₁ vs₂ : DestructorBranches k Γ} → vs₁.length = vs₂.length →
      (∀ i, i < vs₁.length → vs₁.get i = vs₂.get i) → vs₁ = vs₂
  | .nil, .nil, _, _ => rfl
  | .nil, .cons .., h, _ => nomatch h
  | .cons .., .nil, h, _ => nomatch h
  | .cons _ _ _ _ vs₁, .cons _ _ _ _ vs₂, hl, h => by
    cases Option.some.inj (h 0 (Nat.zero_lt_succ _))
    rw [DestructorBranches.ext (vs₁ := vs₁) (vs₂ := vs₂) (Nat.succ.inj hl) fun i hi =>
      h (i + 1) (Nat.succ_lt_succ hi)]

theorem DestructorBranches.exists_of_forall {k : Nat} {Γ : Scope} :
    (n : Nat) →
      (P : Nat → (Σ n m a, Term k (((Γ.extend n).extend m).extend a)) → Prop) →
      (∀ i, i < n → ∃ b, P i b) →
        ∃ vs : DestructorBranches k Γ, vs.length = n ∧ ∀ i, i < n → ∃ b, vs.get i = some b ∧ P i b
  | 0, _, _ => ⟨.nil, rfl, fun _ hi => nomatch hi⟩
  | n + 1, P, h => by
    obtain ⟨⟨n₀, m₀, a₀, v⟩, hb⟩ := h 0 (Nat.zero_lt_succ n)
    obtain ⟨vs, hl, hvs⟩ := DestructorBranches.exists_of_forall n (fun i => P (i + 1))
      fun i hi => h (i + 1) (Nat.succ_lt_succ hi)
    refine ⟨.cons n₀ m₀ a₀ v vs, congrArg Nat.succ hl, fun i hi => ?_⟩
    cases i with
    | zero => exact ⟨_, rfl, hb⟩
    | succ i => exact hvs i (Nat.lt_of_succ_lt_succ hi)

theorem Motives.exists_of_forall {k : Nat} {Γ : Scope} :
    (n : Nat) → (P : Nat → (Σ m, Term k ((Γ.extend m).extend 1)) → Prop) →
      (∀ j, j < n → ∃ b, P j b) →
        ∃ Cs : Motives k Γ, Cs.length = n ∧ ∀ j, j < n → ∃ b, Cs.get j = some b ∧ P j b
  | 0, _, _ => ⟨.nil, rfl, fun _ hj => nomatch hj⟩
  | n + 1, P, h => by
    obtain ⟨⟨m, C⟩, hb⟩ := h 0 (Nat.zero_lt_succ n)
    obtain ⟨Cs, hl, hCs⟩ := Motives.exists_of_forall n (fun j => P (j + 1))
      fun j hj => h (j + 1) (Nat.succ_lt_succ hj)
    refine ⟨.cons m C Cs, congrArg Nat.succ hl, fun j hj => ?_⟩
    cases j with
    | zero => exact ⟨_, rfl, hb⟩
    | succ j => exact hCs j (Nat.lt_of_succ_lt_succ hj)

theorem Branches.exists_of_forall {k : Nat} {Γ : Scope} :
    (n : Nat) →
      (P : Nat → (Σ v n m, Term k (((Γ.extend v).extend n).extend m)) → List Grade → Prop) →
      (∀ i, i < n → ∃ (b : Σ v n m, Term k (((Γ.extend v).extend n).extend m))
        (es : Vector Grade b.2.2.1), P i b es.toList) →
        ∃ us : Branches k Γ, us.length = n ∧
          ∀ i, i < n → ∃ b, us.get i = some b ∧ P i b (us.grades i)
  | 0, _, _ => ⟨.nil, rfl, fun _ hi => nomatch hi⟩
  | n + 1, P, h => by
    obtain ⟨⟨v, n₀, m, u⟩, es, hb⟩ := h 0 (Nat.zero_lt_succ n)
    obtain ⟨us, hl, hus⟩ := Branches.exists_of_forall n (fun i => P (i + 1))
      fun i hi => h (i + 1) (Nat.succ_lt_succ hi)
    refine ⟨.cons v n₀ m es u us, congrArg Nat.succ hl, fun i hi => ?_⟩
    cases i with
    | zero => exact ⟨_, rfl, hb⟩
    | succ i => exact hus i (Nat.lt_of_succ_lt_succ hi)

/-! ## Scopes

A scope extended by new variables has as many more entries. -/

theorem Scope.length_extend (Γ : Scope) : (a : Nat) → (Γ.extend a).length = Γ.length + a
  | 0 => rfl
  | a + 1 => (Scope.length_extend (.var :: Γ) a).trans (Nat.succ_add _ _)

/-- Gives the length of the scope of a branch of a recursor. -/
theorem Scope.length_extend_extend (Γ : Scope) (a b : Nat) :
    ((Γ.extend a).extend b).length = Γ.length + (a + b) := by
  rw [Scope.length_extend, Scope.length_extend]
  omega

/-- Gives the length of the scope of a branch of a corecursor. -/
theorem Scope.length_extend_extend_extend (Γ : Scope) (a b c : Nat) :
    (((Γ.extend a).extend b).extend c).length = Γ.length + (a + b + c) := by
  rw [Scope.length_extend, Scope.length_extend, Scope.length_extend]
  omega

/-! ## Positions

A branch or a term at a position is before the end of its list, and the branch at a position has as
many grades as recursive results. -/

theorem Branches.lt_length_of_get {k : Nat} {Γ : Scope} :
    {us : Branches k Γ} → {i : Nat} → {a : Σ v n m, Term k (((Γ.extend v).extend n).extend m)} →
      us.get i = some a → i < us.length
  | .nil, _, _, h => nomatch h
  | .cons .., 0, _, _ => Nat.zero_lt_succ _
  | .cons _ _ _ _ _ us, _ + 1, _, h => Nat.succ_lt_succ (Branches.lt_length_of_get (us := us) h)

theorem Motives.lt_length_of_get {k : Nat} {Γ : Scope} :
    {Cs : Motives k Γ} → {j : Nat} → {a : Σ n, Term k ((Γ.extend n).extend 1)} →
      Cs.get j = some a → j < Cs.length
  | .nil, _, _, h => nomatch h
  | .cons .., 0, _, _ => Nat.zero_lt_succ _
  | .cons _ _ Cs, _ + 1, _, h => Nat.succ_lt_succ (Motives.lt_length_of_get (Cs := Cs) h)

theorem DestructorBranches.lt_length_of_get {k : Nat} {Γ : Scope} :
    {vs : DestructorBranches k Γ} → {i : Nat} →
      {a : Σ n m a, Term k (((Γ.extend n).extend m).extend a)} → vs.get i = some a →
        i < vs.length
  | .nil, _, _, h => nomatch h
  | .cons .., 0, _, _ => Nat.zero_lt_succ _
  | .cons _ _ _ _ vs, _ + 1, _, h =>
    Nat.succ_lt_succ (DestructorBranches.lt_length_of_get (vs := vs) h)

theorem Terms.get_of_lt_length {k : Nat} {Γ : Scope} :
    {ts : Terms k Γ} → {j : Nat} → j < ts.length → ∃ t, ts.get j = some t
  | .nil, _, h => absurd h (Nat.not_lt_zero _)
  | .cons t _, 0, _ => ⟨t, rfl⟩
  | .cons _ ts, _ + 1, h => Terms.get_of_lt_length (ts := ts) (Nat.lt_of_succ_lt_succ h)

theorem Branches.length_grades {k : Nat} {Γ : Scope} :
    {us : Branches k Γ} → {i v n m : Nat} → {u : Term k (((Γ.extend v).extend n).extend m)} →
      us.get i = some ⟨v, n, m, u⟩ → (us.grades i).length = m
  | .nil, _, _, _, _, _, h => nomatch h
  | .cons _ _ _ es _ _, 0, _, _, _, _, h => by
    cases h
    exact es.length_toList
  | .cons _ _ _ _ _ us, _ + 1, _, _, _, _, h => Branches.length_grades (us := us) h

theorem Motives.ext {k : Nat} {Γ : Scope} :
    {Cs₁ Cs₂ : Motives k Γ} → Cs₁.length = Cs₂.length →
      (∀ j, j < Cs₁.length → Cs₁.get j = Cs₂.get j) → Cs₁ = Cs₂
  | .nil, .nil, _, _ => rfl
  | .nil, .cons .., h, _ => nomatch h
  | .cons .., .nil, h, _ => nomatch h
  | .cons _ _ Cs₁, .cons _ _ Cs₂, hl, h => by
    cases Option.some.inj (h 0 (Nat.zero_lt_succ _))
    rw [Motives.ext (Cs₁ := Cs₁) (Cs₂ := Cs₂) (Nat.succ.inj hl) fun j hj =>
      h (j + 1) (Nat.succ_lt_succ hj)]

theorem Branches.ext {k : Nat} {Γ : Scope} :
    {us₁ us₂ : Branches k Γ} → us₁.length = us₂.length →
      (∀ i, i < us₁.length → us₁.get i = us₂.get i ∧ us₁.grades i = us₂.grades i) → us₁ = us₂
  | .nil, .nil, _, _ => rfl
  | .nil, .cons .., h, _ => nomatch h
  | .cons .., .nil, h, _ => nomatch h
  | .cons _ _ _ es₁ _ us₁, .cons _ _ _ es₂ _ us₂, hl, h => by
    obtain ⟨hu, hg⟩ := h 0 (Nat.zero_lt_succ _)
    cases Option.some.inj hu
    cases Vector.toList_inj.1 hg
    rw [Branches.ext (us₁ := us₁) (us₂ := us₂) (Nat.succ.inj hl) fun i hi =>
      h (i + 1) (Nat.succ_lt_succ hi)]

end Sic.Core
