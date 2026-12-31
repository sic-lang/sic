module

/-!
# Natural Numbers

This module holds the properties of the natural numbers that Lean does not provide, on what holds of
every number below a bound.

ADE have no counterpart of these properties.
-/

@[expose] public section

theorem Nat.forall_lt {P : Nat → Prop} (h : ∀ m, P m) (n : Nat) : ∀ m, m < n → P m :=
  fun m _ => h m

/-- When every number below `n` satisfies `P` or gives `Q`, all satisfy `P`, or `Q` holds. -/
theorem Nat.forall_or_of_forall_lt {P : Nat → Prop} {Q : Prop} : (n : Nat) →
    (∀ i, i < n → P i ∨ Q) → (∀ i, i < n → P i) ∨ Q
  | 0, _ => .inl fun _ h => nomatch h
  | n + 1, h => by
    rcases Nat.forall_or_of_forall_lt n fun i hi => h i (Nat.lt_succ_of_lt hi) with h₁ | hQ
    · rcases h n (Nat.lt_succ_self n) with hn | hQ
      · refine .inl fun i hi => ?_
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact h₁ i hi
        · exact hn
      · exact .inr hQ
    · exact .inr hQ
