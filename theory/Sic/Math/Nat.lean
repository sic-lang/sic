module

/-!
# Natural Numbers

This module holds a property of the natural numbers that Lean does not provide, by which a recursion
on a number reads the facts of the numbers below it.

ADE have no counterpart of this property.
-/

@[expose] public section

theorem Nat.forall_lt {P : Nat → Prop} (h : ∀ m, P m) (n : Nat) : ∀ m, m < n → P m :=
  fun m _ => h m
