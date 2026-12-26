module

public import Sic.Core.Nesting

/-!
# Nestings at the Mark of One Type of a Block

The destructors of a codata type that has a lifting hold no other type of their block, so that the
nesting of the block is that of this type alone, whose mark the lifting changes for its own.
This module states what such a nesting holds.

ADE have no declared types, and no nesting.
-/

@[expose] public section

namespace Sic.Core

variable {k : Nat} {α : Type}

mutual

/-- A type that holds one type of the block alone has the nesting that the mark of this type alone
gives. -/
theorem Term.nest_marks_singleton {names : List Name} {D : Name}
    (hD : D ∈ names) (f : Name → α) : {Γ : Scope} → (Λ : Nesting α Γ) → (B : Term k Γ) →
    (B.blockNest names).HoldsOnly D →
      B.nest (Nest.marks names f) @Λ = B.nest (Nest.marks [D] f) @Λ
  | _, _, .var _ _, _ => rfl
  | _, Λ, .inst E _ _ _ as, h => by
    simp only [Term.blockNest, Term.nest, Nest.marks] at h ⊢
    by_cases hE : E ∈ names
    · simp only [hE, ↓reduceIte] at h ⊢
      cases (h : E = D)
      simp only [id, ite_true, List.mem_singleton]
    · have hE' : ¬ E ∈ [D] := fun h' => hE (List.mem_singleton.1 h' ▸ hD)
      simp only [hE, hE', ↓reduceIte] at h ⊢
      refine congrArg Nest.ofArgs (InstanceArgs.nest_marks_singleton hD f @Λ as ?_)
      unfold Nest.ofArgs at h
      split at h
      · rename_i hp
        exact fun ν hν => by
          rw [Nest.isPlain_iff.1 (List.all_eq_true.1 hp ν hν)]; trivial
      · exact fun ν hν => Nest.AllHoldOnly.mem h hν
  | _, _, .sort _, _ | _, _, .const .., _ | _, _, .ctor .., _ | _, _, .recursor .., _
  | _, _, .obs .., _ | _, _, .corec .., _ | _, _, .equality .., _ | _, _, .refl .., _
  | _, _, .transp .., _ | _, _, .propExt .., _ | _, _, .proj .., _ | _, _, .coind .., _ => rfl

theorem InstanceArgs.nest_marks_singleton {names : List Name} {D : Name}
    (hD : D ∈ names) (f : Name → α) : {Γ Δ : Scope} → (Λ : Nesting α Γ) →
    (as : InstanceArgs k Γ Δ) →
    (∀ ν ∈ as.nest (Nest.marks names id) Nesting.plain, ν.HoldsOnly D) →
      as.nest (Nest.marks names f) @Λ = as.nest (Nest.marks [D] f) @Λ
  | _, _, _, .nil, _ => rfl
  | _, _, Λ, .snoc as B, h => by
    unfold InstanceArgs.nest at h ⊢
    rw [Term.nest_marks_singleton hD f _ B (by
        have := h _ (.head _)
        rwa [Nesting.liftN_plain_eq] at this),
      InstanceArgs.nest_marks_singleton hD f @Λ as fun ν hν => h ν (.tail _ hν)]

end

mutual

/-- A type that holds the type `D` holds the object that a mark of `D` alone gives it. -/
theorem Term.holds_of_marked {D : Name} {a : α} :
    {Γ : Scope} → (Λ : Nesting α Γ) → (B : Term k Γ) →
    B.nest (Nest.marks [D] id) Nesting.plain ≠ .plain →
      (B.nest (Nest.marks [D] fun _ => a) @Λ).Holds a
  | _, _, .var _ _, h => absurd rfl h
  | _, Λ, .inst E _ _ _ as, h => by
    simp only [Term.nest, Nest.marks] at h ⊢
    by_cases hE : E ∈ [D]
    · simp only [hE, ↓reduceIte]
      exact .direct
    · simp only [hE, ↓reduceIte] at h ⊢
      unfold Nest.ofArgs at h
      split at h
      · exact absurd rfl h
      · rename_i hp
        obtain ⟨μ, hμ, ha⟩ := InstanceArgs.holds_of_marked (a := a) @Λ as hp
        exact .ofArgs hμ ha
  | _, _, .sort _, h | _, _, .const .., h | _, _, .ctor .., h | _, _, .recursor .., h
  | _, _, .obs .., h | _, _, .corec .., h | _, _, .equality .., h | _, _, .refl .., h
  | _, _, .transp .., h | _, _, .propExt .., h | _, _, .proj .., h
  | _, _, .coind .., h => absurd rfl h

theorem InstanceArgs.holds_of_marked {D : Name} {a : α} :
    {Γ Δ : Scope} → (Λ : Nesting α Γ) → (as : InstanceArgs k Γ Δ) →
    ¬ (as.nest (Nest.marks [D] id) Nesting.plain).all Nest.isPlain = true →
      ∃ μ ∈ as.nest (Nest.marks [D] fun _ => a) @Λ, μ.Holds a
  | _, _, _, .nil, h => absurd rfl h
  | _, _, Λ, .snoc as B, h => by
    unfold InstanceArgs.nest at h ⊢
    rw [List.all_cons, Bool.and_eq_true, Nesting.liftN_plain_eq, Nest.isPlain_iff] at h
    by_cases hB : B.nest (Nest.marks [D] id) Nesting.plain = .plain
    · obtain ⟨μ, hμ, ha⟩ := InstanceArgs.holds_of_marked (a := a) @Λ as fun h' => h ⟨hB, h'⟩
      exact ⟨μ, .tail _ hμ, ha⟩
    · exact ⟨_, .head _, Term.holds_of_marked _ B hB⟩

end

/-- A type that holds a type of the block below another one is not itself at a position. -/
theorem Term.nest_marks_ne_direct {Γ : Scope} {names : List Name} {D : Name}
    (hD : D ∈ names) (f : Name → α) (Λ : Nesting α Γ) {μs : List (Nest Name)} {x : α} :
    (B : Term k Γ) → B.blockNest names = .inst μs → B.nest (Nest.marks [D] f) @Λ ≠ .direct x
  | .inst E _ _ _ as, h => by
    simp only [Term.blockNest, Term.nest, Nest.marks] at h ⊢
    by_cases hE : E ∈ names
    · simp only [hE, ↓reduceIte] at h
      exact nomatch h
    · have hE' : ¬ E ∈ [D] := fun h' => hE (List.mem_singleton.1 h' ▸ hD)
      simp only [hE', ↓reduceIte]
      exact Nest.ofArgs_ne_direct _ _
  | .var _ _, h => nomatch h
  | .sort _, h | .const .., h | .ctor .., h | .recursor .., h
  | .obs .., h | .corec .., h | .equality .., h | .refl .., h
  | .transp .., h | .propExt .., h | .proj .., h | .coind .., h => nomatch h

end Sic.Core
