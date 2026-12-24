module

public import Sic.Core.Meaning.Levels.Results
public import Sic.Core.Substitution.Heads
import Sic.Core.Lifting.Functionality
import Sic.Core.Lifting.Substitution
import Sic.Core.Syntax.Signature

/-!
# Liftings of the Types of the Same Declared Types

This module states that the liftings of two types of the same declared types, at equal levels, down
to the positions of their nesting give the recursive results equal levels, the same factor and the
same ownership.
The recursive results of two terms of such types are so corecursors of one lifting, at the same
grades and at equal levels.

The positions of the two types alone do not give it: a parameter that no field and no result of a
destructor mentions has an argument that is lifted at a position that no term of the type reaches.

ADE have no declared types, and no nesting.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

/-! ## Results of the Types of a Block -/

/-- The liftings `ρ₁` and `ρ₂` give the results that are the motives of a type of the block equal
levels, the same factor and the same ownership. -/
def Lifting.SameBlockResults {k : Nat} {Γ' Γ : Scope} (ρ₁ ρ₂ : Lifting k Γ' Γ) : Prop :=
  ∀ D b₁ b₂, ρ₁.block D = some b₁ → ρ₂.block D = some b₂ →
    Lifting.Result.LevelEquiv ⟨b₁.level, b₁.factor, b₁.ownership⟩
      ⟨b₂.level, b₂.factor, b₂.ownership⟩

namespace Lifting.SameBlockResults

variable {k : Nat} {Γ' Γ : Scope} {ρ₁ ρ₂ : Lifting k Γ' Γ}

theorem weaken (h : ρ₁.SameBlockResults ρ₂) {e : Scope.Entry} :
    (ρ₁.weaken (e := e)).SameBlockResults ρ₂.weaken := fun D b₁ b₂ h₁ h₂ => by
  obtain ⟨c₁, hc₁, rfl⟩ := Option.map_eq_some_iff.1 h₁
  obtain ⟨c₂, hc₂, rfl⟩ := Option.map_eq_some_iff.1 h₂
  exact h D c₁ c₂ hc₁ hc₂

theorem lift (h : ρ₁.SameBlockResults ρ₂) {e : Scope.Entry} :
    (ρ₁.lift (e := e)).SameBlockResults ρ₂.lift := fun D b₁ b₂ h₁ h₂ => by
  obtain ⟨c₁, hc₁, rfl⟩ := Option.map_eq_some_iff.1 h₁
  obtain ⟨c₂, hc₂, rfl⟩ := Option.map_eq_some_iff.1 h₂
  exact h D c₁ c₂ hc₁ hc₂

theorem liftN : {Γ' Γ : Scope} → {ρ₁ ρ₂ : Lifting k Γ' Γ} → ρ₁.SameBlockResults ρ₂ → (n : Nat) →
    (ρ₁.liftN n).SameBlockResults (ρ₂.liftN n)
  | _, _, _, _, h, 0 => h
  | _, _, _, _, h, n + 1 => h.lift.liftN n

theorem set (h : ρ₁.SameBlockResults ρ₂) (N : Name) {b₁ b₂ : Lifting.BlockMotive k Γ' Γ}
    (hb : Lifting.Result.LevelEquiv ⟨b₁.level, b₁.factor, b₁.ownership⟩
      ⟨b₂.level, b₂.factor, b₂.ownership⟩) :
    (ρ₁.set N b₁).SameBlockResults (ρ₂.set N b₂) := by
  intro E c₁ c₂ h₁ h₂
  simp only [Lifting.set] at h₁ h₂
  by_cases hE : E = N
  · rw [ite_eq_left hE] at h₁ h₂
    cases h₁
    cases h₂
    exact hb
  · rw [ite_eq_right hE] at h₁ h₂
    exact h _ _ _ h₁ h₂

end Lifting.SameBlockResults

/-! ## Results of the Liftings of Two Types -/

mutual

/-- The liftings of two types of the same declared types at equal levels, down to the positions of
their nesting, give the recursive result equal levels, the same factor and the same ownership, when
no variable is lifted and the types of the block give theirs so. -/
theorem Term.Lifts.result_levelEquiv {sig : Signature} (hd : sig.Distinct) {k : Nat}
    {v : Lifting.Variables} :
    {Γ' Γ : Scope} → {ρ₁ ρ₂ : Lifting k Γ' Γ} → {n : Nest Name} → {u₁ u₂ : Term k Γ'} →
      {A₁ A₂ : Term k Γ} → {A₁' A₂' : Term k Γ'} → {m₁ m₂ : Lifting.Result k} →
      Term.Lifts sig v ρ₁ n u₁ A₁ A₁' m₁ → Term.Lifts sig v ρ₂ n u₂ A₂ A₂' m₂ →
      (∀ {a} (x : Var Γ a), ρ₁.motive x = none) → (∀ {a} (x : Var Γ a), ρ₂.motive x = none) →
      ρ₁.SameBlockResults ρ₂ → A₁.SameHeads Level.ListEquiv n A₂ → m₁.LevelEquiv m₂
  | _, _, _, _, _, _, _, _, _, _, _, _, _, .var (x := x) hx _, _, hρ₁, _, _, _ =>
    nomatch (hρ₁ x).symm.trans hx
  | _, _, _, _, _, _, _, _, _, _, _, _, _, .block hD₁, h₂, _, _, hb, _ => by
    cases h₂ with
    | block hD₂ => exact hb _ _ _ hD₁ hD₂
    | inst _ _ hn => exact absurd rfl (hn _)
  | _, _, _, _, n, _, _, _, _, _, _, _, _,
      .inst (decl := decl) (ps := ps) (ms := ms₁) h hD hn hI hνs hasu has _ _ hS _ _ hπ, h₂,
      hρ₁, hρ₂, hb, hA => by
    have ih := fun {as₂ : InstanceArgs k _ decl.uniformScope} {S₂ : List Nat}
      {ms₂ : List (Lifting.Result k)} {Δ₂' : Scope} {as₂' : InstanceArgs k _ Δ₂'}
      (has₂ : InstanceArgs.Lifts sig v _ _ as₂ S₂ ms₂ as₂') =>
        has.results_listEquiv hd has₂ hρ₁ hρ₂ hb
    cases n with
    | plain =>
      exact (has.not_avoidsLifted (hνs.symm.trans List.drop_nil) hS
        fun x hx => by rw [hρ₁ x] at hx; exact nomatch hx).elim
    | direct E => exact absurd rfl (hn E)
    | inst μs =>
      obtain ⟨_, _, _, _, _, _, _, _, e₁, e₂, hls, hs⟩ := hA
      injection e₁ with _ hΔ hD' hqs hls' hps has'
      subst hΔ hD' hqs hls' hps
      cases eq_of_heq has'
      cases h₂ with
      | inst h' hD₂ _ hI₂ hνs₂ hasu₂ has₂ _ _ _ _ _ hπ₂ =>
        injection e₂ with _ _ hD' hqs hls' hps has'
        subst hD' hqs hls' hps
        obtain rfl := Entry.typeDeclaration.inj (hd.entry_unique h h' hD hD₂)
        cases eq_of_heq has'
        subst hνs hasu hνs₂ hasu₂
        obtain rfl := InstanceArgs.Lifts.positions_eq hρ₁ hρ₂ has has₂
        have hms := ih has₂ (hs.uniform decl.varying)
        rw [Lifting.Variables.grades, ← hms.grades] at hπ₂
        exact ⟨Level.joins_equiv hms.levels (Level.subst_equiv (hls.getFin hI.levels hI₂.levels) _),
          Term.Factor.unique_inst hd hπ (hπ₂.inst_congr _ _ _ fun _ => rfl) fun _ => rfl, rfl⟩

/-- The liftings of the arguments of two instances of the same declared types at equal levels, down
to the positions of their nestings, give the recursive results equal levels, the same factors and
the same ownerships, when no variable is lifted and the types of the block give theirs so. -/
theorem InstanceArgs.Lifts.results_listEquiv {sig : Signature} (hd : sig.Distinct) {k : Nat}
    {v : Lifting.Variables} :
    {Γ' Γ : Scope} → {ρ₁ ρ₂ : Lifting k Γ' Γ} → {ns : List (Nest Name)} → {Δ : Scope} →
      {as₁ as₂ : InstanceArgs k Γ Δ} → {S₁ S₂ : List Nat} → {ms₁ ms₂ : List (Lifting.Result k)} →
      {Δ₁' Δ₂' : Scope} → {as₁' : InstanceArgs k Γ' Δ₁'} → {as₂' : InstanceArgs k Γ' Δ₂'} →
      InstanceArgs.Lifts sig v ρ₁ ns as₁ S₁ ms₁ as₁' →
      InstanceArgs.Lifts sig v ρ₂ ns as₂ S₂ ms₂ as₂' →
      (∀ {a} (x : Var Γ a), ρ₁.motive x = none) → (∀ {a} (x : Var Γ a), ρ₂.motive x = none) →
      ρ₁.SameBlockResults ρ₂ → as₁.SameHeads Level.ListEquiv ns as₂ →
        Lifting.Result.ListEquiv ms₁ ms₂
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, .nil, h₂, _, _, _, _ => by
    cases h₂
    exact .nil
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, .lifted has₁ hB₁, h₂, hρ₁, hρ₂, hb,
      hA => by
    cases h₂ with
    | absent _ _ hn => exact (hB₁.not_avoidsLifted hn (Term.avoidsLifted_of_none hρ₁ _ _)).elim
    | lifted has₂ hB₂ =>
      exact (has₁.results_listEquiv hd has₂ hρ₁ hρ₂ hb hA.of_snoc.2).append
        (.cons (hB₁.result_levelEquiv hd hB₂
          (Lifting.weaken_motive_eq_none (Lifting.liftN_motive_eq_none hρ₁ _))
          (Lifting.weaken_motive_eq_none (Lifting.liftN_motive_eq_none hρ₂ _))
          (hb.liftN _).weaken hA.of_snoc.1) .nil)
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, .absent has₁ _ hn, h₂, hρ₁, hρ₂, hb, hA => by
    cases h₂ with
    | lifted _ hB₂ => exact (hB₂.not_avoidsLifted hn (Term.avoidsLifted_of_none hρ₂ _ _)).elim
    | absent has₂ _ _ => exact has₁.results_listEquiv hd has₂ hρ₁ hρ₂ hb hA.of_snoc.2

end

end Sic.Core
