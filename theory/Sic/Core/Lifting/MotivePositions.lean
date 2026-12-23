module

public import Sic.Core.Lifting

/-!
# Positions of the Motives of a Lifting

This module gives the position of the motive of each parameter lifted in the parameters of a
lifting, from the positions of the parameters lifted, and states that no two of these positions are
the same, nor one of them that of a parameter.
The strict positivity of a lifting is declared at these positions.

ADE have no declared types, and no liftings.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {k : Nat}

/-! ## Positions of the Motives

A parameter of a lifting and its motive follow the motives of the parameters before it, so that
their positions are read on the positions of the parameters lifted, which are distinct. -/

/-- The position of the motive of the parameter at the position `i` in the parameters of a lifting
at the parameters at the positions `S`, among which `i` is: the motive follows its parameter, which
follows the motives of the parameters before it. -/
def Lifting.motivePosition (S : List Nat) (i : Nat) : Nat := i + S.countP (· < i) + 1

theorem Lifting.motivePosition_append {S : List Nat} {n i : Nat} (hi : i ≤ n) :
    Lifting.motivePosition (S ++ [n]) i = Lifting.motivePosition S i := by
  have h : ¬ n < i := Nat.not_lt.2 hi
  simp [Lifting.motivePosition, List.countP_append, h]

theorem Lifting.motivePosition_of_lt {S : List Nat} {n : Nat} (h : ∀ i ∈ S, i < n) :
    Lifting.motivePosition S n = n + S.length + 1 := by
  rw [Lifting.motivePosition, List.countP_eq_length.2 fun i hi => decide_eq_true (h i hi)]

theorem Lifting.countP_succ {S : List Nat} (hS : S.Nodup) (n : Nat) :
    S.countP (· < n + 1) = S.countP (· < n) + if n ∈ S then 1 else 0 := by
  induction S with
  | nil => rfl
  | cons i S ih =>
    obtain ⟨hi, hS⟩ := List.nodup_cons.1 hS
    have ih := ih hS
    rw [List.countP_cons, List.countP_cons, ih]
    by_cases h : i = n
    · subst h
      simp [hi]
    · have h₁ : (i < n + 1) = (i < n) := propext
        ⟨fun h' => Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h') h, Nat.lt_succ_of_lt⟩
      have h₂ : (n ∈ i :: S) = (n ∈ S) := propext
        ⟨fun h' => (List.mem_cons.1 h').resolve_left fun e => h e.symm, List.mem_cons_of_mem _⟩
      simp only [h₁, h₂]
      exact Nat.add_right_comm ..

theorem Lifting.countP_mono (S : List Nat) {i j : Nat} (h : i ≤ j) :
    S.countP (· < i) ≤ S.countP (· < j) :=
  List.countP_mono_left fun _ _ hi => decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true hi) h)

/-- The motives of the parameters lifted are at positions in their order. -/
theorem Lifting.motivePosition_inj {S : List Nat} {i j : Nat}
    (h : Lifting.motivePosition S i = Lifting.motivePosition S j) : i = j := by
  unfold Lifting.motivePosition at h
  rcases Nat.lt_trichotomy i j with hij | hij | hij
  · have := Lifting.countP_mono S (Nat.le_of_lt hij)
    omega
  · exact hij
  · have := Lifting.countP_mono S (Nat.le_of_lt hij)
    omega

/-- A parameter is not at the position of the motive of a parameter lifted. -/
theorem Lifting.position_ne_motivePosition {S : List Nat} (hS : S.Nodup) {i j : Nat} (hj : j ∈ S) :
    i + S.countP (· < i) ≠ Lifting.motivePosition S j := by
  unfold Lifting.motivePosition
  rcases Nat.lt_or_ge j i with hij | hij
  · have h₁ : S.countP (· < j + 1) ≤ S.countP (· < i) := Lifting.countP_mono S hij
    have h₂ := Lifting.countP_succ hS j
    rw [ite_eq_left hj] at h₂
    omega
  · have := Lifting.countP_mono S hij
    omega

theorem Scope.length_lifted {S : List Nat} (hS : S.Nodup) :
    (Δ : Scope) → (Δ.lifted S).length = Δ.length + S.countP (· < Δ.length)
  | [] => by
    have h : ∀ S : List Nat, S.countP (· < 0) = 0 := fun S => by
      induction S with
      | nil => rfl
      | cons i S ih => rw [List.countP_cons, ih]; rfl
    exact (h S).symm.trans (Nat.zero_add _).symm
  | e :: Δ => by
    have ih := Scope.length_lifted hS Δ
    have hc := Lifting.countP_succ hS Δ.length
    rw [Scope.lifted, List.length_cons, hc]
    by_cases h : Δ.length ∈ S
    · rw [decide_eq_true h, ite_eq_left h]
      show (Scope.lifted S Δ).length + 1 + 1 = _
      omega
    · rw [decide_eq_false h, ite_eq_right h]
      show (Scope.lifted S Δ).length + 1 = _
      omega

theorem Lifting.cons_ren_level {Δ' Δ : Scope} {e : Scope.Entry} (m : Lifting.Result k)
    (ρ : Lifting k Δ' Δ) {a : Scope.Entry} (z : Var (e :: Δ) a) :
    (b : Bool) → ((Lifting.cons m b ρ).ren z).level =
      match z with
      | .zero => Δ'.length
      | .succ z => (ρ.ren z).level
  | true => by cases z <;> rfl
  | false => by cases z <;> rfl

theorem Lifting.base_ren_level {S : List Nat} (hS : S.Nodup) (mv : Nat → Lifting.Result k) :
    (Δ : Scope) → {a : Scope.Entry} → (z : Var Δ a) →
      ((Lifting.base S mv Δ).ren z).level = z.level + S.countP (· < z.level)
  | _ :: Δ, _, .zero => (Lifting.cons_ren_level _ _ _ _).trans (Scope.length_lifted hS Δ)
  | _ :: Δ, _, .succ z => (Lifting.cons_ren_level _ _ _ _).trans (Lifting.base_ren_level hS mv Δ z)

theorem Lifting.base_motive_level {S : List Nat} (hS : S.Nodup) (mv : Nat → Lifting.Result k) :
    (Δ : Scope) → {a : Scope.Entry} → (z : Var Δ a) → z.level ∈ S →
      ∃ w : Var (Δ.lifted S) a.motive, (Lifting.base S mv Δ).motive z = some (w, mv z.level) ∧
        w.level = Lifting.motivePosition S z.level
  | e :: Δ, _, .zero, hz => by
    have hl := Scope.length_lifted hS Δ
    have hz : Δ.length ∈ S := hz
    have hc : ∀ b, b = true → ∃ w : Var (Scope.liftedCons b e (Scope.lifted S Δ)) e.motive,
        (Lifting.cons (mv Δ.length) b (Lifting.base S mv Δ)).motive .zero =
          some (w, mv Δ.length) ∧ w.level = (Scope.lifted S Δ).length + 1 := by
      rintro _ rfl
      exact ⟨.zero, rfl, rfl⟩
    obtain ⟨w, hw, hwl⟩ := hc _ (decide_eq_true hz)
    exact ⟨w, hw, hwl.trans (by rw [hl]; rfl)⟩
  | e :: Δ, a, .succ z, hz => by
    obtain ⟨w, hw, hwl⟩ := Lifting.base_motive_level hS mv Δ z hz
    have hc : ∀ b, ∃ w' : Var (Scope.liftedCons b e (Scope.lifted S Δ)) a.motive,
        (Lifting.cons (mv Δ.length) b (Lifting.base S mv Δ)).motive (.succ z) =
          some (w', mv z.level) ∧ w'.level = w.level := by
      intro b
      cases b with
      | true => exact ⟨.succ (.succ w), by simp only [Lifting.cons, hw]; rfl, rfl⟩
      | false => exact ⟨.succ w, by simp only [Lifting.cons, Lifting.lift, hw]; rfl, rfl⟩
    obtain ⟨w', hw', hwl'⟩ := hc _
    exact ⟨w', hw', hwl'.trans hwl⟩

theorem Lifting.base_motive_mem {S : List Nat} (mv : Nat → Lifting.Result k) :
    (Δ : Scope) → {a : Scope.Entry} → (z : Var Δ a) → ((Lifting.base S mv Δ).motive z).isSome →
      z.level ∈ S
  | e :: Δ, _, .zero, hz => by
    have hc : ∀ b, ((Lifting.cons (e := e) (mv Δ.length) b (Lifting.base S mv Δ)).motive
        .zero).isSome → b = true := by
      intro b h
      cases b with
      | true => rfl
      | false => exact nomatch h
    exact of_decide_eq_true (hc _ hz)
  | e :: Δ, _, .succ z, hz => by
    refine Lifting.base_motive_mem mv Δ z ?_
    have hc : ∀ b, ((Lifting.cons (e := e) (mv Δ.length) b (Lifting.base S mv Δ)).motive
        (.succ z)).isSome → ((Lifting.base S mv Δ).motive z).isSome := by
      intro b h
      cases b <;> exact (Option.isSome_map ..).symm.trans h
    exact hc _ hz

end Sic.Core
