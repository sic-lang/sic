module

public import Sic.Core.Results

/-!
# Substituted Vectors

This module defines the vector `γ[Ψ]` of a term substituted, which counts the uses `Ψ i` of what a
substitution gives each variable `i` as many times as the grade `γ i` of the variable says, and
proves the laws by which the substitution of the usage follows its rules one by one: the vector
substituted commutes with the operations of the vectors, keeps their order, and commutes with their
extensions under the variables that the substitution lifts.

ADE: [`substₘ`][ADE], in `Graded/Substitution.agda`.
-/

@[expose] public section

namespace Sic.Grading.GradeVector

open Sic.Core

/-! ## Vector of a Substitution

The vector `γ[Ψ]` is the sum of the vectors `Ψ i`, each multiplied by the grade `γ i`. -/

/-- `γ[Ψ]`: the sum of the vectors `Ψ i` of the variables, each multiplied by its grade in `γ`.

ADE: [`_<*_`][ADE], in `Graded/Substitution.agda`. -/
def subst {l : Nat} : {n : Nat} → GradeVector n → (Fin n → GradeVector l) → GradeVector l
  | 0, _, _ => 𝟘ᶜ
  | _ + 1, γ, Ψ => (γ 0 ·ᶜ Ψ 0) +ᶜ subst (fun i => γ i.succ) (fun i => Ψ i.succ)

/-- The vectors of a substitution under a new variable, which the substitution gives itself. -/
def substLift {n l : Nat} (Ψ : Fin n → GradeVector l) : Fin (n + 1) → GradeVector (l + 1) :=
  Fin.cases (𝟘ᶜ ∙ Grade.one) fun i => Ψ i ∙ Grade.zero

/-- The vectors of a substitution under the new variables of `n` entries. -/
def substLiftN {Γ Δ : Scope} : (n : Nat) → (Fin Δ.length → GradeVector Γ.length) →
    Fin (Δ.extend n).length → GradeVector (Γ.extend n).length
  | 0, Ψ => Ψ
  | n + 1, Ψ => substLiftN (Γ := .var :: Γ) (Δ := .var :: Δ) n (substLift Ψ)

/-- The vectors of the substitution that gives each variable itself. -/
def units {n : Nat} : Fin n → GradeVector n := fun i => update 𝟘ᶜ i Grade.one

/-! ## Laws of the Vector of a Substitution

The vector substituted commutes with the operations of the vectors and keeps their order. -/

theorem add_add_add_comm {n : Nat} (a b c d : GradeVector n) :
    (a +ᶜ b) +ᶜ (c +ᶜ d) = (a +ᶜ c) +ᶜ (b +ᶜ d) := by
  rw [(module Grade.modality).add_assoc, ← (module Grade.modality).add_assoc b,
    (module Grade.modality).add_comm b c, (module Grade.modality).add_assoc,
    ← (module Grade.modality).add_assoc]

/-- ADE: [`<*-zeroˡ`][ADE], in `Graded/Substitution/Properties.agda`. -/
theorem subst_zero {l : Nat} : {n : Nat} → (Ψ : Fin n → GradeVector l) →
    subst (𝟘ᶜ : GradeVector n) Ψ = 𝟘ᶜ
  | 0, _ => rfl
  | _ + 1, Ψ => by
    show (Grade.zero ·ᶜ Ψ 0) +ᶜ subst 𝟘ᶜ (fun i => Ψ i.succ) = 𝟘ᶜ
    rw [subst_zero, (module Grade.modality).zero_smul, (module Grade.modality).zero_add]

/-- ADE: [`<*-distrib-+ᶜ`][ADE], in `Graded/Substitution/Properties.agda`. -/
theorem subst_add {l : Nat} : {n : Nat} → (γ δ : GradeVector n) → (Ψ : Fin n → GradeVector l) →
    subst (γ +ᶜ δ) Ψ = γ.subst Ψ +ᶜ δ.subst Ψ
  | 0, _, _, _ => ((module Grade.modality).zero_add _).symm
  | _ + 1, γ, δ, Ψ => by
    show ((γ 0 + δ 0) ·ᶜ Ψ 0) +ᶜ subst ((fun i => γ i.succ) +ᶜ (fun i => δ i.succ))
      (fun i => Ψ i.succ) = _
    rw [subst_add, (module Grade.modality).add_smul, add_add_add_comm]
    rfl

/-- ADE: [`<*-distrib-·ᶜ`][ADE], in `Graded/Substitution/Properties.agda`. -/
theorem subst_smul {l : Nat} : {n : Nat} → (p : Grade) → (γ : GradeVector n) →
    (Ψ : Fin n → GradeVector l) → subst (p ·ᶜ γ) Ψ = p ·ᶜ γ.subst Ψ
  | 0, p, _, _ => ((module Grade.modality).smul_zero p).symm
  | _ + 1, p, γ, Ψ => by
    show ((p * γ 0) ·ᶜ Ψ 0) +ᶜ subst (p ·ᶜ (fun i => γ i.succ)) (fun i => Ψ i.succ) = _
    rw [subst_smul, (module Grade.modality).mul_smul, ← (module Grade.modality).smul_add]
    rfl

/-- ADE: [`<*-monotone`][ADE], in `Graded/Substitution/Properties.agda`. -/
theorem subst_le {l : Nat} : {n : Nat} → {γ δ : GradeVector n} → (Ψ : Fin n → GradeVector l) →
    γ ≤ᶜ δ → γ.subst Ψ ≤ᶜ δ.subst Ψ
  | 0, _, _, _, _ => fun _ => Grade.le_refl _
  | _ + 1, _, _, Ψ, h =>
    Math.Vector.add_le_add Grade.modality
      (fun j => (by decide : ∀ a b c : Grade, a ≤ b → a * c ≤ b * c) _ _ _ (h 0))
      (subst_le (fun i => Ψ i.succ) fun i => h i.succ)

/-- The zero vector updated at a variable with a grade, substituted, is the vector of the variable
multiplied by the grade. -/
theorem subst_update {l : Nat} : {n : Nat} → (i : Fin n) → (p : Grade) →
    (Ψ : Fin n → GradeVector l) → subst (update 𝟘ᶜ i p) Ψ = p ·ᶜ Ψ i
  | _ + 1, i, p, Ψ => by
    cases i using Fin.cases with
    | zero =>
      show (p ·ᶜ Ψ 0) +ᶜ subst (fun j => update 𝟘ᶜ 0 p j.succ) (fun j => Ψ j.succ) = _
      rw [show (fun j : Fin _ => update 𝟘ᶜ 0 p j.succ) = 𝟘ᶜ from funext fun j => by
          show (if j.succ = 0 then p else Grade.zero) = Grade.zero
          split
          · exact absurd ‹_› (Fin.succ_ne_zero j)
          · rfl, subst_zero, (module Grade.modality).add_comm,
        (module Grade.modality).zero_add]
    | succ i =>
      show (Grade.zero ·ᶜ Ψ 0) +ᶜ subst (fun j => update 𝟘ᶜ i.succ p j.succ) (fun j => Ψ j.succ) = _
      rw [show (fun j => update 𝟘ᶜ i.succ p j.succ) = update 𝟘ᶜ i p from funext fun j => by
          show (if j.succ = i.succ then p else Grade.zero) = (if j = i then p else Grade.zero)
          simp only [Fin.succ_inj], subst_update i p, (module Grade.modality).zero_smul,
        (module Grade.modality).zero_add]

theorem subst_extend_zero {l : Nat} : {n : Nat} → (γ : GradeVector n) →
    (Ψ : Fin n → GradeVector l) → γ.subst (fun i => Ψ i ∙ Grade.zero) = γ.subst Ψ ∙ Grade.zero
  | 0, _, _ => funext fun i => by cases i using Fin.cases <;> rfl
  | _ + 1, γ, Ψ => by
    show (γ 0 ·ᶜ (Ψ 0 ∙ Grade.zero)) +ᶜ
      subst (fun i => γ i.succ) (fun i => Ψ i.succ ∙ Grade.zero) = _
    rw [subst_extend_zero, (Math.Vector.extend_commutes (zero := Grade.zero)).smul_extend,
      (Math.Vector.extend_commutes (zero := Grade.zero)).add_extend,
      Grade.modality.semiring.mul_zero,
      Grade.modality.semiring.zero_add]
    rfl

/-- A vector extended, substituted under the new variable, is the vector substituted, extended. -/
theorem subst_extend {l n : Nat} (γ : GradeVector n) (p : Grade) (Ψ : Fin n → GradeVector l) :
    subst (γ ∙ p) (substLift Ψ) = γ.subst Ψ ∙ p := by
  show (p ·ᶜ (𝟘ᶜ ∙ Grade.one)) +ᶜ subst γ (fun i => Ψ i ∙ Grade.zero) = _
  rw [subst_extend_zero, (Math.Vector.extend_commutes (zero := Grade.zero)).smul_extend,
      (Math.Vector.extend_commutes (zero := Grade.zero)).add_extend,
      (module Grade.modality).smul_zero,
    (module Grade.modality).zero_add, Grade.modality.semiring.mul_one,
    Grade.modality.semiring.add_zero]

theorem units_succ {n : Nat} : (units : Fin (n + 1) → GradeVector (n + 1)) = substLift units :=
  funext fun i => funext fun j => by
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [units, substLift, update, extend, Fin.succ_inj] <;> rfl

/-- A vector substituted by the vectors of the variables themselves is the vector.

ADE: [`<*-identityˡ`][ADE], in `Graded/Substitution/Properties.agda`. -/
theorem subst_units : {n : Nat} → (γ : GradeVector n) → γ.subst units = γ
  | 0, _ => funext fun i => nomatch i
  | _ + 1, γ => by
    have h : γ = (fun i => γ i.succ) ∙ γ 0 := funext fun i => by cases i using Fin.cases <;> rfl
    rw [units_succ, h, subst_extend, subst_units]

/-! ## Extensions of the Vector of a Substitution

The vector substituted commutes with the extensions of the vectors under the variables that the
substitution lifts. -/

theorem subst_extendParams {Γ : Scope} : {Δ : Scope} → (γ : GradeVector Δ.length) → (r : Grade) →
    (ps : List Parameter) → (Ψ : Fin Δ.length → GradeVector Γ.length) →
      (γ.extendParams r ps).subst (substLiftN ps.length Ψ) = (γ.subst Ψ).extendParams r ps
  | _, _, _, [], _ => rfl
  | _, γ, r, p :: ps, Ψ =>
    (subst_extendParams (Γ := .var :: Γ) (Δ := .var :: _) (γ ∙ (r * p.usage)) r ps
      (substLift Ψ)).trans
      (congrArg (fun δ => extendParams δ r ps) (subst_extend γ _ Ψ))

theorem subst_extendGrades {Γ : Scope} : {Δ : Scope} → (γ : GradeVector Δ.length) →
    (g : Nat → Grade) → (ps : List Parameter) → (Ψ : Fin Δ.length → GradeVector Γ.length) →
      (γ.extendGrades g ps).subst (substLiftN ps.length Ψ) = (γ.subst Ψ).extendGrades g ps
  | _, _, _, [], _ => rfl
  | _, γ, g, _ :: ps, Ψ =>
    (subst_extendGrades (Γ := .var :: Γ) (Δ := .var :: _) (γ ∙ g 0) (fun l => g (l + 1)) ps
      (substLift Ψ)).trans
      (congrArg (fun δ => extendGrades δ (fun l => g (l + 1)) ps) (subst_extend γ _ Ψ))

theorem subst_extendResults {Γ : Scope} : {Δ : Scope} → (γ : GradeVector Δ.length) →
    (e : Nat → Grade) → (ns : List (Nest Name)) → (ps : List Parameter) →
    (Ψ : Fin Δ.length → GradeVector Γ.length) →
      (γ.extendResults e ns ps).subst (substLiftN (Telescope.nestResultParams ns ps).length Ψ) =
        (γ.subst Ψ).extendResults e ns ps
  | _, γ, e, .direct _ :: ns, _ :: ps, Ψ | _, γ, e, .inst _ :: ns, _ :: ps, Ψ =>
    (subst_extendResults (Γ := .var :: Γ) (Δ := .var :: _) (γ ∙ e 0) (fun l => e (l + 1)) ns ps
      (substLift Ψ)).trans
      (congrArg (fun δ => extendResults δ (fun l => e (l + 1)) ns ps) (subst_extend γ _ Ψ))
  | _, γ, e, .plain :: ns, _ :: ps, Ψ => subst_extendResults γ (fun l => e (l + 1)) ns ps Ψ
  | _, _, _, [], _, _ | _, _, _, .direct _ :: _, [], _ | _, _, _, .inst _ :: _, [], _
  | _, _, _, .plain :: _, [], _ => rfl

end Sic.Grading.GradeVector
