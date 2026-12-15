module

public import Sic.Core.Usage

/-!
# Product of the Mode of the Usage

This module proves that a derivation of usage in the mode `m` gives one in the mode `m' ·ᵐ m`, whose
vector is the vector of the derivation multiplied by `⌜m'⌝`, which the substitution of the usage
reads to check a substituted term in a more erased mode than the variable it replaces.
Every grade that the syntax fixes is scaled by the grade of the mode in the rules, the grades of the
recursive results of a recursor included, so that the product scales them all.
The proof is by mutual structural recursion on the derivations, in the clause `where` of the
theorem.
-/

@[expose] public section

namespace Sic.Grading.GradeVector

open Sic.Core

/-! ## Scaled Extensions

A vector extended, multiplied by a grade, is the vector multiplied by the grade, extended by the
grades multiplied by it. -/

theorem smul_extendParams {Γ : Scope} (c : Grade) :
    (γ : GradeVector Γ.length) → (r : Grade) → (ps : List Parameter) →
      c ·ᶜ γ.extendParams r ps = GradeVector.extendParams (c ·ᶜ γ) (c * r) ps
  | _, _, [] => rfl
  | γ, r, p :: ps => by
    show c ·ᶜ extendParams (Γ := .var :: Γ) (γ ∙ (r * p.usage)) r ps =
      extendParams (Γ := .var :: Γ) ((c ·ᶜ γ) ∙ ((c * r) * p.usage)) (c * r) ps
    rw [smul_extendParams (Γ := .var :: Γ),
      (Math.Vector.extend_commutes (zero := Grade.zero)).smul_extend,
      ← Grade.modality.semiring.mul_assoc]

theorem smul_extendGrades {Γ : Scope} (c : Grade) :
    (γ : GradeVector Γ.length) → (g : Nat → Grade) → (ps : List Parameter) →
      c ·ᶜ γ.extendGrades g ps = GradeVector.extendGrades (c ·ᶜ γ) (fun l => c * g l) ps
  | _, _, [] => rfl
  | γ, g, _ :: ps => by
    show c ·ᶜ extendGrades (Γ := .var :: Γ) (γ ∙ g 0) (fun b => g (b + 1)) ps = _
    rw [smul_extendGrades (Γ := .var :: Γ),
      (Math.Vector.extend_commutes (zero := Grade.zero)).smul_extend]
    rfl

theorem smul_extendResults {Γ : Scope} (c : Grade) :
    (γ : GradeVector Γ.length) → (e : Nat → Grade) → (ns : List (Nest Name)) →
      (ps : List Parameter) →
      c ·ᶜ γ.extendResults e ns ps =
        GradeVector.extendResults (c ·ᶜ γ) (fun l => c * e l) ns ps
  | γ, e, .direct _ :: ns, _ :: ps | γ, e, .inst _ :: ns, _ :: ps => by
    show c ·ᶜ extendResults (Γ := .var :: Γ) (γ ∙ e 0) (fun b => e (b + 1)) ns ps = _
    rw [smul_extendResults (Γ := .var :: Γ),
      (Math.Vector.extend_commutes (zero := Grade.zero)).smul_extend]
    rfl
  | γ, e, .plain :: ns, _ :: ps => smul_extendResults c γ (fun b => e (b + 1)) ns ps
  | _, _, [], _ | _, _, .direct _ :: _, [] | _, _, .inst _ :: _, [] | _, _, .plain :: _, [] => rfl

/-- The multiplications by the grade of a mode and by a grade commute. -/
theorem smul_smul_comm {n : Nat} (m : Mode) (r : Grade) (γ : GradeVector n) :
    m.grade ·ᶜ (r ·ᶜ γ) = r ·ᶜ (m.grade ·ᶜ γ) :=
  funext fun i => (by decide : ∀ (m : Mode) (r a : Grade), m.grade * (r * a) = r * (m.grade * a))
    m r (γ i)

end Sic.Grading.GradeVector

namespace Sic.Core

open Sic.Grading

/-! ## Scaled Grades of the Recursive Results

The grades of the recursive results, and their sum, multiplied by a grade, are those of the grades
multiplied by it. -/

theorem Telescope.resultGrades_map_mul (c : Grade) : (ns : List (Nest Name)) → (es : List Grade) →
    (l : Nat) → Telescope.resultGrades ns (es.map (c * ·)) l = c * Telescope.resultGrades ns es l
  | .plain :: _, _, 0 => (Grade.modality.semiring.mul_zero c).symm
  | .plain :: ns, es, b + 1 => Telescope.resultGrades_map_mul c ns es b
  | .direct _ :: _, _ :: _, 0 | .inst _ :: _, _ :: _, 0 => rfl
  | .direct _ :: ns, _ :: es, b + 1 | .inst _ :: ns, _ :: es, b + 1 =>
    Telescope.resultGrades_map_mul c ns es b
  | [], _, _ | .direct _ :: _, [], _ | .inst _ :: _, [], _ =>
    (Grade.modality.semiring.mul_zero c).symm

theorem Telescope.resultSum_mul (c : Grade) : (e : Nat → Grade) → (ns : List (Nest Name)) →
    Telescope.resultSum (fun l => c * e l) ns = c * Telescope.resultSum e ns
  | _, [] => (Grade.modality.semiring.mul_zero c).symm
  | e, .plain :: ns => Telescope.resultSum_mul c (fun b => e (b + 1)) ns
  | e, .direct _ :: ns | e, .inst _ :: ns => by
    show (c * e 0) + Telescope.resultSum (fun b => c * e (b + 1)) ns = _
    rw [Telescope.resultSum_mul c (fun b => e (b + 1)) ns]
    exact (Grade.modality.mul_add.left _ _ _).symm

theorem List.zipWith_map_mul (c : Grade) :
    (es πs : List Grade) →
      List.zipWith (· * ·) (es.map (c * ·)) πs = (List.zipWith (· * ·) es πs).map (c * ·)
  | [], _ | _ :: _, [] => rfl
  | e :: es, π :: πs => by
    show (c * e) * π :: _ = c * (e * π) :: _
    rw [Grade.modality.semiring.mul_assoc, List.zipWith_map_mul c es πs]

/-! ## Product of the Mode

The product of the mode of each judgment of usage is a field of `UsageStableUnderModeProduct`. -/

/-- The judgments of usage in the mode `m` hold in the mode `m' ·ᵐ m`, their vectors multiplied by
`⌜m'⌝`.

ADE: [`▸-·`][ADE], in `Graded/Usage/Properties.agda`. -/
structure UsageStableUnderModeProduct : Prop where
  /-- A term in the mode `m' ·ᵐ m`. -/
  usage : ∀ {sig : Signature} {k : Nat} {Γ : Scope} {γ : GradeVector Γ.length} {m : Mode}
    {t : Term k Γ} (m' : Mode), Usage sig γ m t → Usage sig (m'.grade ·ᶜ γ) (m' ·ᵐ m) t
  /-- Arguments of a telescope in the mode `m' ·ᵐ m`. -/
  usageArgs : ∀ {sig : Signature} {k : Nat} {Γ : Scope} {ps : List Parameter}
    {γ : GradeVector Γ.length} {m : Mode} {ts : Args k Γ ps} (m' : Mode),
    UsageArgs sig γ m ts → UsageArgs sig (m'.grade ·ᶜ γ) (m' ·ᵐ m) ts
  /-- Arguments of an instance in the mode `m' ·ᵐ m`. -/
  usageInstanceArgs : ∀ {sig : Signature} {k : Nat} {Γ Δ : Scope} {γ : GradeVector Γ.length}
    {m : Mode} {as : InstanceArgs k Γ Δ} (m' : Mode),
    UsageInstanceArgs sig γ m as → UsageInstanceArgs sig (m'.grade ·ᶜ γ) (m' ·ᵐ m) as
  /-- A telescope in the mode `m' ·ᵐ m`. -/
  usageTelescope : ∀ {sig : Signature} {k : Nat} {Γ : Scope} {ps : List Parameter}
    {γ : GradeVector Γ.length} {m : Mode} {Θ : Telescope k Γ ps} (m' : Mode),
    UsageTelescope sig γ m Θ → UsageTelescope sig (m'.grade ·ᶜ γ) (m' ·ᵐ m) Θ

/-- The product of modes is associative, and the mode `m ⊙ p` is a product. -/
theorem Mode.mul_odot (m₁ m₂ : Mode) (p : Grade) : m₁ ·ᵐ (m₂ ⊙ p) = (m₁ ·ᵐ m₂) ⊙ p :=
  (Mode.modeStructure.mul_assoc m₁ m₂ p.mode).symm

/-- The judgments of usage in the mode `m` hold in the mode `m' ·ᵐ m`, their vectors multiplied by
`⌜m'⌝`.

ADE: [`▸-·`][ADE], in `Graded/Usage/Properties.agda`. -/
theorem usageStableUnderModeProduct : UsageStableUnderModeProduct :=
  ⟨usage, usageArgs, fun m' h => usageInstanceArgs m' h, usageTelescope⟩
where
  usage {sig : Signature} {k : Nat} {Γ : Scope} {γ : GradeVector Γ.length} {m : Mode}
      {t : Term k Γ} (m' : Mode) : Usage sig γ m t → Usage sig (m'.grade ·ᶜ γ) (m' ·ᵐ m) t
    | .var (m := m) (x := x) (δ := δ) hts => by
      refine (congrArg (fun v => Usage sig v (m' ·ᵐ m) _) (funext fun y => ?_)).mp
        (Usage.var (x := x) (usageArgs m' hts))
      simp only [GradeVector.add, GradeVector.smul, GradeVector.update, GradeVector.zero]
      split
      · rw [Mode.modeStructure.grade_mul]
        exact (Grade.modality.mul_add.left _ _ _).symm
      · exact (by decide : ∀ (m' : Mode) (a : Grade),
          Grade.zero + (m'.grade * a) = m'.grade * (Grade.zero + a)) m' _
    | .const h hm => by
      rw [(GradeVector.module Grade.modality).smul_zero]
      exact .const h (mul_absorbs _ _ _ hm)
    | .sort => by rw [(GradeVector.module Grade.modality).smul_zero]; exact .sort
    | .inst h has => by
      rw [(GradeVector.module Grade.modality).smul_zero]
      exact .inst h has
    | .ctor h hc hqp hts => .ctor h hc hqp (usageArgs m' hts)
    | .recursor (m := m) (r := r) (γ := γ₀) (δ := δ) (δs := δs) (gs := gs) (πs := πs)
        h hqp hl hC ht hul hus hR hu hg hχ hδm hr hprop => by
      have hmap : ∀ es : List Grade,
          es.map ((m' ·ᵐ m).grade * ·) = (es.map (m.grade * ·)).map (m'.grade * ·) := fun es => by
        rw [List.map_map]
        exact List.map_congr_left fun a _ => by
          show (m' ·ᵐ m).grade * a = m'.grade * (m.grade * a)
          rw [Mode.modeStructure.grade_mul, Grade.modality.semiring.mul_assoc]
      have hRG : ∀ (ns : List (Nest Name)) (es : List Grade),
          Telescope.resultGrades ns (es.map ((m' ·ᵐ m).grade * ·)) =
            fun l => m'.grade * Telescope.resultGrades ns (es.map (m.grade * ·)) l := fun ns es =>
        funext fun l => by rw [hmap, Telescope.resultGrades_map_mul]
      have hRGπ : ∀ (ns : List (Nest Name)) (es πs : List Grade),
          Telescope.resultGrades ns (List.zipWith (· * ·) (es.map ((m' ·ᵐ m).grade * ·)) πs) =
            fun l => m'.grade *
              Telescope.resultGrades ns (List.zipWith (· * ·) (es.map (m.grade * ·)) πs) l :=
        fun ns es πs => funext fun l => by
          rw [hmap, List.zipWith_map_mul, Telescope.resultGrades_map_mul]
      refine (congrArg (fun v => Usage sig v (m' ·ᵐ m) _) ?_).mp
        (Usage.recursor (δs := fun i => m'.grade ·ᶜ δs i) (gs := fun i l => m'.grade * gs i l)
          (πs := πs) (δ := m'.grade ·ᶜ δ) h hqp hl hC (Mode.mul_odot m' m r ▸ usage m' ht) hul
          hus hR ?_ ?_ ?_ ?_ ?_ ?_)
      · rw [(GradeVector.module Grade.modality).smul_add, GradeVector.smul_smul_comm]
      · intro i j T' con u hi hu'
        have ih := usage m' (hu i j T' con u hi hu')
        rw [GradeVector.smul_extendResults, GradeVector.smul_extendGrades,
          GradeVector.smul_extendParams, ← Grade.modality.semiring.mul_assoc,
          ← Mode.modeStructure.grade_mul] at ih
        rw [hRG]
        exact ih
      · intro i j T' con l p hi hp
        rw [hRGπ]
        have h' := Grade.mul_le_mul_left m'.grade _ _ (hg i j T' con l p hi hp)
        rw [Grade.modality.mul_add.left, ← Grade.modality.semiring.mul_assoc m'.grade _ r,
          ← Grade.modality.semiring.mul_assoc, ← Grade.modality.semiring.mul_assoc,
          ← Mode.modeStructure.grade_mul] at h'
        exact h'
      · intro i j T' con hi y
        have h' := hχ i j T' con hi y
        simp only [hRGπ, Telescope.resultSum_mul, GradeVector.add, GradeVector.smul] at h' ⊢
        exact (by decide : ∀ (m' : Mode) (a b c : Grade), a ≤ b + (c * a) →
          m'.grade * a ≤ (m'.grade * b) + ((m'.grade * c) * (m'.grade * a))) m' _ _ _ h'
      · intro y
        have h' := hδm y
        simp only [GradeVector.smul] at h' ⊢
        rw [Mode.modeStructure.grade_mul]
        exact (by decide : ∀ (m m' : Mode) (a : Grade), a ≤ m.grade * a →
          m'.grade * a ≤ (m'.grade * m.grade) * (m'.grade * a)) m m' _ h'
      · intro hm
        exact hr (mul_eq_oneOne_right _ _ hm)
      · intro hq hc hm
        exact hprop hq hc (mul_eq_oneOne_right _ _ hm)
    | .obs h hqp hd ht hbs hm => by
      rw [(GradeVector.module Grade.modality).smul_add]
      exact .obs h hqp hd (usage m' ht) (usageArgs m' hbs) (mul_absorbs _ _ _ hm)
    | .corec (m := m) (r := r) (δ := δ) (δs := δs) h hqp hh hS hSu hss hgl hSl hSs hgs hgu hδ hδr
        hδm hdata => by
      rw [(GradeVector.module Grade.modality).smul_add, GradeVector.smul_smul_comm]
      refine .corec (δs := fun i => m'.grade ·ᶜ δs i) h hqp hh hS hSu
        (Mode.mul_odot m' m r ▸ usageArgs m' hss) hgl hSl hSs hgs ?_ ?_ ?_ ?_ hdata
      · intro i j T' d ps'' S' p q ς ps₁ Ξ Θ B ψ g hi hj hd hg
        have ih := usage m' (hgu i j T' d ps'' S' p q ς ps₁ Ξ Θ B ψ g hi hj hd hg)
        rw [GradeVector.smul_extendParams, GradeVector.smul_extendParams,
          GradeVector.smul_extendParams, ← Grade.modality.semiring.mul_assoc,
          ← Mode.modeStructure.grade_mul, Mode.mul_odot] at ih
        exact ih
      · intro i j T' d p q ς ps₁ Ξ Θ B ψ hi hd y
        exact (by decide : ∀ (m' : Mode) (p a b : Grade), a ≤ p * b →
          m'.grade * a ≤ p * (m'.grade * b)) m' p _ _ (hδ i j T' d p q ς ps₁ Ξ Θ B ψ hi hd y)
      · intro i j T' d p q ς ps₁ Ξ Θ B ψ hi hd y
        exact (by decide : ∀ (m' : Mode) (p f a b : Grade), a ≤ (p * b) + (p * f * a) →
          m'.grade * a ≤ (p * (m'.grade * b)) + (p * f * (m'.grade * a))) m' p _ _ _
          (hδr i j T' d p q ς ps₁ Ξ Θ B ψ hi hd y)
      · intro y
        show m'.grade * δ y ≤ (m' ·ᵐ m).grade * (m'.grade * δ y)
        rw [Mode.modeStructure.grade_mul]
        exact (by decide : ∀ (m m' : Mode) (a : Grade), a ≤ m.grade * a →
          m'.grade * a ≤ (m'.grade * m.grade) * (m'.grade * a)) m m' _ (hδm y)
    | .equality hA ht hu => by
      rw [(GradeVector.module Grade.modality).smul_zero]; exact .equality hA ht hu
    | .reflProof hA ht => by
      rw [(GradeVector.module Grade.modality).smul_zero]; exact .reflProof hA ht
    | .transp hA ht₁ ht₂ hC ht hu => .transp hA ht₁ ht₂ hC ht (usage m' hu)
    | .propExt hA hB ht hu => by
      rw [(GradeVector.module Grade.modality).smul_zero]; exact .propExt hA hB ht hu
    | .coind has ht₁ ht₂ hAs ht hgs => by
      rw [(GradeVector.module Grade.modality).smul_zero]; exact .coind has ht₁ ht₂ hAs ht hgs
    | .sub h hle => .sub (usage m' h) (Math.Vector.smul_le_smul Grade.modality _ hle)
  usageArgs {sig : Signature} {k : Nat} {Γ : Scope} {ps : List Parameter}
      {γ : GradeVector Γ.length} {m : Mode} {ts : Args k Γ ps} (m' : Mode) :
      UsageArgs sig γ m ts → UsageArgs sig (m'.grade ·ᶜ γ) (m' ·ᵐ m) ts
    | .nil => by rw [(GradeVector.module Grade.modality).smul_zero]; exact .nil
    | .cons (m := m) (p := p) ht hts => by
      rw [(GradeVector.module Grade.modality).smul_add, GradeVector.smul_smul_comm]
      exact .cons (Mode.mul_odot m' m p.usage ▸ usage m' ht) (usageArgs m' hts)
  usageInstanceArgs {sig : Signature} {k : Nat} {Γ : Scope} {γ : GradeVector Γ.length}
      {m : Mode} (m' : Mode) {Δ : Scope} {as : InstanceArgs k Γ Δ} :
      UsageInstanceArgs sig γ m as → UsageInstanceArgs sig (m'.grade ·ᶜ γ) (m' ·ᵐ m) as
    | .nil => by rw [(GradeVector.module Grade.modality).smul_zero]; exact .nil
    | .var has ha => by
      rw [(GradeVector.module Grade.modality).smul_add]
      exact .var (usageInstanceArgs m' has) (usage m' ha)
    | .secondOrder has hB => by
      rw [(GradeVector.module Grade.modality).smul_add]
      have ih := usage m' hB
      rw [GradeVector.smul_extendParams, ← Mode.modeStructure.grade_mul] at ih
      exact .secondOrder (usageInstanceArgs m' has) ih
  usageTelescope {sig : Signature} {k : Nat} {Γ : Scope} {ps : List Parameter}
      {γ : GradeVector Γ.length} {m : Mode} {Θ : Telescope k Γ ps} (m' : Mode) :
      UsageTelescope sig γ m Θ → UsageTelescope sig (m'.grade ·ᶜ γ) (m' ·ᵐ m) Θ
    | .nil => by rw [(GradeVector.module Grade.modality).smul_zero]; exact .nil
    | .cons (m := m) (p := p) hA hΘ => by
      rw [(GradeVector.module Grade.modality).smul_add, GradeVector.smul_smul_comm]
      have ih := usageTelescope m' hΘ
      rw [(Math.Vector.extend_commutes (zero := Grade.zero)).smul_extend,
        ← Grade.modality.semiring.mul_assoc,
        ← Mode.modeStructure.grade_mul] at ih
      exact .cons (Mode.mul_odot m' m p.usage ▸ usage m' hA) ih
    | .sub h hle => .sub (usageTelescope m' h) (Math.Vector.smul_le_smul Grade.modality _ hle)
  mul_absorbs : ∀ m₁ m₂ m₃ : Mode, m₂ ·ᵐ m₃ = m₂ → (m₁ ·ᵐ m₂) ·ᵐ m₃ = m₁ ·ᵐ m₂ := by decide
  mul_eq_oneOne_right : ∀ m₁ m₂ : Mode, m₁ ·ᵐ m₂ = .oneOne → m₂ = .oneOne := by decide

end Sic.Core
