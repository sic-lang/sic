module

public import Sic.Core.Usage.Renaming
public import Sic.Core.Usage.Substitution.Vector
import Sic.Core.Results.Substitution
import Sic.Core.Substitution.Levels
import Sic.Core.Usage.Image

/-!
# Simultaneous Substitution of the Usage

This module proves that the judgments of usage are stable under a substitution of the second order
that substitutes every variable at once: a term that uses the variables as `γ` allows, substituted
by `θ`, uses them as the vector `γ[Ψ]` allows, when the abstraction that `θ` gives each variable
`i`, applied to arguments, uses the variables as `Ψ i` allows, counted in the mode of the
application.

The abstraction of a variable is checked in a mode as erased as the bound `μ i` at least, which the
mode of each use of the variable in the term is, so that the substitution reads the abstraction in
the mode of each use.
The term keeps this bound on its vector, `μ i ·ᵐ (m ⊙ γ i) = m ⊙ γ i`, from the conclusion of each
rule to its premises, since the vector of a premise counts the variable in a mode as erased as the
conclusion does at least.
The abstractions are stated applied to arguments under every renaming, so that the hypothesis holds
under the new variables of a binder, whose abstractions the substitution renames.
The proof is by mutual structural recursion on the derivations, in the clause `where` of the
theorem.

ADE: [`substₘ-lemma`][ADE], in `Graded/Substitution/Properties.agda`.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

/-! ## Bounds of the Modes of the Variables

The bound `μ i` of each variable is a mode that the uses of the variable in a term are as erased as,
`μ i ·ᵐ (m ⊙ γ i) = m ⊙ γ i`, which the premises of each rule keep. -/

/-- The uses of each variable `i` in the vector `γ` of a judgment in the mode `m` are in a mode as
erased as `μ i`. -/
def Mode.Bounds {n : Nat} (μ : Fin n → Mode) (m : Mode) (γ : GradeVector n) : Prop :=
  ∀ i, μ i ·ᵐ (m ⊙ γ i) = m ⊙ γ i

/-- The bounds under a new variable, which the substitution gives itself, so that its uses are in
every mode. -/
def Mode.boundsLift {n : Nat} (μ : Fin n → Mode) : Fin (n + 1) → Mode := Fin.cases .oneOne μ

/-- The bounds under the new variables of `n` entries. -/
def Mode.boundsLiftN {Δ : Scope} :
    (n : Nat) → (Fin Δ.length → Mode) → Fin (Δ.extend n).length → Mode
  | 0, μ => μ
  | n + 1, μ => Mode.boundsLiftN (Δ := .var :: Δ) n (Mode.boundsLift μ)

namespace Mode.Bounds

variable {n : Nat} {μ : Fin n → Mode} {m : Mode}

theorem zero (μ : Fin n → Mode) (m : Mode) : Mode.Bounds μ m 𝟘ᶜ :=
  fun i => (by decide : ∀ μ m : Mode, μ ·ᵐ (m ⊙ Grade.zero) = m ⊙ Grade.zero) (μ i) m

theorem add_left {γ δ : GradeVector n} (h : Mode.Bounds μ m (γ +ᶜ δ)) : Mode.Bounds μ m γ :=
  fun i => (by decide : ∀ (μ m : Mode) (a b : Grade), μ ·ᵐ (m ⊙ (a + b)) = m ⊙ (a + b) →
    μ ·ᵐ (m ⊙ a) = m ⊙ a) (μ i) m _ _ (h i)

theorem add_right {γ δ : GradeVector n} (h : Mode.Bounds μ m (γ +ᶜ δ)) : Mode.Bounds μ m δ :=
  fun i => (by decide : ∀ (μ m : Mode) (a b : Grade), μ ·ᵐ (m ⊙ (a + b)) = m ⊙ (a + b) →
    μ ·ᵐ (m ⊙ b) = m ⊙ b) (μ i) m _ _ (h i)

theorem smul {p : Grade} {γ : GradeVector n} (h : Mode.Bounds μ m (p ·ᶜ γ)) :
    Mode.Bounds μ (m ⊙ p) γ :=
  fun i => (by decide : ∀ (μ m : Mode) (p a : Grade), μ ·ᵐ (m ⊙ (p * a)) = m ⊙ (p * a) →
    μ ·ᵐ ((m ⊙ p) ⊙ a) = (m ⊙ p) ⊙ a) (μ i) m _ _ (h i)

theorem le {γ δ : GradeVector n} (hle : δ ≤ᶜ γ) (h : Mode.Bounds μ m δ) : Mode.Bounds μ m γ :=
  fun i => (by decide : ∀ (μ m : Mode) (a b : Grade), a ≤ b → μ ·ᵐ (m ⊙ a) = m ⊙ a →
    μ ·ᵐ (m ⊙ b) = m ⊙ b) (μ i) m _ _ (hle i) (h i)

/-- The uses of a branch of a recursor, which bound those of the recursor. -/
theorem branch {c : Grade} {δ δ' : GradeVector n} (hle : δ ≤ᶜ δ' +ᶜ (c ·ᶜ δ))
    (h : Mode.Bounds μ m δ) : Mode.Bounds μ m δ' :=
  fun i => (by decide : ∀ (μ m : Mode) (d d' c : Grade), d ≤ d' + (c * d) →
    μ ·ᵐ (m ⊙ d) = m ⊙ d → μ ·ᵐ (m ⊙ d') = m ⊙ d') (μ i) m _ _ _ (hle i) (h i)

/-- The uses of a branch of a corecursor, counted `p` times, which bound those of the corecursor. -/
theorem corecBranch {p : Grade} {δ δ' : GradeVector n} (hle : δ ≤ᶜ p ·ᶜ δ')
    (h : Mode.Bounds μ m δ) : Mode.Bounds μ (m ⊙ p) δ' :=
  fun i => (by decide : ∀ (μ m : Mode) (d d' p : Grade), d ≤ p * d' →
    μ ·ᵐ (m ⊙ d) = m ⊙ d → μ ·ᵐ ((m ⊙ p) ⊙ d') = (m ⊙ p) ⊙ d') (μ i) m _ _ _ (hle i) (h i)

theorem extend {γ : GradeVector n} (q : Grade) (h : Mode.Bounds μ m γ) :
    Mode.Bounds (Mode.boundsLift μ) m (γ ∙ q) := fun i => by
  cases i using Fin.cases with
  | zero => exact Mode.modeStructure.oneOne_mul _
  | succ i => exact h i

end Mode.Bounds

theorem Mode.Bounds.extendParams {Δ : Scope} {m : Mode} {r : Grade} :
    {μ : Fin Δ.length → Mode} → {γ : GradeVector Δ.length} → (ps : List Parameter) →
      Mode.Bounds μ m γ → Mode.Bounds (Mode.boundsLiftN ps.length μ) m (γ.extendParams r ps)
  | _, _, [], h => h
  | _, _, _ :: ps, h => Mode.Bounds.extendParams (Δ := .var :: Δ) ps (h.extend _)

theorem Mode.Bounds.extendGrades {Δ : Scope} {m : Mode} :
    {μ : Fin Δ.length → Mode} → {γ : GradeVector Δ.length} → {g : Nat → Grade} →
      (ps : List Parameter) → Mode.Bounds μ m γ →
      Mode.Bounds (Mode.boundsLiftN ps.length μ) m (γ.extendGrades g ps)
  | _, _, _, [], h => h
  | _, _, _, _ :: ps, h => Mode.Bounds.extendGrades (Δ := .var :: Δ) ps (h.extend _)

theorem Mode.Bounds.extendResults {Δ : Scope} {m : Mode} :
    {μ : Fin Δ.length → Mode} → {γ : GradeVector Δ.length} → {e : Nat → Grade} →
      (ns : List (Nest Name)) → (ps : List Parameter) → Mode.Bounds μ m γ →
      Mode.Bounds (Mode.boundsLiftN (Telescope.nestResultParams ns ps).length μ) m
        (γ.extendResults e ns ps)
  | _, _, _, .direct _ :: ns, _ :: ps, h | _, _, _, .inst _ :: ns, _ :: ps, h =>
    Mode.Bounds.extendResults (Δ := .var :: Δ) ns ps (h.extend _)
  | _, _, _, .plain :: ns, _ :: ps, h => Mode.Bounds.extendResults ns ps h
  | _, _, _, [], _, h | _, _, _, .direct _ :: _, [], h | _, _, _, .inst _ :: _, [], h
  | _, _, _, .plain :: _, [], h => h

/-! ## Uses of a Substitution

The abstraction that a substitution gives each variable, applied to arguments under a renaming,
uses the variables as its vector allows, in every mode as erased as the bound of the variable. -/

/-- The abstraction `θ y` of each variable `y`, renamed by `α` and applied to arguments that use the
variables as `ξ` allows in a mode `m'` as erased as `μ y`, uses them as `⌜m'⌝ · Ψ y` renamed, plus
`ξ`, allows.

ADE: [`_▶[_]_`][ADE], in `Graded/Substitution.agda`. -/
def Subst.Uses (sig : Signature) {k : Nat} {Γ Δ : Scope} (θ : Subst k Γ Δ)
    (Ψ : Fin Δ.length → GradeVector Γ.length) (μ : Fin Δ.length → Mode) : Prop :=
  ∀ {e : Scope.Entry} (y : Var Δ e) {Γ' : Scope} (α : Ren Γ' Γ) (m' : Mode)
    (ts : Args k Γ' e.params) (ξ : GradeVector Γ'.length), μ y.toFin ·ᵐ m' = m' →
    UsageArgs sig ξ m' ts →
    Usage sig ((m'.grade ·ᶜ (Ψ y.toFin).rename α) +ᶜ ξ) m'
      (((θ y).rename (Ren.liftN _ α)).instantiate ts)

theorem GradeVector.rename_extend_zero {Γ Δ : Scope} {e : Scope.Entry} (γ : GradeVector Δ.length)
    (α : Ren Γ (e :: Δ)) :
    GradeVector.rename (Δ := e :: Δ) (γ ∙ Grade.zero) α = γ.rename (fun x => α (.succ x)) := by
  show GradeVector.update 𝟘ᶜ (α .zero).toFin Grade.zero +ᶜ _ = _
  rw [GradeVector.update_zero, (GradeVector.module Grade.modality).zero_add]
  rfl

theorem Subst.Uses.lift {sig : Signature} {k : Nat} {Γ Δ : Scope} {b : Scope.Entry}
    {θ : Subst k Γ Δ} {Ψ : Fin Δ.length → GradeVector Γ.length} {μ : Fin Δ.length → Mode}
    (h : Subst.Uses sig θ Ψ μ) :
    Subst.Uses sig (Subst.lift (e := b) θ) (GradeVector.substLift Ψ) (Mode.boundsLift μ) := by
  intro e y Γ' α m' ts ξ hm hts
  cases y with
  | zero =>
    show Usage sig _ m' (((Var.eta .zero).rename (Ren.liftN _ α)).instantiate ts)
    rw [Var.eta_rename, Var.eta_instantiate]
    refine (congrArg (fun v => Usage sig v m' _) ?_).mp (Usage.var hts)
    congr 1
    show _ = m'.grade ·ᶜ (GradeVector.update 𝟘ᶜ (α .zero).toFin Grade.one +ᶜ
      GradeVector.rename (𝟘ᶜ : GradeVector Γ.length) (fun x => α (.succ x)))
    rw [GradeVector.rename_commutes.rename_zero]
    funext j
    simp only [GradeVector.add, GradeVector.smul, GradeVector.update, GradeVector.zero]
    split
    · exact (by decide : ∀ m : Mode, m.grade = m.grade * (Grade.one + Grade.zero)) m'
    · exact (by decide : ∀ m : Mode, Grade.zero = m.grade * (Grade.zero + Grade.zero)) m'
  | succ y =>
    show Usage sig _ m'
      ((((θ y).rename (Ren.liftN _ Ren.weaken)).rename (Ren.liftN _ α)).instantiate ts)
    rw [Term.rename_rename_of (Ren.liftN_comp_of e.params.length (α₁ := α) (α₂ := Ren.weaken)
      (α₃ := fun x => α (.succ x)) fun _ => rfl) (θ y)]
    have ih := h y (fun x => α (.succ x)) m' ts ξ hm hts
    rw [← GradeVector.rename_extend_zero] at ih
    exact ih

theorem Subst.Uses.liftN {sig : Signature} {k : Nat} {Γ Δ : Scope} :
    (n : Nat) → {θ : Subst k Γ Δ} → {Ψ : Fin Δ.length → GradeVector Γ.length} →
      {μ : Fin Δ.length → Mode} → Subst.Uses sig θ Ψ μ →
      Subst.Uses sig (Subst.liftN n θ) (GradeVector.substLiftN n Ψ) (Mode.boundsLiftN n μ)
  | 0, _, _, _, h => h
  | n + 1, _, _, _, h => Subst.Uses.liftN (Γ := .var :: Γ) (Δ := .var :: Δ) n h.lift

/-! ## Stability of the Usage

The stability of each judgment of usage under the simultaneous substitutions is a field of
`UsageStableUnderSimultaneousSubstitution`. -/

/-- The judgments of usage are stable under the substitutions whose abstractions use the variables
as the vectors `Ψ` allow, in the modes that the bounds `μ` allow.

ADE: [`substₘ-lemma`][ADE], in `Graded/Substitution/Properties.agda`. -/
structure UsageStableUnderSimultaneousSubstitution : Prop where
  /-- A term, substituted, uses the variables as the vector substituted allows. -/
  usage : ∀ {sig : Signature} {k : Nat} {Γ Δ : Scope} {θ : Subst k Γ Δ}
    {Ψ : Fin Δ.length → GradeVector Γ.length} {μ : Fin Δ.length → Mode}
    {γ : GradeVector Δ.length} {m : Mode} {t : Term k Δ}, Usage sig γ m t → Mode.Bounds μ m γ →
    Subst.Uses sig θ Ψ μ → Usage sig (γ.subst Ψ) m (t.subst θ)
  /-- Arguments of a telescope, substituted, use the variables as the vector substituted allows. -/
  usageArgs : ∀ {sig : Signature} {k : Nat} {Γ Δ : Scope} {θ : Subst k Γ Δ}
    {Ψ : Fin Δ.length → GradeVector Γ.length} {μ : Fin Δ.length → Mode} {ps : List Parameter}
    {γ : GradeVector Δ.length} {m : Mode} {ts : Args k Δ ps}, UsageArgs sig γ m ts →
    Mode.Bounds μ m γ → Subst.Uses sig θ Ψ μ → UsageArgs sig (γ.subst Ψ) m (ts.subst θ)
  /-- Arguments of an instance, substituted, use the variables as the vector substituted allows. -/
  usageInstanceArgs : ∀ {sig : Signature} {k : Nat} {Γ Δ Ξ : Scope} {θ : Subst k Γ Δ}
    {Ψ : Fin Δ.length → GradeVector Γ.length} {μ : Fin Δ.length → Mode}
    {γ : GradeVector Δ.length} {m : Mode} {as : InstanceArgs k Δ Ξ},
    UsageInstanceArgs sig γ m as → Mode.Bounds μ m γ → Subst.Uses sig θ Ψ μ →
    UsageInstanceArgs sig (γ.subst Ψ) m (as.subst θ)
  /-- A telescope, substituted, uses the variables as the vector substituted allows. -/
  usageTelescope : ∀ {sig : Signature} {k : Nat} {Γ Δ : Scope} {θ : Subst k Γ Δ}
    {Ψ : Fin Δ.length → GradeVector Γ.length} {μ : Fin Δ.length → Mode} {ps : List Parameter}
    {γ : GradeVector Δ.length} {m : Mode} {Θ : Telescope k Δ ps}, UsageTelescope sig γ m Θ →
    Mode.Bounds μ m γ → Subst.Uses sig θ Ψ μ → UsageTelescope sig (γ.subst Ψ) m (Θ.subst θ)

/-- The judgments of usage are stable under the substitutions whose abstractions use the variables
as the vectors `Ψ` allow, in the modes that the bounds `μ` allow.

ADE: [`substₘ-lemma`][ADE], in `Graded/Substitution/Properties.agda`. -/
theorem usageStableUnderSimultaneousSubstitution : UsageStableUnderSimultaneousSubstitution :=
  ⟨usage, usageArgs, fun h hb hθ => usageInstanceArgs h hb hθ, usageTelescope⟩
where
  usage {sig : Signature} {k : Nat} {Γ Δ : Scope} {θ : Subst k Γ Δ}
      {Ψ : Fin Δ.length → GradeVector Γ.length} {μ : Fin Δ.length → Mode}
      {γ : GradeVector Δ.length} {m : Mode} {t : Term k Δ} :
      Usage sig γ m t → Mode.Bounds μ m γ → Subst.Uses sig θ Ψ μ →
        Usage sig (γ.subst Ψ) m (t.subst θ)
    | .var (m := m) (x := x) (δ := δ) (ts := ts) hts, hb, hθ => by
      have hx : μ x.toFin ·ᵐ m = m := by
        have h := hb x.toFin
        simp only [GradeVector.add, GradeVector.update, ↓reduceIte] at h
        exact (by decide : ∀ (μ m : Mode) (a : Grade), a ≤ m.grade * a →
          μ ·ᵐ (m ⊙ (m.grade + a)) = m ⊙ (m.grade + a) → μ ·ᵐ m = m) _ m _
          (usageInImage.usageArgs hts x.toFin) h
      have ih := hθ x (fun y => y) m (ts.subst θ) (δ.subst Ψ) hx (usageArgs hts hb.add_right hθ)
      rw [Term.rename_id_of (Ren.liftN_id_of _ fun _ => rfl),
        GradeVector.rename_id] at ih
      rw [GradeVector.subst_add, GradeVector.subst_update]
      exact ih
    | .const h hm, _, _ => by rw [GradeVector.subst_zero]; exact .const h hm
    | .sort, _, _ => by rw [GradeVector.subst_zero]; exact .sort
    | .inst h has, _, hθ => by
      have ih := usageInstanceArgs has (Mode.Bounds.zero _ _) hθ
      rw [GradeVector.subst_zero] at ih ⊢
      exact .inst h ih
    | .ctor h hc hqp hts, hb, hθ => by
      rw [Term.ctor_subst]
      exact .ctor h hc hqp (usageArgs hts hb hθ)
    | .recursor (m := m) (r := r) (decl := decl) (Cs := Cs) (us := us) (δs := δs)
      (gs := gs) h hI hC
        ht hul hus hR hu hg hχ hδm hr hprop, hb, hθ => by
      rw [GradeVector.subst_add, GradeVector.subst_smul]
      refine .recursor (δs := fun i => (δs i).subst Ψ) (gs := gs) h hI ?_
        (usage ht hb.add_left.smul hθ) ((Branches.length_subst _ us).trans hul) ?_ ?_ ?_
        (by simp only [Branches.grades_subst]; exact hg) ?_ ?_ hr hprop
      · intro j n C hC'
        obtain ⟨C₀, hC₀, rfl⟩ := Motives.get_subst_inv _ hC'
        have ih := usage (hC j n C₀ hC₀) (Mode.Bounds.zero _ _)
          (Subst.Uses.liftN 1 (Subst.Uses.liftN n hθ))
        rw [GradeVector.subst_zero] at ih
        exact ih
      · intro c
        obtain ⟨u, hu'⟩ := hus c
        exact ⟨_, Branches.get_subst _ hu'⟩
      · intro c
        obtain ⟨R, hR'⟩ := hR c
        rw [← InstanceArgs.boundVarying_subst]
        exact ⟨_, Constructor.ResultTypes.subst hR'
          (TypeDeclaration.motivesLifting_substitutes θ decl _ _ _ _ _)⟩
      · intro c u hu'
        obtain ⟨u₀, hu₀, rfl⟩ := Branches.get_subst_inv _ hu'
        have hb' := ((((Mode.Bounds.branch (hχ c) hb.add_right).extendParams
          (r := m.grade * r) decl.varyingParams).extendGrades
          (g := gs c.i) (c.con.params hI.inst)).extendResults
          (e := Telescope.resultGrades ((c.con.fields hI.inst).nest decl.names)
            ((us.grades c.i).map (m.grade * ·)))
          ((c.con.fields hI.inst).nest decl.names) (c.con.params hI.inst))
        have ih := usage (hu c u₀ hu₀) hb'
          (Subst.Uses.liftN _ (Subst.Uses.liftN _ (Subst.Uses.liftN _ hθ)))
        rw [GradeVector.subst_extendResults _ _ _ _
            (GradeVector.substLiftN _ (GradeVector.substLiftN _ Ψ)),
          GradeVector.subst_extendGrades _ _ _ (GradeVector.substLiftN _ Ψ),
          GradeVector.subst_extendParams _ _ _ Ψ] at ih
        rw [Branches.grades_subst]
        exact ih
      · intro c
        have := GradeVector.subst_le Ψ (hχ c)
        rw [GradeVector.subst_add, GradeVector.subst_smul] at this
        rw [Branches.grades_subst]
        exact this
      · have := GradeVector.subst_le Ψ hδm
        rw [GradeVector.subst_smul] at this
        exact this
    | .obs h hqp hd ht hbs hm, hb, hθ => by
      rw [Term.obs_subst, GradeVector.subst_add]
      exact .obs h hqp hd (usage ht hb.add_left hθ) (usageArgs hbs hb.add_right hθ) hm
    | .corec (m := m) (r := r) (decl := decl) (Ss := Ss) (gs := gs) (δs := δs) h hqp hh hS
      hSu hss hgl hSl hSs
        hgs hgu hδ hδr hδm, hb, hθ => by
      rw [Term.corec_subst, GradeVector.subst_add, GradeVector.subst_smul]
      refine .corec (δs := fun i => (δs i).subst Ψ) h hqp hh (States.get_subst _ hS) ?_
        (usageArgs hss hb.add_left.smul hθ) ((DestructorBranches.length_subst _ gs).trans hgl)
        ((States.length_subst _ Ss).trans hSl) ?_ ?_ ?_ ?_ ?_ ?_
      · intro j n ps'' S' hS'
        obtain ⟨S₀, hS₀, rfl⟩ := States.get_subst_inv _ hS'
        have ih := usageTelescope (hSu j n ps'' S₀ hS₀) (Mode.Bounds.zero _ _)
          (Subst.Uses.liftN n hθ)
        rw [GradeVector.subst_zero] at ih
        exact ih
      · intro j T' hj
        obtain ⟨ps'', S', hS'⟩ := hSs j T' hj
        exact ⟨ps'', _, States.get_subst _ hS'⟩
      · intro c ps'' S' hS'
        obtain ⟨S₀, hS₀, rfl⟩ := States.get_subst_inv _ hS'
        obtain ⟨g, hg⟩ := hgs c ps'' S₀ hS₀
        exact ⟨_, DestructorBranches.get_subst _ hg⟩
      · intro c ps'' S' g hS' hg
        obtain ⟨S₀, hS₀, rfl⟩ := States.get_subst_inv _ hS'
        obtain ⟨g₀, hg₀, rfl⟩ := DestructorBranches.get_subst_inv _ hg
        have hb' := (((Mode.Bounds.corecBranch (hδ c)
          hb.add_right).extendParams (r := (m ⊙ c.p).grade * r) decl.varyingParams).extendParams
          (r := (m ⊙ c.p).grade * r) ps'').extendParams (r := (m ⊙ c.p).grade) c.ps₁
        have ih := usage (hgu c ps'' S₀ g₀ hS₀ hg₀) hb'
          (Subst.Uses.liftN _ (Subst.Uses.liftN _ (Subst.Uses.liftN _ hθ)))
        rw [GradeVector.subst_extendParams _ _ c.ps₁
            (GradeVector.substLiftN ps''.length (GradeVector.substLiftN _ Ψ)),
          GradeVector.subst_extendParams _ _ ps'' (GradeVector.substLiftN _ Ψ),
          GradeVector.subst_extendParams _ _ decl.varyingParams Ψ] at ih
        exact ih
      · intro c
        have := GradeVector.subst_le Ψ (hδ c)
        rw [GradeVector.subst_smul] at this
        exact this
      · intro c
        have := GradeVector.subst_le Ψ (hδr c)
        rw [GradeVector.subst_add, GradeVector.subst_smul, GradeVector.subst_smul] at this
        exact this
      · have := GradeVector.subst_le Ψ hδm
        rw [GradeVector.subst_smul] at this
        exact this
    | .equality hA ht hu, _, hθ => by
      have ihA := usage hA (Mode.Bounds.zero _ _) hθ
      have iht := usage ht (Mode.Bounds.zero _ _) hθ
      have ihu := usage hu (Mode.Bounds.zero _ _) hθ
      rw [GradeVector.subst_zero] at ihA iht ihu ⊢
      exact .equality ihA iht ihu
    | .reflProof hA ht, _, hθ => by
      have ihA := usage hA (Mode.Bounds.zero _ _) hθ
      have iht := usage ht (Mode.Bounds.zero _ _) hθ
      rw [GradeVector.subst_zero] at ihA iht ⊢
      exact .reflProof ihA iht
    | .transp hA ht₁ ht₂ hC ht hu, hb, hθ => by
      have ihA := usage hA (Mode.Bounds.zero _ _) hθ
      have iht₁ := usage ht₁ (Mode.Bounds.zero _ _) hθ
      have iht₂ := usage ht₂ (Mode.Bounds.zero _ _) hθ
      have ihC := usage hC (Mode.Bounds.zero _ _) (Subst.Uses.liftN 1 hθ)
      have iht := usage ht (Mode.Bounds.zero _ _) hθ
      rw [GradeVector.subst_zero] at ihA iht₁ iht₂ ihC iht
      exact .transp ihA iht₁ iht₂ ihC iht (usage hu hb hθ)
    | .propExt hA hB ht hu, _, hθ => by
      have ihA := usage hA (Mode.Bounds.zero _ _) hθ
      have ihB := usage hB (Mode.Bounds.zero _ _) hθ
      have iht := usage ht (Mode.Bounds.zero _ _) (Subst.Uses.liftN 1 hθ)
      have ihu := usage hu (Mode.Bounds.zero _ _) (Subst.Uses.liftN 1 hθ)
      rw [GradeVector.subst_zero] at ihA ihB iht ihu ⊢
      exact .propExt ihA ihB iht ihu
    | .proj hT₁ hT₂ ht hts, _, hθ => by
      have ihT₁ := usage hT₁ (Mode.Bounds.zero _ _) hθ
      have ihT₂ := usage hT₂ (Mode.Bounds.zero _ _) hθ
      have iht := usage ht (Mode.Bounds.zero _ _) hθ
      rw [GradeVector.subst_zero] at ihT₁ ihT₂ iht ⊢
      refine .proj ihT₁ ihT₂ iht fun j u hu => ?_
      obtain ⟨u₀, hu₀, rfl⟩ := Terms.get_subst_inv _ hu
      have ih := usage (hts j u₀ hu₀) (Mode.Bounds.zero _ _) hθ
      rw [GradeVector.subst_zero] at ih
      exact ih
    | .coind has ht₁ ht₂ hAs ht hgs, _, hθ => by
      have ihas := usageInstanceArgs has (Mode.Bounds.zero _ _) hθ
      have iht₁ := usage ht₁ (Mode.Bounds.zero _ _) hθ
      have iht₂ := usage ht₂ (Mode.Bounds.zero _ _) hθ
      have iht := usage ht (Mode.Bounds.zero _ _) hθ
      rw [GradeVector.subst_zero] at ihas iht₁ iht₂ iht ⊢
      refine .coind ihas iht₁ iht₂ (fun j A hA' => ?_) iht (fun i n m' a g hg => ?_)
      · obtain ⟨A₀, hA₀, rfl⟩ := Terms.get_subst_inv _ hA'
        have ih := usage (hAs j A₀ hA₀) (Mode.Bounds.zero _ _)
          (Subst.Uses.liftN 2 (Subst.Uses.liftN _ hθ))
        rw [GradeVector.subst_zero] at ih
        exact ih
      · obtain ⟨g₀, hg₀, rfl⟩ := DestructorBranches.get_subst_inv _ hg
        have ih := usage (hgs i n m' a g₀ hg₀) (Mode.Bounds.zero _ _)
          (Subst.Uses.liftN _ (Subst.Uses.liftN _ (Subst.Uses.liftN _ hθ)))
        rw [GradeVector.subst_zero] at ih
        exact ih
    | .sub h hle, hb, hθ => .sub (usage h (hb.le hle) hθ) (GradeVector.subst_le Ψ hle)
  usageArgs {sig : Signature} {k : Nat} {Γ Δ : Scope} {θ : Subst k Γ Δ}
      {Ψ : Fin Δ.length → GradeVector Γ.length} {μ : Fin Δ.length → Mode} {ps : List Parameter}
      {γ : GradeVector Δ.length} {m : Mode} {ts : Args k Δ ps} :
      UsageArgs sig γ m ts → Mode.Bounds μ m γ → Subst.Uses sig θ Ψ μ →
        UsageArgs sig (γ.subst Ψ) m (ts.subst θ)
    | .nil, _, _ => by rw [GradeVector.subst_zero]; exact .nil
    | .cons ht hts, hb, hθ => by
      rw [GradeVector.subst_add, GradeVector.subst_smul]
      exact .cons (usage ht hb.add_left.smul hθ) (usageArgs hts hb.add_right hθ)
  usageInstanceArgs {sig : Signature} {k : Nat} {Γ Δ : Scope} {θ : Subst k Γ Δ}
      {Ψ : Fin Δ.length → GradeVector Γ.length} {μ : Fin Δ.length → Mode}
      {γ : GradeVector Δ.length} {m : Mode} {Ξ : Scope} {as : InstanceArgs k Δ Ξ} :
      UsageInstanceArgs sig γ m as → Mode.Bounds μ m γ → Subst.Uses sig θ Ψ μ →
        UsageInstanceArgs sig (γ.subst Ψ) m (as.subst θ)
    | .nil, _, _ => by rw [GradeVector.subst_zero]; exact .nil
    | .var has ha, hb, hθ => by
      rw [GradeVector.subst_add]
      exact .var (usageInstanceArgs has hb.add_left hθ) (usage ha hb.add_right hθ)
    | .secondOrder (ps := ps) has hB, hb, hθ => by
      rw [GradeVector.subst_add]
      have ih := usage hB (hb.add_right.extendParams ps) (Subst.Uses.liftN _ hθ)
      rw [GradeVector.subst_extendParams _ _ _ Ψ] at ih
      exact .secondOrder (usageInstanceArgs has hb.add_left hθ) ih
  usageTelescope {sig : Signature} {k : Nat} {Γ Δ : Scope} {θ : Subst k Γ Δ}
      {Ψ : Fin Δ.length → GradeVector Γ.length} {μ : Fin Δ.length → Mode} {ps : List Parameter}
      {γ : GradeVector Δ.length} {m : Mode} {Θ : Telescope k Δ ps} :
      UsageTelescope sig γ m Θ → Mode.Bounds μ m γ → Subst.Uses sig θ Ψ μ →
        UsageTelescope sig (γ.subst Ψ) m (Θ.subst θ)
    | .nil, _, _ => by rw [GradeVector.subst_zero]; exact .nil
    | .cons hA hΘ, hb, hθ => by
      rw [GradeVector.subst_add, GradeVector.subst_smul]
      have ih := usageTelescope hΘ (hb.add_right.extend _) hθ.lift
      rw [GradeVector.subst_extend] at ih
      exact .cons (usage hA hb.add_left.smul hθ) ih
    | .sub h hle, hb, hθ =>
      .sub (usageTelescope h (hb.le hle) hθ) (GradeVector.subst_le Ψ hle)

end Sic.Core
