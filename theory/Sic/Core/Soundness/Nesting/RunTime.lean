module

public import Sic.Core.Meaning.RunTime.Properties
public import Sic.Core.Soundness.Nesting.Reading
public import Sic.Core.Soundness.Nesting.Varying
import Sic.Core.Meaning.Equality.Nesting
import Sic.Core.Meaning.RunTime.Monotonicity
import Sic.Core.Meaning.RunTime.Nesting
import Sic.Core.Meaning.Uniqueness
import Sic.Core.Soundness.Closed
import Sic.Core.Soundness.DeclaredTypes
import Sic.Core.Soundness.Nesting.Equality
import Sic.Core.Soundness.Substitution
import Sic.Core.Syntax.Signature

/-!
# Run Time of the Nested Types

This module states that the graph of the nestings of run time of annex 21 of RFC 36 is a reading of
the nested types, which reads two closed types, each at its nesting, with the same relation of run
time of their terms.

ADE have no declared types, and no nesting.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

section

variable {sig : Signature} {ι : Interpretation} {P : Program}

/-! ## Types Read by the Graph of the Nestings of Run Time

The graph reads a type, or the destructors of a codata type, at two nestings, in the sorts whose
level it bounds. -/

/-- The graph of the nestings of run time at the level `n` reads two closed types, each at its
nesting, with the same relation of run time of their terms, for the program `𝒫`, when the relations
at the positions of the nestings are the same at instances equal up to the values of their levels.
-/
def RunNestReads (sig : Signature) (ι : Interpretation) (𝒫 : Program) (n : Nat)
    (τ₁ τ₂ : Nest RunNestLeaf) (A₁ A₂ : Term 0 []) : Prop :=
  Nest.All Term.LevelInvariant τ₁ → Nest.All Term.LevelInvariant τ₂ →
    ∃ R, RunNestRel sig ι 𝒫 n (fun m _ => levelRel sig ι m) τ₁ A₁ R ∧
      RunNestRel sig ι 𝒫 n (fun m _ => levelRel sig ι m) τ₂ A₂ R

/-- The graph of the nestings of run time at the level `n` reads the destructors of a codata type at
two marks of the types of its block, at two nestings of their scope and two closed substitutions,
with the same relation of run time of the observations by them, for the program `𝒫`, whatever the
name of the type, which gives them their cases, when the relations at the marks and at the positions
of the nestings are the same at instances equal up to the values of their levels. -/
def RunNestDesReads (sig : Signature) (ι : Interpretation) (𝒫 : Program) (n : Nat)
    (m₁ m₂ : Name → Option RunNestLeaf) {Γ : Scope} {ns : List Name}
    (ν₁ ν₂ : Nesting RunNestLeaf Γ) (ds : Destructors 0 Γ ns) (θ₁ θ₂ : Subst 0 [] Γ) : Prop :=
  (∀ D Y, m₁ D = some Y → Term.LevelInvariant Y) →
    (∀ D Y, m₂ D = some Y → Term.LevelInvariant Y) →
    Nesting.All Term.LevelInvariant @ν₁ → Nesting.All Term.LevelInvariant @ν₂ →
    ∀ D, (∀ d ∈ ns, ∃ i, sig.destructorCase D d = some i) →
      ∃ S, RunNestDesRel sig ι 𝒫 n (fun m _ => levelRel sig ι m) D m₁ @ν₁ ds @θ₁ S ∧
        RunNestDesRel sig ι 𝒫 n (fun m _ => levelRel sig ι m) D m₂ @ν₂ ds @θ₂ S

/-- The graph of the nestings of run time at the level `n` reads the fields of a constructor at two
marks of the types of a block, at two nestings of their scope and at two closed substitutions, with
the same relation of run time of their terms, for the program `𝒫`, when the relations at the marks
and at the positions of the nestings are the same at instances equal up to the values of their
levels; at the terms that it relates, the types of the fields that run time uses compute only to
types of sorts of the quality `type` at both substitutions. -/
def RunNestTelReads (sig : Signature) (ι : Interpretation) (𝒫 : Program) (n : Nat)
    (m₁ m₂ : Name → Option RunNestLeaf) {Γ : Scope} {ps : List Parameter}
    (ν₁ ν₂ : Nesting RunNestLeaf Γ) (Θ : Telescope 0 Γ ps) (θ₁ θ₂ : Subst 0 [] Γ) : Prop :=
  (∀ D Y, m₁ D = some Y → Term.LevelInvariant Y) →
    (∀ D Y, m₂ D = some Y → Term.LevelInvariant Y) →
    Nesting.All Term.LevelInvariant @ν₁ → Nesting.All Term.LevelInvariant @ν₂ →
    ∃ S, RunTelRel sig ι 𝒫 n (fun m _ => levelRel sig ι m) (Θ.nestInAt m₁ @ν₁) (Θ.subst θ₁) S ∧
      RunTelRel sig ι 𝒫 n (fun m _ => levelRel sig ι m) (Θ.nestInAt m₂ @ν₂) (Θ.subst θ₂) S ∧
      ∀ H ts bs, S H ts bs →
        (Θ.subst θ₁).UsedTypes sig ι ts ∧ (Θ.subst θ₂).UsedTypes sig ι ts

/-- The graph of the nestings of run time at the level `n` reads two closed instances of the types
of a block at the positions `Y₁` and `Y₂`, for the program `𝒫`, at which they compute only to types
of sorts of the quality `type`, as the instances of a block in a universe of types do. -/
def RunNestBlockReads (sig : Signature) (ι : Interpretation) (𝒫 : Program) (n : Nat)
    (Y₁ Y₂ : RunNestLeaf) (B₁ B₂ : Term 0 []) : Prop :=
  RunNestReads sig ι 𝒫 n (.direct Y₁) (.direct Y₂) B₁ B₂ ∧ B₁.ComputesToType sig ι ∧
    B₂.ComputesToType sig ι

/-- The sorts in which the graph of the nestings of run time at the level `n` reads. -/
def RunNestReadsOk (n : Nat) (_ : Unit) (κ : Universe 0) : Prop :=
  κ.level.closedValue ≤ n

/-! ## Destructors Read by the Graph of the Nestings of Run Time

The graph reads the destructors of a codata type by the clauses of a reading, for a destructor whose
result has no position and for one whose result has a position.
It reads the equality of the arguments of a destructor, and that of its result when it has no
position, which the meaning of the destructor gives at the first pair of substitutions.
It reads no equality at a result that has a position. -/

theorem RunNestDesReads.of_plain_head (hd : sig.Distinct) {n : Nat} :
    Reading.PlainHead sig ι (fun _ => @RunNestDesReads sig ι P n) (RunNestReadsOk n) := by
  intro _ κ κ₁ hn m₁ m₂ Γ d ns ps p q ς Θ B ψ ds ν₁ ν₂ θ₁ θ₂ θ₁' θ₂' hν₁ hν₂ hΘ hΘ₁ hΘ₂ hκ hB
    hB₁ hB₂ hds
  intro hm₁ hm₂ hι₁ hι₂ D hcase
  have hds := fun f₁ f₂ h => hds f₁ f₂ h hm₁ hm₂ (Nesting.lift_rel₃ hι₁) (Nesting.lift_rel₃ hι₂)
  have ihm := levelRel_isPer_lt (ι := ι) hd n
  have ih : ∀ m, m < n → RunLevelRel.Unique ((levelRel sig ι m).run P) :=
    levelRel_run_unique_lt hd _
  obtain ⟨i, hi⟩ := hcase d List.mem_cons_self
  have hcase' := fun d' (hd' : d' ∈ ns) => hcase d' (List.mem_cons_of_mem _ hd')
  obtain ⟨SΘ, hT₁, hT₂⟩ := hΘ.telRel hd
  obtain ⟨RΘ, hRT₁, hRT₂⟩ := hΘ.runTelRel hd P rfl
  have hSp := TelRel.isPer hd (levelRel_isPer_lt hd κ.level.closedValue)
    (fun _ => .plain) hT₁
  have hκn : κ₁.level.closedValue ≤ n := Nat.le_trans (hκ.2 Fin.elim0) hn
  obtain ⟨hF₁, hF₂, -, hcond⟩ := FieldRel.atArgs_head hd hT₁ (fun h => h) hκn hB
  obtain ⟨hR₁, hR₂⟩ := RunFieldRel.atArgs_head hd P hT₁ hκn hB
  have hκB := ValidEqTerm₀.isTypeOfSort_atArgs hd hT₁ hB
  let F : Terms 0 [] → TermRel := FieldRel.atArgs sig ι n κ₁.quality fun ts =>
    B.subst (Subst.append θ₁ ts.toSubst)
  let R : Terms 0 [] → RunRel := RunFieldRel.atArgs sig ι P n fun ts =>
    B.subst (Subst.append θ₁ ts.toSubst)
  let G : Term 0 (Scope.extend [] ps.length) → RunObsRel := Math.Rel₃.ofGraph fun f S' =>
    RunNestDesRel sig ι P n (fun m _ => levelRel sig ι m) D m₁
      (Nesting.lift (e := .secondOrder ps ψ) @ν₁) ds
      (Subst.snoc (e := .secondOrder ps ψ) θ₁' f) S'
  have hGeq : ∀ f S', _ → G f = S' := fun _ _ hS' =>
    Math.Rel₃.ofGraph_eq hS' fun _ h' => RunNestDesRel.unique hd ihm ih h' _ hS'
  have hG : ∀ f, AbstractionRel SΘ F f f →
      RunNestDesRel sig ι P n (fun m _ => levelRel sig ι m) D m₁
        (Nesting.lift (e := .secondOrder ps ψ) @ν₁) ds
        (Subst.snoc (e := .secondOrder ps ψ) θ₁' f) (G f) ∧
      RunNestDesRel sig ι P n (fun m _ => levelRel sig ι m) D m₂
        (Nesting.lift (e := .secondOrder ps ψ) @ν₂) ds
        (Subst.snoc (e := .secondOrder ps ψ) θ₂' f) (G f) := fun f hf => by
    obtain ⟨S', h₁, h₂⟩ := hds f f (hcond f f hf) D hcase'
    rw [hGeq f S' h₁]
    exact ⟨h₁, h₂⟩
  have rest_rel_respects : ∀ f₁ f₂, AbstractionRel SΘ F f₁ f₂ → ∀ H o a, G f₁ H o a ↔ G f₂ H o a :=
    fun f₁ f₂ hf H o a => by
      have hf₂ : AbstractionRel SΘ F f₂ f₂ := fun ts us hts => by
        have htt := hSp.left hts
        obtain ⟨⟨w, hw⟩, hF⟩ := hF₁ ts htt
        have hP := FieldRel.isPer hd ihm (hF w hw)
        exact hP.trans (hP.symm (hf ts ts htt)) (hf ts us hts)
      obtain ⟨S₁, h₁, h₂⟩ := hds f₁ f₂ (hcond f₁ f₂ hf) D hcase'
      obtain ⟨S₂, h₁', h₂'⟩ := hds f₂ f₂ (hcond f₂ f₂ hf₂) D hcase'
      rw [hGeq f₁ S₁ h₁, hGeq f₂ S₂ h₁']
      exact RunNestDesRel.unique hd ihm ih h₂ _ h₂' H o a
  refine ⟨_, .cons hi hν₁ (hΘ₁ ▸ hT₁.levelLe hn) (hΘ₁ ▸ hRT₁.levelLe hn) F R
      (fun ts hts => ?_) (fun ts hts => ?_) G (fun f hf => (hG f hf).1) rest_rel_respects
      (fun ts hts => by rw [hB₁]; exact hκB.1 ts hts),
    .cons hi hν₂ (hΘ₂ ▸ hT₂.levelLe hn) (hΘ₂ ▸ hRT₂.levelLe hn) F R
      (fun ts hts => ?_) (fun ts hts => ?_) G (fun f hf => (hG f hf).2) rest_rel_respects
      (fun ts hts => by rw [hB₂]; exact hκB.2 ts hts)⟩
  · obtain ⟨⟨w, hw⟩, hF⟩ := hF₁ ts hts
    rw [hB₁]
    exact .plain hw (hF w hw)
  · obtain ⟨⟨w, hw⟩, -⟩ := hF₁ ts hts
    rw [hB₁]
    exact .plain hw (hR₁ ts hts w hw)
  · obtain ⟨⟨v, hv⟩, hF⟩ := hF₂ ts hts
    rw [hB₂]
    exact .plain hv (hF v hv)
  · obtain ⟨⟨v, hv⟩, -⟩ := hF₂ ts hts
    rw [hB₂]
    exact .plain hv (hR₂ ts hts v hv)

theorem RunNestRel.atArgs_head (hd : sig.Distinct) (P : Program) {m n : Nat} {ps : List Parameter}
    {Θ : Telescope 0 [] ps} {SΘ : FieldsRel}
    (hT₁ : TelRel sig ι m (fun k _ => levelRel sig ι k) .type (fun _ => .plain) Θ SΘ) {Γ : Scope}
    {B : Term 0 (Γ.extend ps.length)} {τ₁ τ₂ : Nest RunNestLeaf} {θ₁ θ₂ : Subst 0 [] Γ}
    (hτ₁ : Nest.All Term.LevelInvariant τ₁) (hτ₂ : Nest.All Term.LevelInvariant τ₂)
    (hB : ∀ σ₁ σ₂, EqSubst sig ι (Context.empty.append Θ) σ₁ σ₂ →
      RunNestReads sig ι P n τ₁ τ₂ (B.subst (Subst.append θ₁ σ₁))
        (B.subst (Subst.append θ₂ σ₂))) :
    (∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms →
      RunNestRel sig ι P n (fun k _ => levelRel sig ι k) τ₁ (B.subst (Subst.append θ₁ ts.toSubst))
        (RunNestRel.atArgs sig ι P n τ₁ (fun ts => B.subst (Subst.append θ₁ ts.toSubst))
          ts.terms)) ∧
    ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms →
      RunNestRel sig ι P n (fun k _ => levelRel sig ι k) τ₂ (B.subst (Subst.append θ₂ ts.toSubst))
        (RunNestRel.atArgs sig ι P n τ₁ (fun ts => B.subst (Subst.append θ₁ ts.toSubst))
          ts.terms) := by
  have ihm := levelRel_isPer_lt (ι := ι) hd n
  have ih : ∀ m, m < n → RunLevelRel.Unique ((levelRel sig ι m).run P) :=
    levelRel_run_unique_lt hd _
  have hB := fun σ₁ σ₂ h => hB σ₁ σ₂ h hτ₁ hτ₂
  have hT := TelRel.eqSubst_iff_plain hd hT₁
  have heq := fun (ts : Args 0 [] ps) R' =>
    RunNestRel.atArgs_eq (A := fun ts => B.subst (Subst.append θ₁ ts.toSubst)) (ts := ts) (R := R')
      (τ := τ₁) hd ihm ih
  refine ⟨fun ts hts => ?_, fun ts hts => ?_⟩
  · obtain ⟨R', h₁, -⟩ := hB _ _ ((hT ts ts).1 hts)
    rw [heq ts R' h₁]
    exact h₁
  · obtain ⟨R', h₁, h₂⟩ := hB _ _ ((hT ts ts).1 hts)
    rw [heq ts R' h₁]
    exact h₂

/-- The graph of run time reads a destructor whose result has a position at the marks and at the
nestings of its scope, `τ₁` and `τ₂`, with the destructors after it, which do not depend on it. -/
theorem RunNestDesReads.of_positioned_head (hd : sig.Distinct) {n : Nat} {κ : Universe 0}
    (hn : κ.level.closedValue ≤ n) {m₁ m₂ : Name → Option RunNestLeaf} {Γ : Scope} {d : Name}
    {ns : List Name} {ps : List Parameter} {p q ς : Grade} {Θ : Telescope 0 Γ ps}
    {B : Term 0 (Γ.extend ps.length)} {κ₁ : Universe 0} {ψ : ResultOwnership Grade ps.length}
    {ds : Destructors 0 (.secondOrder ps ψ :: Γ) ns} {ν₁ ν₂ : Nesting RunNestLeaf Γ}
    {θ₁ θ₂ θ₁' θ₂' : Subst 0 [] Γ} {τ₁ τ₂ : Nest RunNestLeaf}
    (hν₁ : B.nest m₁ (Nesting.liftN ps.length @ν₁) = τ₁)
    (hν₂ : B.nest m₂ (Nesting.liftN ps.length @ν₂) = τ₂) (hτ₁ : τ₁ ≠ .plain) (hτ₂ : τ₂ ≠ .plain)
    (hι₁ : Nest.All Term.LevelInvariant τ₁) (hι₂ : Nest.All Term.LevelInvariant τ₂)
    (hΘ : ValidEqTelescope₀ sig ι ⟨.type, κ.level⟩ (Θ.subst θ₁) (Θ.subst θ₂))
    (hΘ₁ : Θ.subst θ₁' = Θ.subst θ₁) (hΘ₂ : Θ.subst θ₂' = Θ.subst θ₂)
    (hB : ∀ τ₁' τ₂', EqSubst sig ι (Context.empty.append (Θ.subst θ₁)) τ₁' τ₂' →
      RunNestReads sig ι P n τ₁ τ₂ (B.subst (Subst.append θ₁' τ₁'))
        (B.subst (Subst.append θ₂' τ₂')))
    (hq : ∀ τ₁' τ₂', EqSubst sig ι (Context.empty.append (Θ.subst θ₁)) τ₁' τ₂' →
      (∃ k, (B.subst (Subst.append θ₁' τ₁')).IsTypeOfSort sig κ₁.quality k) ∧
        ∃ k, (B.subst (Subst.append θ₂' τ₂')).IsTypeOfSort sig κ₁.quality k)
    {D : Name} {i : Nat} (hi : sig.destructorCase D d = some i)
    (hds : ∀ f₁ f₂, ∃ S,
      RunNestDesRel sig ι P n (fun m _ => levelRel sig ι m) D m₁
        (Nesting.lift (e := .secondOrder ps ψ) @ν₁) ds (Subst.snoc (e := .secondOrder ps ψ) θ₁' f₁)
        S ∧
      RunNestDesRel sig ι P n (fun m _ => levelRel sig ι m) D m₂
        (Nesting.lift (e := .secondOrder ps ψ) @ν₂) ds (Subst.snoc (e := .secondOrder ps ψ) θ₂' f₂)
        S) :
    ∃ S, RunNestDesRel sig ι P n (fun m _ => levelRel sig ι m) D m₁ @ν₁
        (.cons (d := d) p q ς Θ B κ₁ ψ ds) @θ₁' S ∧
      RunNestDesRel sig ι P n (fun m _ => levelRel sig ι m) D m₂ @ν₂
        (.cons (d := d) p q ς Θ B κ₁ ψ ds) @θ₂' S := by
  have ihm := levelRel_isPer_lt (ι := ι) hd n
  have ih : ∀ m, m < n → RunLevelRel.Unique ((levelRel sig ι m).run P) :=
    levelRel_run_unique_lt hd _
  obtain ⟨SΘ, hT₁, hT₂⟩ := hΘ.telRel hd
  have hT := TelRel.eqSubst_iff_plain hd hT₁
  obtain ⟨RΘ, hRT₁, hRT₂⟩ := hΘ.runTelRel hd P rfl
  obtain ⟨hR₁, hR₂⟩ := RunNestRel.atArgs_head hd P hT₁ hι₁ hι₂ hB
  let R : Terms 0 [] → RunRel := RunNestRel.atArgs sig ι P n τ₁ fun ts =>
    B.subst (Subst.append θ₁' ts.toSubst)
  let f₀ : Term 0 (Scope.extend [] ps.length) := .sort ⟨.type, .zero⟩
  obtain ⟨G, h₀₁, h₀₂⟩ := hds f₀ f₀
  subst hν₁ hν₂
  refine ⟨_, .nested hi hτ₁ (hΘ₁ ▸ hT₁.levelLe hn) (hΘ₁ ▸ hRT₁.levelLe hn) R hR₁ G (fun f => ?_)
      fun ts hts => (hq _ _ ((hT ts ts).1 hts)).1,
    .nested hi hτ₂ (hΘ₂ ▸ hT₂.levelLe hn) (hΘ₂ ▸ hRT₂.levelLe hn) R hR₂ G (fun f => ?_)
      fun ts hts => (hq _ _ ((hT ts ts).1 hts)).2⟩
  · obtain ⟨S, h₁, h₂⟩ := hds f f₀
    have hSG : S = G := Math.Rel₃.ext_of_iff (RunNestDesRel.unique hd ihm ih h₂ _ h₀₂)
    exact hSG ▸ h₁
  · obtain ⟨S, h₁, h₂⟩ := hds f₀ f
    have hSG : S = G := Math.Rel₃.ext_of_iff (RunNestDesRel.unique hd ihm ih h₁ _ h₀₁)
    exact hSG ▸ h₂

theorem RunNestDesReads.of_nested_head (hd : sig.Distinct) {n : Nat} :
    Reading.NestedHead sig ι (fun _ => RunNestReads sig ι P n)
      (fun _ => @RunNestDesReads sig ι P n) (RunNestReadsOk n) := by
  intro _ κ hn m₁ m₂ Γ d ns ps p q ς Θ B κ₁ ψ ds ν₁ ν₂ θ₁ θ₂ θ₁' θ₂' hm₁ hm₂ hν₁ hν₂ hΘ hΘ₁ hΘ₂
    hκ hB hq hds
  intro hmi₁ hmi₂ hι₁ hι₂ D hcase
  obtain ⟨i, hi⟩ := hcase d List.mem_cons_self
  exact RunNestDesReads.of_positioned_head hd hn hm₁ hm₂ hν₁ hν₂
    (Term.nest_all (fun _ _ h => nomatch h) (Nesting.liftN_rel₃ _ hι₁) B)
    (Term.nest_all (fun _ _ h => nomatch h) (Nesting.liftN_rel₃ _ hι₂) B) hΘ hΘ₁ hΘ₂
    (hB () (Nat.le_trans (hκ.2 Fin.elim0) hn)) hq hi fun f₁ f₂ =>
      hds f₁ f₂ hmi₁ hmi₂ (Nesting.lift_rel₃ hι₁) (Nesting.lift_rel₃ hι₂) D
        fun d' hd' => hcase d' (List.mem_cons_of_mem _ hd')

theorem RunNestDesReads.of_recursive_head (hd : sig.Distinct) {n : Nat} :
    Reading.RecursiveHead sig ι (fun _ => RunNestBlockReads sig ι P n)
      (fun _ => @RunNestDesReads sig ι P n) (RunNestReadsOk n) := by
  intro _ κ hn m₁ m₂ Γ d ns ps p q ς Θ D qs ls ps' Δ as ψ ds ν₁ ν₂ θ₁ θ₂ θ₁' θ₂' y₁ y₂ hy₁ hy₂
    hΘ hΘ₁ hΘ₂ hB hq hds
  intro hmi₁ hmi₂ hι₁ hι₂ D' hcase
  obtain ⟨i, hi⟩ := hcase d List.mem_cons_self
  exact RunNestDesReads.of_positioned_head hd hn (τ₁ := .direct y₁) (τ₂ := .direct y₂)
    (by rw [Term.nest, hy₁]) (by rw [Term.nest, hy₂]) nofun nofun (.direct (hmi₁ D y₁ hy₁))
    (.direct (hmi₂ D y₂ hy₂)) hΘ hΘ₁ hΘ₂ (fun τ₁ τ₂ h => (hB τ₁ τ₂ h).1) hq hi fun f₁ f₂ =>
      hds f₁ f₂ hmi₁ hmi₂ (Nesting.lift_rel₃ hι₁) (Nesting.lift_rel₃ hι₂) D'
        fun d' hd' => hcase d' (List.mem_cons_of_mem _ hd')

/-! ## Instances of Codata Types

An instance of a codata type that the graph reads is of a level that the graph bounds. -/

theorem RunFieldRel.codata_inv (hd : sig.Distinct) {n : Nat} {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} {as : InstanceArgs 0 [] decl.scope}
    (h : sig.HasCodataType D decl T) (hI : decl.AsMany qs ls ps)
    {R : RunRel}
    (hR : RunFieldRel sig ι P n (fun m _ => levelRel sig ι m) (.inst D qs ls ps as) R) :
    hI.sort.level.closedValue ≤ n := by
  have hu : ∀ m R, RunUnivRel sig ι P m (fun k _ => levelRel sig ι k) (.inst D qs ls ps as) R →
      hI.sort.level.closedValue = m :=
    fun m R hu => by
      cases hu with
      | data h' _ hv' => exact (hd.inst_data_codata h' h hv'.symm).elim
      | codata h' _ hv' _ hn' =>
        obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.codataInst_unique h h' hv'
        exact hn'
  have hb : ∀ m b, PropRel sig ι m (fun k _ => levelRel sig ι k) (.inst D qs ls ps as) b →
      hI.sort.level.closedValue = m :=
    fun m b hb => by
      cases hb with
      | data h' _ hv' => exact (hd.inst_data_codata h' h hv'.symm).elim
      | codata h' _ hv' _ hn' =>
        obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.codataInst_unique h h' hv'
        exact hn'
  cases hR with
  | univ hu' => exact Nat.le_of_eq (hu n _ hu')
  | univBelow m hm hu' =>
    exact Nat.le_trans (Nat.le_of_eq (hu m _ (levelRel_run_iff.1 hu'))) (Nat.le_of_lt hm)
  | prop hb' => exact Nat.le_of_eq (hb n _ hb')
  | propBelow m hm hb' =>
    exact Nat.le_trans (Nat.le_of_eq (hb m _ (levelRel_prop_iff.1 hb'))) (Nat.le_of_lt hm)

theorem RunFieldRel.data_inv (hd : sig.Distinct) {n : Nat} {decl : TypeDeclaration} {D : Name}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} {as : InstanceArgs 0 [] decl.scope}
    (h : sig.HasDataType D decl T) (hI : decl.AsMany qs ls ps)
    {R : RunRel}
    (hR : RunFieldRel sig ι P n (fun m _ => levelRel sig ι m) (.inst D qs ls ps as) R) :
    hI.sort.level.closedValue ≤ n := by
  have hu : ∀ m R, RunUnivRel sig ι P m (fun k _ => levelRel sig ι k) (.inst D qs ls ps as) R →
      hI.sort.level.closedValue = m :=
    fun m R hu => by
      cases hu with
      | data h' _ hv' _ hn' =>
        obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.dataInst_unique h h' hv'
        exact hn'
      | codata h' _ hv' => exact (hd.inst_data_codata h h' hv').elim
  have hb : ∀ m b, PropRel sig ι m (fun k _ => levelRel sig ι k) (.inst D qs ls ps as) b →
      hI.sort.level.closedValue = m :=
    fun m b hb => by
      cases hb with
      | data h' _ hv' _ hn' =>
        obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.dataInst_unique h h' hv'
        exact hn'
      | codata h' _ hv' => exact (hd.inst_data_codata h h' hv').elim
  cases hR with
  | univ hu' => exact Nat.le_of_eq (hu n _ hu')
  | univBelow m hm hu' =>
    exact Nat.le_trans (Nat.le_of_eq (hu m _ (levelRel_run_iff.1 hu'))) (Nat.le_of_lt hm)
  | prop hb' => exact Nat.le_of_eq (hb n _ hb')
  | propBelow m hm hb' =>
    exact Nat.le_trans (Nat.le_of_eq (hb m _ (levelRel_prop_iff.1 hb'))) (Nat.le_of_lt hm)

/-! ## Fields of a Data Type Read at Two Nestings

The graph reads the fields of the constructors of a block of data types at the nestings of the
arguments of an instance, on each side of the reading, and gives them the same relation of run time
at two instances that the relation across the sides relates, for two families of the recursive
fields that are the same there. -/

/-- The relation of run time of the terms of the fields of the constructor `c` of a block at a
closed instance `A` of one of its types, for the program `𝒫`, which the graph at the level `n` gives
its fields at the levels and the arguments of `A`, read at the nestings that the marks `mark` and
the nestings `ν` of the parameters give them. -/
def TypeDeclaration.runNestFieldsRelAt (sig : Signature) (ι : Interpretation)
    (decl : TypeDeclaration)
    {qs : List Quality} {ps : List Grade} (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (P : Program) (n : Nat) (mark : Name → Option RunNestLeaf) (ν : Nesting RunNestLeaf decl.scope)
    (c : Constructor decl.sorts decl.grades decl.levels decl.scope) : Term 0 [] → RunFieldsRel :=
  Math.Rel₃.ofGraph fun A S => ∃ (D : Name) (ls' : List (Level 0))
    (hI' : decl.AsMany qs ls' ps) (as' : InstanceArgs 0 [] decl.scope),
    A = .inst D qs ls' ps as' ∧
    RunTelRel sig ι P n (fun m _ => levelRel sig ι m) ((c.fields hqp.inst).nestInAt mark @ν)
      (c.fieldsAt hqp.inst hI'.levelSubst as') S

theorem TypeDeclaration.runNestFieldsRelAt_eq (hd : sig.Distinct) {decl : TypeDeclaration}
    {qs : List Quality} {ps : List Grade} {hqp : Instance.AsMany decl.sorts decl.grades qs ps}
    {P : Program} {n : Nat} {mark : Name → Option RunNestLeaf} {ν : Nesting RunNestLeaf decl.scope}
    {c : Constructor decl.sorts decl.grades decl.levels decl.scope} {D : Name}
    {ls' : List (Level 0)} (hI' : decl.AsMany qs ls' ps) {as' : InstanceArgs 0 [] decl.scope}
    {S : RunFieldsRel}
    (h : RunTelRel sig ι P n (fun m _ => levelRel sig ι m) ((c.fields hqp.inst).nestInAt mark @ν)
      (c.fieldsAt hqp.inst hI'.levelSubst as') S) :
    decl.runNestFieldsRelAt sig ι hqp P n mark @ν c (.inst D qs ls' ps as') = S :=
  Math.Rel₃.ofGraph_eq ⟨D, ls', hI', as', rfl, h⟩ fun _ ⟨_, _, _, _, hA, h'⟩ => by
    cases hA
    exact RunTelRel.congr hd (levelRel_isPer_lt hd _) (levelRel_run_unique_lt hd _) h' _ _ h
      (fun _ => Nest.rel₃_refl (fun _ _ _ _ _ => .rfl) _)

/-- The fields of a constructor of a block of data types, which the graph reads at two nestings of
the arguments `ā₁'` and `ā₂'` of an instance, whatever the relations at the positions of the block
that the graph reads with the same equality, are read at two instances that the relation across the
two sides relates with the same equality, for two families of the recursive fields that are the
same at two instances that it relates. -/
theorem TypeDeclaration.runNestFieldsRelAt_across (hd : sig.Distinct) {decl : TypeDeclaration}
    (hdecl : .typeDeclaration decl ∈ sig) {qs : List Quality} {ls : List (Level 0)}
    {ps : List Grade} (hI : decl.AsMany qs ls ps) (hs : (decl.sort hI.inst).quality = .type)
    {P : Program}
    {n : Nat}
    {as₁ as₂ as₁' as₂' : InstanceArgs 0 [] decl.scope}
    {νs₁ νs₂ : List (Nest RunNestLeaf)} (hνs₁ : Nest.All Term.LevelInvariant (.inst νs₁))
    (hνs₂ : Nest.All Term.LevelInvariant (.inst νs₂))
    (hfin : ∀ m₁ m₂ : Name → RunNestLeaf,
      (∀ D' ∈ decl.names, ∀ bs₁ bs₂ : Args 0 [] decl.varyingParams,
        EqSubst sig ι ((decl.params hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
          ((as₁.uniform decl.varying).withVarying bs₁).toSubst
          ((as₂.uniform decl.varying).withVarying bs₂).toSubst →
        RunNestBlockReads sig ι P n (m₁ D') (m₂ D')
          (((decl.blockInstance hI.inst D' (.identity decl.scope)).atLevels
            fun x => (hI.levelSubst x).closedValue).subst
            ((as₁'.uniform decl.varying).withVarying bs₁).toSubst)
          (((decl.blockInstance hI.inst D' (.identity decl.scope)).atLevels
            fun x => (hI.levelSubst x).closedValue).subst
            ((as₂'.uniform decl.varying).withVarying bs₂).toSubst)) →
      ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors, ∀ bs₁ bs₂ : Args 0 [] decl.varyingParams,
        EqSubst sig ι ((decl.params hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
          ((as₁.uniform decl.varying).withVarying bs₁).toSubst
          ((as₂.uniform decl.varying).withVarying bs₂).toSubst →
        RunNestTelReads sig ι P n (Nest.marks decl.names m₁) (Nest.marks decl.names m₂)
          (Nesting.ofArgs νs₁) (Nesting.ofArgs νs₂)
          ((c.fields hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
          ((as₁'.uniform decl.varying).withVarying bs₁).toSubst
          ((as₂'.uniform decl.varying).withVarying bs₂).toSubst)
    {α : Type} {leaf : Family (Term 0 []) α → Name → RunNestLeaf}
    (hinv : ∀ X D, Term.LevelInvariant (leaf X D))
    (hleaf : ∀ (X₁ X₂ : Family (Term 0 []) α) (D : Name) (B₁ B₂ : Term 0 []),
      (∀ B₁' B₂', Term.LevelEquiv B₁ B₁' → Term.LevelEquiv B₂ B₂' → ∀ a,
        X₁ D B₁' a ↔ X₂ D B₂' a) → leaf X₁ D B₁ = leaf X₂ D B₂)
    {X₁ X₂ : Family (Term 0 []) α}
    (hX : ∀ D b c, decl.varyingRel sig ι hI as₁ as₁' as₂ as₂' D b c → ∀ a,
      X₁ D b a ↔ X₂ D c a)
    {T' : DataType decl.sorts decl.grades decl.levels decl.scope} (hT' : T' ∈ decl.dataTypes)
    {c : Constructor decl.sorts decl.grades decl.levels decl.scope} (hc : c ∈ T'.constructors)
    {B₁ B₂ : Term 0 []} (hB : decl.varyingRel sig ι hI as₁ as₁' as₂ as₂' T'.name B₁ B₂) :
    (∀ (ls' : List (Level 0)) (hI' : decl.AsMany qs ls' ps) (as' : InstanceArgs 0 [] decl.scope),
      B₁ = .inst T'.name qs ls' ps as' →
      RunTelRel sig ι P n (fun m _ => levelRel sig ι m)
        ((c.fields hI.inst).nestInAt (Nest.marks decl.names (leaf X₁)) (Nesting.ofArgs νs₁))
        (c.fieldsAt hI.inst hI'.levelSubst as')
        (decl.runNestFieldsRelAt sig ι hI.toAsMany P n (Nest.marks decl.names (leaf X₁))
          (Nesting.ofArgs νs₁) c B₁) ∧
      ∀ H ts bs, decl.runNestFieldsRelAt sig ι hI.toAsMany P n (Nest.marks decl.names (leaf X₁))
          (Nesting.ofArgs νs₁) c B₁ H ts bs →
        (c.fieldsAt hI.inst hI'.levelSubst as').UsedTypes sig ι ts) ∧
    (∀ (ls' : List (Level 0)) (hI' : decl.AsMany qs ls' ps) (as' : InstanceArgs 0 [] decl.scope),
      B₂ = .inst T'.name qs ls' ps as' →
      RunTelRel sig ι P n (fun m _ => levelRel sig ι m)
        ((c.fields hI.inst).nestInAt (Nest.marks decl.names (leaf X₂)) (Nesting.ofArgs νs₂))
        (c.fieldsAt hI.inst hI'.levelSubst as')
        (decl.runNestFieldsRelAt sig ι hI.toAsMany P n (Nest.marks decl.names (leaf X₂))
          (Nesting.ofArgs νs₂) c B₂) ∧
      ∀ H ts bs, decl.runNestFieldsRelAt sig ι hI.toAsMany P n (Nest.marks decl.names (leaf X₂))
          (Nesting.ofArgs νs₂) c B₂ H ts bs →
        (c.fieldsAt hI.inst hI'.levelSubst as').UsedTypes sig ι ts) ∧
    decl.runNestFieldsRelAt sig ι hI.toAsMany P n (Nest.marks decl.names (leaf X₁))
      (Nesting.ofArgs νs₁) c
        B₁ =
      decl.runNestFieldsRelAt sig ι hI.toAsMany P n (Nest.marks decl.names (leaf X₂))
        (Nesting.ofArgs νs₂) c
        B₂ := by
  obtain ⟨bs₁, bs₂, hE, hb₁, hb₂⟩ := hB
  cases hνs₁ with | inst h₁ =>
  cases hνs₂ with | inst h₂ =>
  have hm : ∀ X D Y, Nest.marks decl.names (leaf X) D = some Y → Term.LevelInvariant Y :=
    fun X D Y h => by
      unfold Nest.marks at h
      split at h
      · cases h
        exact hinv X D
      · cases h
  have hct : ∀ {D'} (a' : InstanceArgs 0 [] decl.scope), D' ∈ decl.names →
      (((decl.blockInstance hI.inst D' (.identity decl.scope)).atLevels
        fun x => (hI.levelSubst x).closedValue).subst a'.toSubst).ComputesToType sig ι :=
    fun a' hD' => by
      obtain ⟨_, hk⟩ := decl.blockInstance_atLevels_subst_isTypeOfSort hdecl hI a' hD'
      rw [hs] at hk
      exact hk.computesToType hd
  obtain ⟨S, hS₁, hS₂, hU⟩ := hfin (leaf X₁) (leaf X₂)
    (fun D' hD' cs₁ cs₂ hcs => ⟨fun _ _ => by
      have e := hleaf X₁ X₂ D' _ _ fun B₁' B₂' e₁ e₂ a => hX D' B₁' B₂' ⟨cs₁, cs₂, hcs, e₁, e₂⟩ a
      exact ⟨_, .direct, e ▸ .direct⟩, hct _ hD', hct _ hD'⟩)
    T' hT' c hc bs₁ bs₂ hE (hm X₁) (hm X₂) (Nesting.ofArgs_rel₃ h₁) (Nesting.ofArgs_rel₃ h₂)
  rw [Telescope.nestInAt_atLevels] at hS₁ hS₂
  have side : ∀ {a' : InstanceArgs 0 [] decl.scope} {bs : Args 0 [] decl.varyingParams}
      {νs : List (Nest RunNestLeaf)}
      (_ : Nest.ListRel₃ (fun a _ _ => Term.LevelInvariant a) νs νs νs)
      (X : Family (Term 0 []) α) {B : Term 0 []},
      Term.LevelEquiv (((decl.blockInstance hI.inst T'.name (.identity decl.scope)).atLevels
        fun x => (hI.levelSubst x).closedValue).subst
          ((a'.uniform decl.varying).withVarying bs).toSubst) B →
      RunTelRel sig ι P n (fun m _ => levelRel sig ι m)
        ((c.fields hI.inst).nestInAt (Nest.marks decl.names (leaf X)) (Nesting.ofArgs νs))
        (((c.fields hI.inst).atLevels fun x => (hI.levelSubst x).closedValue).subst
          ((a'.uniform decl.varying).withVarying bs).toSubst) S →
      ∀ (ls' : List (Level 0)) (hI' : decl.AsMany qs ls' ps)
        (as' : InstanceArgs 0 [] decl.scope), B = .inst T'.name qs ls' ps as' →
      RunTelRel sig ι P n (fun m _ => levelRel sig ι m)
        ((c.fields hI.inst).nestInAt (Nest.marks decl.names (leaf X)) (Nesting.ofArgs νs))
        (c.fieldsAt hI.inst hI'.levelSubst as') S := by
    intro a' bs νs hνs X B hb hS ls' hI' as' e
    subst e
    obtain ⟨_, _, he, hls, hσ⟩ := decl.blockInstance_atLevels_subst_inv hI hb
    obtain ⟨-, -, -, e₁, -, he⟩ := Term.inst.inj he
    subst e₁
    cases he
    have hΘ := ((c.fields hI.inst).closedValues_levelEquiv hI'.levelSubst hσ.symm).symm
    rw [← hls.closedValues hI.levels hI'.levels] at hΘ
    exact RunTelRel.levelEquiv hd (levelRel_levelInvariant_lt hd n) hS hΘ
      (Telescope.nestInAt_rel₃
        (r := fun (x y _ : RunNestLeaf) => ∀ B B', Term.LevelEquiv B B' → x B = y B')
        (Nest.marks_rel₃ _ fun D _ _ hB => hinv X D _ _ hB)
        (Nesting.ofArgs_rel₃ (Nest.ListRel₃.diagonal (fun _ ha B B' hB => ha B B' hB) hνs)) _)
  have sideU : ∀ {a' : InstanceArgs 0 [] decl.scope} {bs : Args 0 [] decl.varyingParams}
      {B : Term 0 []},
      Term.LevelEquiv (((decl.blockInstance hI.inst T'.name (.identity decl.scope)).atLevels
        fun x => (hI.levelSubst x).closedValue).subst
          ((a'.uniform decl.varying).withVarying bs).toSubst) B →
      ∀ ts, (((c.fields hI.inst).atLevels fun x => (hI.levelSubst x).closedValue).subst
          ((a'.uniform decl.varying).withVarying bs).toSubst).UsedTypes sig ι ts →
      ∀ (ls' : List (Level 0)) (hI' : decl.AsMany qs ls' ps)
        (as' : InstanceArgs 0 [] decl.scope), B = .inst T'.name qs ls' ps as' →
      (c.fieldsAt hI.inst hI'.levelSubst as').UsedTypes sig ι ts := by
    intro a' bs B hb ts hu ls' hI' as' e
    subst e
    obtain ⟨_, _, he, hls, hσ⟩ := decl.blockInstance_atLevels_subst_inv hI hb
    obtain ⟨-, -, -, e₁, -, he⟩ := Term.inst.inj he
    subst e₁
    cases he
    have hΘ := ((c.fields hI.inst).closedValues_levelEquiv hI'.levelSubst hσ.symm).symm
    rw [← hls.closedValues hI.levels hI'.levels] at hΘ
    exact Telescope.UsedTypes.levelEquiv hd hΘ ts hu
  have hF : ∀ {a' : InstanceArgs 0 [] decl.scope} {bs : Args 0 [] decl.varyingParams}
      {νs : List (Nest RunNestLeaf)}
      (_ : Nest.ListRel₃ (fun a _ _ => Term.LevelInvariant a) νs νs νs)
      (X : Family (Term 0 []) α) {B : Term 0 []},
      Term.LevelEquiv (((decl.blockInstance hI.inst T'.name (.identity decl.scope)).atLevels
        fun x => (hI.levelSubst x).closedValue).subst
          ((a'.uniform decl.varying).withVarying bs).toSubst) B →
      RunTelRel sig ι P n (fun m _ => levelRel sig ι m)
        ((c.fields hI.inst).nestInAt (Nest.marks decl.names (leaf X)) (Nesting.ofArgs νs))
        (((c.fields hI.inst).atLevels fun x => (hI.levelSubst x).closedValue).subst
          ((a'.uniform decl.varying).withVarying bs).toSubst) S →
      decl.runNestFieldsRelAt sig ι hI.toAsMany P n (Nest.marks decl.names (leaf X))
        (Nesting.ofArgs νs) c
        B = S := by
    intro a' bs νs hνs X B hb hS
    obtain ⟨ls', as', rfl, hls, -⟩ := decl.blockInstance_atLevels_subst_inv hI hb
    have hI' := hI.levelEquiv hls
    exact TypeDeclaration.runNestFieldsRelAt_eq hd hI'
      (side hνs X hb hS ls' hI' as' rfl)
  refine ⟨fun ls' hI' as' e => ?_, fun ls' hI' as' e => ?_, ?_⟩
  · rw [hF h₁ X₁ hb₁ hS₁]
    exact ⟨side h₁ X₁ hb₁ hS₁ ls' hI' as' e,
      fun H ts bs h => sideU hb₁ ts (hU H ts bs h).1 ls' hI' as' e⟩
  · rw [hF h₂ X₂ hb₂ hS₂]
    exact ⟨side h₂ X₂ hb₂ hS₂ ls' hI' as' e,
      fun H ts bs h => sideU hb₂ ts (hU H ts bs h).2 ls' hI' as' e⟩
  · rw [hF h₁ X₁ hb₁ hS₁, hF h₂ X₂ hb₂ hS₂]

/-- The premises of the clauses of a data type at a nesting on each side of a reading, for the
relation of each side between the instances: the fields of the constructors are read at each
instance of its support, read the family on the support only, and have the same equality at two
instances that it relates. -/
theorem TypeDeclaration.runNestFieldsRelAt_sides (hd : sig.Distinct) {decl : TypeDeclaration}
    (hdecl : .typeDeclaration decl ∈ sig) {qs : List Quality} {ls : List (Level 0)}
    {ps : List Grade} (hI : decl.AsMany qs ls ps) (hs : (decl.sort hI.inst).quality = .type)
    {P : Program}
    {n : Nat}
    {as₁ as₂ as₁' as₂' : InstanceArgs 0 [] decl.scope}
    (hctx : ValidCtx₀ sig ι
      ((decl.params hI.inst).atLevels fun x => (hI.levelSubst x).closedValue))
    (hargs : EqSubst sig ι ((decl.params hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
      ((as₁.uniform decl.varying).withVarying (as₁'.varying decl.varying)).toSubst
      ((as₂.uniform decl.varying).withVarying (as₂'.varying decl.varying)).toSubst)
    {νs₁ νs₂ : List (Nest RunNestLeaf)} (hνs₁ : Nest.All Term.LevelInvariant (.inst νs₁))
    (hνs₂ : Nest.All Term.LevelInvariant (.inst νs₂))
    (hfin : ∀ m₁ m₂ : Name → RunNestLeaf,
      (∀ D' ∈ decl.names, ∀ bs₁ bs₂ : Args 0 [] decl.varyingParams,
        EqSubst sig ι ((decl.params hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
          ((as₁.uniform decl.varying).withVarying bs₁).toSubst
          ((as₂.uniform decl.varying).withVarying bs₂).toSubst →
        RunNestBlockReads sig ι P n (m₁ D') (m₂ D')
          (((decl.blockInstance hI.inst D' (.identity decl.scope)).atLevels
            fun x => (hI.levelSubst x).closedValue).subst
            ((as₁'.uniform decl.varying).withVarying bs₁).toSubst)
          (((decl.blockInstance hI.inst D' (.identity decl.scope)).atLevels
            fun x => (hI.levelSubst x).closedValue).subst
            ((as₂'.uniform decl.varying).withVarying bs₂).toSubst)) →
      ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors, ∀ bs₁ bs₂ : Args 0 [] decl.varyingParams,
        EqSubst sig ι ((decl.params hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
          ((as₁.uniform decl.varying).withVarying bs₁).toSubst
          ((as₂.uniform decl.varying).withVarying bs₂).toSubst →
        RunNestTelReads sig ι P n (Nest.marks decl.names m₁) (Nest.marks decl.names m₂)
          (Nesting.ofArgs νs₁) (Nesting.ofArgs νs₂)
          ((c.fields hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
          ((as₁'.uniform decl.varying).withVarying bs₁).toSubst
          ((as₂'.uniform decl.varying).withVarying bs₂).toSubst)
    {α : Type} {leaf : Family (Term 0 []) α → Name → RunNestLeaf}
    (hinv : ∀ X D, Term.LevelInvariant (leaf X D))
    (hleaf : ∀ (X₁ X₂ : Family (Term 0 []) α) (D : Name) (B₁ B₂ : Term 0 []),
      (∀ B₁' B₂', Term.LevelEquiv B₁ B₁' → Term.LevelEquiv B₂ B₂' → ∀ a,
        X₁ D B₁' a ↔ X₂ D B₂' a) → leaf X₁ D B₁ = leaf X₂ D B₂) :
    (∀ X : Family (Term 0 []) α,
      X.Respects (decl.varyingRel sig ι hI as₁ as₁' as₁ as₁') →
      ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors, ∀ (ls' : List (Level 0))
        (hI' : decl.AsMany qs ls' ps) (as' : InstanceArgs 0 [] decl.scope),
      decl.varyingRel sig ι hI as₁ as₁' as₁ as₁' T'.name (.inst T'.name qs ls' ps as')
        (.inst T'.name qs ls' ps as') →
      RunTelRel sig ι P n (fun m _ => levelRel sig ι m)
        ((c.fields hI.inst).nestInAt (Nest.marks decl.names (leaf X)) (Nesting.ofArgs νs₁))
        (c.fieldsAt hI.inst hI'.levelSubst as')
        (decl.runNestFieldsRelAt sig ι hI.toAsMany P n (Nest.marks decl.names (leaf X))
          (Nesting.ofArgs νs₁)
          c (.inst T'.name qs ls' ps as'))) ∧
    (∀ X : Family (Term 0 []) α,
      X.Respects (decl.varyingRel sig ι hI as₁ as₁' as₁ as₁') →
      ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors,
      ∀ A, decl.varyingRel sig ι hI as₁ as₁' as₁ as₁' T'.name A A → ∀ H ts as,
        decl.runNestFieldsRelAt sig ι hI.toAsMany P n (Nest.marks decl.names (leaf X))
          (Nesting.ofArgs νs₁)
            c A H ts as ↔
          decl.runNestFieldsRelAt sig ι hI.toAsMany P n
            (Nest.marks decl.names
              (leaf (X.restrict (decl.varyingRel sig ι hI as₁ as₁' as₁ as₁'))))
            (Nesting.ofArgs νs₁) c A H ts as) ∧
    (∀ X : Family (Term 0 []) α,
      X.Respects (decl.varyingRel sig ι hI as₁ as₁' as₁ as₁') →
      ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors,
      ∀ A A', decl.varyingRel sig ι hI as₁ as₁' as₁ as₁' T'.name A A' → ∀ H ts as,
        decl.runNestFieldsRelAt sig ι hI.toAsMany P n (Nest.marks decl.names (leaf X))
          (Nesting.ofArgs νs₁)
            c A H ts as ↔
          decl.runNestFieldsRelAt sig ι hI.toAsMany P n (Nest.marks decl.names (leaf X))
            (Nesting.ofArgs νs₁) c A' H ts as) ∧
    (∀ X : Family (Term 0 []) α,
      X.Respects (decl.varyingRel sig ι hI as₁ as₁' as₁ as₁') →
      ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors, ∀ (ls' : List (Level 0))
        (hI' : decl.AsMany qs ls' ps) (as' : InstanceArgs 0 [] decl.scope),
      decl.varyingRel sig ι hI as₁ as₁' as₁ as₁' T'.name (.inst T'.name qs ls' ps as')
        (.inst T'.name qs ls' ps as') →
      ∀ H ts bs, decl.runNestFieldsRelAt sig ι hI.toAsMany P n (Nest.marks decl.names (leaf X))
          (Nesting.ofArgs νs₁) c (.inst T'.name qs ls' ps as') H ts bs →
        (c.fieldsAt hI.inst hI'.levelSubst as').UsedTypes sig ι ts) ∧
    (∀ X : Family (Term 0 []) α,
      X.Respects (decl.varyingRel sig ι hI as₂ as₂' as₂ as₂') →
      ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors, ∀ (ls' : List (Level 0))
        (hI' : decl.AsMany qs ls' ps) (as' : InstanceArgs 0 [] decl.scope),
      decl.varyingRel sig ι hI as₂ as₂' as₂ as₂' T'.name (.inst T'.name qs ls' ps as')
        (.inst T'.name qs ls' ps as') →
      RunTelRel sig ι P n (fun m _ => levelRel sig ι m)
        ((c.fields hI.inst).nestInAt (Nest.marks decl.names (leaf X)) (Nesting.ofArgs νs₂))
        (c.fieldsAt hI.inst hI'.levelSubst as')
        (decl.runNestFieldsRelAt sig ι hI.toAsMany P n (Nest.marks decl.names (leaf X))
          (Nesting.ofArgs νs₂)
          c (.inst T'.name qs ls' ps as'))) ∧
    (∀ X : Family (Term 0 []) α,
      X.Respects (decl.varyingRel sig ι hI as₂ as₂' as₂ as₂') →
      ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors,
      ∀ A, decl.varyingRel sig ι hI as₂ as₂' as₂ as₂' T'.name A A → ∀ H ts as,
        decl.runNestFieldsRelAt sig ι hI.toAsMany P n (Nest.marks decl.names (leaf X))
          (Nesting.ofArgs νs₂)
            c A H ts as ↔
          decl.runNestFieldsRelAt sig ι hI.toAsMany P n
            (Nest.marks decl.names
              (leaf (X.restrict (decl.varyingRel sig ι hI as₂ as₂' as₂ as₂'))))
            (Nesting.ofArgs νs₂) c A H ts as) ∧
    (∀ X : Family (Term 0 []) α,
      X.Respects (decl.varyingRel sig ι hI as₂ as₂' as₂ as₂') →
      ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors,
      ∀ A A', decl.varyingRel sig ι hI as₂ as₂' as₂ as₂' T'.name A A' → ∀ H ts as,
        decl.runNestFieldsRelAt sig ι hI.toAsMany P n (Nest.marks decl.names (leaf X))
          (Nesting.ofArgs νs₂)
            c A H ts as ↔
          decl.runNestFieldsRelAt sig ι hI.toAsMany P n (Nest.marks decl.names (leaf X))
            (Nesting.ofArgs νs₂) c A' H ts as) ∧
    (∀ X : Family (Term 0 []) α,
      X.Respects (decl.varyingRel sig ι hI as₂ as₂' as₂ as₂') →
      ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors, ∀ (ls' : List (Level 0))
        (hI' : decl.AsMany qs ls' ps) (as' : InstanceArgs 0 [] decl.scope),
      decl.varyingRel sig ι hI as₂ as₂' as₂ as₂' T'.name (.inst T'.name qs ls' ps as')
        (.inst T'.name qs ls' ps as') →
      ∀ H ts bs, decl.runNestFieldsRelAt sig ι hI.toAsMany P n (Nest.marks decl.names (leaf X))
          (Nesting.ofArgs νs₂) c (.inst T'.name qs ls' ps as') H ts bs →
        (c.fieldsAt hI.inst hI'.levelSubst as').UsedTypes sig ι ts) := by
  have hM := decl.varyingRel_matches hctx as₁ as₁' as₂ as₂'
  have hP₁ := (decl.varyingRel_indexData hctx as₁ as₁').isPer
  have hP₂ := (decl.varyingRel_indexData hctx as₂ as₂').isPer
  have hu₁ := (EqSubst.split_varying decl.varying _ hargs).1
  have hu₂ := (EqSubst.split_varying decl.varying _ (hargs.symm hctx)).1
  simp only [InstanceArgs.uniform_withVarying] at hu₁ hu₂
  have pair := fun {X₁ X₂ : Family (Term 0 []) α} hX {T'} hT' {c} hc {B₁ B₂} hB =>
    TypeDeclaration.runNestFieldsRelAt_across hd hdecl hI hs hνs₁ hνs₂ hfin hinv hleaf
      (X₁ := X₁) (X₂ := X₂) hX (T' := T') hT' (c := c) hc (B₁ := B₁) (B₂ := B₂) hB
  -- The family across the relation on the other side, from each side.
  have to₂ : ∀ X : Family (Term 0 []) α,
      X.Respects (decl.varyingRel sig ι hI as₁ as₁' as₁ as₁') →
      ∀ D b c, decl.varyingRel sig ι hI as₁ as₁' as₂ as₂' D b c → ∀ a,
        X D b a ↔ X.across (decl.varyingRel sig ι hI as₁ as₁' as₂ as₂') D c a :=
    fun X hX _ _ _ h a => hX.across_iff hM h a
  have to₁ : ∀ X : Family (Term 0 []) α,
      X.Respects (decl.varyingRel sig ι hI as₂ as₂' as₂ as₂') →
      ∀ D b c, decl.varyingRel sig ι hI as₁ as₁' as₂ as₂' D b c → ∀ a,
        X.across (fun D c b => decl.varyingRel sig ι hI as₁ as₁' as₂ as₂' D b c) D b a ↔
          X D c a :=
    fun X hX _ _ _ h a => (hX.across_iff hM.symm h a).symm
  have ex₁ : ∀ {D B}, decl.varyingRel sig ι hI as₁ as₁' as₁ as₁' D B B →
      ∃ C, decl.varyingRel sig ι hI as₁ as₁' as₂ as₂' D B C :=
    fun h => decl.varyingRel_exists hctx hu₁ h
  have ex₂ : ∀ {D C}, decl.varyingRel sig ι hI as₂ as₂' as₂ as₂' D C C →
      ∃ B, decl.varyingRel sig ι hI as₁ as₁' as₂ as₂' D B C :=
    fun h => let ⟨B, hB⟩ := decl.varyingRel_exists hctx hu₂ h; ⟨B, hB.swap hctx⟩
  refine ⟨fun X hX T' hT' c hc ls' hI' as' hA => ?_, fun X hX T' hT' c hc A hA H ts as => ?_,
    fun X hX T' hT' c hc A A' hA H ts as => ?_,
    fun X hX T' hT' c hc ls' hI' as' hA H ts bs h => ?_, fun X hX T' hT' c hc ls' hI' as' hA => ?_,
    fun X hX T' hT' c hc A hA H ts as => ?_, fun X hX T' hT' c hc A A' hA H ts as => ?_,
    fun X hX T' hT' c hc ls' hI' as' hA H ts bs h => ?_⟩
  · obtain ⟨C, hC⟩ := ex₁ hA
    exact ((pair (to₂ X hX) hT' hc hC).1 ls' hI' as' rfl).1
  · obtain ⟨C, hC⟩ := ex₁ hA
    rw [(pair (to₂ X hX) hT' hc hC).2.2, (pair (to₂ _ (hX.restrict hP₁)) hT' hc hC).2.2,
      Family.across_restrict hM]
  · obtain ⟨C, hC⟩ := ex₁ ((hP₁ _).left hA)
    have hC' := (hM _ _ _ hC A' C).2.2 hA ((hM _ _ _ hC A C).2.1 hC)
    rw [(pair (to₂ X hX) hT' hc hC).2.2, (pair (to₂ X hX) hT' hc hC').2.2]
  · obtain ⟨C, hC⟩ := ex₁ hA
    exact ((pair (to₂ X hX) hT' hc hC).1 ls' hI' as' rfl).2 H ts bs h
  · obtain ⟨B, hB⟩ := ex₂ hA
    exact ((pair (to₁ X hX) hT' hc hB).2.1 ls' hI' as' rfl).1
  · obtain ⟨B, hB⟩ := ex₂ hA
    rw [← (pair (to₁ X hX) hT' hc hB).2.2, ← (pair (to₁ _ (hX.restrict hP₂)) hT' hc hB).2.2,
      Family.across_restrict hM.symm]
  · obtain ⟨B, hB⟩ := ex₂ ((hP₂ _).left hA)
    have hB' := (hM _ _ _ hB B A').2.2 ((hM _ _ _ hB B A).1 hB) hA
    rw [← (pair (to₁ X hX) hT' hc hB).2.2, ← (pair (to₁ X hX) hT' hc hB').2.2]
  · obtain ⟨B, hB⟩ := ex₂ hA
    exact ((pair (to₁ X hX) hT' hc hB).2.1 ls' hI' as' rfl).2 H ts bs h

/-! ## Destructors of a Codata Type Read at Two Nestings

The graph of run time reads the destructors of a codata type, whose recursive destructors return
instances of the type itself, at the nestings of the arguments of an instance, on each side of the
reading, and gives them the same relation of run time at two instances that the relation across the
sides relates, for two families of the recursive destructors that are the same there. -/

/-- The relation of run time of the observations by the destructors of the codata type `T` of a
block at a closed instance `A`, which the graph of run time at the level `n` gives its destructors
at the levels and the arguments of `A`, read at the nestings that the marks `mark` and the nestings
`ν` of the parameters give them, for the program `P`. -/
def TypeDeclaration.runNestDesRelAt (sig : Signature) (ι : Interpretation)
    (decl : TypeDeclaration)
    {qs : List Quality} {ps : List Grade} (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (P : Program) (n : Nat) (mark : Name → Option RunNestLeaf) (ν : Nesting RunNestLeaf decl.scope)
    (T : CodataType decl.sorts decl.grades decl.levels decl.scope) : Term 0 [] → RunObsRel :=
  Math.Rel₃.ofGraph fun A S => ∃ (D : Name) (ls' : List (Level 0))
    (hI' : decl.AsMany qs ls' ps) (as' : InstanceArgs 0 [] decl.scope),
    A = .inst D qs ls' ps as' ∧
    RunNestDesRel sig ι P n (fun m _ => levelRel sig ι m) T.name mark @ν
      ((T.body hqp.inst).substLevels hI'.levelSubst) as'.toSubst S

theorem TypeDeclaration.runNestDesRelAt_eq (hd : sig.Distinct) {decl : TypeDeclaration}
    {qs : List Quality} {ps : List Grade} {hqp : Instance.AsMany decl.sorts decl.grades qs ps}
    {P : Program} {n : Nat} {mark : Name → Option RunNestLeaf} {ν : Nesting RunNestLeaf decl.scope}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {D : Name}
    {ls' : List (Level 0)} (hI' : decl.AsMany qs ls' ps) {as' : InstanceArgs 0 [] decl.scope}
    {S : RunObsRel}
    (h : RunNestDesRel sig ι P n (fun m _ => levelRel sig ι m) T.name mark @ν
      ((T.body hqp.inst).substLevels hI'.levelSubst) as'.toSubst S) :
    decl.runNestDesRelAt sig ι hqp P n mark @ν T (.inst D qs ls' ps as') = S :=
  Math.Rel₃.ofGraph_eq ⟨D, ls', hI', as', rfl, h⟩ fun _ ⟨_, _, _, _, hA, h'⟩ => by
    cases hA
    exact RunNestDesRel.unique hd (levelRel_isPer_lt hd _) (levelRel_run_unique_lt hd _) h' _ h

/-- The destructors of the codata type `T`, which the graph of run time reads at two nestings of the
arguments `ā₁'` and `ā₂'` of an instance, whatever the relations at the type itself that the graph
reads with the same relation, are read at two instances of `T` that the relation across the two
sides relates with the same relation, for two families of the recursive destructors that are the
same at two instances that it relates. -/
theorem TypeDeclaration.runNestDesRelAt_across (hd : sig.Distinct) {decl : TypeDeclaration}
    {D : Name} {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) {qs : List Quality} {ls : List (Level 0)}
    {ps : List Grade} (hI : decl.AsMany qs ls ps) (hs : (decl.sort hI.inst).quality = .type)
    {P : Program} {n : Nat} {as₁ as₂ as₁' as₂' : InstanceArgs 0 [] decl.scope}
    {νs₁ νs₂ : List (Nest RunNestLeaf)} (hνs₁ : Nest.All Term.LevelInvariant (.inst νs₁))
    (hνs₂ : Nest.All Term.LevelInvariant (.inst νs₂))
    (hfin : ∀ m₁ m₂ : Name → RunNestLeaf,
      (∀ bs₁ bs₂ : Args 0 [] decl.varyingParams,
        EqSubst sig ι ((decl.params hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
          ((as₁.uniform decl.varying).withVarying bs₁).toSubst
          ((as₂.uniform decl.varying).withVarying bs₂).toSubst →
        RunNestBlockReads sig ι P n (m₁ D) (m₂ D)
          (((decl.blockInstance hI.inst D (.identity decl.scope)).atLevels
            fun x => (hI.levelSubst x).closedValue).subst
            ((as₁'.uniform decl.varying).withVarying bs₁).toSubst)
          (((decl.blockInstance hI.inst D (.identity decl.scope)).atLevels
            fun x => (hI.levelSubst x).closedValue).subst
            ((as₂'.uniform decl.varying).withVarying bs₂).toSubst)) →
      ∀ bs₁ bs₂ : Args 0 [] decl.varyingParams,
        EqSubst sig ι ((decl.params hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
          ((as₁.uniform decl.varying).withVarying bs₁).toSubst
          ((as₂.uniform decl.varying).withVarying bs₂).toSubst →
        RunNestDesReads sig ι P n (Nest.marks decl.names m₁) (Nest.marks decl.names m₂)
          (Nesting.ofArgs νs₁) (Nesting.ofArgs νs₂)
          ((T.body hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
          ((as₁'.uniform decl.varying).withVarying bs₁).toSubst
          ((as₂'.uniform decl.varying).withVarying bs₂).toSubst)
    {α : Type} {leaf : Family (Term 0 []) α → Name → RunNestLeaf}
    (hinv : ∀ X D, Term.LevelInvariant (leaf X D))
    (hleaf : ∀ (X₁ X₂ : Family (Term 0 []) α) (D : Name) (B₁ B₂ : Term 0 []),
      (∀ B₁' B₂', Term.LevelEquiv B₁ B₁' → Term.LevelEquiv B₂ B₂' → ∀ a,
        X₁ D B₁' a ↔ X₂ D B₂' a) → leaf X₁ D B₁ = leaf X₂ D B₂)
    {X₁ X₂ : Family (Term 0 []) α}
    (hX : ∀ b c, decl.varyingRel sig ι hI as₁ as₁' as₂ as₂' D b c → ∀ a, X₁ D b a ↔ X₂ D c a)
    {B₁ B₂ : Term 0 []} (hB : decl.varyingRel sig ι hI as₁ as₁' as₂ as₂' D B₁ B₂) :
    (∀ (ls' : List (Level 0)) (hI' : decl.AsMany qs ls' ps) (as' : InstanceArgs 0 [] decl.scope),
      B₁ = .inst D qs ls' ps as' →
      RunNestDesRel sig ι P n (fun m _ => levelRel sig ι m) T.name
        (Nest.marks decl.names (leaf X₁)) (Nesting.ofArgs νs₁)
        ((T.body hI.inst).substLevels hI'.levelSubst) as'.toSubst
        (decl.runNestDesRelAt sig ι hI.toAsMany P n (Nest.marks decl.names (leaf X₁))
          (Nesting.ofArgs νs₁) T B₁)) ∧
    (∀ (ls' : List (Level 0)) (hI' : decl.AsMany qs ls' ps) (as' : InstanceArgs 0 [] decl.scope),
      B₂ = .inst D qs ls' ps as' →
      RunNestDesRel sig ι P n (fun m _ => levelRel sig ι m) T.name
        (Nest.marks decl.names (leaf X₂)) (Nesting.ofArgs νs₂)
        ((T.body hI.inst).substLevels hI'.levelSubst) as'.toSubst
        (decl.runNestDesRelAt sig ι hI.toAsMany P n (Nest.marks decl.names (leaf X₂))
          (Nesting.ofArgs νs₂) T B₂)) ∧
    decl.runNestDesRelAt sig ι hI.toAsMany P n (Nest.marks decl.names (leaf X₁))
        (Nesting.ofArgs νs₁) T B₁ =
      decl.runNestDesRelAt sig ι hI.toAsMany P n (Nest.marks decl.names (leaf X₂))
        (Nesting.ofArgs νs₂) T B₂ := by
  obtain ⟨bs₁, bs₂, hE, hb₁, hb₂⟩ := hB
  cases hνs₁ with | inst h₁ =>
  cases hνs₂ with | inst h₂ =>
  have hm : ∀ X D Y, Nest.marks decl.names (leaf X) D = some Y → Term.LevelInvariant Y :=
    fun X D Y h => by
      unfold Nest.marks at h
      split at h
      · cases h
        exact hinv X D
      · cases h
  have hD : D ∈ decl.names := h.2.2 ▸ TypeDeclaration.codata_name_mem_names h.2.1
  have hct : ∀ a' : InstanceArgs 0 [] decl.scope,
      (((decl.blockInstance hI.inst D (.identity decl.scope)).atLevels
        fun x => (hI.levelSubst x).closedValue).subst a'.toSubst).ComputesToType sig ι :=
    fun a' => by
      obtain ⟨_, hk⟩ := decl.blockInstance_atLevels_subst_isTypeOfSort h.1 hI a' hD
      rw [hs] at hk
      exact hk.computesToType hd
  obtain ⟨S, hS₁, hS₂⟩ := hfin (leaf X₁) (leaf X₂)
    (fun cs₁ cs₂ hcs => ⟨fun _ _ => by
      have e := hleaf X₁ X₂ D _ _ fun B₁' B₂' e₁ e₂ a => hX B₁' B₂' ⟨cs₁, cs₂, hcs, e₁, e₂⟩ a
      exact ⟨_, .direct, e ▸ .direct⟩, hct _, hct _⟩)
    bs₁ bs₂ hE (hm X₁) (hm X₂) (Nesting.ofArgs_rel₃ h₁) (Nesting.ofArgs_rel₃ h₂) T.name
    fun _ hdm => Signature.destructorCase_of_mem h.1 h.2.1 hdm
  have side : ∀ {a' : InstanceArgs 0 [] decl.scope} {bs : Args 0 [] decl.varyingParams}
      {νs : List (Nest RunNestLeaf)}
      (_ : Nest.ListRel₃ (fun a _ _ => Term.LevelInvariant a) νs νs νs)
      (X : Family (Term 0 []) α) {B : Term 0 []},
      Term.LevelEquiv (((decl.blockInstance hI.inst D (.identity decl.scope)).atLevels
        fun x => (hI.levelSubst x).closedValue).subst
          ((a'.uniform decl.varying).withVarying bs).toSubst) B →
      RunNestDesRel sig ι P n (fun m _ => levelRel sig ι m) T.name
        (Nest.marks decl.names (leaf X)) (Nesting.ofArgs νs)
        ((T.body hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
        ((a'.uniform decl.varying).withVarying bs).toSubst S →
      ∀ (ls' : List (Level 0)) (hI' : decl.AsMany qs ls' ps)
        (as' : InstanceArgs 0 [] decl.scope), B = .inst D qs ls' ps as' →
      RunNestDesRel sig ι P n (fun m _ => levelRel sig ι m) T.name
        (Nest.marks decl.names (leaf X)) (Nesting.ofArgs νs)
        ((T.body hI.inst).substLevels hI'.levelSubst) as'.toSubst S := by
    intro a' bs νs hνs X B hb hS ls' hI' as' e
    subst e
    obtain ⟨_, _, he, hls, hσ⟩ := decl.blockInstance_atLevels_subst_inv hI hb
    obtain ⟨-, -, -, e₁, -, he⟩ := Term.inst.inj he
    subst e₁
    cases he
    exact RunNestDesRel.levelEquiv hd (levelRel_levelInvariant_lt hd n) hS
      (Destructors.substLevels_levelEquiv (fun i => Level.equivalence.trans
        (Level.ofNat_closedValue _) (hls.getFin hI.levels hI'.levels i)) _) hσ
      (Nest.marks_rel₃ _ fun D _ _ hB => hinv X D _ _ hB)
      fun e x => Nest.All.rel₃
        (r := fun (x y _ : RunNestLeaf) => ∀ B B', Term.LevelEquiv B B' → x B = y B')
        (fun _ ha => ha) (Nesting.ofArgs_rel₃ hνs e x)
  have hF : ∀ {a' : InstanceArgs 0 [] decl.scope} {bs : Args 0 [] decl.varyingParams}
      {νs : List (Nest RunNestLeaf)}
      (_ : Nest.ListRel₃ (fun a _ _ => Term.LevelInvariant a) νs νs νs)
      (X : Family (Term 0 []) α) {B : Term 0 []},
      Term.LevelEquiv (((decl.blockInstance hI.inst D (.identity decl.scope)).atLevels
        fun x => (hI.levelSubst x).closedValue).subst
          ((a'.uniform decl.varying).withVarying bs).toSubst) B →
      RunNestDesRel sig ι P n (fun m _ => levelRel sig ι m) T.name
        (Nest.marks decl.names (leaf X)) (Nesting.ofArgs νs)
        ((T.body hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
        ((a'.uniform decl.varying).withVarying bs).toSubst S →
      decl.runNestDesRelAt sig ι hI.toAsMany P n (Nest.marks decl.names (leaf X))
        (Nesting.ofArgs νs) T B = S := by
    intro a' bs νs hνs X B hb hS
    obtain ⟨ls', as', rfl, hls, -⟩ := decl.blockInstance_atLevels_subst_inv hI hb
    have hI' := hI.levelEquiv hls
    exact TypeDeclaration.runNestDesRelAt_eq hd hI' (side hνs X hb hS ls' hI' as' rfl)
  refine ⟨fun ls' hI' as' e => ?_, fun ls' hI' as' e => ?_, ?_⟩
  · rw [hF h₁ X₁ hb₁ hS₁]
    exact side h₁ X₁ hb₁ hS₁ ls' hI' as' e
  · rw [hF h₂ X₂ hb₂ hS₂]
    exact side h₂ X₂ hb₂ hS₂ ls' hI' as' e
  · rw [hF h₁ X₁ hb₁ hS₁, hF h₂ X₂ hb₂ hS₂]

/-- The premises of the clauses of a codata type at a nesting on each side of a reading, for the
relation of each side between the instances of the type: the destructors are read at each instance
of its support, read the family on the support only, and have the same equality at two instances
that it relates. -/
theorem TypeDeclaration.runNestDesRelAt_sides (hd : sig.Distinct) {decl : TypeDeclaration}
    {D : Name} {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) {qs : List Quality} {ls : List (Level 0)}
    {ps : List Grade} (hI : decl.AsMany qs ls ps) (hs : (decl.sort hI.inst).quality = .type)
    {P : Program} {n : Nat} {as₁ as₂ as₁' as₂' : InstanceArgs 0 [] decl.scope}
    (hctx : ValidCtx₀ sig ι
      ((decl.params hI.inst).atLevels fun x => (hI.levelSubst x).closedValue))
    (hargs : EqSubst sig ι ((decl.params hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
      ((as₁.uniform decl.varying).withVarying (as₁'.varying decl.varying)).toSubst
      ((as₂.uniform decl.varying).withVarying (as₂'.varying decl.varying)).toSubst)
    {νs₁ νs₂ : List (Nest RunNestLeaf)} (hνs₁ : Nest.All Term.LevelInvariant (.inst νs₁))
    (hνs₂ : Nest.All Term.LevelInvariant (.inst νs₂))
    (hfin : ∀ m₁ m₂ : Name → RunNestLeaf,
      (∀ bs₁ bs₂ : Args 0 [] decl.varyingParams,
        EqSubst sig ι ((decl.params hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
          ((as₁.uniform decl.varying).withVarying bs₁).toSubst
          ((as₂.uniform decl.varying).withVarying bs₂).toSubst →
        RunNestBlockReads sig ι P n (m₁ D) (m₂ D)
          (((decl.blockInstance hI.inst D (.identity decl.scope)).atLevels
            fun x => (hI.levelSubst x).closedValue).subst
            ((as₁'.uniform decl.varying).withVarying bs₁).toSubst)
          (((decl.blockInstance hI.inst D (.identity decl.scope)).atLevels
            fun x => (hI.levelSubst x).closedValue).subst
            ((as₂'.uniform decl.varying).withVarying bs₂).toSubst)) →
      ∀ bs₁ bs₂ : Args 0 [] decl.varyingParams,
        EqSubst sig ι ((decl.params hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
          ((as₁.uniform decl.varying).withVarying bs₁).toSubst
          ((as₂.uniform decl.varying).withVarying bs₂).toSubst →
        RunNestDesReads sig ι P n (Nest.marks decl.names m₁) (Nest.marks decl.names m₂)
          (Nesting.ofArgs νs₁) (Nesting.ofArgs νs₂)
          ((T.body hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
          ((as₁'.uniform decl.varying).withVarying bs₁).toSubst
          ((as₂'.uniform decl.varying).withVarying bs₂).toSubst)
    {α : Type} {leaf : Family (Term 0 []) α → Name → RunNestLeaf}
    (hinv : ∀ X D, Term.LevelInvariant (leaf X D))
    (hleaf : ∀ (X₁ X₂ : Family (Term 0 []) α) (D : Name) (B₁ B₂ : Term 0 []),
      (∀ B₁' B₂', Term.LevelEquiv B₁ B₁' → Term.LevelEquiv B₂ B₂' → ∀ a,
        X₁ D B₁' a ↔ X₂ D B₂' a) → leaf X₁ D B₁ = leaf X₂ D B₂) :
    (∀ X : Family (Term 0 []) α,
      X.Respects ((decl.varyingRel sig ι hI as₁ as₁' as₁ as₁').only D) →
      ∀ T' ∈ decl.codataTypes, ∀ (ls' : List (Level 0))
        (hI' : decl.AsMany qs ls' ps) (as' : InstanceArgs 0 [] decl.scope),
      (decl.varyingRel sig ι hI as₁ as₁' as₁ as₁').only D T'.name (.inst T'.name qs ls' ps as')
        (.inst T'.name qs ls' ps as') →
      RunNestDesRel sig ι P n (fun m _ => levelRel sig ι m) T'.name
        (Nest.marks decl.names (leaf X)) (Nesting.ofArgs νs₁)
        ((T'.body hI.inst).substLevels hI'.levelSubst) as'.toSubst
        (decl.runNestDesRelAt sig ι hI.toAsMany P n (Nest.marks decl.names (leaf X))
          (Nesting.ofArgs νs₁) T' (.inst T'.name qs ls' ps as'))) ∧
    (∀ X : Family (Term 0 []) α, X.Respects ((decl.varyingRel sig ι hI as₁ as₁' as₁ as₁').only D) →
      ∀ T' ∈ decl.codataTypes, ∀ A,
      ((decl.varyingRel sig ι hI as₁ as₁' as₁ as₁').only D) T'.name A A →
      ∀ H o a,
        decl.runNestDesRelAt sig ι hI.toAsMany P n (Nest.marks decl.names (leaf X))
            (Nesting.ofArgs νs₁) T' A H o a ↔
          decl.runNestDesRelAt sig ι hI.toAsMany P n
            (Nest.marks decl.names
              (leaf (X.restrict ((decl.varyingRel sig ι hI as₁ as₁' as₁ as₁').only D))))
            (Nesting.ofArgs νs₁) T' A H o a) ∧
    (∀ X : Family (Term 0 []) α, X.Respects ((decl.varyingRel sig ι hI as₁ as₁' as₁ as₁').only D) →
      ∀ T' ∈ decl.codataTypes, ∀ A A',
      ((decl.varyingRel sig ι hI as₁ as₁' as₁ as₁').only D) T'.name A A' →
      ∀ H o a,
        decl.runNestDesRelAt sig ι hI.toAsMany P n (Nest.marks decl.names (leaf X))
            (Nesting.ofArgs νs₁) T' A H o a ↔
          decl.runNestDesRelAt sig ι hI.toAsMany P n (Nest.marks decl.names (leaf X))
            (Nesting.ofArgs νs₁) T' A' H o a) ∧
    (∀ X : Family (Term 0 []) α,
      X.Respects ((decl.varyingRel sig ι hI as₂ as₂' as₂ as₂').only D) →
      ∀ T' ∈ decl.codataTypes, ∀ (ls' : List (Level 0))
        (hI' : decl.AsMany qs ls' ps) (as' : InstanceArgs 0 [] decl.scope),
      (decl.varyingRel sig ι hI as₂ as₂' as₂ as₂').only D T'.name (.inst T'.name qs ls' ps as')
        (.inst T'.name qs ls' ps as') →
      RunNestDesRel sig ι P n (fun m _ => levelRel sig ι m) T'.name
        (Nest.marks decl.names (leaf X)) (Nesting.ofArgs νs₂)
        ((T'.body hI.inst).substLevels hI'.levelSubst) as'.toSubst
        (decl.runNestDesRelAt sig ι hI.toAsMany P n (Nest.marks decl.names (leaf X))
          (Nesting.ofArgs νs₂) T' (.inst T'.name qs ls' ps as'))) ∧
    (∀ X : Family (Term 0 []) α, X.Respects ((decl.varyingRel sig ι hI as₂ as₂' as₂ as₂').only D) →
      ∀ T' ∈ decl.codataTypes, ∀ A,
      ((decl.varyingRel sig ι hI as₂ as₂' as₂ as₂').only D) T'.name A A →
      ∀ H o a,
        decl.runNestDesRelAt sig ι hI.toAsMany P n (Nest.marks decl.names (leaf X))
            (Nesting.ofArgs νs₂) T' A H o a ↔
          decl.runNestDesRelAt sig ι hI.toAsMany P n
            (Nest.marks decl.names
              (leaf (X.restrict ((decl.varyingRel sig ι hI as₂ as₂' as₂ as₂').only D))))
            (Nesting.ofArgs νs₂) T' A H o a) ∧
    (∀ X : Family (Term 0 []) α, X.Respects ((decl.varyingRel sig ι hI as₂ as₂' as₂ as₂').only D) →
      ∀ T' ∈ decl.codataTypes, ∀ A A',
      ((decl.varyingRel sig ι hI as₂ as₂' as₂ as₂').only D) T'.name A A' →
      ∀ H o a,
        decl.runNestDesRelAt sig ι hI.toAsMany P n (Nest.marks decl.names (leaf X))
            (Nesting.ofArgs νs₂) T' A H o a ↔
          decl.runNestDesRelAt sig ι hI.toAsMany P n (Nest.marks decl.names (leaf X))
            (Nesting.ofArgs νs₂) T' A' H o a) := by
  have hM := (decl.varyingRel_matches hctx as₁ as₁' as₂ as₂').only D
  have hP₁ := IndexRel.only_isPer (decl.varyingRel_indexData hctx as₁ as₁').isPer D
  have hP₂ := IndexRel.only_isPer (decl.varyingRel_indexData hctx as₂ as₂').isPer D
  have hu₁ := (EqSubst.split_varying decl.varying _ hargs).1
  have hu₂ := (EqSubst.split_varying decl.varying _ (hargs.symm hctx)).1
  simp only [InstanceArgs.uniform_withVarying] at hu₁ hu₂
  have uniq : ∀ {T'}, T' ∈ decl.codataTypes → T'.name = D → T' = T :=
    fun hT' hD => eq_of_heq (hd.hasCodataType_unique ⟨h.1, hT', hD⟩ h).2
  have pair := fun {X₁ X₂ : Family (Term 0 []) α} hX {B₁ B₂} hB =>
    TypeDeclaration.runNestDesRelAt_across hd h hI hs hνs₁ hνs₂ hfin hinv hleaf
      (X₁ := X₁) (X₂ := X₂) hX (B₁ := B₁) (B₂ := B₂) hB
  -- The family across the relation on the other side, from each side.
  have to₂ : ∀ X : Family (Term 0 []) α,
      X.Respects ((decl.varyingRel sig ι hI as₁ as₁' as₁ as₁').only D) →
      ∀ b c, decl.varyingRel sig ι hI as₁ as₁' as₂ as₂' D b c → ∀ a,
        X D b a ↔ X.across ((decl.varyingRel sig ι hI as₁ as₁' as₂ as₂').only D) D c a :=
    fun X hX _ _ h a => hX.across_iff hM ⟨rfl, h⟩ a
  have to₁ : ∀ X : Family (Term 0 []) α,
      X.Respects ((decl.varyingRel sig ι hI as₂ as₂' as₂ as₂').only D) →
      ∀ b c, decl.varyingRel sig ι hI as₁ as₁' as₂ as₂' D b c → ∀ a,
        X.across (fun D' c b => (decl.varyingRel sig ι hI as₁ as₁' as₂ as₂').only D D' b c) D b a ↔
          X D c a :=
    fun X hX _ _ h a => (hX.across_iff hM.symm ⟨rfl, h⟩ a).symm
  have ex₁ : ∀ {B}, decl.varyingRel sig ι hI as₁ as₁' as₁ as₁' D B B →
      ∃ C, decl.varyingRel sig ι hI as₁ as₁' as₂ as₂' D B C :=
    fun h => decl.varyingRel_exists hctx hu₁ h
  have ex₂ : ∀ {C}, decl.varyingRel sig ι hI as₂ as₂' as₂ as₂' D C C →
      ∃ B, decl.varyingRel sig ι hI as₁ as₁' as₂ as₂' D B C :=
    fun h => let ⟨B, hB⟩ := decl.varyingRel_exists hctx hu₂ h; ⟨B, hB.swap hctx⟩
  refine ⟨fun X hX T' hT' ls' hI' as' hA => ?_, fun X hX T' hT' A hA H o a => ?_,
    fun X hX T' hT' A A' hA H o a => ?_, fun X hX T' hT' ls' hI' as' hA => ?_,
    fun X hX T' hT' A hA H o a => ?_, fun X hX T' hT' A A' hA H o a => ?_⟩
  · obtain ⟨hD, hA⟩ := hA
    obtain rfl := uniq hT' hD
    subst hD
    obtain ⟨C, hC⟩ := ex₁ hA
    exact (pair (to₂ X hX) hC).1 ls' hI' as' rfl
  · obtain ⟨hD, hA⟩ := hA
    obtain rfl := uniq hT' hD
    subst hD
    obtain ⟨C, hC⟩ := ex₁ hA
    rw [(pair (to₂ X hX) hC).2.2, (pair (to₂ _ (hX.restrict hP₁)) hC).2.2,
      Family.across_restrict hM]
  · obtain ⟨hD, hA⟩ := hA
    obtain rfl := uniq hT' hD
    subst hD
    obtain ⟨C, hC⟩ := ex₁ ((hP₁ _).left ⟨rfl, hA⟩).2
    have hC' := ((hM _ _ _ ⟨rfl, hC⟩ A' C).2.2 ⟨rfl, hA⟩ ((hM _ _ _ ⟨rfl, hC⟩ A C).2.1
      ⟨rfl, hC⟩)).2
    rw [(pair (to₂ X hX) hC).2.2, (pair (to₂ X hX) hC').2.2]
  · obtain ⟨hD, hA⟩ := hA
    obtain rfl := uniq hT' hD
    subst hD
    obtain ⟨B, hB⟩ := ex₂ hA
    exact (pair (to₁ X hX) hB).2.1 ls' hI' as' rfl
  · obtain ⟨hD, hA⟩ := hA
    obtain rfl := uniq hT' hD
    subst hD
    obtain ⟨B, hB⟩ := ex₂ hA
    rw [← (pair (to₁ X hX) hB).2.2, ← (pair (to₁ _ (hX.restrict hP₂)) hB).2.2,
      Family.across_restrict hM.symm]
  · obtain ⟨hD, hA⟩ := hA
    obtain rfl := uniq hT' hD
    subst hD
    obtain ⟨B, hB⟩ := ex₂ ((hP₂ _).left ⟨rfl, hA⟩).2
    have hB' := ((hM _ _ _ ⟨rfl, hB⟩ B A').2.2 ((hM _ _ _ ⟨rfl, hB⟩ B A).1 ⟨rfl, hB⟩)
      ⟨rfl, hA⟩).2
    rw [← (pair (to₁ X hX) hB).2.2, ← (pair (to₁ X hX) hB').2.2]

/-! ## Reading of Run Time

A type that is strictly positive in variables is read by the graph at any closed types given for
these variables, when the graph reads them at their nestings.
The relation of run time of its terms is then the same at two substitutions, as the meaning of a
nested field of a block asks, for each program and whatever the relations given at its positions.
-/

/-- A relation of run time of a telescope `x : A ▶ p, Θ` relates terms at which the types of the
entries that run time uses compute only to types of sorts of the quality `type`, when `A` does so if
run time uses `p` and a relation of run time of the rest does so at each term of `A`, or at each
term when `A` has a position. -/
theorem RunTelRel.usedTypes_of_rest (hd : sig.Distinct) {n : Nat} {rs : Nat → Nest RunNestLeaf}
    {q : Grade} {p : Parameter} {ps : List Parameter} {A : Term 0 []}
    {Θ : Telescope 0 [.var] ps} {S : RunFieldsRel}
    (h : RunTelRel sig ι P n (fun m _ => levelRel sig ι m) rs (.cons q p A Θ) S)
    (hA : p.usage ∉ Mode.oneOne.erased → A.ComputesToType sig ι)
    (hΘ : ∀ a, (rs 0 = .plain → ValidEqTerm₀ sig ι a a A) → ∃ S',
      RunTelRel sig ι P n (fun m _ => levelRel sig ι m) (fun i => rs (i + 1))
        (Θ.subst₀ (Subst₀.single a)) S' ∧
      ∀ H ts bs, S' H ts bs → (Θ.subst₀ (Subst₀.single a)).UsedTypes sig ι ts) :
    ∀ H ts bs, S H ts bs → (Telescope.cons q p A Θ).UsedTypes sig ι ts :=
  RunTelRel.usedTypes_cons hd h hA fun a ha _ hG H ts bs hG' =>
    have ⟨_, hS', hU⟩ := hΘ a ha
    hU H ts bs ((RunTelRel.congr hd (levelRel_isPer_lt hd n) (levelRel_run_unique_lt hd _) hG _ _
      hS' (fun _ => Nest.rel₃_refl (fun _ _ _ _ _ => .rfl) _) H ts bs).1 hG')

/-- The reading of the graph of the nestings of run time at the level `n`, for the program `𝒫`. -/
def runNestReading (sig : Signature) (ι : Interpretation) (hd : sig.Distinct) (𝒫 : Program)
    (n : Nat) : Reading sig ι RunNestLeaf Unit where
  rd _ _ := RunNestReads sig ι 𝒫 n
  dr _ := @RunNestDesReads sig ι 𝒫 n
  ok := RunNestReadsOk n
  plain := fun hn hκ h _ _ => by
    obtain ⟨w₁, w₂, R, hc₁, hc₂, hR₁, hR₂⟩ :=
      h.runFieldRel 𝒫 (Nat.le_trans (hκ.2 Fin.elim0) hn)
    exact ⟨R, .plain hc₁ hR₁, .plain hc₂ hR₂⟩
  nil := fun _ _ _ _ _ _ => ⟨fun _ _ _ => True, .nil, .nil⟩
  plain_head := RunNestDesReads.of_plain_head hd
  nested_head := RunNestDesReads.of_nested_head hd
  blk _ := RunNestBlockReads sig ι 𝒫 n
  recursive_head := RunNestDesReads.of_recursive_head hd
  inst := by
    intro _ _ decl D T qs ls ps as₁ as₂ as₁' as₂' νs₁ νs₂ hT hI _ _ hcl hadm hctx hargs hr
    obtain ⟨RE, hrE, -⟩ := hr .plain .plain
    cases hrE with
    | plain hc hR =>
      cases Computesι.det hd (Whnf.inst D qs _ ps _).computes hc
      have hn := RunFieldRel.codata_inv hd hT hI hR
      refine ⟨(), Nat.le_trans (Nat.le_of_eq (decl.sort_atLevels_closedValue hI)) hn,
        fun hfin hν₁ hν₂ => ?_⟩
      cases hκ : (decl.sort hI.inst).quality with
      | prop =>
        exact ⟨_, .codataProp hT hI rfl hadm hκ hn, .codataProp hT hI rfl hadm hκ hn⟩
      | type =>
        have hM := (decl.varyingRel_matches hctx as₁ as₁' as₂ as₂').only D
        have hE₁ := (decl.varyingRel_indexData hctx as₁ as₁').only D
        have hE₂ := (decl.varyingRel_indexData hctx as₂ as₂').only D
        have hinst : ∀ a : InstanceArgs 0 [] decl.scope, Term.LevelEquiv
            (((decl.blockInstance hI.inst D (.identity decl.scope)).atLevels
              fun x => (hI.levelSubst x).closedValue).subst
              ((a.uniform decl.varying).withVarying (a.varying decl.varying)).toSubst)
            (.inst D qs ls ps a) := fun a => by
          rw [InstanceArgs.withVarying_split]
          exact decl.blockInstance_atLevels_subst hI a D
        have hRA : (decl.varyingRel sig ι hI as₁ as₁' as₂ as₂').only D D (.inst D qs ls ps as₁')
            (.inst D qs ls ps as₂') := ⟨rfl, _, _, hargs, hinst as₁', hinst as₂'⟩
        have hA₁ := (hM _ _ _ hRA _ (.inst D qs ls ps as₂')).1 hRA
        have hA₂ := (hM _ _ _ hRA (.inst D qs ls ps as₁') _).2.1 hRA
        have hinv : ∀ (X : RunBlockFamily) D, Term.LevelInvariant (X.leaf sig ι D) :=
          fun X D _ _ h => RunBlockFamily.leaf_levelEquiv (sig := sig) (ι := ι) X D h
        have hleaf : ∀ (X₁ X₂ : RunBlockFamily) (D : Name) (B₁ B₂ : Term 0 []),
            (∀ B₁' B₂', Term.LevelEquiv B₁ B₁' → Term.LevelEquiv B₂ B₂' → ∀ a,
              X₁ D B₁' a ↔ X₂ D B₂' a) → X₁.leaf sig ι D B₁ = X₂.leaf sig ι D B₂ :=
          fun X₁ X₂ D B₁ B₂ h => funext fun H => funext fun t => funext fun a => propext
            ⟨fun hx B₂' e₂ => (RunRel.computed_congr
                (fun H v a => h B₁ B₂' (Term.LevelEquiv.refl _) e₂ (H, v, a)) H t a).1
              (hx B₁ (Term.LevelEquiv.refl _)),
            fun hx B₁' e₁ => (RunRel.computed_congr
                (fun H v a => h B₁' B₂ e₁ (Term.LevelEquiv.refl _) (H, v, a)) H t a).2
              (hx B₂ (Term.LevelEquiv.refl _))⟩
        obtain ⟨hS₁, hr₁, hb₁, hS₂, hr₂, hb₂⟩ :=
          TypeDeclaration.runNestDesRelAt_sides hd hT hI hκ hctx hargs hν₁ hν₂ hfin hinv hleaf
        have hmono : ∀ {as₀ as₀' : InstanceArgs 0 [] decl.scope} {νs : List (Nest RunNestLeaf)},
            (∀ X : RunBlockFamily,
              X.Respects ((decl.varyingRel sig ι hI as₀ as₀' as₀ as₀').only D) →
              ∀ T' ∈ decl.codataTypes, ∀ (ls' : List (Level 0))
                (hI' : decl.AsMany qs ls' ps) (as' : InstanceArgs 0 [] decl.scope),
              (decl.varyingRel sig ι hI as₀ as₀' as₀ as₀').only D T'.name
                (.inst T'.name qs ls' ps as') (.inst T'.name qs ls' ps as') →
              RunNestDesRel sig ι 𝒫 n (fun m _ => levelRel sig ι m) T'.name
                (Nest.marks decl.names (X.leaf sig ι)) (Nesting.ofArgs νs)
                ((T'.body hI.inst).substLevels hI'.levelSubst) as'.toSubst
                (decl.runNestDesRelAt sig ι hI.toAsMany 𝒫 n (Nest.marks decl.names (X.leaf sig ι))
                  (Nesting.ofArgs νs) T' (.inst T'.name qs ls' ps as'))) →
            (∀ X : RunBlockFamily,
              X.Respects ((decl.varyingRel sig ι hI as₀ as₀' as₀ as₀').only D) →
              ∀ T' ∈ decl.codataTypes,
              ∀ A, (decl.varyingRel sig ι hI as₀ as₀' as₀ as₀').only D T'.name A A → ∀ H o a,
                decl.runNestDesRelAt sig ι hI.toAsMany 𝒫 n (Nest.marks decl.names (X.leaf sig ι))
                    (Nesting.ofArgs νs) T' A H o a ↔
                  decl.runNestDesRelAt sig ι hI.toAsMany 𝒫 n
                    (Nest.marks decl.names (RunBlockFamily.leaf sig ι
                      (X.restrict ((decl.varyingRel sig ι hI as₀ as₀' as₀ as₀').only D))))
                    (Nesting.ofArgs νs) T' A H o a) →
            Family.Mono ((decl.varyingRel sig ι hI as₀ as₀' as₀ as₀').only D)
              (CodataType.runBlockStep decl.codataTypes fun X =>
                decl.runNestDesRelAt sig ι hI.toAsMany 𝒫 n (Nest.marks decl.names (X.leaf sig ι))
                  (Nesting.ofArgs νs)) := by
          intro as₀ as₀' _ hS hr X Y hX hY hXY _ A hA ⟨H, _, _⟩ ⟨T', hT', hD, h⟩
          subst hD
          have hE := (decl.varyingRel_indexData (sig := sig) (ι := ι) hctx as₀ as₀').only D
          refine ⟨T', hT', rfl, runCorecRel_mono (fun o a h' => ?_) h⟩
          obtain ⟨ls', hI', as', rfl⟩ := hE.inst hI hA
          exact (hr Y hY T' hT' _ hA H o a).2 (RunNestDesRel.mono hd
            (levelRel_run_mono_lt hd _) (K := Eq) (fun h => h ▸ List.prefix_refl _)
            (fun _ => rfl) (hS _ (hX.restrict hE.isPer) T' hT' ls' hI' as' hA) _ _ _
            (hS _ (hY.restrict hE.isPer) T' hT' ls' hI' as' hA)
            (Nest.marks_rel₃ _ fun D' B H H' hH t a h => by
              subst hH
              exact fun C hC => RunRel.computed_mono
                (fun _ _ ⟨hCC, hx⟩ => ⟨hCC, hXY D' C hCC _ hx⟩) (h C hC))
            (fun _ x => Nest.rel₃_refl (fun _ _ _ _ e _ _ h => e ▸ h) _)
            H H rfl o a ((hr X hX T' hT' _ hA H o a).1 h'))
        have hm₁ := hmono hS₁ hr₁
        have hm₂ := hmono hS₂ hr₂
        have heq := fun x => Family.gfp_iff_of_matches hE₁.isPer hE₂.isPer hM hm₁ hm₂
          (fun X₁ X₂ _ _ hX D' b c hbc x => CodataType.runBlockStep_congr
            (fun T' hT' e H o a => by
              obtain ⟨rfl, hbc⟩ := hbc
              cases eq_of_heq (hd.hasCodataType_unique ⟨hT.1, hT', e⟩ hT).2
              rw [(TypeDeclaration.runNestDesRelAt_across hd hT hI hκ hν₁ hν₂ hfin hinv
                hleaf (fun b c h a => hX _ b c ⟨rfl, h⟩ a) hbc).2.2]) x)
          hRA x
        refine ⟨_, .codata hT hI rfl hadm hκ hn _ hE₁ hA₁ _ hS₁ hr₁ hb₁ hm₁
          (fun h => (hcl h).2.1), ?_⟩
        have h₂ := RunNestRel.codata (P := 𝒫) (n := n) (below := fun m _ => levelRel sig ι m)
          (νs := νs₂) hT hI rfl hadm hκ hn _ hE₂ hA₂ _ hS₂ hr₂ hb₂ hm₂
          (fun h => (hcl h).2.2)
        rwa [show CodataType.runBlockRel decl.codataTypes _ _ D (.inst D qs ls ps as₂') =
            CodataType.runBlockRel decl.codataTypes _ _ D (.inst D qs ls ps as₁') from
          funext fun H => funext fun v => funext fun a => propext (heq (H, v, a)).symm] at h₂
  tr _ := RunNestTelReads sig ι 𝒫 n
  tr_nil := fun _ _ _ _ => ⟨RunFieldsRel.nil, .nil, .nil, fun _ _ _ _ => ⟨trivial, trivial⟩⟩
  plain_field := by
    intro _ κ κ₁ hn m₁ m₂ Γ ps q p A Θ ν₁ ν₂ θ₁ θ₂ h₁ h₂ hκ hA hu hΘ hm₁ hm₂ hι₁ hι₂
    have hκn := Nat.le_trans (hκ.2 Fin.elim0) hn
    obtain ⟨w₁, w₂, F, hc₁, hc₂, hF₁, hF₂, hFv⟩ := hA.fieldRel (s := .type) nofun hκn
    obtain ⟨w₁', w₂', R, hc₁', hc₂', hR₁, hR₂⟩ := hA.runFieldRel 𝒫 hκn
    cases Computesι.det hd hc₁ hc₁'
    cases Computesι.det hd hc₂ hc₂'
    have hrest := fun a₁ a₂ (ha : ValidEqTerm₀ sig ι a₁ a₂ (A.subst θ₁)) =>
      hΘ a₁ a₂ ha hm₁ hm₂ (Nesting.lift_rel₃ hι₁) (Nesting.lift_rel₃ hι₂)
    refine (RunTelRel.plain_both hd 𝒫 h₁ h₂ hc₁ hc₂ hF₁ hF₂ hR₁ hR₂ fun a₁ a₂ ha => by
        rw [Telescope.subst_lift_single_snoc, Telescope.subst_lift_single_snoc]
        obtain ⟨S, h₁', h₂', -⟩ := hrest a₁ a₂ (hFv a₁ a₂ ha)
        exact ⟨S, h₁', h₂'⟩).imp fun S ⟨hS₁, hS₂⟩ => ⟨hS₁, hS₂, fun H ts bs h =>
      ⟨RunTelRel.usedTypes_of_rest hd hS₁ (fun hp => (hu hp).1) (fun a ha => ?_) H ts bs h,
        RunTelRel.usedTypes_of_rest hd hS₂ (fun hp => (hu hp).2) (fun a ha => ?_) H ts bs h⟩⟩
    · rw [Telescope.subst_lift_single_snoc]
      obtain ⟨S', h₁', -, hU⟩ := hrest a a (ha h₁)
      exact ⟨S', h₁', fun H ts bs h => (hU H ts bs h).1⟩
    · rw [Telescope.subst_lift_single_snoc]
      obtain ⟨S', -, h₂', hU⟩ := hrest a a (ValidEqTerm₀.conv (ha h₂) hA.sortType.symm)
      exact ⟨S', h₂', fun H ts bs h => (hU H ts bs h).2⟩
  nested_field := by
    intro _ m₁ m₂ Γ ps q p A Θ ν₁ ν₂ θ₁ θ₂ _ _ hn₁ hn₂ hA hc hΘ hm₁ hm₂ hι₁ hι₂
    have hrest := fun a₁ a₂ =>
      hΘ a₁ a₂ hm₁ hm₂ (Nesting.lift_rel₃ hι₁) (Nesting.lift_rel₃ hι₂)
    refine (RunTelRel.nested_both hd 𝒫 hn₁ hn₂
      (hA (Term.nest_all hm₁ hι₁ A) (Term.nest_all hm₂ hι₂ A)) (fun a₁ a₂ => by
        rw [Telescope.subst_lift_single_snoc, Telescope.subst_lift_single_snoc]
        obtain ⟨S, h₁', h₂', -⟩ := hrest a₁ a₂
        exact ⟨S, h₁', h₂'⟩)
      (fun _ hu => (hc hu).1) fun _ hu => (hc hu).2).imp fun S ⟨hS₁, hS₂⟩ =>
      ⟨hS₁, hS₂, fun H ts bs h =>
        ⟨RunTelRel.usedTypes_of_rest hd hS₁ (fun hp => (hc hp).1) (fun a _ => ?_) H ts bs h,
          RunTelRel.usedTypes_of_rest hd hS₂ (fun hp => (hc hp).2) (fun a _ => ?_) H ts bs h⟩⟩
    · rw [Telescope.subst_lift_single_snoc]
      obtain ⟨S', h₁', -, hU⟩ := hrest a a
      exact ⟨S', h₁', fun H ts bs h => (hU H ts bs h).1⟩
    · rw [Telescope.subst_lift_single_snoc]
      obtain ⟨S', -, h₂', hU⟩ := hrest a a
      exact ⟨S', h₂', fun H ts bs h => (hU H ts bs h).2⟩
  recursive_field := by
    intro _ m₁ m₂ Γ ps q p D qs ls ps' Δ as Θ ν₁ ν₂ θ₁ θ₂ y₁ y₂ h₁ h₂ ⟨hB, hc₁, hc₂⟩ hΘ hm₁ hm₂
      hι₁ hι₂
    have e₁ : (Term.inst D qs ls ps' as).nest m₁ @ν₁ = .direct y₁ := by rw [Term.nest, h₁]
    have e₂ : (Term.inst D qs ls ps' as).nest m₂ @ν₂ = .direct y₂ := by rw [Term.nest, h₂]
    have hrest := fun a₁ a₂ =>
      hΘ a₁ a₂ hm₁ hm₂ (Nesting.lift_rel₃ hι₁) (Nesting.lift_rel₃ hι₂)
    refine (RunTelRel.nested_both hd 𝒫
      (by show (Term.inst D qs ls ps' as).nest m₁ @ν₁ ≠ .plain; rw [e₁]; nofun)
      (by show (Term.inst D qs ls ps' as).nest m₂ @ν₂ ≠ .plain; rw [e₂]; nofun)
      (by
        show ∃ R, RunNestRel _ _ _ _ _ ((Term.inst D qs ls ps' as).nest m₁ @ν₁) _ R ∧
          RunNestRel _ _ _ _ _ ((Term.inst D qs ls ps' as).nest m₂ @ν₂) _ R
        rw [e₁, e₂]
        exact hB (.direct (hm₁ D y₁ h₁)) (.direct (hm₂ D y₂ h₂)))
      (fun a₁ a₂ => by
        rw [Telescope.subst_lift_single_snoc, Telescope.subst_lift_single_snoc]
        obtain ⟨S, h₁', h₂', -⟩ := hrest a₁ a₂
        exact ⟨S, h₁', h₂'⟩)
      (fun ⟨_, h⟩ => nomatch e₁.symm.trans h) fun ⟨_, h⟩ => nomatch e₂.symm.trans h).imp
      fun S ⟨hS₁, hS₂⟩ => ⟨hS₁, hS₂, fun H ts bs h =>
        ⟨RunTelRel.usedTypes_of_rest hd hS₁ (fun _ => hc₁) (fun a _ => ?_) H ts bs h,
          RunTelRel.usedTypes_of_rest hd hS₂ (fun _ => hc₂) (fun a _ => ?_) H ts bs h⟩⟩
    · rw [Telescope.subst_lift_single_snoc]
      obtain ⟨S', h₁', -, hU⟩ := hrest a a
      exact ⟨S', h₁', fun H ts bs h => (hU H ts bs h).1⟩
    · rw [Telescope.subst_lift_single_snoc]
      obtain ⟨S', -, h₂', hU⟩ := hrest a a
      exact ⟨S', h₂', fun H ts bs h => (hU H ts bs h).2⟩
  instData := by
    intro _ decl D T qs ls ps as₁ as₂ as₁' as₂' νs₁ νs₂ hT hI hadm hctx hargs hr
    obtain ⟨RE, hrE, -⟩ := hr .plain .plain
    cases hrE with
    | plain hc hR =>
      cases Computesι.det hd (Whnf.inst D qs _ ps _).computes hc
      have hn := RunFieldRel.data_inv hd hT hI hR
      refine ⟨(), Nat.le_trans (Nat.le_of_eq (decl.sort_atLevels_closedValue hI)) hn,
        fun hfin hν₁ hν₂ => ?_⟩
      cases hκ : (decl.sort hI.inst).quality with
      | prop =>
        exact ⟨_, .dataProp hT hI rfl hadm hκ hn, .dataProp hT hI rfl hadm hκ hn⟩
      | type =>
        have hM := decl.varyingRel_matches hctx as₁ as₁' as₂ as₂'
        have hE₁ := decl.varyingRel_indexData hctx as₁ as₁'
        have hE₂ := decl.varyingRel_indexData hctx as₂ as₂'
        have hinst : ∀ a : InstanceArgs 0 [] decl.scope, Term.LevelEquiv
            (((decl.blockInstance hI.inst D (.identity decl.scope)).atLevels
              fun x => (hI.levelSubst x).closedValue).subst
              ((a.uniform decl.varying).withVarying (a.varying decl.varying)).toSubst)
            (.inst D qs ls ps a) := fun a => by
          rw [InstanceArgs.withVarying_split]
          exact decl.blockInstance_atLevels_subst hI a D
        have hRA : decl.varyingRel sig ι hI as₁ as₁' as₂ as₂' D (.inst D qs ls ps as₁')
            (.inst D qs ls ps as₂') := ⟨_, _, hargs, hinst as₁', hinst as₂'⟩
        have hA₁ := (hM _ _ _ hRA _ (.inst D qs ls ps as₂')).1 hRA
        have hA₂ := (hM _ _ _ hRA (.inst D qs ls ps as₁') _).2.1 hRA
        have hinv : ∀ (X : RunBlockFamily) D, Term.LevelInvariant (X.leaf sig ι D) :=
          fun X D _ _ h => RunBlockFamily.leaf_levelEquiv (sig := sig) (ι := ι) X D h
        have hleaf : ∀ (X₁ X₂ : RunBlockFamily) (D : Name) (B₁ B₂ : Term 0 []),
            (∀ B₁' B₂', Term.LevelEquiv B₁ B₁' → Term.LevelEquiv B₂ B₂' → ∀ a,
              X₁ D B₁' a ↔ X₂ D B₂' a) → X₁.leaf sig ι D B₁ = X₂.leaf sig ι D B₂ :=
          fun X₁ X₂ D B₁ B₂ h => funext fun H => funext fun t => funext fun a => propext
            ⟨fun hx B₂' e₂ => (RunRel.computed_congr
                (fun H v a => h B₁ B₂' (Term.LevelEquiv.refl _) e₂ (H, v, a)) H t a).1
              (hx B₁ (Term.LevelEquiv.refl _)),
            fun hx B₁' e₁ => (RunRel.computed_congr
                (fun H v a => h B₁' B₂ e₁ (Term.LevelEquiv.refl _) (H, v, a)) H t a).2
              (hx B₂ (Term.LevelEquiv.refl _))⟩
        obtain ⟨hS₁, hr₁, hb₁, hq₁, hS₂, hr₂, hb₂, hq₂⟩ :=
          TypeDeclaration.runNestFieldsRelAt_sides hd hT.1 hI hκ hctx hargs hν₁ hν₂ hfin hinv
            hleaf
        have hmono : ∀ {as₀ as₀' : InstanceArgs 0 [] decl.scope} {νs : List (Nest RunNestLeaf)},
            (∀ X : RunBlockFamily,
              X.Respects (decl.varyingRel sig ι hI as₀ as₀' as₀ as₀') →
              ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors, ∀ (ls' : List (Level 0))
                (hI' : decl.AsMany qs ls' ps) (as' : InstanceArgs 0 [] decl.scope),
              decl.varyingRel sig ι hI as₀ as₀' as₀ as₀' T'.name (.inst T'.name qs ls' ps as')
                (.inst T'.name qs ls' ps as') →
              RunTelRel sig ι 𝒫 n (fun m _ => levelRel sig ι m)
                ((c.fields hI.inst).nestInAt (Nest.marks decl.names (X.leaf sig ι))
                  (Nesting.ofArgs νs))
                (c.fieldsAt hI.inst hI'.levelSubst as')
                (decl.runNestFieldsRelAt sig ι hI.toAsMany 𝒫 n
                  (Nest.marks decl.names (X.leaf sig ι))
                  (Nesting.ofArgs νs) c (.inst T'.name qs ls' ps as'))) →
            (∀ X : RunBlockFamily,
              X.Respects (decl.varyingRel sig ι hI as₀ as₀' as₀ as₀') →
              ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors,
              ∀ A, decl.varyingRel sig ι hI as₀ as₀' as₀ as₀' T'.name A A → ∀ H ts as,
                decl.runNestFieldsRelAt sig ι hI.toAsMany 𝒫 n (Nest.marks decl.names (X.leaf sig ι))
                    (Nesting.ofArgs νs) c A H ts as ↔
                  decl.runNestFieldsRelAt sig ι hI.toAsMany 𝒫 n
                    (Nest.marks decl.names
                      (RunBlockFamily.leaf sig ι
                        (X.restrict (decl.varyingRel sig ι hI as₀ as₀' as₀ as₀'))))
                    (Nesting.ofArgs νs) c A H ts as) →
            Family.Mono (decl.varyingRel sig ι hI as₀ as₀' as₀ as₀')
              (DataType.runBlockStep sig hI.inst decl.dataTypes fun X =>
                decl.runNestFieldsRelAt sig ι hI.toAsMany 𝒫 n (Nest.marks decl.names (X.leaf sig ι))
                  (Nesting.ofArgs νs)) :=
          by
            intro as₀ as₀' _ hS hr X Y hX hY hXY _ A hA ⟨H, _, _⟩ ⟨T', hT', hD, h⟩
            subst hD
            have hE := decl.varyingRel_indexData (sig := sig) (ι := ι) hctx as₀ as₀'
            refine ⟨T', hT', rfl, DataType.runCtorRel_mono (List.prefix_refl _)
              (fun c hc ts as h' => ?_) h⟩
            obtain ⟨ls', hI', as', rfl⟩ := hE.inst hI hA
            exact (hr Y hY T' hT' c hc _ hA H ts as).2 (RunTelRel.mono hd
              (levelRel_run_mono_lt hd _) (K := Eq) (fun h => h ▸ List.prefix_refl _)
              (fun _ => rfl) (hS _ (hX.restrict hE.isPer) T' hT' c hc ls' hI' as' hA) _ _
              (hS _ (hY.restrict hE.isPer) T' hT' c hc ls' hI' as' hA)
              (Telescope.nestInAt_rel₃
                (r := fun (x y _ : RunNestLeaf) =>
                  ∀ B H H', H = H' → ∀ t a, x B H t a → y B H' t a)
                (Nest.marks_rel₃ _ fun D' B H H' hH t a h => by
                  subst hH
                  exact fun C hC => RunRel.computed_mono
                    (fun _ _ ⟨hCC, hx⟩ => ⟨hCC, hXY D' C hCC _ hx⟩) (h C hC))
                (Nesting.ofArgs_rel₃ (Nest.listRel₃_refl (fun _ _ _ _ e _ _ h => e ▸ h) _))
                (c.fields _))
              H H rfl ts as ((hr X hX T' hT' c hc _ hA H ts as).1 h'))
        have hm₁ := hmono hS₁ hr₁
        have hm₂ := hmono hS₂ hr₂
        have heq := fun x => Family.lfp_iff_of_matches hE₁.isPer hE₂.isPer hM hm₁ hm₂
          (fun X₁ X₂ _ _ hX D b c hbc x => DataType.runBlockStep_congr
            (fun T' hT' e c' hc' H ts as => by
              subst e
              rw [(TypeDeclaration.runNestFieldsRelAt_across hd hT.1 hI hκ hν₁ hν₂ hfin hinv
                hleaf hX hT' hc' hbc).2.2]) x)
          hRA x
        refine ⟨_, .data hT hI rfl hadm hκ hn _ hE₁ hA₁ _ hS₁ hr₁ hb₁ hm₁ hq₁, ?_⟩
        have h₂ := RunNestRel.data (P := 𝒫) (n := n) (below := fun m _ => levelRel sig ι m)
          (νs := νs₂) hT hI rfl hadm hκ hn _ hE₂ hA₂ _ hS₂ hr₂ hb₂ hm₂ hq₂
        rwa [show DataType.runBlockRel sig hI.inst decl.dataTypes _ _ D (.inst D qs ls ps as₂') =
            DataType.runBlockRel sig hI.inst decl.dataTypes _ _ D (.inst D qs ls ps as₁') from
          funext fun H => funext fun v => funext fun a => propext (heq (H, v, a)).symm] at h₂

theorem RunNestReads.readsNested (hS : TypingSound sig ι) (hd : sig.Distinct) (P : Program)
    (n : Nat) {sigT : Signature} (hent : sig.ValidEntries ι sigT) :
    ReadsNested sig ι (fun _ : Unit => RunNestReads sig ι P n) sigT :=
  ReadsInstances.readsNested hS hent ((runNestReading sig ι hd P n).readsInstances hS sigT hent)

end

end Sic.Core
