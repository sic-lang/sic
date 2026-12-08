module

public import Sic.Core.Meaning.RunTime.Properties
public import Sic.Core.Soundness.Nesting.Reading
import Sic.Core.Meaning.Equality.Nesting
import Sic.Core.Meaning.RunTime.Nesting
import Sic.Core.Meaning.Uniqueness
import Sic.Core.Soundness.DeclaredTypes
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
nesting, with the same relation of run time of their terms, for the program `𝒫`. -/
def RunNestReads (sig : Signature) (ι : Interpretation) (𝒫 : Program) (n : Nat)
    (τ₁ τ₂ : Nest RunNestLeaf) (A₁ A₂ : Term 0 []) : Prop :=
  ∃ R, RunNestRel sig ι 𝒫 n (fun m _ => levelRel sig ι m) τ₁ A₁ R ∧
    RunNestRel sig ι 𝒫 n (fun m _ => levelRel sig ι m) τ₂ A₂ R

/-- The graph of the nestings of run time at the level `n` reads the destructors of a codata type at
two nestings of their scope and two closed substitutions, with the same relation of run time of the
observations by them, for the program `𝒫`, whatever the name of the type, which gives them their
cases. -/
def RunNestDesReads (sig : Signature) (ι : Interpretation) (𝒫 : Program) (n : Nat) {Γ : Scope}
    {ns : List Name} (ν₁ ν₂ : Nesting RunNestLeaf Γ) (ds : Destructors 0 Γ ns)
    (θ₁ θ₂ : Subst 0 [] Γ) : Prop :=
  ∀ D, (∀ d ∈ ns, ∃ i, sig.destructorCase D d = some i) →
    ∃ S, RunNestDesRel sig ι 𝒫 n (fun m _ => levelRel sig ι m) D @ν₁ ds @θ₁ S ∧
      RunNestDesRel sig ι 𝒫 n (fun m _ => levelRel sig ι m) D @ν₂ ds @θ₂ S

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
  intro _ κ κ₁ hn Γ d ns ps p q ς Θ B ψ ds ν₁ ν₂ θ₁ θ₂ θ₁' θ₂' hν₁ hν₂ hΘ hΘ₁ hΘ₂ hκ hB hB₁ hB₂
    hds
  intro D hcase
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
    RunNestDesRel sig ι P n (fun m _ => levelRel sig ι m) D
      (Nesting.lift (e := .secondOrder ps ψ) @ν₁) ds
      (Subst.snoc (e := .secondOrder ps ψ) θ₁' f) S'
  have hGeq : ∀ f S', _ → G f = S' := fun _ _ hS' =>
    Math.Rel₃.ofGraph_eq hS' fun _ h' => RunNestDesRel.unique hd ihm ih h' _ hS'
  have hG : ∀ f, AbstractionRel SΘ F f f →
      RunNestDesRel sig ι P n (fun m _ => levelRel sig ι m) D
        (Nesting.lift (e := .secondOrder ps ψ) @ν₁) ds
        (Subst.snoc (e := .secondOrder ps ψ) θ₁' f) (G f) ∧
      RunNestDesRel sig ι P n (fun m _ => levelRel sig ι m) D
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

theorem RunNestDesReads.of_nested_head (hd : sig.Distinct) {n : Nat} :
    Reading.NestedHead sig ι (fun _ => RunNestReads sig ι P n) (fun _ => @RunNestDesReads sig ι P n)
      (RunNestReadsOk n) := by
  intro _ κ hn Γ d ns ps p q ς Θ B κ₁ ψ ds ν₁ ν₂ θ₁ θ₂ θ₁' θ₂' hν₁ hν₂ hΘ hΘ₁ hΘ₂ hκ hB hq hds
  intro D hcase
  have ihm := levelRel_isPer_lt (ι := ι) hd n
  have ih : ∀ m, m < n → RunLevelRel.Unique ((levelRel sig ι m).run P) :=
    levelRel_run_unique_lt hd _
  obtain ⟨i, hi⟩ := hcase d List.mem_cons_self
  have hcase' := fun d' (hd' : d' ∈ ns) => hcase d' (List.mem_cons_of_mem _ hd')
  obtain ⟨SΘ, hT₁, hT₂⟩ := hΘ.telRel hd
  have hT := TelRel.eqSubst_iff_plain hd hT₁
  obtain ⟨RΘ, hRT₁, hRT₂⟩ := hΘ.runTelRel hd P rfl
  obtain ⟨hR₁, hR₂⟩ :=
    RunNestRel.atArgs_head hd P hT₁ (hB () (Nat.le_trans (hκ.2 Fin.elim0) hn))
  let R : Terms 0 [] → RunRel := RunNestRel.atArgs sig ι P n
    (B.nest (fun _ => none) (Nesting.liftN ps.length @ν₁)) fun ts =>
      B.subst (Subst.append θ₁' ts.toSubst)
  let f₀ : Term 0 (Scope.extend [] ps.length) := .sort ⟨.type, .zero⟩
  obtain ⟨G, h₀₁, h₀₂⟩ := hds f₀ f₀ D hcase'
  refine ⟨_, .nested hi hν₁ (hΘ₁ ▸ hT₁.levelLe hn) (hΘ₁ ▸ hRT₁.levelLe hn) R hR₁ G (fun f => ?_)
      fun ts hts => (hq _ _ ((hT ts ts).1 hts)).1,
    .nested hi hν₂ (hΘ₂ ▸ hT₂.levelLe hn) (hΘ₂ ▸ hRT₂.levelLe hn) R hR₂ G (fun f => ?_)
      fun ts hts => (hq _ _ ((hT ts ts).1 hts)).2⟩
  · obtain ⟨S, h₁, h₂⟩ := hds f f₀ D hcase'
    have hSG : S = G := Math.Rel₃.ext_of_iff (RunNestDesRel.unique hd ihm ih h₂ _ h₀₂)
    exact hSG ▸ h₁
  · obtain ⟨S, h₁, h₂⟩ := hds f₀ f D hcase'
    have hSG : S = G := Math.Rel₃.ext_of_iff (RunNestDesRel.unique hd ihm ih h₁ _ h₀₁)
    exact hSG ▸ h₂

/-! ## Instances of Codata Types

An instance of a codata type that the graph reads is of a level that the graph bounds. -/

theorem RunFieldRel.codata_inv (hd : sig.Distinct) {n : Nat} {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} {as : InstanceArgs 0 [] decl.scope}
    (h : sig.HasCodataType D decl T) (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (hl : ls.length = decl.levels)
    {R : RunRel}
    (hR : RunFieldRel sig ι P n (fun m _ => levelRel sig ι m) (.inst D qs ls ps as) R) :
    (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue ≤ n := by
  have hu : ∀ m R, RunUnivRel sig ι P m (fun k _ => levelRel sig ι k) (.inst D qs ls ps as) R →
      (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue = m :=
    fun m R hu => by
      cases hu with
      | data h' _ _ hv' => exact (hd.inst_data_codata h' h hv'.symm).elim
      | codata h' _ _ hv' _ hn' =>
        obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.codataInst_unique h h' hv'
        exact hn'
  have hb : ∀ m b, PropRel sig ι m (fun k _ => levelRel sig ι k) (.inst D qs ls ps as) b →
      (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue = m :=
    fun m b hb => by
      cases hb with
      | data h' _ _ hv' => exact (hd.inst_data_codata h' h hv'.symm).elim
      | codata h' _ _ hv' _ hn' =>
        obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.codataInst_unique h h' hv'
        exact hn'
  cases hR with
  | univ hu' => exact Nat.le_of_eq (hu n _ hu')
  | univBelow m hm hu' =>
    exact Nat.le_trans (Nat.le_of_eq (hu m _ (levelRel_run_iff.1 hu'))) (Nat.le_of_lt hm)
  | prop hb' => exact Nat.le_of_eq (hb n _ hb')
  | propBelow m hm hb' =>
    exact Nat.le_trans (Nat.le_of_eq (hb m _ (levelRel_prop_iff.1 hb'))) (Nat.le_of_lt hm)

/-! ## Reading of Run Time

A type that is strictly positive in variables is read by the graph at any closed types given for
these variables, when the graph reads them at their nestings.
The relation of run time of its terms is then the same at two substitutions, as the meaning of a
nested field of a block asks, for each program and whatever the relations given at its positions.
-/

/-- The reading of the graph of the nestings of run time at the level `n`, for the program `𝒫`. -/
def runNestReading (sig : Signature) (ι : Interpretation) (hd : sig.Distinct) (𝒫 : Program)
    (n : Nat) : Reading sig ι RunNestLeaf Unit where
  rd _ := RunNestReads sig ι 𝒫 n
  dr _ := @RunNestDesReads sig ι 𝒫 n
  ok := RunNestReadsOk n
  plain := fun hn hκ h => by
    obtain ⟨w₁, w₂, R, hc₁, hc₂, hR₁, hR₂⟩ :=
      h.runFieldRel 𝒫 (Nat.le_trans (hκ.2 Fin.elim0) hn)
    exact ⟨R, .plain hc₁ hR₁, .plain hc₂ hR₂⟩
  nil := fun _ _ => ⟨fun _ _ _ => True, .nil, .nil⟩
  plain_head := RunNestDesReads.of_plain_head hd
  nested_head := RunNestDesReads.of_nested_head hd
  inst := by
    intro _ decl D T qs ls ps as₁ as₂ as₁' as₂' νs₁ νs₂ hT hqp hl hrec hadm hr
    obtain ⟨RE, hrE, -⟩ := hr
    cases hrE with
    | plain hc hR =>
      cases Computesι.det hd (Whnf.inst D qs _ ps _).computes hc
      have hn := RunFieldRel.codata_inv hd hT hqp hl hR
      refine ⟨(), Nat.le_trans (Nat.le_of_eq (decl.sort_atLevels_closedValue hqp hl)) hn,
        fun hdr => ?_⟩
      obtain ⟨S, hS₁, hS₂⟩ := hdr D fun d hdm =>
        hT.2.2 ▸ Signature.destructorCase_of_mem hT.1 hT.2.1 hdm
      have hS₁' := RunNestDesRel.substLevels_of_atLevels hd hS₁
      have hS₂' := RunNestDesRel.substLevels_of_atLevels hd hS₂
      cases hκ : (decl.sort hqp.inst).quality with
      | type =>
        exact ⟨_, .codata hT hqp hl rfl hκ hn hrec S hS₁',
          .codata hT hqp hl rfl hκ hn hrec S hS₂'⟩
      | prop =>
        exact ⟨_, .codataProp hT hqp hl rfl hadm hκ hn hrec,
          .codataProp hT hqp hl rfl hadm hκ hn hrec⟩

theorem RunNestReads.readsNested (hS : TypingSound sig ι) (hd : sig.Distinct) (P : Program)
    (n : Nat) {sigT : Signature} (hent : sig.ValidEntries ι sigT) :
    ReadsNested sig ι (fun _ : Unit => RunNestReads sig ι P n) sigT :=
  ReadsInstances.readsNested hS hent ((runNestReading sig ι hd P n).readsInstances hS sigT hent)

end

end Sic.Core
