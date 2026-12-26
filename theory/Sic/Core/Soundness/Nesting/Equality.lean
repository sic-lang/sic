module

public import Sic.Core.Meaning.Equality.Properties
public import Sic.Core.Soundness.Nesting.Clauses
public import Sic.Core.Soundness.Nesting.Varying
import Sic.Core.Meaning.Equality.Nesting
import Sic.Core.Meaning.Exactness
import Sic.Core.Meaning.Judgments
import Sic.Core.Meaning.Levels
import Sic.Core.Meaning.StructuralEquality.Unfolding
import Sic.Core.Meaning.Uniqueness.Per
import Sic.Core.Soundness.DeclaredTypes
import Sic.Core.Soundness.Substitution
import Sic.Core.Substitution.Nesting
import Sic.Core.Syntax.Signature

/-!
# Equality of the Nested Types

This module states that the graph of the nestings of the equality of annex 21 of RFC 36 is a reading
of the nested types, which reads two closed types, each at its nesting, with the same equality of
their terms.

ADE have no declared types, and no nesting.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

section

variable {sig : Signature} {ι : Interpretation}

/-! ## Types Read by the Graph of the Nestings

A position is read in a sort of the quality of the sort of the type it holds.
The types given for the variables with a position are read where the types of a universe that stand
for them are, and a type of a universe is not read as a proposition. -/

/-- The graph of the nestings of the sort of the quality `s` at the level `n` reads two closed
types, each at its nesting, with the same equality of their terms, when the relations at the
positions of the nestings are the same at instances equal up to the values of their levels. -/
def NestReads (sig : Signature) (ι : Interpretation) (n : Nat) (s : Quality)
    (τ₁ τ₂ : Nest NestLeaf) (A₁ A₂ : Term 0 []) : Prop :=
  Nest.All Term.LevelInvariant τ₁ → Nest.All Term.LevelInvariant τ₂ →
    ∃ F, NestRel sig ι n (fun m _ => levelRel sig ι m) s τ₁ A₁ F ∧
      NestRel sig ι n (fun m _ => levelRel sig ι m) s τ₂ A₂ F

/-- The graph of the nestings at the level `n` reads the destructors of a codata type at two marks
of the types of its block, at two nestings of their scope and at two closed substitutions, in the
sort of the quality `s`, with the same equality of the observations by them, when the relations at
the marks and at the positions of the nestings are the same at instances equal up to the values of
their levels. -/
def NestDesReads (sig : Signature) (ι : Interpretation) (n : Nat) (s : Quality)
    (m₁ m₂ : Name → Option NestLeaf) {Γ : Scope} {ns : List Name} (ν₁ ν₂ : Nesting NestLeaf Γ)
    (ds : Destructors 0 Γ ns) (θ₁ θ₂ : Subst 0 [] Γ) : Prop :=
  (∀ D Y, m₁ D = some Y → Term.LevelInvariant Y) →
    (∀ D Y, m₂ D = some Y → Term.LevelInvariant Y) →
    Nesting.All Term.LevelInvariant @ν₁ → Nesting.All Term.LevelInvariant @ν₂ →
    ∃ S, NestDesRel sig ι n (fun m _ => levelRel sig ι m) s m₁ @ν₁ ds @θ₁ S ∧
      NestDesRel sig ι n (fun m _ => levelRel sig ι m) s m₂ @ν₂ ds @θ₂ S

/-- The graph of the nestings at the level `n` reads the fields of a constructor at two marks of the
types of a block, at two nestings of their scope and at two closed substitutions, in the sort of the
quality `s`, with the same equality of their terms, when the relations at the marks and at the
positions of the nestings are the same at instances equal up to the values of their levels. -/
def NestTelReads (sig : Signature) (ι : Interpretation) (n : Nat) (s : Quality)
    (m₁ m₂ : Name → Option NestLeaf) {Γ : Scope} {ps : List Parameter}
    (ν₁ ν₂ : Nesting NestLeaf Γ) (Θ : Telescope 0 Γ ps) (θ₁ θ₂ : Subst 0 [] Γ) : Prop :=
  (∀ D Y, m₁ D = some Y → Term.LevelInvariant Y) →
    (∀ D Y, m₂ D = some Y → Term.LevelInvariant Y) →
    Nesting.All Term.LevelInvariant @ν₁ → Nesting.All Term.LevelInvariant @ν₂ →
    ∃ S, TelRel sig ι n (fun m _ => levelRel sig ι m) s (Θ.nestInAt m₁ @ν₁) (Θ.subst θ₁) S ∧
      TelRel sig ι n (fun m _ => levelRel sig ι m) s (Θ.nestInAt m₂ @ν₂) (Θ.subst θ₂) S

/-- The sorts in which the graph of the nestings at the level `n` reads in the sort of the quality
`s`. -/
def NestReadsOk (n : Nat) (s : Quality) (κ : Universe 0) : Prop :=
  κ.level.closedValue ≤ n ∧ s = κ.quality

theorem NestReads.quality_of_univ {A₁ A₂ : Term 0 []} {κ : Universe 0} {n : Nat}
    {s : Quality} (hκ : κ.quality = .type) (h : ValidEqTerm₀ sig ι A₁ A₂ (.sort κ))
    (hr : NestReads sig ι n s .plain .plain A₁ A₂) : s = .type := by
  obtain ⟨F, hF, -⟩ := hr .plain .plain
  obtain ⟨q, l⟩ := κ
  obtain rfl : q = .type := hκ
  have hd := h.1.1
  obtain ⟨w₁, w₂, R, hw₁, hw₂, hR, hvw⟩ := h.2.sort_inv
  cases hR with
  | prop _ _ hp => exact absurd ⟨_, _, hp⟩ not_isProp_sort
  | univ k hk =>
    cases levelRel_univ_iff.1 hk with
    | data _ _ hv => cases hv
    | codata _ _ hv => cases hv
    | univ hl _ =>
      obtain ⟨R', h₁⟩ := (levelRel_struct_iff.1 hvw.1).left
      cases hF with
      | plain hA hF' =>
        cases Computesι.det hd hw₁ hA
        cases hF' with
        | univ hs _ => exact hs
        | univBelow hs _ _ _ => exact hs
        | prop hP => exact (UnivRel.not_prop hd h₁ hP).elim
        | propBelow m _ hP => exact (UnivRel.not_prop hd h₁ (levelRel_prop_iff.1 hP)).elim

/-! ## Destructors Read by the Graph of the Nestings

The graph reads the destructors of a codata type by the clauses of a reading, for a destructor whose
result has no position and for one whose result has a position. -/

theorem NestDesRel.of_plain_head (hd : sig.Distinct) {n : Nat} :
    Reading.PlainHead sig ι (NestDesReads sig ι n) (NestReadsOk n) := by
  intro s κ κ₁ ⟨hn, hs⟩ m₁ m₂ Γ d ns ps p q ς Θ κs B ψ ds ν₁ ν₂ θ₁ θ₂ θ₁' θ₂' hν₁ hν₂ hΘ hΘ₁ hΘ₂ hκ
    hB hB₁ hB₂ hds
  subst hs
  unfold NestDesReads at hds ⊢
  intro hm₁ hm₂ hι₁ hι₂
  have hds := fun f₁ f₂ h => hds f₁ f₂ h hm₁ hm₂ (Nesting.lift_rel₃ hι₁) (Nesting.lift_rel₃ hι₂)
  have ih := levelRel_isPer_lt (ι := ι) hd n
  obtain ⟨SΘ, hT₁, hT₂⟩ := hΘ.validEqTelescope.telRel hd
  have hSp := TelRel.isPer hd (levelRel_isPer_lt hd κ.level.closedValue)
    (fun _ => .plain) hT₁
  have hκn : κ₁.level.closedValue ≤ n := Nat.le_trans (hκ.2 Fin.elim0) hn
  obtain ⟨hF₁, hF₂, hBresp, hcond⟩ := FieldRel.atArgs_head hd hT₁ (fun h => h) hκn hB
  have hκB := ValidEqTerm₀.isTypeOfSort_atArgs hd hT₁ hB
  let F : Terms 0 [] → TermRel := FieldRel.atArgs sig ι n κ₁.quality fun ts =>
    B.subst (Subst.append θ₁ ts.toSubst)
  let G : Term 0 (Scope.extend [] ps.length) → ObsRel := Math.Rel₂.ofGraph fun f S' =>
    NestDesRel sig ι n (fun m _ => levelRel sig ι m) κ.quality m₁
      (Nesting.lift (e := .secondOrder ps ψ) @ν₁) ds
      (Subst.snoc (e := .secondOrder ps ψ) θ₁' f) S'
  have hGeq : ∀ f S', _ → G f = S' := fun _ _ hS' =>
    Math.Rel₂.ofGraph_eq hS' fun _ h' => NestDesRel.unique hd ih h' _ _ hS'
  have hG : ∀ f, AbstractionRel SΘ F f f →
      NestDesRel sig ι n (fun m _ => levelRel sig ι m) κ.quality m₁
        (Nesting.lift (e := .secondOrder ps ψ) @ν₁) ds
        (Subst.snoc (e := .secondOrder ps ψ) θ₁' f) (G f) ∧
      NestDesRel sig ι n (fun m _ => levelRel sig ι m) κ.quality m₂
        (Nesting.lift (e := .secondOrder ps ψ) @ν₂) ds
        (Subst.snoc (e := .secondOrder ps ψ) θ₂' f) (G f) := fun f hf => by
    obtain ⟨S', h₁, h₂⟩ := hds f f (hcond f f hf)
    rw [hGeq f S' h₁]
    exact ⟨h₁, h₂⟩
  have hresp : ∀ f₁ f₂, AbstractionRel SΘ F f₁ f₂ → ∀ o₁ o₂, G f₁ o₁ o₂ ↔ G f₂ o₁ o₂ :=
    fun f₁ f₂ hf o₁ o₂ => by
      have hEp := AbstractionRel.isPer hSp (fun ts hts =>
        have ⟨⟨w, hw⟩, hF⟩ := hF₁ ts hts
        FieldRel.isPer hd ih (hF w hw)) hBresp
      obtain ⟨S', h₁, h₂⟩ := hds f₁ f₂ (hcond f₁ f₂ hf)
      have hf₂ := hEp.right hf
      obtain ⟨S'', h₁', h₂'⟩ := hds f₂ f₂ (hcond f₂ f₂ hf₂)
      rw [hGeq f₁ S' h₁, hGeq f₂ S'' h₁']
      exact NestDesRel.unique hd ih h₂ _ _ h₂' o₁ o₂
  refine ⟨_, .cons hν₁ (hΘ₁ ▸ hT₁.levelLe hn) F (fun ts hts => ?_) hκ.1 hBresp G
      (fun f hf => (hG f hf).1) hresp (fun ts hts => by rw [hB₁]; exact hκB.1 ts hts),
    .cons hν₂ (hΘ₂ ▸ hT₂.levelLe hn) F (fun ts hts => ?_) hκ.1 hBresp G
      (fun f hf => (hG f hf).2) hresp (fun ts hts => by rw [hB₂]; exact hκB.2 ts hts)⟩
  · obtain ⟨⟨w, hw⟩, hF⟩ := hF₁ ts hts
    rw [hB₁]
    exact .plain hw (hF w hw)
  · obtain ⟨⟨v, hv⟩, hF⟩ := hF₂ ts hts
    rw [hB₂]
    exact .plain hv (hF v hv)

theorem NestRel.atArgs_head (hd : sig.Distinct) {m n : Nat} {s : Quality} {ps : List Parameter}
    {Θ : Telescope 0 [] ps} {SΘ : FieldsRel}
    (hT₁ : TelRel sig ι m (fun k _ => levelRel sig ι k) .type (fun _ => .plain) Θ SΘ) {Γ : Scope}
    {B : Term 0 (Γ.extend ps.length)} {τ₁ τ₂ : Nest NestLeaf} {θ₁ θ₂ : Subst 0 [] Γ}
    (hτ₁ : Nest.All Term.LevelInvariant τ₁) (hτ₂ : Nest.All Term.LevelInvariant τ₂)
    (hB : ∀ σ₁ σ₂, EqSubst sig ι (Context.empty.append Θ) σ₁ σ₂ →
      NestReads sig ι n s τ₁ τ₂ (B.subst (Subst.append θ₁ σ₁)) (B.subst (Subst.append θ₂ σ₂))) :
    (∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms →
      NestRel sig ι n (fun k _ => levelRel sig ι k) s τ₁ (B.subst (Subst.append θ₁ ts.toSubst))
        (NestRel.atArgs sig ι n s τ₁ (fun ts => B.subst (Subst.append θ₁ ts.toSubst))
          ts.terms)) ∧
    (∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms →
      NestRel sig ι n (fun k _ => levelRel sig ι k) s τ₂ (B.subst (Subst.append θ₂ ts.toSubst))
        (NestRel.atArgs sig ι n s τ₁ (fun ts => B.subst (Subst.append θ₁ ts.toSubst))
          ts.terms)) ∧
    ∀ ts us, SΘ ts us → ∀ t u,
      NestRel.atArgs sig ι n s τ₁ (fun ts => B.subst (Subst.append θ₁ ts.toSubst)) ts t u ↔
        NestRel.atArgs sig ι n s τ₁ (fun ts => B.subst (Subst.append θ₁ ts.toSubst)) us t u := by
  have ih := levelRel_isPer_lt (ι := ι) hd n
  have hB := fun σ₁ σ₂ h => hB σ₁ σ₂ h hτ₁ hτ₂
  have hT := TelRel.eqSubst_iff_plain hd hT₁
  have hSp := TelRel.isPer hd (levelRel_isPer_lt hd m) (fun _ => .plain) hT₁
  have heq := fun (ts : Args 0 [] ps) F' =>
    NestRel.atArgs_eq (A := fun ts => B.subst (Subst.append θ₁ ts.toSubst)) (ts := ts) (F := F')
      (s := s) (τ := τ₁) hd ih
  refine ⟨fun ts hts => ?_, fun ts hts => ?_, fun ts us hts t u => ?_⟩
  · obtain ⟨F', h₁, -⟩ := hB _ _ ((hT ts ts).1 hts)
    rw [heq ts F' h₁]
    exact h₁
  · obtain ⟨F', h₁, h₂⟩ := hB _ _ ((hT ts ts).1 hts)
    rw [heq ts F' h₁]
    exact h₂
  · obtain ⟨ts', us', rfl, rfl, hE⟩ := hT₁.to_eqSubst_plain hd _ _ hts
    have huu := hSp.right hts
    obtain ⟨F', h₁, h₂⟩ := hB _ _ hE
    obtain ⟨F'', h₁', h₂'⟩ := hB _ _ ((hT us' us').1 huu)
    rw [heq ts' F' h₁, heq us' F'' h₁']
    exact NestRel.unique hd ih h₂ _ _ h₂' t u

/-- The graph reads a destructor whose result has a position at the marks and at the nestings of its
scope, `τ₁` and `τ₂`, with the destructors after it, which do not depend on it. -/
theorem NestDesRel.of_positioned_head (hd : sig.Distinct) {n : Nat} {κ : Universe 0}
    (hn : κ.level.closedValue ≤ n) {m₁ m₂ : Name → Option NestLeaf} {Γ : Scope} {d : Name}
    {ns : List Name} {ps : List Parameter} {p q ς : Grade} {Θ : Telescope 0 Γ ps}
    {κs : List (Universe 0)}
    {B : Term 0 (Γ.extend ps.length)} {κ₁ : Universe 0} {ψ : ResultOwnership Grade ps.length}
    {ds : Destructors 0 (.secondOrder ps ψ :: Γ) ns} {ν₁ ν₂ : Nesting NestLeaf Γ}
    {θ₁ θ₂ θ₁' θ₂' : Subst 0 [] Γ} {τ₁ τ₂ : Nest NestLeaf}
    (hν₁ : B.nest m₁ (Nesting.liftN ps.length @ν₁) = τ₁)
    (hν₂ : B.nest m₂ (Nesting.liftN ps.length @ν₂) = τ₂) (hτ₁ : τ₁ ≠ .plain) (hτ₂ : τ₂ ≠ .plain)
    (hι₁ : Nest.All Term.LevelInvariant τ₁) (hι₂ : Nest.All Term.LevelInvariant τ₂)
    (hΘ : ValidEqTelescope₀ sig ι ⟨.type, κ.level⟩ (Θ.subst θ₁) (Θ.subst θ₂))
    (hΘ₁ : Θ.subst θ₁' = Θ.subst θ₁) (hΘ₂ : Θ.subst θ₂' = Θ.subst θ₂) (hκ : κ₁ ≼ κ)
    (hB : ∀ τ₁' τ₂', EqSubst sig ι (Context.empty.append (Θ.subst θ₁)) τ₁' τ₂' →
      NestReads sig ι n κ₁.quality τ₁ τ₂ (B.subst (Subst.append θ₁' τ₁'))
        (B.subst (Subst.append θ₂' τ₂')))
    (hq : ∀ τ₁' τ₂', EqSubst sig ι (Context.empty.append (Θ.subst θ₁)) τ₁' τ₂' →
      (∃ k, (B.subst (Subst.append θ₁' τ₁')).IsTypeOfSort sig κ₁.quality k) ∧
        ∃ k, (B.subst (Subst.append θ₂' τ₂')).IsTypeOfSort sig κ₁.quality k)
    (hds : ∀ f₁ f₂, ∃ S,
      NestDesRel sig ι n (fun m _ => levelRel sig ι m) κ.quality m₁
        (Nesting.lift (e := .secondOrder ps ψ) @ν₁) ds (Subst.snoc (e := .secondOrder ps ψ) θ₁' f₁)
        S ∧
      NestDesRel sig ι n (fun m _ => levelRel sig ι m) κ.quality m₂
        (Nesting.lift (e := .secondOrder ps ψ) @ν₂) ds (Subst.snoc (e := .secondOrder ps ψ) θ₂' f₂)
        S) :
    ∃ S, NestDesRel sig ι n (fun m _ => levelRel sig ι m) κ.quality m₁ @ν₁
        (.cons (d := d) p q ς Θ κs B κ₁ ψ ds) @θ₁' S ∧
      NestDesRel sig ι n (fun m _ => levelRel sig ι m) κ.quality m₂ @ν₂
        (.cons (d := d) p q ς Θ κs B κ₁ ψ ds) @θ₂' S := by
  have ih := levelRel_isPer_lt (ι := ι) hd n
  obtain ⟨SΘ, hT₁, hT₂⟩ := hΘ.telRel hd
  have hT := TelRel.eqSubst_iff_plain hd hT₁
  obtain ⟨hF₁, hF₂, hBresp⟩ := NestRel.atArgs_head hd hT₁ hι₁ hι₂ hB
  let F : Terms 0 [] → TermRel := NestRel.atArgs sig ι n κ₁.quality τ₁ fun ts =>
    B.subst (Subst.append θ₁' ts.toSubst)
  let f₀ : Term 0 (Scope.extend [] ps.length) := .sort ⟨.type, .zero⟩
  obtain ⟨G, h₀₁, h₀₂⟩ := hds f₀ f₀
  subst hν₁ hν₂
  refine ⟨_, .nested hτ₁ (hΘ₁ ▸ hT₁.levelLe hn) F hF₁ hκ.1 hBresp G (fun f => ?_)
      fun ts hts => (hq _ _ ((hT ts ts).1 hts)).1,
    .nested hτ₂ (hΘ₂ ▸ hT₂.levelLe hn) F hF₂ hκ.1 hBresp G (fun f => ?_)
      fun ts hts => (hq _ _ ((hT ts ts).1 hts)).2⟩
  · obtain ⟨S, h₁, h₂⟩ := hds f f₀
    have hSG : S = G := Math.Rel₂.ext_of_iff (NestDesRel.unique hd ih h₂ _ _ h₀₂)
    exact hSG ▸ h₁
  · obtain ⟨S, h₁, h₂⟩ := hds f₀ f
    have hSG : S = G := Math.Rel₂.ext_of_iff (NestDesRel.unique hd ih h₁ _ _ h₀₁)
    exact hSG ▸ h₂

theorem NestDesRel.of_nested_head (hd : sig.Distinct) {n : Nat} :
    Reading.NestedHead sig ι (NestReads sig ι n) (NestDesReads sig ι n) (NestReadsOk n) := by
  intro s κ ⟨hn, hs⟩ m₁ m₂ Γ d ns ps p q ς Θ κs B κ₁ ψ ds ν₁ ν₂ θ₁ θ₂ θ₁' θ₂' hν₁ hν₂ hΘ hΘ₁
    hΘ₂ hκ hB hq hds
  subst hs
  unfold NestDesReads at hds ⊢
  intro hmi₁ hmi₂ hι₁ hι₂
  exact NestDesRel.of_positioned_head hd hn rfl rfl hν₁ hν₂
    (Term.nest_all hmi₁ (Nesting.liftN_rel₃ _ hι₁) B)
    (Term.nest_all hmi₂ (Nesting.liftN_rel₃ _ hι₂) B) hΘ.validEqTelescope hΘ₁ hΘ₂ hκ
    (fun τ₁ τ₂ hτ => hB _ ⟨Nat.le_trans (hκ.2 Fin.elim0) hn, rfl⟩ τ₁ τ₂ hτ) hq
    fun f₁ f₂ => hds f₁ f₂ hmi₁ hmi₂ (Nesting.lift_rel₃ hι₁) (Nesting.lift_rel₃ hι₂)

/-! ## Instances of Codata Types

An instance of a codata type that the graph reads is of a level that the graph bounds, and is read
in the sort of the types when its declaration is of the quality of the types. -/

theorem FieldRel.codata_inv (hd : sig.Distinct) {n : Nat} {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} {as : InstanceArgs 0 [] decl.scope}
    (h : sig.HasCodataType D decl T) (hI : decl.AsMany qs ls ps)
    {s : Quality} {F : TermRel}
    (hF : FieldRel sig ι n (fun m _ => levelRel sig ι m) s (.inst D qs ls ps as) F) :
    hI.sort.level.closedValue ≤ n ∧
      ((decl.sort hI.inst).quality = .type → s = .type) := by
  have hu : ∀ m R, UnivRel sig ι m (fun k _ => levelRel sig ι k) (.inst D qs ls ps as) R →
      hI.sort.level.closedValue = m :=
    fun m R hu => by
      cases hu with
      | data h' _ hv' => exact (hd.inst_data_codata h' h hv'.symm).elim
      | codata h' _ hv' _ _ hn' =>
        obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.codataInst_unique h h' hv'
        exact hn'
  have hb : ∀ m b, PropRel sig ι m (fun k _ => levelRel sig ι k) (.inst D qs ls ps as) b →
      hI.sort.level.closedValue = m ∧
        (decl.sort hI.inst).quality = .prop :=
    fun m b hb => by
      cases hb with
      | data h' _ hv' => exact (hd.inst_data_codata h' h hv'.symm).elim
      | codata h' _ hv' _ hs' hn' =>
        obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.codataInst_unique h h' hv'
        exact ⟨hn',
          hs'⟩
  cases hF with
  | univ hs hu' => exact ⟨Nat.le_of_eq (hu n _ hu'), fun _ => hs⟩
  | univBelow hs m hm hu' =>
    exact ⟨Nat.le_trans (Nat.le_of_eq (hu m _ (levelRel_univ_iff.1 hu'))) (Nat.le_of_lt hm),
      fun _ => hs⟩
  | prop hb' =>
    obtain ⟨e, hκ'⟩ := hb n _ hb'
    exact ⟨Nat.le_of_eq e, fun hκ => nomatch hκ.symm.trans hκ'⟩
  | propBelow m hm hb' =>
    obtain ⟨e, hκ'⟩ := hb m _ (levelRel_prop_iff.1 hb')
    exact ⟨Nat.le_trans (Nat.le_of_eq e) (Nat.le_of_lt hm), fun hκ => nomatch hκ.symm.trans hκ'⟩

theorem FieldRel.data_inv (hd : sig.Distinct) {n : Nat} {decl : TypeDeclaration} {D : Name}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} {as : InstanceArgs 0 [] decl.scope}
    (h : sig.HasDataType D decl T) (hI : decl.AsMany qs ls ps)
    {s : Quality} {F : TermRel}
    (hF : FieldRel sig ι n (fun m _ => levelRel sig ι m) s (.inst D qs ls ps as) F) :
    hI.sort.level.closedValue ≤ n ∧
      ((decl.sort hI.inst).quality = .type → s = .type) := by
  have hu : ∀ m R, UnivRel sig ι m (fun k _ => levelRel sig ι k) (.inst D qs ls ps as) R →
      hI.sort.level.closedValue = m :=
    fun m R hu => by
      cases hu with
      | data h' _ hv' _ _ hn' =>
        obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.dataInst_unique h h' hv'
        exact hn'
      | codata h' _ hv' => exact (hd.inst_data_codata h h' hv').elim
  have hb : ∀ m b, PropRel sig ι m (fun k _ => levelRel sig ι k) (.inst D qs ls ps as) b →
      hI.sort.level.closedValue = m ∧
        (decl.sort hI.inst).quality = .prop :=
    fun m b hb => by
      cases hb with
      | data h' _ hv' _ hs' hn' =>
        obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.dataInst_unique h h' hv'
        exact ⟨hn', hs'⟩
      | codata h' _ hv' => exact (hd.inst_data_codata h h' hv').elim
  cases hF with
  | univ hs hu' => exact ⟨Nat.le_of_eq (hu n _ hu'), fun _ => hs⟩
  | univBelow hs m hm hu' =>
    exact ⟨Nat.le_trans (Nat.le_of_eq (hu m _ (levelRel_univ_iff.1 hu'))) (Nat.le_of_lt hm),
      fun _ => hs⟩
  | prop hb' =>
    obtain ⟨e, hκ'⟩ := hb n _ hb'
    exact ⟨Nat.le_of_eq e, fun hκ => nomatch hκ.symm.trans hκ'⟩
  | propBelow m hm hb' =>
    obtain ⟨e, hκ'⟩ := hb m _ (levelRel_prop_iff.1 hb')
    exact ⟨Nat.le_trans (Nat.le_of_eq e) (Nat.le_of_lt hm), fun hκ => nomatch hκ.symm.trans hκ'⟩

/-! ## Fields of a Data Type Read at Two Nestings

The graph reads the fields of the constructors of a block of data types at the nestings of the
arguments of an instance, on each side of the reading, and gives them the same equality at two
instances that the relation across the sides relates, for two families of the recursive fields that
are the same there. -/

theorem Telescope.nestInAt_atLevels {k : Nat} {α : Type} (mark : Name → Option α) (η : Fin k → Nat)
    {Γ : Scope} (ν : Nesting α Γ) {ps : List Parameter} (Θ : Telescope k Γ ps) :
    (Θ.atLevels η).nestInAt mark @ν = Θ.nestInAt mark @ν :=
  Telescope.nestInAt_substLevels mark _ @ν Θ

/-- The equality of the terms of the fields of the constructor `c` of a block at a closed instance
`A` of one of its types, which the graph of the sort of the quality `s` at the level `n` gives its
fields at the levels and the arguments of `A`, read at the nestings that the marks `mark` and the
nestings `ν` of the parameters give them. -/
def TypeDeclaration.nestFieldsRelAt (sig : Signature) (ι : Interpretation) (decl : TypeDeclaration)
    {qs : List Quality} {ps : List Grade} (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (n : Nat) (s : Quality) (mark : Name → Option NestLeaf) (ν : Nesting NestLeaf decl.scope)
    (c : Constructor decl.sorts decl.grades decl.levels decl.scope) : Term 0 [] → FieldsRel :=
  Math.Rel₂.ofGraph fun A S => ∃ (D : Name) (ls' : List (Level 0))
    (hI' : decl.AsMany qs ls' ps) (as' : InstanceArgs 0 [] decl.scope),
    A = .inst D qs ls' ps as' ∧
    TelRel sig ι n (fun m _ => levelRel sig ι m) s ((c.fields hqp.inst).nestInAt mark @ν)
      (c.fieldsAt hqp.inst hI'.levelSubst as') S

theorem TypeDeclaration.nestFieldsRelAt_eq (hd : sig.Distinct) {decl : TypeDeclaration}
    {qs : List Quality} {ps : List Grade} {hqp : Instance.AsMany decl.sorts decl.grades qs ps}
    {n : Nat} {s : Quality} {mark : Name → Option NestLeaf} {ν : Nesting NestLeaf decl.scope}
    {c : Constructor decl.sorts decl.grades decl.levels decl.scope} {D : Name}
    {ls' : List (Level 0)} (hI' : decl.AsMany qs ls' ps) {as' : InstanceArgs 0 [] decl.scope}
    {S : FieldsRel}
    (h : TelRel sig ι n (fun m _ => levelRel sig ι m) s ((c.fields hqp.inst).nestInAt mark @ν)
      (c.fieldsAt hqp.inst hI'.levelSubst as') S) :
    decl.nestFieldsRelAt sig ι hqp n s mark @ν c (.inst D qs ls' ps as') = S :=
  Math.Rel₂.ofGraph_eq ⟨D, ls', hI', as', rfl, h⟩ fun _ ⟨_, _, _, _, hA, h'⟩ => by
    cases hA
    exact TelRel.unique hd (levelRel_isPer_lt hd _) h' _ _ h

/-- The fields of a constructor of a block of data types, which the graph reads at two nestings of
the arguments `ā₁'` and `ā₂'` of an instance, whatever the relations at the positions of the block
that the graph reads with the same equality, are read at two instances that the relation across the
two sides relates with the same equality, for two families of the recursive fields that are the
same at two instances that it relates. -/
theorem TypeDeclaration.nestFieldsRelAt_across (hd : sig.Distinct) {decl : TypeDeclaration}
    (hdecl : .typeDeclaration decl ∈ sig) {qs : List Quality} {ls : List (Level 0)}
    {ps : List Grade} (hI : decl.AsMany qs ls ps) {n : Nat} {s : Quality}
    (hs : s = (decl.sort hI.inst).quality) {as₁ as₂ as₁' as₂' : InstanceArgs 0 [] decl.scope}
    {νs₁ νs₂ : List (Nest NestLeaf)} (hνs₁ : Nest.All Term.LevelInvariant (.inst νs₁))
    (hνs₂ : Nest.All Term.LevelInvariant (.inst νs₂))
    (hfin : ∀ m₁ m₂ : Name → NestLeaf,
      (∀ D' ∈ decl.names, ∀ bs₁ bs₂ : Args 0 [] decl.varyingParams,
        EqSubst sig ι ((decl.params hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
          ((as₁.uniform decl.varying).withVarying bs₁).toSubst
          ((as₂.uniform decl.varying).withVarying bs₂).toSubst →
        NestReads sig ι n s (.direct (m₁ D')) (.direct (m₂ D'))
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
        NestTelReads sig ι n s (Nest.marks decl.names m₁) (Nest.marks decl.names m₂)
          (Nesting.ofArgs νs₁) (Nesting.ofArgs νs₂)
          ((c.fields hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
          ((as₁'.uniform decl.varying).withVarying bs₁).toSubst
          ((as₂'.uniform decl.varying).withVarying bs₂).toSubst)
    {α : Type} {leaf : Family (Term 0 []) α → Name → NestLeaf}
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
      TelRel sig ι n (fun m _ => levelRel sig ι m) s
        ((c.fields hI.inst).nestInAt (Nest.marks decl.names (leaf X₁)) (Nesting.ofArgs νs₁))
        (c.fieldsAt hI.inst hI'.levelSubst as')
        (decl.nestFieldsRelAt sig ι hI.toAsMany n s (Nest.marks decl.names (leaf X₁))
          (Nesting.ofArgs νs₁) c B₁)) ∧
    (∀ (ls' : List (Level 0)) (hI' : decl.AsMany qs ls' ps) (as' : InstanceArgs 0 [] decl.scope),
      B₂ = .inst T'.name qs ls' ps as' →
      TelRel sig ι n (fun m _ => levelRel sig ι m) s
        ((c.fields hI.inst).nestInAt (Nest.marks decl.names (leaf X₂)) (Nesting.ofArgs νs₂))
        (c.fieldsAt hI.inst hI'.levelSubst as')
        (decl.nestFieldsRelAt sig ι hI.toAsMany n s (Nest.marks decl.names (leaf X₂))
          (Nesting.ofArgs νs₂) c B₂)) ∧
    decl.nestFieldsRelAt sig ι hI.toAsMany n s (Nest.marks decl.names (leaf X₁))
      (Nesting.ofArgs νs₁) c
        B₁ =
      decl.nestFieldsRelAt sig ι hI.toAsMany n s (Nest.marks decl.names (leaf X₂))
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
  have hsort : ∀ D' ∈ decl.names, ∀ σ : Subst 0 [] decl.scope,
      ∃ k, (((decl.blockInstance hI.inst D' (.identity decl.scope)).atLevels
        fun x => (hI.levelSubst x).closedValue).subst σ).IsTypeOfSort sig s k :=
    fun D' hD' σ => hs ▸ ⟨_, decl.blockInstance_isTypeOfSort hdecl hI.inst hD' _ _ σ⟩
  obtain ⟨S, hS₁, hS₂⟩ := hfin (leaf X₁) (leaf X₂)
    (fun D' hD' cs₁ cs₂ hcs _ _ => by
      have e := hleaf X₁ X₂ D' _ _ fun B₁' B₂' e₁ e₂ a => hX D' B₁' B₂' ⟨cs₁, cs₂, hcs, e₁, e₂⟩ a
      exact ⟨_, .direct (hsort D' hD' _), e ▸ .direct (hsort D' hD' _)⟩)
    T' hT' c hc bs₁ bs₂ hE (hm X₁) (hm X₂) (Nesting.ofArgs_rel₃ h₁) (Nesting.ofArgs_rel₃ h₂)
  rw [Telescope.nestInAt_atLevels] at hS₁ hS₂
  have side : ∀ {a' : InstanceArgs 0 [] decl.scope} {bs : Args 0 [] decl.varyingParams}
      {νs : List (Nest NestLeaf)} (_ : Nest.ListRel₃ (fun a _ _ => Term.LevelInvariant a) νs νs νs)
      (X : Family (Term 0 []) α) {B : Term 0 []},
      Term.LevelEquiv (((decl.blockInstance hI.inst T'.name (.identity decl.scope)).atLevels
        fun x => (hI.levelSubst x).closedValue).subst
          ((a'.uniform decl.varying).withVarying bs).toSubst) B →
      TelRel sig ι n (fun m _ => levelRel sig ι m) s
        ((c.fields hI.inst).nestInAt (Nest.marks decl.names (leaf X)) (Nesting.ofArgs νs))
        (((c.fields hI.inst).atLevels fun x => (hI.levelSubst x).closedValue).subst
          ((a'.uniform decl.varying).withVarying bs).toSubst) S →
      ∀ (ls' : List (Level 0)) (hI' : decl.AsMany qs ls' ps)
        (as' : InstanceArgs 0 [] decl.scope), B = .inst T'.name qs ls' ps as' →
      TelRel sig ι n (fun m _ => levelRel sig ι m) s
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
    exact TelRel.levelEquiv hd (levelRel_levelInvariant_lt hd n) hS hΘ
      (Telescope.nestInAt_rel₃
        (r := fun (x y _ : NestLeaf) => ∀ B B', Term.LevelEquiv B B' → x B = y B')
        (Nest.marks_rel₃ _ fun D _ _ hB => hinv X D _ _ hB)
        (Nesting.ofArgs_rel₃ (Nest.ListRel₃.diagonal (fun _ ha B B' hB => ha B B' hB) hνs)) _)
  have hF : ∀ {a' : InstanceArgs 0 [] decl.scope} {bs : Args 0 [] decl.varyingParams}
      {νs : List (Nest NestLeaf)} (_ : Nest.ListRel₃ (fun a _ _ => Term.LevelInvariant a) νs νs νs)
      (X : Family (Term 0 []) α) {B : Term 0 []},
      Term.LevelEquiv (((decl.blockInstance hI.inst T'.name (.identity decl.scope)).atLevels
        fun x => (hI.levelSubst x).closedValue).subst
          ((a'.uniform decl.varying).withVarying bs).toSubst) B →
      TelRel sig ι n (fun m _ => levelRel sig ι m) s
        ((c.fields hI.inst).nestInAt (Nest.marks decl.names (leaf X)) (Nesting.ofArgs νs))
        (((c.fields hI.inst).atLevels fun x => (hI.levelSubst x).closedValue).subst
          ((a'.uniform decl.varying).withVarying bs).toSubst) S →
      decl.nestFieldsRelAt sig ι hI.toAsMany n s (Nest.marks decl.names (leaf X))
        (Nesting.ofArgs νs) c B =
        S := by
    intro a' bs νs hνs X B hb hS
    obtain ⟨ls', as', rfl, hls, -⟩ := decl.blockInstance_atLevels_subst_inv hI hb
    have hI' := hI.levelEquiv hls
    exact TypeDeclaration.nestFieldsRelAt_eq hd hI' (side hνs X hb hS ls' hI' as' rfl)
  refine ⟨fun ls' hI' as' e => ?_, fun ls' hI' as' e => ?_, ?_⟩
  · rw [hF h₁ X₁ hb₁ hS₁]
    exact side h₁ X₁ hb₁ hS₁ ls' hI' as' e
  · rw [hF h₂ X₂ hb₂ hS₂]
    exact side h₂ X₂ hb₂ hS₂ ls' hI' as' e
  · rw [hF h₁ X₁ hb₁ hS₁, hF h₂ X₂ hb₂ hS₂]

/-- The premises of the clauses of a data type at a nesting on each side of a reading, for the
relation of each side between the instances: the fields of the constructors are read at each
instance of its support, read the family on the support only, and have the same equality at two
instances that it relates. -/
theorem TypeDeclaration.nestFieldsRelAt_sides (hd : sig.Distinct) {decl : TypeDeclaration}
    (hdecl : .typeDeclaration decl ∈ sig) {qs : List Quality} {ls : List (Level 0)}
    {ps : List Grade} (hI : decl.AsMany qs ls ps) {n : Nat} {s : Quality}
    (hs : s = (decl.sort hI.inst).quality) {as₁ as₂ as₁' as₂' : InstanceArgs 0 [] decl.scope}
    (hctx : ValidCtx₀ sig ι
      ((decl.params hI.inst).atLevels fun x => (hI.levelSubst x).closedValue))
    (hargs : EqSubst sig ι ((decl.params hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
      ((as₁.uniform decl.varying).withVarying (as₁'.varying decl.varying)).toSubst
      ((as₂.uniform decl.varying).withVarying (as₂'.varying decl.varying)).toSubst)
    {νs₁ νs₂ : List (Nest NestLeaf)} (hνs₁ : Nest.All Term.LevelInvariant (.inst νs₁))
    (hνs₂ : Nest.All Term.LevelInvariant (.inst νs₂))
    (hfin : ∀ m₁ m₂ : Name → NestLeaf,
      (∀ D' ∈ decl.names, ∀ bs₁ bs₂ : Args 0 [] decl.varyingParams,
        EqSubst sig ι ((decl.params hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
          ((as₁.uniform decl.varying).withVarying bs₁).toSubst
          ((as₂.uniform decl.varying).withVarying bs₂).toSubst →
        NestReads sig ι n s (.direct (m₁ D')) (.direct (m₂ D'))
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
        NestTelReads sig ι n s (Nest.marks decl.names m₁) (Nest.marks decl.names m₂)
          (Nesting.ofArgs νs₁) (Nesting.ofArgs νs₂)
          ((c.fields hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
          ((as₁'.uniform decl.varying).withVarying bs₁).toSubst
          ((as₂'.uniform decl.varying).withVarying bs₂).toSubst)
    {α : Type} {leaf : Family (Term 0 []) α → Name → NestLeaf}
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
      TelRel sig ι n (fun m _ => levelRel sig ι m) s
        ((c.fields hI.inst).nestInAt (Nest.marks decl.names (leaf X)) (Nesting.ofArgs νs₁))
        (c.fieldsAt hI.inst hI'.levelSubst as')
        (decl.nestFieldsRelAt sig ι hI.toAsMany n s (Nest.marks decl.names (leaf X))
          (Nesting.ofArgs νs₁)
          c (.inst T'.name qs ls' ps as'))) ∧
    DataType.BlockRestricts decl.dataTypes (decl.varyingRel sig ι hI as₁ as₁' as₁ as₁')
      (fun X => decl.nestFieldsRelAt sig ι hI.toAsMany n s (Nest.marks decl.names (leaf X))
        (Nesting.ofArgs νs₁)) ∧
    DataType.BlockBisim decl.dataTypes (decl.varyingRel sig ι hI as₁ as₁' as₁ as₁')
      (fun X => decl.nestFieldsRelAt sig ι hI.toAsMany n s (Nest.marks decl.names (leaf X))
        (Nesting.ofArgs νs₁)) ∧
    (∀ X : Family (Term 0 []) α,
      X.Respects (decl.varyingRel sig ι hI as₂ as₂' as₂ as₂') →
      ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors, ∀ (ls' : List (Level 0))
        (hI' : decl.AsMany qs ls' ps) (as' : InstanceArgs 0 [] decl.scope),
      decl.varyingRel sig ι hI as₂ as₂' as₂ as₂' T'.name (.inst T'.name qs ls' ps as')
        (.inst T'.name qs ls' ps as') →
      TelRel sig ι n (fun m _ => levelRel sig ι m) s
        ((c.fields hI.inst).nestInAt (Nest.marks decl.names (leaf X)) (Nesting.ofArgs νs₂))
        (c.fieldsAt hI.inst hI'.levelSubst as')
        (decl.nestFieldsRelAt sig ι hI.toAsMany n s (Nest.marks decl.names (leaf X))
          (Nesting.ofArgs νs₂)
          c (.inst T'.name qs ls' ps as'))) ∧
    DataType.BlockRestricts decl.dataTypes (decl.varyingRel sig ι hI as₂ as₂' as₂ as₂')
      (fun X => decl.nestFieldsRelAt sig ι hI.toAsMany n s (Nest.marks decl.names (leaf X))
        (Nesting.ofArgs νs₂)) ∧
    DataType.BlockBisim decl.dataTypes (decl.varyingRel sig ι hI as₂ as₂' as₂ as₂')
      (fun X => decl.nestFieldsRelAt sig ι hI.toAsMany n s (Nest.marks decl.names (leaf X))
        (Nesting.ofArgs νs₂)) := by
  have hM := decl.varyingRel_matches hctx as₁ as₁' as₂ as₂'
  have hP₁ := (decl.varyingRel_indexData hctx as₁ as₁').isPer
  have hP₂ := (decl.varyingRel_indexData hctx as₂ as₂').isPer
  have hu₁ := (EqSubst.split_varying decl.varying _ hargs).1
  have hu₂ := (EqSubst.split_varying decl.varying _ (hargs.symm hctx)).1
  simp only [InstanceArgs.uniform_withVarying] at hu₁ hu₂
  have pair := fun {X₁ X₂ : Family (Term 0 []) α} hX {T'} hT' {c} hc {B₁ B₂} hB =>
    TypeDeclaration.nestFieldsRelAt_across hd hdecl hI hs hνs₁ hνs₂ hfin hinv hleaf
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
  refine ⟨fun X hX T' hT' c hc ls' hI' as' hA => ?_, fun X hX T' hT' c hc A hA ts us => ?_,
    fun X hX T' hT' c hc A A' hA ts us => ?_, fun X hX T' hT' c hc ls' hI' as' hA => ?_,
    fun X hX T' hT' c hc A hA ts us => ?_, fun X hX T' hT' c hc A A' hA ts us => ?_⟩
  · obtain ⟨C, hC⟩ := ex₁ hA
    exact (pair (to₂ X hX) hT' hc hC).1 ls' hI' as' rfl
  · obtain ⟨C, hC⟩ := ex₁ hA
    simp only []
    rw [(pair (to₂ X hX) hT' hc hC).2.2, (pair (to₂ _ (hX.restrict hP₁)) hT' hc hC).2.2,
      Family.across_restrict hM]
  · obtain ⟨C, hC⟩ := ex₁ ((hP₁ _).left hA)
    have hC' := (hM _ _ _ hC A' C).2.2 hA ((hM _ _ _ hC A C).2.1 hC)
    simp only []
    rw [(pair (to₂ X hX) hT' hc hC).2.2, (pair (to₂ X hX) hT' hc hC').2.2]
  · obtain ⟨B, hB⟩ := ex₂ hA
    exact (pair (to₁ X hX) hT' hc hB).2.1 ls' hI' as' rfl
  · obtain ⟨B, hB⟩ := ex₂ hA
    simp only []
    rw [← (pair (to₁ X hX) hT' hc hB).2.2, ← (pair (to₁ _ (hX.restrict hP₂)) hT' hc hB).2.2,
      Family.across_restrict hM.symm]
  · obtain ⟨B, hB⟩ := ex₂ ((hP₂ _).left hA)
    have hB' := (hM _ _ _ hB B A').2.2 ((hM _ _ _ hB B A).1 hB) hA
    simp only []
    rw [← (pair (to₁ X hX) hT' hc hB).2.2, ← (pair (to₁ X hX) hT' hc hB').2.2]

/-! ## Destructors of a Codata Type Read at Two Nestings

The graph reads the destructors of a codata type, whose recursive destructors return instances of
the type itself, at the nestings of the arguments of an instance, on each side of the reading, and
gives them the same equality at two instances that the relation across the sides relates, for two
families of the recursive destructors that are the same there. -/

/-- The equality of the observations by the destructors of the codata type `T` of a block at a
closed instance `A`, which the graph of the sort of the quality `s` at the level `n` gives its
destructors at the levels and the arguments of `A`, read at the nestings that the marks `mark` and
the nestings `ν` of the parameters give them. -/
def TypeDeclaration.nestDesRelAt (sig : Signature) (ι : Interpretation) (decl : TypeDeclaration)
    {qs : List Quality} {ps : List Grade} (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (n : Nat) (s : Quality) (mark : Name → Option NestLeaf) (ν : Nesting NestLeaf decl.scope)
    (T : CodataType decl.sorts decl.grades decl.levels decl.scope) : Term 0 [] → ObsRel :=
  Math.Rel₂.ofGraph fun A S => ∃ (D : Name) (ls' : List (Level 0))
    (hI' : decl.AsMany qs ls' ps) (as' : InstanceArgs 0 [] decl.scope),
    A = .inst D qs ls' ps as' ∧
    NestDesRel sig ι n (fun m _ => levelRel sig ι m) s mark @ν
      ((T.body hqp.inst).substLevels hI'.levelSubst) as'.toSubst S

theorem TypeDeclaration.nestDesRelAt_eq (hd : sig.Distinct) {decl : TypeDeclaration}
    {qs : List Quality} {ps : List Grade} {hqp : Instance.AsMany decl.sorts decl.grades qs ps}
    {n : Nat} {s : Quality} {mark : Name → Option NestLeaf} {ν : Nesting NestLeaf decl.scope}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {D : Name}
    {ls' : List (Level 0)} (hI' : decl.AsMany qs ls' ps) {as' : InstanceArgs 0 [] decl.scope}
    {S : ObsRel}
    (h : NestDesRel sig ι n (fun m _ => levelRel sig ι m) s mark @ν
      ((T.body hqp.inst).substLevels hI'.levelSubst) as'.toSubst S) :
    decl.nestDesRelAt sig ι hqp n s mark @ν T (.inst D qs ls' ps as') = S :=
  Math.Rel₂.ofGraph_eq ⟨D, ls', hI', as', rfl, h⟩ fun _ ⟨_, _, _, _, hA, h'⟩ => by
    cases hA
    exact NestDesRel.unique hd (levelRel_isPer_lt hd _) h' _ _ h

/-- The destructors of the codata type `T`, which the graph reads at two nestings of the arguments
`ā₁'` and `ā₂'` of an instance, whatever the relations at the types of its block whose names satisfy
`S` that the graph reads with the same equality, are read at two instances of `T` that the relation
across the two sides relates with the same equality, for two families of the instances of these
types that are the same at two instances that it relates. -/
theorem TypeDeclaration.nestDesRelAt_across (hd : sig.Distinct) {decl : TypeDeclaration}
    {D : Name} {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) {qs : List Quality} {ls : List (Level 0)}
    {ps : List Grade} (hI : decl.AsMany qs ls ps) {S : Name → Prop} {n : Nat} {s : Quality}
    (hs : s = (decl.sort hI.inst).quality) {as₁ as₂ as₁' as₂' : InstanceArgs 0 [] decl.scope}
    {νs₁ νs₂ : List (Nest NestLeaf)} (hνs₁ : Nest.All Term.LevelInvariant (.inst νs₁))
    (hνs₂ : Nest.All Term.LevelInvariant (.inst νs₂))
    (hfin : ∀ m₁ m₂ : Name → NestLeaf,
      (∀ D' ∈ decl.names, S D' → ∀ bs₁ bs₂ : Args 0 [] decl.varyingParams,
        EqSubst sig ι ((decl.params hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
          ((as₁.uniform decl.varying).withVarying bs₁).toSubst
          ((as₂.uniform decl.varying).withVarying bs₂).toSubst →
        NestReads sig ι n s (.direct (m₁ D')) (.direct (m₂ D'))
          (((decl.blockInstance hI.inst D' (.identity decl.scope)).atLevels
            fun x => (hI.levelSubst x).closedValue).subst
            ((as₁'.uniform decl.varying).withVarying bs₁).toSubst)
          (((decl.blockInstance hI.inst D' (.identity decl.scope)).atLevels
            fun x => (hI.levelSubst x).closedValue).subst
            ((as₂'.uniform decl.varying).withVarying bs₂).toSubst)) →
      ∀ bs₁ bs₂ : Args 0 [] decl.varyingParams,
        EqSubst sig ι ((decl.params hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
          ((as₁.uniform decl.varying).withVarying bs₁).toSubst
          ((as₂.uniform decl.varying).withVarying bs₂).toSubst →
        NestDesReads sig ι n s (Nest.marks decl.names m₁) (Nest.marks decl.names m₂)
          (Nesting.ofArgs νs₁) (Nesting.ofArgs νs₂)
          ((T.body hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
          ((as₁'.uniform decl.varying).withVarying bs₁).toSubst
          ((as₂'.uniform decl.varying).withVarying bs₂).toSubst)
    {α : Type} {leaf : Family (Term 0 []) α → Name → NestLeaf}
    (hinv : ∀ X D, Term.LevelInvariant (leaf X D))
    (hleaf : ∀ (X₁ X₂ : Family (Term 0 []) α) (D : Name) (B₁ B₂ : Term 0 []),
      (∀ B₁' B₂', Term.LevelEquiv B₁ B₁' → Term.LevelEquiv B₂ B₂' → ∀ a,
        X₁ D B₁' a ↔ X₂ D B₂' a) → leaf X₁ D B₁ = leaf X₂ D B₂)
    {X₁ X₂ : Family (Term 0 []) α}
    (hX : ∀ D', S D' → ∀ b c, decl.varyingRel sig ι hI as₁ as₁' as₂ as₂' D' b c → ∀ a,
      X₁ D' b a ↔ X₂ D' c a)
    {B₁ B₂ : Term 0 []} (hB : decl.varyingRel sig ι hI as₁ as₁' as₂ as₂' D B₁ B₂) :
    (∀ (ls' : List (Level 0)) (hI' : decl.AsMany qs ls' ps) (as' : InstanceArgs 0 [] decl.scope),
      B₁ = .inst D qs ls' ps as' →
      NestDesRel sig ι n (fun m _ => levelRel sig ι m) s (Nest.marks decl.names (leaf X₁))
        (Nesting.ofArgs νs₁) ((T.body hI.inst).substLevels hI'.levelSubst) as'.toSubst
        (decl.nestDesRelAt sig ι hI.toAsMany n s (Nest.marks decl.names (leaf X₁))
          (Nesting.ofArgs νs₁) T B₁)) ∧
    (∀ (ls' : List (Level 0)) (hI' : decl.AsMany qs ls' ps) (as' : InstanceArgs 0 [] decl.scope),
      B₂ = .inst D qs ls' ps as' →
      NestDesRel sig ι n (fun m _ => levelRel sig ι m) s (Nest.marks decl.names (leaf X₂))
        (Nesting.ofArgs νs₂) ((T.body hI.inst).substLevels hI'.levelSubst) as'.toSubst
        (decl.nestDesRelAt sig ι hI.toAsMany n s (Nest.marks decl.names (leaf X₂))
          (Nesting.ofArgs νs₂) T B₂)) ∧
    decl.nestDesRelAt sig ι hI.toAsMany n s (Nest.marks decl.names (leaf X₁))
        (Nesting.ofArgs νs₁) T B₁ =
      decl.nestDesRelAt sig ι hI.toAsMany n s (Nest.marks decl.names (leaf X₂))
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
  have hsort : ∀ D' ∈ decl.names, ∀ σ : Subst 0 [] decl.scope,
      ∃ k, (((decl.blockInstance hI.inst D' (.identity decl.scope)).atLevels
        fun x => (hI.levelSubst x).closedValue).subst σ).IsTypeOfSort sig s k :=
    fun D' hD' σ => hs ▸ ⟨_, decl.blockInstance_isTypeOfSort h.1 hI.inst hD' _ _ σ⟩
  obtain ⟨G, hS₁, hS₂⟩ := hfin (leaf X₁) (leaf X₂)
    (fun D' hD' hSD cs₁ cs₂ hcs _ _ => by
      have e := hleaf X₁ X₂ D' _ _ fun B₁' B₂' e₁ e₂ a =>
        hX D' hSD B₁' B₂' ⟨cs₁, cs₂, hcs, e₁, e₂⟩ a
      exact ⟨_, .direct (hsort D' hD' _), e ▸ .direct (hsort D' hD' _)⟩)
    bs₁ bs₂ hE (hm X₁) (hm X₂) (Nesting.ofArgs_rel₃ h₁) (Nesting.ofArgs_rel₃ h₂)
  have side : ∀ {a' : InstanceArgs 0 [] decl.scope} {bs : Args 0 [] decl.varyingParams}
      {νs : List (Nest NestLeaf)} (_ : Nest.ListRel₃ (fun a _ _ => Term.LevelInvariant a) νs νs νs)
      (X : Family (Term 0 []) α) {B : Term 0 []},
      Term.LevelEquiv (((decl.blockInstance hI.inst D (.identity decl.scope)).atLevels
        fun x => (hI.levelSubst x).closedValue).subst
          ((a'.uniform decl.varying).withVarying bs).toSubst) B →
      NestDesRel sig ι n (fun m _ => levelRel sig ι m) s (Nest.marks decl.names (leaf X))
        (Nesting.ofArgs νs) ((T.body hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
        ((a'.uniform decl.varying).withVarying bs).toSubst G →
      ∀ (ls' : List (Level 0)) (hI' : decl.AsMany qs ls' ps)
        (as' : InstanceArgs 0 [] decl.scope), B = .inst D qs ls' ps as' →
      NestDesRel sig ι n (fun m _ => levelRel sig ι m) s (Nest.marks decl.names (leaf X))
        (Nesting.ofArgs νs) ((T.body hI.inst).substLevels hI'.levelSubst) as'.toSubst G := by
    intro a' bs νs hνs X B hb hS ls' hI' as' e
    subst e
    obtain ⟨_, _, he, hls, hσ⟩ := decl.blockInstance_atLevels_subst_inv hI hb
    obtain ⟨-, -, -, e₁, -, he⟩ := Term.inst.inj he
    subst e₁
    cases he
    exact NestDesRel.levelEquiv hd (levelRel_levelInvariant_lt hd n) hS
      (Destructors.substLevels_levelEquiv (fun i => Level.equivalence.trans
        (Level.ofNat_closedValue _) (hls.getFin hI.levels hI'.levels i)) _) hσ
      (Nest.marks_rel₃ _ fun D _ _ hB => hinv X D _ _ hB)
      fun e x => Nest.All.rel₃
        (r := fun (x y _ : NestLeaf) => ∀ B B', Term.LevelEquiv B B' → x B = y B')
        (fun _ ha => ha) (Nesting.ofArgs_rel₃ hνs e x)
  have hF : ∀ {a' : InstanceArgs 0 [] decl.scope} {bs : Args 0 [] decl.varyingParams}
      {νs : List (Nest NestLeaf)} (_ : Nest.ListRel₃ (fun a _ _ => Term.LevelInvariant a) νs νs νs)
      (X : Family (Term 0 []) α) {B : Term 0 []},
      Term.LevelEquiv (((decl.blockInstance hI.inst D (.identity decl.scope)).atLevels
        fun x => (hI.levelSubst x).closedValue).subst
          ((a'.uniform decl.varying).withVarying bs).toSubst) B →
      NestDesRel sig ι n (fun m _ => levelRel sig ι m) s (Nest.marks decl.names (leaf X))
        (Nesting.ofArgs νs) ((T.body hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
        ((a'.uniform decl.varying).withVarying bs).toSubst G →
      decl.nestDesRelAt sig ι hI.toAsMany n s (Nest.marks decl.names (leaf X))
        (Nesting.ofArgs νs) T B = G := by
    intro a' bs νs hνs X B hb hS
    obtain ⟨ls', as', rfl, hls, -⟩ := decl.blockInstance_atLevels_subst_inv hI hb
    have hI' := hI.levelEquiv hls
    exact TypeDeclaration.nestDesRelAt_eq hd hI' (side hνs X hb hS ls' hI' as' rfl)
  refine ⟨fun ls' hI' as' e => ?_, fun ls' hI' as' e => ?_, ?_⟩
  · rw [hF h₁ X₁ hb₁ hS₁]
    exact side h₁ X₁ hb₁ hS₁ ls' hI' as' e
  · rw [hF h₂ X₂ hb₂ hS₂]
    exact side h₂ X₂ hb₂ hS₂ ls' hI' as' e
  · rw [hF h₁ X₁ hb₁ hS₁, hF h₂ X₂ hb₂ hS₂]

/-- The premises of the clauses of a codata type at a nesting on each side of a reading, for the
relation of each side between the instances of the types of its block whose names satisfy `S`: the
destructors are read at each instance of its support, read the family on the support only, and have
the same equality at two instances that it relates, when the destructors of each of these types are
read whatever the relations at these types that the graph reads with the same equality. -/
theorem TypeDeclaration.nestDesRelAt_sides (hd : sig.Distinct) {decl : TypeDeclaration}
    (hdecl : .typeDeclaration decl ∈ sig) {S : Name → Prop} {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} (hI : decl.AsMany qs ls ps) {n : Nat} {s : Quality}
    (hs : s = (decl.sort hI.inst).quality) {as₁ as₂ as₁' as₂' : InstanceArgs 0 [] decl.scope}
    (hctx : ValidCtx₀ sig ι
      ((decl.params hI.inst).atLevels fun x => (hI.levelSubst x).closedValue))
    (hargs : EqSubst sig ι ((decl.params hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
      ((as₁.uniform decl.varying).withVarying (as₁'.varying decl.varying)).toSubst
      ((as₂.uniform decl.varying).withVarying (as₂'.varying decl.varying)).toSubst)
    {νs₁ νs₂ : List (Nest NestLeaf)} (hνs₁ : Nest.All Term.LevelInvariant (.inst νs₁))
    (hνs₂ : Nest.All Term.LevelInvariant (.inst νs₂))
    (hfin : ∀ m₁ m₂ : Name → NestLeaf,
      (∀ D' ∈ decl.names, S D' → ∀ bs₁ bs₂ : Args 0 [] decl.varyingParams,
        EqSubst sig ι ((decl.params hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
          ((as₁.uniform decl.varying).withVarying bs₁).toSubst
          ((as₂.uniform decl.varying).withVarying bs₂).toSubst →
        NestReads sig ι n s (.direct (m₁ D')) (.direct (m₂ D'))
          (((decl.blockInstance hI.inst D' (.identity decl.scope)).atLevels
            fun x => (hI.levelSubst x).closedValue).subst
            ((as₁'.uniform decl.varying).withVarying bs₁).toSubst)
          (((decl.blockInstance hI.inst D' (.identity decl.scope)).atLevels
            fun x => (hI.levelSubst x).closedValue).subst
            ((as₂'.uniform decl.varying).withVarying bs₂).toSubst)) →
      ∀ T ∈ decl.codataTypes, S T.name → ∀ bs₁ bs₂ : Args 0 [] decl.varyingParams,
        EqSubst sig ι ((decl.params hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
          ((as₁.uniform decl.varying).withVarying bs₁).toSubst
          ((as₂.uniform decl.varying).withVarying bs₂).toSubst →
        NestDesReads sig ι n s (Nest.marks decl.names m₁) (Nest.marks decl.names m₂)
          (Nesting.ofArgs νs₁) (Nesting.ofArgs νs₂)
          ((T.body hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
          ((as₁'.uniform decl.varying).withVarying bs₁).toSubst
          ((as₂'.uniform decl.varying).withVarying bs₂).toSubst)
    {α : Type} {leaf : Family (Term 0 []) α → Name → NestLeaf}
    (hinv : ∀ X D, Term.LevelInvariant (leaf X D))
    (hleaf : ∀ (X₁ X₂ : Family (Term 0 []) α) (D : Name) (B₁ B₂ : Term 0 []),
      (∀ B₁' B₂', Term.LevelEquiv B₁ B₁' → Term.LevelEquiv B₂ B₂' → ∀ a,
        X₁ D B₁' a ↔ X₂ D B₂' a) → leaf X₁ D B₁ = leaf X₂ D B₂) :
    (∀ X : Family (Term 0 []) α,
      X.Respects ((decl.varyingRel sig ι hI as₁ as₁' as₁ as₁').on S) →
      ∀ T' ∈ decl.codataTypes, ∀ (ls' : List (Level 0))
        (hI' : decl.AsMany qs ls' ps) (as' : InstanceArgs 0 [] decl.scope),
      (decl.varyingRel sig ι hI as₁ as₁' as₁ as₁').on S T'.name (.inst T'.name qs ls' ps as')
        (.inst T'.name qs ls' ps as') →
      NestDesRel sig ι n (fun m _ => levelRel sig ι m) s (Nest.marks decl.names (leaf X))
        (Nesting.ofArgs νs₁) ((T'.body hI.inst).substLevels hI'.levelSubst) as'.toSubst
        (decl.nestDesRelAt sig ι hI.toAsMany n s (Nest.marks decl.names (leaf X))
          (Nesting.ofArgs νs₁) T' (.inst T'.name qs ls' ps as'))) ∧
    CodataType.BlockRestricts decl.codataTypes
      ((decl.varyingRel sig ι hI as₁ as₁' as₁ as₁').on S)
      (fun X => decl.nestDesRelAt sig ι hI.toAsMany n s (Nest.marks decl.names (leaf X))
        (Nesting.ofArgs νs₁)) ∧
    CodataType.BlockBisim decl.codataTypes ((decl.varyingRel sig ι hI as₁ as₁' as₁ as₁').on S)
      (fun X => decl.nestDesRelAt sig ι hI.toAsMany n s (Nest.marks decl.names (leaf X))
        (Nesting.ofArgs νs₁)) ∧
    (∀ X : Family (Term 0 []) α,
      X.Respects ((decl.varyingRel sig ι hI as₂ as₂' as₂ as₂').on S) →
      ∀ T' ∈ decl.codataTypes, ∀ (ls' : List (Level 0))
        (hI' : decl.AsMany qs ls' ps) (as' : InstanceArgs 0 [] decl.scope),
      (decl.varyingRel sig ι hI as₂ as₂' as₂ as₂').on S T'.name (.inst T'.name qs ls' ps as')
        (.inst T'.name qs ls' ps as') →
      NestDesRel sig ι n (fun m _ => levelRel sig ι m) s (Nest.marks decl.names (leaf X))
        (Nesting.ofArgs νs₂) ((T'.body hI.inst).substLevels hI'.levelSubst) as'.toSubst
        (decl.nestDesRelAt sig ι hI.toAsMany n s (Nest.marks decl.names (leaf X))
          (Nesting.ofArgs νs₂) T' (.inst T'.name qs ls' ps as'))) ∧
    CodataType.BlockRestricts decl.codataTypes
      ((decl.varyingRel sig ι hI as₂ as₂' as₂ as₂').on S)
      (fun X => decl.nestDesRelAt sig ι hI.toAsMany n s (Nest.marks decl.names (leaf X))
        (Nesting.ofArgs νs₂)) ∧
    CodataType.BlockBisim decl.codataTypes ((decl.varyingRel sig ι hI as₂ as₂' as₂ as₂').on S)
      (fun X => decl.nestDesRelAt sig ι hI.toAsMany n s (Nest.marks decl.names (leaf X))
        (Nesting.ofArgs νs₂)) := by
  have hM := (decl.varyingRel_matches hctx as₁ as₁' as₂ as₂').on S
  have hP₁ := IndexRel.on_isPer (decl.varyingRel_indexData hctx as₁ as₁').isPer S
  have hP₂ := IndexRel.on_isPer (decl.varyingRel_indexData hctx as₂ as₂').isPer S
  have hu₁ := (EqSubst.split_varying decl.varying _ hargs).1
  have hu₂ := (EqSubst.split_varying decl.varying _ (hargs.symm hctx)).1
  simp only [InstanceArgs.uniform_withVarying] at hu₁ hu₂
  have pair := fun {X₁ X₂ : Family (Term 0 []) α} hX
      {T' : CodataType decl.sorts decl.grades decl.levels decl.scope} hT' hS {B₁ B₂} hB =>
    TypeDeclaration.nestDesRelAt_across hd ⟨hdecl, hT', rfl⟩ hI hs hνs₁ hνs₂
      (fun m₁ m₂ h => hfin m₁ m₂ h T' hT' hS) hinv hleaf (X₁ := X₁) (X₂ := X₂) hX (B₁ := B₁)
      (B₂ := B₂) hB
  -- The family across the relation on the other side, from each side.
  have to₂ : ∀ X : Family (Term 0 []) α,
      X.Respects ((decl.varyingRel sig ι hI as₁ as₁' as₁ as₁').on S) →
      ∀ D', S D' → ∀ b c, decl.varyingRel sig ι hI as₁ as₁' as₂ as₂' D' b c → ∀ a,
        X D' b a ↔ X.across ((decl.varyingRel sig ι hI as₁ as₁' as₂ as₂').on S) D' c a :=
    fun X hX _ hS _ _ h a => hX.across_iff hM ⟨hS, h⟩ a
  have to₁ : ∀ X : Family (Term 0 []) α,
      X.Respects ((decl.varyingRel sig ι hI as₂ as₂' as₂ as₂').on S) →
      ∀ D', S D' → ∀ b c, decl.varyingRel sig ι hI as₁ as₁' as₂ as₂' D' b c → ∀ a,
        X.across (fun D' c b => (decl.varyingRel sig ι hI as₁ as₁' as₂ as₂').on S D' b c) D' b a ↔
          X D' c a :=
    fun X hX _ hS _ _ h a => (hX.across_iff hM.symm ⟨hS, h⟩ a).symm
  have ex₁ : ∀ {D B}, decl.varyingRel sig ι hI as₁ as₁' as₁ as₁' D B B →
      ∃ C, decl.varyingRel sig ι hI as₁ as₁' as₂ as₂' D B C :=
    fun h => decl.varyingRel_exists hctx hu₁ h
  have ex₂ : ∀ {D C}, decl.varyingRel sig ι hI as₂ as₂' as₂ as₂' D C C →
      ∃ B, decl.varyingRel sig ι hI as₁ as₁' as₂ as₂' D B C :=
    fun h => let ⟨B, hB⟩ := decl.varyingRel_exists hctx hu₂ h; ⟨B, hB.swap hctx⟩
  refine ⟨fun X hX T' hT' ls' hI' as' hA => ?_, fun X hX T' hT' A hA o₁ o₂ => ?_,
    fun X hX T' hT' A A' hA o₁ o₂ => ?_, fun X hX T' hT' ls' hI' as' hA => ?_,
    fun X hX T' hT' A hA o₁ o₂ => ?_, fun X hX T' hT' A A' hA o₁ o₂ => ?_⟩
  · obtain ⟨hS, hA⟩ := hA
    obtain ⟨C, hC⟩ := ex₁ hA
    exact (pair (to₂ X hX) hT' hS hC).1 ls' hI' as' rfl
  · obtain ⟨hS, hA⟩ := hA
    obtain ⟨C, hC⟩ := ex₁ hA
    simp only []
    rw [(pair (to₂ X hX) hT' hS hC).2.2, (pair (to₂ _ (hX.restrict hP₁)) hT' hS hC).2.2,
      Family.across_restrict hM]
  · obtain ⟨hS, hA⟩ := hA
    obtain ⟨C, hC⟩ := ex₁ ((hP₁ _).left ⟨hS, hA⟩).2
    have hC' := ((hM _ _ _ ⟨hS, hC⟩ A' C).2.2 ⟨hS, hA⟩ ((hM _ _ _ ⟨hS, hC⟩ A C).2.1
      ⟨hS, hC⟩)).2
    simp only []
    rw [(pair (to₂ X hX) hT' hS hC).2.2, (pair (to₂ X hX) hT' hS hC').2.2]
  · obtain ⟨hS, hA⟩ := hA
    obtain ⟨B, hB⟩ := ex₂ hA
    exact (pair (to₁ X hX) hT' hS hB).2.1 ls' hI' as' rfl
  · obtain ⟨hS, hA⟩ := hA
    obtain ⟨B, hB⟩ := ex₂ hA
    simp only []
    rw [← (pair (to₁ X hX) hT' hS hB).2.2, ← (pair (to₁ _ (hX.restrict hP₂)) hT' hS hB).2.2,
      Family.across_restrict hM.symm]
  · obtain ⟨hS, hA⟩ := hA
    obtain ⟨B, hB⟩ := ex₂ ((hP₂ _).left ⟨hS, hA⟩).2
    have hB' := ((hM _ _ _ ⟨hS, hB⟩ B A').2.2 ((hM _ _ _ ⟨hS, hB⟩ B A).1 ⟨hS, hB⟩)
      ⟨hS, hA⟩).2
    simp only []
    rw [← (pair (to₁ X hX) hT' hS hB).2.2, ← (pair (to₁ X hX) hT' hS hB').2.2]

/-! ## Reading of the Equality

A type that is strictly positive in variables is read by the graph at any closed types given for
these variables, when the graph reads them at their nestings.
The equality of its terms is then the same at two substitutions, as the meaning of a nested field of
a block asks, whatever the relations given at its positions. -/

/-- The graph of the nestings at the level `n` reads equal types of a sort that bounds no sort above
this level without position, with the same equality. -/
theorem NestReads.plain {n : Nat} {κ κ₁ : Universe 0} {A₁ A₂ : Term 0 []}
    (hn : κ.level.closedValue ≤ n) (hκ : κ₁ ≼ κ) (h : ValidEqTerm₀ sig ι A₁ A₂ (.sort κ₁)) :
    NestReads sig ι n κ.quality .plain .plain A₁ A₂ := fun _ _ => by
  obtain ⟨w₁, w₂, F, hc₁, hc₂, hF₁, hF₂, -⟩ :=
    h.fieldRel hκ.1 (Nat.le_trans (hκ.2 Fin.elim0) hn)
  exact ⟨F, .plain hc₁ hF₁, .plain hc₂ hF₂⟩

/-- The reading of the graph of the nestings of the equality at the level `n`. -/
def nestReading (sig : Signature) (ι : Interpretation) (hd : sig.Distinct) (n : Nat) :
    Reading sig ι NestLeaf Quality where
  rd _ := NestReads sig ι n
  dr _ := NestDesReads sig ι n
  ok := NestReadsOk n
  plain := fun ⟨hn, hs⟩ h => hs ▸ .plain hn (Universe.preorder.refl _) h
  nil := fun _ _ _ _ => ⟨fun _ _ => True, .nil, .nil⟩
  plain_head := NestDesRel.of_plain_head hd
  nested_head := NestDesRel.of_nested_head hd
  blk κ Y₁ Y₂ := NestReads sig ι n κ.quality (.direct Y₁) (.direct Y₂)
  direct := fun ⟨_, hs⟩ h => hs ▸ h
  ok_of_plain := fun ⟨hn, _⟩ hq hA _ h => ⟨hn, (h.quality_of_univ hq hA).trans hq.symm⟩
  inst := by
    intro s _ decl D T qs ls ps as₁ as₂ as₁' as₂' νs₁ νs₂ hT hI _ _ _ hadm hctx hargs hr
    obtain ⟨FE, hrE, -⟩ := hr .plain .plain
    cases hrE with
    | plain hc hF =>
      cases Computesι.det hd (Whnf.inst D qs _ ps _).computes hc
      obtain ⟨hn, hs⟩ := FieldRel.codata_inv hd hT hI hF
      refine ⟨(decl.sort hI.inst).quality,
        ⟨Nat.le_trans (Nat.le_of_eq (decl.sort_atLevels_closedValue hI)) hn, rfl⟩,
        fun hfin hν₁ hν₂ => ?_⟩
      rw [show ((decl.sort hI.inst).atLevels fun x => (hI.levelSubst x).closedValue).quality =
        (decl.sort hI.inst).quality from rfl] at hfin
      have hSD : decl.Reaches hI.inst D D := .refl
      generalize decl.Reaches hI.inst D = S at hfin hSD
      have hM := (decl.varyingRel_matches hctx as₁ as₁' as₂ as₂').on S
      have hE₁ := (decl.varyingRel_indexData hctx as₁ as₁').on S
      have hE₂ := (decl.varyingRel_indexData hctx as₂ as₂').on S
      have hinst : ∀ a : InstanceArgs 0 [] decl.scope, Term.LevelEquiv
          (((decl.blockInstance hI.inst D (.identity decl.scope)).atLevels
            fun x => (hI.levelSubst x).closedValue).subst
            ((a.uniform decl.varying).withVarying (a.varying decl.varying)).toSubst)
          (.inst D qs ls ps a) := fun a => by
        rw [InstanceArgs.withVarying_split]
        exact decl.blockInstance_atLevels_subst hI a D
      have hRA : (decl.varyingRel sig ι hI as₁ as₁' as₂ as₂').on S D (.inst D qs ls ps as₁')
          (.inst D qs ls ps as₂') := ⟨hSD, _, _, hargs, hinst as₁', hinst as₂'⟩
      have hA₁ := (hM _ _ _ hRA _ (.inst D qs ls ps as₂')).1 hRA
      have hA₂ := (hM _ _ _ hRA (.inst D qs ls ps as₁') _).2.1 hRA
      have hmono : ∀ {α : Type} {leaf : Family (Term 0 []) α → Name → NestLeaf}
          {as₀ as₀' : InstanceArgs 0 [] decl.scope} {νs : List (Nest NestLeaf)} {q : Quality},
          (∀ X Y : Family (Term 0 []) α, (∀ D b a, X D b a → Y D b a) →
            ∀ D A t u, leaf X D A t u → leaf Y D A t u) →
          (∀ X : Family (Term 0 []) α,
            X.Respects ((decl.varyingRel sig ι hI as₀ as₀' as₀ as₀').on S) →
            ∀ T' ∈ decl.codataTypes, ∀ (ls' : List (Level 0))
              (hI' : decl.AsMany qs ls' ps) (as' : InstanceArgs 0 [] decl.scope),
            (decl.varyingRel sig ι hI as₀ as₀' as₀ as₀').on S T'.name
              (.inst T'.name qs ls' ps as') (.inst T'.name qs ls' ps as') →
            NestDesRel sig ι n (fun m _ => levelRel sig ι m) q (Nest.marks decl.names (leaf X))
              (Nesting.ofArgs νs) ((T'.body hI.inst).substLevels hI'.levelSubst) as'.toSubst
              (decl.nestDesRelAt sig ι hI.toAsMany n q (Nest.marks decl.names (leaf X))
                (Nesting.ofArgs νs) T' (.inst T'.name qs ls' ps as'))) →
          CodataType.BlockRestricts decl.codataTypes
            ((decl.varyingRel sig ι hI as₀ as₀' as₀ as₀').on S)
            (fun X => decl.nestDesRelAt sig ι hI.toAsMany n q (Nest.marks decl.names (leaf X))
              (Nesting.ofArgs νs)) →
          CodataType.BlockMono decl.codataTypes
            ((decl.varyingRel sig ι hI as₀ as₀' as₀ as₀').on S)
            (fun X => decl.nestDesRelAt sig ι hI.toAsMany n q (Nest.marks decl.names (leaf X))
              (Nesting.ofArgs νs)) := fun hleaf hS hr =>
        CodataType.BlockMono.of_restrict ((decl.varyingRel_indexData hctx _ _).on S).isPer hr
          fun X Y hX hY hXY T' hT' A hA o₁ o₂ h => by
            obtain ⟨ls', hI', as', rfl⟩ := ((decl.varyingRel_indexData hctx _ _).on S).inst hI hA
            exact NestDesRel.mono hd (levelRel_isPer_lt hd n) (hS X hX T' hT' ls' hI' as' hA) _ _
              _ _ (hS Y hY T' hT' ls' hI' as' hA)
              (Nest.marks_rel₃ _ fun D => hleaf X Y hXY D)
              (fun _ x => Nest.rel₃_refl (fun _ _ _ _ h => h) _) o₁ o₂ h
      have key : ∀ {α : Type} {leaf : Family (Term 0 []) α → Name → NestLeaf} {q : Quality},
          q = (decl.sort hI.inst).quality → (∀ X D, Term.LevelInvariant (leaf X D)) →
          (∀ (X₁ X₂ : Family (Term 0 []) α) (D : Name) (B₁ B₂ : Term 0 []),
            (∀ B₁' B₂', Term.LevelEquiv B₁ B₁' → Term.LevelEquiv B₂ B₂' → ∀ a,
              X₁ D B₁' a ↔ X₂ D B₂' a) → leaf X₁ D B₁ = leaf X₂ D B₂) →
          ∀ X₁ X₂ : Family (Term 0 []) α,
          (∀ D' b c, (decl.varyingRel sig ι hI as₁ as₁' as₂ as₂').on S D' b c → ∀ a,
            X₁ D' b a ↔ X₂ D' c a) →
          ∀ T' ∈ decl.codataTypes, ∀ D' b c,
            (decl.varyingRel sig ι hI as₁ as₁' as₂ as₂').on S D' b c → T'.name = D' →
          decl.nestDesRelAt sig ι hI.toAsMany n q (Nest.marks decl.names (leaf X₁))
              (Nesting.ofArgs νs₁) T' b =
            decl.nestDesRelAt sig ι hI.toAsMany n q (Nest.marks decl.names (leaf X₂))
              (Nesting.ofArgs νs₂) T' c := by
        intro α leaf q hq hinv hleaf X₁ X₂ hX T' hT' D' b c ⟨hS, hbc⟩ e
        subst D'
        subst q
        exact (TypeDeclaration.nestDesRelAt_across hd ⟨hT.1, hT', rfl⟩ hI rfl hν₁ hν₂
          (fun m₁ m₂ h => hfin m₁ m₂ h T' hT' hS) hinv hleaf
          (fun _ hS b c h a => hX _ b c ⟨hS, h⟩ a) hbc).2.2
      cases hκ : (decl.sort hI.inst).quality with
      | type =>
        rw [hκ] at hfin key
        have hinv : ∀ (X : BlockFamily) D, Term.LevelInvariant (X.leaf sig ι D) :=
          fun X D _ _ h => X.leaf_levelEquiv D h
        have hleaf : ∀ (X₁ X₂ : BlockFamily) (D : Name) (B₁ B₂ : Term 0 []),
            (∀ B₁' B₂', Term.LevelEquiv B₁ B₁' → Term.LevelEquiv B₂ B₂' → ∀ a,
              X₁ D B₁' a ↔ X₂ D B₂' a) → X₁.leaf sig ι D B₁ = X₂.leaf sig ι D B₂ :=
          fun X₁ X₂ D B₁ B₂ h => funext fun t => funext fun u => propext
            ⟨fun hx B₂' e₂ => (TermRel.computed_congr
                (fun v w => h B₁ B₂' (Term.LevelEquiv.refl _) e₂ (v, w)) t u).1
              (hx B₁ (Term.LevelEquiv.refl _)),
            fun hx B₁' e₁ => (TermRel.computed_congr
                (fun v w => h B₁' B₂ e₁ (Term.LevelEquiv.refl _) (v, w)) t u).2
              (hx B₂ (Term.LevelEquiv.refl _))⟩
        obtain ⟨hS₁, hr₁, hb₁, hS₂, hr₂, hb₂⟩ := TypeDeclaration.nestDesRelAt_sides hd hT.1
          hI hκ.symm hctx hargs hν₁ hν₂ hfin hinv hleaf
        have hleafm : ∀ X Y : BlockFamily, (∀ D b a, X D b a → Y D b a) →
            ∀ D A t u, X.leaf sig ι D A t u → Y.leaf sig ι D A t u :=
          fun X Y hXY D A t u h B hB => TermRel.computed_mono (fun v w => hXY D B (v, w)) (h B hB)
        have hm₁ := (hmono hleafm hS₁ hr₁).step (sig := sig)
        have hm₂ := (hmono hleafm hS₂ hr₂).step (sig := sig)
        have heq := fun v w => Family.gfp_iff_of_matches hE₁.isPer hE₂.isPer hM hm₁ hm₂
          (fun X₁ X₂ _ _ hX D' b c hbc a =>
            ⟨fun ⟨T', hT', e, h⟩ => ⟨T', hT', e, (congrArg (canonicalRel sig D' · a.1 a.2)
                (key rfl hinv hleaf X₁ X₂ hX T' hT' D' b c hbc e)).mp h⟩,
              fun ⟨T', hT', e, h⟩ => ⟨T', hT', e, (congrArg (canonicalRel sig D' · a.1 a.2)
                (key rfl hinv hleaf X₁ X₂ hX T' hT' D' b c hbc e)).mpr h⟩⟩)
          hRA (v, w)
        refine ⟨_, .codata hT hI rfl hadm (hs hκ) hκ hn _ hE₁ hA₁ _ hS₁ hr₁ hb₁ hm₁, ?_⟩
        have h₂ := NestRel.codata (s := s) (n := n) (below := fun m _ => levelRel sig ι m)
          (νs := νs₂) hT hI rfl hadm (hs hκ) hκ hn _ hE₂ hA₂ _ hS₂ hr₂ hb₂ hm₂
        rwa [show CodataType.blockRel sig decl.codataTypes _ _ D (.inst D qs ls ps as₂') =
            CodataType.blockRel sig decl.codataTypes _ _ D (.inst D qs ls ps as₁') from
          funext fun v => funext fun w => propext (heq v w).symm] at h₂
      | prop =>
        rw [hκ] at hfin key
        have hinv : ∀ (B : BlockTruths) D, Term.LevelInvariant (B.leaf D) :=
          fun B D _ _ h => B.leaf_levelEquiv D h
        have hleaf : ∀ (X₁ X₂ : BlockTruths) (D : Name) (B₁ B₂ : Term 0 []),
            (∀ B₁' B₂', Term.LevelEquiv B₁ B₁' → Term.LevelEquiv B₂ B₂' → ∀ a,
              X₁ D B₁' a ↔ X₂ D B₂' a) → X₁.leaf D B₁ = X₂.leaf D B₂ :=
          fun X₁ X₂ D B₁ B₂ h => funext fun _ => funext fun _ => propext
            ⟨fun hx B₂' e₂ => (h B₁ B₂' (Term.LevelEquiv.refl _) e₂ ()).1
              (hx B₁ (Term.LevelEquiv.refl _)),
            fun hx B₁' e₁ => (h B₁' B₂ e₁ (Term.LevelEquiv.refl _) ()).2
              (hx B₂ (Term.LevelEquiv.refl _))⟩
        obtain ⟨hS₁, hr₁, hb₁, hS₂, hr₂, hb₂⟩ := TypeDeclaration.nestDesRelAt_sides hd hT.1
          hI hκ.symm hctx hargs hν₁ hν₂ hfin hinv hleaf
        have hleafm : ∀ X Y : BlockTruths, (∀ D b a, X D b a → Y D b a) →
            ∀ D A t u, X.leaf D A t u → Y.leaf D A t u :=
          fun X Y hXY D A t u h C hC => hXY D C () (h C hC)
        have hm₁ := (hmono hleafm hS₁ hr₁).truthStep
        have hm₂ := (hmono hleafm hS₂ hr₂).truthStep
        have heq := Family.gfp_iff_of_matches hE₁.isPer hE₂.isPer hM hm₁ hm₂
          (fun X₁ X₂ _ _ hX D' b c hbc a =>
            ⟨fun ⟨T', hT', e, h⟩ => ⟨T', hT', e, (congrArg ObsRel.truth
                (key rfl hinv hleaf X₁ X₂ hX T' hT' D' b c hbc e)).mp h⟩,
              fun ⟨T', hT', e, h⟩ => ⟨T', hT', e, (congrArg ObsRel.truth
                (key rfl hinv hleaf X₁ X₂ hX T' hT' D' b c hbc e)).mpr h⟩⟩)
          hRA ()
        refine ⟨_, .codataProp hT hI rfl hadm hκ hn _ hE₁ hA₁ _ hS₁ hr₁ hb₁ hm₁, ?_⟩
        have h₂ := NestRel.codataProp (s := s) (n := n) (below := fun m _ => levelRel sig ι m)
          (νs := νs₂) hT hI rfl hadm hκ hn _ hE₂ hA₂ _ hS₂ hr₂ hb₂ hm₂
        rwa [show CodataType.blockTruth decl.codataTypes _ _ D (.inst D qs ls ps as₂') =
            CodataType.blockTruth decl.codataTypes _ _ D (.inst D qs ls ps as₁') from
          propext heq.symm] at h₂
  tr s m₁ m₂ _ _ ν₁ ν₂ Θ _ := NestTelReads sig ι n s m₁ m₂ ν₁ ν₂ Θ
  tr_nil := fun _ _ _ _ => ⟨FieldsRel.nil, .nil, .nil⟩
  plain_field := by
    intro s κ κ₁ ⟨hn, hs⟩ m₁ m₂ Γ ps q p A Θ κs ν₁ ν₂ θ₁ θ₂ h₁ h₂ hκ hA _ hΘ hm₁ hm₂ hι₁ hι₂
    subst hs
    obtain ⟨w₁, w₂, F, hc₁, hc₂, hF₁, hF₂, hFv⟩ :=
      hA.fieldRel hκ.1 (Nat.le_trans (hκ.2 Fin.elim0) hn)
    refine TelRel.plain_both hd h₁ h₂ hc₁ hc₂ hF₁ hF₂ fun a₁ a₂ ha => ?_
    rw [Telescope.subst_lift_single_snoc, Telescope.subst_lift_single_snoc]
    exact hΘ a₁ a₂ (hFv a₁ a₂ ha) hm₁ hm₂ (Nesting.lift_rel₃ hι₁) (Nesting.lift_rel₃ hι₂)
  nested_field := by
    intro s κ κ₁ ⟨hn, hs⟩ m₁ m₂ Γ ps q p A Θ κs ν₁ ν₂ θ₁ θ₂ _ _ hn₁ hn₂ hκ hA _ _ hΘ hm₁ hm₂
      hι₁ hι₂
    refine TelRel.nested_both hd hn₁ hn₂ (hA s (fun _ _ h => hs ▸ .plain hn hκ h)
      (Term.nest_all hm₁ hι₁ A) (Term.nest_all hm₂ hι₂ A)) fun a₁ a₂ => ?_
    rw [Telescope.subst_lift_single_snoc, Telescope.subst_lift_single_snoc]
    exact hΘ a₁ a₂ hm₁ hm₂ (Nesting.lift_rel₃ hι₁) (Nesting.lift_rel₃ hι₂)
  recursive_field := by
    intro s κ ⟨_, hs⟩ m₁ m₂ Γ ps q p D qs ls ps' Δ as Θ κs ν₁ ν₂ θ₁ θ₂ y₁ y₂ h₁ h₂ _ hB hΘ hm₁
      hm₂ hι₁ hι₂
    have e₁ : (Term.inst D qs ls ps' as).nest m₁ @ν₁ = .direct y₁ := by rw [Term.nest, h₁]
    have e₂ : (Term.inst D qs ls ps' as).nest m₂ @ν₂ = .direct y₂ := by rw [Term.nest, h₂]
    refine TelRel.nested_both hd
      (by show (Term.inst D qs ls ps' as).nest m₁ @ν₁ ≠ .plain; rw [e₁]; nofun)
      (by show (Term.inst D qs ls ps' as).nest m₂ @ν₂ ≠ .plain; rw [e₂]; nofun) ?_ fun a₁ a₂ => ?_
    · show ∃ F, NestRel _ _ _ _ _ ((Term.inst D qs ls ps' as).nest m₁ @ν₁) _ F ∧
        NestRel _ _ _ _ _ ((Term.inst D qs ls ps' as).nest m₂ @ν₂) _ F
      rw [e₁, e₂]
      exact hs ▸ hB (.direct (hm₁ D y₁ h₁)) (.direct (hm₂ D y₂ h₂))
    · rw [Telescope.subst_lift_single_snoc, Telescope.subst_lift_single_snoc]
      exact hΘ a₁ a₂ hm₁ hm₂ (Nesting.lift_rel₃ hι₁) (Nesting.lift_rel₃ hι₂)
  instData := by
    intro s decl D T qs ls ps as₁ as₂ as₁' as₂' νs₁ νs₂ hT hI _ hadm hctx hargs hr
    obtain ⟨FE, hrE, -⟩ := hr .plain .plain
    cases hrE with
    | plain hc hF =>
      cases Computesι.det hd (Whnf.inst D qs _ ps _).computes hc
      obtain ⟨hn, hs⟩ := FieldRel.data_inv hd hT hI hF
      refine ⟨(decl.sort hI.inst).quality,
        ⟨Nat.le_trans (Nat.le_of_eq (decl.sort_atLevels_closedValue hI)) hn, rfl⟩,
        fun hfin hν₁ hν₂ => ?_⟩
      rw [show ((decl.sort hI.inst).atLevels fun x => (hI.levelSubst x).closedValue).quality =
        (decl.sort hI.inst).quality from rfl] at hfin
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
      have hmono : ∀ {α : Type} {leaf : Family (Term 0 []) α → Name → NestLeaf}
          {as₀ as₀' : InstanceArgs 0 [] decl.scope} {νs : List (Nest NestLeaf)} {q : Quality},
          (∀ X Y : Family (Term 0 []) α, (∀ D b a, X D b a → Y D b a) →
            ∀ D A t u, leaf X D A t u → leaf Y D A t u) →
          (∀ X : Family (Term 0 []) α,
            X.Respects (decl.varyingRel sig ι hI as₀ as₀' as₀ as₀') →
            ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors, ∀ (ls' : List (Level 0))
              (hI' : decl.AsMany qs ls' ps) (as' : InstanceArgs 0 [] decl.scope),
            decl.varyingRel sig ι hI as₀ as₀' as₀ as₀' T'.name (.inst T'.name qs ls' ps as')
              (.inst T'.name qs ls' ps as') →
            TelRel sig ι n (fun m _ => levelRel sig ι m) q
              ((c.fields hI.inst).nestInAt (Nest.marks decl.names (leaf X)) (Nesting.ofArgs νs))
              (c.fieldsAt hI.inst hI'.levelSubst as')
              (decl.nestFieldsRelAt sig ι hI.toAsMany n q (Nest.marks decl.names (leaf X))
                (Nesting.ofArgs νs) c (.inst T'.name qs ls' ps as'))) →
          DataType.BlockRestricts decl.dataTypes (decl.varyingRel sig ι hI as₀ as₀' as₀ as₀')
            (fun X => decl.nestFieldsRelAt sig ι hI.toAsMany n q (Nest.marks decl.names (leaf X))
              (Nesting.ofArgs νs)) →
          DataType.BlockMono decl.dataTypes (decl.varyingRel sig ι hI as₀ as₀' as₀ as₀')
            (fun X => decl.nestFieldsRelAt sig ι hI.toAsMany n q (Nest.marks decl.names (leaf X))
              (Nesting.ofArgs νs)) := fun hleaf hS hr =>
        DataType.BlockMono.of_restrict (decl.varyingRel_indexData hctx _ _).isPer hr
          fun X Y hX hY hXY T' hT' c hc A hA ts us h => by
            obtain ⟨ls', hI', as', rfl⟩ := (decl.varyingRel_indexData hctx _ _).inst hI hA
            exact TelRel.mono hd (levelRel_isPer_lt hd n) (hS X hX T' hT' c hc ls' hI' as' hA) _ _
              _ (hS Y hY T' hT' c hc ls' hI' as' hA)
              (Telescope.nestInAt_rel₃ (r := fun (x y _ : NestLeaf) => ∀ A t u, x A t u → y A t u)
                (Nest.marks_rel₃ _ fun D => hleaf X Y hXY D)
                (Nesting.ofArgs_rel₃ (Nest.listRel₃_refl (fun _ _ _ _ h => h) _)) (c.fields _))
              ts us h
      cases hκ : (decl.sort hI.inst).quality with
      | type =>
        rw [hκ] at hfin
        have hinv : ∀ (X : BlockFamily) D, Term.LevelInvariant (X.leaf sig ι D) :=
          fun X D _ _ h => X.leaf_levelEquiv D h
        have hleaf : ∀ (X₁ X₂ : BlockFamily) (D : Name) (B₁ B₂ : Term 0 []),
            (∀ B₁' B₂', Term.LevelEquiv B₁ B₁' → Term.LevelEquiv B₂ B₂' → ∀ a,
              X₁ D B₁' a ↔ X₂ D B₂' a) → X₁.leaf sig ι D B₁ = X₂.leaf sig ι D B₂ :=
          fun X₁ X₂ D B₁ B₂ h => funext fun t => funext fun u => propext
            ⟨fun hx B₂' e₂ => (TermRel.computed_congr
                (fun v w => h B₁ B₂' (Term.LevelEquiv.refl _) e₂ (v, w)) t u).1
              (hx B₁ (Term.LevelEquiv.refl _)),
            fun hx B₁' e₁ => (TermRel.computed_congr
                (fun v w => h B₁' B₂ e₁ (Term.LevelEquiv.refl _) (v, w)) t u).2
              (hx B₂ (Term.LevelEquiv.refl _))⟩
        obtain ⟨hS₁, hr₁, hb₁, hS₂, hr₂, hb₂⟩ := TypeDeclaration.nestFieldsRelAt_sides hd hT.1
          hI hκ.symm hctx hargs hν₁ hν₂ hfin hinv hleaf
        have hleafm : ∀ X Y : BlockFamily, (∀ D b a, X D b a → Y D b a) →
            ∀ D A t u, X.leaf sig ι D A t u → Y.leaf sig ι D A t u :=
          fun X Y hXY D A t u h B hB => TermRel.computed_mono (fun v w => hXY D B (v, w)) (h B hB)
        have hm₁ := (hmono hleafm hS₁ hr₁).step
        have hm₂ := (hmono hleafm hS₂ hr₂).step
        have heq := fun v w => Family.lfp_iff_of_matches hE₁.isPer hE₂.isPer hM hm₁ hm₂
          (fun X₁ X₂ _ _ hX D b c hbc a => by
            have key : ∀ T' ∈ decl.dataTypes, ∀ c' ∈ T'.constructors, T'.name = D →
                decl.nestFieldsRelAt sig ι hI.toAsMany n .type
                    (Nest.marks decl.names (BlockFamily.leaf sig ι X₁))
                    (Nesting.ofArgs νs₁) c' b =
                  decl.nestFieldsRelAt sig ι hI.toAsMany n .type
                    (Nest.marks decl.names (BlockFamily.leaf sig ι X₂))
                    (Nesting.ofArgs νs₂) c' c := fun T' hT' c' hc' e => by
              subst e
              exact (TypeDeclaration.nestFieldsRelAt_across hd hT.1 hI hκ.symm hν₁ hν₂ hfin
                hinv hleaf hX hT' hc' hbc).2.2
            exact ⟨fun ⟨T', hT', e, c', hc', ts, us, h₁, h₂, h⟩ =>
                ⟨T', hT', e, c', hc', ts, us, h₁, h₂,
                  (congrArg (· ts us) (key T' hT' c' hc' e)).mp h⟩,
              fun ⟨T', hT', e, c', hc', ts, us, h₁, h₂, h⟩ =>
                ⟨T', hT', e, c', hc', ts, us, h₁, h₂,
                  (congrArg (· ts us) (key T' hT' c' hc' e)).mpr h⟩⟩)
          hRA (v, w)
        refine ⟨_, .data hT hI rfl hadm (hs hκ) hκ hn _ hE₁ hA₁ _ hS₁ hr₁ hb₁ hm₁, ?_⟩
        have h₂ := NestRel.data (s := s) (n := n) (below := fun m _ => levelRel sig ι m)
          (νs := νs₂) hT hI rfl hadm (hs hκ) hκ hn _ hE₂ hA₂ _ hS₂ hr₂ hb₂ hm₂
        rwa [show DataType.blockRel decl.dataTypes _ _ D (.inst D qs ls ps as₂') =
            DataType.blockRel decl.dataTypes _ _ D (.inst D qs ls ps as₁') from
          funext fun v => funext fun w => propext (heq v w).symm] at h₂
      | prop =>
        rw [hκ] at hfin
        have hinv : ∀ (B : BlockTruths) D, Term.LevelInvariant (B.leaf D) :=
          fun B D _ _ h => B.leaf_levelEquiv D h
        have hleaf : ∀ (X₁ X₂ : BlockTruths) (D : Name) (B₁ B₂ : Term 0 []),
            (∀ B₁' B₂', Term.LevelEquiv B₁ B₁' → Term.LevelEquiv B₂ B₂' → ∀ a,
              X₁ D B₁' a ↔ X₂ D B₂' a) → X₁.leaf D B₁ = X₂.leaf D B₂ :=
          fun X₁ X₂ D B₁ B₂ h => funext fun _ => funext fun _ => propext
            ⟨fun hx B₂' e₂ => (h B₁ B₂' (Term.LevelEquiv.refl _) e₂ ()).1
              (hx B₁ (Term.LevelEquiv.refl _)),
            fun hx B₁' e₁ => (h B₁' B₂ e₁ (Term.LevelEquiv.refl _) ()).2
              (hx B₂ (Term.LevelEquiv.refl _))⟩
        obtain ⟨hS₁, hr₁, hb₁, hS₂, hr₂, hb₂⟩ := TypeDeclaration.nestFieldsRelAt_sides hd hT.1
          hI hκ.symm hctx hargs hν₁ hν₂ hfin hinv hleaf
        have hleafm : ∀ X Y : BlockTruths, (∀ D b a, X D b a → Y D b a) →
            ∀ D A t u, X.leaf D A t u → Y.leaf D A t u :=
          fun X Y hXY D A t u h C hC => hXY D C () (h C hC)
        have hm₁ := (hmono hleafm hS₁ hr₁).truthStep
        have hm₂ := (hmono hleafm hS₂ hr₂).truthStep
        have heq := Family.lfp_iff_of_matches hE₁.isPer hE₂.isPer hM hm₁ hm₂
          (fun X₁ X₂ _ _ hX D b c hbc a => by
            have key : ∀ T' ∈ decl.dataTypes, ∀ c' ∈ T'.constructors, T'.name = D →
                decl.nestFieldsRelAt sig ι hI.toAsMany n .prop
                  (Nest.marks decl.names (BlockTruths.leaf X₁))
                    (Nesting.ofArgs νs₁) c' b =
                  decl.nestFieldsRelAt sig ι hI.toAsMany n .prop
                    (Nest.marks decl.names (BlockTruths.leaf X₂))
                    (Nesting.ofArgs νs₂) c' c := fun T' hT' c' hc' e => by
              subst e
              exact (TypeDeclaration.nestFieldsRelAt_across hd hT.1 hI hκ.symm hν₁ hν₂ hfin
                hinv hleaf hX hT' hc' hbc).2.2
            exact ⟨fun ⟨T', hT', e, c', hc', ts, h⟩ =>
                ⟨T', hT', e, c', hc', ts, (congrArg (· ts ts) (key T' hT' c' hc' e)).mp h⟩,
              fun ⟨T', hT', e, c', hc', ts, h⟩ =>
                ⟨T', hT', e, c', hc', ts, (congrArg (· ts ts) (key T' hT' c' hc' e)).mpr h⟩⟩)
          hRA ()
        refine ⟨_, .dataProp hT hI rfl hadm hκ hn _ hE₁ hA₁ _ hS₁ hr₁ hb₁ hm₁, ?_⟩
        have h₂ := NestRel.dataProp (s := s) (n := n) (below := fun m _ => levelRel sig ι m)
          (νs := νs₂) hT hI rfl hadm hκ hn _ hE₂ hA₂ _ hS₂ hr₂ hb₂ hm₂
        rwa [show DataType.blockTruth decl.dataTypes _ _ D (.inst D qs ls ps as₂') =
            DataType.blockTruth decl.dataTypes _ _ D (.inst D qs ls ps as₁') from
          propext heq.symm] at h₂

end

end Sic.Core
