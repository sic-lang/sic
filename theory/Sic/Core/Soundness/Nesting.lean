module

public import Sic.Core.Soundness.Nesting.BlockVariables
public import Sic.Core.Soundness.Nesting.Equality
public import Sic.Core.Soundness.Nesting.Positions
public import Sic.Core.Soundness.Nesting.RunTime
import Sic.Core.Meaning.Judgments
import Sic.Core.Soundness.DeclaredTypes
import Sic.Core.Soundness.Substitution
import Sic.Core.Syntax.Signature

/-!
# Nested Fields of a Block

This module states the meaning of the nested fields of a block, as annex 21 of RFC 36 gives it.
A nested field of a block, as annex 15 forms it, has the type `A₀[x̄. D̄(ā_u, x̄) / X̄]`, where
`A₀` is typed in the signature before the block, with a type variable of `X̄` for each type of the
block, a second-order variable over the parameters that vary, in which it is strictly positive.
Its meaning has five parts, proved here from the readings of the nested types, at two equal closed
substitutions of the context.
The graph of the nestings of the equality reads the two types with one equality, that of run time
with one relation, the relation between the instances of the block reads their positions, the two
types are types of the sort of the field, and the two types are equal when the
instances of the types of the block at their positions are.

The types of the block have no meaning yet.
The readings are taken at the substitutions that give the type variables the abstraction of the
unit of the prelude, a type of every universe, at which `A₀` has its meaning, and at those that give
them the abstractions of the types of the block, whose instances at equal arguments of the
parameters that vary are at the positions that hold the relations given for these types.
The nesting of the field, read on the declaration with the names of the block, is that of `A₀` at
the nestings of the type variables, since no type of the block occurs in `A₀`, typed before the
block.

The soundness of the typing is proved from these properties, which take it as a hypothesis, as the
readings do.

ADE have no declared types, and no nesting.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

/-! ## Nested Fields

The abstractions of the types of the block, whose instances at equal arguments of the parameters
that vary are equal, are equal substitutions of the type variables, at which a nested field has the
five parts of its meaning. -/

section

variable {sig : Signature} {ι : Interpretation}

/-- The reading `R` reads the type `A₀` of a nested field or of the result of a nested destructor of
a block at the use `use`: at the nestings that give a position to the type variables of the block
only, at two pairs of substitutions read by `R` at the inner use, `A₀` is read by `R` at the use at
its nesting, at the second pair, when its nesting has a position and it is read without position at
the first pair. -/
def Reading.ReadsFieldType {sig : Signature} {ι : Interpretation} {α J : Type}
    (R : Reading sig ι α J) (use : NestUse) {decl : TypeDeclaration}
    (I : Instance decl.sorts decl.grades) {Γ : Scope} (as : InstanceArgs decl.levels Γ decl.scope)
    (ctx : Context decl.levels Γ) (κ : Universe decl.levels)
    (A₀ : Term decl.levels (Γ.extendBy (.family decl.varyingParams) decl.names.length))
    (ρ : Fin decl.levels → Nat) : Prop :=
  ∀ {ν₁ ν₂ : Nesting α (Γ.extendBy (.family decl.varyingParams) decl.names.length)}
    {θ₁ θ₂ θ₁' θ₂' : Subst 0 [] (Γ.extendBy (.family decl.varyingParams) decl.names.length)},
    (∀ {e : Scope.Entry} (y : Var Γ e), (ν₁ (Ren.weakenBy _ decl.names.length y)).isPlain = true) →
    EqSubst sig ι
      ((ctx.blockVariables (decl.varyingTelescope I Level.var as) κ decl.names.length).atLevels ρ)
      θ₁ θ₂ →
    NestSubst sig ι (R.rd use.inner)
      ((ctx.blockVariables (decl.varyingTelescope I Level.var as) κ decl.names.length).atLevels ρ)
      (fun x => x) @ν₁ @ν₂ θ₁ θ₂ θ₁' θ₂' →
    (A₀.nest (fun _ => none) @ν₁).isPlain = false → ∀ s,
    R.rd use.inner s .plain .plain ((A₀.atLevels ρ).subst θ₁) ((A₀.atLevels ρ).subst θ₂) →
    R.rd use s (A₀.nest (fun _ => none) @ν₁) (A₀.nest (fun _ => none) @ν₂)
      ((A₀.atLevels ρ).subst θ₁') ((A₀.atLevels ρ).subst θ₂')

/-- The types that a relation relates are related by `E` at the position `b`. -/
def IndexRel.PosLe {β : Type} (E : β → Term 0 [] → Term 0 [] → Prop)
    (P : Term 0 [] → Term 0 [] → Prop) (b : β) : Prop :=
  ∀ B₁ B₂, P B₁ B₂ → E b B₁ B₂

/-- The nestings of the parameters inside a declared type hold what those of its arguments do. -/
theorem innerNesting_posLe {β : Type} {E : β → Term 0 [] → Term 0 [] → Prop}
    {P : Name → Term 0 [] → Term 0 [] → Prop} {Δ : Scope}
    {νs : List (Nest (Term 0 [] → Term 0 [] → Prop))} {νs' : List (Nest β)}
    (h : Nest.ListRel₃ (fun P b _ => IndexRel.PosLe E P b) νs νs' νs') :
    Nesting.Rel (IndexRel.PosLe (Sum.elim E P)) (Nesting.ofArgs (Δ := Δ) νs) (innerNesting νs') :=
  fun _ x => by
    have h := (Nesting.ofArgs_rel₃ h _ x).map (f := id) (g := Sum.inl) (h := Sum.inl)
      (r' := fun P' (b _ : β ⊕ Name) => IndexRel.PosLe (Sum.elim E P) P' b) fun _ _ _ h => h
    rwa [Nest.map_id] at h

/-- A closed type that is equal to another one in a sort is of a sort that this one bounds. -/
theorem ValidEqTerm₀.isTypeOfSort_bounded {sig : Signature} {ι : Interpretation} {κ : Universe 0}
    {A₁ A₂ : Term 0 []} (h : ValidEqTerm₀ sig ι A₁ A₂ (.sort κ)) {q : Quality} {k : Nat}
    (hA : A₁.IsTypeOfSort sig q k) : q ≤ κ.quality ∧ k ≤ κ.level.closedValue := by
  have hd := h.1.1
  obtain ⟨w, w', F, hw, -, hF, -⟩ := h.fieldRel (s := κ.quality)
    (by cases κ.quality <;> decide) (Nat.le_refl _)
  cases Computesι.det hd hA.computes hw
  have key : ∃ q' k', A₁.IsTypeOfSort sig q' k' ∧ q' ≤ κ.quality ∧ k' ≤ κ.level.closedValue := by
    cases hF with
    | univ e h => exact ⟨_, _, h.isTypeOfSort, e ▸ id, Nat.le_refl _⟩
    | univBelow e m hm h =>
      exact ⟨_, _, (levelRel_univ_iff.1 h).isTypeOfSort, e ▸ id, Nat.le_of_lt hm⟩
    | prop h => exact ⟨_, _, h.isTypeOfSort, fun _ => rfl, Nat.le_refl _⟩
    | propBelow m hm h =>
      exact ⟨_, _, (levelRel_prop_iff.1 h).isTypeOfSort, fun _ => rfl,
        Nat.le_of_lt hm⟩
  obtain ⟨q', k', h', a, b⟩ := key
  obtain ⟨rfl, rfl⟩ := hA.unique hd h'
  exact ⟨a, b⟩

/-- A sort without level variables bounds another one when it does at their closed values. -/
theorem Universe.bounded_of_closedValue {κ₁ κ₂ : Universe 0} (hq : κ₁.quality ≤ κ₂.quality)
    (hl : κ₁.level.closedValue ≤ κ₂.level.closedValue) : κ₁ ≼ κ₂ :=
  ⟨hq, fun ρ => (funext fun i => i.elim0 : ρ = Fin.elim0) ▸ hl⟩

/-- The reading of the positions of two nested types.
A position is the relation of the types that it holds, so that the types of a block nested in
another one and those at the positions of the arguments of its types are read alike.
Two types with the same positions are read when they hold related types at the positions of each
nesting whose relations hold what those of their positions do.
The sorts of the reading are those of the quality of its index that the index bounds, since two
types held at a sort are equal in a sort that it bounds, or of its quality at a level that it
bounds.
These relations hold of types equal to related ones up to the values of their levels, so that the
destructors of a codata type, read at the values of the levels of its instance, hold related
instances at their positions at the levels of the instance, at which `NestPos` reads them. -/
def posReading (sig : Signature) (ι : Interpretation) (hd : sig.Distinct) :
    Reading sig ι (Term 0 [] → Term 0 [] → Prop) (Universe 0) where
  rd use i τ₁ τ₂ A₁ A₂ := τ₁ = τ₂ → ∀ ⦃β : Type⦄ (E : β → Term 0 [] → Term 0 [] → Prop),
    (∀ b A₁ A₂ A₁' A₂', E b A₁ A₂ → Term.LevelEquiv A₁ A₁' → Term.LevelEquiv A₂ A₂' →
      E b A₁' A₂') → ∀ τ : Nest β, Nest.Rel (IndexRel.PosLe E) τ₁ τ →
      NestPos sig ι E use i τ τ A₁ A₂
  dr use i m₁ m₂ Γ _ ν₁ ν₂ ds θ₁ θ₂ := m₁ = m₂ → @Eq (Nesting _ Γ) ν₁ ν₂ →
    ∀ ⦃β : Type⦄ (E : β → Term 0 [] → Term 0 [] → Prop),
    (∀ b A₁ A₂ A₁' A₂', E b A₁ A₂ → Term.LevelEquiv A₁ A₁' → Term.LevelEquiv A₂ A₂' →
      E b A₁' A₂') → ∀ (m : Name → Option β) (ν : Nesting β Γ),
      Nest.MarksRel₃ (fun P b _ => IndexRel.PosLe E P b) m₁ m m →
      Nesting.Rel (IndexRel.PosLe E) @ν₁ @ν → NestDesPos sig ι E use i m m @ν @ν ds @θ₁ @θ₂
  ok := fun i κ => κ.quality = i.quality ∧ κ ≼ i
  plain := fun hi hκ hA _ _ _ _ _ h => by
    cases h
    exact .plain (Universe.preorder.trans hκ hi.2) hA
  nil := fun _ _ _ _ _ _ _ _ _ => .nil
  plain_head := by
    intro _ i κ _ hi m₁ m₂ Γ d ns ps p q ς Θ κs B ψ ds ν₁ ν₂ θ₁ θ₂ θ₁' θ₂' hν₁ _ hΘ hΘ₁ hΘ₂ hκ hB
      hB₁ hB₂ hds hm hν β E hE m ν hmr hνr
    have hΘ' := hΘ.mono (κ := ⟨.type, κ.level⟩) (κ' := ⟨.type, i.level⟩) ⟨id, hi.2.2⟩
    have hpl := (Term.nest_marks_rel₃ hmr (Nesting.liftN_rel₃ ps.length hνr) B).eq_plain.1.2 hν₁
    refine .cons hpl hpl (hΘ₁ ▸ hΘ₂ ▸ hΘ')
      (Universe.preorder.trans hκ hi.2) (fun τ₁ τ₂ hτ => hB₁ τ₁ ▸ hB₂ τ₂ ▸ hB _ _ (hΘ₁ ▸ hτ))
      fun f₁ f₂ hf => hds f₁ f₂ (fun τ₁ τ₂ hτ => by
        have h := hf τ₁ τ₂ (hΘ₁ ▸ hτ)
        rwa [hB₁] at h) hm ?_ E hE m _ hmr (Nesting.lift_rel₃ hνr)
    obtain rfl : @ν₁ = @ν₂ := hν
    rfl
  nested_head := by
    intro _ i κ hi m₁ m₂ Γ d ns ps p q ς Θ κs B κ₁ ψ ds ν₁ ν₂ θ₁ θ₂ θ₁' θ₂' hν₁ _ hΘ hΘ₁ hΘ₂ hκ hrd
      hq hds hm hν β E hE m ν hmr hνr
    subst hm
    obtain rfl : @ν₁ = @ν₂ := hν
    have hΘ' := hΘ.mono (κ := ⟨.type, κ.level⟩) (κ' := ⟨.type, i.level⟩) ⟨id, hi.2.2⟩
    have hrel := Term.nest_marks_rel₃ hmr (Nesting.liftN_rel₃ ps.length hνr) B
    have hn := fun h => hν₁ (hrel.eq_plain.1.1 h)
    exact .nested hn hn (hΘ₁ ▸ hΘ₂ ▸ hΘ')
      (Universe.preorder.trans hκ hi.2) (fun τ₁ τ₂ hτ => hq τ₁ τ₂ (hΘ₁ ▸ hτ))
      (fun τ₁ τ₂ hτ => hrd κ₁ ⟨rfl, Universe.preorder.refl _⟩ τ₁ τ₂ (hΘ₁ ▸ hτ) rfl E hE _ hrel)
      fun f₁ f₂ => hds f₁ f₂ rfl rfl E hE m _ hmr (Nesting.lift_rel₃ hνr)
  blk := fun κ P₁ P₂ B₁ B₂ => (P₁ = P₂ → P₁ B₁ B₂) ∧
    B₁.IsTypeOfSort sig κ.quality κ.level.closedValue ∧
      B₂.IsTypeOfSort sig κ.quality κ.level.closedValue
  direct := fun hi h e _ _ _ _ hr => by
    cases hr with
    | direct hr =>
      exact .direct (hr _ _ (h.1 (Nest.direct.inj e))) (hi.2.2 Fin.elim0) (hi.1 ▸ h.2.1)
        (hi.1 ▸ h.2.2)
  ok_of_plain := fun {_ _ j κ _ _} _ hq _ hU h => by
    have h := h rfl (β := Empty) (fun a => a.elim) (fun a => a.elim) .plain .plain
    cases h with
    | plain hκ h =>
      obtain ⟨hq', hl⟩ := h.isTypeOfSort_bounded hU
      have hb := Universe.preorder.trans (Universe.bounded_of_closedValue hq' hl) hκ
      refine ⟨?_, hb⟩
      cases hj : j.quality with
      | type => exact hq
      | prop => exact hb.1 hj
  inst := by
    intro i _ decl D T qs ls ps as₁ as₂ as₁' as₂' νs₁ νs₂ hT hI hrec hlift hpre hadm _ hargs hr₀
    have hinst : ∀ a : InstanceArgs 0 [] decl.scope, Term.LevelEquiv
        (((decl.blockInstance hI.inst D (.identity decl.scope)).atLevels
          fun x => (hI.levelSubst x).closedValue).subst
          ((a.uniform decl.varying).withVarying (a.varying decl.varying)).toSubst)
        (.inst D qs ls ps a) := fun a => by
      rw [InstanceArgs.withVarying_split]
      exact decl.blockInstance_atLevels_subst hI a D
    have hDn : D ∈ decl.names := hT.hasDeclaredType.mem_names
    have hsort : Universe.LevelEquiv
        ((decl.sort hI.inst).atLevels fun x => (hI.levelSubst x).closedValue) hI.sort :=
      ⟨rfl, Level.subst_equiv (fun _ => Level.ofNat_closedValue _) _⟩
    refine ⟨_, ⟨rfl, Universe.preorder.refl _⟩, fun hfin e β E hE τ hr => ?_⟩
    have hbound : hI.sort ≼ i := by
      have h := hr₀ rfl (β := Empty) (fun a => a.elim) (fun a => a.elim) .plain .plain
      cases h with
      | plain hκ h =>
        obtain ⟨hq, hl⟩ := h.isTypeOfSort_bounded (.inst hT.1 hDn hI rfl)
        exact Universe.preorder.trans (Universe.bounded_of_closedValue hq hl) hκ
    cases Nest.inst.inj e
    cases hr with
    | inst hr =>
    let S : Name → Prop := fun y => y ∈ decl.names ∧ decl.Reaches hI.inst D y
    refine .codata hT hI hadm (Level.ListEquiv.refl _) hbound hrec hlift hpre
      ((decl.varyingRel sig ι hI as₁ as₁' as₂ as₂').on S)
      (fun y _ _ ⟨hy, _, _, _, e₁, e₂⟩ => by
        obtain ⟨l₁, a₁, rfl, hl₁, -⟩ := decl.blockInstance_atLevels_subst_inv hI e₁
        obtain ⟨l₂, a₂, rfl, hl₂, -⟩ := decl.blockInstance_atLevels_subst_inv hI e₂
        exact ⟨hy.1, _, _, _, _, hl₁.symm, hl₂.symm, rfl, rfl⟩)
      ⟨⟨hDn, .refl⟩, _, _, hargs, hinst as₁', hinst as₂'⟩
      (fun _ _ _ _ ⟨_, bs₁, bs₂, _, e₁, e₂⟩ => ⟨bs₁, bs₂,
        e₁.symm.trans (decl.blockInstance_atLevels_subst hI
          ((as₁'.uniform decl.varying).withVarying bs₁) _),
        e₂.symm.trans (decl.blockInstance_atLevels_subst hI
          ((as₂'.uniform decl.varying).withVarying bs₂) _)⟩)
      fun T' hT' ls₁' ls₂' hI' a₁ a₂ ⟨hD, bs₁, bs₂, hbs, e₁, e₂⟩ => ?_
    obtain ⟨_, _, he₁, hls, hσ₁⟩ := decl.blockInstance_atLevels_subst_inv hI e₁
    obtain ⟨-, -, -, rfl, -, he₁⟩ := Term.inst.inj he₁
    cases he₁
    obtain ⟨_, _, he₂, -, hσ₂⟩ := decl.blockInstance_atLevels_subst_inv hI e₂
    obtain ⟨-, -, -, rfl, -, he₂⟩ := Term.inst.inj he₂
    cases he₂
    have hE' := elim_levelEquiv
      (P := (decl.varyingRel sig ι hI as₁ as₁' as₂ as₂').on S)
      (P' := (decl.varyingRel sig ι hI as₁ as₁' as₂ as₂').on S) hE
      fun _ _ _ _ _ h h₁ h₂ => ⟨h.1, h.2.levelEquiv h₁ h₂⟩
    exact NestDesPos.levelEquiv hd hE' hsort
      (hfin _ _ (fun D' hD' hS bs₁ bs₂ hbs =>
        ⟨fun _ => ⟨⟨hD', hS⟩, bs₁, bs₂, hbs, Term.LevelEquiv.refl _, Term.LevelEquiv.refl _⟩,
          decl.blockInstance_isTypeOfSort hT.1 hI.inst hD' _ _ _,
          decl.blockInstance_isTypeOfSort hT.1 hI.inst hD' _ _ _⟩) T' hT' hD.2
        bs₁ bs₂ hbs rfl rfl _ hE' _ _
        (Nest.marks_rel₃ (r := fun P b _ => IndexRel.PosLe _ P b) (g := Sum.inr) _
          fun _ _ _ h => h)
        (innerNesting_posLe hr))
      (Destructors.substLevels_levelEquiv (fun i => Level.equivalence.trans
        (Level.ofNat_closedValue _) (hls.getFin hI.levels hI'.levels i)) _) hσ₁ hσ₂
  tr i m₁ m₂ Γ _ ν₁ ν₂ Θ κs θ₁ θ₂ := m₁ = m₂ → @Eq (Nesting _ Γ) ν₁ ν₂ →
    ∀ ⦃β : Type⦄ (E : β → Term 0 [] → Term 0 [] → Prop),
    (∀ b A₁ A₂ A₁' A₂', E b A₁ A₂ → Term.LevelEquiv A₁ A₁' → Term.LevelEquiv A₂ A₂' →
      E b A₁' A₂') → ∀ (m : Name → Option β) (ν : Nesting β Γ),
      Nest.MarksRel₃ (fun P b _ => IndexRel.PosLe E P b) m₁ m m →
      Nesting.Rel (IndexRel.PosLe E) @ν₁ @ν →
      NestTelPos sig ι E .map i m m @ν @ν Θ κs @θ₁ @θ₂
  tr_nil := fun _ _ _ _ _ _ _ _ _ => .nil
  plain_field := by
    intro i κ _ hi m₁ m₂ Γ ps q p A Θ κs ν₁ ν₂ θ₁ θ₂ hν₁ _ hκ hA hu hΘ hm hν β E hE m ν hmr hνr
    have hpl := (Term.nest_marks_rel₃ hmr hνr A).eq_plain.1.2 hν₁
    refine .cons hpl hpl (Universe.preorder.trans hκ hi.2) hA hu
      fun a₁ a₂ ha => hΘ a₁ a₂ ha hm ?_ E hE m _ hmr (Nesting.lift_rel₃ hνr)
    obtain rfl : @ν₁ = @ν₂ := hν
    rfl
  nested_field := by
    intro _ m₁ m₂ Γ ps q p A Θ _ κs ν₁ ν₂ θ₁ θ₂ _ _ hν₁ _ hA hu hΘ hm hν β E hE m ν hmr hνr
    subst hm
    obtain rfl : @ν₁ = @ν₂ := hν
    have hrel := Term.nest_marks_rel₃ hmr hνr A
    have hn := fun h => hν₁ (hrel.eq_plain.1.1 h)
    exact .nested hn hn (hA rfl E hE _ hrel) hu
      fun a₁ a₂ => hΘ a₁ a₂ rfl rfl E hE m _ hmr (Nesting.lift_rel₃ hνr)
  recursive_field := by
    intro i κ hi m₁ m₂ Γ ps q p D qs ls ps' Δ as Θ _ κs ν₁ ν₂ θ₁ θ₂ P₁ P₂ hP₁ hP₂ hu hP hΘ hm hν β
      E hE m ν hmr hνr
    subst hm
    obtain rfl : @ν₁ = @ν₂ := hν
    have hr := Term.nest_marks_rel₃ hmr hνr (.inst D qs ls ps' as)
    have hn : ∀ h, False := fun h : Term.nest m @ν (.inst D qs ls ps' as) = .plain => by
      rw [Term.nest, hP₁, h] at hr
      cases hr
    rw [Term.nest, hP₁] at hr
    refine .nested hn hn ?_
      (fun hp => ⟨(hu hp ▸ hP.2.1).computesToType hd, (hu hp ▸ hP.2.2).computesToType hd⟩)
      fun a₁ a₂ => hΘ a₁ a₂ rfl rfl E hE m _ hmr (Nesting.lift_rel₃ hνr)
    generalize Term.nest m @ν (.inst D qs ls ps' as) = τ at hr
    cases hr with
    | direct hr =>
      exact .direct (hr _ _ (hP.1 (Option.some.inj (hP₁.symm.trans hP₂)))) (hi.2.2 Fin.elim0)
        (hi.1 ▸ hP.2.1) (hi.1 ▸ hP.2.2)
  instData := fun {i decl D _ _ _ _ as₁ as₂ as₁' as₂' _ _} hT hI hdir hadm hctx hargs hr₀ =>
    have hsort : Universe.LevelEquiv
        ((decl.sort hI.inst).atLevels fun x => (hI.levelSubst x).closedValue) hI.sort :=
      ⟨rfl, Level.subst_equiv (fun _ => Level.ofNat_closedValue _) _⟩
    ⟨_, ⟨rfl, Universe.preorder.refl _⟩, fun h e β E hE τ hr => by
      have hbound : hI.sort ≼ i := by
        have h := hr₀ rfl (β := Empty) (fun a => a.elim) (fun a => a.elim) .plain .plain
        cases h with
        | plain hκ h =>
          obtain ⟨hq, hl⟩ :=
            h.isTypeOfSort_bounded (.inst hT.1 hT.hasDeclaredType.mem_names hI rfl)
          exact Universe.preorder.trans (Universe.bounded_of_closedValue hq hl) hκ
      cases Nest.inst.inj e
      cases hr with
      | inst hr =>
      have hE' := elim_levelEquiv
        (P := decl.EqualInstances sig ι hI.toAsMany (fun x => (hI.levelSubst x).closedValue)
          as₁' as₂' as₁ as₂) hE
        fun _ _ _ _ _ h h₁ h₂ => TypeDeclaration.EqualInstances.levelEquiv
          (InstanceArgs.LevelEquiv.refl _) (InstanceArgs.LevelEquiv.refl _) h h₁ h₂
      exact .data hT hI hadm (Level.ListEquiv.refl _) hbound hdir _ _ hctx hargs
        fun T' hT' c hc bs₁ bs₂ hbs => NestTelPos.levelEquiv hd hE' hsort
          (h _ _ (fun D' hD' bs₁ bs₂ hbs =>
            ⟨fun _ => ⟨bs₁, bs₂, hbs, Term.LevelEquiv.refl _, Term.LevelEquiv.refl _⟩,
              decl.blockInstance_isTypeOfSort hT.1 hI.inst hD' _ _ _,
              decl.blockInstance_isTypeOfSort hT.1 hI.inst hD' _ _ _⟩)
            T' hT' c hc bs₁ bs₂ hbs rfl rfl _ hE' _ _
            (Nest.marks_rel₃ (r := fun P b _ => IndexRel.PosLe _ P b) (g := Sum.inr) _
              fun _ _ _ h => h)
            (innerNesting_posLe hr))
          (Telescope.LevelEquiv.refl _) (Subst.LevelEquiv.refl _) (Subst.LevelEquiv.refl _)⟩

/-- A reading reads at the inner use the type of a nested field or of the result of a nested
destructor of a block that is strictly positive in the type variables of the block at the marks of
this use. -/
theorem Reading.readsFieldType {α J : Type} (R : Reading sig ι α J) (hS : TypingSound sig ι)
    (hd : sig.Distinct) (use : NestUse) {sigT : Signature} (hent : sig.ValidEntries ι sigT)
    (hpre : sigT.HasPrelude) {decl : TypeDeclaration}
    (fresh : ∀ e ∈ sigT, ∀ D ∈ decl.names, D ∉ e.names) (I : Instance decl.sorts decl.grades)
    {Γ : Scope} (as : InstanceArgs decl.levels Γ decl.scope) {ctx : Context decl.levels Γ}
    {κ κ₁ : Universe decl.levels}
    {A₀ : Term decl.levels (Γ.extendBy (.family decl.varyingParams) decl.names.length)}
    (hA₀ : HasType sigT
      (ctx.blockVariables (decl.varyingTelescope I Level.var as) κ decl.names.length) A₀
      (.sort κ₁))
    (hpos : ∀ {e : Scope.Entry}
      (z : Var (Scope.extendBy [] (.family decl.varyingParams) decl.names.length) e),
      Term.Positive (use.inner.marks sigT decl) (Ren.liftBy _ _ Ren.empty z) A₀)
    (ρ : Fin decl.levels → Nat) : R.ReadsFieldType use.inner I as ctx κ A₀ ρ := by
  intro ν₁ ν₂ θ₁ θ₂ θ₁' θ₂' hν hE hNS _ s hr
  rw [use.inner_inner] at hNS hr
  have h := ReadsInstances.readsNested hS hent
    (R.readsInstances hS hd (fun e he => (hent e (hpre e he)).1) use sigT hent) hA₀ decl fresh ρ
    (fun x => x)
    (fun e x hx => by
      rw [Term.rename_id]
      rcases Var.cases_extendBy _ x with ⟨y, rfl⟩ | ⟨z, rfl⟩
      · rw [hν y] at hx
        exact nomatch hx
      · exact hpos z)
    hE hNS s (by rw [Term.rename_id]; exact hr)
  rwa [Term.rename_id] at h

/-- A reading reads at the use `field` the type of a nested field of a block that is an instance of
a codata type whose destructors may be recursive, whose arguments are strictly positive in the type
variables of the block at the marks of the types below the head of the type of a nested field. -/
theorem Reading.readsFieldType_head {α J : Type} (R : Reading sig ι α J) (hS : TypingSound sig ι)
    (hd : sig.Distinct) {sigT : Signature} (hent : sig.ValidEntries ι sigT)
    (hpre : sigT.HasPrelude) {decl : TypeDeclaration}
    (fresh : ∀ e ∈ sigT, ∀ D ∈ decl.names, D ∉ e.names) (I : Instance decl.sorts decl.grades)
    {Γ : Scope} (as : InstanceArgs decl.levels Γ decl.scope) {ctx : Context decl.levels Γ}
    {κ κ₁ : Universe decl.levels} {D : Name} {qs : List Quality} {ls : List (Level decl.levels)}
    {ps : List Grade} {Δ : Scope}
    {as₀ : InstanceArgs decl.levels (Γ.extendBy (.family decl.varyingParams) decl.names.length) Δ}
    (hA₀ : HasType sigT
      (ctx.blockVariables (decl.varyingTelescope I Level.var as) κ decl.names.length)
      (.inst D qs ls ps as₀) (.sort κ₁))
    (hpos : ∀ {e : Scope.Entry}
      (z : Var (Scope.extendBy [] (.family decl.varyingParams) decl.names.length) e),
      InstanceArgs.Positive (sigT.PositiveIn decl) (sigT.RecursiveAt D) (Ren.liftBy _ _ Ren.empty z)
        as₀)
    (ρ : Fin decl.levels → Nat) : R.ReadsFieldType .field I as ctx κ (.inst D qs ls ps as₀) ρ := by
  intro ν₁ ν₂ θ₁ θ₂ θ₁' θ₂' hν hE hNS hn s hr
  have hposA : ∀ (e : Scope.Entry) (x : Var _ e), (ν₁ x).isPlain = false →
      InstanceArgs.Positive (sigT.PositiveIn decl) (sigT.RecursiveAt D) x
        (as₀.rename fun x => x) := fun e x hx => by
    rw [InstanceArgs.rename_id_of (fun _ => rfl)]
    rcases Var.cases_extendBy _ x with ⟨y, rfl⟩ | ⟨z, rfl⟩
    · rw [hν y] at hx
      exact nomatch hx
    · exact hpos z
  have hpre' : sig.HasPrelude := fun e he => (hent e (hpre e he)).1
  have h := R.readsHeads hS hd hpre' .field sigT hent hA₀
    decl fresh ρ (fun x => x) hposA hE (fun x => hNS.isPlain x)
    (fun has => InstanceArgs.nestSubst hS hent
      (R.readsInstances hS hd hpre' .field sigT hent) decl fresh ρ
      (fun x => x) (sigT.RecursiveAt D) as₀ has hposA hE hNS)
    (by rw [Term.rename_id]; exact hn) s (by rw [Term.rename_id]; exact hr)
  rwa [Term.rename_id] at h

/-- The meaning of a nested field of a block, as annex 21 of RFC 36 gives it, for a type of the
field that a reading reads at the use `use`: the graphs of the nestings of the equality and of
run time read it, the relation between the instances of the block reads its positions, it is a type
of the sort of the field, and it is equal at two substitutions when the instances of the types of
the block at its positions are. -/
theorem Term.validBlockNest {sigT : Signature} (hS : TypingSound sig ι) (hd : sig.Distinct)
    (hent : sig.ValidEntries ι sigT) (hpre : sigT.HasPrelude) {decl : TypeDeclaration}
    (fresh : ∀ e ∈ sigT, ∀ D ∈ decl.names, D ∉ e.names) (I : Instance decl.sorts decl.grades)
    {Γ : Scope} (as : InstanceArgs decl.levels Γ decl.scope) {ctx : Context decl.levels Γ}
    {κ κ₁ : Universe decl.levels}
    {A₀ : Term decl.levels (Γ.extendBy (.family decl.varyingParams) decl.names.length)}
    (hA₀ : HasType sigT
      (ctx.blockVariables (decl.varyingTelescope I Level.var as) κ decl.names.length) A₀
      (.sort κ₁))
    (hκ : κ₁ ≼ κ) (hq : κ.quality = .type) (hdecl : .typeDeclaration decl ∈ sig)
    (hκI : κ = decl.sort I) {marks : Name → Nat → Prop}
    (hpos : ∀ {e : Scope.Entry}
      (z : Var (Scope.extendBy [] (.family decl.varyingParams) decl.names.length) e),
      Term.Positive marks (Ren.liftBy _ _ Ren.empty z) A₀)
    (ρ : Fin decl.levels → Nat) (use : NestUse)
    (hread : ∀ {α J : Type} (R : Reading sig ι α J), R.ReadsFieldType use I as ctx κ A₀ ρ)
    {σ₁ σ₂ : Subst 0 [] Γ}
    (hσ : EqSubst sig ι (ctx.atLevels ρ) σ₁ σ₂)
    (has : EqSubst sig ι ((decl.params I).atLevels ρ) ((as.atLevels ρ).subst σ₁).toSubst
      ((as.atLevels ρ).subst σ₂).toSubst) :
    (∀ R₁ R₂ : Name → NestLeaf, (∀ D, Term.LevelInvariant (R₁ D)) →
      (∀ D, Term.LevelInvariant (R₂ D)) → (∀ D B₁ B₂, ((decl.params I).atLevels ρ).instanceRel sig ι
        (fun D => (decl.blockInstance I D (.identity decl.scope)).atLevels ρ) D B₁ B₂ → ∀ t u,
          R₁ D B₁ t u ↔ R₂ D B₂ t u) →
      ∃ F, NestRel sig ι (κ.atLevels ρ).level.closedValue (fun m _ => levelRel sig ι m)
          (κ.atLevels ρ).quality
          (((A₀.subst (decl.blockFamilies I as)).blockNest decl.names).map R₁)
          (((A₀.subst (decl.blockFamilies I as)).atLevels ρ).subst σ₁) F ∧
        NestRel sig ι (κ.atLevels ρ).level.closedValue (fun m _ => levelRel sig ι m)
          (κ.atLevels ρ).quality
          (((A₀.subst (decl.blockFamilies I as)).blockNest decl.names).map R₂)
          (((A₀.subst (decl.blockFamilies I as)).atLevels ρ).subst σ₂) F) ∧
    (∀ (P : Program) (Q₁ Q₂ : Name → RunNestLeaf), (∀ D, Term.LevelInvariant (Q₁ D)) →
      (∀ D, Term.LevelInvariant (Q₂ D)) → (∀ D B₁ B₂,
        ((decl.params I).atLevels ρ).instanceRel sig ι
          (fun D => (decl.blockInstance I D (.identity decl.scope)).atLevels ρ) D B₁ B₂ →
        ∀ H t a, Q₁ D B₁ H t a ↔ Q₂ D B₂ H t a) →
      ∃ R, RunNestRel sig ι P (κ.atLevels ρ).level.closedValue (fun m _ => levelRel sig ι m)
          (((A₀.subst (decl.blockFamilies I as)).blockNest decl.names).map Q₁)
          (((A₀.subst (decl.blockFamilies I as)).atLevels ρ).subst σ₁) R ∧
        RunNestRel sig ι P (κ.atLevels ρ).level.closedValue (fun m _ => levelRel sig ι m)
          (((A₀.subst (decl.blockFamilies I as)).blockNest decl.names).map Q₂)
          (((A₀.subst (decl.blockFamilies I as)).atLevels ρ).subst σ₂) R) ∧
    NestPos sig ι (((decl.params I).atLevels ρ).positionRel sig ι
        (fun D => (decl.blockInstance I D (.identity decl.scope)).atLevels ρ) decl.varying
        ((as.atLevels ρ).subst σ₁).toSubst ((as.atLevels ρ).subst σ₂).toSubst)
      use (κ₁.atLevels ρ) ((A₀.subst (decl.blockFamilies I as)).blockNest decl.names)
      ((A₀.subst (decl.blockFamilies I as)).blockNest decl.names)
      (((A₀.subst (decl.blockFamilies I as)).atLevels ρ).subst σ₁)
      (((A₀.subst (decl.blockFamilies I as)).atLevels ρ).subst σ₂) ∧
    ((A₀.subst (decl.blockFamilies I as)).blockNest decl.names ≠ .plain →
      (((A₀.subst (decl.blockFamilies I as)).atLevels ρ).subst σ₁).IsTypeOfSort sig
        (κ₁.atLevels ρ).quality (κ₁.atLevels ρ).level.closedValue ∧
      (((A₀.subst (decl.blockFamilies I as)).atLevels ρ).subst σ₂).IsTypeOfSort sig
        (κ₁.atLevels ρ).quality (κ₁.atLevels ρ).level.closedValue) ∧
    ((∀ D ∈ decl.names, ∀ B₁ B₂, ((decl.params I).atLevels ρ).positionRel sig ι
        (fun D => (decl.blockInstance I D (.identity decl.scope)).atLevels ρ) decl.varying
        ((as.atLevels ρ).subst σ₁).toSubst ((as.atLevels ρ).subst σ₂).toSubst D B₁ B₂ →
        ValidEqTerm₀ sig ι B₁ B₂ (.sort (κ.atLevels ρ))) →
      ValidEqTerm₀ sig ι (((A₀.subst (decl.blockFamilies I as)).atLevels ρ).subst σ₁)
        (((A₀.subst (decl.blockFamilies I as)).atLevels ρ).subst σ₂) (.sort (κ₁.atLevels ρ))) := by
  subst hκI
  have hsort : ∀ D ∈ decl.names, ∀ σ : Subst 0 [] (Γ.extend decl.varyingParams.length),
      ∃ k, (((decl.blockInstance I D (as.boundVarying decl.varying)).atLevels ρ).subst
        σ).IsTypeOfSort sig .type k :=
    fun D hD σ => hq ▸ ⟨_, decl.blockInstance_isTypeOfSort hdecl I hD _ ρ σ⟩
  have hκρ : κ₁.atLevels ρ ≼ (decl.sort I).atLevels ρ := Universe.substLevels_bounded _ hκ
  have hrelPos : ∀ D τ₁ τ₂, EqSubst sig ι
      (Context.empty.append (((decl.varyingTelescope I Level.var as).atLevels ρ).subst σ₁))
      τ₁ τ₂ → ((decl.params I).atLevels ρ).positionRel sig ι
        (fun D => (decl.blockInstance I D (.identity decl.scope)).atLevels ρ) decl.varying
        ((as.atLevels ρ).subst σ₁).toSubst ((as.atLevels ρ).subst σ₂).toSubst D
        (((decl.blockInstance I D (as.boundVarying decl.varying)).atLevels ρ).subst
          (Subst.append σ₁ τ₁))
        (((decl.blockInstance I D (as.boundVarying decl.varying)).atLevels ρ).subst
          (Subst.append σ₂ τ₂)) :=
    fun D _ _ hτ => decl.positionRel_boundVarying I D as ρ has hτ
  -- Each reading reads the type of the field at the marks of the block.
  have key := fun {α J : Type} (R : Reading sig ι α J) (f₁ f₂ : Name → α) hdir =>
    Term.reads_blockFamilies (rd := R.rd use.inner) (rdH := R.rd use) (ν₁ := Nesting.plain)
      (ν₂ := Nesting.plain) hS hd hent hpre hdecl fresh I as hq hA₀ hpos ρ
      (fun _ h => nomatch h) hσ (NestSubst.refl _ σ₁ σ₂) f₁ f₂
      (fun hΛ hE hNS hn s hr => hread R (fun y => by rw [hΛ y]; rfl) hE hNS hn s hr) hdir
  have hmap : ∀ {α : Type} (f : Name → α),
      (A₀.subst (decl.blockFamilies I as)).nest (Nest.marks decl.names f) Nesting.plain =
        ((A₀.subst (decl.blockFamilies I as)).blockNest decl.names).map f :=
    fun f => (Term.blockNest_map _ f _).symm
  let E := ((decl.params I).atLevels ρ).positionRel sig ι
    (fun D => (decl.blockInstance I D (.identity decl.scope)).atLevels ρ) decl.varying
    ((as.atLevels ρ).subst σ₁).toSubst ((as.atLevels ρ).subst σ₂).toSubst
  have hP := key (posReading sig ι hd) E E fun D hD _ s U₁ U₂ hU hUs hr τ₁ τ₂ hτ =>
    (posReading sig ι hd).direct
      ((posReading sig ι hd).ok_of_plain ⟨rfl, Universe.preorder.refl _⟩ hq hU hUs hr)
      ⟨fun _ => hrelPos D τ₁ τ₂ hτ, decl.blockInstance_isTypeOfSort hdecl I hD _ ρ _,
        decl.blockInstance_isTypeOfSort hdecl I hD _ ρ _⟩
  refine ⟨fun R₁ R₂ hR₁ hR₂ hR => ?_, fun P Q₁ Q₂ hQ₁ hQ₂ hQ => ?_, ?_, fun hn => ?_,
    fun hinst => ?_⟩
  · have h := (key (nestReading sig ι hd _) R₁ R₂ fun D hD _ s U₁ U₂ hU _ hr τ₁ τ₂ hτ _ _ => by
        obtain rfl := hr.quality_of_univ hq hU
        have heq : R₂ D (((decl.blockInstance I D (as.boundVarying decl.varying)).atLevels
              ρ).subst (Subst.append σ₂ τ₂)) =
            R₁ D (((decl.blockInstance I D (as.boundVarying decl.varying)).atLevels ρ).subst
              (Subst.append σ₁ τ₁)) :=
          funext fun t => funext fun u =>
            propext (hR D _ _ (hrelPos D τ₁ τ₂ hτ).1 t u).symm
        exact ⟨_, .direct (hsort D hD _), heq ▸ .direct (hsort D hD _)⟩).1
      ((decl.sort I).atLevels ρ).quality fun _ _ h =>
        ⟨(nestReading sig ι hd _).plain ⟨Nat.le_refl _, rfl⟩ hκρ h,
          (nestReading sig ι hd _).plain ⟨Nat.le_refl _, rfl⟩ hκρ h⟩
    rw [hmap, hmap] at h
    exact h (Nest.map_rel₃ (fun D => hR₁ D) _) (Nest.map_rel₃ (fun D => hR₂ D) _)
  · have h := (key (runNestReading sig ι hd P _) Q₁ Q₂ fun D _ _ _ _ _ _ _ _ τ₁ τ₂ hτ _ _ => by
        have heq : Q₂ D (((decl.blockInstance I D (as.boundVarying decl.varying)).atLevels
              ρ).subst (Subst.append σ₂ τ₂)) =
            Q₁ D (((decl.blockInstance I D (as.boundVarying decl.varying)).atLevels ρ).subst
              (Subst.append σ₁ τ₁)) :=
          funext fun H => funext fun t => funext fun a =>
            propext (hQ D _ _ (hrelPos D τ₁ τ₂ hτ).1 H t a).symm
        exact ⟨_, .direct, heq ▸ .direct⟩).1 () fun _ _ h =>
        ⟨(runNestReading sig ι hd P _).plain (i := ()) (Nat.le_refl _) hκρ h,
          (runNestReading sig ι hd P _).plain (i := ()) (Nat.le_refl _) hκρ h⟩
    rw [hmap, hmap] at h
    exact h (Nest.map_rel₃ (fun D => hQ₁ D) _) (Nest.map_rel₃ (fun D => hQ₂ D) _)
  · have h := hP.1 (κ₁.atLevels ρ) fun _ _ h =>
      ⟨(posReading sig ι hd).plain ⟨rfl, Universe.preorder.refl _⟩ (Universe.preorder.refl _) h,
        (posReading sig ι hd).plain ⟨rfl, Universe.preorder.refl _⟩ (Universe.preorder.refl _) h⟩
    exact h rfl E (fun _ _ _ _ _ h h₁ h₂ => Context.positionRel_levelEquiv h h₁ h₂) _
      (Term.nest_marks_rel₃ (Nest.marks_rel₃ (r := fun P b _ => IndexRel.PosLe _ P b) (g := id) _
        fun _ _ _ h => h) (fun _ _ => .plain) _)
  · exact hP.2 (by
      rw [hmap]
      exact Nest.isPlain_eq_false fun h => hn (Nest.map_eq_plain.1 h))
  · have hE : EqSubst sig ι
        ((ctx.blockVariables (decl.varyingTelescope I Level.var as) (decl.sort I)
          decl.names.length).atLevels ρ)
        (Subst.snocNames (e := .family decl.varyingParams) σ₁
          (fun D => ((decl.blockInstance I D (as.boundVarying decl.varying)).atLevels ρ).subst
            (Subst.liftN decl.varyingParams.length σ₁)) decl.names)
        (Subst.snocNames (e := .family decl.varyingParams) σ₂
          (fun D => ((decl.blockInstance I D (as.boundVarying decl.varying)).atLevels ρ).subst
            (Subst.liftN decl.varyingParams.length σ₂)) decl.names) := by
      rw [Context.atLevels, Context.blockVariables_substLevels]
      exact EqSubst.blockVariables hσ decl.names fun D hD τ₁ τ₂ hτ => by
        rw [Term.subst_append, Term.subst_append]
        exact hinst D hD _ _ (hrelPos D τ₁ τ₂ hτ)
    have h := (hS.hasType hent hA₀ ρ).2 _ _ hE
    rw [← decl.blockFamilies_atLevels_subst, ← decl.blockFamilies_atLevels_subst] at h
    exact h

end

end Sic.Core
