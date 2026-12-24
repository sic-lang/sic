module

public import Sic.Core.Soundness.Nesting.BlockVariables
public import Sic.Core.Soundness.Nesting.Equality
public import Sic.Core.Soundness.Nesting.Positions
public import Sic.Core.Soundness.Nesting.RunTime
import Sic.Core.Soundness.DeclaredTypes
import Sic.Core.Soundness.Substitution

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
types are of sorts of the quality of the sort of the field, and the two types are equal when the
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
    NestSubst sig ι R.tied (R.rd use.inner)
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

/-- The reading of the positions of two nested types.
A position is the relation of the types that it holds, so that the types of a block nested in
another one and those at the positions of the arguments of its types are read alike.
Two types with the same positions are read when they hold related types at the positions of each
nesting whose relations hold what those of their positions do.
These relations hold of types equal to related ones up to the values of their levels, so that the
destructors of a codata type, read at the values of the levels of its instance, hold related
instances at their positions at the levels of the instance, at which `NestPos` reads them.
Under the condition `tie`, the types at the positions are equal, and the two types are instances at
equal arguments. -/
def posReading (sig : Signature) (ι : Interpretation) (tie : Bool) :
    Reading sig ι (Term 0 [] → Term 0 [] → Prop) Unit where
  rd use _ τ₁ τ₂ A₁ A₂ := τ₁ = τ₂ → ∀ ⦃β : Type⦄ (E : β → Term 0 [] → Term 0 [] → Prop),
    (∀ b A₁ A₂ A₁' A₂', E b A₁ A₂ → Term.LevelEquiv A₁ A₁' → Term.LevelEquiv A₂ A₂' →
      E b A₁' A₂') → ∀ τ : Nest β, Nest.Rel (IndexRel.PosLe E) τ₁ τ →
        NestPos sig ι tie E use τ τ A₁ A₂
  dr use _ m₁ m₂ Γ _ ν₁ ν₂ ds θ₁ θ₂ := m₁ = m₂ → @Eq (Nesting _ Γ) ν₁ ν₂ →
    ∀ ⦃β : Type⦄ (E : β → Term 0 [] → Term 0 [] → Prop),
    (∀ b A₁ A₂ A₁' A₂', E b A₁ A₂ → Term.LevelEquiv A₁ A₁' → Term.LevelEquiv A₂ A₂' →
      E b A₁' A₂') → ∀ (m : Name → Option β) (ν : Nesting β Γ),
      Nest.MarksRel₃ (fun P b _ => IndexRel.PosLe E P b) m₁ m m →
      Nesting.Rel (IndexRel.PosLe E) @ν₁ @ν → NestDesPos sig ι tie E use m m @ν @ν ds @θ₁ @θ₂
  ok := fun _ _ => True
  tied := tie
  plain := fun _ _ _ _ _ _ _ _ h => by
    cases h
    exact .plain
  nil := fun _ _ _ _ _ _ _ _ _ => .nil
  plain_head := by
    intro _ _ _ _ _ m₁ m₂ Γ d ns ps p q ς Θ B ψ ds ν₁ ν₂ θ₁ θ₂ θ₁' θ₂' hν₁ _ _ hΘ₁ _ _ _ hB₁ _ hds
      hm hν β E hE m ν hmr hνr
    have hpl := (Term.nest_marks_rel₃ hmr (Nesting.liftN_rel₃ ps.length hνr) B).eq_plain.1.2 hν₁
    refine .cons hpl hpl fun f₁ f₂ hf => hds f₁ f₂ (fun τ₁ τ₂ hτ => by
      have h := hf τ₁ τ₂ (hΘ₁ ▸ hτ)
      rwa [hB₁] at h) hm ?_ E hE m _ hmr (Nesting.lift_rel₃ hνr)
    obtain rfl : @ν₁ = @ν₂ := hν
    rfl
  nested_head := by
    intro _ _ _ _ m₁ m₂ Γ d ns ps p q ς Θ B κ₁ ψ ds ν₁ ν₂ θ₁ θ₂ θ₁' θ₂' _ _ _ hΘ₁ _ _ hrd _ hds
      hm hν β E hE m ν hmr hνr
    subst hm
    obtain rfl : @ν₁ = @ν₂ := hν
    exact .nested (fun τ₁ τ₂ hτ => hrd () trivial τ₁ τ₂ (hΘ₁ ▸ hτ) rfl E hE _
        (Term.nest_marks_rel₃ hmr (Nesting.liftN_rel₃ ps.length hνr) B))
      fun f₁ f₂ => hds f₁ f₂ rfl rfl E hE m _ hmr (Nesting.lift_rel₃ hνr)
  blk := fun _ P₁ P₂ B₁ B₂ => P₁ = P₂ → P₁ B₁ B₂
  direct := fun _ _ h e _ _ _ _ hr => by
    cases hr with
    | direct hr => exact .direct (hr _ _ (h (Nest.direct.inj e)))
  ok_of_plain := fun _ _ _ _ => trivial
  inst := by
    intro _ _ decl D T qs ls ps as₁ as₂ as₁' as₂' νs₁ νs₂ hT hI hrec hlift hcl hadm hctx hargs hNS _
    have hinst : ∀ a : InstanceArgs 0 [] decl.scope, Term.LevelEquiv
        (((decl.blockInstance hI.inst D (.identity decl.scope)).atLevels
          fun x => (hI.levelSubst x).closedValue).subst
          ((a.uniform decl.varying).withVarying (a.varying decl.varying)).toSubst)
        (.inst D qs ls ps a) := fun a => by
      rw [InstanceArgs.withVarying_split]
      exact decl.blockInstance_atLevels_subst hI a D
    refine ⟨(), trivial, fun hfin e β E hE τ hr => ?_⟩
    cases Nest.inst.inj e
    cases hr with
    | inst hr =>
    refine .codata hT hI hadm (Level.ListEquiv.refl _) hrec hlift (fun h => (hcl h).1)
      ((decl.varyingRel sig ι hI as₁ as₁' as₂ as₂').on (decl.Reaches hI.inst D)) as₁ as₂ hctx
      hargs
      (fun y hy bs₁ bs₂ hbs => ⟨hy, bs₁, bs₂, hbs, decl.blockInstance_atLevels_subst hI _ y,
        decl.blockInstance_atLevels_subst hI _ y⟩)
      (fun _ _ _ _ ⟨_, bs₁, bs₂, _, e₁, e₂⟩ => ⟨bs₁, bs₂,
        e₁.symm.trans (decl.blockInstance_atLevels_subst hI
          ((as₁'.uniform decl.varying).withVarying bs₁) _),
        e₂.symm.trans (decl.blockInstance_atLevels_subst hI
          ((as₂'.uniform decl.varying).withVarying bs₂) _)⟩)
      (fun T' hT' ls₁' ls₂' hI' a₁ a₂ ⟨hD, bs₁, bs₂, hbs, e₁, e₂⟩ => ?_)
      (fun ht => ?_) (fun ht x => ?_) fun ht {_ _} X {_ _} hX τ₁ τ₂ hτ => ?_
    rotate_left
    · rw [InstanceArgs.toSubst_inj fun y => (hNS.tied ht y).1,
        InstanceArgs.toSubst_inj fun y => (hNS.tied ht y).2]
      exact ⟨InstanceArgs.LevelEquiv.refl _, InstanceArgs.LevelEquiv.refl _⟩
    · have hx := Nesting.ofArgs_rel₃ hr _ x
      cases hp : (Nesting.ofArgs νs₁ x).isPlain with
      | true =>
        have e : Nesting.ofArgs _ x = .plain := hx.eq_plain.1.2 (Nest.isPlain_iff.1 hp)
        rw [e]
        exact .plain
      | false => exact hNS.var x hp () (fun _ _ _ _ τ h => by cases h; exact .plain) rfl E hE _ hx
    · have hx := Nesting.ofArgs_rel₃ hr _ X
      cases hp : (Nesting.ofArgs νs₁ X).isPlain with
      | true =>
        have e : Nesting.ofArgs _ X = .plain := hx.eq_plain.1.2 (Nest.isPlain_iff.1 hp)
        rw [e]
        exact .plain
      | false =>
        rw [← InstanceArgs.toSubst_inj fun y => ((hNS.tied ht y).1).symm] at hτ
        exact hNS.secondOrder X hX hp () τ₁ τ₂ hτ (fun _ _ _ _ τ h => by cases h; exact .plain) rfl
          E hE _ hx
    obtain ⟨_, _, he₁, hls, hσ₁⟩ := decl.blockInstance_atLevels_subst_inv hI e₁
    obtain ⟨-, -, -, rfl, -, he₁⟩ := Term.inst.inj he₁
    cases he₁
    obtain ⟨_, _, he₂, -, hσ₂⟩ := decl.blockInstance_atLevels_subst_inv hI e₂
    obtain ⟨-, -, -, rfl, -, he₂⟩ := Term.inst.inj he₂
    cases he₂
    have hE' := elim_levelEquiv
      (P := (decl.varyingRel sig ι hI as₁ as₁' as₂ as₂').on (decl.Reaches hI.inst D))
      (P' := (decl.varyingRel sig ι hI as₁ as₁' as₂ as₂').on (decl.Reaches hI.inst D)) hE
      fun _ _ _ _ _ h h₁ h₂ => ⟨h.1, h.2.levelEquiv h₁ h₂⟩
    exact NestDesPos.levelEquiv hE'
      (hfin _ _ (fun _ _ hS bs₁ bs₂ hbs _ =>
        ⟨hS, bs₁, bs₂, hbs, Term.LevelEquiv.refl _, Term.LevelEquiv.refl _⟩) T' hT' hD
        bs₁ bs₂ hbs rfl rfl _ hE' _ _
        (Nest.marks_rel₃ (r := fun P b _ => IndexRel.PosLe _ P b) (g := Sum.inr) _
          fun _ _ _ h => h)
        (innerNesting_posLe hr))
      (Destructors.substLevels_levelEquiv (fun i => Level.equivalence.trans
        (Level.ofNat_closedValue _) (hls.getFin hI.levels hI'.levels i)) _) hσ₁ hσ₂
  tr _ m₁ m₂ Γ _ ν₁ ν₂ Θ θ₁ θ₂ := m₁ = m₂ → @Eq (Nesting _ Γ) ν₁ ν₂ →
    ∀ ⦃β : Type⦄ (E : β → Term 0 [] → Term 0 [] → Prop),
    (∀ b A₁ A₂ A₁' A₂', E b A₁ A₂ → Term.LevelEquiv A₁ A₁' → Term.LevelEquiv A₂ A₂' →
      E b A₁' A₂') → ∀ (m : Name → Option β) (ν : Nesting β Γ),
      Nest.MarksRel₃ (fun P b _ => IndexRel.PosLe E P b) m₁ m m →
      Nesting.Rel (IndexRel.PosLe E) @ν₁ @ν → NestTelPos sig ι tie E .map m m @ν @ν Θ @θ₁ @θ₂
  tr_nil := fun _ _ _ _ _ _ _ _ _ => .nil
  plain_field := by
    intro _ _ _ _ m₁ m₂ Γ ps q p A Θ ν₁ ν₂ θ₁ θ₂ hν₁ _ _ _ _ hΘ hm hν β E hE m ν hmr hνr
    have hpl := (Term.nest_marks_rel₃ hmr hνr A).eq_plain.1.2 hν₁
    refine .cons hpl hpl fun a₁ a₂ ha => hΘ a₁ a₂ ha hm ?_ E hE m _ hmr (Nesting.lift_rel₃ hνr)
    obtain rfl : @ν₁ = @ν₂ := hν
    rfl
  nested_field := by
    intro _ m₁ m₂ Γ ps q p A Θ ν₁ ν₂ θ₁ θ₂ _ _ _ _ hA _ hΘ hm hν β E hE m ν hmr hνr
    subst hm
    obtain rfl : @ν₁ = @ν₂ := hν
    exact .nested (hA rfl E hE _ (Term.nest_marks_rel₃ hmr hνr A))
      fun a₁ a₂ => hΘ a₁ a₂ rfl rfl E hE m _ hmr (Nesting.lift_rel₃ hνr)
  recursive_field := by
    intro _ m₁ m₂ Γ ps q p D qs ls ps' Δ as Θ ν₁ ν₂ θ₁ θ₂ P₁ P₂ hP₁ hP₂ hP hΘ hm hν β E hE m ν
      hmr hνr
    subst hm
    obtain rfl : @ν₁ = @ν₂ := hν
    have hr := Term.nest_marks_rel₃ hmr hνr (.inst D qs ls ps' as)
    rw [Term.nest, hP₁] at hr
    refine .nested ?_ fun a₁ a₂ => hΘ a₁ a₂ rfl rfl E hE m _ hmr (Nesting.lift_rel₃ hνr)
    generalize Term.nest m @ν (.inst D qs ls ps' as) = τ at hr
    cases hr with
    | direct hr => exact .direct (hr _ _ (hP (Option.some.inj (hP₁.symm.trans hP₂))))
  instData := fun {_ decl _ _ _ _ _ as₁ as₂ as₁' as₂' _ _} hT hI hdir _ hctx hargs _ =>
    ⟨(), trivial, fun h e β E hE τ hr => by
      cases Nest.inst.inj e
      cases hr with
      | inst hr =>
      have hE' := elim_levelEquiv
        (P := decl.EqualInstances sig ι hI.toAsMany (fun x => (hI.levelSubst x).closedValue)
          as₁' as₂' as₁ as₂) hE
        fun _ _ _ _ _ h h₁ h₂ => TypeDeclaration.EqualInstances.levelEquiv
          (InstanceArgs.LevelEquiv.refl _) (InstanceArgs.LevelEquiv.refl _) h h₁ h₂
      exact .data hT hI (Level.ListEquiv.refl _) hdir _ _ hctx hargs fun T' hT' c hc bs₁ bs₂ hbs =>
        h _ _ (fun _ _ bs₁ bs₂ hbs _ =>
            ⟨bs₁, bs₂, hbs, Term.LevelEquiv.refl _, Term.LevelEquiv.refl _⟩)
          T' hT' c hc bs₁ bs₂ hbs rfl rfl _ hE' _ _
          (Nest.marks_rel₃ (r := fun P b _ => IndexRel.PosLe _ P b) (g := Sum.inr) _
            fun _ _ _ h => h)
          (innerNesting_posLe hr)⟩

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
run time read it, the relation between the instances of the block reads its positions, it is of a
sort of the quality of the sort of the field, and it is equal at two substitutions, as are the
arguments of the instances along its nesting, when the instances of the types of the block at its
positions are. -/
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
    NestPos sig ι false (((decl.params I).atLevels ρ).positionRel sig ι
        (fun D => (decl.blockInstance I D (.identity decl.scope)).atLevels ρ) decl.varying
        ((as.atLevels ρ).subst σ₁).toSubst ((as.atLevels ρ).subst σ₂).toSubst)
      use ((A₀.subst (decl.blockFamilies I as)).blockNest decl.names)
      ((A₀.subst (decl.blockFamilies I as)).blockNest decl.names)
      (((A₀.subst (decl.blockFamilies I as)).atLevels ρ).subst σ₁)
      (((A₀.subst (decl.blockFamilies I as)).atLevels ρ).subst σ₂) ∧
    ((A₀.subst (decl.blockFamilies I as)).blockNest decl.names ≠ .plain →
      (∃ k, (((A₀.subst (decl.blockFamilies I as)).atLevels ρ).subst σ₁).IsTypeOfSort sig
        (κ₁.atLevels ρ).quality k) ∧
      ∃ k, (((A₀.subst (decl.blockFamilies I as)).atLevels ρ).subst σ₂).IsTypeOfSort sig
        (κ₁.atLevels ρ).quality k) ∧
    ((∀ D ∈ decl.names, ∀ B₁ B₂, ((decl.params I).atLevels ρ).positionRel sig ι
        (fun D => (decl.blockInstance I D (.identity decl.scope)).atLevels ρ) decl.varying
        ((as.atLevels ρ).subst σ₁).toSubst ((as.atLevels ρ).subst σ₂).toSubst D B₁ B₂ →
        ValidEqTerm₀ sig ι B₁ B₂ (.sort (κ.atLevels ρ))) →
      ValidEqTerm₀ sig ι (((A₀.subst (decl.blockFamilies I as)).atLevels ρ).subst σ₁)
        (((A₀.subst (decl.blockFamilies I as)).atLevels ρ).subst σ₂) (.sort (κ₁.atLevels ρ)) ∧
      NestPos sig ι true (((decl.params I).atLevels ρ).positionRel sig ι
          (fun D => (decl.blockInstance I D (.identity decl.scope)).atLevels ρ) decl.varying
          ((as.atLevels ρ).subst σ₁).toSubst ((as.atLevels ρ).subst σ₂).toSubst)
        use ((A₀.subst (decl.blockFamilies I as)).blockNest decl.names)
        ((A₀.subst (decl.blockFamilies I as)).blockNest decl.names)
        (((A₀.subst (decl.blockFamilies I as)).atLevels ρ).subst σ₁)
        (((A₀.subst (decl.blockFamilies I as)).atLevels ρ).subst σ₂)) := by
  subst hκI
  have hsort : ∀ D ∈ decl.names, ∀ σ : Subst 0 [] (Γ.extend decl.varyingParams.length),
      ∃ k, (((decl.blockInstance I D (as.boundVarying decl.varying)).atLevels ρ).subst
        σ).IsTypeOfSort sig .type k :=
    fun D hD σ => hq ▸ decl.blockInstance_isTypeOfSort hdecl I hD _ ρ σ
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
  have key := fun {α J : Type} (R : Reading sig ι α J) (f₁ f₂ : Name → α) hinst hdir =>
    Term.reads_blockFamilies (rd := R.rd use.inner) (rdH := R.rd use) (ν₁ := Nesting.plain)
      (ν₂ := Nesting.plain) hS hd hent hpre hdecl fresh I as hq hA₀ hpos ρ
      (fun _ h => nomatch h) hσ (NestSubst.refl _ σ₁ σ₂) f₁ f₂ hinst
      (fun hΛ hE hNS hn s hr => hread R (fun y => by rw [hΛ y]; rfl) hE hNS hn s hr) hdir
  have hmap : ∀ {α : Type} (f : Name → α),
      (A₀.subst (decl.blockFamilies I as)).nest (Nest.marks decl.names f) Nesting.plain =
        ((A₀.subst (decl.blockFamilies I as)).blockNest decl.names).map f :=
    fun f => (Term.blockNest_map _ f _).symm
  let E := ((decl.params I).atLevels ρ).positionRel sig ι
    (fun D => (decl.blockInstance I D (.identity decl.scope)).atLevels ρ) decl.varying
    ((as.atLevels ρ).subst σ₁).toSubst ((as.atLevels ρ).subst σ₂).toSubst
  have hP := fun (tie : Bool) hinst =>
    key (posReading sig ι tie) E E hinst fun D _ _ _ _ _ _ _ τ₁ τ₂ hτ => by
      intro _ _ _ _ _ hr
      cases hr with
      | direct hr => exact .direct (hr _ _ (hrelPos D τ₁ τ₂ hτ))
  have hposE := fun (tie : Bool) hinst =>
    (hP tie hinst).1 () (fun _ _ h => ⟨(posReading sig ι tie).plain (κ := κ₁.atLevels ρ) trivial
      (Universe.preorder.refl _) h, (posReading sig ι tie).plain (κ := κ₁.atLevels ρ) trivial
      (Universe.preorder.refl _) h⟩) rfl E
      (fun _ _ _ _ _ h h₁ h₂ => Context.positionRel_levelEquiv h h₁ h₂) _
      (Term.nest_marks_rel₃ (Nest.marks_rel₃ (r := fun P b _ => IndexRel.PosLe _ P b) (g := id) _
        fun _ _ _ h => h) (fun _ _ => .plain) _)
  refine ⟨fun R₁ R₂ hR₁ hR₂ hR => ?_, fun P Q₁ Q₂ hQ₁ hQ₂ hQ => ?_,
    hposE false (fun h => nomatch h), fun hn => ?_, fun hinst => ?_⟩
  · have h := (key (nestReading sig ι hd _) R₁ R₂ (fun h => nomatch h)
        fun D hD _ s U₁ U₂ hU hr τ₁ τ₂ hτ _ _ => by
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
  · have h := (key (runNestReading sig ι hd P _) Q₁ Q₂ (fun h => nomatch h)
        fun D _ _ _ _ _ _ _ τ₁ τ₂ hτ _ _ => by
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
  · exact (hP false (fun h => nomatch h)).2 (by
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
    exact ⟨h, hposE true fun _ D hD τ₁ τ₂ hτ => hinst D hD _ _ (hrelPos D τ₁ τ₂ hτ)⟩

end

end Sic.Core
