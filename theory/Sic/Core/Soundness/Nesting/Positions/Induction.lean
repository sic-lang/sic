module

public import Sic.Core.Meaning
public import Sic.Core.Meaning.Levels.Substitution
public import Sic.Core.Nesting.Relation
import Sic.Core.Soundness.Levels
import Sic.Core.Soundness.Nesting.Positions
import Sic.Core.Soundness.Substitution
import Sic.Core.Substitution.Nesting
import Sic.Core.Syntax.Signature

/-!
# Induction on the Positions of the Nested Types

This module proves the induction on the relation of two closed types that hold related types at the
positions of their nestings.
At a codata type, the family of the instances of its block is closed under the change of the levels
of the instances, and relates only instances of the type, so that a property of the positions reads
it at any of its pairs, as the coinduction on the observations of a map needs.

ADE have no declared types, and no nesting.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

section

variable {sig : Signature} {ι : Interpretation}

/-- A property of types with a nesting. -/
abbrev PosMotive : Type 1 :=
  {α : Type} → (α → Term 0 [] → Term 0 [] → Prop) → Nest α → Term 0 [] → Term 0 [] → Prop

/-- A property of the fields of a constructor with their marks and the nestings of their scope. -/
abbrev PosFieldsMotive : Type 1 :=
  {α : Type} → (α → Term 0 [] → Term 0 [] → Prop) → (Name → Option α) → {Γ : Scope} →
    Nesting α Γ → {ps : List Parameter} → Telescope 0 Γ ps → Subst 0 [] Γ → Subst 0 [] Γ → Prop

variable (sig ι) in
/-- The cases of an induction on the positions of two types: a property `M` of two types and a
property `MF` of the fields of a constructor at two substitutions hold at each constructor of
`NestPos` when they hold at the types and at the fields that it reads.
With the boolean `e`, the two types of a result with a position are read at the same arguments,
rather than at two equal ones, as `NestPos` reads them: the property then also holds of types that
are related at the same arguments alone. -/
structure PosInduction (e : Bool) (M : PosMotive) (MF : PosFieldsMotive) : Prop where
  /-- No position. -/
  plain : ∀ {α : Type} {E : α → Term 0 [] → Term 0 [] → Prop} {A₁ A₂ : Term 0 []},
    M E .plain A₁ A₂
  /-- A position. -/
  direct : ∀ {α : Type} {E : α → Term 0 [] → Term 0 [] → Prop} {a : α} {A₁ A₂ : Term 0 []},
    E a A₁ A₂ → M E (.direct a) A₁ A₂
  /-- An admissible instance of a codata type, whose family `P` relates only instances of the types
  that it reaches, at the uniform arguments of the two instances and at levels of the same values
  as theirs, and is closed under the change of the levels, and the destructors of whose block have
  the property at each pair of `P`. -/
  codata : ∀ {α : Type} {E : α → Term 0 [] → Term 0 [] → Prop} {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
    {ls ls₂ : List (Level 0)} {ps : List Grade} {as as₂ : InstanceArgs 0 [] decl.scope}
    {νs : List (Nest α)}, sig.HasCodataType D decl T → ∀ hI : decl.AsMany qs ls ps,
    decl.constraint hI.inst → Level.ListEquiv ls ls₂ →
    ∀ P : Name → Term 0 [] → Term 0 [] → Prop,
    P D (.inst D qs ls ps as) (.inst D qs ls₂ ps as₂) →
    (∀ y B₁ B₂ B₁' B₂', P y B₁ B₂ → Term.LevelEquiv B₁ B₁' → Term.LevelEquiv B₂ B₂' →
      P y B₁' B₂') →
    (∀ y B₁ B₂, P y B₁ B₂ → decl.Reaches hI.inst D y ∧ ∃ bs₁ bs₂ : Args 0 [] decl.varyingParams,
      Term.LevelEquiv B₁ (.inst y qs ls ps ((as.uniform decl.varying).withVarying bs₁)) ∧
      Term.LevelEquiv B₂ (.inst y qs ls₂ ps ((as₂.uniform decl.varying).withVarying bs₂))) →
    (∀ T' ∈ decl.codataTypes, ∀ (l₁ l₂ : List (Level 0)) (hI₁ : decl.AsMany qs l₁ ps)
      (as₁ as₂ : InstanceArgs 0 [] decl.scope),
      P T'.name (.inst T'.name qs l₁ ps as₁) (.inst T'.name qs l₂ ps as₂) →
      ∀ f₁ f₂ : Observations,
      (∀ {d : Name} {p q ς : Grade} {ps' : List Parameter} {Ξ : Scope} {Θ : Telescope 0 Ξ ps'}
        {B : Term 0 (Ξ.extend ps'.length)} {ψ : ResultOwnership Grade ps'.length}
        (hpos : ((T'.body hI.inst).substLevels hI₁.levelSubst).Pos d p q ς Ξ Θ B ψ),
        B.nest (Nest.marks decl.names .inr)
          (Nesting.liftN ps'.length (hpos.nesting (innerNesting νs))) = .plain →
        ∀ ts us : Args 0 [] ps',
        EqSubst sig ι (Context.empty.append (Θ.subst (hpos.obsSubst f₁ as₁.toSubst)))
          ts.toSubst us.toSubst →
        ValidEqTerm₀ sig ι ((f₁ d ps').subst ts.toSubst) ((f₂ d ps').subst us.toSubst)
          (B.subst (Subst.append (hpos.obsSubst f₁ as₁.toSubst) ts.toSubst))) →
      ∀ {d : Name} {p q ς : Grade} {ps' : List Parameter} {Ξ : Scope} {Θ : Telescope 0 Ξ ps'}
        {B : Term 0 (Ξ.extend ps'.length)} {ψ : ResultOwnership Grade ps'.length}
        (hpos : ((T'.body hI.inst).substLevels hI₁.levelSubst).Pos d p q ς Ξ Θ B ψ)
        (ts us : Args 0 [] ps'),
      EqSubst sig ι (Context.empty.append (Θ.subst (hpos.obsSubst f₁ as₁.toSubst)))
        ts.toSubst us.toSubst →
      ∀ us' : Args 0 [] ps',
      ((e → B.nest (Nest.marks decl.names .inr)
        (Nesting.liftN ps'.length (hpos.nesting (innerNesting νs))) = .plain) → us' = us) →
      (e → B.nest (Nest.marks decl.names .inr)
        (Nesting.liftN ps'.length (hpos.nesting (innerNesting νs))) ≠ .plain → us' = ts) →
      M (Sum.elim E P) (B.nest (Nest.marks decl.names .inr)
          (Nesting.liftN ps'.length (hpos.nesting (innerNesting νs))))
        (B.subst (Subst.append (hpos.obsSubst f₁ as₁.toSubst) ts.toSubst))
        (B.subst (Subst.append (hpos.obsSubst f₂ as₂.toSubst) us'.toSubst))) →
    M E (.inst νs) (.inst D qs ls ps as) (.inst D qs ls₂ ps as₂)
  /-- An instance of a data type, whose fields have the property at the recursive instances of the
  type. -/
  data : ∀ {α : Type} {E : α → Term 0 [] → Term 0 [] → Prop} {decl : TypeDeclaration} {D : Name}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
    {ls₁ ls₂ : List (Level 0)} {ps : List Grade} {as₁ as₂ : InstanceArgs 0 [] decl.scope}
    {νs : List (Nest α)}, sig.HasDataType D decl T → ∀ hI : decl.AsMany qs ls₁ ps,
    Level.ListEquiv ls₁ ls₂ →
    (∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors,
      ∀ ν ∈ (c.fields hI.inst).nest decl.names, ∀ νs, ν ≠ .inst νs) →
    ∀ a₁ a₂ : InstanceArgs 0 [] decl.scope,
    ValidCtx₀ sig ι ((decl.params hI.inst).atLevels fun x => (hI.levelSubst x).closedValue) →
    EqSubst sig ι ((decl.params hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
      ((a₁.uniform decl.varying).withVarying (as₁.varying decl.varying)).toSubst
      ((a₂.uniform decl.varying).withVarying (as₂.varying decl.varying)).toSubst →
    (∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors, ∀ bs₁ bs₂ : Args 0 [] decl.varyingParams,
      EqSubst sig ι ((decl.params hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
        ((a₁.uniform decl.varying).withVarying bs₁).toSubst
        ((a₂.uniform decl.varying).withVarying bs₂).toSubst →
      MF (Sum.elim E (decl.EqualInstances sig ι hI.toAsMany
          (fun x => (hI.levelSubst x).closedValue) as₁ as₂ a₁ a₂))
        (Nest.marks decl.names .inr) (innerNesting νs)
        ((c.fields hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
        ((as₁.uniform decl.varying).withVarying bs₁).toSubst
        ((as₂.uniform decl.varying).withVarying bs₂).toSubst) →
    M E (.inst νs) (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂)
  /-- No field. -/
  nil : ∀ {α : Type} {E : α → Term 0 [] → Term 0 [] → Prop} {m : Name → Option α} {Γ : Scope}
    {ν : Nesting α Γ} {θ₁ θ₂ : Subst 0 [] Γ}, MF E m @ν .nil @θ₁ @θ₂
  /-- A field, whose type has the property, before the fields that have it at the terms for this
  field that are equal when its type has no position. -/
  cons : ∀ {α : Type} {E : α → Term 0 [] → Term 0 [] → Prop} {m : Name → Option α} {Γ : Scope}
    {ν : Nesting α Γ} {ps : List Parameter} {q : Grade} {p : Parameter} {A : Term 0 Γ}
    {Θ : Telescope 0 (.var :: Γ) ps} {θ₁ θ₂ : Subst 0 [] Γ},
    M E (A.nest m @ν) (A.subst θ₁) (A.subst θ₂) →
    (∀ a₁ a₂, (A.nest m @ν = .plain → ValidEqTerm₀ sig ι a₁ a₂ (A.subst θ₁)) →
      MF E m (Nesting.lift (e := .var) @ν) Θ (Subst.snoc (e := .var) θ₁ a₁)
        (Subst.snoc (e := .var) θ₂ a₂)) →
    MF E m @ν (.cons q p A Θ) @θ₁ @θ₂

variable {M : PosMotive} {MF : PosFieldsMotive}

mutual

/-- The induction at types equal to the related ones up to the values of their levels, and at a
relation that relates what `E` does at the objects `o` of the nestings. -/
theorem PosInduction.levelEquiv (hM : PosInduction sig ι false M MF) (hd : sig.Distinct) :
    {α : Type} → {E E' : α → Term 0 [] → Term 0 [] → Prop} → {o : α → Prop} →
      (∀ a A₁ A₂ A₁' A₂', o a → E a A₁ A₂ → Term.LevelEquiv A₁ A₁' → Term.LevelEquiv A₂ A₂' →
        E' a A₁' A₂') →
      {use : NestUse} → {κ : Universe 0} → {τ₁ τ₂ : Nest α} → {A₁ A₂ A₁' A₂' : Term 0 []} →
      Nest.All o τ₁ → NestPos sig ι E use κ τ₁ τ₂ A₁ A₂ → Term.LevelEquiv A₁ A₁' →
      Term.LevelEquiv A₂ A₂' →
      M E' τ₁ A₁' A₂'
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, .plain _ _, _, _ => hM.plain
  | _, _, _, _, hE, _, _, _, _, _, _, _, _, ho, .direct h _ _ _, h₁, h₂ => by
    cases ho with
    | direct ho => exact hM.direct (hE _ _ _ _ _ ho h h₁ h₂)
  | α, _, _, o, hE, _, _, _, _, _, _, _, _, ho, .codata (decl := decl) (D := D) (T := T)
      (qs := qs) (ps := ps) h hI hadm hls _ _ _ _ P _ hP hu hS, h₁, h₂ => by
    cases ho with
    | inst ho =>
    cases h₁ with
    | inst _ _ _ hls₁ has₁ =>
    cases h₂ with
    | inst _ _ _ hls₂ has₂ =>
    refine hM.codata h (hI.levelEquiv hls₁) hadm (hls₁.symm.trans (hls.trans hls₂))
      (fun y B₁ B₂ => (decl.Reaches hI.inst D y ∧ ∃ bs₁ bs₂ : Args 0 [] decl.varyingParams,
          Term.LevelEquiv B₁ (.inst y qs _ ps ((_ : InstanceArgs 0 [] _).withVarying bs₁)) ∧
          Term.LevelEquiv B₂ (.inst y qs _ ps ((_ : InstanceArgs 0 [] _).withVarying bs₂))) ∧
        ∃ C₁ C₂, P y C₁ C₂ ∧ Term.LevelEquiv C₁ B₁ ∧ Term.LevelEquiv C₂ B₂)
      ⟨⟨.refl, _, _, by rw [InstanceArgs.withVarying_split]; exact .refl _,
          by rw [InstanceArgs.withVarying_split]; exact .refl _⟩,
        _, _, hP, .inst _ _ _ hls₁ has₁, .inst _ _ _ hls₂ has₂⟩
      (fun y B₁ B₂ B₁' B₂' ⟨⟨hy, bs₁, bs₂, u₁, u₂⟩, C₁, C₂, hp, e₁, e₂⟩ h₁ h₂ =>
        ⟨⟨hy, bs₁, bs₂, h₁.symm.trans u₁, h₂.symm.trans u₂⟩, _, _, hp, e₁.trans h₁, e₂.trans h₂⟩)
      (fun _ _ _ h => h.1)
      fun T' hT' l₁ l₂ hI₁ as₁ as₂ ⟨⟨hR, _⟩, C₁, C₂, hp, e₁, e₂⟩ f₁ f₂ hf {_ _ _ _ _ _ _ _ _} hpos
        ts us hts us' hus _ => ?_
    obtain rfl := hus nofun
    cases e₁ with
    | inst _ _ _ hl₁ ha₁ =>
    cases e₂ with
    | inst _ _ _ hl₂ ha₂ =>
    obtain ⟨-, hT, rfl⟩ := id h
    have hI₀ := hI₁.levelEquiv hl₁.symm
    refine PosInduction.destructors (o := Sum.elim o fun y => decl.Reaches hI.inst T.name y ∧
        ¬ (T.body hI.inst).Plain decl.names) hM hd ?_ (hS T' hT' _ _ hI₀ _ _ hp)
      (Destructors.substLevels_levelEquiv (hl₁.getFin hI₀.levels hI₁.levels) _) ha₁.toSubst
      ha₂.toSubst (fun hpos => ?_) hf hpos ts us' hts
    · rintro (a | y) B₁ B₂ B₁' B₂' hy hB h₁ h₂
      · exact hE a _ _ _ _ hy hB h₁ h₂
      · obtain ⟨bs₁, bs₂, u₁, u₂⟩ := hu hy.2 y B₁ B₂ hB
        exact ⟨⟨hy.1, bs₁, bs₂,
          (h₁.symm.trans u₁).trans (.inst _ _ _ hls₁
            ((has₁.split _).1.withVarying (.refl _))),
          (h₂.symm.trans u₂).trans (.inst _ _ _ hls₂
            ((has₂.split _).1.withVarying (.refl _)))⟩,
          _, _, hB, h₁, h₂⟩
    · refine Term.nest_all_of_holds (Nesting.liftN_rel₃ _
        (hpos.nesting_all (innerNesting_all ho))) _ fun y hy => ?_
      have hν := hpos.mem_nest decl.names
      rw [Destructors.nest_substLevels] at hν
      refine ⟨hR.step hT' hν hy, fun hpl => ?_⟩
      -- A type whose destructors hold no type of the block reaches only itself.
      have hone : ∀ T₁ ∈ decl.codataTypes, T₁.name = T.name → T₁ = T := fun T₁ h₁ e =>
        List.eq_of_nodup_map (TypeDeclaration.codataTypes_nodup (hd.nodup h.1)) h₁ hT e
      obtain rfl := hone T' hT' ((TypeDeclaration.reaches_iff_of_holdsOnly fun T₁ h₁ e => by
        rw [hone T₁ h₁ e]
        exact hpl.holdsOnly _).1 hR)
      exact nomatch hpl _ hν ▸ hy
  | _, _, _, o, hE, _, _, _, _, _, _, _, _, ho, .data (decl := decl) h hI _ hls _ hdir a₁ a₂ hctx
      ha hS, h₁, h₂ => by
    cases ho with
    | inst ho =>
    cases h₁ with
    | inst _ _ _ hls₁ has₁ =>
    cases h₂ with
    | inst _ _ _ hls₂ has₂ =>
    have hI' := hI.levelEquiv hls₁
    have hρ : (fun x => (hI.levelSubst x).closedValue) =
        fun x => (hI'.levelSubst x).closedValue :=
      funext fun i => Level.equal_closed_iff.1 (hls₁.getFin hI.levels hI'.levels i)
    have ha' := EqSubst.levelEquiv_subst hctx (has₁.withVarying_varying a₁)
      (has₂.withVarying_varying a₂) ha
    have hS' := fun T' hT' c hc bs₁ bs₂ hbs =>
      PosInduction.fields hM hd (E := Sum.elim _ (decl.EqualInstances sig ι hI.toAsMany
          (fun x => (hI.levelSubst x).closedValue) _ _ a₁ a₂))
        (E' := Sum.elim _ (decl.EqualInstances sig ι hI.toAsMany
          (fun x => (hI.levelSubst x).closedValue) _ _ a₁ a₂))
        (o := Sum.elim o fun _ => True)
        (fun
          | .inl a => hE a
          | .inr _ => fun _ _ _ _ _ h h₁ h₂ =>
            TypeDeclaration.EqualInstances.levelEquiv has₁ has₂ h h₁ h₂)
        (hS T' hT' c hc bs₁ bs₂ hbs) (has₁.uniform_withVarying bs₁)
        (has₂.uniform_withVarying bs₂)
        (fun _ _ h => by
          unfold Nest.marks at h
          split at h <;> cases h
          trivial)
        (innerNesting_all ho)
    rw [hρ] at hctx ha' hS'
    exact hM.data h hI' (hls₁.symm.trans (hls.trans hls₂)) hdir a₁ a₂ hctx ha' hS'

/-- The property of the result of each destructor. -/
theorem PosInduction.destructors (hM : PosInduction sig ι false M MF) (hd : sig.Distinct) :
    {α : Type} → {E E' : α → Term 0 [] → Term 0 [] → Prop} → {o : α → Prop} →
      (∀ a A₁ A₂ A₁' A₂', o a → E a A₁ A₂ → Term.LevelEquiv A₁ A₁' → Term.LevelEquiv A₂ A₂' →
        E' a A₁' A₂') →
      {use : NestUse} → {κ : Universe 0} → {m₁ m₂ : Name → Option α} → {Γ : Scope} →
      {ν₁ ν₂ : Nesting α Γ} →
      {ns : List Name} → {ds ds' : Destructors 0 Γ ns} → {θ₁ θ₂ θ₁' θ₂' : Subst 0 [] Γ} →
      NestDesPos sig ι E use κ m₁ m₂ @ν₁ @ν₂ ds @θ₁ @θ₂ →
      Destructors.LevelEquiv ds ds' → Subst.LevelEquiv θ₁ θ₁' → Subst.LevelEquiv θ₂ θ₂' →
      (∀ {d : Name} {p q ς : Grade} {ps : List Parameter} {Ξ : Scope} {Θ : Telescope 0 Ξ ps}
        {B : Term 0 (Ξ.extend ps.length)} {ψ : ResultOwnership Grade ps.length}
        (hpos : ds'.Pos d p q ς Ξ Θ B ψ),
        Nest.All o (B.nest m₁ (Nesting.liftN ps.length (hpos.nesting @ν₁)))) →
      {f₁ f₂ : Observations} →
      (∀ {d : Name} {p q ς : Grade} {ps : List Parameter} {Ξ : Scope} {Θ : Telescope 0 Ξ ps}
        {B : Term 0 (Ξ.extend ps.length)} {ψ : ResultOwnership Grade ps.length}
        (hpos : ds'.Pos d p q ς Ξ Θ B ψ),
        B.nest m₁ (Nesting.liftN ps.length (hpos.nesting @ν₁)) = .plain →
        ∀ ts us : Args 0 [] ps,
        EqSubst sig ι (Context.empty.append (Θ.subst (hpos.obsSubst f₁ θ₁')))
          ts.toSubst us.toSubst →
        ValidEqTerm₀ sig ι ((f₁ d ps).subst ts.toSubst) ((f₂ d ps).subst us.toSubst)
          (B.subst (Subst.append (hpos.obsSubst f₁ θ₁') ts.toSubst))) →
      {d : Name} → {p q ς : Grade} → {ps : List Parameter} → {Ξ : Scope} →
      {Θ : Telescope 0 Ξ ps} → {B : Term 0 (Ξ.extend ps.length)} →
      {ψ : ResultOwnership Grade ps.length} → (hpos : ds'.Pos d p q ς Ξ Θ B ψ) →
      ∀ ts us : Args 0 [] ps,
      EqSubst sig ι (Context.empty.append (Θ.subst (hpos.obsSubst f₁ θ₁')))
        ts.toSubst us.toSubst →
      M E' (B.nest m₁ (Nesting.liftN ps.length (hpos.nesting @ν₁)))
        (B.subst (Subst.append (hpos.obsSubst f₁ θ₁') ts.toSubst))
        (B.subst (Subst.append (hpos.obsSubst f₂ θ₂') us.toSubst))
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, .nil, .nil, _, _, _, _,
      _, _, _, _, _, _,
      _, _, _, _, _, hpos, _, _, _ => nomatch hpos
  | _, _, _, _, hE, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      .cons (d := d₀) (ps := ps₀) hν₁ _ _ _ _ hG,
      .cons _ _ _ _ _ hΘ _ hB _ hds, h₁, h₂, ho, f₁, f₂, hf, _, _, _, _, _, _,
      _, _, _, hpos, ts, us, hts => by
    cases hpos with
    | here =>
      simp only [Destructors.Pos.nesting]
      rw [show Term.nest _ _ _ = Nest.plain from (hB.nest _).symm.trans hν₁]
      exact hM.plain
    | there hpos =>
      refine PosInduction.destructors hM hd hE (hG (f₁ d₀ ps₀) (f₂ d₀ ps₀) fun τ₁ τ₂ hτ => ?_) hds
        (h₁.snoc (Term.LevelEquiv.refl _)) (h₂.snoc (Term.LevelEquiv.refl _))
        (fun hpos => ho (.there hpos)) (fun hpos => hf (.there hpos)) hpos ts us hts
      obtain ⟨ts, rfl⟩ := Subst.exists_args ps₀ @τ₁
      obtain ⟨us, rfl⟩ := Subst.exists_args ps₀ @τ₂
      exact (hf .here ((hB.nest _).symm.trans hν₁) ts us (EqSubst.levelEquiv
        (Context.LevelEquiv.append .empty (hΘ.subst h₁)) hτ)).levelEquiv
          (Term.LevelEquiv.refl _) (Term.LevelEquiv.refl _)
          (hB.subst (Subst.LevelEquiv.append h₁ (Subst.LevelEquiv.refl _))).symm
  | _, _, _, _, hE, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      .nested (d := d₀) (ps := ps₀) _ _ _ _ _ hB' hG,
      .cons _ _ _ _ _ hΘ _ hB _ hds, h₁, h₂, ho, f₁, f₂, hf, _, _, _, _, _, _,
      _, _, _, hpos, ts, us, hts => by
    cases hpos with
    | here =>
      have hA := ho .here
      simp only [Destructors.Pos.nesting, Destructors.Pos.obsSubst] at hA hts ⊢
      rw [← hB.nest] at hA ⊢
      exact PosInduction.levelEquiv hM hd hE hA (hB' _ _ (EqSubst.levelEquiv
          (Context.LevelEquiv.append .empty (hΘ.subst h₁).symm) hts))
        (hB.subst (Subst.LevelEquiv.append h₁ (Subst.LevelEquiv.refl _)))
        (hB.subst (Subst.LevelEquiv.append h₂ (Subst.LevelEquiv.refl _)))
    | there hpos =>
      exact PosInduction.destructors hM hd hE (hG (f₁ d₀ ps₀) (f₂ d₀ ps₀)) hds
        (h₁.snoc (Term.LevelEquiv.refl _)) (h₂.snoc (Term.LevelEquiv.refl _))
        (fun hpos => ho (.there hpos)) (fun hpos => hf (.there hpos)) hpos ts us hts

/-- The property of the fields of a constructor. -/
theorem PosInduction.fields (hM : PosInduction sig ι false M MF) (hd : sig.Distinct) :
    {α : Type} → {E E' : α → Term 0 [] → Term 0 [] → Prop} → {o : α → Prop} →
      (∀ a A₁ A₂ A₁' A₂', o a → E a A₁ A₂ → Term.LevelEquiv A₁ A₁' → Term.LevelEquiv A₂ A₂' →
        E' a A₁' A₂') →
      {use : NestUse} → {κ : Universe 0} → {m₁ m₂ : Name → Option α} → {Γ : Scope} →
      {ν₁ ν₂ : Nesting α Γ} →
      {ps : List Parameter} → {Θ : Telescope 0 Γ ps} → {κs : List (Universe 0)} →
      {θ₁ θ₂ θ₁' θ₂' : Subst 0 [] Γ} → NestTelPos sig ι E use κ m₁ m₂ @ν₁ @ν₂ Θ κs @θ₁ @θ₂ →
      Subst.LevelEquiv θ₁ θ₁' → Subst.LevelEquiv θ₂ θ₂' →
      (∀ D a, m₁ D = some a → o a) → Nesting.All o @ν₁ → MF E' m₁ @ν₁ Θ @θ₁' @θ₂'
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, .nil, _, _, _, _ => hM.nil
  | _, _, _, _, hE, _, _, _, _, _, _, _, _, _, _, _, _, _, _, .cons (A := A) hν₁ _ _ _ _ hΘ, h₁, h₂,
      hm, ho =>
    hM.cons (hν₁ ▸ hM.plain) fun a₁ a₂ ha => PosInduction.fields hM hd hE
      (hΘ a₁ a₂ ((ha hν₁).levelEquiv (Term.LevelEquiv.refl _) (Term.LevelEquiv.refl _)
        ((Term.LevelEquiv.refl A).subst h₁).symm))
      (h₁.snoc (Term.LevelEquiv.refl a₁)) (h₂.snoc (Term.LevelEquiv.refl a₂)) hm
      (Nesting.lift_rel₃ ho)
  | _, _, _, _, hE, _, _, _, _, _, _, _, _, _, _, _, _, _, _, .nested (A := A) _ _ hA _ hΘ, h₁, h₂,
      hm, ho =>
    hM.cons (PosInduction.levelEquiv hM hd hE (Term.nest_all hm ho A) hA
        ((Term.LevelEquiv.refl A).subst h₁) ((Term.LevelEquiv.refl A).subst h₂))
      fun a₁ a₂ _ => PosInduction.fields hM hd hE (hΘ a₁ a₂)
        (h₁.snoc (Term.LevelEquiv.refl a₁)) (h₂.snoc (Term.LevelEquiv.refl a₂)) hm
        (Nesting.lift_rel₃ ho)

end

/-- The induction on the positions of two types, at a relation that holds of types equal to related
ones up to the values of their levels. -/
theorem NestPos.induction (hd : sig.Distinct) (hM : PosInduction sig ι false M MF) {α : Type}
    {E : α → Term 0 [] → Term 0 [] → Prop}
    (hE : ∀ a A₁ A₂ A₁' A₂', E a A₁ A₂ → Term.LevelEquiv A₁ A₁' → Term.LevelEquiv A₂ A₂' →
      E a A₁' A₂')
    {use : NestUse} {κ : Universe 0} {τ₁ τ₂ : Nest α} {A₁ A₂ : Term 0 []}
    (h : NestPos sig ι E use κ τ₁ τ₂ A₁ A₂) :
    M E τ₁ A₁ A₂ :=
  hM.levelEquiv hd (o := fun _ => True) (fun a A₁ A₂ A₁' A₂' _ => hE a A₁ A₂ A₁' A₂')
    (Nest.rel₃_refl (fun _ => trivial) _) h (Term.LevelEquiv.refl _) (Term.LevelEquiv.refl _)

end

end Sic.Core
