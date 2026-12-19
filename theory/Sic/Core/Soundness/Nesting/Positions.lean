module

public import Sic.Core.Meaning
public import Sic.Core.Meaning.Levels.Substitution
public import Sic.Core.Nesting.Relation
import Sic.Core.Soundness.Levels

/-!
# Positions of the Nested Types

This module states that the relation between the instances of a block reads the nested types: two
closed types, each at its nesting, hold at their positions instances that the relation relates,
when the types given for the variables with a position are related instances.
The types keep this property when their levels change for equal ones, when the relation does.

ADE have no declared types, and no nesting.
-/

@[expose] public section

namespace Sic.Core

section

variable {sig : Signature} {ι : Interpretation}

/-! ## Levels

Two types hold related instances at their positions when they change up to the values of their
levels, as the relation between the instances does. -/

/-- The fields of a constructor hold related instances at their positions for a relation between
their recursive instances that relates more of them. -/
theorem NestTelPos.mapInstances {E : IndexRel (Term 0 [])}
    {P P' : Name → Term 0 [] → Term 0 [] → Prop} (hP : ∀ y B₁ B₂, P y B₁ B₂ → P' y B₁ B₂) :
    {m₁ m₂ : Name → Option Name} → {Γ : Scope} → {ν₁ ν₂ : Nesting Name Γ} →
      {ps : List Parameter} → {Θ : Telescope 0 Γ ps} → {θ₁ θ₂ : Subst 0 [] Γ} →
      NestTelPos sig ι E P m₁ m₂ @ν₁ @ν₂ Θ @θ₁ @θ₂ → NestTelPos sig ι E P' m₁ m₂ @ν₁ @ν₂ Θ @θ₁ @θ₂
  | _, _, _, _, _, _, _, _, _, .nil => .nil
  | _, _, _, _, _, _, _, _, _, .cons hν₁ hν₂ hΘ =>
    .cons hν₁ hν₂ fun a₁ a₂ ha => NestTelPos.mapInstances hP (hΘ a₁ a₂ ha)
  | _, _, _, _, _, _, _, _, _, .nested hm hA hΘ =>
    .nested hm hA fun a₁ a₂ => NestTelPos.mapInstances hP (hΘ a₁ a₂)
  | _, _, _, _, _, _, _, _, _, .recursive hy₁ hy₂ hP' hΘ =>
    .recursive hy₁ hy₂ (hP _ _ _ hP') fun a₁ a₂ => NestTelPos.mapInstances hP (hΘ a₁ a₂)

/-- The recursive instances of a data type at equal arguments stay so up to the values of their
levels, and at uniform arguments equal to theirs up to the values of their levels. -/
theorem TypeDeclaration.EqualInstances.levelEquiv {decl : TypeDeclaration} {qs ps}
    {hqp : Instance.AsMany decl.sorts decl.grades qs ps}
    {ρ : Fin decl.levels → Nat} {as₁ as₂ as₁' as₂' a₁ a₂ : InstanceArgs 0 [] decl.scope}
    (has₁ : InstanceArgs.LevelEquiv as₁ as₁') (has₂ : InstanceArgs.LevelEquiv as₂ as₂')
    {D : Name} {B₁ B₂ B₁' B₂' : Term 0 []}
    (h : decl.EqualInstances sig ι hqp ρ as₁ as₂ a₁ a₂ D B₁ B₂) (h₁ : Term.LevelEquiv B₁ B₁')
    (h₂ : Term.LevelEquiv B₂ B₂') : decl.EqualInstances sig ι hqp ρ as₁' as₂' a₁ a₂ D B₁' B₂' :=
  have hv : ∀ {as as' : InstanceArgs 0 [] decl.scope}, InstanceArgs.LevelEquiv as as' →
      ∀ bs : Args 0 [] decl.varyingParams,
        Subst.LevelEquiv ((as.uniform decl.varying).withVarying bs).toSubst
          ((as'.uniform decl.varying).withVarying bs).toSubst := fun has bs =>
    (InstanceArgs.LevelEquiv.withVarying (has.split decl.varying).1
      (Args.LevelEquiv.refl bs)).toSubst
  let ⟨bs₁, bs₂, hbs, e₁, e₂⟩ := h
  ⟨bs₁, bs₂, hbs, h₁.symm.trans (e₁.trans ((Term.LevelEquiv.refl _).subst (hv has₁ bs₁))),
    h₂.symm.trans (e₂.trans ((Term.LevelEquiv.refl _).subst (hv has₂ bs₂)))⟩

mutual

theorem NestPos.levelEquiv {E : IndexRel (Term 0 [])}
    (hE : ∀ D A₁ A₂ A₁' A₂', E D A₁ A₂ → Term.LevelEquiv A₁ A₁' → Term.LevelEquiv A₂ A₂' →
      E D A₁' A₂') :
    {τ₁ τ₂ : Nest Name} → {A₁ A₂ A₁' A₂' : Term 0 []} → NestPos sig ι E τ₁ τ₂ A₁ A₂ →
      Term.LevelEquiv A₁ A₁' → Term.LevelEquiv A₂ A₂' → NestPos sig ι E τ₁ τ₂ A₁' A₂'
  | _, _, _, _, _, _, .plain, _, _ => .plain
  | _, _, _, _, _, _, .direct h, h₁, h₂ => .direct (hE _ _ _ _ _ h h₁ h₂)
  | _, _, _, _, _, _, .codata (T := T) (ls₁ := ls₁) h hI hls hrec hS, h₁, h₂ => by
    cases h₁ with
    | inst _ _ _ hls₁ has₁ =>
      cases h₂ with
      | inst _ _ _ hls₂ has₂ =>
        rename_i ls₁' _ _ _
        have hI' := hI.levelEquiv hls₁
        have hds : ((T.body hI.inst).atLevels fun x => (hI.levelSubst x).closedValue) =
            (T.body hI.inst).atLevels fun x => (hI'.levelSubst x).closedValue := by
          rw [funext fun i => Level.equal_closed_iff.1 (hls₁.getFin hI.levels hI'.levels i)]
        exact .codata h hI' (hls₁.symm.trans (hls.trans hls₂)) hrec
          (hds ▸ NestDesPos.levelEquiv hE hS has₁.toSubst has₂.toSubst)
  | _, _, _, _, _, _, .data (decl := decl) (ls₁ := ls₁) h hI hls a₁ a₂ hctx ha hS, h₁, h₂ => by
    cases h₁ with
    | inst _ _ _ hls₁ has₁ =>
      cases h₂ with
      | inst _ _ _ hls₂ has₂ =>
        rename_i ls₁' _ _ _
        have hI' := hI.levelEquiv hls₁
        have hρ : (fun x => (hI.levelSubst x).closedValue) =
            fun x => (hI'.levelSubst x).closedValue :=
          funext fun i => Level.equal_closed_iff.1 (hls₁.getFin hI.levels hI'.levels i)
        have hv : ∀ {as as' : InstanceArgs 0 [] decl.scope}, InstanceArgs.LevelEquiv as as' →
            ∀ bs : Args 0 [] decl.varyingParams,
              Subst.LevelEquiv ((as.uniform decl.varying).withVarying bs).toSubst
                ((as'.uniform decl.varying).withVarying bs).toSubst := fun has bs =>
          (InstanceArgs.LevelEquiv.withVarying (has.split decl.varying).1
            (Args.LevelEquiv.refl bs)).toSubst
        have hw : ∀ (a : InstanceArgs 0 [] decl.scope) {as as' : InstanceArgs 0 [] decl.scope},
            InstanceArgs.LevelEquiv as as' →
              Subst.LevelEquiv
                ((a.uniform decl.varying).withVarying (as.varying decl.varying)).toSubst
                ((a.uniform decl.varying).withVarying (as'.varying decl.varying)).toSubst :=
          fun a _ _ has => (InstanceArgs.LevelEquiv.withVarying
            (InstanceArgs.LevelEquiv.refl (a.uniform decl.varying))
            (has.split decl.varying).2).toSubst
        have ha' := EqSubst.levelEquiv_subst hctx (hw a₁ has₁) (hw a₂ has₂) ha
        have hS' := fun T' hT' c hc bs₁ bs₂ hbs =>
          NestTelPos.mapInstances
            (fun _ _ _ h => TypeDeclaration.EqualInstances.levelEquiv has₁ has₂ h
              (Term.LevelEquiv.refl _) (Term.LevelEquiv.refl _))
            (NestTelPos.levelEquiv hE
              (P := decl.EqualInstances sig ι hI.toAsMany (fun x => (hI.levelSubst x).closedValue)
                _ _ a₁ a₂)
              (fun _ _ _ _ _ h h₁ h₂ => TypeDeclaration.EqualInstances.levelEquiv
                (InstanceArgs.LevelEquiv.refl _) (InstanceArgs.LevelEquiv.refl _) h h₁ h₂)
              (hS T' hT' c hc bs₁ bs₂ hbs) (hv has₁ bs₁) (hv has₂ bs₂))
        rw [hρ] at hctx ha' hS'
        exact .data h hI' (hls₁.symm.trans (hls.trans hls₂)) a₁ a₂ hctx ha' hS'

theorem NestDesPos.levelEquiv {E : IndexRel (Term 0 [])}
    (hE : ∀ D A₁ A₂ A₁' A₂', E D A₁ A₂ → Term.LevelEquiv A₁ A₁' → Term.LevelEquiv A₂ A₂' →
      E D A₁' A₂') :
    {Γ : Scope} → {ν₁ ν₂ : Nesting Name Γ} → {ns : List Name} → {ds : Destructors 0 Γ ns} →
      {θ₁ θ₂ θ₁' θ₂' : Subst 0 [] Γ} → NestDesPos sig ι E @ν₁ @ν₂ ds @θ₁ @θ₂ →
      Subst.LevelEquiv θ₁ θ₁' → Subst.LevelEquiv θ₂ θ₂' → NestDesPos sig ι E @ν₁ @ν₂ ds @θ₁' @θ₂'
  | _, _, _, _, _, _, _, _, _, .nil, _, _ => .nil
  | _, _, _, _, _, _, _, _, _, .cons (Θ := Θ) (B := B) hν₁ hν₂ hG, h₁, h₂ =>
    .cons hν₁ hν₂ fun f₁ f₂ hf => NestDesPos.levelEquiv hE
      (hG f₁ f₂ fun τ₁ τ₂ hτ => (hf τ₁ τ₂ (EqSubst.levelEquiv
          (Context.LevelEquiv.append .empty
            ((Telescope.LevelEquiv.refl Θ).subst h₁)) hτ)).levelEquiv
        (Term.LevelEquiv.refl _) (Term.LevelEquiv.refl _)
        ((Term.LevelEquiv.refl B).subst
          (Subst.LevelEquiv.append h₁ (Subst.LevelEquiv.refl _))).symm)
      (h₁.snoc (Term.LevelEquiv.refl f₁)) (h₂.snoc (Term.LevelEquiv.refl f₂))
  | _, _, _, _, _, _, _, _, _, .nested (Θ := Θ) (B := B) hB hG, h₁, h₂ =>
    .nested (fun τ₁ τ₂ hτ => NestPos.levelEquiv hE (hB τ₁ τ₂ (EqSubst.levelEquiv
          (Context.LevelEquiv.append .empty ((Telescope.LevelEquiv.refl Θ).subst h₁.symm)) hτ))
        ((Term.LevelEquiv.refl B).subst (Subst.LevelEquiv.append h₁ (Subst.LevelEquiv.refl _)))
        ((Term.LevelEquiv.refl B).subst (Subst.LevelEquiv.append h₂ (Subst.LevelEquiv.refl _))))
      fun f₁ f₂ => NestDesPos.levelEquiv hE (hG f₁ f₂) (h₁.snoc (Term.LevelEquiv.refl f₁))
        (h₂.snoc (Term.LevelEquiv.refl f₂))

/-- The positions of destructors are those of destructors equal to them up to the values of their
levels. -/
theorem NestDesPos.destructorsLevelEquiv {E : IndexRel (Term 0 [])}
    (hE : ∀ D A₁ A₂ A₁' A₂', E D A₁ A₂ → Term.LevelEquiv A₁ A₁' → Term.LevelEquiv A₂ A₂' →
      E D A₁' A₂') :
    {Γ : Scope} → {ν₁ ν₂ : Nesting Name Γ} → {ns : List Name} → {ds ds' : Destructors 0 Γ ns} →
      {θ₁ θ₂ : Subst 0 [] Γ} → NestDesPos sig ι E @ν₁ @ν₂ ds @θ₁ @θ₂ →
      Destructors.LevelEquiv ds ds' → NestDesPos sig ι E @ν₁ @ν₂ ds' @θ₁ @θ₂
  | _, _, _, _, _, _, _, _, .nil, .nil => .nil
  | _, _, _, _, _, _, θ₁, _, .cons hν₁ hν₂ hG, .cons _ _ _ _ _ hΘ hB _ hds =>
    .cons ((hB.nest _).symm.trans hν₁) ((hB.nest _).symm.trans hν₂) fun f₁ f₂ hf =>
      NestDesPos.destructorsLevelEquiv hE (hG f₁ f₂ fun τ₁ τ₂ hτ => (hf τ₁ τ₂ (EqSubst.levelEquiv
          (Context.LevelEquiv.append .empty (hΘ.subst (Subst.LevelEquiv.refl θ₁))) hτ)).levelEquiv
        (Term.LevelEquiv.refl _) (Term.LevelEquiv.refl _)
        (hB.symm.subst (Subst.LevelEquiv.refl _))) hds
  | _, _, _, _, _, _, θ₁, _, .nested hB' hG, .cons _ _ _ _ _ hΘ hB _ hds =>
    .nested (fun τ₁ τ₂ hτ => (hB.nest _) ▸ (hB.nest _) ▸ NestPos.levelEquiv hE (hB' τ₁ τ₂
        (EqSubst.levelEquiv (Context.LevelEquiv.append .empty
          (hΘ.symm.subst (Subst.LevelEquiv.refl θ₁))) hτ))
        (hB.subst (Subst.LevelEquiv.refl _)) (hB.subst (Subst.LevelEquiv.refl _)))
      fun f₁ f₂ => NestDesPos.destructorsLevelEquiv hE (hG f₁ f₂) hds

theorem NestTelPos.levelEquiv {E : IndexRel (Term 0 [])}
    (hE : ∀ D A₁ A₂ A₁' A₂', E D A₁ A₂ → Term.LevelEquiv A₁ A₁' → Term.LevelEquiv A₂ A₂' →
      E D A₁' A₂') :
    {P : Name → Term 0 [] → Term 0 [] → Prop} →
      (∀ y B₁ B₂ B₁' B₂', P y B₁ B₂ → Term.LevelEquiv B₁ B₁' → Term.LevelEquiv B₂ B₂' →
        P y B₁' B₂') →
      {m₁ m₂ : Name → Option Name} → {Γ : Scope} → {ν₁ ν₂ : Nesting Name Γ} →
      {ps : List Parameter} → {Θ : Telescope 0 Γ ps} → {θ₁ θ₂ θ₁' θ₂' : Subst 0 [] Γ} →
      NestTelPos sig ι E P m₁ m₂ @ν₁ @ν₂ Θ @θ₁ @θ₂ → Subst.LevelEquiv θ₁ θ₁' →
      Subst.LevelEquiv θ₂ θ₂' → NestTelPos sig ι E P m₁ m₂ @ν₁ @ν₂ Θ @θ₁' @θ₂'
  | _, _, _, _, _, _, _, _, _, _, _, _, _, .nil, _, _ => .nil
  | _, hP, _, _, _, _, _, _, _, _, _, _, _, .cons (A := A) hν₁ hν₂ hΘ, h₁, h₂ =>
    .cons hν₁ hν₂ fun a₁ a₂ ha => NestTelPos.levelEquiv hE hP
      (hΘ a₁ a₂ (ha.levelEquiv (Term.LevelEquiv.refl _) (Term.LevelEquiv.refl _)
        ((Term.LevelEquiv.refl A).subst h₁).symm))
      (h₁.snoc (Term.LevelEquiv.refl a₁)) (h₂.snoc (Term.LevelEquiv.refl a₂))
  | _, hP, _, _, _, _, _, _, _, _, _, _, _, .nested (A := A) hm hA hΘ, h₁, h₂ =>
    .nested hm (NestPos.levelEquiv hE hA ((Term.LevelEquiv.refl A).subst h₁)
        ((Term.LevelEquiv.refl A).subst h₂))
      fun a₁ a₂ => NestTelPos.levelEquiv hE hP (hΘ a₁ a₂) (h₁.snoc (Term.LevelEquiv.refl a₁))
        (h₂.snoc (Term.LevelEquiv.refl a₂))
  | _, hP, _, _, _, _, _, _, _, _, _, _, _, .recursive (as := as) hy₁ hy₂ hP' hΘ, h₁, h₂ =>
    .recursive hy₁ hy₂ (hP _ _ _ _ _ hP' ((Term.LevelEquiv.refl _).subst h₁)
        ((Term.LevelEquiv.refl _).subst h₂))
      fun a₁ a₂ => NestTelPos.levelEquiv hE hP (hΘ a₁ a₂)
        (h₁.snoc (Term.LevelEquiv.refl a₁)) (h₂.snoc (Term.LevelEquiv.refl a₂))

end

/-- The positions of fields equal up to their levels. -/
theorem NestTelPos.telescopeLevelEquiv {E : IndexRel (Term 0 [])}
    (hE : ∀ D A₁ A₂ A₁' A₂', E D A₁ A₂ → Term.LevelEquiv A₁ A₁' → Term.LevelEquiv A₂ A₂' →
      E D A₁' A₂') :
    {P : Name → Term 0 [] → Term 0 [] → Prop} →
      (∀ y B₁ B₂ B₁' B₂', P y B₁ B₂ → Term.LevelEquiv B₁ B₁' → Term.LevelEquiv B₂ B₂' →
        P y B₁' B₂') →
      {m₁ m₂ : Name → Option Name} → {Γ : Scope} → {ν₁ ν₂ : Nesting Name Γ} →
      {ps : List Parameter} → {Θ Θ' : Telescope 0 Γ ps} → {θ₁ θ₂ : Subst 0 [] Γ} →
      NestTelPos sig ι E P m₁ m₂ @ν₁ @ν₂ Θ @θ₁ @θ₂ → Telescope.LevelEquiv Θ Θ' →
      NestTelPos sig ι E P m₁ m₂ @ν₁ @ν₂ Θ' @θ₁ @θ₂
  | _, _, _, _, _, _, _, _, _, _, _, _, .nil, .nil => .nil
  | _, hP, _, _, _, _, _, _, _, _, _, _, .cons hν₁ hν₂ hΘ, .cons _ _ h hΘ' =>
    .cons ((h.nest _).symm.trans hν₁) ((h.nest _).symm.trans hν₂) fun a₁ a₂ ha =>
      NestTelPos.telescopeLevelEquiv hE hP
        (hΘ a₁ a₂ (ha.levelEquiv (Term.LevelEquiv.refl _) (Term.LevelEquiv.refl _)
          (h.subst (Subst.LevelEquiv.refl _)).symm)) hΘ'
  | _, hP, _, _, _, _, _, _, _, _, _, _, .nested hm hA hΘ, .cons _ _ h hΘ' =>
    .nested ((h.nest _).symm.trans (hm.trans (h.nest _)))
      ((h.nest _) ▸ (h.nest _) ▸ NestPos.levelEquiv hE hA (h.subst (Subst.LevelEquiv.refl _))
        (h.subst (Subst.LevelEquiv.refl _)))
      fun a₁ a₂ => NestTelPos.telescopeLevelEquiv hE hP (hΘ a₁ a₂) hΘ'
  | _, hP, _, _, _, _, _, _, _, _, _, _, .recursive hy₁ hy₂ hP' hΘ, .cons _ _ h hΘ' => by
    cases h with
    | inst _ _ _ hl has =>
      exact .recursive hy₁ hy₂ (hP _ _ _ _ _ hP' ((Term.LevelEquiv.inst _ _ _ hl has).subst
          (Subst.LevelEquiv.refl _)) ((Term.LevelEquiv.inst _ _ _ hl has).subst
          (Subst.LevelEquiv.refl _)))
        fun a₁ a₂ => NestTelPos.telescopeLevelEquiv hE hP (hΘ a₁ a₂) hΘ'

/-! ## Objects at the Positions

The instances at the positions satisfy what the objects at the positions of the nesting satisfy. -/

mutual

theorem NestPos.restrict {E : IndexRel (Term 0 [])} {p : Name → Prop} :
    {τ₁ τ₂ : Nest Name} → {A₁ A₂ : Term 0 []} → Nest.All p τ₁ → NestPos sig ι E τ₁ τ₂ A₁ A₂ →
      NestPos sig ι (fun D B₁ B₂ => p D ∧ E D B₁ B₂) τ₁ τ₂ A₁ A₂
  | _, _, _, _, _, .plain => .plain
  | _, _, _, _, .direct hp, .direct h => .direct ⟨hp, h⟩
  | _, _, _, _, .inst hνs, .codata h hI hls hrec hS =>
    .codata h hI hls hrec (NestDesPos.restrict (Nesting.ofArgs_rel₃ hνs) hS)
  | _, _, _, _, .inst hνs, .data h hI hls a₁ a₂ hctx ha hS =>
    .data h hI hls a₁ a₂ hctx ha fun T' hT' c hc bs₁ bs₂ hbs =>
      NestTelPos.restrict (Nesting.ofArgs_rel₃ hνs) (hS T' hT' c hc bs₁ bs₂ hbs)

theorem NestDesPos.restrict {E : IndexRel (Term 0 [])} {p : Name → Prop} :
    {Γ : Scope} → {ν₁ ν₂ : Nesting Name Γ} → {ns : List Name} → {ds : Destructors 0 Γ ns} →
      {θ₁ θ₂ : Subst 0 [] Γ} → Nesting.All p @ν₁ → NestDesPos sig ι E @ν₁ @ν₂ ds @θ₁ @θ₂ →
      NestDesPos sig ι (fun D B₁ B₂ => p D ∧ E D B₁ B₂) @ν₁ @ν₂ ds @θ₁ @θ₂
  | _, _, _, _, _, _, _, _, .nil => .nil
  | _, _, _, _, _, _, _, h, .cons hν₁ hν₂ hG =>
    .cons hν₁ hν₂ fun f₁ f₂ hf => NestDesPos.restrict (Nesting.lift_rel₃ h) (hG f₁ f₂ hf)
  | _, _, _, _, _, _, _, h, .nested (B := B) hB hG =>
    .nested (fun τ₁ τ₂ hτ => NestPos.restrict
        (Term.nest_all (p := p) (mark := fun _ => none) (fun _ _ h => nomatch h)
        (Nesting.liftN_rel₃ _ h) B) (hB τ₁ τ₂ hτ))
      fun f₁ f₂ => NestDesPos.restrict (Nesting.lift_rel₃ h) (hG f₁ f₂)

theorem NestTelPos.restrict {E : IndexRel (Term 0 [])} {p : Name → Prop} :
    {P : Name → Term 0 [] → Term 0 [] → Prop} → {m₁ m₂ : Name → Option Name} → {Γ : Scope} →
      {ν₁ ν₂ : Nesting Name Γ} → {ps : List Parameter} → {Θ : Telescope 0 Γ ps} →
      {θ₁ θ₂ : Subst 0 [] Γ} → Nesting.All p @ν₁ → NestTelPos sig ι E P m₁ m₂ @ν₁ @ν₂ Θ @θ₁ @θ₂ →
      NestTelPos sig ι (fun D B₁ B₂ => p D ∧ E D B₁ B₂) P m₁ m₂ @ν₁ @ν₂ Θ @θ₁ @θ₂
  | _, _, _, _, _, _, _, _, _, _, _, .nil => .nil
  | _, _, _, _, _, _, _, _, _, _, h, .cons hν₁ hν₂ hΘ =>
    .cons hν₁ hν₂ fun a₁ a₂ ha => NestTelPos.restrict (Nesting.lift_rel₃ h) (hΘ a₁ a₂ ha)
  | _, _, _, _, _, _, _, _, _, _, h, .nested (A := A) hm hA hΘ =>
    .nested hm (NestPos.restrict
        (Term.nest_all (p := p) (mark := fun _ => none) (fun _ _ h => nomatch h) h A) hA)
      fun a₁ a₂ => NestTelPos.restrict (Nesting.lift_rel₃ h) (hΘ a₁ a₂)
  | _, _, _, _, _, _, _, _, _, _, h, .recursive hy₁ hy₂ hP hΘ =>
    .recursive hy₁ hy₂ hP fun a₁ a₂ => NestTelPos.restrict (Nesting.lift_rel₃ h) (hΘ a₁ a₂)

end

end

end Sic.Core
