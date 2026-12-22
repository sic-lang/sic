module

public import Sic.Core.Meaning
public import Sic.Core.Meaning.Levels.Substitution
import Sic.Core.Soundness.Levels
import Sic.Core.Soundness.Substitution
import Sic.Core.Substitution.Nesting

/-!
# Positions of the Nested Types

This module states the laws of the relation of two closed types that hold related types at the
positions of their nestings.
The types keep this property when their levels change for equal ones, when the relation at the
positions does, and when the positions change for others whose relation holds of the same types.
The results of the destructors and the types of the fields of a declared type hold related types at
the positions of the arguments, and related instances at the positions of its block.

ADE have no declared types, and no nesting.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

section

variable {sig : Signature} {ι : Interpretation}

/-! ## Levels

Two types hold related instances at their positions when they change up to the values of their
levels, as the relation between the instances does. -/

/-- The arguments `b̄` of the parameters that vary, beside the uniform arguments of two instances
equal up to the values of their levels, are equal up to these values. -/
theorem InstanceArgs.LevelEquiv.uniform_withVarying {decl : TypeDeclaration}
    {as as' : InstanceArgs 0 [] decl.scope} (h : InstanceArgs.LevelEquiv as as')
    (bs : Args 0 [] decl.varyingParams) :
    Subst.LevelEquiv ((as.uniform decl.varying).withVarying bs).toSubst
      ((as'.uniform decl.varying).withVarying bs).toSubst :=
  (InstanceArgs.LevelEquiv.withVarying (h.split decl.varying).1 (Args.LevelEquiv.refl bs)).toSubst

/-- The arguments that vary of two instances equal up to the values of their levels, beside the
uniform arguments of `ā`, are equal up to these values. -/
theorem InstanceArgs.LevelEquiv.withVarying_varying {decl : TypeDeclaration}
    {as as' : InstanceArgs 0 [] decl.scope} (h : InstanceArgs.LevelEquiv as as')
    (a : InstanceArgs 0 [] decl.scope) :
    Subst.LevelEquiv ((a.uniform decl.varying).withVarying (as.varying decl.varying)).toSubst
      ((a.uniform decl.varying).withVarying (as'.varying decl.varying)).toSubst :=
  (InstanceArgs.LevelEquiv.withVarying (InstanceArgs.LevelEquiv.refl (a.uniform decl.varying))
    (h.split decl.varying).2).toSubst

/-- The recursive instances of a data type at equal arguments stay so up to the values of their
levels, and at uniform arguments equal to theirs up to the values of their levels. -/
theorem TypeDeclaration.EqualInstances.levelEquiv {decl : TypeDeclaration} {qs ps}
    {hqp : Instance.AsMany decl.sorts decl.grades qs ps}
    {ρ : Fin decl.levels → Nat} {as₁ as₂ as₁' as₂' a₁ a₂ : InstanceArgs 0 [] decl.scope}
    (has₁ : InstanceArgs.LevelEquiv as₁ as₁') (has₂ : InstanceArgs.LevelEquiv as₂ as₂')
    {D : Name} {B₁ B₂ B₁' B₂' : Term 0 []}
    (h : decl.EqualInstances sig ι hqp ρ as₁ as₂ a₁ a₂ D B₁ B₂) (h₁ : Term.LevelEquiv B₁ B₁')
    (h₂ : Term.LevelEquiv B₂ B₂') : decl.EqualInstances sig ι hqp ρ as₁' as₂' a₁ a₂ D B₁' B₂' :=
  let ⟨bs₁, bs₂, hbs, e₁, e₂⟩ := h
  ⟨bs₁, bs₂, hbs,
    h₁.symm.trans (e₁.trans ((Term.LevelEquiv.refl _).subst (has₁.uniform_withVarying bs₁))),
    h₂.symm.trans (e₂.trans ((Term.LevelEquiv.refl _).subst (has₂.uniform_withVarying bs₂)))⟩

/-- Relations at two kinds of positions that hold of types equal to related ones up to the values of
their levels do so together. -/
theorem elim_levelEquiv {α : Type} {E E' : α → Term 0 [] → Term 0 [] → Prop}
    {P P' : Name → Term 0 [] → Term 0 [] → Prop}
    (hE : ∀ a A₁ A₂ A₁' A₂', E a A₁ A₂ → Term.LevelEquiv A₁ A₁' → Term.LevelEquiv A₂ A₂' →
      E' a A₁' A₂')
    (hP : ∀ y A₁ A₂ A₁' A₂', P y A₁ A₂ → Term.LevelEquiv A₁ A₁' → Term.LevelEquiv A₂ A₂' →
      P' y A₁' A₂') :
    ∀ (a : α ⊕ Name) (A₁ A₂ A₁' A₂' : Term 0 []), Sum.elim E P a A₁ A₂ → Term.LevelEquiv A₁ A₁' →
      Term.LevelEquiv A₂ A₂' → Sum.elim E' P' a A₁' A₂'
  | .inl _ => hE _
  | .inr _ => hP _

mutual

/-- Two types hold related types at their positions when they change up to the values of their
levels, as the relation at the positions does. -/
theorem NestPos.levelEquiv :
    {α : Type} → {E E' : α → Term 0 [] → Term 0 [] → Prop} →
      (∀ a A₁ A₂ A₁' A₂', E a A₁ A₂ → Term.LevelEquiv A₁ A₁' → Term.LevelEquiv A₂ A₂' →
        E' a A₁' A₂') →
      {use : NestUse} → {τ₁ τ₂ : Nest α} → {A₁ A₂ A₁' A₂' : Term 0 []} →
      NestPos sig ι E use τ₁ τ₂ A₁ A₂ → Term.LevelEquiv A₁ A₁' → Term.LevelEquiv A₂ A₂' →
      NestPos sig ι E' use τ₁ τ₂ A₁' A₂'
  | _, _, _, _, _, _, _, _, _, _, _, .plain, _, _ => .plain
  | _, _, _, hE, _, _, _, _, _, _, _, .direct h, h₁, h₂ => .direct (hE _ _ _ _ _ h h₁ h₂)
  | _, _, _, hE, _, _, _, _, _, _, _, .codata (decl := decl) (D := D) (qs := qs) (ps := ps) h hI hls
      hrec hdir hpre P hP hu hS, h₁, h₂ => by
    cases h₁ with
    | inst _ _ _ hls₁ has₁ =>
      cases h₂ with
      | inst _ _ _ hls₂ has₂ =>
        have hI' := hI.levelEquiv hls₁
        have hv : ∀ {ls ls' : List (Level 0)} {as as' : InstanceArgs 0 [] decl.scope},
            Level.ListEquiv ls ls' → InstanceArgs.LevelEquiv as as' →
            ∀ bs : Args 0 [] decl.varyingParams,
              Term.LevelEquiv (.inst D qs ls ps ((as.uniform decl.varying).withVarying bs))
                (.inst D qs ls' ps ((as'.uniform decl.varying).withVarying bs)) :=
          fun hl has bs => .inst _ _ _ hl
            (InstanceArgs.LevelEquiv.withVarying (has.split decl.varying).1
              (Args.LevelEquiv.refl bs))
        refine .codata h hI' (hls₁.symm.trans (hls.trans hls₂)) hrec hdir hpre
          (fun y B₁ B₂ => ∃ C₁ C₂, P y C₁ C₂ ∧ Term.LevelEquiv C₁ B₁ ∧ Term.LevelEquiv C₂ B₂)
          ⟨_, _, hP, .inst _ _ _ hls₁ has₁, .inst _ _ _ hls₂ has₂⟩
          (fun hnp y B₁ B₂ ⟨C₁, C₂, hp, e₁, e₂⟩ =>
            let ⟨bs₁, bs₂, e₁', e₂'⟩ := hu hnp y C₁ C₂ hp
            ⟨bs₁, bs₂, e₁.symm.trans (e₁'.trans (hv hls₁ has₁ bs₁)),
              e₂.symm.trans (e₂'.trans (hv hls₂ has₂ bs₂))⟩)
          fun T' hT' ls₁' ls₂' hI₁' as₁' as₂' ⟨C₁, C₂, hp, e₁, e₂⟩ => ?_
        have inv : ∀ {C : Term 0 []} {ls' : List (Level 0)} {as' : InstanceArgs 0 [] decl.scope},
            Term.LevelEquiv C (.inst T'.name qs ls' ps as') →
            ∃ (ls'' : List (Level 0)) (as'' : InstanceArgs 0 [] decl.scope),
              C = .inst T'.name qs ls'' ps as'' ∧ Level.ListEquiv ls'' ls' ∧
                InstanceArgs.LevelEquiv as'' as' := fun e => by
          cases e
          exact ⟨_, _, rfl, ‹_›, ‹_›⟩
        obtain ⟨ls₁'', as₁'', rfl, hl₁, ha₁⟩ := inv e₁
        obtain ⟨ls₂'', as₂'', rfl, -, ha₂⟩ := inv e₂
        have hI'' := hI₁'.levelEquiv hl₁.symm
        exact NestDesPos.levelEquiv
          (elim_levelEquiv hE fun _ _ _ _ _ hp e₁' e₂' => ⟨_, _, hp, e₁', e₂'⟩)
          (hS T' hT' ls₁'' ls₂'' hI'' as₁'' as₂'' hp)
          (Destructors.substLevels_levelEquiv (hl₁.getFin hI''.levels hI₁'.levels) _)
          ha₁.toSubst ha₂.toSubst
  | _, _, _, hE, _, _, _, _, _, _, _, .data (decl := decl) (ls₁ := ls₁) h hI hls hdir a₁ a₂ hctx ha
      hS, h₁, h₂ => by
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
          NestTelPos.levelEquiv
            (elim_levelEquiv
              (P := decl.EqualInstances sig ι hI.toAsMany _ _ _ a₁ a₂)
              (P' := decl.EqualInstances sig ι hI.toAsMany _ _ _ a₁ a₂) hE
              fun _ _ _ _ _ h h₁ h₂ =>
                TypeDeclaration.EqualInstances.levelEquiv has₁ has₂ h h₁ h₂)
            (hS T' hT' c hc bs₁ bs₂ hbs) (Telescope.LevelEquiv.refl _)
            (has₁.uniform_withVarying bs₁) (has₂.uniform_withVarying bs₂)
        rw [hρ] at hctx ha' hS'
        exact .data h hI' (hls₁.symm.trans (hls.trans hls₂)) hdir a₁ a₂ hctx ha' hS'

/-- The positions of destructors are those of destructors equal to them up to the values of their
levels, at substitutions equal to theirs up to the values of their levels. -/
theorem NestDesPos.levelEquiv :
    {α : Type} → {E E' : α → Term 0 [] → Term 0 [] → Prop} →
      (∀ a A₁ A₂ A₁' A₂', E a A₁ A₂ → Term.LevelEquiv A₁ A₁' → Term.LevelEquiv A₂ A₂' →
        E' a A₁' A₂') →
      {use : NestUse} → {m₁ m₂ : Name → Option α} → {Γ : Scope} → {ν₁ ν₂ : Nesting α Γ} →
      {ns : List Name} → {ds ds' : Destructors 0 Γ ns} → {θ₁ θ₂ θ₁' θ₂' : Subst 0 [] Γ} →
      NestDesPos sig ι E use m₁ m₂ @ν₁ @ν₂ ds @θ₁ @θ₂ →
      Destructors.LevelEquiv ds ds' → Subst.LevelEquiv θ₁ θ₁' → Subst.LevelEquiv θ₂ θ₂' →
      NestDesPos sig ι E' use m₁ m₂ @ν₁ @ν₂ ds' @θ₁' @θ₂'
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, .nil, .nil, _, _ => .nil
  | _, _, _, hE, _, _, _, _, _, _, _, _, _, _, _, _, _, .cons hν₁ hν₂ hG,
      .cons _ _ _ _ _ hΘ hB _ hds, h₁, h₂ =>
    .cons ((hB.nest _).symm.trans hν₁) ((hB.nest _).symm.trans hν₂) fun f₁ f₂ hf =>
      NestDesPos.levelEquiv hE (hG f₁ f₂ fun τ₁ τ₂ hτ => (hf τ₁ τ₂ (EqSubst.levelEquiv
          (Context.LevelEquiv.append .empty (hΘ.subst h₁)) hτ)).levelEquiv
        (Term.LevelEquiv.refl _) (Term.LevelEquiv.refl _)
        (hB.subst (Subst.LevelEquiv.append h₁ (Subst.LevelEquiv.refl _))).symm) hds
      (h₁.snoc (Term.LevelEquiv.refl f₁)) (h₂.snoc (Term.LevelEquiv.refl f₂))
  | _, _, _, hE, _, _, _, _, _, _, _, _, _, _, _, _, _, .nested hB' hG,
      .cons _ _ _ _ _ hΘ hB _ hds, h₁, h₂ =>
    .nested
      (fun τ₁ τ₂ hτ => (hB.nest _) ▸ (hB.nest _) ▸ NestPos.levelEquiv hE (hB' τ₁ τ₂
        (EqSubst.levelEquiv (Context.LevelEquiv.append .empty (hΘ.subst h₁).symm) hτ))
        (hB.subst (Subst.LevelEquiv.append h₁ (Subst.LevelEquiv.refl _)))
        (hB.subst (Subst.LevelEquiv.append h₂ (Subst.LevelEquiv.refl _))))
      fun f₁ f₂ => NestDesPos.levelEquiv hE (hG f₁ f₂) hds (h₁.snoc (Term.LevelEquiv.refl f₁))
        (h₂.snoc (Term.LevelEquiv.refl f₂))

/-- The positions of fields are those of fields equal to them up to the values of their levels, at
substitutions equal to theirs up to the values of their levels. -/
theorem NestTelPos.levelEquiv :
    {α : Type} → {E E' : α → Term 0 [] → Term 0 [] → Prop} →
      (∀ a A₁ A₂ A₁' A₂', E a A₁ A₂ → Term.LevelEquiv A₁ A₁' → Term.LevelEquiv A₂ A₂' →
        E' a A₁' A₂') →
      {use : NestUse} → {m₁ m₂ : Name → Option α} → {Γ : Scope} → {ν₁ ν₂ : Nesting α Γ} →
      {ps : List Parameter} → {Θ Θ' : Telescope 0 Γ ps} → {θ₁ θ₂ θ₁' θ₂' : Subst 0 [] Γ} →
      NestTelPos sig ι E use m₁ m₂ @ν₁ @ν₂ Θ @θ₁ @θ₂ → Telescope.LevelEquiv Θ Θ' →
      Subst.LevelEquiv θ₁ θ₁' → Subst.LevelEquiv θ₂ θ₂' →
      NestTelPos sig ι E' use m₁ m₂ @ν₁ @ν₂ Θ' @θ₁' @θ₂'
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, .nil, .nil, _, _ => .nil
  | _, _, _, hE, _, _, _, _, _, _, _, _, _, _, _, _, _, .cons hν₁ hν₂ hΘ, .cons _ _ hA hΘ',
      h₁, h₂ =>
    .cons ((hA.nest _).symm.trans hν₁) ((hA.nest _).symm.trans hν₂) fun a₁ a₂ ha =>
      NestTelPos.levelEquiv hE
        (hΘ a₁ a₂ (ha.levelEquiv (Term.LevelEquiv.refl _) (Term.LevelEquiv.refl _)
          (hA.subst h₁).symm)) hΘ'
        (h₁.snoc (Term.LevelEquiv.refl a₁)) (h₂.snoc (Term.LevelEquiv.refl a₂))
  | _, _, _, hE, _, _, _, _, _, _, _, _, _, _, _, _, _, .nested hA' hΘ, .cons _ _ hA hΘ', h₁, h₂ =>
    .nested ((hA.nest _) ▸ (hA.nest _) ▸ NestPos.levelEquiv hE hA' (hA.subst h₁) (hA.subst h₂))
      fun a₁ a₂ => NestTelPos.levelEquiv hE (hΘ a₁ a₂) hΘ' (h₁.snoc (Term.LevelEquiv.refl a₁))
        (h₂.snoc (Term.LevelEquiv.refl a₂))

end

/-! ## Change of the Positions

The positions of two types stay at the same places when their objects change, and a relation at
these objects gives the relation that it implies at those that replace them. -/

/-- A relation that relates each object to at most one other does so beside equal names. -/
theorem liftRel_eq_unique {α β : Type} {r : α → β → Prop}
    (hr : ∀ a b b', r a b → r a b' → b = b') :
    ∀ (a : α ⊕ Name) (b b' : β ⊕ Name), Sum.LiftRel r Eq a b → Sum.LiftRel r Eq a b' → b = b'
  | _, _, _, .inl h, .inl h' => congrArg Sum.inl (hr _ _ _ h h')
  | _, _, _, .inr h, .inr h' => congrArg Sum.inr (h.symm.trans h')

/-- Relations at two kinds of positions follow a relation of the first kind, beside equal names. -/
theorem elim_of_liftRel {α β : Type} {r : α → β → Prop} {E : α → Term 0 [] → Term 0 [] → Prop}
    {E' : β → Term 0 [] → Term 0 [] → Prop} {P : Name → Term 0 [] → Term 0 [] → Prop}
    (hE : ∀ a b A₁ A₂, r a b → E a A₁ A₂ → E' b A₁ A₂) :
    ∀ (a : α ⊕ Name) (b : β ⊕ Name) (A₁ A₂ : Term 0 []), Sum.LiftRel r Eq a b →
      Sum.elim E P a A₁ A₂ → Sum.elim E' P b A₁ A₂
  | _, _, _, _, .inl h, h' => hE _ _ _ _ h h'
  | _, _, _, _, .inr rfl, h' => h'

/-- The nestings of the parameters at the two kinds of positions are related as those of the
arguments. -/
theorem innerNesting_rel {α β : Type} {r : α → β → Prop} {Δ : Scope} {ns : List (Nest α)}
    {ms : List (Nest β)} (h : Nest.ListRel₃ (fun a b _ => r a b) ns ms ms) :
    Nesting.Rel (Sum.LiftRel r Eq) (innerNesting (Δ := Δ) ns) (innerNesting ms) :=
  fun _ x => (Nesting.ofArgs_rel₃ h _ x).map fun _ _ _ h => .inl h

mutual

/-- Two types whose nestings have the same positions as two others, at objects that `r` gives, hold
at their positions the types that the relation of the others implies. -/
theorem NestPos.transport :
    {α β : Type} → {r : α → β → Prop} → (∀ a b b', r a b → r a b' → b = b') →
      {E : α → Term 0 [] → Term 0 [] → Prop} → {E' : β → Term 0 [] → Term 0 [] → Prop} →
      (∀ a b A₁ A₂, r a b → E a A₁ A₂ → E' b A₁ A₂) →
      {use : NestUse} → {τ₁ τ₂ : Nest α} → {τ₁' τ₂' : Nest β} → {A₁ A₂ : Term 0 []} →
      Nest.Rel r τ₁ τ₁' → Nest.Rel r τ₂ τ₂' →
      NestPos sig ι E use τ₁ τ₂ A₁ A₂ → NestPos sig ι E' use τ₁' τ₂' A₁ A₂
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, .plain, .plain, .plain => .plain
  | _, _, _, hr, _, _, hE, _, _, _, _, _, _, _, .direct h₁, .direct h₂, .direct h =>
    hr _ _ _ h₁ h₂ ▸ .direct (hE _ _ _ _ h₁ h)
  | _, _, _, hr, _, _, hE, _, _, _, _, _, _, _, .inst h₁, .inst h₂,
      .codata h hI hls hrec hdir hpre P hP hu hS =>
    .codata h hI hls hrec hdir hpre P hP hu fun T' hT' ls₁' ls₂' hI' as₁' as₂' hp =>
      NestDesPos.transport (liftRel_eq_unique hr) (elim_of_liftRel hE)
        (Nest.marks_rel₃ _ fun _ => .inr rfl) (Nest.marks_rel₃ _ fun _ => .inr rfl)
        (innerNesting_rel h₁) (innerNesting_rel h₂) (hS T' hT' ls₁' ls₂' hI' as₁' as₂' hp)
  | _, _, _, hr, _, _, hE, _, _, _, _, _, _, _, .inst h₁, .inst h₂,
      .data h hI hls hdir a₁ a₂ hctx ha hS =>
    .data h hI hls hdir a₁ a₂ hctx ha fun T' hT' c hc bs₁ bs₂ hbs =>
      NestTelPos.transport (liftRel_eq_unique hr) (elim_of_liftRel hE)
        (Nest.marks_rel₃ _ fun _ => .inr rfl) (Nest.marks_rel₃ _ fun _ => .inr rfl)
        (innerNesting_rel h₁) (innerNesting_rel h₂) (hS T' hT' c hc bs₁ bs₂ hbs)

theorem NestDesPos.transport :
    {α β : Type} → {r : α → β → Prop} → (∀ a b b', r a b → r a b' → b = b') →
      {E : α → Term 0 [] → Term 0 [] → Prop} → {E' : β → Term 0 [] → Term 0 [] → Prop} →
      (∀ a b A₁ A₂, r a b → E a A₁ A₂ → E' b A₁ A₂) →
      {use : NestUse} → {m₁ m₂ : Name → Option α} → {m₁' m₂' : Name → Option β} →
      Nest.MarksRel₃ (fun a b _ => r a b) m₁ m₁' m₁' →
      Nest.MarksRel₃ (fun a b _ => r a b) m₂ m₂' m₂' →
      {Γ : Scope} → {ν₁ ν₂ : Nesting α Γ} → {ν₁' ν₂' : Nesting β Γ} →
      Nesting.Rel r @ν₁ @ν₁' → Nesting.Rel r @ν₂ @ν₂' →
      {ns : List Name} → {ds : Destructors 0 Γ ns} → {θ₁ θ₂ : Subst 0 [] Γ} →
      NestDesPos sig ι E use m₁ m₂ @ν₁ @ν₂ ds @θ₁ @θ₂ →
      NestDesPos sig ι E' use m₁' m₂' @ν₁' @ν₂' ds @θ₁ @θ₂
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, .nil => .nil
  | _, _, _, hr, _, _, hE, _, _, _, _, _, hm₁, hm₂, _, _, _, _, _, h₁, h₂, _, _, _, _,
      .cons (B := B) hν₁ hν₂ hG =>
    .cons ((Term.nest_marks_rel₃ hm₁ (Nesting.liftN_rel₃ _ h₁) B).eq_plain.1.2 hν₁)
      ((Term.nest_marks_rel₃ hm₂ (Nesting.liftN_rel₃ _ h₂) B).eq_plain.1.2 hν₂)
      fun f₁ f₂ hf => NestDesPos.transport hr hE hm₁ hm₂ (Nesting.lift_rel₃ h₁)
        (Nesting.lift_rel₃ h₂) (hG f₁ f₂ hf)
  | _, _, _, hr, _, _, hE, _, _, _, _, _, hm₁, hm₂, _, _, _, _, _, h₁, h₂, _, _, _, _,
      .nested (B := B) hB hG =>
    .nested (fun τ₁ τ₂ hτ => NestPos.transport hr hE
        (Term.nest_marks_rel₃ hm₁ (Nesting.liftN_rel₃ _ h₁) B)
        (Term.nest_marks_rel₃ hm₂ (Nesting.liftN_rel₃ _ h₂) B) (hB τ₁ τ₂ hτ))
      fun f₁ f₂ => NestDesPos.transport hr hE hm₁ hm₂ (Nesting.lift_rel₃ h₁)
        (Nesting.lift_rel₃ h₂) (hG f₁ f₂)

theorem NestTelPos.transport :
    {α β : Type} → {r : α → β → Prop} → (∀ a b b', r a b → r a b' → b = b') →
      {E : α → Term 0 [] → Term 0 [] → Prop} → {E' : β → Term 0 [] → Term 0 [] → Prop} →
      (∀ a b A₁ A₂, r a b → E a A₁ A₂ → E' b A₁ A₂) →
      {use : NestUse} → {m₁ m₂ : Name → Option α} → {m₁' m₂' : Name → Option β} →
      Nest.MarksRel₃ (fun a b _ => r a b) m₁ m₁' m₁' →
      Nest.MarksRel₃ (fun a b _ => r a b) m₂ m₂' m₂' →
      {Γ : Scope} → {ν₁ ν₂ : Nesting α Γ} → {ν₁' ν₂' : Nesting β Γ} →
      Nesting.Rel r @ν₁ @ν₁' → Nesting.Rel r @ν₂ @ν₂' →
      {ps : List Parameter} → {Θ : Telescope 0 Γ ps} → {θ₁ θ₂ : Subst 0 [] Γ} →
      NestTelPos sig ι E use m₁ m₂ @ν₁ @ν₂ Θ @θ₁ @θ₂ →
      NestTelPos sig ι E' use m₁' m₂' @ν₁' @ν₂' Θ @θ₁ @θ₂
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, .nil => .nil
  | _, _, _, hr, _, _, hE, _, _, _, _, _, hm₁, hm₂, _, _, _, _, _, h₁, h₂, _, _, _, _,
      .cons (A := A) hν₁ hν₂ hΘ =>
    .cons ((Term.nest_marks_rel₃ hm₁ h₁ A).eq_plain.1.2 hν₁)
      ((Term.nest_marks_rel₃ hm₂ h₂ A).eq_plain.1.2 hν₂)
      fun a₁ a₂ ha => NestTelPos.transport hr hE hm₁ hm₂ (Nesting.lift_rel₃ h₁)
        (Nesting.lift_rel₃ h₂) (hΘ a₁ a₂ ha)
  | _, _, _, hr, _, _, hE, _, _, _, _, _, hm₁, hm₂, _, _, _, _, _, h₁, h₂, _, _, _, _,
      .nested (A := A) hA hΘ =>
    .nested (NestPos.transport hr hE (Term.nest_marks_rel₃ hm₁ h₁ A)
        (Term.nest_marks_rel₃ hm₂ h₂ A) hA)
      fun a₁ a₂ => NestTelPos.transport hr hE hm₁ hm₂ (Nesting.lift_rel₃ h₁)
        (Nesting.lift_rel₃ h₂) (hΘ a₁ a₂)

end

section

variable {α : Type} {E E' : α → Term 0 [] → Term 0 [] → Prop} {use : NestUse} {τ₁ τ₂ : Nest α}
  {A₁ A₂ : Term 0 []}

/-- Two types hold related types at their positions for a relation that relates more of them. -/
theorem NestPos.mono (hE : ∀ a B₁ B₂, E' a B₁ B₂ → E a B₁ B₂) :
    NestPos sig ι E' use τ₁ τ₂ A₁ A₂ → NestPos sig ι E use τ₁ τ₂ A₁ A₂ :=
  NestPos.transport (r := Eq) (fun _ _ _ h h' => h.symm.trans h') (fun _ _ _ _ e => e ▸ hE _ _ _)
    (Nest.rel₃_refl (r := fun a b _ => a = b) (fun _ => rfl) _)
    (Nest.rel₃_refl (r := fun a b _ => a = b) (fun _ => rfl) _)

/-- The objects at the positions of two types satisfy what those of their nestings satisfy. -/
theorem NestPos.restrict {p : α → Prop} (h₁ : Nest.All p τ₁) (h₂ : Nest.All p τ₂) :
    NestPos sig ι E use τ₁ τ₂ A₁ A₂ →
      NestPos sig ι (fun a B₁ B₂ => p a ∧ E a B₁ B₂) use τ₁ τ₂ A₁ A₂ :=
  NestPos.transport (r := fun a b => a = b ∧ p a) (fun _ _ _ h h' => h.1.symm.trans h'.1)
    (fun _ _ _ _ ⟨e, hp⟩ h => e ▸ ⟨hp, h⟩) (h₁.rel₃ fun _ h => ⟨rfl, h⟩)
    (h₂.rel₃ fun _ h => ⟨rfl, h⟩)

variable {β : Type} {f : α → β} {F : β → Term 0 [] → Term 0 [] → Prop}

/-- The types at the positions that `f` gives are those at the positions that it reads. -/
theorem NestPos.map :
    NestPos sig ι (fun a => F (f a)) use τ₁ τ₂ A₁ A₂ →
      NestPos sig ι F use (τ₁.map f) (τ₂.map f) A₁ A₂ :=
  NestPos.transport (r := fun a b => b = f a) (fun _ _ _ h h' => h.trans h'.symm)
    (fun _ _ _ _ e h => e ▸ h) (Nest.rel_map (r := fun a b => b = f a) (fun _ => rfl) _)
    (Nest.rel_map (r := fun a b => b = f a) (fun _ => rfl) _)

/-- The types at the positions that an injective `f` reads are those at the positions that it
gives. -/
theorem NestPos.of_map (hf : ∀ a b, f a = f b → a = b) :
    NestPos sig ι F use (τ₁.map f) (τ₂.map f) A₁ A₂ →
      NestPos sig ι (fun a => F (f a)) use τ₁ τ₂ A₁ A₂ :=
  NestPos.transport (r := fun b a => b = f a) (fun _ _ _ h h' => hf _ _ (h.symm.trans h'))
    (fun _ _ _ _ e h => e ▸ h) (Nest.map_rel f _) (Nest.map_rel f _)

end

/-! ## Results of the Destructors and Types of the Fields

The result of each destructor of related destructors holds related types at its positions, at
observations equal at the destructors before it whose result has no position, and the type of each
field does.
In a block, whose types are marked beside the positions of the nestings of the variables, a type
that holds no type of the block holds related types at the positions of the variables, and an
instance of a type of the block is related to the other one by the relation of the block. -/

section

variable {α : Type} {E : α → Term 0 [] → Term 0 [] → Prop} {use : NestUse}

/-- The results of the first destructor hold related types at their positions, at equal
arguments. -/
theorem NestDesPos.head {m₁ m₂ : Name → Option α} {Γ : Scope} {ν₁ ν₂ : Nesting α Γ} {d : Name}
    {ns : List Name} {ps : List Parameter} {p q ς : Grade} {Θ : Telescope 0 Γ ps}
    {B : Term 0 (Γ.extend ps.length)} {ψ : ResultOwnership Grade ps.length} {κ : Universe 0}
    {ds : Destructors 0 (.secondOrder ps ψ :: Γ) ns} {θ₁ θ₂ : Subst 0 [] Γ}
    (h : NestDesPos sig ι E use m₁ m₂ @ν₁ @ν₂ (.cons (d := d) p q ς Θ B κ ψ ds) @θ₁ @θ₂)
    {τ₁ τ₂ : Subst 0 [] (Scope.extend [] ps.length)}
    (hτ : EqSubst sig ι (Context.empty.append (Θ.subst θ₁)) τ₁ τ₂) :
    NestPos sig ι E use (B.nest m₁ (Nesting.liftN ps.length @ν₁))
      (B.nest m₂ (Nesting.liftN ps.length @ν₂)) (B.subst (Subst.append θ₁ τ₁))
      (B.subst (Subst.append θ₂ τ₂)) := by
  cases h with
  | cons hν₁ hν₂ _ => rw [hν₁, hν₂]; exact .plain
  | nested hB _ => exact hB _ _ hτ

/-- The destructors after the first one hold related types at their positions, at abstractions for
it that are equal when its result has no position. -/
theorem NestDesPos.tail {m₁ m₂ : Name → Option α} {Γ : Scope} {ν₁ ν₂ : Nesting α Γ} {d : Name}
    {ns : List Name} {ps : List Parameter} {p q ς : Grade} {Θ : Telescope 0 Γ ps}
    {B : Term 0 (Γ.extend ps.length)} {ψ : ResultOwnership Grade ps.length} {κ : Universe 0}
    {ds : Destructors 0 (.secondOrder ps ψ :: Γ) ns} {θ₁ θ₂ : Subst 0 [] Γ}
    (h : NestDesPos sig ι E use m₁ m₂ @ν₁ @ν₂ (.cons (d := d) p q ς Θ B κ ψ ds) @θ₁ @θ₂)
    (f₁ f₂ : Term 0 (Scope.extend [] ps.length))
    (hf : B.nest m₁ (Nesting.liftN ps.length @ν₁) = .plain → ∀ ts us : Args 0 [] ps,
      EqSubst sig ι (Context.empty.append (Θ.subst θ₁)) ts.toSubst us.toSubst →
      ValidEqTerm₀ sig ι (f₁.subst ts.toSubst) (f₂.subst us.toSubst)
        (B.subst (Subst.append θ₁ ts.toSubst))) :
    NestDesPos sig ι E use m₁ m₂ (Nesting.lift (e := .secondOrder ps ψ) @ν₁)
      (Nesting.lift (e := .secondOrder ps ψ) @ν₂) ds (Subst.snoc (e := .secondOrder ps ψ) θ₁ f₁)
      (Subst.snoc (e := .secondOrder ps ψ) θ₂ f₂) := by
  cases h with
  | cons hν₁ _ hG =>
    refine hG _ _ fun τ₁ τ₂ hτ => ?_
    obtain ⟨ts, rfl⟩ := Subst.exists_args ps @τ₁
    obtain ⟨us, rfl⟩ := Subst.exists_args ps @τ₂
    exact hf hν₁ ts us hτ
  | nested _ hG => exact hG _ _

/-- The results of each destructor hold related types at their positions, at equal arguments and at
observations that are equal at the destructors before it whose result has no position. -/
theorem NestDesPos.pos {m₁ m₂ : Name → Option α} {f₁ f₂ : Observations} {d : Name} {p q ς : Grade}
    {ps : List Parameter} :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors 0 Γ ns} → {ν₁ ν₂ : Nesting α Γ} →
      {θ₁ θ₂ : Subst 0 [] Γ} → NestDesPos sig ι E use m₁ m₂ @ν₁ @ν₂ ds @θ₁ @θ₂ →
      (∀ {d : Name} {p q ς : Grade} {ps : List Parameter} {Ξ : Scope} {Θ : Telescope 0 Ξ ps}
        {B : Term 0 (Ξ.extend ps.length)} {ψ : ResultOwnership Grade ps.length}
        (hpos : ds.Pos d p q ς Ξ Θ B ψ),
        B.nest m₁ (Nesting.liftN ps.length (hpos.nesting @ν₁)) = .plain →
        ∀ ts us : Args 0 [] ps,
        EqSubst sig ι (Context.empty.append (Θ.subst (hpos.obsSubst f₁ θ₁)))
          ts.toSubst us.toSubst →
        ValidEqTerm₀ sig ι ((f₁ d ps).subst ts.toSubst) ((f₂ d ps).subst us.toSubst)
          (B.subst (Subst.append (hpos.obsSubst f₁ θ₁) ts.toSubst))) →
      {Ξ : Scope} → {Θ : Telescope 0 Ξ ps} → {B : Term 0 (Ξ.extend ps.length)} →
      {ψ : ResultOwnership Grade ps.length} → (hpos : ds.Pos d p q ς Ξ Θ B ψ) →
      ∀ ts us : Args 0 [] ps,
      EqSubst sig ι (Context.empty.append (Θ.subst (hpos.obsSubst f₁ θ₁)))
        ts.toSubst us.toSubst →
      NestPos sig ι E use (B.nest m₁ (Nesting.liftN ps.length (hpos.nesting @ν₁)))
        (B.nest m₂ (Nesting.liftN ps.length (hpos.nesting @ν₂)))
        (B.subst (Subst.append (hpos.obsSubst f₁ θ₁) ts.toSubst))
        (B.subst (Subst.append (hpos.obsSubst f₂ θ₂) us.toSubst))
  | _, _, _, _, _, _, _, h, _, _, _, _, _, .here, _, _, hts => h.head hts
  | _, _, .cons (d := d₀) (ps := ps₀) .., _, _, _, _, h, hf, _, _, _, _, .there hpos, ts, us, hts =>
    NestDesPos.pos (h.tail (f₁ d₀ ps₀) (f₂ d₀ ps₀) (hf .here)) (fun h => hf (.there h)) hpos ts us
      hts

/-- The types of the first field hold related types at their positions. -/
theorem NestTelPos.head {m₁ m₂ : Name → Option α} {Γ : Scope} {ν₁ ν₂ : Nesting α Γ}
    {ps : List Parameter} {q : Grade} {p : Parameter} {A : Term 0 Γ}
    {Θ : Telescope 0 (.var :: Γ) ps} {θ₁ θ₂ : Subst 0 [] Γ}
    (h : NestTelPos sig ι E use m₁ m₂ @ν₁ @ν₂ (.cons q p A Θ) @θ₁ @θ₂) :
    NestPos sig ι E use (A.nest m₁ @ν₁) (A.nest m₂ @ν₂) (A.subst θ₁) (A.subst θ₂) := by
  cases h with
  | cons hν₁ hν₂ _ => rw [hν₁, hν₂]; exact .plain
  | nested hA _ => exact hA

/-- The fields after the first one hold related types at their positions, at terms for it that are
equal when its type has no position. -/
theorem NestTelPos.tail {m₁ m₂ : Name → Option α} {Γ : Scope} {ν₁ ν₂ : Nesting α Γ}
    {ps : List Parameter} {q : Grade} {p : Parameter} {A : Term 0 Γ}
    {Θ : Telescope 0 (.var :: Γ) ps} {θ₁ θ₂ : Subst 0 [] Γ}
    (h : NestTelPos sig ι E use m₁ m₂ @ν₁ @ν₂ (.cons q p A Θ) @θ₁ @θ₂) (a₁ a₂ : Term 0 [])
    (ha : A.nest m₁ @ν₁ = .plain → ValidEqTerm₀ sig ι a₁ a₂ (A.subst θ₁)) :
    NestTelPos sig ι E use m₁ m₂ (Nesting.lift (e := .var) @ν₁) (Nesting.lift (e := .var) @ν₂) Θ
      (Subst.snoc (e := .var) θ₁ a₁) (Subst.snoc (e := .var) θ₂ a₂) := by
  cases h with
  | cons hν₁ _ hΘ => exact hΘ _ _ (ha hν₁)
  | nested _ hΘ => exact hΘ _ _

variable {P : Name → Term 0 [] → Term 0 [] → Prop} {names : List Name}

/-- Two types that hold no type of a block hold related types at the positions of the nestings of
their variables. -/
theorem NestPos.of_blockNest_plain {k : Nat} {Γ : Scope} {ν₁ ν₂ : Nesting α Γ} {A : Term k Γ}
    {A₁ A₂ : Term 0 []} (hA : A.blockNest names = .plain)
    (h : NestPos sig ι (Sum.elim E P) use (A.nest (Nest.marks names .inr) (Nesting.map .inl @ν₁))
      (A.nest (Nest.marks names .inr) (Nesting.map .inl @ν₂)) A₁ A₂) :
    NestPos sig ι E use (A.nest (fun _ => none) @ν₁) (A.nest (fun _ => none) @ν₂) A₁ A₂ := by
  have e : ∀ ν : Nesting α Γ, A.nest (Nest.marks names (Sum.inr (α := α)))
      (Nesting.map Sum.inl @ν) = (A.nest (fun _ => none) @ν).map Sum.inl := fun ν =>
    (Term.nest_marks_of_blockNest names _ (fun _ _ => rfl) _ A hA).trans
      (Term.nest_map Sum.inl (fun _ => none) (fun _ _ => rfl) A).symm
  rw [e, e] at h
  exact NestPos.of_map (F := Sum.elim E P) (fun _ _ => Sum.inl.inj) h

/-- Two instances of a type of a block are related by the relation of the block. -/
theorem NestPos.of_blockNest_direct {k : Nat} {Γ : Scope} {μ₁ μ₂ : Nesting (α ⊕ Name) Γ}
    {A : Term k Γ} {D : Name} {A₁ A₂ : Term 0 []} (hA : A.blockNest names = .direct D)
    (h : NestPos sig ι (Sum.elim E P) use (A.nest (Nest.marks names .inr) @μ₁)
      (A.nest (Nest.marks names .inr) @μ₂) A₁ A₂) : P D A₁ A₂ := by
  rw [(Term.nest_marks_of_blockNest_direct names _ _ hA).1,
    (Term.nest_marks_of_blockNest_direct names _ _ hA).1] at h
  cases h with
  | direct h => exact h

/-- The nesting of a type at the marks of a block and at nestings of the variables has no position
only when the type holds no type of the block and has none at these nestings. -/
theorem Term.nest_inner_eq_plain {k : Nat} {Γ : Scope} {ν : Nesting α Γ} {A : Term k Γ}
    (h : A.nest (Nest.marks names (Sum.inr (α := α))) (Nesting.map Sum.inl @ν) = .plain) :
    A.blockNest names = .plain ∧ A.nest (fun _ => none) @ν = .plain :=
  ⟨Term.blockNest_eq_plain_of_marks h, Nest.isPlain_iff.1 (Term.nest_marks_isPlain_mono
    (fun _ _ => rfl) (fun _ _ hx =>
      Nest.isPlain_iff.2 (Nest.map_eq_plain.1 (Nest.isPlain_iff.1 hx))) A (Nest.isPlain_iff.2 h))⟩

/-- The results of the first destructor of a block hold related types at the positions of the
nestings of the variables when they hold no type of the block, and are related by the relation of
the block when they are instances of one of its types. -/
theorem NestDesPos.head_inner {Γ : Scope} {ν₁ ν₂ : Nesting α Γ} {d : Name}
    {ns : List Name} {ps : List Parameter} {p q ς : Grade} {Θ : Telescope 0 Γ ps}
    {B : Term 0 (Γ.extend ps.length)} {ψ : ResultOwnership Grade ps.length} {κ : Universe 0}
    {ds : Destructors 0 (.secondOrder ps ψ :: Γ) ns} {θ₁ θ₂ : Subst 0 [] Γ}
    (h : NestDesPos sig ι (Sum.elim E P) use (Nest.marks names .inr) (Nest.marks names .inr)
      (Nesting.map .inl @ν₁) (Nesting.map .inl @ν₂) (.cons (d := d) p q ς Θ B κ ψ ds) @θ₁ @θ₂)
    {τ₁ τ₂ : Subst 0 [] (Scope.extend [] ps.length)}
    (hτ : EqSubst sig ι (Context.empty.append (Θ.subst θ₁)) τ₁ τ₂) :
    (B.blockNest names = .plain →
      NestPos sig ι E use (B.nest (fun _ => none) (Nesting.liftN ps.length @ν₁))
        (B.nest (fun _ => none) (Nesting.liftN ps.length @ν₂)) (B.subst (Subst.append θ₁ τ₁))
        (B.subst (Subst.append θ₂ τ₂))) ∧
      ∀ y, B.blockNest names = .direct y →
        P y (B.subst (Subst.append θ₁ τ₁)) (B.subst (Subst.append θ₂ τ₂)) := by
  have h := h.head hτ
  rw [← Nesting.map_liftN, ← Nesting.map_liftN] at h
  exact ⟨fun hB => h.of_blockNest_plain hB, fun _ hB => h.of_blockNest_direct hB⟩

/-- The destructors of a block after the first one hold related types at their positions, as
`NestDesPos.tail` gives them. -/
theorem NestDesPos.tail_inner {Γ : Scope} {ν₁ ν₂ : Nesting α Γ} {d : Name}
    {ns : List Name} {ps : List Parameter} {p q ς : Grade} {Θ : Telescope 0 Γ ps}
    {B : Term 0 (Γ.extend ps.length)} {ψ : ResultOwnership Grade ps.length} {κ : Universe 0}
    {ds : Destructors 0 (.secondOrder ps ψ :: Γ) ns} {θ₁ θ₂ : Subst 0 [] Γ}
    (h : NestDesPos sig ι (Sum.elim E P) use (Nest.marks names .inr) (Nest.marks names .inr)
      (Nesting.map .inl @ν₁) (Nesting.map .inl @ν₂) (.cons (d := d) p q ς Θ B κ ψ ds) @θ₁ @θ₂)
    (f₁ f₂ : Term 0 (Scope.extend [] ps.length))
    (hf : B.blockNest names = .plain →
      B.nest (fun _ => none) (Nesting.liftN ps.length @ν₁) = .plain → ∀ ts us : Args 0 [] ps,
      EqSubst sig ι (Context.empty.append (Θ.subst θ₁)) ts.toSubst us.toSubst →
      ValidEqTerm₀ sig ι (f₁.subst ts.toSubst) (f₂.subst us.toSubst)
        (B.subst (Subst.append θ₁ ts.toSubst))) :
    NestDesPos sig ι (Sum.elim E P) use (Nest.marks names .inr) (Nest.marks names .inr)
      (Nesting.map .inl (Nesting.lift (e := .secondOrder ps ψ) @ν₁))
      (Nesting.map .inl (Nesting.lift (e := .secondOrder ps ψ) @ν₂)) ds
      (Subst.snoc (e := .secondOrder ps ψ) θ₁ f₁) (Subst.snoc (e := .secondOrder ps ψ) θ₂ f₂) := by
  rw [Nesting.map_lift, Nesting.map_lift]
  refine h.tail _ _ fun hB => ?_
  rw [← Nesting.map_liftN] at hB
  exact hf (Term.nest_inner_eq_plain hB).1 (Term.nest_inner_eq_plain hB).2

/-- The results of each destructor of a block hold related types at the positions of the nestings of
the variables when they hold no type of the block, and are related by the relation of the block when
they are instances of one of its types, at equal arguments and at observations that are equal at the
destructors before it whose result has no position. -/
theorem NestDesPos.pos_inner {Γ : Scope} {ν₁ ν₂ : Nesting α Γ} {ns : List Name}
    {ds : Destructors 0 Γ ns} {θ₁ θ₂ : Subst 0 [] Γ}
    (h : NestDesPos sig ι (Sum.elim E P) use (Nest.marks names .inr) (Nest.marks names .inr)
      (Nesting.map .inl @ν₁) (Nesting.map .inl @ν₂) ds @θ₁ @θ₂) {f₁ f₂ : Observations}
    (hf : ∀ {d : Name} {p q ς : Grade} {ps : List Parameter} {Ξ : Scope} {Θ : Telescope 0 Ξ ps}
      {B : Term 0 (Ξ.extend ps.length)} {ψ : ResultOwnership Grade ps.length}
      (hpos : ds.Pos d p q ς Ξ Θ B ψ), B.blockNest names = .plain →
      B.nest (fun _ => none) (Nesting.liftN ps.length (hpos.nesting @ν₁)) = .plain →
      ∀ ts us : Args 0 [] ps,
      EqSubst sig ι (Context.empty.append (Θ.subst (hpos.obsSubst f₁ θ₁)))
        ts.toSubst us.toSubst →
      ValidEqTerm₀ sig ι ((f₁ d ps).subst ts.toSubst) ((f₂ d ps).subst us.toSubst)
        (B.subst (Subst.append (hpos.obsSubst f₁ θ₁) ts.toSubst)))
    {d : Name} {p q ς : Grade} {ps : List Parameter} {Ξ : Scope} {Θ : Telescope 0 Ξ ps}
    {B : Term 0 (Ξ.extend ps.length)} {ψ : ResultOwnership Grade ps.length}
    (hpos : ds.Pos d p q ς Ξ Θ B ψ) (ts us : Args 0 [] ps)
    (hts : EqSubst sig ι (Context.empty.append (Θ.subst (hpos.obsSubst f₁ θ₁)))
      ts.toSubst us.toSubst) :
    (B.blockNest names = .plain →
      NestPos sig ι E use
        (B.nest (fun _ => none) (Nesting.liftN ps.length (hpos.nesting @ν₁)))
        (B.nest (fun _ => none) (Nesting.liftN ps.length (hpos.nesting @ν₂)))
        (B.subst (Subst.append (hpos.obsSubst f₁ θ₁) ts.toSubst))
        (B.subst (Subst.append (hpos.obsSubst f₂ θ₂) us.toSubst))) ∧
      ∀ y, B.blockNest names = .direct y →
        P y (B.subst (Subst.append (hpos.obsSubst f₁ θ₁) ts.toSubst))
          (B.subst (Subst.append (hpos.obsSubst f₂ θ₂) us.toSubst)) := by
  have h := h.pos (f₁ := f₁) (f₂ := f₂) (fun hpos hB => by
    rw [← hpos.map_nesting, ← Nesting.map_liftN] at hB
    exact hf hpos (Term.nest_inner_eq_plain hB).1 (Term.nest_inner_eq_plain hB).2) hpos ts us hts
  rw [← hpos.map_nesting, ← hpos.map_nesting, ← Nesting.map_liftN, ← Nesting.map_liftN] at h
  exact ⟨fun hB => h.of_blockNest_plain hB, fun _ hB => h.of_blockNest_direct hB⟩

/-- The type of the first field of a block holds related types at the positions of the nestings of
the variables when it holds no type of the block, and is related by the relation of the block when
it is an instance of one of its types. -/
theorem NestTelPos.head_inner {Γ : Scope} {ν₁ ν₂ : Nesting α Γ}
    {ps : List Parameter} {q : Grade} {p : Parameter} {A : Term 0 Γ}
    {Θ : Telescope 0 (.var :: Γ) ps} {θ₁ θ₂ : Subst 0 [] Γ}
    (h : NestTelPos sig ι (Sum.elim E P) use (Nest.marks names .inr) (Nest.marks names .inr)
      (Nesting.map .inl @ν₁) (Nesting.map .inl @ν₂) (.cons q p A Θ) @θ₁ @θ₂) :
    (A.blockNest names = .plain →
      NestPos sig ι E use (A.nest (fun _ => none) @ν₁) (A.nest (fun _ => none) @ν₂) (A.subst θ₁)
        (A.subst θ₂)) ∧
      ∀ y, A.blockNest names = .direct y → P y (A.subst θ₁) (A.subst θ₂) :=
  ⟨fun hA => h.head.of_blockNest_plain hA, fun _ hA => h.head.of_blockNest_direct hA⟩

/-- The fields of a block after the first one hold related types at their positions, as
`NestTelPos.tail` gives them. -/
theorem NestTelPos.tail_inner {Γ : Scope} {ν₁ ν₂ : Nesting α Γ}
    {ps : List Parameter} {q : Grade} {p : Parameter} {A : Term 0 Γ}
    {Θ : Telescope 0 (.var :: Γ) ps} {θ₁ θ₂ : Subst 0 [] Γ}
    (h : NestTelPos sig ι (Sum.elim E P) use (Nest.marks names .inr) (Nest.marks names .inr)
      (Nesting.map .inl @ν₁) (Nesting.map .inl @ν₂) (.cons q p A Θ) @θ₁ @θ₂) (a₁ a₂ : Term 0 [])
    (ha : A.blockNest names = .plain → A.nest (fun _ => none) @ν₁ = .plain →
      ValidEqTerm₀ sig ι a₁ a₂ (A.subst θ₁)) :
    NestTelPos sig ι (Sum.elim E P) use (Nest.marks names .inr) (Nest.marks names .inr)
      (Nesting.map .inl (Nesting.lift (e := .var) @ν₁))
      (Nesting.map .inl (Nesting.lift (e := .var) @ν₂)) Θ
      (Subst.snoc (e := .var) θ₁ a₁) (Subst.snoc (e := .var) θ₂ a₂) := by
  rw [Nesting.map_lift, Nesting.map_lift]
  exact h.tail _ _ fun hA => ha (Term.nest_inner_eq_plain hA).1 (Term.nest_inner_eq_plain hA).2

end

/-- Destructors none of which is recursive or nested hold related types at their positions at no
marks as at the marks of their block. -/
theorem NestDesPos.none_of_plain {α : Type} {E : α → Term 0 [] → Term 0 [] → Prop}
    {names : List Name} {m : Name → α} :
    {use : NestUse} → {Γ : Scope} → {ν₁ ν₂ : Nesting α Γ} → {ns : List Name} →
      {ds : Destructors 0 Γ ns} → {θ₁ θ₂ : Subst 0 [] Γ} →
      NestDesPos sig ι E use (Nest.marks names m) (Nest.marks names m) @ν₁ @ν₂ ds @θ₁ @θ₂ →
      ds.Plain names →
      NestDesPos sig ι E use (fun _ => none) (fun _ => none) @ν₁ @ν₂ ds @θ₁ @θ₂
  | _, _, _, _, _, _, _, _, .nil, _ => .nil
  | _, _, _, _, _, _, _, _, .cons (B := B) hν₁ hν₂ hG, h =>
    have e := fun Λ => Term.nest_marks_of_blockNest names m (fun _ _ => rfl) Λ B h.cons_inv.1
    .cons ((e _).symm.trans hν₁) ((e _).symm.trans hν₂)
      fun f₁ f₂ hf => NestDesPos.none_of_plain (hG f₁ f₂ hf) h.cons_inv.2
  | _, _, _, _, _, _, _, _, .nested (B := B) hB hG, h =>
    have e := fun Λ => Term.nest_marks_of_blockNest names m (fun _ _ => rfl) Λ B h.cons_inv.1
    .nested (fun τ₁ τ₂ hτ => by rw [← e, ← e]; exact hB τ₁ τ₂ hτ)
      fun f₁ f₂ => NestDesPos.none_of_plain (hG f₁ f₂) h.cons_inv.2

/-- Destructors none of which is recursive or nested hold related types at the positions of the
nestings of their variables. -/
theorem NestDesPos.of_plain {α : Type} {E : α → Term 0 [] → Term 0 [] → Prop}
    {P : Name → Term 0 [] → Term 0 [] → Prop} {names : List Name} {use : NestUse} {Γ : Scope}
    {ν₁ ν₂ : Nesting α Γ} {ns : List Name} {ds : Destructors 0 Γ ns} {θ₁ θ₂ : Subst 0 [] Γ}
    (h : NestDesPos sig ι (Sum.elim E P) use (Nest.marks names .inr) (Nest.marks names .inr)
      (Nesting.map .inl @ν₁) (Nesting.map .inl @ν₂) ds @θ₁ @θ₂) (hds : ds.Plain names) :
    NestDesPos sig ι E use (fun _ => none) (fun _ => none) @ν₁ @ν₂ ds @θ₁ @θ₂ :=
  NestDesPos.transport (r := fun a b => a = .inl b)
    (fun _ _ _ h h' => Sum.inl.inj (h.symm.trans h')) (fun _ _ _ _ e h => by rw [e] at h; exact h)
    Nest.none_marksRel₃ Nest.none_marksRel₃ (fun _ _ => Nest.map_rel _ _)
    (fun _ _ => Nest.map_rel _ _) (h.none_of_plain hds)

/-! ## The Uses

The use `below` asks the plainness of a codata type at the head, which the use `field` does not, so
that the types read at the use `below` are read at the use `field`. -/

/-- Two types that hold related types at their positions at the use `below` hold them at the use
`field`. -/
theorem NestPos.ofBelow {α : Type} {E : α → Term 0 [] → Term 0 [] → Prop} {τ₁ τ₂ : Nest α}
    {A₁ A₂ : Term 0 []} : NestPos sig ι E .below τ₁ τ₂ A₁ A₂ → NestPos sig ι E .field τ₁ τ₂ A₁ A₂
  | .plain => .plain
  | .direct h => .direct h
  | .codata h hI hls _ hdir hpre P hP hu hS => .codata h hI hls nofun hdir hpre P hP hu hS
  | .data h hI hls hdir a₁ a₂ hctx ha hS => .data h hI hls hdir a₁ a₂ hctx ha hS

end

end Sic.Core
