module

public import Sic.Core.Meaning
public import Sic.Core.Meaning.Levels.Substitution
public import Sic.Core.Nesting.Relation
import Sic.Core.Meaning.Levels.Results
import Sic.Core.Soundness.Closed
import Sic.Core.Soundness.DeclaredTypes
import Sic.Core.Soundness.Levels
import Sic.Core.Soundness.Substitution
import Sic.Core.Substitution.Nesting
import Sic.Core.Syntax.Signature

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

/-- Two instances of a data type whose arguments that vary are equal beside the uniform arguments
`a₁` and `a₂` are recursive instances of each other. -/
theorem TypeDeclaration.EqualInstances.self {decl : TypeDeclaration} {qs : List Quality}
    {ls₁ ls₂ : List (Level 0)} {ps : List Grade} (hI : decl.AsMany qs ls₁ ps)
    (hls : Level.ListEquiv ls₁ ls₂) {as₁ as₂ a₁ a₂ : InstanceArgs 0 [] decl.scope} {D : Name}
    (ha : EqSubst sig ι ((decl.params hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
      ((a₁.uniform decl.varying).withVarying (as₁.varying decl.varying)).toSubst
      ((a₂.uniform decl.varying).withVarying (as₂.varying decl.varying)).toSubst) :
    decl.EqualInstances sig ι hI.toAsMany (fun x => (hI.levelSubst x).closedValue) as₁ as₂ a₁ a₂ D
      (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂) := by
  refine ⟨_, _, ha, ?_, ?_⟩ <;> rw [InstanceArgs.withVarying_split]
  · exact (decl.blockInstance_atLevels_subst hI as₁ D).symm
  · exact .trans (.inst _ _ _ hls.symm (.refl _)) (decl.blockInstance_atLevels_subst hI as₂ D).symm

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
theorem NestPos.levelEquiv (hd : sig.Distinct) :
    {α : Type} → {E E' : α → Term 0 [] → Term 0 [] → Prop} →
      (∀ a A₁ A₂ A₁' A₂', E a A₁ A₂ → Term.LevelEquiv A₁ A₁' → Term.LevelEquiv A₂ A₂' →
        E' a A₁' A₂') →
      {use : NestUse} → {κ κ' : Universe 0} → Universe.LevelEquiv κ κ' → {τ₁ τ₂ : Nest α} →
      {A₁ A₂ A₁' A₂' : Term 0 []} → NestPos sig ι E use κ τ₁ τ₂ A₁ A₂ →
      Term.LevelEquiv A₁ A₁' → Term.LevelEquiv A₂ A₂' → NestPos sig ι E' use κ' τ₁ τ₂ A₁' A₂'
  | _, _, _, _, _, _, _, hκ', _, _, _, _, _, _, .plain h, h₁, h₂ =>
    .plain (h.levelEquiv h₁ h₂ hκ'.sort)
  | _, _, _, hE, _, _, _, hκ', _, _, _, _, _, _, .direct h hA₁ hA₂, h₁, h₂ =>
    .direct (hE _ _ _ _ _ h h₁ h₂)
      (hκ'.1 ▸ Level.equal_closed_iff.1 hκ'.2 ▸ hA₁.levelEquiv h₁)
      (hκ'.1 ▸ Level.equal_closed_iff.1 hκ'.2 ▸ hA₂.levelEquiv h₂)
  | _, _, _, hE, _, _, _, hκ', _, _, _, _, _, _, .codata (decl := decl) (D := D) (qs := qs)
      (ps := ps) h hI hadm hls hκ hrec hlift hpre P hF hP hu hS, h₁, h₂ => by
    cases h₁ with
    | inst _ _ _ hls₁ has₁ =>
      cases h₂ with
      | inst _ _ _ hls₂ has₂ =>
        have hI' := hI.levelEquiv hls₁
        have hv : ∀ {ls ls' : List (Level 0)} {as as' : InstanceArgs 0 [] decl.scope},
            Level.ListEquiv ls ls' → InstanceArgs.LevelEquiv as as' →
            ∀ (y : Name) (bs : Args 0 [] decl.varyingParams),
              Term.LevelEquiv (.inst y qs ls ps ((as.uniform decl.varying).withVarying bs))
                (.inst y qs ls' ps ((as'.uniform decl.varying).withVarying bs)) :=
          fun hl has _ bs => .inst _ _ _ hl
            (InstanceArgs.LevelEquiv.withVarying (has.split decl.varying).1
              (Args.LevelEquiv.refl bs))
        have hsort : Universe.LevelEquiv hI.sort hI'.sort := hI.sort_levelEquiv hI' rfl hls₁
        refine .codata h hI' hadm (hls₁.symm.trans (hls.trans hls₂)) (hsort.symm.trans
            (hκ.trans hκ')) hrec hlift hpre
          (fun y B₁ B₂ => ∃ C₁ C₂, P y C₁ C₂ ∧ Term.LevelEquiv C₁ B₁ ∧ Term.LevelEquiv C₂ B₂)
          (fun y B₁ B₂ ⟨C₁, C₂, hp, e₁, e₂⟩ => by
            obtain ⟨hy, l₁, l₂, a₁, a₂, hl₁, hl₂, rfl, rfl⟩ := hF y C₁ C₂ hp
            cases e₁ with
            | inst _ _ _ hl₁' _ =>
            cases e₂ with
            | inst _ _ _ hl₂' _ =>
            exact ⟨hy, _, _, _, _, hl₁'.symm.trans (hl₁.trans hls₁),
              hl₂'.symm.trans (hl₂.trans hls₁), rfl, rfl⟩)
          ⟨_, _, hP, .inst _ _ _ hls₁ has₁, .inst _ _ _ hls₂ has₂⟩
          (fun hnp y B₁ B₂ ⟨C₁, C₂, hp, e₁, e₂⟩ =>
            let ⟨bs₁, bs₂, e₁', e₂'⟩ := hu hnp y C₁ C₂ hp
            ⟨bs₁, bs₂, e₁.symm.trans (e₁'.trans (hv hls₁ has₁ y bs₁)),
              e₂.symm.trans (e₂'.trans (hv hls₂ has₂ y bs₂))⟩)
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
        exact NestDesPos.levelEquiv hd
          (elim_levelEquiv hE fun _ _ _ _ _ hp e₁' e₂' => ⟨_, _, hp, e₁', e₂'⟩) hsort
          (hS T' hT' ls₁'' ls₂'' hI'' as₁'' as₂'' hp)
          (Destructors.substLevels_levelEquiv (hl₁.getFin hI''.levels hI₁'.levels) _)
          ha₁.toSubst ha₂.toSubst
  | _, _, _, hE, _, _, _, hκ', _, _, _, _, _, _, .data (decl := decl) (ls₁ := ls₁) h hI hadm hls
      hκ hdir a₁ a₂ hctx ha hS, h₁, h₂ => by
    cases h₁ with
    | inst _ _ _ hls₁ has₁ =>
      cases h₂ with
      | inst _ _ _ hls₂ has₂ =>
        have hI' := hI.levelEquiv hls₁
        have hsort : Universe.LevelEquiv hI.sort hI'.sort := hI.sort_levelEquiv hI' rfl hls₁
        have hρ : (fun x => (hI.levelSubst x).closedValue) =
            fun x => (hI'.levelSubst x).closedValue :=
          funext fun i => Level.equal_closed_iff.1 (hls₁.getFin hI.levels hI'.levels i)
        have ha' := EqSubst.levelEquiv_subst hctx (has₁.withVarying_varying a₁)
          (has₂.withVarying_varying a₂) ha
        have hS' := fun T' hT' c hc bs₁ bs₂ hbs =>
          NestTelPos.levelEquiv hd
            (elim_levelEquiv
              (P := decl.EqualInstances sig ι hI.toAsMany _ _ _ a₁ a₂)
              (P' := decl.EqualInstances sig ι hI.toAsMany _ _ _ a₁ a₂) hE
              fun _ _ _ _ _ h h₁ h₂ =>
                TypeDeclaration.EqualInstances.levelEquiv has₁ has₂ h h₁ h₂) hsort
            (hS T' hT' c hc bs₁ bs₂ hbs) (Telescope.LevelEquiv.refl _)
            (has₁.uniform_withVarying bs₁) (has₂.uniform_withVarying bs₂)
        rw [hρ] at hctx ha' hS'
        exact .data h hI' hadm (hls₁.symm.trans (hls.trans hls₂)) (hsort.symm.trans (hκ.trans hκ'))
          hdir a₁ a₂ hctx ha' hS'

/-- The positions of destructors are those of destructors equal to them up to the values of their
levels, at substitutions equal to theirs up to the values of their levels. -/
theorem NestDesPos.levelEquiv (hd : sig.Distinct) :
    {α : Type} → {E E' : α → Term 0 [] → Term 0 [] → Prop} →
      (∀ a A₁ A₂ A₁' A₂', E a A₁ A₂ → Term.LevelEquiv A₁ A₁' → Term.LevelEquiv A₂ A₂' →
        E' a A₁' A₂') →
      {use : NestUse} → {κ κ' : Universe 0} → Universe.LevelEquiv κ κ' →
      {m₁ m₂ : Name → Option α} → {Γ : Scope} → {ν₁ ν₂ : Nesting α Γ} →
      {ns : List Name} → {ds ds' : Destructors 0 Γ ns} → {θ₁ θ₂ θ₁' θ₂' : Subst 0 [] Γ} →
      NestDesPos sig ι E use κ m₁ m₂ @ν₁ @ν₂ ds @θ₁ @θ₂ →
      Destructors.LevelEquiv ds ds' → Subst.LevelEquiv θ₁ θ₁' → Subst.LevelEquiv θ₂ θ₂' →
      NestDesPos sig ι E' use κ' m₁ m₂ @ν₁ @ν₂ ds' @θ₁' @θ₂'
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, .nil, .nil, _, _ => .nil
  | _, _, _, hE, _, _, _, hκ', _, _, _, _, _, _, _, _, _, _, _, _,
      .cons hν₁ hν₂ hΘ' hκ hB' hG, .cons _ _ _ _ _ hΘ hκs hB hl hds, h₁, h₂ =>
    have ha := fun {τ₁ τ₂ : Subst 0 [] _} (hτ : EqSubst sig ι _ τ₁ τ₂) =>
      EqSubst.levelEquiv (Context.LevelEquiv.append .empty (hΘ.subst h₁).symm) hτ
    .cons ((hB.nest _).symm.trans hν₁) ((hB.nest _).symm.trans hν₂)
      (hΘ'.levelEquiv (.of_level .type hκ'.2) (hΘ.subst h₁) (hΘ.subst h₂) hκs)
      ((Universe.LevelEquiv.of_level _ hl).bounded hκ' hκ)
      (fun τ₁ τ₂ hτ => (hB' τ₁ τ₂ (ha hτ)).levelEquiv
        (hB.subst (Subst.LevelEquiv.append h₁ (Subst.LevelEquiv.refl _)))
        (hB.subst (Subst.LevelEquiv.append h₂ (Subst.LevelEquiv.refl _))) (.sort _ hl))
      fun f₁ f₂ hf => NestDesPos.levelEquiv hd hE hκ' (hG f₁ f₂ fun τ₁ τ₂ hτ =>
          (hf τ₁ τ₂ (EqSubst.levelEquiv
            (Context.LevelEquiv.append .empty (hΘ.subst h₁)) hτ)).levelEquiv
          (Term.LevelEquiv.refl _) (Term.LevelEquiv.refl _)
          (hB.subst (Subst.LevelEquiv.append h₁ (Subst.LevelEquiv.refl _))).symm) hds
        (h₁.snoc (Term.LevelEquiv.refl f₁)) (h₂.snoc (Term.LevelEquiv.refl f₂))
  | _, _, _, hE, _, _, _, hκ', _, _, _, _, _, _, _, _, _, _, _, _,
      .nested hν₁ hν₂ hΘ' hκ hB' hG, .cons _ _ _ _ _ hΘ hκs hB hl hds, h₁, h₂ =>
    have ha := fun {τ₁ τ₂ : Subst 0 [] _} (hτ : EqSubst sig ι _ τ₁ τ₂) =>
      EqSubst.levelEquiv (Context.LevelEquiv.append .empty (hΘ.subst h₁).symm) hτ
    .nested (fun h => hν₁ ((hB.nest _).trans h)) (fun h => hν₂ ((hB.nest _).trans h))
      (hΘ'.levelEquiv (.of_level .type hκ'.2) (hΘ.subst h₁) (hΘ.subst h₂) hκs)
      ((Universe.LevelEquiv.of_level _ hl).bounded hκ' hκ)

      (fun τ₁ τ₂ hτ => (hB.nest _) ▸ (hB.nest _) ▸ NestPos.levelEquiv hd hE
        (Universe.LevelEquiv.of_level _ hl) (hB' τ₁ τ₂ (ha hτ))
        (hB.subst (Subst.LevelEquiv.append h₁ (Subst.LevelEquiv.refl _)))
        (hB.subst (Subst.LevelEquiv.append h₂ (Subst.LevelEquiv.refl _))))
      fun f₁ f₂ => NestDesPos.levelEquiv hd hE hκ' (hG f₁ f₂) hds
        (h₁.snoc (Term.LevelEquiv.refl f₁)) (h₂.snoc (Term.LevelEquiv.refl f₂))

/-- The positions of fields are those of fields equal to them up to the values of their levels, at
substitutions equal to theirs up to the values of their levels. -/
theorem NestTelPos.levelEquiv (hd : sig.Distinct) :
    {α : Type} → {E E' : α → Term 0 [] → Term 0 [] → Prop} →
      (∀ a A₁ A₂ A₁' A₂', E a A₁ A₂ → Term.LevelEquiv A₁ A₁' → Term.LevelEquiv A₂ A₂' →
        E' a A₁' A₂') →
      {use : NestUse} → {κ κ' : Universe 0} → Universe.LevelEquiv κ κ' →
      {m₁ m₂ : Name → Option α} → {Γ : Scope} → {ν₁ ν₂ : Nesting α Γ} → {ps : List Parameter} →
      {Θ Θ' : Telescope 0 Γ ps} → {κs : List (Universe 0)} → {θ₁ θ₂ θ₁' θ₂' : Subst 0 [] Γ} →
      NestTelPos sig ι E use κ m₁ m₂ @ν₁ @ν₂ Θ κs @θ₁ @θ₂ → Telescope.LevelEquiv Θ Θ' →
      Subst.LevelEquiv θ₁ θ₁' → Subst.LevelEquiv θ₂ θ₂' →
      NestTelPos sig ι E' use κ' m₁ m₂ @ν₁ @ν₂ Θ' κs @θ₁' @θ₂'
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, .nil, .nil, _, _ => .nil
  | _, _, _, hE, _, _, _, hκ', _, _, _, _, _, _, _, _, _, _, _, _, _, .cons hν₁ hν₂ hκ hA' hu
      hΘ, .cons _ _ hA hΘ', h₁, h₂ =>
    .cons ((hA.nest _).symm.trans hν₁) ((hA.nest _).symm.trans hν₂)
      ((Universe.LevelEquiv.refl _).bounded hκ' hκ)
      (hA'.levelEquiv (hA.subst h₁) (hA.subst h₂) (.refl _)) hu fun a₁ a₂ ha =>
      NestTelPos.levelEquiv hd hE hκ'
        (hΘ a₁ a₂ (ha.levelEquiv (Term.LevelEquiv.refl _) (Term.LevelEquiv.refl _)
          (hA.subst h₁).symm)) hΘ'
        (h₁.snoc (Term.LevelEquiv.refl a₁)) (h₂.snoc (Term.LevelEquiv.refl a₂))
  | _, _, _, hE, _, _, _, hκ', _, _, _, _, _, _, _, _, _, _, _, _, _, .nested hν₁ hν₂ hκ hA' hu
      hΘ, .cons _ _ hA hΘ', h₁, h₂ =>
    .nested (fun h => hν₁ ((hA.nest _).trans h)) (fun h => hν₂ ((hA.nest _).trans h))
      ((Universe.LevelEquiv.refl _).bounded hκ' hκ)
      ((hA.nest _) ▸ (hA.nest _) ▸
        NestPos.levelEquiv hd hE (.refl _) hA' (hA.subst h₁) (hA.subst h₂)) hu
      fun a₁ a₂ => NestTelPos.levelEquiv hd hE hκ' (hΘ a₁ a₂) hΘ'
        (h₁.snoc (Term.LevelEquiv.refl a₁)) (h₂.snoc (Term.LevelEquiv.refl a₂))

end

/-! ## Sorts

Two types that hold related types at their positions at a sort are types of exactly this sort, or
compute to types of it when their nestings have no position. -/

/-- Two types that `held` relates at a sort compute only to types of exactly this sort. -/
theorem NestPos.computes_isTypeOfSort (hd : sig.Distinct) {α : Type}
    {E : α → Term 0 [] → Term 0 [] → Prop} {use : NestUse} {κ : Universe 0} {τ₁ τ₂ : Nest α}
    {A₁ A₂ : Term 0 []} (h : NestPos sig ι E use κ τ₁ τ₂ A₁ A₂) :
    (∀ v, Computesι sig ι A₁ v → v.IsTypeOfSort sig κ.quality κ.level.closedValue) ∧
      ∀ v, Computesι sig ι A₂ v → v.IsTypeOfSort sig κ.quality κ.level.closedValue := by
  have of_type : ∀ {A : Term 0 []}, A.IsTypeOfSort sig κ.quality κ.level.closedValue →
      ∀ v, Computesι sig ι A v → v.IsTypeOfSort sig κ.quality κ.level.closedValue :=
    fun h v hv => Computesι.det hd h.computes hv ▸ h
  have of_inst : ∀ {decl : TypeDeclaration} {D : Name} {qs : List Quality}
      {ls ls' : List (Level 0)} {ps : List Grade} {as : InstanceArgs 0 [] decl.scope}
      (_ : .typeDeclaration decl ∈ sig) (_ : D ∈ decl.names) (hI : decl.AsMany qs ls ps)
      (_ : Level.ListEquiv ls ls') (_ : Universe.LevelEquiv hI.sort κ),
      (Term.inst D qs ls' ps as).IsTypeOfSort sig κ.quality κ.level.closedValue :=
    fun {_ D qs _ ls' ps as} h hD hI hls hκ => by
      have hI' := hI.levelEquiv hls
      have e := Universe.LevelEquiv.trans (hI'.sort_levelEquiv hI rfl hls.symm) hκ
      exact e.1 ▸ Level.equal_closed_iff.1 e.2 ▸
        Term.IsTypeOfSort.inst (v := .inst D qs ls' ps as) h hD hI' rfl
  cases h with
  | plain h =>
    obtain ⟨_, h₁, k₁⟩ := h.isTypeOfSort_exact
    obtain ⟨_, h₂, k₂⟩ := h.symm.isTypeOfSort_exact
    exact ⟨fun _ hv => Computesι.det hd h₁ hv ▸ k₁, fun _ hv => Computesι.det hd h₂ hv ▸ k₂⟩
  | direct _ h₁ h₂ => exact ⟨of_type h₁, of_type h₂⟩
  | codata h hI _ hls hκ =>
    exact ⟨of_type (of_inst h.1 h.hasDeclaredType.mem_names hI (.refl _) hκ),
      of_type (of_inst h.1 h.hasDeclaredType.mem_names hI hls hκ)⟩
  | data h hI _ hls hκ =>
    exact ⟨of_type (of_inst h.1 h.hasDeclaredType.mem_names hI (.refl _) hκ),
      of_type (of_inst h.1 h.hasDeclaredType.mem_names hI hls hκ)⟩

/-- Two types that `held` relates at a universe compute only to types of universes. -/
theorem NestPos.computesToType (hd : sig.Distinct) {α : Type}
    {E : α → Term 0 [] → Term 0 [] → Prop} {use : NestUse} {κ : Universe 0} {τ₁ τ₂ : Nest α}
    {A₁ A₂ : Term 0 []} (h : NestPos sig ι E use κ τ₁ τ₂ A₁ A₂) (hκ : κ.quality = .type) :
    A₁.ComputesToType sig ι ∧ A₂.ComputesToType sig ι :=
  have ⟨h₁, h₂⟩ := h.computes_isTypeOfSort hd
  ⟨fun v hv => ⟨_, hκ ▸ h₁ v hv⟩, fun v hv => ⟨_, hκ ▸ h₂ v hv⟩⟩

/-- Two types that `held` relates at a sort at nestings with a position are types of exactly this
sort. -/
theorem NestPos.isTypeOfSort (hd : sig.Distinct) {α : Type}
    {E : α → Term 0 [] → Term 0 [] → Prop} {use : NestUse} {κ : Universe 0} {τ₁ τ₂ : Nest α}
    {A₁ A₂ : Term 0 []} (h : NestPos sig ι E use κ τ₁ τ₂ A₁ A₂) (hτ : τ₁ ≠ .plain) :
    A₁.IsTypeOfSort sig κ.quality κ.level.closedValue ∧
      A₂.IsTypeOfSort sig κ.quality κ.level.closedValue := by
  have hs := h.computes_isTypeOfSort hd
  cases h with
  | plain => exact absurd rfl hτ
  | direct _ h₁ h₂ => exact ⟨h₁, h₂⟩
  | codata | data =>
    exact ⟨hs.1 _ (Whnf.inst _ _ _ _ _).computes, hs.2 _ (Whnf.inst _ _ _ _ _).computes⟩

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

mutual

/-- Two types whose nestings have the same positions as two others, at objects that `r` gives, hold
at their positions the types that the relation of the others implies. -/
theorem NestPos.transport :
    {α β : Type} → {r : α → β → Prop} → (∀ a b b', r a b → r a b' → b = b') →
      {E : α → Term 0 [] → Term 0 [] → Prop} → {E' : β → Term 0 [] → Term 0 [] → Prop} →
      (∀ a b A₁ A₂, r a b → E a A₁ A₂ → E' b A₁ A₂) →
      {use : NestUse} → {κ : Universe 0} → {τ₁ τ₂ : Nest α} → {τ₁' τ₂' : Nest β} →
      {A₁ A₂ : Term 0 []} →
      Nest.Rel r τ₁ τ₁' → Nest.Rel r τ₂ τ₂' →
      NestPos sig ι E use κ τ₁ τ₂ A₁ A₂ → NestPos sig ι E' use κ τ₁' τ₂' A₁ A₂
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, .plain, .plain, .plain h => .plain h
  | _, _, _, hr, _, _, hE, _, _, _, _, _, _, _, _, .direct h₁, .direct h₂, .direct h hA₁ hA₂ =>
    hr _ _ _ h₁ h₂ ▸ .direct (hE _ _ _ _ h₁ h) hA₁ hA₂
  | _, _, _, hr, _, _, hE, _, _, _, _, _, _, _, _, .inst h₁, .inst h₂,
      .codata h hI hadm hls hκ hrec hlift hpre P hF hP hu hS =>
    .codata h hI hadm hls hκ hrec hlift hpre P hF hP hu fun T' hT' ls₁' ls₂' hI' as₁' as₂' hp =>
      NestDesPos.transport (liftRel_eq_unique hr) (elim_of_liftRel hE)
        (Nest.marks_rel₃ _ fun _ => .inr rfl) (Nest.marks_rel₃ _ fun _ => .inr rfl)
        (innerNesting_rel h₁) (innerNesting_rel h₂) (hS T' hT' ls₁' ls₂' hI' as₁' as₂' hp)
  | _, _, _, hr, _, _, hE, _, _, _, _, _, _, _, _, .inst h₁, .inst h₂,
      .data h hI hadm hls hκ hdir a₁ a₂ hctx ha hS =>
    .data h hI hadm hls hκ hdir a₁ a₂ hctx ha fun T' hT' c hc bs₁ bs₂ hbs =>
      NestTelPos.transport (liftRel_eq_unique hr) (elim_of_liftRel hE)
        (Nest.marks_rel₃ _ fun _ => .inr rfl) (Nest.marks_rel₃ _ fun _ => .inr rfl)
        (innerNesting_rel h₁) (innerNesting_rel h₂) (hS T' hT' c hc bs₁ bs₂ hbs)

theorem NestDesPos.transport :
    {α β : Type} → {r : α → β → Prop} → (∀ a b b', r a b → r a b' → b = b') →
      {E : α → Term 0 [] → Term 0 [] → Prop} → {E' : β → Term 0 [] → Term 0 [] → Prop} →
      (∀ a b A₁ A₂, r a b → E a A₁ A₂ → E' b A₁ A₂) →
      {use : NestUse} → {κ : Universe 0} → {m₁ m₂ : Name → Option α} → {m₁' m₂' : Name → Option β} →
      Nest.MarksRel₃ (fun a b _ => r a b) m₁ m₁' m₁' →
      Nest.MarksRel₃ (fun a b _ => r a b) m₂ m₂' m₂' →
      {Γ : Scope} → {ν₁ ν₂ : Nesting α Γ} → {ν₁' ν₂' : Nesting β Γ} →
      Nesting.Rel r @ν₁ @ν₁' → Nesting.Rel r @ν₂ @ν₂' →
      {ns : List Name} → {ds : Destructors 0 Γ ns} → {θ₁ θ₂ : Subst 0 [] Γ} →
      NestDesPos sig ι E use κ m₁ m₂ @ν₁ @ν₂ ds @θ₁ @θ₂ →
      NestDesPos sig ι E' use κ m₁' m₂' @ν₁' @ν₂' ds @θ₁ @θ₂
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, .nil => .nil
  | _, _, _, hr, _, _, hE, _, _, _, _, _, _, hm₁, hm₂, _, _, _, _, _, h₁, h₂, _, _, _, _,
      .cons (B := B) hν₁ hν₂ hΘ hκ hB hG =>
    .cons ((Term.nest_marks_rel₃ hm₁ (Nesting.liftN_rel₃ _ h₁) B).eq_plain.1.2 hν₁)
      ((Term.nest_marks_rel₃ hm₂ (Nesting.liftN_rel₃ _ h₂) B).eq_plain.1.2 hν₂) hΘ hκ hB
      fun f₁ f₂ hf => NestDesPos.transport hr hE hm₁ hm₂ (Nesting.lift_rel₃ h₁)
        (Nesting.lift_rel₃ h₂) (hG f₁ f₂ hf)
  | _, _, _, hr, _, _, hE, _, _, _, _, _, _, hm₁, hm₂, _, _, _, _, _, h₁, h₂, _, _, _, _,
      .nested (B := B) hν₁ hν₂ hΘ hκ hB hG =>
    .nested (fun h => hν₁ ((Term.nest_marks_rel₃ hm₁ (Nesting.liftN_rel₃ _ h₁) B).eq_plain.1.1 h))
      (fun h => hν₂ ((Term.nest_marks_rel₃ hm₂ (Nesting.liftN_rel₃ _ h₂) B).eq_plain.1.1 h))
      hΘ hκ (fun τ₁ τ₂ hτ => NestPos.transport hr hE
        (Term.nest_marks_rel₃ hm₁ (Nesting.liftN_rel₃ _ h₁) B)
        (Term.nest_marks_rel₃ hm₂ (Nesting.liftN_rel₃ _ h₂) B) (hB τ₁ τ₂ hτ))
      fun f₁ f₂ => NestDesPos.transport hr hE hm₁ hm₂ (Nesting.lift_rel₃ h₁)
        (Nesting.lift_rel₃ h₂) (hG f₁ f₂)

theorem NestTelPos.transport :
    {α β : Type} → {r : α → β → Prop} → (∀ a b b', r a b → r a b' → b = b') →
      {E : α → Term 0 [] → Term 0 [] → Prop} → {E' : β → Term 0 [] → Term 0 [] → Prop} →
      (∀ a b A₁ A₂, r a b → E a A₁ A₂ → E' b A₁ A₂) →
      {use : NestUse} → {κ : Universe 0} → {m₁ m₂ : Name → Option α} → {m₁' m₂' : Name → Option β} →
      Nest.MarksRel₃ (fun a b _ => r a b) m₁ m₁' m₁' →
      Nest.MarksRel₃ (fun a b _ => r a b) m₂ m₂' m₂' →
      {Γ : Scope} → {ν₁ ν₂ : Nesting α Γ} → {ν₁' ν₂' : Nesting β Γ} →
      Nesting.Rel r @ν₁ @ν₁' → Nesting.Rel r @ν₂ @ν₂' →
      {ps : List Parameter} → {Θ : Telescope 0 Γ ps} → {κs : List (Universe 0)} →
      {θ₁ θ₂ : Subst 0 [] Γ} → NestTelPos sig ι E use κ m₁ m₂ @ν₁ @ν₂ Θ κs @θ₁ @θ₂ →
      NestTelPos sig ι E' use κ m₁' m₂' @ν₁' @ν₂' Θ κs @θ₁ @θ₂
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, .nil => .nil
  | _, _, _, hr, _, _, hE, _, _, _, _, _, _, hm₁, hm₂, _, _, _, _, _, h₁, h₂, _, _, _, _, _,
      .cons (A := A) hν₁ hν₂ hκ hA hu hΘ =>
    .cons ((Term.nest_marks_rel₃ hm₁ h₁ A).eq_plain.1.2 hν₁)
      ((Term.nest_marks_rel₃ hm₂ h₂ A).eq_plain.1.2 hν₂) hκ hA hu
      fun a₁ a₂ ha => NestTelPos.transport hr hE hm₁ hm₂ (Nesting.lift_rel₃ h₁)
        (Nesting.lift_rel₃ h₂) (hΘ a₁ a₂ ha)
  | _, _, _, hr, _, _, hE, _, _, _, _, _, _, hm₁, hm₂, _, _, _, _, _, h₁, h₂, _, _, _, _, _,
      .nested (A := A) hν₁ hν₂ hκ hA hu hΘ =>
    .nested (fun h => hν₁ ((Term.nest_marks_rel₃ hm₁ h₁ A).eq_plain.1.1 h))
      (fun h => hν₂ ((Term.nest_marks_rel₃ hm₂ h₂ A).eq_plain.1.1 h)) hκ
      (NestPos.transport hr hE (Term.nest_marks_rel₃ hm₁ h₁ A)
        (Term.nest_marks_rel₃ hm₂ h₂ A) hA) hu
      fun a₁ a₂ => NestTelPos.transport hr hE hm₁ hm₂ (Nesting.lift_rel₃ h₁)
        (Nesting.lift_rel₃ h₂) (hΘ a₁ a₂)

end

section

variable {α : Type} {E E' : α → Term 0 [] → Term 0 [] → Prop} {use : NestUse}
  {κ : Universe 0} {τ₁ τ₂ : Nest α} {A₁ A₂ : Term 0 []}

/-- Two types hold related types at their positions for a relation that relates more of them. -/
theorem NestPos.mono (hE : ∀ a B₁ B₂, E' a B₁ B₂ → E a B₁ B₂) :
    NestPos sig ι E' use κ τ₁ τ₂ A₁ A₂ → NestPos sig ι E use κ τ₁ τ₂ A₁ A₂ :=
  NestPos.transport (r := Eq) (fun _ _ _ h h' => h.symm.trans h') (fun _ _ _ _ e => e ▸ hE _ _ _)
    (Nest.rel₃_refl (r := fun a b _ => a = b) (fun _ => rfl) _)
    (Nest.rel₃_refl (r := fun a b _ => a = b) (fun _ => rfl) _)

/-- The objects at the positions of two types satisfy what those of their nestings satisfy. -/
theorem NestPos.restrict {p : α → Prop} (h₁ : Nest.All p τ₁) (h₂ : Nest.All p τ₂) :
    NestPos sig ι E use κ τ₁ τ₂ A₁ A₂ →
      NestPos sig ι (fun a B₁ B₂ => p a ∧ E a B₁ B₂) use κ τ₁ τ₂ A₁ A₂ :=
  NestPos.transport (r := fun a b => a = b ∧ p a) (fun _ _ _ h h' => h.1.symm.trans h'.1)
    (fun _ _ _ _ ⟨e, hp⟩ h => e ▸ ⟨hp, h⟩) (h₁.rel₃ fun _ h => ⟨rfl, h⟩)
    (h₂.rel₃ fun _ h => ⟨rfl, h⟩)

variable {β : Type} {f : α → β} {F : β → Term 0 [] → Term 0 [] → Prop}

/-- The types at the positions that an injective `f` reads are those at the positions that it
gives. -/
theorem NestPos.of_map (hf : ∀ a b, f a = f b → a = b) :
    NestPos sig ι F use κ (τ₁.map f) (τ₂.map f) A₁ A₂ →
      NestPos sig ι (fun a => F (f a)) use κ τ₁ τ₂ A₁ A₂ :=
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
  {κ : Universe 0}

/-- The results of the first destructor hold related types at their positions, at equal
arguments. -/
theorem NestDesPos.head {m₁ m₂ : Name → Option α} {Γ : Scope} {ν₁ ν₂ : Nesting α Γ} {d : Name}
    {ns : List Name} {ps : List Parameter} {p q ς : Grade} {Θ : Telescope 0 Γ ps}
    {κs : List (Universe 0)}
    {B : Term 0 (Γ.extend ps.length)} {ψ : ResultOwnership Grade ps.length} {κ₁ : Universe 0}
    {ds : Destructors 0 (.secondOrder ps ψ :: Γ) ns} {θ₁ θ₂ : Subst 0 [] Γ}
    (h : NestDesPos sig ι E use κ m₁ m₂ @ν₁ @ν₂ (.cons (d := d) p q ς Θ κs B κ₁ ψ ds) @θ₁ @θ₂)
    {τ₁ τ₂ : Subst 0 [] (Scope.extend [] ps.length)}
    (hτ : EqSubst sig ι (Context.empty.append (Θ.subst θ₁)) τ₁ τ₂) :
    NestPos sig ι E use κ₁ (B.nest m₁ (Nesting.liftN ps.length @ν₁))
      (B.nest m₂ (Nesting.liftN ps.length @ν₂)) (B.subst (Subst.append θ₁ τ₁))
      (B.subst (Subst.append θ₂ τ₂)) := by
  cases h with
  | cons hν₁ hν₂ _ _ hB _ =>
    rw [hν₁, hν₂]
    exact .plain (hB _ _ hτ)
  | nested _ _ _ _ hB _ => exact hB _ _ hτ

/-- The destructors after the first one hold related types at their positions, at abstractions for
it that are equal when its result has no position. -/
theorem NestDesPos.tail {m₁ m₂ : Name → Option α} {Γ : Scope} {ν₁ ν₂ : Nesting α Γ} {d : Name}
    {ns : List Name} {ps : List Parameter} {p q ς : Grade} {Θ : Telescope 0 Γ ps}
    {κs : List (Universe 0)}
    {B : Term 0 (Γ.extend ps.length)} {ψ : ResultOwnership Grade ps.length} {κ₁ : Universe 0}
    {ds : Destructors 0 (.secondOrder ps ψ :: Γ) ns} {θ₁ θ₂ : Subst 0 [] Γ}
    (h : NestDesPos sig ι E use κ m₁ m₂ @ν₁ @ν₂ (.cons (d := d) p q ς Θ κs B κ₁ ψ ds) @θ₁ @θ₂)
    (f₁ f₂ : Term 0 (Scope.extend [] ps.length))
    (hf : B.nest m₁ (Nesting.liftN ps.length @ν₁) = .plain → ∀ ts us : Args 0 [] ps,
      EqSubst sig ι (Context.empty.append (Θ.subst θ₁)) ts.toSubst us.toSubst →
      ValidEqTerm₀ sig ι (f₁.subst ts.toSubst) (f₂.subst us.toSubst)
        (B.subst (Subst.append θ₁ ts.toSubst))) :
    NestDesPos sig ι E use κ m₁ m₂ (Nesting.lift (e := .secondOrder ps ψ) @ν₁)
      (Nesting.lift (e := .secondOrder ps ψ) @ν₂) ds (Subst.snoc (e := .secondOrder ps ψ) θ₁ f₁)
      (Subst.snoc (e := .secondOrder ps ψ) θ₂ f₂) := by
  cases h with
  | cons hν₁ _ _ _ _ hG =>
    refine hG _ _ fun τ₁ τ₂ hτ => ?_
    obtain ⟨ts, rfl⟩ := Subst.exists_args ps @τ₁
    obtain ⟨us, rfl⟩ := Subst.exists_args ps @τ₂
    exact hf hν₁ ts us hτ
  | nested _ _ _ _ _ hG => exact hG _ _

variable {P : Name → Term 0 [] → Term 0 [] → Prop} {names : List Name}

/-- Two types that hold no type of a block hold related types at the positions of the nestings of
their variables. -/
theorem NestPos.of_blockNest_plain {k : Nat} {Γ : Scope} {ν₁ ν₂ : Nesting α Γ} {A : Term k Γ}
    {A₁ A₂ : Term 0 []} (hA : A.blockNest names = .plain)
    (h : NestPos sig ι (Sum.elim E P) use κ (A.nest (Nest.marks names .inr) (Nesting.map .inl @ν₁))
      (A.nest (Nest.marks names .inr) (Nesting.map .inl @ν₂)) A₁ A₂) :
    NestPos sig ι E use κ (A.nest (fun _ => none) @ν₁) (A.nest (fun _ => none) @ν₂) A₁ A₂ := by
  have e : ∀ ν : Nesting α Γ, A.nest (Nest.marks names (Sum.inr (α := α)))
      (Nesting.map Sum.inl @ν) = (A.nest (fun _ => none) @ν).map Sum.inl := fun ν =>
    (Term.nest_marks_of_blockNest names _ (fun _ _ => rfl) _ A hA).trans
      (Term.nest_map Sum.inl (fun _ => none) (fun _ _ => rfl) A).symm
  rw [e, e] at h
  exact NestPos.of_map (F := Sum.elim E P) (fun _ _ => Sum.inl.inj) h

/-- Two instances of a type of a block are related by the relation of the block. -/
theorem NestPos.of_blockNest_direct {k : Nat} {Γ : Scope} {μ₁ μ₂ : Nesting (α ⊕ Name) Γ}
    {A : Term k Γ} {D : Name} {A₁ A₂ : Term 0 []} (hA : A.blockNest names = .direct D)
    (h : NestPos sig ι (Sum.elim E P) use κ (A.nest (Nest.marks names .inr) @μ₁)
      (A.nest (Nest.marks names .inr) @μ₂) A₁ A₂) : P D A₁ A₂ := by
  rw [(Term.nest_marks_of_blockNest_direct names _ _ hA).1,
    (Term.nest_marks_of_blockNest_direct names _ _ hA).1] at h
  cases h with
  | direct h _ _ => exact h

/-- The nesting of a type at the marks of a block and at nestings of the variables has no position
only when the type holds no type of the block and has none at these nestings. -/
theorem Term.nest_inner_eq_plain {k : Nat} {Γ : Scope} {ν : Nesting α Γ} {A : Term k Γ}
    (h : A.nest (Nest.marks names (Sum.inr (α := α))) (Nesting.map Sum.inl @ν) = .plain) :
    A.blockNest names = .plain ∧ A.nest (fun _ => none) @ν = .plain :=
  ⟨Term.blockNest_eq_plain_of_marks h, Nest.isPlain_iff.1 (Term.nest_marks_isPlain_mono
    (fun _ _ => rfl) (fun _ _ hx =>
      Nest.isPlain_iff.2 (Nest.map_eq_plain.1 (Nest.isPlain_iff.1 hx))) A (Nest.isPlain_iff.2 h))⟩

/-- The destructors of a block after the first one hold related types at their positions, as
`NestDesPos.tail` gives them. -/
theorem NestDesPos.tail_inner {Γ : Scope} {ν₁ ν₂ : Nesting α Γ} {d : Name}
    {ns : List Name} {ps : List Parameter} {p q ς : Grade} {Θ : Telescope 0 Γ ps}
    {κs : List (Universe 0)}
    {B : Term 0 (Γ.extend ps.length)} {ψ : ResultOwnership Grade ps.length} {κ₁ : Universe 0}
    {ds : Destructors 0 (.secondOrder ps ψ :: Γ) ns} {θ₁ θ₂ : Subst 0 [] Γ}
    (h : NestDesPos sig ι (Sum.elim E P) use κ (Nest.marks names .inr) (Nest.marks names .inr)
      (Nesting.map .inl @ν₁) (Nesting.map .inl @ν₂) (.cons (d := d) p q ς Θ κs B κ₁ ψ ds) @θ₁ @θ₂)
    (f₁ f₂ : Term 0 (Scope.extend [] ps.length))
    (hf : B.blockNest names = .plain →
      B.nest (fun _ => none) (Nesting.liftN ps.length @ν₁) = .plain → ∀ ts us : Args 0 [] ps,
      EqSubst sig ι (Context.empty.append (Θ.subst θ₁)) ts.toSubst us.toSubst →
      ValidEqTerm₀ sig ι (f₁.subst ts.toSubst) (f₂.subst us.toSubst)
        (B.subst (Subst.append θ₁ ts.toSubst))) :
    NestDesPos sig ι (Sum.elim E P) use κ (Nest.marks names .inr) (Nest.marks names .inr)
      (Nesting.map .inl (Nesting.lift (e := .secondOrder ps ψ) @ν₁))
      (Nesting.map .inl (Nesting.lift (e := .secondOrder ps ψ) @ν₂)) ds
      (Subst.snoc (e := .secondOrder ps ψ) θ₁ f₁) (Subst.snoc (e := .secondOrder ps ψ) θ₂ f₂) := by
  rw [Nesting.map_lift, Nesting.map_lift]
  refine h.tail _ _ fun hB => ?_
  rw [← Nesting.map_liftN] at hB
  exact hf (Term.nest_inner_eq_plain hB).1 (Term.nest_inner_eq_plain hB).2

end

/-! ## The Uses

The use `below` asks the plainness of a codata type at the head, which the use `field` does not, so
that the types read at the use `below` are read at the use `field`. -/

/-- Two types that hold related types at their positions at the use `below` hold them at the use
`field`. -/
theorem NestPos.ofBelow {α : Type} {E : α → Term 0 [] → Term 0 [] → Prop} {κ : Universe 0}
    {τ₁ τ₂ : Nest α} {A₁ A₂ : Term 0 []} :
    NestPos sig ι E .below κ τ₁ τ₂ A₁ A₂ → NestPos sig ι E .field κ τ₁ τ₂ A₁ A₂
  | .plain h => .plain h
  | .direct h h₁ h₂ => .direct h h₁ h₂
  | .codata h hI hadm hls hκ _ hlift hpre P hF hP hu hS =>
    .codata h hI hadm hls hκ nofun (fun _ => hlift nofun) hpre P hF hP hu hS
  | .data h hI hadm hls hκ hdir a₁ a₂ hctx ha hS =>
    .data h hI hadm hls hκ hdir a₁ a₂ hctx ha hS

end

end Sic.Core
