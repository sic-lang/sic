module

public import Sic.Core.Meaning
public import Sic.Core.Meaning.Levels
public import Sic.Core.Soundness.Nesting.Reading
import Sic.Core.Soundness.Levels

/-!
# Positions of the Nested Types

This module states that the relation between the instances of a block reads the nested types: two
closed types, each at its nesting, hold at their positions instances that the relation relates,
when the types given for the variables with a position are related instances.
The types keep this property when their levels change for equal ones, when the relation does.
The graph of the nestings reads each type alone, and this reading tells what it does not, of the
types of a nested field at two equal substitutions, which the meaning of the field of annex 21 of
RFC 36 asks.

ADE have no declared types, and no nesting.
-/

@[expose] public section

namespace Sic.Core

section

variable {sig : Signature} {ι : Interpretation}

/-- The reading of the positions of two nested types by the relation `E` between the instances of
a block, in any sort. -/
def posReading (sig : Signature) (ι : Interpretation) (E : IndexRel (Term 0 [])) :
    Reading sig ι Name Unit where
  rd := fun _ => NestPos sig ι E
  dr := fun _ _ _ ν₁ ν₂ ds θ₁ θ₂ => NestDesPos sig ι E @ν₁ @ν₂ ds @θ₁ @θ₂
  ok := fun _ _ => True
  plain := fun _ _ _ => .plain
  nil := .nil
  plain_head := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hν₁ hν₂ _ hΘ₁ _ _ _ hB₁ _ hds
    exact .cons hν₁ hν₂ fun f₁ f₂ hf => hds f₁ f₂ fun τ₁ τ₂ hτ => by
      have h := hf τ₁ τ₂ (hΘ₁ ▸ hτ)
      rwa [hB₁] at h
  nested_head := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hΘ₁ _ _ hrd _ hds
    exact .nested (fun τ₁ τ₂ hτ => hrd () trivial τ₁ τ₂ (hΘ₁ ▸ hτ)) hds
  inst := fun hT hqp hl _ _ _ =>
      ⟨(), trivial, fun h => .codata hT hqp hl (Level.ListEquiv.refl _) h⟩

/-! ## Levels

Two types hold related instances at their positions when they change up to the values of their
levels, as the relation between the instances does. -/

mutual

theorem NestPos.levelEquiv {E : IndexRel (Term 0 [])}
    (hE : ∀ D A₁ A₂ A₁' A₂', E D A₁ A₂ → Term.LevelEquiv A₁ A₁' → Term.LevelEquiv A₂ A₂' →
      E D A₁' A₂') :
    {τ₁ τ₂ : Nest Name} → {A₁ A₂ A₁' A₂' : Term 0 []} → NestPos sig ι E τ₁ τ₂ A₁ A₂ →
      Term.LevelEquiv A₁ A₁' → Term.LevelEquiv A₂ A₂' → NestPos sig ι E τ₁ τ₂ A₁' A₂'
  | _, _, _, _, _, _, .plain, _, _ => .plain
  | _, _, _, _, _, _, .direct h, h₁, h₂ => .direct (hE _ _ _ _ _ h h₁ h₂)
  | _, _, _, _, _, _, .codata (T := T) (ls₁ := ls₁) h hqp hl hls hS, h₁, h₂ => by
    cases h₁ with
    | inst _ _ _ hls₁ has₁ =>
      cases h₂ with
      | inst _ _ _ hls₂ has₂ =>
        rename_i ls₁' _ _ _
        have hl' : ls₁'.length = _ := hls₁.length_eq.symm.trans hl
        have hds : ((T.body hqp.inst).atLevels fun x => (ls₁.getFin hl x).closedValue) =
            (T.body hqp.inst).atLevels fun x => (ls₁'.getFin hl' x).closedValue := by
          rw [funext fun i => Level.equal_closed_iff.1 (hls₁.getFin hl hl' i)]
        exact .codata h hqp hl' (hls₁.symm.trans (hls.trans hls₂))
          (hds ▸ NestDesPos.levelEquiv hE hS has₁.toSubst has₂.toSubst)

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

end

theorem NestPos.readsNested (hS : TypingSound sig ι) (E : IndexRel (Term 0 []))
    {sigT : Signature} (hent : sig.ValidEntries ι sigT) :
    ReadsNested sig ι (fun (_ : Unit) => NestPos sig ι E) sigT :=
  ReadsInstances.readsNested hS hent ((posReading sig ι E).readsInstances hS sigT hent)

end

end Sic.Core
