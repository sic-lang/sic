module

public import Sic.Core.Soundness.Nesting.Positions.Induction

/-!
# Types That Are Related at the Same Arguments

This module defines when two types hold related types at the positions of a nesting, as the
  induction
on the positions of the nested types reads them, for types that are related at the same arguments
alone: the type of the results of a corecursor of a lifting is one, since its arguments hold the
terms observed.

ADE have no declared types, and no nesting.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {sig : Signature} {ι : Interpretation}

/-- The types `A₁` and `A₂` hold, at the positions of the nesting `ν`, types that `E` relates, where
the results of the destructors of a codata type are read at any two observations and at two equal
arguments, or, with the boolean `e`, at the same arguments when the result has a position.
It is the least relation with the cases of `PosInduction` that read no field of a constructor. -/
inductive SamePositions (sig : Signature) (ι : Interpretation) (e : Bool) :
    {α : Type} → (α → Term 0 [] → Term 0 [] → Prop) → Nest α → Term 0 [] → Term 0 [] → Prop where
  /-- No position. -/
  | plain {α : Type} {E : α → Term 0 [] → Term 0 [] → Prop} {A₁ A₂ : Term 0 []} :
      SamePositions sig ι e E .plain A₁ A₂
  /-- A position. -/
  | direct {α : Type} {E : α → Term 0 [] → Term 0 [] → Prop} {a : α} {A₁ A₂ : Term 0 []}
      (h : E a A₁ A₂) : SamePositions sig ι e E (.direct a) A₁ A₂
  /-- An admissible instance of a codata type, with a family of the instances of its block whose
  destructors hold related types at their positions. -/
  | codata {α : Type} {E : α → Term 0 [] → Term 0 [] → Prop} {decl : TypeDeclaration} {D : Name}
      {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls ls₂ : List (Level 0)} {ps : List Grade} {as as₂ : InstanceArgs 0 [] decl.scope}
      {νs : List (Nest α)} (h : sig.HasCodataType D decl T) (hI : decl.AsMany qs ls ps)
      (hadm : decl.constraint hI.inst) (hls : Level.ListEquiv ls ls₂)
      (P : Name → Term 0 [] → Term 0 [] → Prop)
      (hP : P D (.inst D qs ls ps as) (.inst D qs ls₂ ps as₂))
      (hl : ∀ y B₁ B₂ B₁' B₂', P y B₁ B₂ → Term.LevelEquiv B₁ B₁' → Term.LevelEquiv B₂ B₂' →
        P y B₁' B₂')
      (hu : ∀ y B₁ B₂, P y B₁ B₂ → decl.Reaches hI.inst D y ∧
        ∃ bs₁ bs₂ : Args 0 [] decl.varyingParams,
          Term.LevelEquiv B₁ (.inst y qs ls ps ((as.uniform decl.varying).withVarying bs₁)) ∧
          Term.LevelEquiv B₂ (.inst y qs ls₂ ps ((as₂.uniform decl.varying).withVarying bs₂)))
      (hS : ∀ T' ∈ decl.codataTypes, ∀ (l₁ l₂ : List (Level 0)) (hI₁ : decl.AsMany qs l₁ ps)
        (as₁ as₂ : InstanceArgs 0 [] decl.scope),
        P T'.name (.inst T'.name qs l₁ ps as₁) (.inst T'.name qs l₂ ps as₂) →
        ∀ (f₁ f₂ : Observations) (d : Name) (p q ς : Grade) (ps' : List Parameter) (Ξ : Scope)
          (Θ : Telescope 0 Ξ ps') (B : Term 0 (Ξ.extend ps'.length))
          (ψ : ResultOwnership Grade ps'.length)
          (hpos : ((T'.body hI.inst).substLevels hI₁.levelSubst).Pos d p q ς Ξ Θ B ψ)
          (ts us : Args 0 [] ps'),
        EqSubst sig ι (Context.empty.append (Θ.subst (hpos.obsSubst f₁ as₁.toSubst)))
          ts.toSubst us.toSubst →
        ∀ us' : Args 0 [] ps',
        ((e → B.nest (Nest.marks decl.names .inr)
          (Nesting.liftN ps'.length (hpos.nesting (innerNesting νs))) = .plain) → us' = us) →
        (e → B.nest (Nest.marks decl.names .inr)
          (Nesting.liftN ps'.length (hpos.nesting (innerNesting νs))) ≠ .plain → us' = ts) →
        SamePositions sig ι e (Sum.elim E P) (B.nest (Nest.marks decl.names .inr)
            (Nesting.liftN ps'.length (hpos.nesting (innerNesting νs))))
          (B.subst (Subst.append (hpos.obsSubst f₁ as₁.toSubst) ts.toSubst))
          (B.subst (Subst.append (hpos.obsSubst f₂ as₂.toSubst) us'.toSubst))) :
      SamePositions sig ι e E (.inst νs) (.inst D qs ls ps as) (.inst D qs ls₂ ps as₂)

/-- The induction on the positions of two types holds of the types of `SamePositions`. -/
theorem SamePositions.induction {e : Bool} {M : PosMotive} {MF : PosFieldsMotive}
    (hM : PosInduction sig ι e M MF) {α : Type} {E : α → Term 0 [] → Term 0 [] → Prop}
    {ν : Nest α} {A₁ A₂ : Term 0 []} (h : SamePositions sig ι e E ν A₁ A₂) : M E ν A₁ A₂ := by
  induction h with
  | plain => exact hM.plain
  | direct h => exact hM.direct h
  | codata h hI hadm hls P hP hl hu _ ih =>
    exact hM.codata h hI hadm hls P hP hl hu
      fun T' hT' l₁ l₂ hI₁ as₁ as₂ hp f₁ f₂ _ {_ _ _ _ _ _ _ _ _} hpos ts us hts us' h₁ h₂ =>
        ih T' hT' l₁ l₂ hI₁ as₁ as₂ hp f₁ f₂ _ _ _ _ _ _ _ _ _ hpos ts us hts us' h₁ h₂

theorem SamePositions.direct_iff {α : Type} {e : Bool} {E : α → Term 0 [] → Term 0 [] → Prop}
    {a : α} {A₁ A₂ : Term 0 []} : SamePositions sig ι e E (.direct a) A₁ A₂ ↔ E a A₁ A₂ :=
  ⟨fun h => by cases h; assumption, .direct⟩

end Sic.Core
