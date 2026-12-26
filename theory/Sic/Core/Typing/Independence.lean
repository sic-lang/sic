module

public import Sic.Core.Typing
import Sic.Core.Substitution.Nesting

/-!
# Independence of the Positions of a Block

This module proves that the well-formed fields of a constructor and the well-formed destructors of a
type do not depend on those before them that have a position, since the formation of a block types
them without these.

ADE have no declared types.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

/-- The well-formed fields of a constructor, renamed by `β`, do not depend on the fields before them
that have a position, at nestings that are plain wherever those of the formation are, where `mark`
marks types of the block only. -/
theorem WfFields.independent_rename {sig : Signature} {decl : TypeDeclaration}
    {ι : Instance decl.sorts decl.grades} {α : Type} {mark : Name → Option α}
    (hm : ∀ D, Nest.marks decl.names id D = none → mark D = none) :
    {Δ : Scope} → {ps : List Parameter} → {ν : Nesting Nat Δ} →
      {as₀ : InstanceArgs decl.levels Δ decl.scope} → {ctx : Context decl.levels Δ} →
      {Θ : Telescope decl.levels Δ ps} → {κs : List (Universe decl.levels)} →
      {κ : Universe decl.levels} → WfFields sig decl ι @ν as₀ ctx Θ κs κ →
      ∀ (Ξ₀ : Scope) (Θ' : Telescope decl.levels Ξ₀ ps) (β : Ren Ξ₀ Δ), Θ' = Θ.rename β →
      ∀ (Λ : Nesting α Ξ₀),
      (∀ (e : Scope.Entry) (x : Var Δ e), (ν x).isPlain = true → (Λ (β x)).isPlain = true) →
      Θ'.Independent mark @Λ
  | _, _, _, _, _, _, _, _, .nil _ => fun _ _ _ e _ _ => by
    rw [Telescope.rename] at e
    subst e
    trivial
  | _, _, _, _, _, _, _, _, .cons (A := A) hn₀ _ _ hν hds _ => fun Ξ₀ Θ' β e Λ h => by
    rw [Telescope.rename] at e
    subst e
    refine ⟨fun hn => absurd ?_ hn, WfFields.independent_rename hm hds _ _ (Ren.lift β) rfl _ ?_⟩
    · rw [Term.nest_rename _ _ (ν := fun x => Λ (β x)) (fun _ _ => rfl),
        Term.nest_of_unmarked hm (fun _ _ => rfl) _ _ hn₀]
      exact Nest.isPlain_iff.1 (Term.nest_isPlain_mono h A (by rw [hν]; rfl))
    · intro e x hx
      cases x with
      | zero => rfl
      | succ x => exact h e x hx
  | _, _, _, _, _, _, _, _, .positioned (Θ := Θ₀) _ _ _ _ hds _
  | _, _, _, _, _, _, _, _, .recursive (Θ := Θ₀) _ _ hds _
  | _, _, _, _, _, _, _, _, .nested (Θ := Θ₀) _ _ _ _ _ _ hds _ => fun Ξ₀ Θ' β e Λ h => by
    rw [Telescope.rename,
      Telescope.rename_rename_of (α₁ := Ren.lift β) (α₂ := Ren.weaken)
        (α₃ := fun x => (β x).succ) (fun _ => rfl)] at e
    subst e
    exact ⟨fun _ => ⟨Θ₀.rename β, (Telescope.rename_rename_of (fun _ => rfl) Θ₀).symm⟩,
      WfFields.independent_rename hm hds _ _ (fun x => (β x).succ) rfl _ h⟩

/-- The well-formed destructors of a type, renamed by `β`, do not depend on the destructors before
them that have a position, at nestings that are plain wherever those of the formation are, where
`mark` marks types of the block only. -/
theorem WfDestructors.independent_rename {sig : Signature} {decl : TypeDeclaration}
    {ι : Instance decl.sorts decl.grades} {α : Type} {mark : Name → Option α}
    (hm : ∀ D, Nest.marks decl.names id D = none → mark D = none) :
    {Δ : Scope} → {ns : List Name} → {ν : Nesting Nat Δ} →
      {as₀ : InstanceArgs decl.levels Δ decl.scope} → {ctx : Context decl.levels Δ} →
      {ds : Destructors decl.levels Δ ns} → {κ : Universe decl.levels} →
      WfDestructors sig decl ι @ν as₀ ctx ds κ →
      ∀ (Ξ₀ : Scope) (ds' : Destructors decl.levels Ξ₀ ns) (β : Ren Ξ₀ Δ), ds' = ds.rename β →
      ∀ (Λ : Nesting α Ξ₀),
      (∀ (e : Scope.Entry) (x : Var Δ e), (ν x).isPlain = true → (Λ (β x)).isPlain = true) →
      ds'.Independent mark @Λ
  | _, _, _, _, _, _, _, .nil _ => fun _ _ _ e _ _ => by
    rw [Destructors.rename] at e
    subst e
    trivial
  | _, _, _, _, _, _, _, .cons (ps := ps) (B := B) (ds := ds₀) hn₀ hν _ _ _ _ hds =>
    fun Ξ₀ ds' β e Λ h => by
    rw [Destructors.rename] at e
    subst e
    refine ⟨fun hn => absurd ?_ hn,
      WfDestructors.independent_rename hm hds _ _ (Ren.lift β) rfl _ ?_⟩
    · rw [Term.nest_rename _ _ (Nesting.liftN_rename ps.length (ν := fun x => Λ (β x))
        (fun _ _ => rfl)), Term.nest_of_unmarked hm (fun _ _ => rfl) _ _ hn₀]
      exact Nest.isPlain_iff.1 (Term.nest_isPlain_mono (Nesting.liftN_isPlain_mono ps.length h) B
        (by rw [hν]; rfl))
    · intro e x hx
      cases x with
      | zero => rfl
      | succ x => exact h e x hx
  | _, _, _, _, _, _, _, .nested (ds := ds₀) _ _ _ _ _ _ hds
  | _, _, _, _, _, _, _, .recursive (ds := ds₀) _ _ _ _ hds
  | _, _, _, _, _, _, _, .nestedBlock (ds := ds₀) _ _ _ _ _ _ _ _ hds => fun Ξ₀ ds' β e Λ h => by
    rw [Destructors.rename,
      Destructors.rename_rename_of (α₁ := Ren.lift β) (α₂ := Ren.weaken)
        (α₃ := fun x => (β x).succ) (fun _ => rfl)] at e
    subst e
    exact ⟨fun _ => ⟨ds₀.rename β, (Destructors.rename_rename_of (fun _ => rfl) ds₀).symm⟩,
      WfDestructors.independent_rename hm hds _ _ (fun x => (β x).succ) rfl _ h⟩

section

variable {sig : Signature} {decl : TypeDeclaration} {ι : Instance decl.sorts decl.grades}
  {α : Type} {mark : Name → Option α} {Δ : Scope} {ν : Nesting Nat Δ} {Λ : Nesting α Δ}
  {as : InstanceArgs decl.levels Δ decl.scope} {ctx : Context decl.levels Δ}

theorem WfFields.independent {ps : List Parameter} {Θ : Telescope decl.levels Δ ps}
    {κs : List (Universe decl.levels)} {κ : Universe decl.levels}
    (h : WfFields sig decl ι @ν as ctx Θ κs κ)
    (hm : ∀ D, Nest.marks decl.names id D = none → mark D = none)
    (hΛ : ∀ (e : Scope.Entry) (x : Var Δ e), (ν x).isPlain = true → (Λ x).isPlain = true) :
    Θ.Independent mark @Λ :=
  h.independent_rename hm _ _ (fun x => x) (Telescope.rename_id_of (fun _ => rfl) _).symm _ hΛ

theorem WfDestructors.independent {ns : List Name} {ds : Destructors decl.levels Δ ns}
    {κ : Universe decl.levels} (h : WfDestructors sig decl ι @ν as ctx ds κ)
    (hm : ∀ D, Nest.marks decl.names id D = none → mark D = none)
    (hΛ : ∀ (e : Scope.Entry) (x : Var Δ e), (ν x).isPlain = true → (Λ x).isPlain = true) :
    ds.Independent mark @Λ :=
  h.independent_rename hm _ _ (fun x => x) (Destructors.rename_id_of (fun _ => rfl) _).symm _ hΛ

end

/-- The variables without position in the nesting of the formation of a type have none in that of
the block and of the parameters in which the type is strictly positive. -/
theorem Nesting.ofParameters_isPlain {Γ : Scope} (positive : Nat → Bool) (e : Scope.Entry)
    (x : Var Γ e) (hx : (Nesting.ofPositive positive x).isPlain = true) :
    (Nesting.ofParameters positive x).isPlain = true := by
  cases h : positive x.level with
  | false => simp [Nesting.ofParameters, h, Nest.isPlain]
  | true => simp [Nesting.ofPositive, h, Nest.isPlain] at hx

end Sic.Core
