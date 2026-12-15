module

public import Sic.Core.Meaning

/-!
# Meaning of the Judgments

This module states the meaning of the judgments of annex 21 of RFC 36 in the forms that the RFC
writes and that the proofs read.

ADE have no type declarations, and their contexts have no second-order variables.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

/-! ## Closed Judgments

The meaning of the constants reads, as the RFC states it, the closed judgments of their bodies and
of their interpretations, rather than their clauses. -/

/-- `(⊨def)`, as the RFC states it.
RFC: `{\vDash}\mathsf{def}` -/
theorem ValidConstantDefinition.iff {sig : Signature} {ι : Interpretation}
    {d : ConstantDefinition} :
    ValidConstantDefinition sig ι d ↔
      ∀ inst (ρ : Fin d.levels → Nat),
        ValidTerm₀ sig ι ((d.body inst).atLevels ρ) ((d.type inst).atLevels ρ) :=
  ⟨fun ⟨hd, hc⟩ inst ρ => ⟨⟨hd, (hc inst ρ).1⟩, (hc inst ρ).2⟩,
    fun h => ⟨(h ⟨fun _ => .type, fun _ => .zero⟩ fun _ => 0).1.1,
      fun inst ρ => ⟨(h inst ρ).1.2, (h inst ρ).2⟩⟩⟩

/-- `(⊨decl)`, as the RFC states it.
RFC: `{\vDash}\mathsf{decl}` -/
theorem ValidConstantDeclaration.iff {sig : Signature} {ι : Interpretation}
    {c : ConstantDeclaration} :
    ValidConstantDeclaration sig ι c ↔
      ∀ inst (ρ : Fin c.levels → Nat),
        ValidTerm₀ sig ι ((ι c inst).atLevels ρ) ((c.type inst).atLevels ρ) :=
  ⟨fun ⟨hd, hc⟩ inst ρ => ⟨⟨hd, (hc inst ρ).1⟩, (hc inst ρ).2⟩,
    fun h => ⟨(h ⟨fun _ => .type, fun _ => .zero⟩ fun _ => 0).1.1,
      fun inst ρ => ⟨(h inst ρ).1.2, (h inst ρ).2⟩⟩⟩

/-! ## Hypothetical Judgments

The meaning of a context reads, as the RFC states it, the judgment of its last type in the context
before it. -/

/-- `(⊨ctx_x)`, as the RFC states it.
RFC: `{\vDash}\mathsf{ctx}_x` -/
theorem validCtx₀_var {sig : Signature} {ι : Interpretation} {Γ : Scope} (ctx : Context 0 Γ)
    (A : Term 0 Γ) : ValidCtx₀ sig ι (ctx.var A) ↔ ValidTypeΓ sig ι ctx A := by
  rw [ValidCtx₀]; rfl

/-- `(⊨ctx_X)`, as the RFC states it.
RFC: `{\vDash}\mathsf{ctx}_X` -/
theorem validCtx₀_secondOrder {sig : Signature} {ι : Interpretation} {Γ : Scope}
    {ps : List Parameter} (ctx : Context 0 Γ) (Θ : Telescope 0 Γ ps)
    (A : Term 0 (Γ.extend ps.length)) (ψ : ResultOwnership Grade ps.length) :
    ValidCtx₀ sig ι (ctx.secondOrder Θ A ψ) ↔ ValidTypeΓ sig ι (ctx.append Θ) A := by
  rw [ValidCtx₀]; rfl

/-! ## Destructors of a Block

The destructors of a codata type are meaningful by clauses that the proofs may read without the
nestings. -/

/-- Reads the two clauses of the destructors that are neither recursive nor nested as one, for the
proofs that do not read the nestings. -/
theorem ValidEqDestructors₀.cons_inv {sig : Signature} {ι : Interpretation} {κ : Universe 0}
    {Γ : Scope} {d : Name} {ns : List Name} {ps : List Parameter} {p q ς : Grade}
    {Θ : Telescope 0 Γ ps} {B : Term 0 (Γ.extend ps.length)} {κ₁ : Universe 0}
    {ψ : ResultOwnership Grade ps.length}
    {ds : Destructors 0 (.secondOrder ps ψ :: Γ) ns} {names : List Name}
    {E P : IndexRel (Term 0 [])}
    {rs : Nat → Nest Name} {nested : Nat → Bool} {θ₁ θ₂ : Subst 0 [] Γ}
    (h : ValidEqDestructors₀ sig ι κ names E P rs nested (.cons (d := d) p q ς Θ B κ₁ ψ ds) θ₁
      θ₂) :
    ValidEqTelescope₀ sig ι ⟨.type, κ.level⟩ (Θ.subst θ₁) (Θ.subst θ₂) ∧
    match rs 0 with
    | .plain =>
      (κ₁ ≼ κ ∧ ∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append (Θ.subst θ₁)) τ₁ τ₂ →
        ValidEqTerm₀ sig ι (B.subst (Subst.append θ₁ τ₁)) (B.subst (Subst.append θ₂ τ₂))
          (.sort κ₁)) ∧
      ∀ f₁ f₂, (∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append (Θ.subst θ₁)) τ₁ τ₂ →
          ValidEqTerm₀ sig ι (f₁.subst τ₁) (f₂.subst τ₂) (B.subst (Subst.append θ₁ τ₁))) →
        ValidEqDestructors₀ sig ι κ names E P (fun i => rs (i + 1)) (fun i => nested (i + 1)) ds
          (Subst.snoc (e := .secondOrder ps ψ) θ₁ f₁) (Subst.snoc (e := .secondOrder ps ψ) θ₂ f₂)
    | .direct D => κ₁ = κ ∧
      (∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append (Θ.subst θ₁)) τ₁ τ₂ →
        P D (B.subst (Subst.append θ₁ τ₁)) (B.subst (Subst.append θ₂ τ₂))) ∧
      ∀ f₁ f₂, ValidEqDestructors₀ sig ι κ names E P (fun i => rs (i + 1))
        (fun i => nested (i + 1)) ds
        (Subst.snoc (e := .secondOrder ps ψ) θ₁ f₁)
        (Subst.snoc (e := .secondOrder ps ψ) θ₂ f₂)
    | .inst νs => κ₁ ≼ κ ∧
      (∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append (Θ.subst θ₁)) τ₁ τ₂ →
        (∀ R₁ R₂ : Name → NestLeaf, (∀ D, Term.LevelInvariant (R₁ D)) →
          (∀ D, Term.LevelInvariant (R₂ D)) →
          (∀ D B₁ B₂, E D B₁ B₂ → ∀ t u, R₁ D B₁ t u ↔ R₂ D B₂ t u) →
          ∃ F, NestRel sig ι κ.level.closedValue (fun m _ => levelRel sig ι m) κ.quality
              (Nest.map R₁ (.inst νs)) (B.subst (Subst.append θ₁ τ₁)) F ∧
            NestRel sig ι κ.level.closedValue (fun m _ => levelRel sig ι m) κ.quality
              (Nest.map R₂ (.inst νs)) (B.subst (Subst.append θ₂ τ₂)) F) ∧
        (κ.quality = .type → ∀ (P : Program) (Q₁ Q₂ : Name → RunNestLeaf),
          (∀ D, Term.LevelInvariant (Q₁ D)) → (∀ D, Term.LevelInvariant (Q₂ D)) →
          (∀ D B₁ B₂, E D B₁ B₂ → ∀ H t a, Q₁ D B₁ H t a ↔ Q₂ D B₂ H t a) → ∃ R,
          RunNestRel sig ι P κ.level.closedValue (fun m _ => levelRel sig ι m)
            (Nest.map Q₁ (.inst νs)) (B.subst (Subst.append θ₁ τ₁)) R ∧
          RunNestRel sig ι P κ.level.closedValue (fun m _ => levelRel sig ι m)
            (Nest.map Q₂ (.inst νs)) (B.subst (Subst.append θ₂ τ₂)) R) ∧
        NestPos sig ι P (.inst νs) (.inst νs) (B.subst (Subst.append θ₁ τ₁))
          (B.subst (Subst.append θ₂ τ₂)) ∧
        ((∀ D ∈ names, ∀ B₁ B₂, P D B₁ B₂ → ValidEqTerm₀ sig ι B₁ B₂ (.sort κ)) →
          ValidEqTerm₀ sig ι (B.subst (Subst.append θ₁ τ₁)) (B.subst (Subst.append θ₂ τ₂))
            (.sort κ₁))) ∧
      ∀ f₁ f₂, ValidEqDestructors₀ sig ι κ names E P (fun i => rs (i + 1))
        (fun i => nested (i + 1)) ds
        (Subst.snoc (e := .secondOrder ps ψ) θ₁ f₁)
        (Subst.snoc (e := .secondOrder ps ψ) θ₂ f₂) := by
  rw [ValidEqDestructors₀] at h
  obtain ⟨hΘ, h⟩ := h
  refine ⟨hΘ, ?_⟩
  cases hr : rs 0 with
  | plain =>
    rw [hr] at h
    cases hn : nested 0 with
    | false =>
      rw [hn] at h
      exact h
    | true =>
      rw [hn] at h
      exact ⟨h.1, fun f₁ f₂ _ => h.2 f₁ f₂⟩
  | direct D =>
    rw [hr] at h
    exact h
  | inst νs =>
    rw [hr] at h
    exact h

/-! ## Signatures and Entries

The meaning of a type declaration is unfolded at each instance that its constraint admits and at
each value of the level variables. -/

theorem ValidTypeDeclaration.fields {sig : Signature} {ι : Interpretation} {decl : TypeDeclaration}
    (h : ValidTypeDeclaration sig ι decl) (I : Instance decl.sorts decl.grades)
    (hadm : decl.constraint I) {T : DataType decl.sorts decl.grades decl.levels decl.scope}
    (hT : T ∈ decl.dataTypes)
    {c : Constructor decl.sorts decl.grades decl.levels decl.scope} (hc : c ∈ T.constructors) :
    ValidFields sig ι (decl.params I) (decl.params I) decl.names
      (fun D => decl.blockInstance I D (.identity decl.scope)) (.identity decl.scope) decl.varying
      ((c.fields I).nestAt decl.names) (c.fields I) (decl.sort I) := by
  unfold ValidTypeDeclaration at h
  unfold TypeDeclaration.dataTypes at hT
  split at h <;> rename_i heq <;> rw [heq] at hT
  · exact (h I hadm).2 T hT c hc
  · exact nomatch hT

theorem ValidTypeDeclaration.destructors {sig : Signature} {ι : Interpretation}
    {decl : TypeDeclaration} (h : ValidTypeDeclaration sig ι decl)
    (I : Instance decl.sorts decl.grades)
    (hadm : decl.constraint I) {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (hT : T ∈ decl.codataTypes) :
    ValidDestructors sig ι (decl.params I) (decl.params I)
      (fun D => decl.blockInstance I D (.identity decl.scope)) decl.names (.identity decl.scope)
      decl.varying ((T.body I).nestAt decl.names)
      ((T.body I).nestedAt (Nesting.ofPositive T.positive))
      (T.body I) (decl.sort I) := by
  unfold ValidTypeDeclaration at h
  unfold TypeDeclaration.codataTypes at hT
  split at h <;> rename_i heq <;> rw [heq] at hT
  · exact nomatch hT
  · exact (h I hadm).2 T hT

theorem ValidTypeDeclaration.params {sig : Signature} {ι : Interpretation} {decl : TypeDeclaration}
    (h : ValidTypeDeclaration sig ι decl) (I : Instance decl.sorts decl.grades)
    (hadm : decl.constraint I) : ValidCtx sig ι (decl.params I) := by
  unfold ValidTypeDeclaration at h
  split at h
  · exact (h I hadm).1
  · exact (h I hadm).1

/-- The induction hypothesis of the arguments of an instance, at the values `η`. -/
theorem ValidInstanceArgs.atLevels {sig : Signature} {ι : Interpretation} {k : Nat} {Γ : Scope}
    {ctx : Context k Γ} {decl : TypeDeclaration} {I : Instance decl.sorts decl.grades}
    {ls : List (Level k)} (hl : ls.length = decl.levels) {as : InstanceArgs k Γ decl.scope}
    (h : ValidInstanceArgs sig ι ctx as ((decl.params I).substLevels (ls.getFin hl)))
    (η : Fin k → Nat) :
    ValidInstanceArgsΓ sig ι (ctx.atLevels η) (as.atLevels η)
      ((decl.params I).substLevels
        ((ls.map (Level.atLevels η)).getFin (Level.length_atLevels η hl))) := by
  have h' := h η
  simp only [Context.atLevels, Context.substLevels_substLevels_getFin] at h'
  exact h'

/-- The induction hypothesis of the arguments of two equal instances, at the values `η`. -/
theorem ValidEqInstanceArgs.atLevels {sig : Signature} {ι : Interpretation} {k : Nat} {Γ : Scope}
    {ctx : Context k Γ} {decl : TypeDeclaration} {I : Instance decl.sorts decl.grades}
    {ls : List (Level k)} (hl : ls.length = decl.levels) {as₁ as₂ : InstanceArgs k Γ decl.scope}
    (h : ValidEqInstanceArgs sig ι ctx as₁ as₂ ((decl.params I).substLevels (ls.getFin hl)))
    (η : Fin k → Nat) :
    ValidEqInstanceArgsΓ sig ι (ctx.atLevels η) (as₁.atLevels η) (as₂.atLevels η)
      ((decl.params I).substLevels
        ((ls.map (Level.atLevels η)).getFin (Level.length_atLevels η hl))) := by
  have h' := h η
  simp only [Context.atLevels, Context.substLevels_substLevels_getFin] at h'
  exact h'

end Sic.Core
