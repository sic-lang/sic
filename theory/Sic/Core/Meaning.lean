module

public import Sic.Core.Meaning.RunTime
public import Sic.Core.Meaning.StructuralEquality

/-!
# Meaning

This module defines the meaning of the judgments of annex 21 of RFC 36, after the meaning
explanations of Martin-Löf: a closed judgment is true when its terms compute as it says, and a
judgment in a context when it holds under every pair of equal closed substitutions of the context.
Each judgment of the typing has a meaning, with the same objects: the signatures and their entries,
the contexts, the types, the terms, the arguments of the telescopes and of the instances, the
telescopes in a sort and the destructors in a sort.
The meaning ignores the modes and the ownerships, as the typing does outside the judgments of usage
and of ownership that the rule of the constant definitions reads.
It reads the grades through the relations of run time, which the equality of the types compares: two
instances of a declared type at different grades have the same equality of their terms, but not the
same relations of run time, and they are not equal types.
Otherwise, it reads of the grades only whether run time uses an entry of a telescope or a field that
is not recursive, to ask that its type compute only to types of sorts of the quality `type`.
Each entry is meaningful in the whole signature, and a closed judgment requires the names of its
signature to be distinct, rather than its meaning, so that the soundness proves each entry
meaningful in the whole signature from its typing in the signature before it.

The relations of each level, the equality of the terms of its types, the truth of its propositions,
the relations of run time of its types and their structural equality, are defined together, after
those of the levels below it, by `levelRel`, which ties the graphs of
`Sic/Core/Meaning/Equality.lean` and of `Sic/Core/Meaning/RunTime.lean`, and the greatest relation
of `Sic/Core/Meaning/StructuralEquality.lean`.
These relations read the levels of the closed terms by their values, so that they do not tell apart
types whose levels have the same values, which `Sic/Core/Meaning/Levels.lean` proves, and
`Sic/Core/Meaning/StructuralEquality/Unfolding.lean` for the structural equality.

ADE give no meaning to the judgments: their logical relation is defined on the typed reduction, for
the decidability of the conversion, and it is not a model of the type theory in the computations.
The formalization of the logical relation by Pujet defines it on the typed reduction too, for the
normalization, the canonicity and the consistency.
It ties the relations of its two levels, [`kit`][Pujet], each given those of the levels below it,
[`logRelRec`][Pujet], as `levelRel` ties those of every level `n`, by a recursion on `n`.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading
open Sic.Math (IsPer)

/-! ## Relations of the Levels

The relations of all the levels, which `levelRel` ties, give the closed canonical types the equality
of their terms and their relations of run time, tell which of them are propositions, and relate
those that are structurally equal. -/

/-- The relations of the sorts of the level `n`, defined after those of the levels below it.

Pujet: [`kit`][Pujet], in `Definition/LogicalRelation.agda`.

Pujet: [`logRelRec`][Pujet], in `Definition/LogicalRelation.agda`. -/
def levelRel (sig : Signature) (ι : Interpretation) (n : Nat) : LevelRel :=
  ⟨UnivRel sig ι n fun m _ => levelRel sig ι m, PropRel sig ι n fun m _ => levelRel sig ι m,
    fun P => RunUnivRel sig ι P n fun m _ => levelRel sig ι m,
    StructRel sig ι n fun m _ => levelRel sig ι m⟩
termination_by n
decreasing_by all_goals assumption

/-- `eq(v) = R`: `R` is the equality of the terms of the closed canonical type `v`. -/
inductive HasEq (sig : Signature) (ι : Interpretation) (v : Term 0 []) (R : TermRel) : Prop where
  /-- A type of the universe `U_n`.
  RFC: `\mathsf{eq}_{\mathsf{type}}` -/
  | univ (n : Nat) (h : (levelRel sig ι n).univ v R)
  /-- A proposition of `Ω_n`, whose closed terms are all equal proofs when it is true, and none when
  it is false.
  RFC: `\mathsf{eq}_{\mathsf{true}}`
  RFC: `\mathsf{eq}_{\mathsf{false}}` -/
  | prop (n : Nat) (b : Prop) (h : (levelRel sig ι n).prop v b) (hR : ∀ t u, R t u ↔ b)

/-- `®(v) = Q`: `Q` is the relation of run time of the terms of the closed canonical type `v`. -/
inductive HasRun (sig : Signature) (ι : Interpretation) (P : Program) (v : Term 0 [])
    (Q : RunRel) : Prop where
  /-- A type of the universe `U_n`.
  RFC: `\circledR_{\mathsf{type}}` -/
  | univ (n : Nat) (h : (levelRel sig ι n).run P v Q)
  /-- A proposition of `Ω_n`, whose closed terms are related to every address.
  RFC: `\circledR_{\mathsf{prop}}` -/
  | prop (n : Nat) (b : Prop) (h : (levelRel sig ι n).prop v b) (hR : ∀ H t a, Q H t a)

/-- `(v, w) ∈ struct(s_n)`, for the universe `s_n` of `v` and `w`: the closed canonical types `v`
and `w` are structurally equal. -/
inductive HasStruct (sig : Signature) (ι : Interpretation) (v w : Term 0 []) : Prop where
  /-- Two types of the universe `U_n`. -/
  | univ (n : Nat) (h : (levelRel sig ι n).struct v w)
  /-- Two propositions of `Ω_n`. -/
  | prop (n : Nat) (h : PropStruct (levelRel sig ι n).prop v w)

/-- `(prop_v)`: `v` is a proposition, a term of a universe of propositions.
RFC: `\mathsf{prop}_v` -/
def IsProp (sig : Signature) (ι : Interpretation) (v : Term 0 []) : Prop :=
  ∃ k b, (levelRel sig ι k).prop v b

/-- `(prop_⇓)`: the closed type `A` computes to a proposition.
RFC: `\mathsf{prop}_\Downarrow` -/
def ComputesToProp (sig : Signature) (ι : Interpretation) (A : Term 0 []) : Prop :=
  ∃ v, Computesι sig ι A v ∧ IsProp sig ι v

/-! ## Closed Judgments

The closed judgments and their clauses are stated without the meaning `⊨ Σ` of their signature,
which they require, so that the meaning of the signatures is defined from them. -/

/-- The closed type `A` computes to a type of a sort, one that the graph of a level relates to the
equality of its terms. -/
def ComputesToTypeOfSort (sig : Signature) (ι : Interpretation) (A : Term 0 []) : Prop :=
  ∃ v R, Computesι sig ι A v ∧ HasEq sig ι v R

/-- The clause of the equality of two closed types: `A` and `B` compute to types with the same
equality of their terms and the same relations of run time. -/
def EqTypeClause (sig : Signature) (ι : Interpretation) (A B : Term 0 []) : Prop :=
  ∃ v w R, Computesι sig ι A v ∧ Computesι sig ι B w ∧ HasEq sig ι v R ∧ HasEq sig ι w R ∧
    ∀ P Q, HasRun sig ι P v Q ↔ HasRun sig ι P w Q

/-- The clauses of `(⊨_≡)` and `(⊨_≡Ω)` for the terms: `t` and `u` are equal closed terms of the
type `A`. -/
def EqTermClause (sig : Signature) (ι : Interpretation) (t u A : Term 0 []) : Prop :=
  (¬ ComputesToProp sig ι A → ∃ v w₁ w₂ R, Computesι sig ι A v ∧ Computesι sig ι t w₁ ∧
    Computesι sig ι u w₂ ∧ HasEq sig ι v R ∧ R w₁ w₂) ∧
  (ComputesToProp sig ι A → ∃ v R, Computesι sig ι A v ∧ HasEq sig ι v R ∧ R t u)

/-- The clause of `Σ ⊨ f.{s̄; l̄; p̄} : A : κ ▶ m ◀ p ≔ t`, which ignores the sort, the mode and
the ownership. -/
def ConstantDefinition.Clause (sig : Signature) (ι : Interpretation) (d : ConstantDefinition) :
    Prop :=
  ∀ inst (ρ : Fin d.levels → Nat),
    EqTypeClause sig ι ((d.type inst).atLevels ρ) ((d.type inst).atLevels ρ) ∧
      EqTermClause sig ι ((d.body inst).atLevels ρ) ((d.body inst).atLevels ρ)
        ((d.type inst).atLevels ρ)

/-- The clause of `Σ ⊨ f.{s̄; l̄; p̄} : A : κ ▶ m ◀ p`, which ignores the sort, the mode and the
ownership. -/
def ConstantDeclaration.Clause (sig : Signature) (ι : Interpretation) (c : ConstantDeclaration) :
    Prop :=
  ∀ inst (ρ : Fin c.levels → Nat),
    EqTypeClause sig ι ((c.type inst).atLevels ρ) ((c.type inst).atLevels ρ) ∧
      EqTermClause sig ι ((ι c inst).atLevels ρ) ((ι c inst).atLevels ρ)
        ((c.type inst).atLevels ρ)

/-- `(⊨def)`: `Σ ⊨ f.{s̄; l̄; p̄} : A : κ ▶ m ◀ p ≔ t`.
The clause asks that the type of the constant be a closed type, which the RFC reads from the
judgment of its body. -/
def ValidConstantDefinition (sig : Signature) (ι : Interpretation)
    (d : ConstantDefinition) : Prop :=
  sig.Distinct ∧ d.Clause sig ι

/-- `(⊨decl)`: `Σ ⊨ f.{s̄; l̄; p̄} : A : κ ▶ m ◀ p`.
The clause asks that the type of the constant be a closed type, which the RFC reads from the
judgment of its interpretation. -/
def ValidConstantDeclaration (sig : Signature) (ι : Interpretation) (c : ConstantDeclaration) :
    Prop :=
  sig.Distinct ∧ c.Clause sig ι

/-- `Σ ⊨ A ≡ B`: the equality of two closed types. -/
def ValidEqType₀ (sig : Signature) (ι : Interpretation) (A B : Term 0 []) : Prop :=
  sig.Distinct ∧ EqTypeClause sig ι A B

/-- `(⊨_type)`: `Σ ⊨ A`.
RFC: `\vDash_{\mathsf{type}}` -/
def ValidType₀ (sig : Signature) (ι : Interpretation) (A : Term 0 []) : Prop :=
  ValidEqType₀ sig ι A A

/-- The first premise of `(⊨_≡)` and `(⊨_≡Ω)`: the names of the signature `Σ` are distinct, and the
closed type `A` computes to a type of a sort. -/
def IsType₀ (sig : Signature) (ι : Interpretation) (A : Term 0 []) : Prop :=
  sig.Distinct ∧ ComputesToTypeOfSort sig ι A

/-- `(⊨_≡)` and `(⊨_≡Ω)`: `Σ ⊨ t ≡ u : A`.
The Lean asks that the names of the signature be distinct and that `A` compute to a type of a sort,
where the RFC asks `Σ ⊨ A`, the equality of `A` with itself.
RFC: `\vDash_\equiv`
RFC: `\vDash_{\equiv\Omega}` -/
def ValidEqTerm₀ (sig : Signature) (ι : Interpretation) (t u A : Term 0 []) : Prop :=
  IsType₀ sig ι A ∧ EqTermClause sig ι t u A

/-- `(⊨)`: `Σ ⊨ t : A`.
RFC: `\vDash` -/
def ValidTerm₀ (sig : Signature) (ι : Interpretation) (t A : Term 0 []) : Prop :=
  ValidEqTerm₀ sig ι t t A

/-! ## Hypothetical Judgments

A judgment in a context holds, at levels without variables, under every pair of equal closed
substitutions of the context, which `EqSubst` defines entry by entry. -/

/-- The substitution `σ` without its last entry. -/
def Subst.tail {k : Nat} {Γ Δ : Scope} {e : Scope.Entry} (σ : Subst k Γ (e :: Δ)) : Subst k Γ Δ :=
  fun x => σ x.succ

/--
`(θ₁, θ₂) ∈ eq(Γ)`: `θ₁` and `θ₂` are equal closed substitutions of `Γ`.
RFC: `\mathsf{eq}_\varepsilon`
RFC: `\mathsf{eq}_x`
RFC: `\mathsf{eq}_X`
-/
def EqSubst (sig : Signature) (ι : Interpretation) :
    {Γ : Scope} → Context 0 Γ → Subst 0 [] Γ → Subst 0 [] Γ → Prop
  /- `(eq_ε)`. -/
  | _, .empty, _, _ => True
  /- `(eq_x)`. -/
  | _, .var ctx A, σ₁, σ₂ => EqSubst sig ι ctx (Subst.tail σ₁) (Subst.tail σ₂) ∧
      ValidEqTerm₀ sig ι (σ₁ .zero) (σ₂ .zero) (A.subst (Subst.tail σ₁))
  /- `(eq_X)`. -/
  | _, .secondOrder ctx Θ A _, σ₁, σ₂ => EqSubst sig ι ctx (Subst.tail σ₁) (Subst.tail σ₂) ∧
      ∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append (Θ.subst (Subst.tail σ₁))) τ₁ τ₂ →
        ValidEqTerm₀ sig ι ((σ₁ .zero).subst τ₁) ((σ₂ .zero).subst τ₂)
          ((A.subst (Subst.liftN _ (Subst.tail σ₁))).subst τ₁)
termination_by _ ctx => ctx.size
decreasing_by
  all_goals first
    | (simp only [Context.size]; omega)
    | (rw [Context.size_append]; simp only [Context.size]; omega)

/-- `Σ ⊨ Γ`, at levels without variables.
RFC: `{\vDash}\mathsf{ctx}_\varepsilon` -/
def ValidCtx₀ (sig : Signature) (ι : Interpretation) : {Γ : Scope} → Context 0 Γ → Prop
  /- `(⊨ctx_ε)`. -/
  | _, .empty => sig.Distinct
  /- `(⊨ctx_x)`: `Σ; Γ ⊨ A`. -/
  | _, .var ctx A => ValidCtx₀ sig ι ctx ∧
      ∀ σ₁ σ₂, EqSubst sig ι ctx σ₁ σ₂ → ValidEqType₀ sig ι (A.subst σ₁) (A.subst σ₂)
  /- `(⊨ctx_X)`: `Σ; Γ, Θ ⊨ A`. -/
  | _, .secondOrder ctx Θ A _ => ValidCtx₀ sig ι (ctx.append Θ) ∧
      ∀ σ₁ σ₂, EqSubst sig ι (ctx.append Θ) σ₁ σ₂ → ValidEqType₀ sig ι (A.subst σ₁) (A.subst σ₂)
termination_by _ ctx => ctx.size
decreasing_by
  all_goals first
    | (simp only [Context.size]; omega)
    | (rw [Context.size_append]; simp only [Context.size]; omega)

/-- `(⊨Γ_type≡)`: `Σ; Γ ⊨ A ≡ B`, at levels without variables.
RFC: `{\vDash}\Gamma_{\mathsf{type}\equiv}` -/
def ValidEqTypeΓ (sig : Signature) (ι : Interpretation) {Γ : Scope} (ctx : Context 0 Γ)
    (A B : Term 0 Γ) : Prop :=
  ValidCtx₀ sig ι ctx ∧
    ∀ σ₁ σ₂, EqSubst sig ι ctx σ₁ σ₂ → ValidEqType₀ sig ι (A.subst σ₁) (B.subst σ₂)

/-- `(⊨Γ_type)`: `Σ; Γ ⊨ A`, at levels without variables.
RFC: `{\vDash}\Gamma_{\mathsf{type}}` -/
def ValidTypeΓ (sig : Signature) (ι : Interpretation) {Γ : Scope} (ctx : Context 0 Γ)
    (A : Term 0 Γ) : Prop :=
  ValidEqTypeΓ sig ι ctx A A

/-- `(⊨Γ_≡)`: `Σ; Γ ⊨ t ≡ u : A`, at levels without variables.
RFC: `{\vDash}\Gamma_\equiv` -/
def ValidEqTermΓ (sig : Signature) (ι : Interpretation) {Γ : Scope} (ctx : Context 0 Γ)
    (t u A : Term 0 Γ) : Prop :=
  ValidTypeΓ sig ι ctx A ∧
    ∀ σ₁ σ₂, EqSubst sig ι ctx σ₁ σ₂ →
      ValidEqTerm₀ sig ι (t.subst σ₁) (u.subst σ₂) (A.subst σ₁)

/-- `(⊨Γ)`: `Σ; Γ ⊨ t : A`, at levels without variables.
RFC: `{\vDash}\Gamma` -/
def ValidTermΓ (sig : Signature) (ι : Interpretation) {Γ : Scope} (ctx : Context 0 Γ)
    (t A : Term 0 Γ) : Prop :=
  ValidEqTermΓ sig ι ctx t t A

/-- `(⊨Γ_tel≡)`: `Σ; Γ ⊨ t̄ ≡ ū : Θ`, at levels without variables.
RFC: `{\vDash}\Gamma_{\mathsf{tel}\equiv}` -/
def ValidEqArgsΓ (sig : Signature) (ι : Interpretation) {Γ : Scope} {ps : List Parameter}
    (ctx : Context 0 Γ) (ts us : Args 0 Γ ps) (Θ : Telescope 0 Γ ps) : Prop :=
  ValidCtx₀ sig ι ctx ∧
    ∀ σ₁ σ₂, EqSubst sig ι ctx σ₁ σ₂ →
      EqSubst sig ι (Context.empty.append (Θ.subst σ₁)) (ts.subst σ₁).toSubst
        (us.subst σ₂).toSubst

/-- `(⊨Γ_tel)`: `Σ; Γ ⊨ t̄ : Θ`, at levels without variables.
RFC: `{\vDash}\Gamma_{\mathsf{tel}}` -/
def ValidArgsΓ (sig : Signature) (ι : Interpretation) {Γ : Scope} {ps : List Parameter}
    (ctx : Context 0 Γ) (ts : Args 0 Γ ps) (Θ : Telescope 0 Γ ps) : Prop :=
  ValidEqArgsΓ sig ι ctx ts ts Θ

/-- `(⊨Γ_arg≡)`: `Σ; Γ ⊨ ā₁ ≡ ā₂ : Δ`, at levels without variables.
RFC: `{\vDash}\Gamma_{\mathsf{arg}\equiv}` -/
def ValidEqInstanceArgsΓ (sig : Signature) (ι : Interpretation) {Γ Δ : Scope} (ctx : Context 0 Γ)
    (as₁ as₂ : InstanceArgs 0 Γ Δ) (params : Context 0 Δ) : Prop :=
  ValidCtx₀ sig ι ctx ∧
    ∀ σ₁ σ₂, EqSubst sig ι ctx σ₁ σ₂ →
      EqSubst sig ι params (as₁.subst σ₁).toSubst (as₂.subst σ₂).toSubst

/-- `(⊨Γ_arg)`: `Σ; Γ ⊨ ā : Δ`, at levels without variables.
RFC: `{\vDash}\Gamma_{\mathsf{arg}}` -/
def ValidInstanceArgsΓ (sig : Signature) (ι : Interpretation) {Γ Δ : Scope} (ctx : Context 0 Γ)
    (as : InstanceArgs 0 Γ Δ) (params : Context 0 Δ) : Prop :=
  ValidEqInstanceArgsΓ sig ι ctx as as params

/-! ## Telescopes, Destructors and Fields

The telescopes, the destructors of a codata type and the fields of a constructor are meaningful in a
sort, at levels without variables. -/

/-- `Σ ⊨ Θ₁ ≡ Θ₂ : κ`: the closed telescopes `Θ₁` and `Θ₂` are equal in the sort `κ`.
The meaning reads of their grades only whether run time uses an entry, whose types are then equal in
a universe, as the typing of the telescopes asks.
The RFC asks it of the fields of a constructor and not of a telescope, whose relation of run time
asks it of each entry in `(rt_Θ,)`.
RFC: `{\vDash}\mathsf{tel}_{\kappa\varepsilon}`
RFC: `{\vDash}\mathsf{tel}_{\kappa,}` -/
def ValidEqTelescope₀ (sig : Signature) (ι : Interpretation) (κ : Universe 0) :
    {ps : List Parameter} → Telescope 0 [] ps → Telescope 0 [] ps → Prop
  /- `(⊨tel_κε)`. -/
  | [], .nil, .nil => sig.Distinct
  /- `(⊨tel_κ,)`. -/
  | p :: _, .cons _ _ A₁ Θ₁, .cons _ _ A₂ Θ₂ =>
    (∃ κ₁, κ₁ ≼ κ ∧ ValidEqTerm₀ sig ι A₁ A₂ (.sort κ₁) ∧
        (p.usage ∉ Mode.oneOne.erased → κ₁.quality = .type)) ∧
      ∀ v₁ v₂, ValidEqTerm₀ sig ι v₁ v₂ A₁ →
        ValidEqTelescope₀ sig ι κ (Θ₁.subst₀ (Subst₀.single v₁)) (Θ₂.subst₀ (Subst₀.single v₂))

/-- `Σ ⊨ Θ₁ ≡ Θ₂ : κ̄ ≼ κ`: the closed telescopes `Θ₁` and `Θ₂` are equal, each entry in its sort
of `κ̄`, which the sort `κ` bounds and which is a universe when run time uses the entry.
This is the meaning of the judgment `Σ; Γ ⊢ Θ : κ̄ ≤ l`, at the universe of the level `l`, which the
RFC does not give: it reads the arguments of a destructor in this universe alone, while the Lean
reads them at the sorts that the declaration records. -/
def ValidEqTelescopeSorts₀ (sig : Signature) (ι : Interpretation) (κ : Universe 0) :
    {ps : List Parameter} → Telescope 0 [] ps → Telescope 0 [] ps → List (Universe 0) → Prop
  | [], .nil, .nil, [] => sig.Distinct
  | _ :: _, .cons _ p A₁ Θ₁, .cons _ _ A₂ Θ₂, κ₁ :: κs =>
    κ₁ ≼ κ ∧ ValidEqTerm₀ sig ι A₁ A₂ (.sort κ₁) ∧
      (p.usage ∉ Mode.oneOne.erased → κ₁.quality = .type) ∧
      ∀ v₁ v₂, ValidEqTerm₀ sig ι v₁ v₂ A₁ →
        ValidEqTelescopeSorts₀ sig ι κ (Θ₁.subst₀ (Subst₀.single v₁))
          (Θ₂.subst₀ (Subst₀.single v₂)) κs
  | [], .nil, .nil, _ :: _ => False
  | _ :: _, .cons .., .cons .., [] => False

/-- `Σ; Γ ⊨ Θ₁ ≡ Θ₂ : κ̄ ≼ κ`, at levels without variables. -/
def ValidEqTelescopeSortsΓ (sig : Signature) (ι : Interpretation) {Γ : Scope}
    {ps : List Parameter} (ctx : Context 0 Γ) (Θ₁ Θ₂ : Telescope 0 Γ ps)
    (κs : List (Universe 0)) (κ : Universe 0) : Prop :=
  ValidCtx₀ sig ι ctx ∧ ∀ σ₁ σ₂, EqSubst sig ι ctx σ₁ σ₂ →
    ValidEqTelescopeSorts₀ sig ι κ (Θ₁.subst σ₁) (Θ₂.subst σ₂) κs

/-- `(⊨Γ_tel_κ≡)`: `Σ; Γ ⊨ Θ₁ ≡ Θ₂ : κ`, at levels without variables.
RFC: `{\vDash}\Gamma_{\mathsf{tel}\kappa\equiv}` -/
def ValidEqTelescopeΓ (sig : Signature) (ι : Interpretation) {Γ : Scope} {ps : List Parameter}
    (ctx : Context 0 Γ) (Θ₁ Θ₂ : Telescope 0 Γ ps) (κ : Universe 0) : Prop :=
  ValidCtx₀ sig ι ctx ∧
    ∀ σ₁ σ₂, EqSubst sig ι ctx σ₁ σ₂ → ValidEqTelescope₀ sig ι κ (Θ₁.subst σ₁) (Θ₂.subst σ₂)

/-- `(⊨Γ_tel_κ)`: `Σ; Γ ⊨ Θ : κ`, at levels without variables.
RFC: `{\vDash}\Gamma_{\mathsf{tel}\kappa}` -/
def ValidTelescopeΓ (sig : Signature) (ι : Interpretation) {Γ : Scope} {ps : List Parameter}
    (ctx : Context 0 Γ) (Θ : Telescope 0 Γ ps) (κ : Universe 0) : Prop :=
  ValidEqTelescopeΓ sig ι ctx Θ Θ κ

/-! ## Positions of Two Nested Types

Two types of a nested field, at two equal substitutions, hold at their positions instances of the
types of the block that the relation between these instances relates, and are, along their nesting,
instances of the same declared types. -/

/-- The use of two types that hold instances of the types of a block at their positions, which says
what may be at their head. -/
inductive NestUse where
  /-- The result of a nested destructor, or a type inside it, whose positions a map resumes. -/
  | map
  /-- The type of a nested field, whose positions its lifting resumes. -/
  | field
  /-- A type inside the type of a nested field, below its head. -/
  | below
  deriving DecidableEq

/-- The use of the types in the results of the destructors, or in the fields, of an instance at the
head of a type of the use.
RFC: `\mathsf{inner}` -/
def NestUse.inner : NestUse → NestUse
  | .map => .map
  | .field | .below => .below

/-- The inner use of a use that no map resumes is one that no map resumes. -/
theorem NestUse.inner_ne_map : {use : NestUse} → use ≠ .map → use.inner ≠ .map
  | .map, h => absurd rfl h
  | .field, _ | .below, _ => nofun

/-- The instances `B₁` and `B₂` of the type `D` of the block `decl` are, up to the values of their
levels, at the values `ρ` of the levels, at the uniform arguments of `as₁` and `as₂`, and at
arguments of the parameters that vary that are equal beside the uniform arguments of `a₁` and `a₂`.
These are the two instances of a recursive field of a data type, whose positions `held(E)` reads at
each of its instances.
RFC: `\mathcal{I}_\mu` -/
def TypeDeclaration.EqualInstances (sig : Signature) (ι : Interpretation) (decl : TypeDeclaration)
    {qs : List Quality} {ps : List Grade} (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (ρ : Fin decl.levels → Nat) (as₁ as₂ a₁ a₂ : InstanceArgs 0 [] decl.scope) (D : Name)
    (B₁ B₂ : Term 0 []) : Prop :=
  ∃ bs₁ bs₂ : Args 0 [] decl.varyingParams,
    EqSubst sig ι ((decl.params hqp.inst).atLevels ρ)
      ((a₁.uniform decl.varying).withVarying bs₁).toSubst
      ((a₂.uniform decl.varying).withVarying bs₂).toSubst ∧
    Term.LevelEquiv B₁ (((decl.blockInstance hqp.inst D (.identity decl.scope)).atLevels ρ).subst
      ((as₁.uniform decl.varying).withVarying bs₁).toSubst) ∧
    Term.LevelEquiv B₂ (((decl.blockInstance hqp.inst D (.identity decl.scope)).atLevels ρ).subst
      ((as₂.uniform decl.varying).withVarying bs₂).toSubst)

/-- The types that the family `P` relates are instances of types of the block `decl`, at the sorts
`s̄`, at levels of the values of `l̄` and at the grades `p̄`. -/
def TypeDeclaration.RelatesInstances (decl : TypeDeclaration) (qs : List Quality)
    (ls : List (Level 0)) (ps : List Grade) (P : Name → Term 0 [] → Term 0 [] → Prop) : Prop :=
  ∀ y B₁ B₂, P y B₁ B₂ → y ∈ decl.names ∧ ∃ (l₁ l₂ : List (Level 0))
    (a₁ a₂ : InstanceArgs 0 [] decl.scope), Level.ListEquiv l₁ ls ∧ Level.ListEquiv l₂ ls ∧
      B₁ = .inst y qs l₁ ps a₁ ∧ B₂ = .inst y qs l₂ ps a₂

mutual

/--
`held(E)[λ₁, λ₂]` at the sort `κ`: the closed types `A₁` and `A₂`, whose nestings are `λ₁` and
`λ₂`, hold at each of their positions, of any kind, types that `E` relates at this position, and
are, along their nestings, instances of the same declared type, at levels of the same values, whose
destructors hold such types in their results at equal arguments, or whose fields hold them at equal
arguments of the parameters that vary.
Where their nestings have no position, they are equal types of a sort that `κ` bounds, and so are
the types of the arguments of the destructors, the results of the destructors and the types of the
fields that have no position, at the sorts that the declaration records.
The graph of the nestings reads each type alone, and this relation tells what it does not: the types
at the positions of one type are related to those at the positions of the other, and the types that
have no position are equal to those of the other.
The RFC gives this relation no sort, and does not ask that the types that have no position be equal.
The positions of the nestings of two types of a block are its names, and `E` relates its instances.
The nestings of the results of the destructors and of the fields of a declared type have, beside the
positions of the nestings of its arguments, the names of its own block, at which a relation between
the instances of this block is read.
The head of the types may be an instance of a codata type whose destructors are recursive or nested,
except at the use `below`; the types in the results of the destructors and in the fields are read at
the inner use.
-/
inductive NestPos (sig : Signature) (ι : Interpretation) :
    {α : Type} → (α → Term 0 [] → Term 0 [] → Prop) → NestUse → Universe 0 → Nest α → Nest α →
      Term 0 [] → Term 0 [] → Prop where
  /-- No position: the types are equal in a sort that `κ` bounds, while the RFC relates any types.
  RFC: `\mathsf{held}_\bot` -/
  | plain {α : Type} {E : α → Term 0 [] → Term 0 [] → Prop} {use : NestUse}
      {κ κ₁ : Universe 0} {A₁ A₂ : Term 0 []} (hκ : κ₁ ≼ κ)
      (h : ValidEqTerm₀ sig ι A₁ A₂ (.sort κ₁)) : NestPos sig ι E use κ .plain .plain A₁ A₂
  /-- A position, which holds types that `E` relates, and that are types of sorts of the quality of
  `κ`, at one level that the level of `κ` bounds, while the RFC asks nothing of their sorts.
  RFC: `\mathsf{held}_T` -/
  | direct {α : Type} {E : α → Term 0 [] → Term 0 [] → Prop} {use : NestUse}
      {κ : Universe 0} {a : α} {A₁ A₂ : Term 0 []} {k : Nat} (h : E a A₁ A₂)
      (hk : k ≤ κ.level.closedValue) (h₁ : A₁.IsTypeOfSort sig κ.quality k)
      (h₂ : A₂.IsTypeOfSort sig κ.quality k) :
      NestPos sig ι E use κ (.direct a) (.direct a) A₁ A₂
  /-- Admissible instances of a codata type of the signature at levels of the same values, related
  by a family `P` of the instances of its block, whose sort `κ` bounds and whose destructors, at
  each pair of instances that `P` relates, hold related types at their positions, those of the
  nestings of the arguments and those of the block, which `P` relates, at the sort of the block.
  The family relates only instances of the types of the block at the sorts and the grades of the two
  instances and at levels of the same values.
  The RFC asks neither this of the family nor the bound on the sort of the block.
  A map resumes the results of any destructor, while at the other uses the destructors hold no other
  type of the block than `D`, and hold it below plain codata types only, and none of them holds a
  type of the block at the use `below`.
  The Lean asks the condition on the other uses at the instance alone, while the RFC asks it at
  every instance, as `TypeDeclaration.LiftableCodata` does.
  The family is a greatest one: the positions of a recursive codata type lie at every depth of its
  observations, which a derivation of an inductive relation does not reach.
  When the result of a destructor holds a type of the block, the signature has the prelude, which
  the observations of a recursive codata type read, and `P` relates only instances at the uniform
  arguments of the two instances, those of the types of the block that these results hold.
  RFC: `\mathsf{held}_\nu` -/
  | codata {α : Type} {E : α → Term 0 [] → Term 0 [] → Prop} {use : NestUse}
      {κ : Universe 0} {decl : TypeDeclaration} {D : Name}
      {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls₁ ls₂ : List (Level 0)} {ps : List Grade} {as₁ as₂ : InstanceArgs 0 [] decl.scope}
      {νs₁ νs₂ : List (Nest α)} (h : sig.HasCodataType D decl T)
      (hI : decl.AsMany qs ls₁ ps)
      (hadm : decl.constraint hI.inst)
      (hls : Level.ListEquiv ls₁ ls₂) (hκ : hI.sort ≼ κ)
      (hrec : use = .below → (T.body hI.inst).Plain decl.names)
      (hlift : use ≠ .map → (T.body hI.inst).Liftable sig decl.names D)
      (hpre : ¬ (T.body hI.inst).Plain decl.names → sig.HasPrelude)
      (P : Name → Term 0 [] → Term 0 [] → Prop) (hF : decl.RelatesInstances qs ls₁ ps P)
      (hP : P D (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂))
      (hu : ¬ (T.body hI.inst).Plain decl.names → ∀ y B₁ B₂, P y B₁ B₂ →
        ∃ bs₁ bs₂ : Args 0 [] decl.varyingParams,
          Term.LevelEquiv B₁ (.inst y qs ls₁ ps ((as₁.uniform decl.varying).withVarying bs₁)) ∧
          Term.LevelEquiv B₂ (.inst y qs ls₂ ps ((as₂.uniform decl.varying).withVarying bs₂)))
      (hS : ∀ T' ∈ decl.codataTypes, ∀ (ls₁' ls₂' : List (Level 0)) (hI' : decl.AsMany qs ls₁' ps)
        (as₁' as₂' : InstanceArgs 0 [] decl.scope),
        P T'.name (.inst T'.name qs ls₁' ps as₁') (.inst T'.name qs ls₂' ps as₂') →
        NestDesPos sig ι (Sum.elim E P) use.inner hI.sort (Nest.marks decl.names .inr)
          (Nest.marks decl.names .inr) (innerNesting νs₁) (innerNesting νs₂)
          ((T'.body hI.inst).substLevels hI'.levelSubst) as₁'.toSubst as₂'.toSubst) :
      NestPos sig ι E use κ (.inst νs₁) (.inst νs₂) (.inst D qs ls₁ ps as₁)
        (.inst D qs ls₂ ps as₂)
  /-- Admissible instances of a data type of the signature at levels of the same values, whose sort
  `κ` bounds and no constructor of whose block has a nested field, whose fields hold related types
  at their positions, those of the nestings of the arguments and those of the block, at the sort of
  the block and at the arguments of the parameters that vary that are equal beside the uniform
  arguments `a₁` and `a₂`, among which those of the instances.
  The RFC asks neither that the instances be admissible nor the bound on the sort of the block. -/
  | data {α : Type} {E : α → Term 0 [] → Term 0 [] → Prop} {use : NestUse}
      {κ : Universe 0} {decl : TypeDeclaration} {D : Name}
      {T : DataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls₁ ls₂ : List (Level 0)} {ps : List Grade} {as₁ as₂ : InstanceArgs 0 [] decl.scope}
      {νs₁ νs₂ : List (Nest α)} (h : sig.HasDataType D decl T)
      (hI : decl.AsMany qs ls₁ ps)
      (hadm : decl.constraint hI.inst)
      (hls : Level.ListEquiv ls₁ ls₂) (hκ : hI.sort ≼ κ)
      (hdir : ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors,
        ∀ ν ∈ (c.fields hI.inst).nest decl.names, ∀ νs, ν ≠ .inst νs)
      (a₁ a₂ : InstanceArgs 0 [] decl.scope)
      (hctx : ValidCtx₀ sig ι
        ((decl.params hI.inst).atLevels fun x => (hI.levelSubst x).closedValue))
      (ha : EqSubst sig ι ((decl.params hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
        ((a₁.uniform decl.varying).withVarying (as₁.varying decl.varying)).toSubst
        ((a₂.uniform decl.varying).withVarying (as₂.varying decl.varying)).toSubst)
      (hS : ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors, ∀ bs₁ bs₂ : Args 0 [] decl.varyingParams,
        EqSubst sig ι ((decl.params hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
          ((a₁.uniform decl.varying).withVarying bs₁).toSubst
          ((a₂.uniform decl.varying).withVarying bs₂).toSubst →
        NestTelPos sig ι
          (Sum.elim E (decl.EqualInstances sig ι hI.toAsMany
            (fun x => (hI.levelSubst x).closedValue) as₁ as₂ a₁ a₂))
          use.inner hI.sort (Nest.marks decl.names .inr) (Nest.marks decl.names .inr)
          (innerNesting νs₁) (innerNesting νs₂)
          ((c.fields hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
          ((c.fieldSorts hI.inst).map (Universe.atLevels fun x => (hI.levelSubst x).closedValue))
          ((as₁.uniform decl.varying).withVarying bs₁).toSubst
          ((as₂.uniform decl.varying).withVarying bs₂).toSubst) :
      NestPos sig ι E use κ (.inst νs₁) (.inst νs₂) (.inst D qs ls₁ ps as₁)
        (.inst D qs ls₂ ps as₂)

/-- `held(E)[m₁, m₂; Λ₁, Λ₂]` at the sort `κ` for the destructors `d̄` at the closed substitutions
`θ₁` and `θ₂` of their scope, whose variables have the nestings `Λ₁` and `Λ₂` and whose types of the
block are marked by `m₁` and `m₂`: the arguments of each destructor are equal telescopes at the
sorts that it records, which the universe of the level of `κ` bounds, its result holds related types
at its positions, at equal arguments and at the sort that it records, which `κ` bounds, and the
destructors after it do at the abstractions for it that are equal when its result has no position,
or at any abstractions.
The RFC asks neither that the arguments be equal telescopes nor that the results be types of the
sorts that the destructors record.
The results with a position are read at the use of the destructors. -/
inductive NestDesPos (sig : Signature) (ι : Interpretation) :
    {α : Type} → (α → Term 0 [] → Term 0 [] → Prop) → NestUse → Universe 0 →
      (Name → Option α) → (Name → Option α) → {Γ : Scope} → Nesting α Γ → Nesting α Γ →
      {ns : List Name} →
      Destructors 0 Γ ns → Subst 0 [] Γ → Subst 0 [] Γ → Prop where
  /-- No destructor.
  RFC: `\mathsf{held}_\varepsilon` -/
  | nil {α : Type} {E : α → Term 0 [] → Term 0 [] → Prop} {use : NestUse}
      {κ : Universe 0} {m₁ m₂ : Name → Option α} {Γ : Scope} {ν₁ ν₂ : Nesting α Γ}
      {θ₁ θ₂ : Subst 0 [] Γ} :
      NestDesPos sig ι E use κ m₁ m₂ @ν₁ @ν₂ .nil @θ₁ @θ₂
  /-- A destructor whose result has no position: the results at equal arguments are equal in the
  sort that it records.
  RFC: `\mathsf{held}_|` -/
  | cons {α : Type} {E : α → Term 0 [] → Term 0 [] → Prop} {use : NestUse}
      {κ : Universe 0} {m₁ m₂ : Name → Option α} {Γ : Scope} {ν₁ ν₂ : Nesting α Γ} {d : Name}
      {ns : List Name} {ps : List Parameter} {p q : Grade} {Θ : Telescope 0 Γ ps}
      {κs : List (Universe 0)}
      {B : Term 0 (Γ.extend ps.length)} {ψ : ResultOwnership Grade ps.length}
      {κ₁ : Universe 0} {ς : Grade}
      {ds : Destructors 0 (.secondOrder ps ψ :: Γ) ns} {θ₁ θ₂ : Subst 0 [] Γ}
      (hν₁ : B.nest m₁ (Nesting.liftN ps.length @ν₁) = .plain)
      (hν₂ : B.nest m₂ (Nesting.liftN ps.length @ν₂) = .plain)
      (hΘ : ValidEqTelescopeSorts₀ sig ι ⟨.type, κ.level⟩ (Θ.subst θ₁) (Θ.subst θ₂) κs)
      (hκ : κ₁ ≼ κ)
      (hB : ∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append (Θ.subst θ₁)) τ₁ τ₂ →
        ValidEqTerm₀ sig ι (B.subst (Subst.append θ₁ τ₁)) (B.subst (Subst.append θ₂ τ₂))
          (.sort κ₁))
      (hG : ∀ f₁ f₂, (∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append (Θ.subst θ₁)) τ₁ τ₂ →
          ValidEqTerm₀ sig ι (f₁.subst τ₁) (f₂.subst τ₂) (B.subst (Subst.append θ₁ τ₁))) →
        NestDesPos sig ι E use κ m₁ m₂ (Nesting.lift (e := .secondOrder ps ψ) @ν₁)
          (Nesting.lift (e := .secondOrder ps ψ) @ν₂) ds
          (Subst.snoc (e := .secondOrder ps ψ) θ₁ f₁) (Subst.snoc (e := .secondOrder ps ψ) θ₂ f₂)) :
      NestDesPos sig ι E use κ m₁ m₂ @ν₁ @ν₂ (.cons (d := d) p q ς Θ κs B κ₁ ψ ds) @θ₁ @θ₂
  /-- A destructor whose result may have a position: the results at equal arguments are types of
  sorts of the quality of the sort that it records, and hold related types at this sort.
  RFC: `\mathsf{held}_\lambda` -/
  | nested {α : Type} {E : α → Term 0 [] → Term 0 [] → Prop} {use : NestUse}
      {κ : Universe 0} {m₁ m₂ : Name → Option α} {Γ : Scope} {ν₁ ν₂ : Nesting α Γ} {d : Name}
      {ns : List Name} {ps : List Parameter} {p q : Grade} {Θ : Telescope 0 Γ ps}
      {κs : List (Universe 0)}
      {B : Term 0 (Γ.extend ps.length)} {ψ : ResultOwnership Grade ps.length}
      {κ₁ : Universe 0} {ς : Grade}
      {ds : Destructors 0 (.secondOrder ps ψ :: Γ) ns} {θ₁ θ₂ : Subst 0 [] Γ}
      (hΘ : ValidEqTelescopeSorts₀ sig ι ⟨.type, κ.level⟩ (Θ.subst θ₁) (Θ.subst θ₂) κs)
      (hκ : κ₁ ≼ κ)
      (hκB : ∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append (Θ.subst θ₁)) τ₁ τ₂ →
        (∃ k, (B.subst (Subst.append θ₁ τ₁)).IsTypeOfSort sig κ₁.quality k) ∧
          ∃ k, (B.subst (Subst.append θ₂ τ₂)).IsTypeOfSort sig κ₁.quality k)
      (hB : ∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append (Θ.subst θ₁)) τ₁ τ₂ →
        NestPos sig ι E use κ₁ (B.nest m₁ (Nesting.liftN ps.length @ν₁))
          (B.nest m₂ (Nesting.liftN ps.length @ν₂))
          (B.subst (Subst.append θ₁ τ₁)) (B.subst (Subst.append θ₂ τ₂)))
      (hG : ∀ f₁ f₂, NestDesPos sig ι E use κ m₁ m₂ (Nesting.lift (e := .secondOrder ps ψ) @ν₁)
        (Nesting.lift (e := .secondOrder ps ψ) @ν₂) ds
        (Subst.snoc (e := .secondOrder ps ψ) θ₁ f₁) (Subst.snoc (e := .secondOrder ps ψ) θ₂ f₂)) :
      NestDesPos sig ι E use κ m₁ m₂ @ν₁ @ν₂ (.cons (d := d) p q ς Θ κs B κ₁ ψ ds) @θ₁ @θ₂

/-- `held(E)[m₁, m₂; Λ₁, Λ₂]` at the sort `κ` for the fields `Θ` of a constructor, which records the
sorts `κ̄`, at the closed substitutions `θ₁` and `θ₂` of their scope, whose variables have the
nestings `Λ₁` and `Λ₂` and whose types of the block are marked by `m₁` and `m₂`: the type of each
field holds related types at its positions, and the fields after it do at equal terms of it when it
has no position, or at any terms.
The RFC gives this relation neither the sort nor the sorts that the constructor records.
The types with a position are read at the use of the fields. -/
inductive NestTelPos (sig : Signature) (ι : Interpretation) :
    {α : Type} → (α → Term 0 [] → Term 0 [] → Prop) → NestUse → Universe 0 →
      (Name → Option α) → (Name → Option α) → {Γ : Scope} → Nesting α Γ → Nesting α Γ →
      {ps : List Parameter} →
      Telescope 0 Γ ps → List (Universe 0) → Subst 0 [] Γ → Subst 0 [] Γ → Prop where
  /-- No field.
  RFC: `\mathsf{held}_\varepsilon` -/
  | nil {α : Type} {E : α → Term 0 [] → Term 0 [] → Prop} {use : NestUse}
      {κ : Universe 0} {m₁ m₂ : Name → Option α} {Γ : Scope} {ν₁ ν₂ : Nesting α Γ}
      {θ₁ θ₂ : Subst 0 [] Γ} :
      NestTelPos sig ι E use κ m₁ m₂ @ν₁ @ν₂ .nil [] @θ₁ @θ₂
  /-- A field whose type has no position: its types are equal in the sort that it records, which `κ`
  bounds, and which is a universe when run time uses the field.
  The RFC does not ask that this sort be a universe.
  RFC: `\mathsf{held}_{\Theta,}` -/
  | cons {α : Type} {E : α → Term 0 [] → Term 0 [] → Prop} {use : NestUse}
      {κ : Universe 0} {m₁ m₂ : Name → Option α} {Γ : Scope} {ν₁ ν₂ : Nesting α Γ}
      {ps : List Parameter} {q : Grade} {p : Parameter}
      {A : Term 0 Γ} {Θ : Telescope 0 (.var :: Γ) ps} {κ₁ : Universe 0}
      {κs : List (Universe 0)} {θ₁ θ₂ : Subst 0 [] Γ}
      (hν₁ : A.nest m₁ @ν₁ = .plain) (hν₂ : A.nest m₂ @ν₂ = .plain)
      (hκ : κ₁ ≼ κ) (hA : ValidEqTerm₀ sig ι (A.subst θ₁) (A.subst θ₂) (.sort κ₁))
      (hu : p.usage ∉ Mode.oneOne.erased → κ₁.quality = .type)
      (hΘ : ∀ a₁ a₂, ValidEqTerm₀ sig ι a₁ a₂ (A.subst θ₁) →
        NestTelPos sig ι E use κ m₁ m₂ (Nesting.lift (e := .var) @ν₁)
          (Nesting.lift (e := .var) @ν₂) Θ κs (Subst.snoc (e := .var) θ₁ a₁)
          (Subst.snoc (e := .var) θ₂ a₂)) :
      NestTelPos sig ι E use κ m₁ m₂ @ν₁ @ν₂ (.cons q p A Θ) (κ₁ :: κs) @θ₁ @θ₂
  /-- A field whose type may have a position, which is read at the sort `κ`, since the type of the
  field is one of the types whose nesting the graph reads at the quality of `κ`, and which computes
  only to types of universes when run time uses the field.
  The RFC does not ask this of a field that run time uses.
  The Lean asks it of the two types themselves, which the clause does not relate to the sort that
  the constructor records.
  RFC: `\mathsf{held}_{\Theta\lambda}` -/
  | nested {α : Type} {E : α → Term 0 [] → Term 0 [] → Prop} {use : NestUse}
      {κ : Universe 0} {m₁ m₂ : Name → Option α} {Γ : Scope} {ν₁ ν₂ : Nesting α Γ}
      {ps : List Parameter} {q : Grade} {p : Parameter}
      {A : Term 0 Γ} {Θ : Telescope 0 (.var :: Γ) ps} {κ₁ : Universe 0}
      {κs : List (Universe 0)} {θ₁ θ₂ : Subst 0 [] Γ}
      (hA : NestPos sig ι E use κ (A.nest m₁ @ν₁) (A.nest m₂ @ν₂) (A.subst θ₁) (A.subst θ₂))
      (hu : p.usage ∉ Mode.oneOne.erased →
        (A.subst θ₁).ComputesToType sig ι ∧ (A.subst θ₂).ComputesToType sig ι)
      (hΘ : ∀ a₁ a₂,
        NestTelPos sig ι E use κ m₁ m₂ (Nesting.lift (e := .var) @ν₁)
          (Nesting.lift (e := .var) @ν₂) Θ κs (Subst.snoc (e := .var) θ₁ a₁)
          (Subst.snoc (e := .var) θ₂ a₂)) :
      NestTelPos sig ι E use κ m₁ m₂ @ν₁ @ν₂ (.cons q p A Θ) (κ₁ :: κs) @θ₁ @θ₂

end

/-- `Σ ⊨ d̄[θ₁] ≡ d̄[θ₂] : κ` for the destructors `d̄` of a codata type of a block: the destructors
at the closed substitutions `θ₁` and `θ₂` of their scope are equal in the sort `κ`, given the
relation `E` between the instances of the block, the relation `P` between the instances at the
positions of the results, the nestings of the results that `rs` gives and the destructors whose
results have a position of the parameters that `nested` gives.
The arguments of a destructor are equal telescopes at the sorts that it records, which the universe
of the level of `κ` bounds, while the RFC reads them in this universe alone.
The result of a destructor that is not recursive is a type of the sort that it records, which `κ`
bounds, and a recursive destructor records `κ`, whose results at equal arguments `P` relates.
The result of a nested destructor is, at equal arguments, the type of a nested field, as
`ValidEqFields₀` gives it, of the sort that it records, which `κ` bounds.
The destructors after a recursive or a nested destructor, or after one whose result has a position,
do not depend on it.
The Lean carries the closed substitutions of the scope of the destructors, as the equality of the
abstractions for them does.
RFC: `{\vDash}\bar d_{\kappa\varepsilon}`
RFC: `{\vDash}\bar d_{\kappa|}`
RFC: `{\vDash}\bar d_{\kappa\lambda}`
RFC: `{\vDash}\bar d_{\kappa\lambda\mathcal{D}}`
RFC: `{\vDash}\bar d_{\kappa\mathsf{rec}}` -/
def ValidEqDestructors₀ (sig : Signature) (ι : Interpretation) (κ : Universe 0)
    (E P : IndexRel (Term 0 [])) :
    {Γ : Scope} → {ns : List Name} → (Nat → Nest Name) → (Nat → Bool) →
      Destructors 0 Γ ns → Subst 0 [] Γ → Subst 0 [] Γ → Prop
  /- `(⊨d̄_κε)`. -/
  | _, _, _, _, .nil, _, _ => sig.Distinct
  | _, _ :: _, rs, nested, .cons (ps := ps) _ _ _ Θ κs B κ₁ ψ ds, θ₁, θ₂ =>
    ValidEqTelescopeSorts₀ sig ι ⟨.type, κ.level⟩ (Θ.subst θ₁) (Θ.subst θ₂) κs ∧
    match rs 0, nested 0 with
    /- `(⊨d̄_κ|)`. -/
    | .plain, false =>
      (κ₁ ≼ κ ∧ ∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append (Θ.subst θ₁)) τ₁ τ₂ →
        ValidEqTerm₀ sig ι (B.subst (Subst.append θ₁ τ₁)) (B.subst (Subst.append θ₂ τ₂))
          (.sort κ₁)) ∧
      ∀ f₁ f₂, (∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append (Θ.subst θ₁)) τ₁ τ₂ →
          ValidEqTerm₀ sig ι (f₁.subst τ₁) (f₂.subst τ₂) (B.subst (Subst.append θ₁ τ₁))) →
        ValidEqDestructors₀ sig ι κ E P (fun i => rs (i + 1))
          (fun i => nested (i + 1)) ds
          (Subst.snoc (e := .secondOrder ps ψ) θ₁ f₁) (Subst.snoc (e := .secondOrder ps ψ) θ₂ f₂)
    /- `(⊨d̄_κλ)`. -/
    | .plain, true =>
      (κ₁ ≼ κ ∧ ∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append (Θ.subst θ₁)) τ₁ τ₂ →
        ValidEqTerm₀ sig ι (B.subst (Subst.append θ₁ τ₁)) (B.subst (Subst.append θ₂ τ₂))
          (.sort κ₁)) ∧
      ∀ f₁ f₂, ValidEqDestructors₀ sig ι κ E P (fun i => rs (i + 1))
        (fun i => nested (i + 1)) ds
        (Subst.snoc (e := .secondOrder ps ψ) θ₁ f₁) (Subst.snoc (e := .secondOrder ps ψ) θ₂ f₂)
    /- `(⊨d̄_κrec)`. -/
    | .direct D, _ => κ₁ = κ ∧
      (∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append (Θ.subst θ₁)) τ₁ τ₂ →
        P D (B.subst (Subst.append θ₁ τ₁)) (B.subst (Subst.append θ₂ τ₂))) ∧
      ∀ f₁ f₂, ValidEqDestructors₀ sig ι κ E P (fun i => rs (i + 1))
        (fun i => nested (i + 1)) ds
        (Subst.snoc (e := .secondOrder ps ψ) θ₁ f₁) (Subst.snoc (e := .secondOrder ps ψ) θ₂ f₂)
    | .inst νs, _ => κ₁ ≼ κ ∧
      (∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append (Θ.subst θ₁)) τ₁ τ₂ →
        ((B.subst (Subst.append θ₁ τ₁)).IsTypeOfSort sig κ₁.quality κ₁.level.closedValue ∧
          (B.subst (Subst.append θ₂ τ₂)).IsTypeOfSort sig κ₁.quality κ₁.level.closedValue) ∧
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
        NestPos sig ι P .map κ₁ (.inst νs) (.inst νs) (B.subst (Subst.append θ₁ τ₁))
          (B.subst (Subst.append θ₂ τ₂))) ∧
      ∀ f₁ f₂, ValidEqDestructors₀ sig ι κ E P (fun i => rs (i + 1))
        (fun i => nested (i + 1)) ds
        (Subst.snoc (e := .secondOrder ps ψ) θ₁ f₁) (Subst.snoc (e := .secondOrder ps ψ) θ₂ f₂)

/-- `Σ ⊨ Θ₁ ≡ Θ₂ : κ̄ ≼ κ` for the fields of two constructors of a block: the fields, whose
nestings `rs` gives, are equal, each at its sort of `κ̄`, the sorts that the constructor records,
which the sort `κ` of the block bounds.
The RFC reads each of them in some sort that `κ` bounds, and does not read the recorded ones.
A field without position is a type of the sort that it records.
A recursive field records `κ` and is, at each side, an instance of a type of the block, which the
relation `P` between the instances at the positions relates to the other.
A nested field is, at each side, a type of the sort that it records, which the RFC does not ask.
It has the same equality at both sides whatever the relations given at its positions at each side,
provided that they are the same at two instances that the relation `E` between the instances of the
block relates and at two instances equal up to the values of their levels, and holds at its
positions, at each side, instances that `P` relates to those of the other side, read at the use
`field`, since the head of its type may be an instance of a recursive codata type.
The RFC also asks that it be equal at both sides when the instances that `P` relates are equal,
which `NestPos.validEqTerm` proves from the rest of the clause.
The relations need not be the same at both sides, so that one of them may be empty off the support
of `E`.
The fields after a recursive or a nested field do not depend on it.
The meaning reads the grade of a field that is not recursive only to ask, when run time uses the
field, that the sort that it records be a universe.
RFC: `{\vDash}\mathsf{fields}_\varepsilon`
RFC: `{\vDash}\mathsf{fields}_{,}`
RFC: `{\vDash}\mathsf{fields}_{\mathsf{rec}}`
RFC: `{\vDash}\mathsf{fields}_\lambda` -/
def ValidEqFields₀ (sig : Signature) (ι : Interpretation) (κ : Universe 0)
    (E P : IndexRel (Term 0 [])) :
    {ps : List Parameter} → (Nat → Nest Name) → Telescope 0 [] ps → Telescope 0 [] ps →
      List (Universe 0) → Prop
  /- `(⊨fields_ε)`. -/
  | [], _, .nil, .nil, [] => sig.Distinct
  | p :: _, rs, .cons _ _ A₁ Θ₁, .cons _ _ A₂ Θ₂, κ₁ :: κs =>
    match rs 0 with
    /- `(⊨fields_,)`. -/
    | .plain => κ₁ ≼ κ ∧ ValidEqTerm₀ sig ι A₁ A₂ (.sort κ₁) ∧
      (p.usage ∉ Mode.oneOne.erased → κ₁.quality = .type) ∧
      ∀ v₁ v₂, ValidEqTerm₀ sig ι v₁ v₂ A₁ →
        ValidEqFields₀ sig ι κ E P (fun i => rs (i + 1))
          (Θ₁.subst₀ (Subst₀.single v₁)) (Θ₂.subst₀ (Subst₀.single v₂)) κs
    /- `(⊨fields_rec)`. -/
    | .direct D => κ₁ = κ ∧ P D A₁ A₂ ∧
      ∀ v₁ v₂, ValidEqFields₀ sig ι κ E P (fun i => rs (i + 1))
        (Θ₁.subst₀ (Subst₀.single v₁)) (Θ₂.subst₀ (Subst₀.single v₂)) κs
    /- `(⊨fields_λ)`. -/
    | .inst νs => κ₁ ≼ κ ∧
      (A₁.IsTypeOfSort sig κ₁.quality κ₁.level.closedValue ∧
        A₂.IsTypeOfSort sig κ₁.quality κ₁.level.closedValue) ∧
      (∀ R₁ R₂ : Name → NestLeaf, (∀ D, Term.LevelInvariant (R₁ D)) →
        (∀ D, Term.LevelInvariant (R₂ D)) →
        (∀ D B₁ B₂, E D B₁ B₂ → ∀ t u, R₁ D B₁ t u ↔ R₂ D B₂ t u) →
        ∃ F, NestRel sig ι κ.level.closedValue (fun m _ => levelRel sig ι m) κ.quality
            (Nest.map R₁ (.inst νs)) A₁ F ∧
          NestRel sig ι κ.level.closedValue (fun m _ => levelRel sig ι m) κ.quality
            (Nest.map R₂ (.inst νs)) A₂ F) ∧
      (κ.quality = .type → ∀ (P : Program) (Q₁ Q₂ : Name → RunNestLeaf),
        (∀ D, Term.LevelInvariant (Q₁ D)) → (∀ D, Term.LevelInvariant (Q₂ D)) →
        (∀ D B₁ B₂, E D B₁ B₂ → ∀ H t a, Q₁ D B₁ H t a ↔ Q₂ D B₂ H t a) → ∃ R,
        RunNestRel sig ι P κ.level.closedValue (fun m _ => levelRel sig ι m)
          (Nest.map Q₁ (.inst νs)) A₁ R ∧
        RunNestRel sig ι P κ.level.closedValue (fun m _ => levelRel sig ι m)
          (Nest.map Q₂ (.inst νs)) A₂ R) ∧
      NestPos sig ι P .field κ₁ (.inst νs) (.inst νs) A₁ A₂ ∧
      (p.usage ∉ Mode.oneOne.erased → κ₁.quality = .type) ∧
      ∀ v₁ v₂, ValidEqFields₀ sig ι κ E P (fun i => rs (i + 1))
        (Θ₁.subst₀ (Subst₀.single v₁)) (Θ₂.subst₀ (Subst₀.single v₂)) κs
  | [], _, .nil, .nil, _ :: _ => False
  | _ :: _, _, .cons .., .cons .., [] => False

/-- The relation between the closed instances of the types of a block that the instances `inst`
give at two equal substitutions of the context `ctx`, up to the values of their levels.
RFC: `\mathcal{I}_\Delta` -/
def Context.instanceRel (sig : Signature) (ι : Interpretation) {Γ : Scope} (ctx : Context 0 Γ)
    (inst : Name → Term 0 Γ) : IndexRel (Term 0 []) :=
  fun D B₁ B₂ => ∃ σ₁ σ₂, EqSubst sig ι ctx σ₁ σ₂ ∧ Term.LevelEquiv ((inst D).subst σ₁) B₁ ∧
    Term.LevelEquiv ((inst D).subst σ₂) B₂

/-- The closed types `A` and `B` are instances of the same declared type, at the same sorts and
grades, at levels of the same values, whose arguments before the last `n` are equal up to the values
of their levels: instances at the same uniform arguments when their last `n` parameters vary. -/
def Term.UniformEquiv (n : Nat) (A B : Term 0 []) : Prop :=
  ∃ (Δ : Scope) (D : Name) (qs : List Quality) (ls₁ ls₂ : List (Level 0)) (ps : List Grade)
    (as₁ as₂ : InstanceArgs 0 [] (Δ.extend n)),
    A = .inst D qs ls₁ ps as₁ ∧ B = .inst D qs ls₂ ps as₂ ∧ Level.ListEquiv ls₁ ls₂ ∧
      InstanceArgs.LevelEquiv (as₁.uniform n) (as₂.uniform n)

/-- The relation between the closed instances of the types of a block at the positions of the fields
at the substitutions `σ₁` and `σ₂` of the context `ctx`: those that `ctx.instanceRel inst` relates
and whose uniform arguments, before the last `n`, are those of the instances `inst` at `σ₁` and at
`σ₂`, since a recursive or a nested field passes the uniform parameters unchanged.
RFC: `\mathcal{I}_{\Delta\theta}` -/
def Context.positionRel (sig : Signature) (ι : Interpretation) {Γ : Scope} (ctx : Context 0 Γ)
    (inst : Name → Term 0 Γ) (n : Nat) (σ₁ σ₂ : Subst 0 [] Γ) : IndexRel (Term 0 []) :=
  fun D B₁ B₂ => ctx.instanceRel sig ι inst D B₁ B₂ ∧
    Term.UniformEquiv n ((inst D).subst σ₁) B₁ ∧ Term.UniformEquiv n ((inst D).subst σ₂) B₂

/-- `Σ; Γ ⊨_𝒟 d̄ : κ` for the destructors of a codata type, at levels without variables, in the
context `Γ` of the parameters `params` extended by the destructors before them, where `ā` are the
parameters themselves, so that the results of the recursive destructors are at the positions that
`Context.positionRel` gives over the parameters, at the substitutions of the context.
The Lean carries the parameters themselves as the arguments `ā` of the parameters in the scope of
the destructors, as the typing of the destructors does.
RFC: `{\vDash}\Gamma_{\bar d}` -/
def ValidDestructorsΓ (sig : Signature) (ι : Interpretation) {Γ Δ : Scope} {ns : List Name}
    (ctx : Context 0 Γ) (params : Context 0 Δ) (inst : Name → Term 0 Δ)
    (as : InstanceArgs 0 Γ Δ) (n : Nat) (rs : Nat → Nest Name)
    (nested : Nat → Bool) (ds : Destructors 0 Γ ns) (κ : Universe 0) : Prop :=
  ValidCtx₀ sig ι ctx ∧
    ∀ σ₁ σ₂, EqSubst sig ι ctx σ₁ σ₂ → ValidEqDestructors₀ sig ι κ
      (params.instanceRel sig ι inst)
      (params.positionRel sig ι inst n (as.subst σ₁).toSubst (as.subst σ₂).toSubst) rs nested ds
      σ₁ σ₂

/-- `Σ; Γ ⊨ Θ : κ̄ ≼ κ` for the fields of a constructor, at levels without variables, in the context
`Γ` of the parameters `params` extended by the fields before them, where `ā` are the parameters
themselves, so that the instances `inst D` of the types of the block, over the parameters, and the
relations between the instances read the parameters at the substitutions of the context.
The Lean carries the parameters themselves as the arguments `ā` of the parameters in the scope of
the fields, as the typing of the fields does.
RFC: `{\vDash}\Gamma_{\mathsf{fields}}` -/
def ValidFieldsΓ (sig : Signature) (ι : Interpretation) {Γ Δ : Scope} {ps : List Parameter}
    (ctx : Context 0 Γ) (params : Context 0 Δ) (inst : Name → Term 0 Δ)
    (as : InstanceArgs 0 Γ Δ) (n : Nat) (rs : Nat → Nest Name) (Θ : Telescope 0 Γ ps)
    (κs : List (Universe 0)) (κ : Universe 0) : Prop :=
  ValidCtx₀ sig ι ctx ∧
    ∀ σ₁ σ₂, EqSubst sig ι ctx σ₁ σ₂ → ValidEqFields₀ sig ι κ
      (params.instanceRel sig ι inst)
      (params.positionRel sig ι inst n (as.subst σ₁).toSubst (as.subst σ₂).toSubst) rs
      (Θ.subst σ₁) (Θ.subst σ₂) κs

/-! ## Level Variables

A hypothetical judgment holds when it holds at every value of its level variables, `(⊨_η)`. -/

/-- `(⊨_η)`: `Σ ⊨ Γ`, for every value of the level variables.
RFC: `\vDash_\eta` -/
def ValidCtx (sig : Signature) (ι : Interpretation) {k : Nat} {Γ : Scope} (ctx : Context k Γ) :
    Prop :=
  ∀ ρ, ValidCtx₀ sig ι (ctx.atLevels ρ)

/-- `(⊨_η)`: `Σ; Γ ⊨ A ≡ B`, for every value of the level variables.
RFC: `\vDash_\eta` -/
def ValidEqType (sig : Signature) (ι : Interpretation) {k : Nat} {Γ : Scope} (ctx : Context k Γ)
    (A B : Term k Γ) : Prop :=
  ∀ ρ, ValidEqTypeΓ sig ι (ctx.atLevels ρ) (A.atLevels ρ) (B.atLevels ρ)

/-- `(⊨_η)`: `Σ; Γ ⊨ A`, for every value of the level variables.
RFC: `\vDash_\eta` -/
def ValidType (sig : Signature) (ι : Interpretation) {k : Nat} {Γ : Scope} (ctx : Context k Γ)
    (A : Term k Γ) : Prop :=
  ∀ ρ, ValidTypeΓ sig ι (ctx.atLevels ρ) (A.atLevels ρ)

/-- `(⊨_η)`: `Σ; Γ ⊨ t ≡ u : A`, for every value of the level variables.
RFC: `\vDash_\eta` -/
def ValidEqTerm (sig : Signature) (ι : Interpretation) {k : Nat} {Γ : Scope} (ctx : Context k Γ)
    (t u A : Term k Γ) : Prop :=
  ∀ ρ, ValidEqTermΓ sig ι (ctx.atLevels ρ) (t.atLevels ρ) (u.atLevels ρ) (A.atLevels ρ)

/-- `(⊨_η)`: `Σ; Γ ⊨ t : A`, for every value of the level variables.
RFC: `\vDash_\eta` -/
def ValidTerm (sig : Signature) (ι : Interpretation) {k : Nat} {Γ : Scope} (ctx : Context k Γ)
    (t A : Term k Γ) : Prop :=
  ∀ ρ, ValidTermΓ sig ι (ctx.atLevels ρ) (t.atLevels ρ) (A.atLevels ρ)

/-- `(⊨_η)`: `Σ; Γ ⊨ t̄ ≡ ū : Θ`, for every value of the level variables.
RFC: `\vDash_\eta` -/
def ValidEqArgs (sig : Signature) (ι : Interpretation) {k : Nat} {Γ : Scope} {ps : List Parameter}
    (ctx : Context k Γ) (ts us : Args k Γ ps) (Θ : Telescope k Γ ps) : Prop :=
  ∀ ρ, ValidEqArgsΓ sig ι (ctx.atLevels ρ) (ts.atLevels ρ) (us.atLevels ρ) (Θ.atLevels ρ)

/-- `(⊨_η)`: `Σ; Γ ⊨ t̄ : Θ`, for every value of the level variables.
RFC: `\vDash_\eta` -/
def ValidArgs (sig : Signature) (ι : Interpretation) {k : Nat} {Γ : Scope} {ps : List Parameter}
    (ctx : Context k Γ) (ts : Args k Γ ps) (Θ : Telescope k Γ ps) : Prop :=
  ∀ ρ, ValidArgsΓ sig ι (ctx.atLevels ρ) (ts.atLevels ρ) (Θ.atLevels ρ)

/-- `(⊨_η)`: `Σ; Γ ⊨ ā₁ ≡ ā₂ : Δ`, for every value of the level variables.
RFC: `\vDash_\eta` -/
def ValidEqInstanceArgs (sig : Signature) (ι : Interpretation) {k : Nat} {Γ Δ : Scope}
    (ctx : Context k Γ) (as₁ as₂ : InstanceArgs k Γ Δ) (params : Context k Δ) : Prop :=
  ∀ ρ, ValidEqInstanceArgsΓ sig ι (ctx.atLevels ρ) (as₁.atLevels ρ) (as₂.atLevels ρ)
    (params.atLevels ρ)

/-- `(⊨_η)`: `Σ; Γ ⊨ ā : Δ`, for every value of the level variables.
RFC: `\vDash_\eta` -/
def ValidInstanceArgs (sig : Signature) (ι : Interpretation) {k : Nat} {Γ Δ : Scope}
    (ctx : Context k Γ) (as : InstanceArgs k Γ Δ) (params : Context k Δ) : Prop :=
  ∀ ρ, ValidInstanceArgsΓ sig ι (ctx.atLevels ρ) (as.atLevels ρ) (params.atLevels ρ)

/-- `(⊨_η)`: `Σ; Γ ⊨ Θ₁ ≡ Θ₂ : κ`, for every value of the level variables.
RFC: `\vDash_\eta` -/
def ValidEqTelescope (sig : Signature) (ι : Interpretation) {k : Nat} {Γ : Scope}
    {ps : List Parameter} (ctx : Context k Γ) (Θ₁ Θ₂ : Telescope k Γ ps) (κ : Universe k) : Prop :=
  ∀ ρ, ValidEqTelescopeΓ sig ι (ctx.atLevels ρ) (Θ₁.atLevels ρ) (Θ₂.atLevels ρ) (κ.atLevels ρ)

/-- `(⊨_η)`: `Σ; Γ ⊨ Θ : κ`, for every value of the level variables.
RFC: `\vDash_\eta` -/
def ValidTelescope (sig : Signature) (ι : Interpretation) {k : Nat} {Γ : Scope}
    {ps : List Parameter} (ctx : Context k Γ) (Θ : Telescope k Γ ps) (κ : Universe k) : Prop :=
  ∀ ρ, ValidTelescopeΓ sig ι (ctx.atLevels ρ) (Θ.atLevels ρ) (κ.atLevels ρ)

/-- `(⊨_η)`: `Σ; Γ ⊨_𝒟 d̄ : κ` for the destructors of a codata type, for every value of the level
variables.
RFC: `\vDash_\eta` -/
def ValidDestructors (sig : Signature) (ι : Interpretation) {k : Nat} {Γ Δ : Scope}
    {ns : List Name} (ctx : Context k Γ) (params : Context k Δ) (inst : Name → Term k Δ)
    (as : InstanceArgs k Γ Δ) (n : Nat) (rs : Nat → Nest Name)
    (nested : Nat → Bool) (ds : Destructors k Γ ns) (κ : Universe k) : Prop :=
  ∀ ρ, ValidDestructorsΓ sig ι (ctx.atLevels ρ) (params.atLevels ρ) (fun D => (inst D).atLevels ρ)
    (as.atLevels ρ) n rs nested (ds.atLevels ρ) (κ.atLevels ρ)

/-- `(⊨_η)`: `Σ; Γ ⊨ Θ : κ̄ ≼ κ` for the fields of a constructor, for every value of the level
variables.
RFC: `\vDash_\eta` -/
def ValidFields (sig : Signature) (ι : Interpretation) {k : Nat} {Γ Δ : Scope}
    {ps : List Parameter} (ctx : Context k Γ) (params : Context k Δ)
    (inst : Name → Term k Δ) (as : InstanceArgs k Γ Δ) (n : Nat) (rs : Nat → Nest Name)
    (Θ : Telescope k Γ ps) (κs : List (Universe k)) (κ : Universe k) : Prop :=
  ∀ ρ, ValidFieldsΓ sig ι (ctx.atLevels ρ) (params.atLevels ρ) (fun D => (inst D).atLevels ρ)
    (as.atLevels ρ) n rs (Θ.atLevels ρ) (κs.map (Universe.atLevels ρ)) (κ.atLevels ρ)

/-! ## Signatures and Entries

A signature is meaningful when its names are distinct and each of its entries is meaningful in the
whole signature. -/

/-- `Σ ⊨ 𝒟`: the type declaration `𝒟` is meaningful in the signature `Σ`, by `(⊨data)` for a block
of data types and by `(⊨codata)` for a block of codata types.
Outside the relations of run time, the meaning reads of the grades only whether run time uses a
field that is not recursive or an argument of a destructor, to ask that its type compute only to
types of sorts of the quality `type`.
The names of the constructors and of the destructors, distinct, are those of the signature.
The Lean also asks that the context of the parameters be meaningful, which the relation between the
instances of the block that its graph reads needs to be a partial equivalence relation, even for a
block without constructor.
RFC: `{\vDash}\mathsf{data}`
RFC: `{\vDash}\mathsf{codata}` -/
def ValidTypeDeclaration (sig : Signature) (ι : Interpretation) (decl : TypeDeclaration) : Prop :=
  match decl.body with
  | .data Ts => ∀ I, decl.constraint I → ValidCtx sig ι (decl.params I) ∧
      ∀ T ∈ Ts, ∀ c ∈ T.constructors,
        ValidFields sig ι (decl.params I) (decl.params I)
          (fun D => decl.blockInstance I D (.identity decl.scope)) (.identity decl.scope)
          decl.varying ((c.fields I).nestAt decl.names) (c.fields I) (c.fieldSorts I) (decl.sort I)
  | .codata Ts => ∀ I, decl.constraint I → ValidCtx sig ι (decl.params I) ∧ ∀ T ∈ Ts,
      ValidDestructors sig ι (decl.params I) (decl.params I)
        (fun D => decl.blockInstance I D (.identity decl.scope)) (.identity decl.scope)
        decl.varying ((T.body I).nestAt decl.names)
        ((T.body I).nestedAt (Nesting.ofPositive T.positive)) (T.body I) (decl.sort I)

/-- `Σ ⊨ ℰ`: the entry `ℰ` is meaningful in the signature `Σ`. -/
def ValidEntry (sig : Signature) (ι : Interpretation) : Entry → Prop
  | .typeDeclaration decl => ValidTypeDeclaration sig ι decl
  | .constantDefinition d => ValidConstantDefinition sig ι d
  | .constantDeclaration c => ValidConstantDeclaration sig ι c

/-- `⊨ Σ`: the signature `Σ` is meaningful.
RFC: `{\vDash}\mathsf{sig}` -/
def ValidSig (ι : Interpretation) (sig : Signature) : Prop :=
  sig.Distinct ∧ ∀ e ∈ sig, ValidEntry sig ι e

/-- The relations of the sorts of a level are unique, and the equalities that they give are partial
equivalence relations. -/
structure LevelRel.IsPer (L : LevelRel) : Prop where
  /-- The equality of the terms of a type of `U_n` is a partial equivalence relation. -/
  univ_isPer {v : Term 0 []} {R : TermRel} : L.univ v R → Sic.Math.IsPer R
  /-- `ty(U_n)` gives a type a unique equality of its terms. -/
  univ_unique {v : Term 0 []} {R R' : TermRel} : L.univ v R → L.univ v R' → ∀ t u, R t u ↔ R' t u
  /-- `ty(Ω_n)` gives a proposition a unique truth. -/
  prop_unique {v : Term 0 []} {b b' : Prop} : L.prop v b → L.prop v b' → (b ↔ b')
  /-- `rt(U_n)` gives a type a unique relation of run time. -/
  run_unique {P : Program} {v : Term 0 []} {R R' : RunRel} : L.run P v R → L.run P v R' →
    ∀ H t a, R H t a ↔ R' H t a

end Sic.Core
