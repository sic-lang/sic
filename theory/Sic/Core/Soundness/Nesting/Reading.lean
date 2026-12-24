module

public import Sic.Core.Soundness.Nesting.Substitutions
public import Sic.Core.Soundness.Nesting.Varying
public import Sic.Core.Soundness.Signature
public import Sic.Core.Typing
import Sic.Core.Meaning.Judgments
import Sic.Core.Nesting.Reaches
import Sic.Core.Positivity.Nesting
import Sic.Core.Positivity.Reflection
import Sic.Core.Positivity.Substitution
import Sic.Core.Soundness.Levels
import Sic.Core.Soundness.Nesting.BlockVariables
import Sic.Core.Soundness.Recursors.Nested
import Sic.Core.Soundness.Rules
import Sic.Core.Soundness.Substitution
import Sic.Core.Typing.Induction
import Sic.Core.Typing.Inversion
import Sic.Core.Typing.Presuppositions
import Sic.Core.Typing.Signature

/-!
# Types Read at Their Nestings

This module states what the two graphs of the nestings of annex 21 of RFC 36 share, that of the
equality and that of run time.
A type that is strictly positive in variables, as annex 15 says it, is read by each graph at any
closed types given for these variables, when the graph reads them at their nestings.
The properties are stated of a reading `rd`, which is either graph.

The destructors after a destructor whose result has a position are typed in its context, and are
those of the declaration renamed, which the strict positivity reads renamed.
The properties are stated of a type or of destructors renamed, the substitutions and the nestings
being those of the scope that the renaming reaches, so that no property of a renamed term has to be
moved back to the term.

ADE have no declared types, and no nesting.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

section

variable {sig : Signature} {ι : Interpretation}

/-! ## Soundness of the Typing

The soundness of the typing is a hypothesis of the properties that read the judgments typed in the
signatures before. -/

/-- The soundness of the typing of the judgments that the nested types read, in the signatures whose
entries the signature `Σ` gives their meaning.
The properties of the nested types take it as a hypothesis, since the soundness of the typing, which
proves it, is proved from them. -/
structure TypingSound (sig : Signature) (ι : Interpretation) : Prop where
  /-- A typing. -/
  hasType : ∀ {sigT : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ} {t A : Term k Γ},
    sig.ValidEntries ι sigT → HasType sigT ctx t A → ValidTerm sig ι ctx t A
  /-- A telescope in a sort. -/
  wfTelescope : ∀ {sigT : Signature} {k : Nat} {Γ : Scope} {ps : List Parameter}
    {ctx : Context k Γ} {Θ : Telescope k Γ ps} {κ : Universe k},
    sig.ValidEntries ι sigT → WfTelescope sigT ctx Θ κ → ValidTelescope sig ι ctx Θ κ
  /-- Arguments of a telescope. -/
  hasArgs : ∀ {sigT : Signature} {k : Nat} {Γ : Scope} {ps : List Parameter} {ctx : Context k Γ}
    {ts : Args k Γ ps} {Θ : Telescope k Γ ps},
    sig.ValidEntries ι sigT → HasArgs sigT ctx ts Θ → ValidArgs sig ι ctx ts Θ
  /-- Arguments of an instance. -/
  hasInstanceArgs : ∀ {sigT : Signature} {k : Nat} {Γ Δ : Scope} {ctx : Context k Γ}
    {as : InstanceArgs k Γ Δ} {params : Context k Δ},
    sig.ValidEntries ι sigT → HasInstanceArgs sigT ctx as params →
      ValidInstanceArgs sig ι ctx as params

/-! ## Nested Types of a Signature

A type whose nesting has a position is a variable with a position, read as given, or an instance of
a declared type whose arguments have positions, which each graph reads by its own clause. -/

/-- The parameters in which the strict positivity of a type of the use, inside a block `decl`, reads
that the declared type at its head is strictly positive, by their positions: those at which this
type has a map, for the result of a nested destructor, those at which it may be at the head of the
type of a nested field, and those of the types that a nested field may hold below its head. -/
def NestUse.marks : NestUse → Signature → TypeDeclaration → Name → Nat → Prop
  | .map, sig, decl => sig.MapsIn decl
  | .field, sig, _ => sig.RecursiveAt
  | .below, sig, decl => sig.PositiveIn decl

theorem NestUse.inner_inner (use : NestUse) : use.inner.inner = use.inner := by
  cases use <;> rfl

/-- The type at the head of a type of the use, declared before the block, has a map at the
parameters that the use marks. -/
theorem NestUse.hasMapAt_of_marks {sig : Signature} (hd : sig.Distinct) {decl : TypeDeclaration}
    {D : Name} (hD : D ∉ decl.names) {i : Nat} :
    (use : NestUse) → use.marks sig decl D i → sig.HasMapAt D i
  | .map, h => h.resolve_left fun h => hD h.mem_names
  | .field, h => h.hasMapAt hd
  | .below, h => (h.recursiveAt hd hD).hasMapAt hd

/-- The type at the head of a type of a use that no map resumes, declared before the block, may be
at the head of the type of a nested field at the parameters that the use marks. -/
theorem NestUse.recursiveAt_of_marks {sig : Signature} (hd : sig.Distinct) {decl : TypeDeclaration}
    {D : Name} (hD : D ∉ decl.names) {i : Nat} :
    {use : NestUse} → use ≠ .map → use.marks sig decl D i → sig.RecursiveAt D i
  | .map, hu, _ => absurd rfl hu
  | .field, _, h => h
  | .below, _, h => h.recursiveAt hd hD

theorem NestUse.mapsIn_of_inner {sig : Signature} (hd : sig.Distinct) {decl : TypeDeclaration}
    {D : Name} {i : Nat} :
    (use : NestUse) → use.inner.marks sig decl D i → sig.MapsIn decl D i
  | .map, h => h
  | .field, h | .below, h => h.mapsIn hd

theorem Signature.PositiveIn.inner {sig : Signature} (hd : sig.Distinct) {decl : TypeDeclaration}
    {D : Name} {i : Nat} (h : sig.PositiveIn decl D i) :
    (use : NestUse) → use.inner.marks sig decl D i
  | .map => h.mapsIn hd
  | .field | .below => h

/-- The types typed in the signature `Σ_T` and strictly positive in the variables with a position,
at the marks `marks`, are read by `rd` at their nestings, at the second pair of two pairs of
substitutions, when they are read without position at the first pair, whose substitutions of the
context are equal.
The marks are those of a block `𝒟` whose names are fresh. -/
def ReadsNested {α I : Type} (sig : Signature) (ι : Interpretation) (tie : Bool)
    (rd : I → Nest α → Nest α → Term 0 [] → Term 0 [] → Prop) (sigT : Signature)
    (marks : TypeDeclaration → Name → Nat → Prop) : Prop :=
  ∀ {k : Nat} {Γ : Scope} {ctx : Context k Γ} {A T : Term k Γ}, HasType sigT ctx A T →
    ∀ (decl : TypeDeclaration), (∀ e ∈ sigT, ∀ D ∈ decl.names, D ∉ e.names) →
    ∀ (ρ : Fin k → Nat) {Γ' : Scope} (β : Ren Γ' Γ) {ν₁ ν₂ : Nesting α Γ'}
      {σ₁ σ₂ σ₁' σ₂' : Subst 0 [] Γ'},
      (∀ (e : Scope.Entry) (x : Var Γ' e), (ν₁ x).isPlain = false →
        Term.Positive (marks decl) x (A.rename β)) →
      EqSubst sig ι (ctx.atLevels ρ) (fun x => σ₁ (β x)) (fun x => σ₂ (β x)) →
      NestSubst sig ι tie rd (ctx.atLevels ρ) @β @ν₁ @ν₂ @σ₁ @σ₂ @σ₁' @σ₂' → ∀ s,
      rd s .plain .plain (((A.rename β).atLevels ρ).subst σ₁)
        (((A.rename β).atLevels ρ).subst σ₂) →
      rd s ((A.rename β).nest (fun _ => none) @ν₁)
        ((A.rename β).nest (fun _ => none) @ν₂) (((A.rename β).atLevels ρ).subst σ₁')
        (((A.rename β).atLevels ρ).subst σ₂')

/-- The clause of the instances of a reading `rd` at the head reading `rdH`, at the marks `heads` of
the head types and at the marks `marks` of the types in the arguments: an instance of a declared
type, typed in the signature `Σ_T`, whose arguments are strictly positive in the variables with a
position, at the parameters that `heads` marks, and one of whose arguments has a position, is read
by `rdH` at its nesting, at the second pair of two pairs of substitutions, when it is read by `rd`
without position at the first pair, and when its arguments give the parameters of the type two pairs
of substitutions, read by `rd` at the nestings of the arguments. -/
def ReadsHeads {α I : Type} (sig : Signature) (ι : Interpretation) (tie : Bool)
    (rd rdH : I → Nest α → Nest α → Term 0 [] → Term 0 [] → Prop) (sigT : Signature)
    (marks heads : TypeDeclaration → Name → Nat → Prop) : Prop :=
  ∀ {k : Nat} {Γ Δ : Scope} {ctx : Context k Γ} {D : Name} {qs : List Quality}
    {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ Δ} {T : Term k Γ},
    HasType sigT ctx (.inst D qs ls ps as) T →
    ∀ (decl : TypeDeclaration), (∀ e ∈ sigT, ∀ D ∈ decl.names, D ∉ e.names) →
    ∀ (ρ : Fin k → Nat) {Γ' : Scope} (β : Ren Γ' Γ) {ν₁ ν₂ : Nesting α Γ'}
      {σ₁ σ₂ σ₁' σ₂' : Subst 0 [] Γ'},
      (∀ (e : Scope.Entry) (x : Var Γ' e), (ν₁ x).isPlain = false →
        InstanceArgs.Positive (marks decl) (heads decl D) x (as.rename β)) →
      EqSubst sig ι (ctx.atLevels ρ) (fun x => σ₁ (β x)) (fun x => σ₂ (β x)) →
      (∀ {e : Scope.Entry} (x : Var Γ' e), (ν₁ x).isPlain = (ν₂ x).isPlain) →
      (∀ {params : Context k Δ}, HasInstanceArgs sigT ctx as params →
        NestSubst sig ι tie rd (params.atLevels ρ) (fun x => x)
          (Nesting.ofArgs ((as.rename β).nest (fun _ => none) @ν₁))
          (Nesting.ofArgs ((as.rename β).nest (fun _ => none) @ν₂))
          (((as.rename β).atLevels ρ).subst σ₁).toSubst
          (((as.rename β).atLevels ρ).subst σ₂).toSubst
          (((as.rename β).atLevels ρ).subst σ₁').toSubst
          (((as.rename β).atLevels ρ).subst σ₂').toSubst) →
      (((Term.inst D qs ls ps as).rename β).nest (fun _ => none) @ν₁).isPlain = false → ∀ s,
      rd s .plain .plain ((((Term.inst D qs ls ps as).rename β).atLevels ρ).subst σ₁)
        ((((Term.inst D qs ls ps as).rename β).atLevels ρ).subst σ₂) →
      rdH s (((Term.inst D qs ls ps as).rename β).nest (fun _ => none) @ν₁)
        (((Term.inst D qs ls ps as).rename β).nest (fun _ => none) @ν₂)
        ((((Term.inst D qs ls ps as).rename β).atLevels ρ).subst σ₁')
        ((((Term.inst D qs ls ps as).rename β).atLevels ρ).subst σ₂')

/-- The clause of the instances of a reading `rd` at the marks `marks`: an instance of a declared
type, typed in the signature `Σ_T`, whose arguments are strictly positive in the variables with a
position, and one of whose arguments has a position, is read by `rd` at its nesting, at the second
pair of two pairs of substitutions, when it is read without position at the first pair, and when its
arguments give the parameters of the type two pairs of substitutions, at the nestings of the
arguments. -/
def ReadsInstances {α I : Type} (sig : Signature) (ι : Interpretation) (tie : Bool)
    (rd : I → Nest α → Nest α → Term 0 [] → Term 0 [] → Prop) (sigT : Signature)
    (marks : TypeDeclaration → Name → Nat → Prop) : Prop :=
  ReadsHeads sig ι tie rd rd sigT marks marks

section

variable {α I : Type} {tie : Bool} {rd : I → Nest α → Nest α → Term 0 [] → Term 0 [] → Prop}

/-! ## Readings

A reading has a clause for a destructor whose result has no position and one for a destructor whose
result has a position. -/

/-- The destructors of a codata type, read at two marks of the types of its block, at two nestings
of their scope and at two closed substitutions, with one relation. -/
abbrev Reading.Codata (α I : Type) : Type :=
  I → (Name → Option α) → (Name → Option α) → {Γ : Scope} → {ns : List Name} →
    Nesting α Γ → Nesting α Γ → Destructors 0 Γ ns → Subst 0 [] Γ → Subst 0 [] Γ → Prop

/-- The clause of a reading for a destructor whose result has no position, for the property `dr` of
the destructors and the sorts `ok` of the reading. -/
def Reading.PlainHead (sig : Signature) (ι : Interpretation) {α I : Type}
    (dr : Reading.Codata α I) (ok : I → Universe 0 → Prop) : Prop :=
  ∀ {i : I} {κ κ₁ : Universe 0}, ok i κ → ∀ {m₁ m₂ : Name → Option α} {Γ : Scope} {d : Name}
    {ns : List Name} {ps : List Parameter} {p q ς : Grade} {Θ : Telescope 0 Γ ps}
    {B : Term 0 (Γ.extend ps.length)} {ψ : ResultOwnership Grade ps.length}
    {ds : Destructors 0 (.secondOrder ps ψ :: Γ) ns}
    {ν₁ ν₂ : Nesting α Γ} {θ₁ θ₂ θ₁' θ₂' : Subst 0 [] Γ},
    B.nest m₁ (Nesting.liftN ps.length @ν₁) = .plain →
    B.nest m₂ (Nesting.liftN ps.length @ν₂) = .plain →
    ValidEqTelescope₀ sig ι ⟨.type, κ.level⟩ (Θ.subst θ₁) (Θ.subst θ₂) →
    Θ.subst θ₁' = Θ.subst θ₁ → Θ.subst θ₂' = Θ.subst θ₂ → κ₁ ≼ κ →
    (∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append (Θ.subst θ₁)) τ₁ τ₂ →
      ValidEqTerm₀ sig ι (B.subst (Subst.append θ₁ τ₁)) (B.subst (Subst.append θ₂ τ₂))
        (.sort κ₁)) →
    (∀ τ, B.subst (Subst.append θ₁' τ) = B.subst (Subst.append θ₁ τ)) →
    (∀ τ, B.subst (Subst.append θ₂' τ) = B.subst (Subst.append θ₂ τ)) →
    (∀ f₁ f₂, (∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append (Θ.subst θ₁)) τ₁ τ₂ →
        ValidEqTerm₀ sig ι (f₁.subst τ₁) (f₂.subst τ₂) (B.subst (Subst.append θ₁ τ₁))) →
      dr i m₁ m₂ (Nesting.lift (e := .secondOrder ps ψ) @ν₁)
        (Nesting.lift (e := .secondOrder ps ψ) @ν₂) ds (Subst.snoc (e := .secondOrder ps ψ) θ₁' f₁)
        (Subst.snoc (e := .secondOrder ps ψ) θ₂' f₂)) →
    dr i m₁ m₂ @ν₁ @ν₂ (.cons (d := d) p q ς Θ B κ₁ ψ ds) @θ₁' @θ₂'

/-- The clause of a reading for a destructor whose result has a position, at the marks or in the
scope, for the property `rd` of the types, the property `dr` of the destructors and the sorts `ok`
of the reading.
The result is read in every sort of the reading that is the sort it records, and is a type of a sort
of the quality of that sort. -/
def Reading.NestedHead (sig : Signature) (ι : Interpretation) {α I : Type}
    (rd : I → Nest α → Nest α → Term 0 [] → Term 0 [] → Prop) (dr : Reading.Codata α I)
    (ok : I → Universe 0 → Prop) : Prop :=
  ∀ {i : I} {κ : Universe 0}, ok i κ → ∀ {m₁ m₂ : Name → Option α} {Γ : Scope} {d : Name}
    {ns : List Name} {ps : List Parameter} {p q ς : Grade} {Θ : Telescope 0 Γ ps}
    {B : Term 0 (Γ.extend ps.length)} {κ₁ : Universe 0} {ψ : ResultOwnership Grade ps.length}
    {ds : Destructors 0 (.secondOrder ps ψ :: Γ) ns}
    {ν₁ ν₂ : Nesting α Γ} {θ₁ θ₂ θ₁' θ₂' : Subst 0 [] Γ},
    B.nest m₁ (Nesting.liftN ps.length @ν₁) ≠ .plain →
    B.nest m₂ (Nesting.liftN ps.length @ν₂) ≠ .plain →
    ValidEqTelescope₀ sig ι ⟨.type, κ.level⟩ (Θ.subst θ₁) (Θ.subst θ₂) →
    Θ.subst θ₁' = Θ.subst θ₁ → Θ.subst θ₂' = Θ.subst θ₂ → κ₁ ≼ κ →
    (∀ j, ok j κ₁ → ∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append (Θ.subst θ₁)) τ₁ τ₂ →
      rd j (B.nest m₁ (Nesting.liftN ps.length @ν₁)) (B.nest m₂ (Nesting.liftN ps.length @ν₂))
        (B.subst (Subst.append θ₁' τ₁)) (B.subst (Subst.append θ₂' τ₂))) →
    (∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append (Θ.subst θ₁)) τ₁ τ₂ →
      (∃ k, (B.subst (Subst.append θ₁' τ₁)).IsTypeOfSort sig κ₁.quality k) ∧
        ∃ k, (B.subst (Subst.append θ₂' τ₂)).IsTypeOfSort sig κ₁.quality k) →
    (∀ f₁ f₂, dr i m₁ m₂ (Nesting.lift (e := .secondOrder ps ψ) @ν₁)
      (Nesting.lift (e := .secondOrder ps ψ) @ν₂) ds (Subst.snoc (e := .secondOrder ps ψ) θ₁' f₁)
      (Subst.snoc (e := .secondOrder ps ψ) θ₂' f₂)) →
    dr i m₁ m₂ @ν₁ @ν₂ (.cons (d := d) p q ς Θ B κ₁ ψ ds) @θ₁' @θ₂'

/-- The fields of a constructor, read at two marks of the types of a block, at two nestings of their
scope and at two closed substitutions, with one relation. -/
abbrev Reading.Fields (α I : Type) : Type :=
  I → (Name → Option α) → (Name → Option α) → {Γ : Scope} → {ps : List Parameter} →
    Nesting α Γ → Nesting α Γ → Telescope 0 Γ ps → Subst 0 [] Γ → Subst 0 [] Γ → Prop

/-- The clause of a reading for a field whose type has no position, for the property `tr` of the
fields and the sorts `ok` of the reading: its types are equal types of a sort that a sort of the
reading bounds, which compute only to types of sorts of the quality `type` when run time uses the
field, and the fields after it are read at equal terms of them. -/
def Reading.PlainField (sig : Signature) (ι : Interpretation) {α I : Type}
    (tr : Reading.Fields α I) (ok : I → Universe 0 → Prop) : Prop :=
  ∀ {i : I} {κ κ₁ : Universe 0}, ok i κ → ∀ {m₁ m₂ : Name → Option α} {Γ : Scope}
    {ps : List Parameter} {q : Grade} {p : Parameter} {A : Term 0 Γ}
    {Θ : Telescope 0 (.var :: Γ) ps} {ν₁ ν₂ : Nesting α Γ} {θ₁ θ₂ : Subst 0 [] Γ},
    A.nest m₁ @ν₁ = .plain → A.nest m₂ @ν₂ = .plain → κ₁ ≼ κ →
    ValidEqTerm₀ sig ι (A.subst θ₁) (A.subst θ₂) (.sort κ₁) →
    (p.usage ∉ Mode.oneOne.erased →
      (A.subst θ₁).ComputesToType sig ι ∧ (A.subst θ₂).ComputesToType sig ι) →
    (∀ a₁ a₂, ValidEqTerm₀ sig ι a₁ a₂ (A.subst θ₁) →
      tr i m₁ m₂ (Nesting.lift (e := .var) @ν₁) (Nesting.lift (e := .var) @ν₂) Θ
        (Subst.snoc (e := .var) θ₁ a₁) (Subst.snoc (e := .var) θ₂ a₂)) →
    tr i m₁ m₂ @ν₁ @ν₂ (.cons q p A Θ) θ₁ θ₂

/-- The clause of a reading for a field whose type has a position, for the property `rd` of the
types and the property `tr` of the fields: its types, which no mark reaches, are read at their
nestings, compute only to types of sorts of the quality `type` when run time uses the field, and
the fields after it, which do not depend on it, are read at any terms. -/
def Reading.NestedField (sig : Signature) (ι : Interpretation) {α I : Type}
    (rd : I → Nest α → Nest α → Term 0 [] → Term 0 [] → Prop) (tr : Reading.Fields α I) : Prop :=
  ∀ {i : I} {m₁ m₂ : Name → Option α} {Γ : Scope} {ps : List Parameter} {q : Grade}
    {p : Parameter} {A : Term 0 Γ} {Θ : Telescope 0 (.var :: Γ) ps} {ν₁ ν₂ : Nesting α Γ}
    {θ₁ θ₂ : Subst 0 [] Γ},
    A.nest m₁ @ν₁ = A.nest (fun _ => none) @ν₁ → A.nest m₂ @ν₂ = A.nest (fun _ => none) @ν₂ →
    A.nest m₁ @ν₁ ≠ .plain → A.nest m₂ @ν₂ ≠ .plain →
    rd i (A.nest m₁ @ν₁) (A.nest m₂ @ν₂) (A.subst θ₁) (A.subst θ₂) →
    (p.usage ∉ Mode.oneOne.erased →
      (A.subst θ₁).ComputesToType sig ι ∧ (A.subst θ₂).ComputesToType sig ι) →
    (∀ a₁ a₂, tr i m₁ m₂ (Nesting.lift (e := .var) @ν₁) (Nesting.lift (e := .var) @ν₂) Θ
      (Subst.snoc (e := .var) θ₁ a₁) (Subst.snoc (e := .var) θ₂ a₂)) →
    tr i m₁ m₂ @ν₁ @ν₂ (.cons q p A Θ) θ₁ θ₂

/-- The clause of a reading for a recursive field, for the property `blk` of the positions of the
block and the property `tr` of the fields: its type is an instance of a marked type of the block,
whose instances are read at the marks by `blk`, and the fields after it, which do not depend on it,
are read at any terms. -/
def Reading.RecursiveField {α I : Type} (blk : I → α → α → Term 0 [] → Term 0 [] → Prop)
    (tr : Reading.Fields α I) : Prop :=
  ∀ {i : I} {m₁ m₂ : Name → Option α} {Γ : Scope} {ps : List Parameter} {q : Grade}
    {p : Parameter} {D : Name} {qs : List Quality} {ls : List (Level 0)} {ps' : List Grade}
    {Δ : Scope} {as : InstanceArgs 0 Γ Δ} {Θ : Telescope 0 (.var :: Γ) ps}
    {ν₁ ν₂ : Nesting α Γ} {θ₁ θ₂ : Subst 0 [] Γ} {y₁ y₂ : α},
    m₁ D = some y₁ → m₂ D = some y₂ →
    blk i y₁ y₂ ((Term.inst D qs ls ps' as).subst θ₁) ((Term.inst D qs ls ps' as).subst θ₂) →
    (∀ a₁ a₂, tr i m₁ m₂ (Nesting.lift (e := .var) @ν₁) (Nesting.lift (e := .var) @ν₂) Θ
      (Subst.snoc (e := .var) θ₁ a₁) (Subst.snoc (e := .var) θ₂ a₂)) →
    tr i m₁ m₂ @ν₁ @ν₂ (.cons q p (.inst D qs ls ps' as) Θ) θ₁ θ₂

/-- A reading of the nested types: a property of two closed types and of their nestings, such as the
graph of the nestings of the equality, or that of run time, reading both types with one relation,
with the clauses that these graphs satisfy. -/
structure Reading (sig : Signature) (ι : Interpretation) (α I : Type) where
  /-- Two closed types of the use are read at their nestings, with one relation. -/
  rd : NestUse → I → Nest α → Nest α → Term 0 [] → Term 0 [] → Prop
  /-- The destructors of a codata type are read at two marks of the types of its block, at two
  nestings of their scope and at two closed substitutions, with one relation, their results at the
  use. -/
  dr : NestUse → Reading.Codata α I
  /-- The sorts in which the destructors are read. -/
  ok : I → Universe 0 → Prop
  /-- The condition under which the types at the positions have their meaning when they are read. -/
  tied : Bool
  /-- Equal types of a sort that a sort of the reading bounds are read without position. -/
  plain : ∀ {use : NestUse} {i : I} {κ κ₁ : Universe 0} {A₁ A₂ : Term 0 []}, ok i κ → κ₁ ≼ κ →
    ValidEqTerm₀ sig ι A₁ A₂ (.sort κ₁) → rd use i .plain .plain A₁ A₂
  /-- No destructor is read. -/
  nil : ∀ {use : NestUse} {i : I} {m₁ m₂ : Name → Option α} {Γ : Scope} {ν₁ ν₂ : Nesting α Γ}
    {θ₁ θ₂ : Subst 0 [] Γ}, dr use i m₁ m₂ @ν₁ @ν₂ .nil @θ₁ @θ₂
  /-- A destructor whose result has no position is read with the destructors after it. -/
  plain_head : ∀ {use : NestUse}, Reading.PlainHead sig ι (dr use) ok
  /-- A destructor whose result has a position is read with the destructors after it. -/
  nested_head : ∀ {use : NestUse}, Reading.NestedHead sig ι (rd use) (dr use) ok
  /-- Two closed instances of the types of a block are read at the positions that two marks give
  them, with one relation. -/
  blk : I → α → α → Term 0 [] → Term 0 [] → Prop
  /-- Two instances read at the positions of the block in the sort of the block are read at these
  positions as types, in each sort of the reading that is this one. -/
  direct : ∀ {use : NestUse} {i j : I} {κ : Universe 0} {y₁ y₂ : α} {B₁ B₂ : Term 0 []},
    ok i κ → ok j κ → blk i y₁ y₂ B₁ B₂ → rd use j (.direct y₁) (.direct y₂) B₁ B₂
  /-- A sort of types is a sort of the reading at an index at which equal types of this sort are
  read without position, when it is one at another index. -/
  ok_of_plain : ∀ {use : NestUse} {i j : I} {κ : Universe 0} {A₁ A₂ : Term 0 []},
    ok i κ → κ.quality = .type → ValidEqTerm₀ sig ι A₁ A₂ (.sort κ) →
    rd use j .plain .plain A₁ A₂ → ok j κ
  /-- An instance of a codata type is read at the nestings of its arguments, when the destructors of
  each type of its block that it reaches are read at the instances of this type at the uniform
  arguments and at equal arguments of the parameters that vary, with the instances of the types
  that it reaches read, in the results of these destructors, by any relations that a reading of the
  positions gives them.
  Its destructors hold no other type of its block than itself, and hold it below plain codata types
  only, except at the use `map`, and at the use `below` they hold no type of its block.
  The arguments give the parameters two pairs of substitutions read at their nestings.
  When a destructor has a position of the block, the signature has the prelude, and the instances of
  the types that the type reaches at the uniform arguments of each pair of arguments, at arguments
  of the parameters that vary that the equality relates, are closed under its recursive
  destructors. -/
  inst : ∀ {i : I} (use : NestUse) {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} {as₁ as₂ as₁' as₂' : InstanceArgs 0 [] decl.scope}
    {νs₁ νs₂ : List (Nest α)} (_ : sig.HasCodataType D decl T)
    (hI : decl.AsMany qs ls ps),
    (use = .below → (T.body hI.inst).Plain decl.names) →
    (use ≠ .map → (T.body hI.inst).Liftable sig decl.names D) →
    (¬ (T.body hI.inst).Plain decl.names → sig.HasPrelude ∧
      CodataType.SupportClosed sig ι D T hI.toAsMany hI.sort.level.closedValue
        (fun m _ => levelRel sig ι m)
        ((decl.varyingRel sig ι hI as₁ as₁' as₁ as₁').on (decl.Reaches hI.inst D)) ∧
      CodataType.SupportClosed sig ι D T hI.toAsMany hI.sort.level.closedValue
        (fun m _ => levelRel sig ι m)
        ((decl.varyingRel sig ι hI as₂ as₂' as₂ as₂').on (decl.Reaches hI.inst D))) →
    decl.constraint hI.inst →
    ValidCtx₀ sig ι ((decl.params hI.inst).atLevels fun x => (hI.levelSubst x).closedValue) →
    EqSubst sig ι ((decl.params hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
      ((as₁.uniform decl.varying).withVarying (as₁'.varying decl.varying)).toSubst
      ((as₂.uniform decl.varying).withVarying (as₂'.varying decl.varying)).toSubst →
    NestSubst sig ι tied (rd use.inner)
      ((decl.params hI.inst).atLevels fun x => (hI.levelSubst x).closedValue) (fun x => x)
      (Nesting.ofArgs νs₁) (Nesting.ofArgs νs₂) as₁.toSubst as₂.toSubst as₁'.toSubst
      as₂'.toSubst →
    rd use.inner i .plain .plain (.inst D qs ls ps as₁) (.inst D qs ls ps as₂) →
    ∃ j, ok j ((decl.sort hI.inst).atLevels fun x => (hI.levelSubst x).closedValue) ∧
      ((∀ m₁ m₂ : Name → α,
          (∀ D' ∈ decl.names, decl.Reaches hI.inst D D' →
            ∀ bs₁ bs₂ : Args 0 [] decl.varyingParams,
            EqSubst sig ι ((decl.params hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
              ((as₁.uniform decl.varying).withVarying bs₁).toSubst
              ((as₂.uniform decl.varying).withVarying bs₂).toSubst →
            blk j (m₁ D') (m₂ D')
              (((decl.blockInstance hI.inst D' (.identity decl.scope)).atLevels
                fun x => (hI.levelSubst x).closedValue).subst
                ((as₁'.uniform decl.varying).withVarying bs₁).toSubst)
              (((decl.blockInstance hI.inst D' (.identity decl.scope)).atLevels
                fun x => (hI.levelSubst x).closedValue).subst
                ((as₂'.uniform decl.varying).withVarying bs₂).toSubst)) →
          ∀ T' ∈ decl.codataTypes, decl.Reaches hI.inst D T'.name →
            ∀ bs₁ bs₂ : Args 0 [] decl.varyingParams,
            EqSubst sig ι ((decl.params hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
              ((as₁.uniform decl.varying).withVarying bs₁).toSubst
              ((as₂.uniform decl.varying).withVarying bs₂).toSubst →
            dr use.inner j (Nest.marks decl.names m₁) (Nest.marks decl.names m₂)
              (Nesting.ofArgs νs₁) (Nesting.ofArgs νs₂)
              ((T'.body hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
              ((as₁'.uniform decl.varying).withVarying bs₁).toSubst
              ((as₂'.uniform decl.varying).withVarying bs₂).toSubst) →
        rd use i (.inst νs₁) (.inst νs₂) (.inst D qs ls ps as₁') (.inst D qs ls ps as₂'))
  /-- The fields of a constructor are read at two marks of the types of a block, at two nestings of
  their scope and at two closed substitutions, with one relation, their types at the use `map`,
  the only one at which a type holds a data type of the signature. -/
  tr : Reading.Fields α I
  /-- No field is read. -/
  tr_nil : ∀ {i : I} {m₁ m₂ : Name → Option α} {Γ : Scope} {ν₁ ν₂ : Nesting α Γ}
    {θ₁ θ₂ : Subst 0 [] Γ}, tr i m₁ m₂ @ν₁ @ν₂ .nil θ₁ θ₂
  /-- A field whose type has no position is read with the fields after it. -/
  plain_field : Reading.PlainField sig ι tr ok
  /-- A field whose type has a position is read with the fields after it. -/
  nested_field : Reading.NestedField sig ι (rd .map) tr
  /-- A recursive field is read with the fields after it. -/
  recursive_field : Reading.RecursiveField blk tr
  /-- An instance of a data type none of whose fields is nested is read at the nestings of its
  arguments, when the fields of each constructor of its block are read at the instances of the
  block at the uniform arguments and at equal arguments of the parameters that vary, with the
  instances of the block at their positions read by any relations that a reading of the positions
  gives them. -/
  instData : ∀ {i : I} {decl : TypeDeclaration} {D : Name}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} {as₁ as₂ as₁' as₂' : InstanceArgs 0 [] decl.scope}
    {νs₁ νs₂ : List (Nest α)} (_ : sig.HasDataType D decl T)
    (hI : decl.AsMany qs ls ps),
    (∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors,
      ∀ ν ∈ (c.fields hI.inst).nest decl.names, ∀ νs, ν ≠ .inst νs) →
    decl.constraint hI.inst →
    ValidCtx₀ sig ι ((decl.params hI.inst).atLevels fun x => (hI.levelSubst x).closedValue) →
    EqSubst sig ι ((decl.params hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
      ((as₁.uniform decl.varying).withVarying (as₁'.varying decl.varying)).toSubst
      ((as₂.uniform decl.varying).withVarying (as₂'.varying decl.varying)).toSubst →
    rd .map i .plain .plain (.inst D qs ls ps as₁) (.inst D qs ls ps as₂) →
    ∃ j, ok j ((decl.sort hI.inst).atLevels fun x => (hI.levelSubst x).closedValue) ∧
      ((∀ m₁ m₂ : Name → α,
          (∀ D' ∈ decl.names, ∀ bs₁ bs₂ : Args 0 [] decl.varyingParams,
            EqSubst sig ι ((decl.params hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
              ((as₁.uniform decl.varying).withVarying bs₁).toSubst
              ((as₂.uniform decl.varying).withVarying bs₂).toSubst →
            blk j (m₁ D') (m₂ D')
              (((decl.blockInstance hI.inst D' (.identity decl.scope)).atLevels
                fun x => (hI.levelSubst x).closedValue).subst
                ((as₁'.uniform decl.varying).withVarying bs₁).toSubst)
              (((decl.blockInstance hI.inst D' (.identity decl.scope)).atLevels
                fun x => (hI.levelSubst x).closedValue).subst
                ((as₂'.uniform decl.varying).withVarying bs₂).toSubst)) →
          ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors, ∀ bs₁ bs₂ : Args 0 [] decl.varyingParams,
            EqSubst sig ι ((decl.params hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
              ((as₁.uniform decl.varying).withVarying bs₁).toSubst
              ((as₂.uniform decl.varying).withVarying bs₂).toSubst →
            tr j (Nest.marks decl.names m₁) (Nest.marks decl.names m₂) (Nesting.ofArgs νs₁)
              (Nesting.ofArgs νs₂)
              ((c.fields hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
              ((as₁'.uniform decl.varying).withVarying bs₁).toSubst
              ((as₂'.uniform decl.varying).withVarying bs₂).toSubst) →
        rd .map i (.inst νs₁) (.inst νs₂) (.inst D qs ls ps as₁') (.inst D qs ls ps as₂'))

/-! ## Quality of a Type at a Position

A type with a position is a variable with a position or an instance whose arguments have positions,
so that, at the substitutions that give the variables with a position types of the quality of the
types to which the first substitution at which the judgments are meaningful computes, it is a type
of a sort of the quality of the type to which it computes at that substitution. -/

theorem Computes.inst_inv {sig' : Signature} {Δ : Scope} {D : Name} {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} {as : InstanceArgs 0 [] Δ} {v : Term 0 []} :
    Computes sig' (.inst D qs ls ps as) v → v = .inst D qs ls ps as
  | ⟨.refl _, _⟩ => rfl
  | ⟨.step h _, _⟩ => nomatch h

theorem Term.nestQuality (hS : TypingSound sig ι) {sigT : Signature}
    (hent : sig.ValidEntries ι sigT) {marks : Name → Nat → Prop} {k : Nat} (ρ : Fin k → Nat)
    {Γ : Scope} {ctx : Context k Γ} {T : Term k Γ} {Γ' : Scope} (β : Ren Γ' Γ)
    {ν₁ ν₂ : Nesting α Γ'} {σ₁ σ₂ σ₁' σ₂' : Subst 0 [] Γ'} :
    (A : Term k Γ) → HasType sigT ctx A T →
      (∀ (e : Scope.Entry) (x : Var Γ' e), (ν₁ x).isPlain = false →
        Term.Positive marks x (A.rename β)) →
      EqSubst sig ι (ctx.atLevels ρ) (fun x => σ₁ (β x)) (fun x => σ₂ (β x)) →
      NestSubst sig ι tie rd (ctx.atLevels ρ) @β @ν₁ @ν₂ @σ₁ @σ₂ @σ₁' @σ₂' →
      ((A.rename β).nest (fun _ => none) @ν₁).isPlain = false → ∀ q v n,
      Computesι sig ι (((A.rename β).atLevels ρ).subst σ₁) v → v.IsTypeOfSort sig q n →
      (∃ k, (((A.rename β).atLevels ρ).subst σ₁').IsTypeOfSort sig q k) ∧
        ∃ k, (((A.rename β).atLevels ρ).subst σ₂').IsTypeOfSort sig q k
  | .var (e := .var) x .nil, _, _, _, hNS, hpl, q, v, n, hv, hq =>
    hNS.varQuality (β x) hpl q v n hv hq
  | .var (e := .secondOrder ps ψ) X ts, hA, hpos, hE, hNS, hpl, q, v, n, hv, hq => by
    obtain ⟨Θ, A', hX, hts⟩ := hA.secondOrder_inv
    have hfree : ∀ (e : Scope.Entry) (y : Var Γ' e), (ν₁ y).isPlain = false →
        ((ts.rename β).atLevels ρ).Avoids y := fun e y hy => by
      have h := hpos e y hy
      rw [Term.rename] at h
      exact h.var_args.substLevels _
    obtain ⟨et₁, et₂⟩ := hNS.args_eq hfree
    have ets : ∀ σ : Subst 0 [] Γ', ((ts.rename β).atLevels ρ).subst σ =
        (ts.atLevels ρ).subst (fun x => σ (β x)) := fun σ => by
      rw [Args.atLevels, Args.substLevels_rename]
      exact Args.subst_rename_of (fun _ => rfl) _
    have hsub : ∀ σ : Subst 0 [] Γ', (((Term.var X ts).rename β).atLevels ρ).subst σ =
        (σ (β X)).subst (((ts.rename β).atLevels ρ).subst σ).toSubst := fun σ => by
      rw [Term.rename, Term.atLevels, Term.substLevels, Term.subst]
      exact Term.instantiate_eq_subst _ _
    have hnest : ((Term.var X ts).rename β).nest (fun _ => none) @ν₁ = ν₁ (β X) := by
      rw [Term.rename, Term.nest]
    rw [hnest] at hpl
    rw [hsub, ets] at hv
    rw [hsub, hsub, et₁, et₂, ets, ets]
    exact hNS.secondOrderQuality X (hX.substLevels _) hpl _ _ ((hS.hasArgs hent hts ρ).2 _ _ hE)
      q v n hv hq
  | .inst D qs ls ps as, _, _, _, _, _, q, v, n, hv, hq => by
    obtain rfl := Computes.inst_inv hv
    exact ⟨⟨n, hq.inst_args⟩, ⟨n, hq.inst_args⟩⟩
  | .sort _, _, _, _, _, hpl, _, _, _, _, _ | .const _ _ _ _, _, _, _, _, hpl, _, _, _, _, _
  | .ctor _ _ _ _ _ _ _, _, _, _, _, hpl, _, _, _, _, _
  | .recursor _ _ _ _ _ _ _ _ _ _ _ _, _, _, _, _, hpl, _, _, _, _, _
  | .obs _ _ _ _ _ _ _ _, _, _, _, _, hpl, _, _, _, _, _
  | .corec _ _ _ _ _ _ _ _ _, _, _, _, _, hpl, _, _, _, _, _
  | .equality .., _, _, _, _, hpl, _, _, _, _, _ | .refl .., _, _, _, _, hpl, _, _, _, _, _
  | .transp .., _, _, _, _, hpl, _, _, _, _, _ | .propExt .., _, _, _, _, hpl, _, _, _, _, _
  | .coind .., _, _, _, _, hpl, _, _, _, _, _ => nomatch hpl

/-! ## Nestings Without the Names of a Block

A term typed in a signature none of whose entries declares a name of the block has the same nesting
whether the names of the block are marked or not. -/

section

variable {k : Nat}

/-- A type typed in a signature whose entries declare no name of a block, renamed, has the same
nesting whether the names of the block are marked or not. -/
theorem Term.nest_marks_rename {α : Type} {sigT : Signature} {names : List Name}
    (fresh : ∀ e ∈ sigT, ∀ D ∈ names, D ∉ e.names) (m : Name → α) {Γ Γ' : Scope}
    {ctx : Context k Γ} {A T : Term k Γ} (hA : HasType sigT ctx A T) (β : Ren Γ' Γ)
    (ν : Nesting α Γ') :
    (A.rename β).nest (Nest.marks names m) @ν = (A.rename β).nest (fun _ => none) @ν := by
  rw [Term.nest_rename _ β (ν := fun x => ν (β x)) (fun _ _ => rfl),
    Term.nest_rename _ β (ν := fun x => ν (β x)) (fun _ _ => rfl),
    hA.instanced.nest_of_fresh _ (Nest.marks_of_fresh fresh)]

end

/-! ## Types Over the Type Variables of a Block

A reading reads the type `A₀` of a nested field or of the result of a nested destructor at the
positions of the block, through the readings at the type variables of the block. -/

section

variable {α I : Type}

/-- A type `A₀[x̄. D̄(ā_u, x̄) / X̄]` over the type variables of a block, at the abstractions of its
types, is read at the marks of the block and at nestings of the context, at the second
pair of two pairs of substitutions.
The type `A₀` is read by `rdH` where it is so at its nesting when it is read by `rd` without
position at the first pair, which gives the type variables a type of the sort of the block, and the
instances of the types that the nesting of the type holds are read by `rd` at their marks.
Under the condition `tie`, the instances of the block are equal types, which the first pair gives
the type variables, so that the two pairs are the same. -/
theorem Term.reads_blockFamilies {rd rdH : I → Nest α → Nest α → Term 0 [] → Term 0 [] → Prop}
    {tie : Bool} (hS : TypingSound sig ι) (hd : sig.Distinct) {sigT : Signature}
    (hent : sig.ValidEntries ι sigT) (hpre : sigT.HasPrelude) {decl : TypeDeclaration}
    (hdecl : .typeDeclaration decl ∈ sig) (fresh : ∀ e ∈ sigT, ∀ D ∈ decl.names, D ∉ e.names)
    (J : Instance decl.sorts decl.grades) {Γ : Scope}
    (as : InstanceArgs decl.levels Γ decl.scope) {ctx : Context decl.levels Γ}
    (hq : (decl.sort J).quality = .type) {κ₁ : Universe decl.levels}
    {A₀ : Term decl.levels (Γ.extendBy (.family decl.varyingParams) decl.names.length)}
    (hA₀ : HasType sigT
      (ctx.blockVariables (decl.varyingTelescope J Level.var as) (decl.sort J) decl.names.length)
      A₀ (.sort κ₁))
    {marks : Name → Nat → Prop}
    (hpos : ∀ {e : Scope.Entry}
      (z : Var (Scope.extendBy [] (.family decl.varyingParams) decl.names.length) e),
      Term.Positive marks (Ren.liftBy _ _ Ren.empty z) A₀)
    (ρ : Fin decl.levels → Nat) {ν₁ ν₂ : Nesting α Γ} {σ₁ σ₂ σ₁' σ₂' : Subst 0 [] Γ}
    (hposΓ : ∀ {e : Scope.Entry} (y : Var Γ e), (ν₁ y).isPlain = false →
      Term.Positive marks (Ren.weakenBy _ decl.names.length y) A₀)
    (hσ : EqSubst sig ι (ctx.atLevels ρ) σ₁ σ₂)
    (hNS : NestSubst sig ι tie rd (ctx.atLevels ρ) (fun x => x) @ν₁ @ν₂ σ₁ σ₂ σ₁' σ₂')
    (f₁ f₂ : Name → α)
    (hinst : tie = true → ∀ D ∈ decl.names, ∀ τ₁ τ₂, EqSubst sig ι
      (Context.empty.append (((decl.varyingTelescope J Level.var as).atLevels ρ).subst σ₁)) τ₁ τ₂ →
      ValidEqTerm₀ sig ι
        (((decl.blockInstance J D (as.boundVarying decl.varying)).atLevels ρ).subst
          (Subst.append σ₁' τ₁))
        (((decl.blockInstance J D (as.boundVarying decl.varying)).atLevels ρ).subst
          (Subst.append σ₂' τ₂)) (.sort ((decl.sort J).atLevels ρ)))
    (hread : ∀ {Λ₁ Λ₂ : Nesting α (Γ.extendBy (.family decl.varyingParams) decl.names.length)}
      {θ₁ θ₂ θ₁' θ₂' : Subst 0 [] (Γ.extendBy (.family decl.varyingParams) decl.names.length)},
      (∀ {e : Scope.Entry} (y : Var Γ e), Λ₁ (Ren.weakenBy _ decl.names.length y) = ν₁ y) →
      EqSubst sig ι ((ctx.blockVariables (decl.varyingTelescope J Level.var as) (decl.sort J)
        decl.names.length).atLevels ρ) θ₁ θ₂ →
      NestSubst sig ι tie rd ((ctx.blockVariables (decl.varyingTelescope J Level.var as)
        (decl.sort J) decl.names.length).atLevels ρ) (fun x => x) @Λ₁ @Λ₂ θ₁ θ₂ θ₁' θ₂' →
      (A₀.nest (fun _ => none) @Λ₁).isPlain = false → ∀ s,
      rd s .plain .plain ((A₀.atLevels ρ).subst θ₁) ((A₀.atLevels ρ).subst θ₂) →
      rdH s (A₀.nest (fun _ => none) @Λ₁) (A₀.nest (fun _ => none) @Λ₂)
        ((A₀.atLevels ρ).subst θ₁') ((A₀.atLevels ρ).subst θ₂'))
    (hdir : ∀ D ∈ decl.names, ((A₀.subst (decl.blockFamilies J as)).blockNest decl.names).Holds D →
      ∀ s U₁ U₂, ValidEqTerm₀ sig ι U₁ U₂ (.sort ((decl.sort J).atLevels ρ)) →
      rd s .plain .plain U₁ U₂ → ∀ τ₁ τ₂, EqSubst sig ι
        (Context.empty.append (((decl.varyingTelescope J Level.var as).atLevels ρ).subst σ₁))
        τ₁ τ₂ → rd s (.direct (f₁ D)) (.direct (f₂ D))
        (((decl.blockInstance J D (as.boundVarying decl.varying)).atLevels ρ).subst
          (Subst.append σ₁' τ₁))
        (((decl.blockInstance J D (as.boundVarying decl.varying)).atLevels ρ).subst
          (Subst.append σ₂' τ₂))) :
    (∀ j, (∀ A₁ A₂, ValidEqTerm₀ sig ι A₁ A₂ (.sort (κ₁.atLevels ρ)) →
        rd j .plain .plain A₁ A₂ ∧ rdH j .plain .plain A₁ A₂) →
      rdH j ((A₀.subst (decl.blockFamilies J as)).nest (Nest.marks decl.names f₁) @ν₁)
        ((A₀.subst (decl.blockFamilies J as)).nest (Nest.marks decl.names f₂) @ν₂)
        (((A₀.subst (decl.blockFamilies J as)).atLevels ρ).subst σ₁')
        (((A₀.subst (decl.blockFamilies J as)).atLevels ρ).subst σ₂')) ∧
      (((A₀.subst (decl.blockFamilies J as)).nest (Nest.marks decl.names f₁) @ν₁).isPlain = false →
        (∃ k, (((A₀.subst (decl.blockFamilies J as)).atLevels ρ).subst σ₁').IsTypeOfSort sig
          (κ₁.atLevels ρ).quality k) ∧
        ∃ k, (((A₀.subst (decl.blockFamilies J as)).atLevels ρ).subst σ₂').IsTypeOfSort sig
          (κ₁.atLevels ρ).quality k) := by
  let held : Name → Prop :=
    fun D => ((A₀.subst (decl.blockFamilies J as)).blockNest decl.names).Holds D
  letI : DecidablePred held := fun D => inferInstanceAs (Decidable
    (((A₀.subst (decl.blockFamilies J as)).blockNest decl.names).Holds D))
  let e₀ : Scope.Entry := .family decl.varyingParams
  let U : Term decl.levels Γ := .inst "Unit" [] [(decl.sort J).level] [] .nil
  let g : Subst 0 [] Γ → Name → Term 0 (Scope.extend [] decl.varyingParams.length) := fun σ D =>
    ((decl.blockInstance J D (as.boundVarying decl.varying)).atLevels ρ).subst
      (Subst.liftN decl.varyingParams.length σ)
  let n : (Name → α) → Name → Nest α := fun f D => if held D then .direct (f D) else .plain
  let g' : Subst 0 [] Γ → Subst 0 [] Γ → Name →
      Term 0 (Scope.extend [] decl.varyingParams.length) :=
    fun σ σ' D => if held D then g σ' D else ((U.atLevels ρ).subst σ).weakenClosed
  -- The first pair gives the type variables the instances only when these have their meaning.
  let u : Subst 0 [] Γ → Subst 0 [] Γ → Name →
      Term 0 (Scope.extend [] decl.varyingParams.length) :=
    fun σ σ' D => if tie = true then g' σ σ' D else ((U.atLevels ρ).subst σ).weakenClosed
  have hctx : WfCtx sigT ctx := WfCtx.of_blockVariables _ (contextPresuppositions.hasType hA₀)
  have hU : ValidEqTerm₀ sig ι ((U.atLevels ρ).subst σ₁) ((U.atLevels ρ).subst σ₂)
      (.sort ((decl.sort J).atLevels ρ)) := by
    have h : HasType sigT ctx U (.sort ⟨.type, (decl.sort J).level⟩) :=
      .inst hpre.unit.hasDeclaredType ⟨⟨rfl, rfl⟩, rfl⟩ trivial (by exact .nil hctx)
    rw [show decl.sort J = ⟨.type, (decl.sort J).level⟩ by rw [← hq]]
    exact (hS.hasType hent h ρ).2 σ₁ σ₂ hσ
  have hu : ∀ D ∈ decl.names, ∀ τ₁ τ₂, EqSubst sig ι
      (Context.empty.append (((decl.varyingTelescope J Level.var as).atLevels ρ).subst σ₁)) τ₁ τ₂ →
      ValidEqTerm₀ sig ι ((u σ₁ σ₁' D).subst τ₁) ((u σ₂ σ₂' D).subst τ₂)
        (.sort ((decl.sort J).atLevels ρ)) := fun D hD τ₁ τ₂ hτ => by
    by_cases ht : tie = true
    · by_cases hh : held D
      · simp only [u, g', g, ht, hh, ↓reduceIte]
        rw [Term.subst_append, Term.subst_append]
        exact hinst ht D hD τ₁ τ₂ hτ
      · simp only [u, g', ht, hh, ↓reduceIte]
        rw [Term.subst_weakenClosed, Term.subst_weakenClosed]
        exact hU
    · simp only [u, ht, Bool.false_eq_true, ↓reduceIte]
      rw [Term.subst_weakenClosed, Term.subst_weakenClosed]
      exact hU
  have hE : EqSubst sig ι ((ctx.blockVariables (decl.varyingTelescope J Level.var as) (decl.sort J)
      decl.names.length).atLevels ρ)
      (Subst.snocNames (e := e₀) σ₁ (u σ₁ σ₁') decl.names)
      (Subst.snocNames (e := e₀) σ₂ (u σ₂ σ₂') decl.names) := by
    rw [Context.atLevels, Context.blockVariables_substLevels]
    exact EqSubst.blockVariables hσ decl.names hu
  have hNSb : NestSubst sig ι tie rd ((ctx.blockVariables (decl.varyingTelescope J Level.var as)
      (decl.sort J) decl.names.length).atLevels ρ) (fun x => x)
      (Nesting.snocNames e₀ @ν₁ (n f₁) decl.names) (Nesting.snocNames e₀ @ν₂ (n f₂) decl.names)
      (Subst.snocNames (e := e₀) σ₁ (u σ₁ σ₁') decl.names)
      (Subst.snocNames (e := e₀) σ₂ (u σ₂ σ₂') decl.names)
      (Subst.snocNames (e := e₀) σ₁' (g' σ₁ σ₁') decl.names)
      (Subst.snocNames (e := e₀) σ₂' (g' σ₂ σ₂') decl.names) := by
    rw [Context.atLevels, Context.blockVariables_substLevels]
    refine NestSubst.blockVariables hNS (fun D => ?_) (fun D h => ?_) (fun ht D => ?_)
      decl.names fun D hD h τ₁ τ₂ hτ => ?_
    · by_cases hh : held D <;> simp only [n, hh, ↓reduceIte] <;> rfl
    · by_cases hh : held D
      · simp only [n, hh, ↓reduceIte] at h
        exact nomatch h
      · simp only [u, g', hh, ↓reduceIte, ite_self, and_self]
    · simp only [u, ht, ↓reduceIte, and_self]
    · by_cases hh : held D
      · simp only [n, g', hh, ↓reduceIte, g]
        rw [Term.subst_append, Term.subst_append]
        have hU := hu D hD τ₁ τ₂ hτ
        refine ⟨fun s hr => hdir D hD hh s _ _ hU hr τ₁ τ₂ hτ, fun q v k hv hk => ?_⟩
        obtain ⟨w, hw, k', hk'⟩ := hU.isTypeOfSort
        cases Computesι.det hd hw hv
        obtain ⟨rfl, -⟩ := hk.unique hd hk'
        exact ⟨decl.blockInstance_isTypeOfSort hdecl J hD _ ρ _,
          decl.blockInstance_isTypeOfSort hdecl J hD _ ρ _⟩
      · simp only [n, hh, ↓reduceIte] at h
        exact nomatch h
  have hposA : ∀ (e : Scope.Entry) (x : Var _ e),
      (Nesting.snocNames e₀ @ν₁ (n f₁) decl.names x).isPlain = false →
      Term.Positive marks x A₀ := fun e x hx => by
    rcases Var.cases_extendBy _ x with ⟨y, rfl⟩ | ⟨z, rfl⟩
    · rw [Nesting.snocNames_weakenBy] at hx
      exact hposΓ y hx
    · exact hpos z
  -- A type variable whose type the nesting does not hold does not occur in `A₀`.
  have havoid : ∀ (z : Var (Scope.extendBy [] e₀ decl.names.length) e₀) {D : Name},
      ¬ held D → (∀ {β : Type} (f : Name → Nest β),
        Nesting.snocNames e₀ Nesting.plain f decl.names (Ren.liftBy _ _ Ren.empty z) = f D) →
      A₀.Avoids (Ren.liftBy _ _ Ren.empty z) := fun z D hD hz =>
    (hpos z).avoids_of_not_holds (ν := Nesting.snocNames e₀ Nesting.plain (fun D => .direct D)
      decl.names) (hz _) (by
        intro h
        refine hD ?_
        show ((A₀.subst (decl.blockFamilies J as)).nest (Nest.marks decl.names fun D => D)
          Nesting.plain).Holds D
        rw [hA₀.instanced.nest_blockFamilies fresh J as (fun D => D) Nesting.plain]
        exact h)
  have hnest : ∀ (f : Name → α) (ν : Nesting α Γ),
      (A₀.subst (decl.blockFamilies J as)).nest (Nest.marks decl.names f) @ν =
        A₀.nest (fun _ => none) (Nesting.snocNames e₀ @ν (n f) decl.names) := fun f ν => by
    rw [hA₀.instanced.nest_blockFamilies fresh J as f @ν]
    refine Term.nest_eq_of_avoids fun x => ?_
    rcases Var.cases_extendBy _ x with ⟨y, rfl⟩ | ⟨z, rfl⟩
    · rw [Nesting.snocNames_weakenBy, Nesting.snocNames_weakenBy]
      exact .inl rfl
    · obtain rfl := Var.extendBy_entry _ z
      obtain ⟨D, -, hz, -⟩ := Nesting.snocNames_liftBy decl.names z
      by_cases hh : held D
      · rw [hz, hz]
        simp only [n, hh, ↓reduceIte, true_or]
      · exact .inr (havoid z hh fun f => hz _ f)
  have hsubst : ∀ σ σ' : Subst 0 [] Γ,
      ((A₀.subst (decl.blockFamilies J as)).atLevels ρ).subst σ' =
        (A₀.atLevels ρ).subst (Subst.snocNames (e := e₀) σ' (g' σ σ') decl.names) :=
    fun σ σ' => by
      rw [decl.blockFamilies_atLevels_subst J as ρ σ']
      refine Term.subst_eq_of_avoids fun x => ?_
      rcases Var.cases_extendBy _ x with ⟨y, rfl⟩ | ⟨z, rfl⟩
      · rw [Subst.snocNames_weakenBy, Subst.snocNames_weakenBy]
        exact .inl rfl
      · obtain rfl := Var.extendBy_entry _ z
        obtain ⟨D, -, hν, hz⟩ := Nesting.snocNames_liftBy decl.names z
        by_cases hh : held D
        · rw [hz, hz]
          simp only [g', g, hh, ↓reduceIte, true_or]
        · exact .inr ((havoid z hh fun f => hν _ f).substLevels _)
  have hval := (hS.hasType hent hA₀ ρ).2 _ _ hE
  rw [hnest, hnest, hsubst σ₁ σ₁', hsubst σ₂ σ₂']
  cases hn : (A₀.nest (fun _ => none) (Nesting.snocNames e₀ @ν₁ (n f₁) decl.names)).isPlain with
  | true =>
    obtain ⟨e₁, e₂⟩ := hNSb.plain_eq ρ hposA hn
    have hn₂ := (Term.nest_isPlain_congr (fun _ x => hNSb.isPlain x) A₀).symm.trans hn
    rw [Nest.isPlain_iff.1 hn, Nest.isPlain_iff.1 hn₂, e₁, e₂]
    exact ⟨fun _ hpl => (hpl _ _ hval).2, fun h => nomatch h⟩
  | false =>
    refine ⟨fun j hpl => hread (fun y => Nesting.snocNames_weakenBy _ _ _ _ y) hE hNSb hn j
      (hpl _ _ hval).1, fun _ => ?_⟩
    obtain ⟨w, hw, k, hk⟩ := hval.isTypeOfSort
    have h := Term.nestQuality hS hent ρ (fun x => x) A₀ hA₀
      (fun e x hx => by rw [Term.rename_id]; exact hposA e x hx) hE hNSb
      (by rw [Term.rename_id]; exact hn) _ w k (by rw [Term.rename_id]; exact hw) hk
    rwa [Term.rename_id] at h

end

/-! ## Destructors of a Codata Type

The destructors of a codata type are read by a reading one after the other: the result of each one
is read, whether it is typed before the block, an instance of a type of the block, or a type over
the type variables of the block, and the destructors after it are. -/

section

variable {α I : Type}

/-- The nestings of the results of the destructors that a reading reads at the use: their positions
are types of the block that `S` holds, and a type of the block is below other declared types only at
the use `map`. -/
def NestUse.Admits (use : NestUse) (S : Name → Prop) (ν : Nest Name) : Prop :=
  (∀ D, ν.Holds D → S D) ∧ (use ≠ .map → ∀ νs, ν ≠ .inst νs)

/-- A reading reads the types of a block that `S` holds, at the instance `J`, at the values `ρ` of
the levels and at the marks `m₁` and `m₂`, at two pairs of arguments: the arguments of the first
pair are equal, and the instances at the uniform arguments of the second pair and at arguments of
the parameters that vary that the equality relates beside those of the first pair are read at the
marks, in the sort of the block, and are equal types of this sort under the condition of the
reading. -/
structure Reading.BlockAt (R : Reading sig ι α I) (i : I) (decl : TypeDeclaration)
    (J : Instance decl.sorts decl.grades) (S : Name → Prop) (ρ : Fin decl.levels → Nat)
    (m₁ m₂ : Name → α) (a₁ a₂ a₁' a₂' : InstanceArgs 0 [] decl.scope) : Prop where
  /-- The signature declares the block. -/
  entry : .typeDeclaration decl ∈ sig
  /-- The sort of the block is a sort of the reading. -/
  ok : R.ok i ((decl.sort J).atLevels ρ)
  /-- The arguments of the first pair are equal. -/
  args : EqSubst sig ι ((decl.params J).atLevels ρ) a₁.toSubst a₂.toSubst
  /-- The instances of the types that `S` holds are read at their marks. -/
  block : ∀ D ∈ decl.names, S D → ∀ bs₁ bs₂ : Args 0 [] decl.varyingParams,
    EqSubst sig ι ((decl.params J).atLevels ρ) ((a₁.uniform decl.varying).withVarying bs₁).toSubst
      ((a₂.uniform decl.varying).withVarying bs₂).toSubst →
    R.blk i (m₁ D) (m₂ D)
      (((decl.blockInstance J D (.identity decl.scope)).atLevels ρ).subst
        ((a₁'.uniform decl.varying).withVarying bs₁).toSubst)
      (((decl.blockInstance J D (.identity decl.scope)).atLevels ρ).subst
        ((a₂'.uniform decl.varying).withVarying bs₂).toSubst)
  /-- The instances are equal types under the condition of the reading. -/
  inst : R.tied = true → ∀ D ∈ decl.names, ∀ bs₁ bs₂ : Args 0 [] decl.varyingParams,
    EqSubst sig ι ((decl.params J).atLevels ρ) ((a₁.uniform decl.varying).withVarying bs₁).toSubst
      ((a₂.uniform decl.varying).withVarying bs₂).toSubst →
    ValidEqTerm₀ sig ι
      (((decl.blockInstance J D (.identity decl.scope)).atLevels ρ).subst
        ((a₁'.uniform decl.varying).withVarying bs₁).toSubst)
      (((decl.blockInstance J D (.identity decl.scope)).atLevels ρ).subst
        ((a₂'.uniform decl.varying).withVarying bs₂).toSubst) (.sort ((decl.sort J).atLevels ρ))

/-- The scope `Γ` of destructors of a codata type of a block, at the arguments `ā` of its parameters
in the context `ctx`, is read at two nestings and at two pairs of substitutions of a scope that the
renaming `β` reaches: the substitutions of the first pair are equal, those of the second pair are
read at the nestings, and they give the arguments `ā` the closed arguments `ā₁`, `ā₁'` and `ā₂'`. -/
structure Reading.ScopeAt (R : Reading sig ι α I) (use : NestUse) {k : Nat} (ρ : Fin k → Nat)
    {Γ Δ : Scope} (as : InstanceArgs k Γ Δ) (ctx : Context k Γ) (a₁ a₁' a₂' : InstanceArgs 0 [] Δ)
    {Γ' : Scope} (β : Ren Γ' Γ) (ν₁ ν₂ : Nesting α Γ') (θ₁ θ₂ θ₁' θ₂' : Subst 0 [] Γ') :
    Prop where
  /-- The substitutions of the first pair are equal. -/
  eqSubst : EqSubst sig ι (ctx.atLevels ρ) (fun x => θ₁ (β x)) (fun x => θ₂ (β x))
  /-- The substitutions of the second pair are read at the nestings. -/
  nest : NestSubst sig ι R.tied (R.rd use) (ctx.atLevels ρ) @β @ν₁ @ν₂ @θ₁ @θ₂ @θ₁' @θ₂'
  /-- The first substitution of the first pair gives the arguments `ā₁`. -/
  args₁ : (as.atLevels ρ).subst (fun x => θ₁ (β x)) = a₁
  /-- The first substitution of the second pair gives the arguments `ā₁'`. -/
  args₁' : (as.atLevels ρ).subst (fun x => θ₁' (β x)) = a₁'
  /-- The second substitution of the second pair gives the arguments `ā₂'`. -/
  args₂' : (as.atLevels ρ).subst (fun x => θ₂' (β x)) = a₂'

theorem Subst.append_liftN_ren {Γ Γ' : Scope} {n : Nat} (β : Ren Γ' Γ) (θ : Subst 0 [] Γ')
    (τ : Subst 0 [] (Scope.extend [] n)) :
    @Eq (Subst 0 [] (Γ.extend n)) (fun x => Subst.append θ τ (Ren.liftN n @β x))
      (Subst.append (fun x => θ (β x)) τ) :=
  Subst.ext (Subst.append_liftN_rename β (fun _ => rfl) τ)

/-- The scope of destructors is read with that of the arguments of a destructor, at equal
arguments. -/
theorem Reading.ScopeAt.append {R : Reading sig ι α I} {use : NestUse} {k : Nat} {ρ : Fin k → Nat}
    {Γ Δ : Scope} {as : InstanceArgs k Γ Δ} {ctx : Context k Γ} {a₁ a₁' a₂' : InstanceArgs 0 [] Δ}
    {Γ' : Scope} {β : Ren Γ' Γ} {ν₁ ν₂ : Nesting α Γ'} {θ₁ θ₂ θ₁' θ₂' : Subst 0 [] Γ'}
    (h : R.ScopeAt use ρ as ctx a₁ a₁' a₂' @β @ν₁ @ν₂ @θ₁ @θ₂ @θ₁' @θ₂') {ps : List Parameter}
    (Θ : Telescope k Γ ps) {τ₁ τ₂ : Subst 0 [] (Scope.extend [] ps.length)}
    (hτ : EqSubst sig ι (Context.empty.append (((Θ.rename β).atLevels ρ).subst θ₁)) τ₁ τ₂) :
    R.ScopeAt use ρ (as.rename (Ren.weakenN ps.length)) (ctx.append Θ) a₁ a₁' a₂'
      (Ren.liftN ps.length @β) (Nesting.liftN ps.length @ν₁) (Nesting.liftN ps.length @ν₂)
      (Subst.append θ₁ τ₁) (Subst.append θ₂ τ₂) (Subst.append θ₁' τ₁) (Subst.append θ₂' τ₂) := by
  have eas : ∀ (θ : Subst 0 [] Γ') (τ : Subst 0 [] (Scope.extend [] ps.length)),
      ((as.rename (Ren.weakenN ps.length)).atLevels ρ).subst
        (fun x => Subst.append θ τ (Ren.liftN ps.length @β x)) =
          (as.atLevels ρ).subst (fun x => θ (β x)) :=
    fun θ τ => (InstanceArgs.atLevels_rename_subst _ _ _ _).trans
      (congrArg (fun σ => InstanceArgs.subst σ (as.atLevels ρ))
        (Subst.ext fun x => (Subst.append_liftN_rename β (fun _ => rfl) τ _).trans
          (Subst.append_weakenN _ τ x)))
  refine ⟨?_, ?_, (eas _ _).trans h.args₁, (eas _ _).trans h.args₁', (eas _ _).trans h.args₂'⟩
  · rw [Θ.atLevels_rename_subst ρ @β] at hτ
    rw [Context.atLevels, Context.substLevels_append]
    exact (EqSubst.congr (Subst.append_liftN_ren β θ₁ τ₁) (Subst.append_liftN_ren β θ₂ τ₂)).2
      ((EqSubst.append_append_iff _ _ _ _ τ₁ τ₂).2 ⟨h.eqSubst, hτ⟩)
  · rw [Context.atLevels, Context.substLevels_append]
    exact h.nest.append (Θ.atLevels ρ) τ₁ τ₂

/-- Two instances of a type of the block that `S` holds, at the uniform arguments of the second pair
and at arguments of the parameters that vary that the equality relates beside the first arguments of
the first pair, are read at the marks. -/
theorem Reading.BlockAt.withVarying {R : Reading sig ι α I} {i : I} {decl : TypeDeclaration}
    {J : Instance decl.sorts decl.grades} {S : Name → Prop} {ρ : Fin decl.levels → Nat}
    {m₁ m₂ : Name → α} {a₁ a₂ a₁' a₂' : InstanceArgs 0 [] decl.scope}
    (h : R.BlockAt i decl J S ρ m₁ m₂ a₁ a₂ a₁' a₂') {D : Name} (hD : D ∈ decl.names) (hS : S D)
    {Γ : Scope} {as : InstanceArgs decl.levels Γ decl.scope} {σ₁ : Subst 0 [] Γ}
    (ha₁ : (as.atLevels ρ).subst σ₁ = a₁) {b₁ b₂ : Args 0 [] decl.varyingParams}
    (hb : EqSubst sig ι (Context.empty.append
      (((decl.varyingTelescope J Level.var as).atLevels ρ).subst σ₁)) b₁.toSubst b₂.toSubst) :
    R.blk i (m₁ D) (m₂ D)
      (((decl.blockInstance J D (.identity decl.scope)).atLevels ρ).subst
        ((a₁'.uniform decl.varying).withVarying b₁).toSubst)
      (((decl.blockInstance J D (.identity decl.scope)).atLevels ρ).subst
        ((a₂'.uniform decl.varying).withVarying b₂).toSubst) := by
  rw [decl.varyingTelescope_atLevels_subst, ha₁] at hb
  exact h.block D hD hS _ _
    (EqSubst.withVarying decl.varying _ (EqSubst.split_varying decl.varying _ h.args).1 hb)

/-- The clauses of a reading for the result `B` of a destructor over the telescope `Θ`, of the sort
`κ₁`: without position at the marks and in the scope, it is equal at the first substitutions, and
the second ones give it the same types, and with a position, it is read at its nestings in every
sort of the reading that is `κ₁`, and is a type of a sort of the quality of `κ₁`. -/
def Reading.ReadsResult (R : Reading sig ι α I) (use : NestUse) (κ₁ : Universe 0)
    (m₁ m₂ : Name → Option α) {Γ : Scope} {ps : List Parameter} (ν₁ ν₂ : Nesting α Γ)
    (θ₁ θ₂ θ₁' θ₂' : Subst 0 [] Γ) (Θ : Telescope 0 Γ ps) (B : Term 0 (Γ.extend ps.length)) :
    Prop :=
  (B.nest m₁ (Nesting.liftN ps.length @ν₁) = .plain ∧
    B.nest m₂ (Nesting.liftN ps.length @ν₂) = .plain ∧
    (∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append (Θ.subst θ₁)) τ₁ τ₂ →
      ValidEqTerm₀ sig ι (B.subst (Subst.append θ₁ τ₁)) (B.subst (Subst.append θ₂ τ₂))
        (.sort κ₁)) ∧
    (∀ τ, B.subst (Subst.append θ₁' τ) = B.subst (Subst.append θ₁ τ)) ∧
    ∀ τ, B.subst (Subst.append θ₂' τ) = B.subst (Subst.append θ₂ τ)) ∨
  B.nest m₁ (Nesting.liftN ps.length @ν₁) ≠ .plain ∧
    B.nest m₂ (Nesting.liftN ps.length @ν₂) ≠ .plain ∧
    ∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append (Θ.subst θ₁)) τ₁ τ₂ →
      (∀ j, R.ok j κ₁ → R.rd use j (B.nest m₁ (Nesting.liftN ps.length @ν₁))
        (B.nest m₂ (Nesting.liftN ps.length @ν₂)) (B.subst (Subst.append θ₁' τ₁))
        (B.subst (Subst.append θ₂' τ₂))) ∧
      (∃ k, (B.subst (Subst.append θ₁' τ₁)).IsTypeOfSort sig κ₁.quality k) ∧
        ∃ k, (B.subst (Subst.append θ₂' τ₂)).IsTypeOfSort sig κ₁.quality k

/-- The result `B` of a destructor of a codata type of a block, over the telescope `Θ` in the
context `ctx`, is read at the marks of the block and at the nestings of the scope in which it is
strictly positive, whenever the block and the scope are. -/
def Reading.ReadsResults (R : Reading sig ι α I) (use : NestUse) (marks : Name → Nat → Prop)
    {decl : TypeDeclaration} (J : Instance decl.sorts decl.grades) {Γ : Scope}
    (as : InstanceArgs decl.levels Γ decl.scope) (ctx : Context decl.levels Γ)
    (κ₁ : Universe decl.levels) {ps : List Parameter} (Θ : Telescope decl.levels Γ ps)
    (B : Term decl.levels (Γ.extend ps.length)) : Prop :=
  ∀ ⦃i : I⦄ ⦃S : Name → Prop⦄ ⦃ρ : Fin decl.levels → Nat⦄ ⦃m₁ m₂ : Name → α⦄
    ⦃a₁ a₂ a₁' a₂' : InstanceArgs 0 [] decl.scope⦄,
    R.BlockAt i decl J S ρ m₁ m₂ a₁ a₂ a₁' a₂' → use.Admits S (B.blockNest decl.names) →
    ∀ ⦃Γ' : Scope⦄ ⦃β : Ren Γ' Γ⦄ ⦃ν₁ ν₂ : Nesting α Γ'⦄ ⦃θ₁ θ₂ θ₁' θ₂' : Subst 0 [] Γ'⦄,
    (∀ (e : Scope.Entry) (x : Var Γ' e), (ν₁ x).isPlain = false →
      Term.Positive marks (x.weakenN ps.length) (B.rename (Ren.liftN ps.length @β))) →
    R.ScopeAt use ρ as ctx a₁ a₁' a₂' @β @ν₁ @ν₂ @θ₁ @θ₂ @θ₁' @θ₂' →
    R.ReadsResult use (κ₁.atLevels ρ) (Nest.marks decl.names m₁) (Nest.marks decl.names m₂) @ν₁
      @ν₂ @θ₁ @θ₂ @θ₁' @θ₂' ((Θ.rename β).atLevels ρ)
      ((B.rename (Ren.liftN ps.length @β)).atLevels ρ)

/-- The destructors `d̄` of a codata type of a block, in the context `ctx`, are read at the marks of
the block and at the nestings of the scope in which they are strictly positive, whenever the block
and the scope are. -/
def Reading.ReadsDestructors (R : Reading sig ι α I) (use : NestUse) (marks : Name → Nat → Prop)
    {decl : TypeDeclaration} (J : Instance decl.sorts decl.grades) {Γ : Scope} {ns : List Name}
    (ν₀ : Nesting Nat Γ) (as : InstanceArgs decl.levels Γ decl.scope) (ctx : Context decl.levels Γ)
    (ds : Destructors decl.levels Γ ns) : Prop :=
  ∀ ⦃i : I⦄ ⦃S : Name → Prop⦄ ⦃ρ : Fin decl.levels → Nat⦄ ⦃m₁ m₂ : Name → α⦄
    ⦃a₁ a₂ a₁' a₂' : InstanceArgs 0 [] decl.scope⦄,
    R.BlockAt i decl J S ρ m₁ m₂ a₁ a₂ a₁' a₂' →
    (∀ ν ∈ ds.nest decl.names, use.Admits S ν) →
    ∀ ⦃Γ' : Scope⦄ ⦃β : Ren Γ' Γ⦄ ⦃ν₁ ν₂ : Nesting α Γ'⦄ ⦃θ₁ θ₂ θ₁' θ₂' : Subst 0 [] Γ'⦄,
    (∀ (e : Scope.Entry) (x : Var Γ e), (ν₀ x).isPlain = true → (ν₁ (β x)).isPlain = true) →
    (∀ (e : Scope.Entry) (x : Var Γ' e), (ν₁ x).isPlain = false →
      Destructors.Positive marks x (ds.rename β)) →
    R.ScopeAt use ρ as ctx a₁ a₁' a₂' @β @ν₁ @ν₂ @θ₁ @θ₂ @θ₁' @θ₂' →
    R.dr use i (Nest.marks decl.names m₁) (Nest.marks decl.names m₂) @ν₁ @ν₂
      ((ds.rename β).atLevels ρ) @θ₁' @θ₂'

section

variable {R : Reading sig ι α I} {use : NestUse} {sigT : Signature} {decl : TypeDeclaration}
  {J : Instance decl.sorts decl.grades} {Γ : Scope} {as : InstanceArgs decl.levels Γ decl.scope}
  {ctx : Context decl.levels Γ} {κ₁ : Universe decl.levels} {ps : List Parameter}
  {Θ : Telescope decl.levels Γ ps} {B : Term decl.levels (Γ.extend ps.length)}

/-- A result typed in a signature before the block is read. -/
theorem Reading.readsResults (hS : TypingSound sig ι) (hent : sig.ValidEntries ι sigT)
    (hread : ReadsNested sig ι R.tied (R.rd use) sigT (use.marks sigT))
    (fresh : ∀ e ∈ sigT, ∀ D ∈ decl.names, D ∉ e.names)
    (hB : HasType sigT (ctx.append Θ) B (.sort κ₁)) :
    R.ReadsResults use (use.marks sigT decl) J as ctx κ₁ Θ B := by
  intro i S ρ m₁ m₂ a₁ a₂ a₁' a₂' _ _ Γ' β ν₁ ν₂ θ₁ θ₂ θ₁' θ₂' hBpos hsc
  have hpos : ∀ (e : Scope.Entry) (z : Var (Γ'.extend ps.length) e),
      (Nesting.liftN ps.length @ν₁ z).isPlain = false →
      Term.Positive (use.marks sigT decl) z (B.rename (Ren.liftN ps.length @β)) := fun e z hz => by
    obtain ⟨x, rfl, hx⟩ := Nesting.exists_of_liftN _ z fun h => by
      rw [h] at hz
      exact nomatch hz
    exact hBpos e x (Nest.isPlain_eq_false hx)
  have hBv : ∀ τ₁ τ₂,
      EqSubst sig ι (Context.empty.append (((Θ.rename β).atLevels ρ).subst θ₁)) τ₁ τ₂ →
      ValidEqTerm₀ sig ι
        (((B.rename (Ren.liftN ps.length @β)).atLevels ρ).subst (Subst.append θ₁ τ₁))
        (((B.rename (Ren.liftN ps.length @β)).atLevels ρ).subst (Subst.append θ₂ τ₂))
        (.sort (κ₁.atLevels ρ)) := fun τ₁ τ₂ hτ => by
    rw [B.atLevels_rename_subst, B.atLevels_rename_subst]
    exact (hS.hasType hent hB ρ).2 _ _ (hsc.append Θ hτ).eqSubst
  have hm : ∀ (m : Name → α) (ν : Nesting α Γ'),
      ((B.rename (Ren.liftN ps.length @β)).atLevels ρ).nest (Nest.marks decl.names m)
        (Nesting.liftN ps.length @ν) = (B.rename (Ren.liftN ps.length @β)).nest (fun _ => none)
          (Nesting.liftN ps.length @ν) := fun m ν =>
    (Term.nest_substLevels _ _ _).trans
      (Term.nest_marks_rename fresh m hB (Ren.liftN ps.length @β) _)
  have hiso := (Term.nest_isPlain_congr (Nesting.liftN_isPlain_congr ps.length fun _ x =>
    hsc.nest.isPlain x) (B.rename (Ren.liftN ps.length @β))).symm
  cases hpl : ((B.rename (Ren.liftN ps.length @β)).nest (fun _ => none)
      (Nesting.liftN ps.length @ν₁)).isPlain with
  | true =>
    have havoids : ∀ (e : Scope.Entry) (z : Var (Γ'.extend ps.length) e),
        (Nesting.liftN ps.length @ν₁ z).isPlain = false →
        ((B.rename (Ren.liftN ps.length @β)).atLevels ρ).Avoids z := fun e z hz =>
      (Term.Positive.avoids (ν := Nesting.liftN ps.length @ν₁)
        (fun h => by rw [h] at hz; exact nomatch hz) (hpos e z hz)
        (Nest.isPlain_iff.1 hpl)).substLevels _
    exact .inl ⟨(hm _ _).trans (Nest.isPlain_iff.1 hpl),
      (hm _ _).trans (Nest.isPlain_iff.1 (hiso.trans hpl)), hBv,
      fun τ => ((hsc.nest.append (Θ.atLevels ρ) τ τ).term_eq havoids).1,
      fun τ => ((hsc.nest.append (Θ.atLevels ρ) τ τ).term_eq havoids).2⟩
  | false =>
    refine .inr ⟨fun h => ?_, fun h => ?_, fun τ₁ τ₂ hτ => ⟨fun j hj => ?_, ?_⟩⟩
    · rw [← hm m₁, h] at hpl
      exact nomatch hpl
    · rw [← hiso, ← hm m₂, h] at hpl
      exact nomatch hpl
    · rw [hm, hm]
      exact hread hB decl fresh ρ (Ren.liftN ps.length @β) hpos (hsc.append Θ hτ).eqSubst
        (hsc.append Θ hτ).nest j (R.plain hj (Universe.preorder.refl _) (hBv τ₁ τ₂ hτ))
    · obtain ⟨w, hw, k, hk⟩ := (hBv τ₁ τ₂ hτ).isTypeOfSort
      exact Term.nestQuality hS hent ρ (Ren.liftN ps.length @β) B hB hpos
        (hsc.append Θ hτ).eqSubst (hsc.append Θ hτ).nest hpl _ w k hw hk

/-- The result of a recursive destructor, an instance of a type of the block at the uniform
parameters and at typed arguments of the parameters that vary, is read. -/
theorem Reading.readsResults_recursive (hS : TypingSound sig ι) (hent : sig.ValidEntries ι sigT)
    {marks : Name → Nat → Prop}
    (hu : ∀ D ∈ decl.names, ∀ j < decl.uniformScope.length + decl.varying, marks D j →
      j < decl.uniformScope.length) {D : Name} (hD : D ∈ decl.names)
    {bs : Args decl.levels (Γ.extend ps.length) decl.varyingParams}
    (hbs : HasArgs sigT (ctx.append Θ) bs
      (decl.varyingTelescope J Level.var (as.rename (Ren.weakenN ps.length)))) :
    R.ReadsResults use marks J as ctx (decl.sort J) Θ
      (decl.blockInstance J D
        (((as.rename (Ren.weakenN ps.length)).uniform decl.varying).withVarying bs)) := by
  intro i S ρ m₁ m₂ a₁ a₂ a₁' a₂' hblk hadm Γ' β ν₁ ν₂ θ₁ θ₂ θ₁' θ₂' hBpos hsc
  have hbsav : ∀ (e : Scope.Entry) (z : Var (Γ'.extend ps.length) e),
      (Nesting.liftN ps.length @ν₁ z).isPlain = false →
      ((bs.rename (Ren.liftN ps.length @β)).atLevels ρ).Avoids z := fun e z hz => by
    obtain ⟨x, rfl, hx⟩ := Nesting.exists_of_liftN _ z fun h => by
      rw [h] at hz
      exact nomatch hz
    have h := Term.Positive.inst_args (hBpos e x (Nest.isPlain_eq_false hx))
    rw [InstanceArgs.withVarying_rename] at h
    exact (InstanceArgs.Positive.withVarying_avoids _ _ (hu D hD) h).1.substLevels _
  have hm : ∀ (m : Name → α) (ν : Nesting α Γ'),
      ((((decl.blockInstance J D (((as.rename (Ren.weakenN ps.length)).uniform
        decl.varying).withVarying bs)).rename (Ren.liftN ps.length @β)).atLevels ρ).nest
          (Nest.marks decl.names m) (Nesting.liftN ps.length @ν)) = .direct (m D) := fun m ν => by
    refine (Term.nest_substLevels _ _ _).trans ?_
    simp [TypeDeclaration.blockInstance, Term.rename, Term.nest, Nest.marks, hD]
  have hSD : S D := hadm.1 D (by
    have h : (decl.blockInstance J D (((as.rename (Ren.weakenN ps.length)).uniform
        decl.varying).withVarying bs)).blockNest decl.names = .direct D := by
      simp [Term.blockNest, TypeDeclaration.blockInstance, Term.nest, Nest.marks, hD]
    rw [h]
    exact .direct)
  refine .inr ⟨fun h => ?_, fun h => ?_, fun τ₁ τ₂ hτ => ⟨fun j hj => ?_, ?_, ?_⟩⟩
  · rw [hm] at h
    exact nomatch h
  · rw [hm] at h
    exact nomatch h
  · have hsc' := hsc.append Θ hτ
    obtain ⟨hb₁, hb₂⟩ := (hsc.nest.append (Θ.atLevels ρ) τ₁ τ₂).args_eq hbsav
    rw [Args.atLevels_rename_subst, Args.atLevels_rename_subst] at hb₁ hb₂
    rw [hm, hm, Term.atLevels_rename_subst, Term.atLevels_rename_subst,
      decl.blockInstance_withVarying_atLevels_subst, decl.blockInstance_withVarying_atLevels_subst,
      hsc'.args₁', hsc'.args₂', hb₁, hb₂]
    exact R.direct hblk.ok hj
      (hblk.withVarying hD hSD hsc'.args₁ ((hS.hasArgs hent hbs ρ).2 _ _ hsc'.eqSubst))
  · rw [Term.atLevels_rename_subst]
    exact decl.blockInstance_isTypeOfSort hblk.entry J hD _ ρ _
  · rw [Term.atLevels_rename_subst]
    exact decl.blockInstance_isTypeOfSort hblk.entry J hD _ ρ _

/-- The result of a nested destructor, a type over the type variables of the block at the
abstractions of its types, is read. -/
theorem Reading.readsResults_nestedBlock (hS : TypingSound sig ι) (hd : sig.Distinct)
    (hent : sig.ValidEntries ι sigT) (hpre : sigT.HasPrelude)
    (hread : ReadsNested sig ι R.tied (R.rd use) sigT (use.marks sigT))
    (fresh : ∀ e ∈ sigT, ∀ D ∈ decl.names, D ∉ e.names)
    (hu : ∀ D ∈ decl.names, ∀ j < decl.uniformScope.length + decl.varying, use.marks sigT decl D j →
      j < decl.uniformScope.length)
    (hq : (decl.sort J).quality = .type)
    {A₀ : Term decl.levels
      ((Γ.extend ps.length).extendBy (.family decl.varyingParams) decl.names.length)}
    {νs : List (Nest Name)}
    (hn : (A₀.subst (decl.blockFamilies J (as.rename (Ren.weakenN ps.length)))).blockNest
      decl.names = .inst νs)
    (hA₀ : HasType sigT ((ctx.append Θ).blockVariables
      (decl.varyingTelescope J Level.var (as.rename (Ren.weakenN ps.length))) (decl.sort J)
      decl.names.length) A₀ (.sort κ₁))
    (hpos : ∀ {e : Scope.Entry}
      (z : Var (Scope.extendBy [] (.family decl.varyingParams) decl.names.length) e),
      Term.Positive (sigT.MapsIn decl) (Ren.liftBy _ _ Ren.empty z) A₀) :
    R.ReadsResults use (use.marks sigT decl) J as ctx κ₁ Θ
      (A₀.subst (decl.blockFamilies J (as.rename (Ren.weakenN ps.length)))) := by
  intro i S ρ m₁ m₂ a₁ a₂ a₁' a₂' hblk hadm Γ' β ν₁ ν₂ θ₁ θ₂ θ₁' θ₂' hBpos hsc
  obtain rfl : use = .map := Decidable.of_not_not fun h => hadm.2 h νs hn
  have hnest : ∀ (m : Name → α) (ν : Nesting α Γ'),
      (((A₀.subst (decl.blockFamilies J (as.rename (Ren.weakenN ps.length)))).rename
        (Ren.liftN ps.length @β)).atLevels ρ).nest (Nest.marks decl.names m)
          (Nesting.liftN ps.length @ν) =
        (A₀.subst (decl.blockFamilies J (as.rename (Ren.weakenN ps.length)))).nest
          (Nest.marks decl.names m)
          (fun x => Nesting.liftN ps.length @ν (Ren.liftN ps.length @β x)) := fun m ν =>
    (Term.nest_substLevels _ _ _).trans (Term.nest_rename _ _ (fun _ _ => rfl) _)
  have hnp : ∀ (m : Name → α) (ν : Nesting α (Γ.extend ps.length)),
      ((A₀.subst (decl.blockFamilies J (as.rename (Ren.weakenN ps.length)))).nest
        (Nest.marks decl.names m) @ν).isPlain = false := fun m ν => by
    cases h : ((A₀.subst (decl.blockFamilies J (as.rename (Ren.weakenN ps.length)))).nest
        (Nest.marks decl.names m) @ν).isPlain with
    | false => rfl
    | true =>
      have h' := Term.nest_marks_isPlain_mono (m := Nest.marks decl.names id)
        (ν := Nesting.plain) (fun D hD => by
          by_cases hD' : D ∈ decl.names <;> simp [Nest.marks, hD'] at hD ⊢) (fun _ _ _ => rfl) _ h
      rw [show (A₀.subst (decl.blockFamilies J (as.rename (Ren.weakenN ps.length)))).nest
        (Nest.marks decl.names id) Nesting.plain = .inst νs from hn] at h'
      exact nomatch h'
  have hposΓ : ∀ {e : Scope.Entry} (y : Var (Γ.extend ps.length) e),
      (Nesting.liftN ps.length @ν₁ (Ren.liftN ps.length @β y)).isPlain = false →
      Term.Positive (sigT.MapsIn decl) (Ren.weakenBy _ decl.names.length y) A₀ := fun y hy => by
    obtain ⟨x, hx, hx'⟩ := Nesting.exists_of_liftN _ _ fun h => by
      rw [h] at hy
      exact nomatch hy
    refine Term.Positive.of_blockFamilies decl hu J
      (as.rename (Ren.weakenN ps.length)) (Ren.liftN ps.length @β) y ?_
    rw [hx]
    exact hBpos _ x (Nest.isPlain_eq_false hx')
  have key := fun τ₁ τ₂ hτ =>
    have hsc' := hsc.append Θ (τ₁ := τ₁) (τ₂ := τ₂) hτ
    Term.reads_blockFamilies (rd := R.rd .map) (rdH := R.rd .map) hS hd hent hpre hblk.entry fresh J
      (as.rename (Ren.weakenN ps.length)) hq hA₀ hpos ρ hposΓ hsc'.eqSubst hsc'.nest.comp m₁ m₂
      (fun ht D hD τ₁' τ₂' hτ' => by
        obtain ⟨b₁, rfl⟩ := Subst.exists_args _ @τ₁'
        obtain ⟨b₂, rfl⟩ := Subst.exists_args _ @τ₂'
        rw [decl.blockInstance_boundVarying_atLevels_subst,
          decl.blockInstance_boundVarying_atLevels_subst, hsc'.args₁', hsc'.args₂']
        rw [decl.varyingTelescope_atLevels_subst, hsc'.args₁] at hτ'
        exact hblk.inst ht D hD _ _
          (EqSubst.withVarying decl.varying _ (EqSubst.split_varying decl.varying _ hblk.args).1
            hτ'))
      (fun hΛ hE hNS _ s hr => by
        have h := hread hA₀ decl fresh ρ (fun x => x) (fun e x hx => by
          rw [Term.rename_id]
          rcases Var.cases_extendBy _ x with ⟨y, rfl⟩ | ⟨z, rfl⟩
          · rw [hΛ y] at hx
            exact hposΓ y hx
          · exact hpos z) hE hNS s (by rw [Term.rename_id]; exact hr)
        rwa [Term.rename_id] at h)
      (fun D hD hh s U₁ U₂ hU hr τ₁' τ₂' hτ' => by
        obtain ⟨b₁, rfl⟩ := Subst.exists_args _ @τ₁'
        obtain ⟨b₂, rfl⟩ := Subst.exists_args _ @τ₂'
        rw [decl.blockInstance_boundVarying_atLevels_subst,
          decl.blockInstance_boundVarying_atLevels_subst, hsc'.args₁', hsc'.args₂']
        exact R.direct hblk.ok (R.ok_of_plain hblk.ok hq hU hr)
          (hblk.withVarying hD (hadm.1 D hh) hsc'.args₁ hτ'))
  refine .inr ⟨fun h => ?_, fun h => ?_, fun τ₁ τ₂ hτ => ⟨fun j hj => ?_, ?_⟩⟩
  · have h' := hnp m₁ (fun x => Nesting.liftN ps.length @ν₁ (Ren.liftN ps.length @β x))
    rw [← hnest, h] at h'
    exact nomatch h'
  · have h' := hnp m₂ (fun x => Nesting.liftN ps.length @ν₂ (Ren.liftN ps.length @β x))
    rw [← hnest, h] at h'
    exact nomatch h'
  · rw [hnest, hnest, Term.atLevels_rename_subst, Term.atLevels_rename_subst]
    exact (key τ₁ τ₂ hτ).1 j fun _ _ h =>
      ⟨R.plain hj (Universe.preorder.refl _) h, R.plain hj (Universe.preorder.refl _) h⟩
  · rw [Term.atLevels_rename_subst, Term.atLevels_rename_subst]
    exact (key τ₁ τ₂ hτ).2 (hnp _ _)

/-- A destructor whose result is read is read with the destructors after it, which are read at
abstractions that are equal when the result has no position. -/
theorem Reading.reads_cons (hS : TypingSound sig ι) (hent : sig.ValidEntries ι sigT)
    {marks : Name → Nat → Prop} {d : Name} {ns : List Name} {p q ς : Grade}
    {ψ : ResultOwnership Grade ps.length}
    {ds : Destructors decl.levels (.secondOrder ps ψ :: Γ) ns}
    (hΘ : WfTelescope sigT ctx Θ ⟨.type, (decl.sort J).level⟩) (hκ : κ₁ ≼ decl.sort J)
    (hB : R.ReadsResults use marks J as ctx κ₁ Θ B)
    {i : I} {S : Name → Prop} {ρ : Fin decl.levels → Nat} {m₁ m₂ : Name → α}
    {a₁ a₂ a₁' a₂' : InstanceArgs 0 [] decl.scope}
    (hblk : R.BlockAt i decl J S ρ m₁ m₂ a₁ a₂ a₁' a₂')
    (hadm : use.Admits S (B.blockNest decl.names))
    {Γ' : Scope} {β : Ren Γ' Γ} {ν₁ ν₂ : Nesting α Γ'} {θ₁ θ₂ θ₁' θ₂' : Subst 0 [] Γ'}
    (hpos : ∀ (e : Scope.Entry) (x : Var Γ' e), (ν₁ x).isPlain = false →
      Destructors.Positive marks x ((Destructors.cons (d := d) p q ς Θ B κ₁ ψ ds).rename β))
    (hsc : R.ScopeAt use ρ as ctx a₁ a₁' a₂' @β @ν₁ @ν₂ @θ₁ @θ₂ @θ₁' @θ₂')
    (hds : ∀ f₁ f₂, (((B.rename (Ren.liftN ps.length @β)).atLevels ρ).nest
        (Nest.marks decl.names m₁) (Nesting.liftN ps.length @ν₁) = .plain →
        ∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append (((Θ.rename β).atLevels ρ).subst θ₁)) τ₁ τ₂ →
          ValidEqTerm₀ sig ι (f₁.subst τ₁) (f₂.subst τ₂)
            (((B.rename (Ren.liftN ps.length @β)).atLevels ρ).subst (Subst.append θ₁ τ₁))) →
      R.dr use i (Nest.marks decl.names m₁) (Nest.marks decl.names m₂)
        (Nesting.lift (e := .secondOrder ps ψ) @ν₁) (Nesting.lift (e := .secondOrder ps ψ) @ν₂)
        ((ds.rename (Ren.lift @β)).atLevels ρ) (Subst.snoc (e := .secondOrder ps ψ) θ₁' f₁)
        (Subst.snoc (e := .secondOrder ps ψ) θ₂' f₂)) :
    R.dr use i (Nest.marks decl.names m₁) (Nest.marks decl.names m₂) @ν₁ @ν₂
      (((Destructors.cons (d := d) p q ς Θ B κ₁ ψ ds).rename β).atLevels ρ) @θ₁' @θ₂' := by
  obtain ⟨hΘ₁, hΘ₂⟩ := hsc.nest.telescope_eq fun e x hx => (hpos e x hx).cons_inv.1.substLevels
    fun i => .ofNat (ρ i)
  have hΘv : ValidEqTelescope₀ sig ι ⟨.type, ((decl.sort J).atLevels ρ).level⟩
      (((Θ.rename β).atLevels ρ).subst θ₁) (((Θ.rename β).atLevels ρ).subst θ₂) := by
    rw [Θ.atLevels_rename_subst ρ @β, Θ.atLevels_rename_subst ρ @β]
    exact (hS.wfTelescope hent hΘ ρ).2 _ _ hsc.eqSubst
  have hκ' : κ₁.atLevels ρ ≼ (decl.sort J).atLevels ρ := Universe.substLevels_bounded _ hκ
  rcases hB hblk hadm (fun e x hx => (hpos e x hx).cons_inv.2.1) hsc with
    ⟨hpl₁, hpl₂, hBv, hB₁, hB₂⟩ | ⟨hn₁, hn₂, h⟩
  · exact R.plain_head hblk.ok hpl₁ hpl₂ hΘv hΘ₁ hΘ₂ hκ' hBv hB₁ hB₂ fun f₁ f₂ hf =>
      hds f₁ f₂ fun _ => hf
  · exact R.nested_head hblk.ok hn₁ hn₂ hΘv hΘ₁ hΘ₂ hκ' (fun j hj τ₁ τ₂ hτ => (h τ₁ τ₂ hτ).1 j hj)
      (fun τ₁ τ₂ hτ => (h τ₁ τ₂ hτ).2) fun f₁ f₂ => hds f₁ f₂ fun hpl => absurd hpl hn₁

/-- A destructor whose result is read is read with the destructors after it, which do not depend on
it. -/
theorem Reading.ReadsDestructors.skip (hS : TypingSound sig ι) (hent : sig.ValidEntries ι sigT)
    {marks : Name → Nat → Prop} {d : Name} {ns : List Name} {p q ς : Grade}
    {ψ : ResultOwnership Grade ps.length} {ν₀ : Nesting Nat Γ} {ds : Destructors decl.levels Γ ns}
    (hds : R.ReadsDestructors use marks J @ν₀ as ctx ds)
    (hΘ : WfTelescope sigT ctx Θ ⟨.type, (decl.sort J).level⟩) (hκ : κ₁ ≼ decl.sort J)
    (hB : R.ReadsResults use marks J as ctx κ₁ Θ B) :
    R.ReadsDestructors use marks J @ν₀ as ctx
      (.cons (d := d) p q ς Θ B κ₁ ψ (ds.rename Ren.weaken)) := by
  intro i S ρ m₁ m₂ a₁ a₂ a₁' a₂' hblk hadm Γ' β ν₁ ν₂ θ₁ θ₂ θ₁' θ₂' hν₀ hpos hsc
  have hds_eq : (ds.rename Ren.weaken).rename (Ren.lift (e := .secondOrder ps ψ) @β) =
      ds.rename (fun x => .succ (e' := .secondOrder ps ψ) (β x)) :=
    Destructors.rename_rename_of (fun _ => rfl) ds
  refine Reading.reads_cons hS hent hΘ hκ hB hblk (hadm _ List.mem_cons_self) hpos hsc
    fun f₁ f₂ _ => ?_
  rw [hds_eq]
  exact hds hblk
    (fun ν h => hadm ν (List.mem_cons_of_mem _ (by rw [Destructors.nest_rename]; exact h)))
    (β := fun x => .succ (e' := .secondOrder ps ψ) (β x))
    (θ₁ := Subst.snoc (e := .secondOrder ps ψ) θ₁ f₁)
    (θ₂ := Subst.snoc (e := .secondOrder ps ψ) θ₂ f₂) hν₀
    (fun e z hz => match z, hz with
      | .zero, hz => nomatch hz
      | .succ x, hz => hds_eq ▸ (hpos e x hz).cons_inv.2.2)
    ⟨hsc.eqSubst, hsc.nest.skip (.secondOrder ps ψ) f₁ f₂, hsc.args₁, hsc.args₁', hsc.args₂'⟩

end

/-- The destructors of a codata type of a block, typed in the signature before the block, are read
at the marks of the block, at the nestings of the parameters in which they are strictly positive. -/
theorem WfDestructors.reads (R : Reading sig ι α I) (hS : TypingSound sig ι) (hd : sig.Distinct)
    (use : NestUse) {sigT : Signature} {decl : TypeDeclaration}
    {J : Instance decl.sorts decl.grades} {Γ : Scope} {ns : List Name} {ν₀ : Nesting Nat Γ}
    {as : InstanceArgs decl.levels Γ decl.scope} {ctx : Context decl.levels Γ}
    {ds : Destructors decl.levels Γ ns} (h : WfDestructors sigT decl J @ν₀ as ctx ds (decl.sort J))
    (hent : sig.ValidEntries ι sigT)
    (hread : ReadsNested sig ι R.tied (R.rd use) sigT (use.marks sigT))
    (fresh : ∀ e ∈ sigT, ∀ D ∈ decl.names, D ∉ e.names)
    (hu : ∀ D ∈ decl.names, ∀ j < decl.uniformScope.length + decl.varying, use.marks sigT decl D j →
      j < decl.uniformScope.length) :
    R.ReadsDestructors use (use.marks sigT decl) J @ν₀ as ctx ds := by
  suffices H : Derivations.Conclusion
      (wfDestructors := fun sigT decl J {Γ _} ν₀ as ctx ds κ _ => κ = decl.sort J →
        sig.ValidEntries ι sigT → ReadsNested sig ι R.tied (R.rd use) sigT (use.marks sigT) →
        (∀ e ∈ sigT, ∀ D ∈ decl.names, D ∉ e.names) →
        (∀ D ∈ decl.names, ∀ j < decl.uniformScope.length + decl.varying,
          use.marks sigT decl D j → j < decl.uniformScope.length) →
        R.ReadsDestructors use (use.marks sigT decl) J @ν₀ as ctx ds) from
    H.wfDestructors h rfl hent hread fresh hu
  apply Derivations.induction
  case wfDestructors_nil =>
    intros
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    exact R.nil
  case wfDestructors_cons =>
    intro sigT decl J Γ ν as d ns ps ctx p q ς Θ B ψ ds κ₁ κ _ hν hΘ hB hκ hp hds hΘ_ih hB_ih
      hds_ih hκJ hent hread fresh hu
    subst hκJ
    intro i S ρ m₁ m₂ a₁ a₂ a₁' a₂' hblk hadm Γ' β ν₁ ν₂ θ₁ θ₂ θ₁' θ₂' hν₀ hpos hsc
    refine Reading.reads_cons hS hent hΘ hκ (Reading.readsResults hS hent hread fresh hB) hblk
      (hadm _ List.mem_cons_self) hpos hsc fun f₁ f₂ hf => ?_
    have hf := hf ((Term.nest_substLevels _ _ _).trans
      ((Term.nest_marks_rename fresh m₁ hB (Ren.liftN ps.length @β) _).trans (by
        rw [Term.nest_rename _ (Ren.liftN ps.length @β)
          (Nesting.liftN_rename ps.length (ν := fun x => ν₁ (β x)) fun _ _ => rfl) B]
        exact Nest.isPlain_iff.1
          (Term.nest_isPlain_mono (Nesting.liftN_isPlain_mono _ hν₀) B (by rw [hν]; rfl)))))
    have e : ∀ (θ : Subst 0 [] Γ') (f : Term 0 (Scope.extend [] ps.length)),
        @Eq (Subst 0 [] (.secondOrder ps ψ :: Γ))
          (fun x => Subst.snoc (e := .secondOrder ps ψ) θ f (Ren.lift @β x))
          (Subst.snoc (e := .secondOrder ps ψ) (fun x => θ (β x)) f) := fun θ f =>
      Subst.ext fun x => by cases x <;> rfl
    refine hds_ih rfl hent hread fresh hu hblk (β := Ren.lift @β)
      (fun ν h => hadm ν (List.mem_cons_of_mem _ h))
      (fun e z => match z with
        | .zero => fun _ => rfl
        | .succ x => hν₀ e x)
      (fun e z hz => match z, hz with
        | .zero, hz => nomatch hz
        | .succ x, hz => (hpos e x hz).cons_inv.2.2)
      ⟨(EqSubst.congr (e θ₁ f₁) (e θ₂ f₂)).2 ((EqSubst.secondOrder_iff _ _ _ ψ _ _).2
        ⟨hsc.eqSubst, fun τ₁ τ₂ hτ => ?_⟩), hsc.nest.lift _ _ ψ f₁ f₂,
        (InstanceArgs.atLevels_rename_subst _ _ _ _).trans hsc.args₁,
        (InstanceArgs.atLevels_rename_subst _ _ _ _).trans hsc.args₁',
        (InstanceArgs.atLevels_rename_subst _ _ _ _).trans hsc.args₂'⟩
    show ValidEqTerm₀ sig ι (f₁.subst τ₁) (f₂.subst τ₂)
      (((B.atLevels ρ).subst (Subst.liftN _ fun x => θ₁ (β x))).subst τ₁)
    rw [Term.subst_append, ← B.atLevels_rename_subst_append ρ @β]
    exact hf τ₁ τ₂ ((congrArg (fun Θ' => EqSubst sig ι (Context.empty.append Θ') τ₁ τ₂)
      (Θ.atLevels_rename_subst ρ @β θ₁)).mpr hτ)
  case wfDestructors_nested =>
    intro sigT decl J Γ ν as d ns ps ctx p q ς Θ B ψ ds κ₁ κ _ hν hΘ hB hκ hp hds hΘ_ih hB_ih
      hds_ih hκJ hent hread fresh hu
    subst hκJ
    exact (hds_ih rfl hent hread fresh hu).skip hS hent hΘ hκ
      (Reading.readsResults hS hent hread fresh hB)
  case wfDestructors_recursive =>
    intro sigT decl J Γ ν₀ as d ns ps ctx p q ς Θ ψ D ds κ bs hD hΘ hbs hp hds hΘ_ih hbs_ih hds_ih
      hκJ hent hread fresh hu
    subst hκJ
    exact (hds_ih rfl hent hread fresh hu).skip hS hent hΘ (Universe.preorder.refl _)
      (Reading.readsResults_recursive hS hent hu hD hbs)
  case wfDestructors_nestedBlock =>
    refine fun hn hΘ hA₀ hκ hq hpos hpre hp hds hΘ_ih hA₀_ih hds_ih => ?_
    intro hκJ hent hread fresh hu
    subst hκJ
    exact (hds_ih rfl hent hread fresh hu).skip hS hent hΘ hκ
      (Reading.readsResults_nestedBlock hS hd hent hpre hread fresh hu hq hn hA₀ hpos)
  all_goals intros; trivial

/-- Two substitutions that agree up to their levels at the variables without position agree up to
their levels, after the same arguments, at the variables without position of the scope extended by
these arguments. -/
theorem Subst.append_agree {α : Type} {Γ : Scope} {ν : Nesting α Γ} {θ θ' : Subst 0 [] Γ}
    (h : ∀ {e : Scope.Entry} (x : Var Γ e), (ν x).isPlain = true → Term.LevelEquiv (θ' x) (θ x))
    {n : Nat} (τ : Subst 0 [] (Scope.extend [] n)) {e : Scope.Entry} (z : Var (Γ.extend n) e)
    (hz : (Nesting.liftN n @ν z).isPlain = true) :
    Term.LevelEquiv (Subst.append θ' τ z) (Subst.append θ τ z) := by
  rcases Var.cases_extend _ z with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · rw [Nesting.liftN_weakenN] at hz
    rw [Subst.append_weakenN, Subst.append_weakenN]
    exact h y hz
  · rw [Subst.append_liftN_empty, Subst.append_liftN_empty]
    exact Term.LevelEquiv.refl _

/-- Two uniform arguments followed by the same arguments of the parameters that vary give a
parameter that varies the same abstraction. -/
theorem InstanceArgs.toSubst_withVarying_varying {k : Nat} {Γ Δ : Scope} {n : Nat}
    (a a' : InstanceArgs k Γ Δ) (bs : Args k Γ (List.replicate n ⟨.zero, .zero⟩))
    {e : Scope.Entry} (y : Var (Δ.extend n) e) (hy : Δ.length ≤ y.level) :
    (a.withVarying bs).toSubst y = (a'.withVarying bs).toSubst y :=
  InstanceArgs.toSubst_withVarying_of_le Δ.length a a' bs
    (fun z hz => absurd (Var.level_lt z) (Nat.not_lt.2 hz)) y hy

/-- The destructors `d̄` of a codata type of a block, typed in the signature `Σ_T`, hold, at the
result of each recursive destructor, an instance of a type `D₀` of the block, up to its levels, at
the uniform arguments of `ā'` and at arguments of the parameters that vary that the equality relates
beside the uniform arguments of `ā`, when their relation at the levels `L`, whose values are `ρ`,
and at the arguments `ā'` relates observations as which the observations compute, at arguments of
the destructor that the equality of its telescope relates.
The arguments `ā` and `ā'` are the same, up to their levels, at the parameters without position, in
which alone the arguments of the results of the recursive destructors are typed, so that the
observations by the destructors before, typed by the relation, are typed at `ā` too. -/
def Destructors.Closed (sig : Signature) (ι : Interpretation) (α : Type) (n : Nat)
    (sigT : Signature) (decl : TypeDeclaration) (J : Instance decl.sorts decl.grades) {Γ : Scope}
    {ns : List Name} (ν₀ : Nesting Nat Γ) (as : InstanceArgs decl.levels Γ decl.scope)
    (ctx : Context decl.levels Γ) (ds : Destructors decl.levels Γ ns) : Prop :=
  ∀ (ρ : Fin decl.levels → Nat) {L : Fin decl.levels → Level 0}, (∀ i, L i ≈ .ofNat (ρ i)) →
  ∀ {a a' : InstanceArgs 0 [] decl.scope},
    EqSubst sig ι ((decl.params J).atLevels ρ) a.toSubst a.toSubst →
  ∀ {Γ' : Scope} {β : Ren Γ' Γ} {ν₁ : Nesting α Γ'} {θ θ' : Subst 0 [] Γ'},
    (∀ (e : Scope.Entry) (x : Var Γ e), (ν₀ x).isPlain = true → (ν₁ (β x)).isPlain = true) →
    (∀ (e : Scope.Entry) (x : Var Γ' e), (ν₁ x).isPlain = false →
      Destructors.Positive (sigT.MapsIn decl) x (ds.rename β)) →
    (∀ {e : Scope.Entry} (x : Var Γ' e), (ν₁ x).isPlain = true → Term.LevelEquiv (θ' x) (θ x)) →
    (as.atLevels ρ).subst (fun x => θ (β x)) = a →
    (as.atLevels ρ).subst (fun x => θ' (β x)) = a' →
    EqSubst sig ι (ctx.atLevels ρ) (fun x => θ (β x)) (fun x => θ (β x)) →
  ∀ {ds' : Destructors decl.levels Γ' ns}, ds.rename β = ds' →
  ∀ {rs : Nat → Nest NestLeaf},
    (∀ i, (ds'.substLevels L).nestAt decl.names i = .plain → rs i = .plain) →
  ∀ {SE : ObsRel},
    DesRel sig ι n (fun m _ => levelRel sig ι m) .type rs (ds'.substLevels L) θ' SE →
  ∀ {f g : Observations}, SE g g → ObsEquiv sig ι .type (ds'.substLevels L) f g →
  ∀ {d : Name} {p q ς : Grade} {ps₁ : List Parameter} {Ξ : Scope}
    {Θ : Telescope 0 Ξ ps₁} {B : Term 0 (Ξ.extend ps₁.length)}
    {ψ : ResultOwnership Grade ps₁.length}
    (hp : (ds'.substLevels L).Pos d p q ς Ξ Θ B ψ) {D₀ : Name},
    B.blockNest decl.names = .direct D₀ →
  ∀ {SΘ : FieldsRel},
    TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain)
      (Θ.subst (hp.obsSubst f θ')) SΘ →
  ∀ ts : Args 0 [] ps₁, SΘ ts.terms ts.terms →
    ∃ bs : Args 0 [] decl.varyingParams,
      EqSubst sig ι ((decl.params J).atLevels ρ)
        ((a.uniform decl.varying).withVarying bs).toSubst
        ((a.uniform decl.varying).withVarying bs).toSubst ∧
      Term.LevelEquiv (B.subst (Subst.append (hp.obsSubst f θ') ts.toSubst))
        (((decl.blockInstance J D₀ (.identity decl.scope)).atLevels ρ).subst
          ((a'.uniform decl.varying).withVarying bs).toSubst)

/-- The destructors after a destructor that they do not depend on are closed with it, when its
result is an instance of the block at typed arguments of the parameters that vary where its nesting
is a position. -/
theorem Destructors.Closed.skip (hS : TypingSound sig ι) (hd : sig.Distinct) {n : Nat}
    {sigT : Signature} (hent : sig.ValidEntries ι sigT) {decl : TypeDeclaration}
    (hu : ∀ D ∈ decl.names, ∀ j < decl.uniformScope.length + decl.varying, sigT.MapsIn decl D j →
      j < decl.uniformScope.length)
    {J : Instance decl.sorts decl.grades} {Γ : Scope} {ν₀ : Nesting Nat Γ}
    {as : InstanceArgs decl.levels Γ decl.scope} {ctx : Context decl.levels Γ} {d : Name}
    {ns : List Name} {ps : List Parameter} {p q ς : Grade} {Θ : Telescope decl.levels Γ ps}
    {B : Term decl.levels (Γ.extend ps.length)} {κ₁ : Universe decl.levels}
    {ψ : ResultOwnership Grade ps.length} {ds : Destructors decl.levels Γ ns}
    (hrec : ∀ D, B.blockNest decl.names = .direct D → D ∈ decl.names ∧
      ∃ bs : Args decl.levels (Γ.extend ps.length) decl.varyingParams,
        HasArgs sigT (ctx.append Θ) bs
          (decl.varyingTelescope J Level.var (as.rename (Ren.weakenN ps.length))) ∧
        B = decl.blockInstance J D
          (((as.rename (Ren.weakenN ps.length)).uniform decl.varying).withVarying bs))
    (hds : Destructors.Closed sig ι α n sigT decl J @ν₀ as ctx ds) :
    Destructors.Closed sig ι α n sigT decl J @ν₀ as ctx
      (.cons (d := d) p q ς Θ B κ₁ ψ (ds.rename Ren.weaken)) := by
  intro ρ L hL a a' ha Γ' β ν₁ θ θ' hν₀ hpos hag ha₁ ha₁' hE ds' hds'
  have hds_eq : (ds.rename Ren.weaken).rename (Ren.lift (e := .secondOrder ps ψ) @β) =
      ds.rename (fun x => .succ (e' := .secondOrder ps ψ) (β x)) :=
    Destructors.rename_rename_of (fun _ => rfl) ds
  have hΘav : ∀ (e : Scope.Entry) (x : Var Γ' e), (ν₁ x).isPlain = false →
      ((Θ.rename β).atLevels ρ).Avoids x := fun e x hx =>
    (hpos e x hx).cons_inv.1.substLevels _
  have hdspos : ∀ (e : Scope.Entry) (x : Var Γ' e), (ν₁ x).isPlain = false →
      Destructors.Positive (sigT.MapsIn decl) (.succ x)
        (ds.rename (fun x => .succ (e' := .secondOrder ps ψ) (β x))) :=
    fun e x hx => hds_eq ▸ (hpos e x hx).cons_inv.2.2
  have eσ : ∀ (θ : Subst 0 [] Γ') (τ : Subst 0 [] (Scope.extend [] ps.length)),
      @Eq (Subst 0 [] (Γ.extend ps.length))
        (fun x => Subst.append θ τ (Ren.liftN ps.length @β x))
        (Subst.append (fun x => θ (β x)) τ) := fun θ τ =>
    Subst.ext (Subst.append_liftN_rename β (fun _ => rfl) τ)
  have eas : ∀ (θ : Subst 0 [] Γ') (τ : Subst 0 [] (Scope.extend [] ps.length)),
      (((as.rename (Ren.weakenN ps.length)).atLevels ρ).subst
        (Subst.append (fun x => θ (β x)) τ)) = (as.atLevels ρ).subst (fun x => θ (β x)) :=
    fun θ τ => (InstanceArgs.atLevels_rename_subst _ _ _ _).trans
      (congrArg (fun σ => InstanceArgs.subst σ (as.atLevels ρ))
        (Subst.ext fun x => Subst.append_weakenN _ τ x))
  rw [Destructors.rename] at hds'
  subst hds'
  intro rs hrs SE hDes f g ho hfo d' p' q' ς' ps₁ Ξ Θ' B' ψ' hp' D₀ hB'n SΘ hΘ' ts hts
  cases hp' with
  | here =>
    rw [Term.blockNest_substLevels, Term.blockNest_rename] at hB'n
    obtain ⟨hD, bs, hbs, rfl⟩ := hrec D₀ hB'n
    have hbsav : ∀ (e : Scope.Entry) (z : Var (Γ'.extend ps.length) e),
        (Nesting.liftN ps.length @ν₁ z).isPlain = false →
        ((bs.rename (Ren.liftN ps.length @β)).atLevels ρ).Avoids z := fun e z hz => by
      obtain ⟨x, rfl, hx⟩ := Nesting.exists_of_liftN _ z fun h => by
        rw [h] at hz
        exact nomatch hz
      have h := Term.Positive.inst_args (hpos e x (Nest.isPlain_eq_false hx)).cons_inv.2.1
      rw [InstanceArgs.withVarying_rename] at h
      exact (InstanceArgs.Positive.withVarying_avoids _ _ (hu D₀ hD) h).1.substLevels _
    have hΘeq : Telescope.LevelEquiv (((Θ.rename β).substLevels L).subst θ')
        (((Θ.rename β).atLevels ρ).subst θ) :=
      ((Telescope.substLevels_levelEquiv hL _).subst (Subst.LevelEquiv.refl θ')).trans
        (Telescope.subst_levelEquiv_of_avoids (fun x => (ν₁ x).isPlain) hag
          fun x hx => hΘav _ x hx)
    have hτ := (congrArg (fun Θ' => EqSubst sig ι (Context.empty.append Θ') ts.toSubst
      ts.toSubst) (Θ.atLevels_rename_subst ρ @β θ)).mp
      (EqSubst.levelEquiv (Context.LevelEquiv.append .empty hΘeq)
        ((TelRel.eqSubst_iff_plain hd hΘ' ts ts).1 hts))
    have hb : Args.LevelEquiv
        (((bs.rename (Ren.liftN ps.length @β)).atLevels ρ).subst (Subst.append θ' ts.toSubst))
        (((bs.rename (Ren.liftN ps.length @β)).atLevels ρ).subst (Subst.append θ ts.toSubst)) :=
      Args.subst_levelEquiv_of_avoids (fun z => (Nesting.liftN ps.length @ν₁ z).isPlain)
        (Subst.append_agree hag ts.toSubst) fun z hz => hbsav _ z hz
    rw [Args.atLevels_rename_subst, Args.atLevels_rename_subst, eσ, eσ] at hb
    have hbE : EqSubst sig ι (Context.empty.append
        ((((decl.params J).atLevels ρ).split decl.varying).2.subst
          (a.uniform decl.varying).toSubst))
        ((bs.atLevels ρ).subst (Subst.append (fun x => θ (β x)) ts.toSubst)).toSubst
        ((bs.atLevels ρ).subst (Subst.append (fun x => θ (β x)) ts.toSubst)).toSubst := by
      have h := (hS.hasArgs hent hbs ρ).2 _ _ (by
        rw [Context.atLevels, Context.substLevels_append]
        exact (EqSubst.append_append_iff _ _ _ _ _ _).2 ⟨hE, hτ⟩)
      rw [decl.varyingTelescope_atLevels_subst, eas, ha₁] at h
      exact h
    refine ⟨_, EqSubst.withVarying decl.varying _ (EqSubst.split_varying decl.varying _ ha).1
      hbE, ?_⟩
    change Term.LevelEquiv ((((decl.blockInstance J D₀
        (((as.rename (Ren.weakenN ps.length)).uniform decl.varying).withVarying bs)).rename
          (Ren.liftN ps.length @β)).substLevels L).subst (Subst.append θ' ts.toSubst)) _
    refine ((Term.substLevels_levelEquiv hL _).subst (Subst.LevelEquiv.refl _)).trans ?_
    change Term.LevelEquiv ((Term.atLevels ρ _).subst _) _
    rw [Term.atLevels_rename_subst, eσ, decl.blockInstance_withVarying_atLevels_subst, eas, ha₁']
    exact (Term.LevelEquiv.refl _).subst ((InstanceArgs.LevelEquiv.refl _).withVarying hb).toSubst
  | there hp' =>
    obtain ⟨SE', hDes', ho'⟩ := DesRel.tail_at hd hDes ho hfo
    have ih := hds ρ hL ha (β := fun x => .succ (e' := .secondOrder ps ψ) (β x))
      (ν₁ := Nesting.lift (e := .secondOrder ps ψ) @ν₁)
      (θ := Subst.snoc (e := .secondOrder ps ψ) θ (f d ps))
      (θ' := Subst.snoc (e := .secondOrder ps ψ) θ' (f d ps))
      hν₀
      (fun e z hz => match z, hz with
        | .zero, hz => nomatch hz
        | .succ x, hz => hdspos e x hz)
      (fun z hz => match z, hz with
        | .zero, _ => Term.LevelEquiv.refl _
        | .succ x, hz => hag x hz)
      ha₁ ha₁' hE hds_eq.symm (rs := fun i => rs (i + 1))
    exact ih (fun i h => hrs (i + 1) h) hDes' ho' (ObsEquiv.tail hfo) hp' hB'n hΘ' ts hts

/-- The well-formed destructors of a codata type of a block are closed at the results of the
recursive destructors, when the types of the block are strictly positive only in uniform
parameters. -/
theorem WfDestructors.closed (hS : TypingSound sig ι) (hd : sig.Distinct) {n : Nat}
    {sigT : Signature} {decl : TypeDeclaration} {J : Instance decl.sorts decl.grades} {Γ : Scope}
    {ns : List Name} {ν₀ : Nesting Nat Γ} {as : InstanceArgs decl.levels Γ decl.scope}
    {ctx : Context decl.levels Γ} {ds : Destructors decl.levels Γ ns} {κ : Universe decl.levels}
    (h : WfDestructors sigT decl J @ν₀ as ctx ds κ) (hent : sig.ValidEntries ι sigT)
    (hu : ∀ D ∈ decl.names, ∀ j < decl.uniformScope.length + decl.varying, sigT.MapsIn decl D j →
      j < decl.uniformScope.length) :
    Destructors.Closed sig ι α n sigT decl J @ν₀ as ctx ds := by
  suffices H : Derivations.Conclusion
      (wfDestructors := fun sigT decl J {Γ _} ν₀ as ctx ds κ _ =>
        sig.ValidEntries ι sigT →
        (∀ D ∈ decl.names, ∀ j < decl.uniformScope.length + decl.varying,
          sigT.MapsIn decl D j → j < decl.uniformScope.length) →
        Destructors.Closed sig ι α n sigT decl J (Γ := Γ) @ν₀ as ctx ds) from
    H.wfDestructors h hent hu
  apply Derivations.induction
  case wfDestructors_nil =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hds'
    rw [Destructors.rename] at hds'
    subst hds'
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp
    cases hp
  case wfDestructors_cons =>
    intro sigT decl J Γ ν as d ns ps ctx p q ς Θ B ψ ds κ₁ κ hn hν hΘ hB hκ hp hds hΘ_ih hB_ih
      hds_ih hent hu ρ L hL a a' ha Γ' β ν₁ θ θ' hν₀ hpos hag ha₁ ha₁' hE ds' hds'
    rw [Destructors.rename] at hds'
    subst hds'
    intro rs hrs SE hDes f g ho hfo d' p' q' ς' ps₁ Ξ Θ' B' ψ' hp' D₀ hB'n SΘ hΘ' ts hts
    have hΘav : ∀ (e : Scope.Entry) (x : Var Γ' e), (ν₁ x).isPlain = false →
        ((Θ.rename β).atLevels ρ).Avoids x := fun e x hx =>
      (hpos e x hx).cons_inv.1.substLevels _
    have hBpos : ∀ (e : Scope.Entry) (x : Var Γ' e), (ν₁ x).isPlain = false →
        Term.Positive (sigT.MapsIn decl) (x.weakenN ps.length)
          (B.rename (Ren.liftN ps.length @β)) := fun e x hx =>
      (hpos e x hx).cons_inv.2.1
    have hdspos : ∀ (e : Scope.Entry) (x : Var Γ' e), (ν₁ x).isPlain = false →
        Destructors.Positive (sigT.MapsIn decl) (.succ x) (ds.rename (Ren.lift @β)) :=
      fun e x hx => (hpos e x hx).cons_inv.2.2
    have hpl₁ : (B.rename (Ren.liftN ps.length @β)).nest (fun _ => none)
        (Nesting.liftN ps.length @ν₁) = .plain := by
      rw [Term.nest_rename _ (Ren.liftN ps.length @β)
        (Nesting.liftN_rename ps.length (ν := fun x => ν₁ (β x)) fun _ _ => rfl) B]
      exact Nest.isPlain_iff.1
        (Term.nest_isPlain_mono (Nesting.liftN_isPlain_mono _ hν₀) B (by rw [hν]; rfl))
    have result_avoids : ∀ (e : Scope.Entry) (z : Var (Γ'.extend ps.length) e),
        (Nesting.liftN ps.length @ν₁ z).isPlain = false →
        ((B.rename (Ren.liftN ps.length @β)).atLevels ρ).Avoids z := fun e z hz => by
      obtain ⟨x, rfl, hx⟩ := Nesting.exists_of_liftN _ z fun h => by
        rw [h] at hz
        exact nomatch hz
      exact (Term.Positive.avoids (ν := Nesting.liftN ps.length @ν₁)
        (by rwa [Nesting.liftN_weakenN]) (hBpos e x (Nest.isPlain_eq_false hx)) hpl₁).substLevels _
    have hBn : ((B.rename (Ren.liftN ps.length @β)).substLevels L).blockNest decl.names =
        .plain := by
      rw [Term.blockNest_substLevels, Term.blockNest_rename, hn]
    cases hp' with
    | here => exact nomatch hBn.symm.trans hB'n
    | there hp' =>
      have hΘeq : Telescope.LevelEquiv (((Θ.rename β).substLevels L).subst θ')
          (((Θ.rename β).atLevels ρ).subst θ) :=
        ((Telescope.substLevels_levelEquiv hL _).subst (Subst.LevelEquiv.refl θ')).trans
          (Telescope.subst_levelEquiv_of_avoids (fun x => (ν₁ x).isPlain) hag
            fun x hx => hΘav _ x hx)
      have hBeq : ∀ τ, Term.LevelEquiv
          (((B.rename (Ren.liftN ps.length @β)).substLevels L).subst (Subst.append θ' τ))
          (((B.rename (Ren.liftN ps.length @β)).atLevels ρ).subst (Subst.append θ τ)) := fun τ =>
        ((Term.substLevels_levelEquiv hL _).subst (Subst.LevelEquiv.refl _)).trans
          (Term.subst_levelEquiv_of_avoids (fun z => (Nesting.liftN ps.length @ν₁ z).isPlain)
            (Subst.append_agree hag τ) fun z hz => result_avoids _ z hz)
      obtain ⟨SE', hDes', ho'⟩ := DesRel.tail_at hd hDes ho hfo
      have hf := DesRel.head_validEqTerm hd hDes (hrs 0 hBn) ho hfo
      have e : ∀ (θ : Subst 0 [] Γ') (f : Term 0 (Scope.extend [] ps.length)),
          @Eq (Subst 0 [] (.secondOrder ps ψ :: Γ))
            (fun x => Subst.snoc (e := .secondOrder ps ψ) θ f (Ren.lift @β x))
            (Subst.snoc (e := .secondOrder ps ψ) (fun x => θ (β x)) f) := fun θ f =>
        Subst.ext fun x => by cases x <;> rfl
      refine hds_ih hent hu ρ hL ha (β := Ren.lift @β) (ν₁ := Nesting.lift @ν₁)
        (θ := Subst.snoc (e := .secondOrder ps ψ) θ (f d ps))
        (θ' := Subst.snoc (e := .secondOrder ps ψ) θ' (f d ps))
        (fun e z => match z with
          | .zero => fun _ => rfl
          | .succ x => hν₀ e x)
        (fun e z hz => match z, hz with
          | .zero, hz => nomatch hz
          | .succ x, hz => hdspos e x hz)
        (fun z hz => match z, hz with
          | .zero, _ => Term.LevelEquiv.refl _
          | .succ x, hz => hag x hz)
        ((InstanceArgs.atLevels_rename_subst _ _ _ _).trans ha₁)
        ((InstanceArgs.atLevels_rename_subst _ _ _ _).trans ha₁')
        ((EqSubst.congr (e θ (f d ps)) (e θ (f d ps))).2 ((EqSubst.secondOrder_iff _ _ _ ψ _ _).2
          ⟨hE, fun τ₁ τ₂ hτ => ?_⟩))
        rfl (fun i h => hrs (i + 1) h) hDes' ho' (ObsEquiv.tail hfo) hp' hB'n hΘ' ts hts
      show ValidEqTerm₀ sig ι ((f d ps).subst τ₁) ((f d ps).subst τ₂)
        (((B.atLevels ρ).subst (Subst.liftN _ fun x => θ (β x))).subst τ₁)
      rw [Term.subst_append, ← B.atLevels_rename_subst_append ρ @β]
      exact (hf τ₁ τ₂ (EqSubst.levelEquiv (Context.LevelEquiv.append .empty hΘeq.symm)
        ((congrArg (fun Θ' => EqSubst sig ι (Context.empty.append Θ') τ₁ τ₂)
          (Θ.atLevels_rename_subst ρ @β θ)).mpr hτ))).levelEquiv
        (Term.LevelEquiv.refl _) (Term.LevelEquiv.refl _) (hBeq τ₁)
  case wfDestructors_nested =>
    refine fun hn hν hΘ hB hκ hp hds hΘ_ih hB_ih hds_ih hent hu =>
      .skip hS hd hent hu (fun D h => ?_) (hds_ih hent hu)
    exact nomatch hn.symm.trans h
  case wfDestructors_recursive =>
    refine fun hD hΘ hbs hp hds hΘ_ih hbs_ih hds_ih hent hu =>
      .skip hS hd hent hu (fun D h => ?_) (hds_ih hent hu)
    simp only [Term.blockNest, TypeDeclaration.blockInstance, Term.nest, Nest.marks, hD, ite_true,
      id, Nest.direct.injEq] at h
    subst h
    exact ⟨hD, _, hbs, rfl⟩
  case wfDestructors_nestedBlock =>
    refine fun hn hΘ hA₀ hκ hq hpos hpre hp hds hΘ_ih hA₀_ih hds_ih hent hu =>
      .skip hS hd hent hu (fun D h => ?_) (hds_ih hent hu)
    exact nomatch hn.symm.trans h
  all_goals intros; trivial

/-- The instances of the types of a block whose names satisfy `S`, at the uniform arguments of `ā'`
and at arguments of the parameters that vary that the equality relates beside the uniform arguments
of `ā`, are closed under the recursive destructors of a codata type of the block, when `ā` and `ā'`
are the same at the parameters without position. -/
theorem WfDestructors.supportClosed (hS : TypingSound sig ι) (hd : sig.Distinct) {n : Nat}
    {sigT : Signature} {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} (hI : decl.AsMany qs ls ps)
    (h : WfDestructors sigT decl hI.inst (Nesting.ofPositive T.positive) (.identity decl.scope)
      (decl.params hI.inst) (T.body hI.inst) (decl.sort hI.inst))
    (hent : sig.ValidEntries ι sigT)
    (hu : ∀ D ∈ decl.names, ∀ j < decl.uniformScope.length + decl.varying, sigT.MapsIn decl D j →
      j < decl.uniformScope.length)
    (hpos : ∀ {e : Scope.Entry} (x : Var decl.scope e), T.positive x.level = true →
      (T.body hI.inst).Positive (sigT.MapsIn decl) x)
    (hctx : ValidCtx₀ sig ι ((decl.params hI.inst).atLevels fun i => (hI.levelSubst i).closedValue))
    {a a' : InstanceArgs 0 [] decl.scope}
    (hag : ∀ {e : Scope.Entry} (x : Var decl.scope e), T.positive x.level = false →
      a'.toSubst x = a.toSubst x) {S : Name → Prop} :
    CodataType.SupportClosed sig ι D T hI.toAsMany n (fun m _ => levelRel sig ι m)
      ((decl.varyingRel sig ι hI a a' a a').on S) := by
  rintro ls' hI' as' ⟨hSD, c₁, c₂, hc, h₁, -⟩
  obtain ⟨ls'', as'', he, hls, hσ⟩ := decl.blockInstance_atLevels_subst_inv hI h₁
  cases he
  have hL : ∀ i, hI'.levelSubst i ≈ .ofNat (hI.levelSubst i).closedValue := fun i =>
    Level.equivalence.trans (Level.equivalence.symm (hls.getFin hI.levels hI'.levels i))
      (Level.equivalence.symm (Level.ofNat_closedValue _))
  have hid : ∀ a : InstanceArgs 0 [] decl.scope,
      ((InstanceArgs.identity decl.scope).atLevels fun i => (hI.levelSubst i).closedValue).subst
        (fun x => a.toSubst x) = a := fun a => by
    rw [InstanceArgs.atLevels, InstanceArgs.identity_substLevels,
      InstanceArgs.identity_subst_toSubst]
  have hunif : ∀ {e : Scope.Entry} (x : Var decl.scope e), x.level < decl.uniformScope.length →
      Term.LevelEquiv (as'.toSubst x) (a'.toSubst x) := fun x hx => by
    have h : Term.LevelEquiv (as'.toSubst x)
        (((a'.uniform decl.varying).withVarying c₁).toSubst x) := (hσ x).symm
    rwa [InstanceArgs.toSubst_uniform_withVarying a' c₁ x hx] at h
  intro rs hrs SE hDes f g ho hfo d p q ς ps₁ Ξ Θ B ψ hp hBn SΘ hΘ ts hts
  have H := WfDestructors.closed hS hd (n := n) h hent hu _ hL (hc.left hctx) (β := fun x => x)
    (ν₁ := Nesting.ofPositive T.positive) (θ := ((a.uniform decl.varying).withVarying c₁).toSubst)
    (θ' := as'.toSubst) (fun _ _ h => h)
    (fun e x hx => by
      rw [Destructors.rename_id_of (fun _ => rfl)]
      refine hpos x ?_
      cases hp : T.positive x.level
      · simp only [Nesting.ofPositive, hp] at hx
        exact nomatch hx
      · rfl)
    (fun x hx => by
      have hp : T.positive x.level = false := by
        cases hp : T.positive x.level
        · rfl
        · simp only [Nesting.ofPositive, hp] at hx
          exact nomatch hx
      rcases Nat.lt_or_ge x.level decl.uniformScope.length with hl | hl
      · rw [InstanceArgs.toSubst_uniform_withVarying a c₁ x hl, ← hag x hp]
        exact hunif x hl
      · rw [← InstanceArgs.toSubst_withVarying_varying (a'.uniform decl.varying) _ c₁ x hl]
        exact hσ.symm x)
    (hid _) (hid _) (hc.left hctx) (Destructors.rename_id_of (fun _ => rfl) _) (rs := rs)
    (SE := SE) (f := f) (g := g) (d := d) (p := p)
    (q := q) (ς := ς) (ps₁ := ps₁) (Ξ := Ξ) (Θ := Θ) (B := B) (ψ := ψ) (D₀ := D) (SΘ := SΘ)
  obtain ⟨bs, hbs, hB⟩ := H hrs hDes ho hfo hp hBn hΘ ts hts
  rw [InstanceArgs.uniform_withVarying] at hbs
  have hB' : Term.LevelEquiv (((decl.blockInstance hI.inst D (.identity decl.scope)).atLevels
      fun i => (hI.levelSubst i).closedValue).subst
        ((a'.uniform decl.varying).withVarying bs).toSubst)
      (B.subst (Subst.append (hp.obsSubst f as'.toSubst) ts.toSubst)) := by
    refine (Term.LevelEquiv.subst (fun x => ?_) (Term.LevelEquiv.refl _)).trans hB.symm
    show Term.LevelEquiv (((a'.uniform decl.varying).withVarying bs).toSubst x)
      (((as'.uniform decl.varying).withVarying bs).toSubst x)
    rcases Nat.lt_or_ge x.level decl.uniformScope.length with hl | hl
    · rw [InstanceArgs.toSubst_uniform_withVarying a' bs x hl,
        InstanceArgs.toSubst_uniform_withVarying as' bs x hl]
      exact (hunif x hl).symm
    · rw [InstanceArgs.toSubst_withVarying_varying (a'.uniform decl.varying)
        (as'.uniform decl.varying) bs x hl]
      exact Term.LevelEquiv.refl _
  exact ⟨hSD, bs, bs, hbs, hB', hB'⟩

end

/-! ## Fields of a Data Type

The fields of a constructor of a data type none of whose fields is nested are read by a reading. -/

section

variable {α I : Type}

/-- The fields of a constructor of a block of data types, none of which is nested, are read at the
nestings that give the parameters with a position the nestings of their arguments, at two pairs of
substitutions that give the parameters the arguments `ā₁`, `ā₂`, `ā₁'` and `ā₂'`, with the
instances of the block at the recursive fields read at their positions by `hblock`. -/
theorem WfFields.reads (R : Reading sig ι α I) (hS : TypingSound sig ι) (i : I) {sigT : Signature}
    {decl : TypeDeclaration} {J : Instance decl.sorts decl.grades} {Γ : Scope}
    {ps : List Parameter} {ν₀ : Nesting Nat Γ} {as : InstanceArgs decl.levels Γ decl.scope}
    {ctx : Context decl.levels Γ} {Θ : Telescope decl.levels Γ ps} {κ : Universe decl.levels}
    (h : WfFields sigT decl J @ν₀ as ctx Θ κ) (hent : sig.ValidEntries ι sigT)
    (hread : ReadsNested sig ι R.tied (R.rd .map) sigT sigT.MapsIn)
    (fresh : ∀ e ∈ sigT, ∀ D ∈ decl.names, D ∉ e.names)
    (hu : ∀ D ∈ decl.names, ∀ j < decl.uniformScope.length + decl.varying, sigT.MapsIn decl D j →
      j < decl.uniformScope.length)
    (ρ : Fin decl.levels → Nat) (m₁ m₂ : Name → α) {a₁ a₂ a₁' a₂' : InstanceArgs 0 [] decl.scope}
    (ha : EqSubst sig ι ((decl.params J).atLevels ρ) a₁.toSubst a₂.toSubst)
    (hblock : ∀ D ∈ decl.names, ∀ bs₁ bs₂ : Args 0 [] decl.varyingParams,
      EqSubst sig ι ((decl.params J).atLevels ρ) ((a₁.uniform decl.varying).withVarying bs₁).toSubst
        ((a₂.uniform decl.varying).withVarying bs₂).toSubst →
      R.blk i (m₁ D) (m₂ D)
        (((decl.blockInstance J D (.identity decl.scope)).atLevels ρ).subst
          ((a₁'.uniform decl.varying).withVarying bs₁).toSubst)
        (((decl.blockInstance J D (.identity decl.scope)).atLevels ρ).subst
          ((a₂'.uniform decl.varying).withVarying bs₂).toSubst))
    {Γ' : Scope} {β : Ren Γ' Γ} {ν₁ ν₂ : Nesting α Γ'} {θ₁ θ₂ θ₁' θ₂' : Subst 0 [] Γ'} :
    (∀ ν ∈ Θ.nest decl.names, ∀ νs, ν ≠ .inst νs) → R.ok i (κ.atLevels ρ) →
      (∀ (e : Scope.Entry) (x : Var Γ e), (ν₀ x).isPlain = true → (ν₁ (β x)).isPlain = true) →
      (∀ (e : Scope.Entry) (x : Var Γ' e), (ν₁ x).isPlain = false →
        Telescope.Positive (sigT.MapsIn decl) x (Θ.rename β)) →
      (as.atLevels ρ).subst (fun x => θ₁ (β x)) = a₁ →
      (as.atLevels ρ).subst (fun x => θ₁' (β x)) = a₁' →
      (as.atLevels ρ).subst (fun x => θ₂' (β x)) = a₂' →
      EqSubst sig ι (ctx.atLevels ρ) (fun x => θ₁ (β x)) (fun x => θ₂ (β x)) →
      NestSubst sig ι R.tied (R.rd .map) (ctx.atLevels ρ) @β @ν₁ @ν₂ @θ₁ @θ₂ @θ₁' @θ₂' →
      R.tr i (Nest.marks decl.names m₁) (Nest.marks decl.names m₂) @ν₁ @ν₂
        ((Θ.rename β).atLevels ρ) θ₁' θ₂' := by
  intro hnn hn hν₀ hpos ha₁ ha₁' ha₂' hE hNS
  suffices H : Derivations.Conclusion
      (wfFields := fun sigT decl J {Γ} ν₀ as ctx {ps} Θ κ _ =>
        sig.ValidEntries ι sigT → ReadsNested sig ι R.tied (R.rd .map) sigT sigT.MapsIn →
        (∀ e ∈ sigT, ∀ D ∈ decl.names, D ∉ e.names) →
        (∀ D ∈ decl.names, ∀ j < decl.uniformScope.length + decl.varying,
          sigT.MapsIn decl D j → j < decl.uniformScope.length) →
        ∀ (ρ : Fin decl.levels → Nat) (m₁ m₂ : Name → α)
          {a₁ a₂ a₁' a₂' : InstanceArgs 0 [] decl.scope},
        EqSubst sig ι ((decl.params J).atLevels ρ) a₁.toSubst a₂.toSubst →
        (∀ D ∈ decl.names, ∀ bs₁ bs₂ : Args 0 [] decl.varyingParams,
          EqSubst sig ι ((decl.params J).atLevels ρ)
            ((a₁.uniform decl.varying).withVarying bs₁).toSubst
            ((a₂.uniform decl.varying).withVarying bs₂).toSubst →
          R.blk i (m₁ D) (m₂ D)
            (((decl.blockInstance J D (.identity decl.scope)).atLevels ρ).subst
              ((a₁'.uniform decl.varying).withVarying bs₁).toSubst)
            (((decl.blockInstance J D (.identity decl.scope)).atLevels ρ).subst
              ((a₂'.uniform decl.varying).withVarying bs₂).toSubst)) →
        ∀ {Γ' : Scope} {β : Ren Γ' Γ} {ν₁ ν₂ : Nesting α Γ'} {θ₁ θ₂ θ₁' θ₂' : Subst 0 [] Γ'},
        (∀ ν ∈ Θ.nest decl.names, ∀ νs, ν ≠ .inst νs) → R.ok i (κ.atLevels ρ) →
        (∀ (e : Scope.Entry) (x : Var Γ e), (ν₀ x).isPlain = true → (ν₁ (β x)).isPlain = true) →
        (∀ (e : Scope.Entry) (x : Var Γ' e), (ν₁ x).isPlain = false →
          Telescope.Positive (sigT.MapsIn decl) x (Θ.rename β)) →
        (as.atLevels ρ).subst (fun x => θ₁ (β x)) = a₁ →
        (as.atLevels ρ).subst (fun x => θ₁' (β x)) = a₁' →
        (as.atLevels ρ).subst (fun x => θ₂' (β x)) = a₂' →
        EqSubst sig ι (ctx.atLevels ρ) (fun x => θ₁ (β x)) (fun x => θ₂ (β x)) →
        NestSubst sig ι R.tied (R.rd .map) (ctx.atLevels ρ) @β @ν₁ @ν₂ @θ₁ @θ₂ @θ₁' @θ₂' →
        R.tr i (Nest.marks decl.names m₁) (Nest.marks decl.names m₂) @ν₁ @ν₂
          ((Θ.rename β).atLevels ρ) θ₁' θ₂') from
    H.wfFields h hent hread fresh hu ρ m₁ m₂ ha hblock hnn hn hν₀ hpos ha₁ ha₁' ha₂' hE hNS
  apply Derivations.induction
  case wfFields_nil =>
    exact fun _ _ => fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => R.tr_nil
  case wfFields_cons =>
    intro sigT decl J Γ ν₀ as ctx ps q p A Θ κ₁ κ hn hA hκ hν hΘ hp hA_ih hΘ_ih hent hread fresh hu
      ρ m₁ m₂ a₁ a₂ a₁' a₂' ha hblock Γ' β ν₁ ν₂ θ₁ θ₂ θ₁' θ₂' hnn hok hν₀ hpos ha₁ ha₁' ha₂' hE hNS
    have hplain : ∀ (m : Name → α) (ν : Nesting α Γ'),
        (∀ (e : Scope.Entry) (x : Var Γ e), (ν₀ x).isPlain = true → (ν (β x)).isPlain = true) →
        (A.rename β).nest (Nest.marks decl.names m) @ν = .plain := fun m ν h => by
      rw [Term.nest_marks_rename fresh m hA, Term.nest_rename _ β (ν := fun x => ν (β x))
        (fun _ _ => rfl)]
      exact Nest.isPlain_iff.1 (Term.nest_isPlain_mono h A (by rw [hν]; rfl))
    have hν₂ : ∀ (e : Scope.Entry) (x : Var Γ e), (ν₀ x).isPlain = true →
        (ν₂ (β x)).isPlain = true := fun e x h => (hNS.isPlain (β x)) ▸ hν₀ e x h
    have hAav : ∀ (e : Scope.Entry) (x : Var Γ' e), (ν₁ x).isPlain = false →
        ((A.rename β).atLevels ρ).Avoids x := fun e x hx =>
      (Term.Positive.avoids (mark := Nest.marks decl.names m₁)
        (fun h => by rw [h] at hx; exact nomatch hx) (hpos e x hx).cons_inv.1
        (hplain m₁ ν₁ hν₀)).substLevels _
    obtain ⟨hA₁, hA₂⟩ := hNS.term_eq hAav
    have hAv : ValidEqTerm₀ sig ι (((A.rename β).atLevels ρ).subst θ₁)
        (((A.rename β).atLevels ρ).subst θ₂) (.sort (κ₁.atLevels ρ)) := by
      rw [A.atLevels_rename_subst ρ @β, A.atLevels_rename_subst ρ @β]
      exact (hS.hasType hent hA ρ).2 _ _ hE
    rw [Telescope.rename]
    refine R.plain_field hok ((Term.nest_substLevels _ _ _).trans (hplain m₁ ν₁ hν₀))
      ((Term.nest_substLevels _ _ _).trans (hplain m₂ ν₂ hν₂))
      (Universe.substLevels_bounded _ hκ) (hA₁ ▸ hA₂ ▸ hAv)
      (fun hu => (hA₁ ▸ hA₂ ▸ hAv).computesToType (Quality.eq_type_of_not_erased hp hu))
      fun t₁ t₂ ht => ?_
    change ValidEqTerm₀ sig ι t₁ t₂ (((A.rename β).atLevels ρ).subst θ₁') at ht
    rw [hA₁, A.atLevels_rename_subst ρ @β] at ht
    exact hΘ_ih hent hread fresh hu ρ m₁ m₂ ha hblock (β := Ren.lift @β)
      (θ₁ := Subst.snoc (e := .var) θ₁ t₁) (θ₂ := Subst.snoc (e := .var) θ₂ t₂)
      (θ₁' := Subst.snoc (e := .var) θ₁' t₁) (θ₂' := Subst.snoc (e := .var) θ₂' t₂)
      (fun ν h => hnn ν (List.mem_cons_of_mem _ h)) hok
      (fun e z => match z with
        | .zero => fun _ => rfl
        | .succ x => hν₀ e x)
      (fun e z hz => match z, hz with
        | .zero, hz => nomatch hz
        | .succ x, hz => (hpos e x hz).cons_inv.2)
      ((InstanceArgs.atLevels_rename_subst _ _ _ _).trans ha₁)
      ((InstanceArgs.atLevels_rename_subst _ _ _ _).trans ha₁')
      ((InstanceArgs.atLevels_rename_subst _ _ _ _).trans ha₂')
      ((EqSubst.var_iff _ _ _ _).2 ⟨hE, ht⟩) (hNS.liftVar (A.atLevels ρ) t₁ t₂)
  case wfFields_positioned =>
    intro sigT decl J Γ ν₀ as ctx ps q p A Θ κ₁ κ hn hν hA hκ hΘ hp hA_ih hΘ_ih hent hread fresh hu
      ρ m₁ m₂ a₁ a₂ a₁' a₂' ha hblock Γ' β ν₁ ν₂ θ₁ θ₂ θ₁' θ₂' hnn hok hν₀ hpos ha₁ ha₁' ha₂' hE hNS
    have hΘ_eq : (Θ.rename Ren.weaken).rename (Ren.lift (e := .var) @β) =
        Θ.rename (fun x => .succ (e' := .var) (β x)) := Telescope.rename_rename_of (fun _ => rfl) Θ
    have hrest : ∀ t₁ t₂ : Term 0 [],
        R.tr i (Nest.marks decl.names m₁) (Nest.marks decl.names m₂)
          (Nesting.lift (e := .var) @ν₁) (Nesting.lift (e := .var) @ν₂)
          (((Θ.rename Ren.weaken).rename (Ren.lift (e := .var) @β)).atLevels ρ)
          (Subst.snoc (e := .var) θ₁' t₁) (Subst.snoc (e := .var) θ₂' t₂) := fun t₁ t₂ => by
      rw [hΘ_eq]
      exact hΘ_ih hent hread fresh hu ρ m₁ m₂ ha hblock
        (β := fun x => .succ (e' := .var) (β x))
        (θ₁ := Subst.snoc (e := .var) θ₁ t₁) (θ₂ := Subst.snoc (e := .var) θ₂ t₂)
        (θ₁' := Subst.snoc (e := .var) θ₁' t₁) (θ₂' := Subst.snoc (e := .var) θ₂' t₂)
        (fun ν h => hnn ν (List.mem_cons_of_mem _ (by rw [Telescope.nest_rename]; exact h))) hok hν₀
        (fun e z hz => match z, hz with
          | .zero, hz => nomatch hz
          | .succ x, hz => hΘ_eq ▸ (hpos e x hz).cons_inv.2)
        ha₁ ha₁' ha₂' hE (hNS.skip .var t₁ t₂)
    have e₁ : ((A.rename β).atLevels ρ).nest (Nest.marks decl.names m₁) @ν₁ =
        (A.rename β).nest (fun _ => none) @ν₁ :=
      (Term.nest_substLevels _ _ _).trans (Term.nest_marks_rename fresh m₁ hA β ν₁)
    have e₂ : ((A.rename β).atLevels ρ).nest (Nest.marks decl.names m₂) @ν₂ =
        (A.rename β).nest (fun _ => none) @ν₂ :=
      (Term.nest_substLevels _ _ _).trans (Term.nest_marks_rename fresh m₂ hA β ν₂)
    have hpl₂ : ((A.rename β).nest (fun _ => none) @ν₂).isPlain =
        ((A.rename β).nest (fun _ => none) @ν₁).isPlain :=
      (Term.nest_isPlain_congr (fun _ x => hNS.isPlain x) _).symm
    have hAv : ValidEqTerm₀ sig ι (((A.rename β).atLevels ρ).subst θ₁)
        (((A.rename β).atLevels ρ).subst θ₂) (.sort (κ₁.atLevels ρ)) := by
      rw [A.atLevels_rename_subst ρ @β, A.atLevels_rename_subst ρ @β]
      exact (hS.hasType hent hA ρ).2 _ _ hE
    rw [Telescope.rename]
    cases hpl : ((A.rename β).nest (fun _ => none) @ν₁).isPlain with
    | true =>
      have hAav : ∀ (e : Scope.Entry) (x : Var Γ' e), (ν₁ x).isPlain = false →
          ((A.rename β).atLevels ρ).Avoids x := fun e x hx =>
        (Term.Positive.avoids (mark := fun _ => none)
          (fun h => by rw [h] at hx; exact nomatch hx) (hpos e x hx).cons_inv.1
          (Nest.isPlain_iff.1 hpl)).substLevels _
      obtain ⟨hA₁, hA₂⟩ := hNS.term_eq hAav
      exact R.plain_field hok (e₁.trans (Nest.isPlain_iff.1 hpl))
        (e₂.trans (Nest.isPlain_iff.1 (hpl₂.trans hpl)))
        (Universe.substLevels_bounded _ hκ) (hA₁ ▸ hA₂ ▸ hAv)
        (fun hu => (hA₁ ▸ hA₂ ▸ hAv).computesToType (Quality.eq_type_of_not_erased hp hu))
        fun t₁ t₂ _ => hrest t₁ t₂
    | false =>
      refine R.nested_field (e₁.trans (Term.nest_substLevels _ _ _).symm)
        (e₂.trans (Term.nest_substLevels _ _ _).symm)
        (fun h => by rw [e₁.symm.trans h] at hpl; exact nomatch hpl)
        (fun h => by
          have h' := hpl₂.trans hpl
          rw [e₂.symm.trans h] at h'
          exact nomatch h') ?_ ?_ hrest
      · have h := hread hA decl fresh ρ β (fun e x hx => (hpos e x hx).cons_inv.1) hE hNS i
          (R.plain hok (Universe.substLevels_bounded _ hκ) hAv)
        rw [← e₁, ← e₂] at h
        exact h
      · intro hu
        have hs : (κ₁.atLevels ρ).quality = .type := Quality.eq_type_of_not_erased hp hu
        obtain ⟨w, hw, k, hk⟩ := hAv.isTypeOfSort
        obtain ⟨⟨k₁, h₁⟩, ⟨k₂, h₂⟩⟩ := Term.nestQuality hS hent ρ β A hA
          (fun e x hx => (hpos e x hx).cons_inv.1) hE hNS hpl _ w k hw hk
        rw [hs] at h₁ h₂
        exact ⟨h₁.computesToType hAv.1.1, h₂.computesToType hAv.1.1⟩
  case wfFields_recursive =>
    intro sigT decl J Γ ν₀ as ctx ps q p D Θ κ bs hD hbs hΘ hp hbs_ih hΘ_ih hent hread fresh hu
      ρ m₁ m₂ a₁ a₂ a₁' a₂' ha hblock Γ' β ν₁ ν₂ θ₁ θ₂ θ₁' θ₂' hnn hok hν₀ hpos ha₁ ha₁' ha₂' hE hNS
    have hΘ_eq : (Θ.rename Ren.weaken).rename (Ren.lift (e := .var) @β) =
        Θ.rename (fun x => .succ (e' := .var) (β x)) := Telescope.rename_rename_of (fun _ => rfl) Θ
    have hrest : ∀ t₁ t₂ : Term 0 [],
        R.tr i (Nest.marks decl.names m₁) (Nest.marks decl.names m₂)
          (Nesting.lift (e := .var) @ν₁) (Nesting.lift (e := .var) @ν₂)
          (((Θ.rename Ren.weaken).rename (Ren.lift (e := .var) @β)).atLevels ρ)
          (Subst.snoc (e := .var) θ₁' t₁) (Subst.snoc (e := .var) θ₂' t₂) := fun t₁ t₂ => by
      rw [hΘ_eq]
      exact hΘ_ih hent hread fresh hu ρ m₁ m₂ ha hblock
        (β := fun x => .succ (e' := .var) (β x))
        (θ₁ := Subst.snoc (e := .var) θ₁ t₁) (θ₂ := Subst.snoc (e := .var) θ₂ t₂)
        (θ₁' := Subst.snoc (e := .var) θ₁' t₁) (θ₂' := Subst.snoc (e := .var) θ₂' t₂)
        (fun ν h => hnn ν (List.mem_cons_of_mem _ (by rw [Telescope.nest_rename]; exact h))) hok hν₀
        (fun e z hz => match z, hz with
          | .zero, hz => nomatch hz
          | .succ x, hz => hΘ_eq ▸ (hpos e x hz).cons_inv.2)
        ha₁ ha₁' ha₂' hE (hNS.skip .var t₁ t₂)
    have hbsav : ∀ (e : Scope.Entry) (x : Var Γ' e), (ν₁ x).isPlain = false →
        ((bs.rename β).atLevels ρ).Avoids x := fun e x hx => by
      have h := Term.Positive.inst_args (hpos e x hx).cons_inv.1
      rw [InstanceArgs.withVarying_rename] at h
      exact (InstanceArgs.Positive.withVarying_avoids _ _ (hu D hD) h).1.substLevels _
    obtain ⟨hb₁, hb₂⟩ := hNS.args_eq hbsav
    rw [Args.atLevels_rename_subst, Args.atLevels_rename_subst] at hb₁ hb₂
    have hbE : EqSubst sig ι (Context.empty.append
        ((((decl.params J).atLevels ρ).split decl.varying).2.subst
          (a₁.uniform decl.varying).toSubst))
        ((bs.atLevels ρ).subst fun x => θ₁ (β x)).toSubst
        ((bs.atLevels ρ).subst fun x => θ₂ (β x)).toSubst := by
      have h := (hS.hasArgs hent hbs ρ).2 _ _ hE
      rw [decl.varyingTelescope_atLevels_subst, ha₁] at h
      exact h
    have hm : ∀ m : Name → α, Nest.marks decl.names m D = some (m D) := fun m => by
      simp [Nest.marks, hD]
    rw [Telescope.rename]
    refine R.recursive_field (hm m₁) (hm m₂) ?_ hrest
    change R.blk i (m₁ D) (m₂ D)
      ((((decl.blockInstance J D ((as.uniform decl.varying).withVarying bs)).rename β).atLevels
        ρ).subst θ₁')
      ((((decl.blockInstance J D ((as.uniform decl.varying).withVarying bs)).rename β).atLevels
        ρ).subst θ₂')
    rw [Term.atLevels_rename_subst, Term.atLevels_rename_subst,
      decl.blockInstance_withVarying_atLevels_subst, decl.blockInstance_withVarying_atLevels_subst,
      ha₁', ha₂', hb₁, hb₂]
    exact hblock D hD _ _
      (EqSubst.withVarying decl.varying _ (EqSubst.split_varying decl.varying _ ha).1 hbE)
  case wfFields_nested =>
    intro sigT decl J Γ ν₀ as ctx ps q p A₀ Θ κ₁ κ νs hn hA₀ hκ hq hpos hpre hΘ hp hA₀_ih hΘ_ih
      hent hread fresh hu ρ m₁ m₂ a₁ a₂ a₁' a₂' ha hblock Γ' β ν₁ ν₂ θ₁ θ₂ θ₁' θ₂' hnn
    exact absurd hn (hnn _ List.mem_cons_self νs)
  all_goals intros; trivial

end

/-! ## Telescopes of the Second-Order Variables

The telescope of a second-order variable of a context reads only the variables before it. -/

/-- The telescope of a second-order variable of a context is the same at two substitutions that
agree on the variables below its level. -/
theorem Context.SecondOrderIn.subst_eq {k : Nat} {Γ : Scope} {ps : List Parameter}
    {ψ : ResultOwnership Grade ps.length} {ctx : Context k Γ} {X : Var Γ (.secondOrder ps ψ)}
    {Θ : Telescope k Γ ps} {A : Term k (Γ.extend ps.length)} (h : ctx.SecondOrderIn X Θ A) :
    ∀ {Γ' : Scope} {θ θ' : Subst k Γ' Γ},
      (∀ {e : Scope.Entry} (y : Var Γ e), y.level < X.level → θ y = θ' y) →
        Θ.subst θ = Θ.subst θ' := by
  induction h with
  | zero =>
    intro Γ' θ θ' hθ
    rw [Telescope.subst_rename_of (α := Ren.weaken) (θ' := fun y => θ (.succ y)) (fun _ => rfl),
      Telescope.subst_rename_of (α := Ren.weaken) (θ' := fun y => θ' (.succ y))
        (fun _ => rfl)]
    exact Telescope.subst_congr (fun y => hθ (.succ y) (Var.level_lt y)) _
  | succVar _ ih =>
    intro Γ' θ θ' hθ
    rw [Telescope.subst_rename_of (α := Ren.weaken) (θ' := fun y => θ (.succ y)) (fun _ => rfl),
      Telescope.subst_rename_of (α := Ren.weaken) (θ' := fun y => θ' (.succ y))
        (fun _ => rfl)]
    exact ih fun y hy => hθ (.succ y) hy
  | succSecondOrder _ ih =>
    intro Γ' θ θ' hθ
    rw [Telescope.subst_rename_of (α := Ren.weaken) (θ' := fun y => θ (.succ y)) (fun _ => rfl),
      Telescope.subst_rename_of (α := Ren.weaken) (θ' := fun y => θ' (.succ y))
        (fun _ => rfl)]
    exact ih fun y hy => hθ (.succ y) hy

/-! ## Nested Types of a Well-Formed Signature

A reading reads the nested types of every signature whose entries have their meaning, by an
induction on their typing.
An instance whose arguments have positions is, in the result of a nested destructor, an instance of
a type that has a map.
In the type of a nested field, it is an instance of a codata type none of whose destructors is
nested or recursive to another type of its block, and below the head of this type, none of them is
recursive.
The formation of the declared type gives the strict positivity of its destructors or of its fields,
and their typing in the signature before it. -/

mutual

theorem Term.nestReads (hS : TypingSound sig ι) {sigT : Signature}
    (hent : sig.ValidEntries ι sigT) {marks : TypeDeclaration → Name → Nat → Prop}
    (hinst : ReadsInstances sig ι tie rd sigT marks)
    (decl : TypeDeclaration) (fresh : ∀ e ∈ sigT, ∀ D ∈ decl.names, D ∉ e.names) {k : Nat}
    (ρ : Fin k → Nat) {Γ : Scope} {ctx : Context k Γ} {T : Term k Γ} {Γ' : Scope}
    (β : Ren Γ' Γ) {ν₁ ν₂ : Nesting α Γ'} {σ₁ σ₂ σ₁' σ₂' : Subst 0 [] Γ'} :
    (A : Term k Γ) → HasType sigT ctx A T →
      (∀ (e : Scope.Entry) (x : Var Γ' e), (ν₁ x).isPlain = false →
        Term.Positive (marks decl) x (A.rename β)) →
      EqSubst sig ι (ctx.atLevels ρ) (fun x => σ₁ (β x)) (fun x => σ₂ (β x)) →
      NestSubst sig ι tie rd (ctx.atLevels ρ) @β @ν₁ @ν₂ @σ₁ @σ₂ @σ₁' @σ₂' → ∀ s,
      rd s .plain .plain (((A.rename β).atLevels ρ).subst σ₁)
        (((A.rename β).atLevels ρ).subst σ₂) →
      rd s ((A.rename β).nest (fun _ => none) @ν₁)
        ((A.rename β).nest (fun _ => none) @ν₂) (((A.rename β).atLevels ρ).subst σ₁')
        (((A.rename β).atLevels ρ).subst σ₂')
  | .var (e := .var) x .nil, _, hpos, _, hNS, s, hr => by
    cases hpl : (ν₁ (β x)).isPlain with
    | true => exact hNS.reads_of_plain ρ hpos hpl hr
    | false => exact hNS.var (β x) hpl s hr
  | .var (e := .secondOrder ps ψ) X ts, hA, hpos, hE, hNS, s, hr => by
    cases hpl : (ν₁ (β X)).isPlain with
    | true => exact hNS.reads_of_plain ρ hpos hpl hr
    | false =>
      obtain ⟨Θ, A', hX, hts⟩ := hA.secondOrder_inv
      have hfree : ∀ (e : Scope.Entry) (y : Var Γ' e), (ν₁ y).isPlain = false →
          ((ts.rename β).atLevels ρ).Avoids y := fun e y hy => by
        have h := hpos e y hy
        rw [Term.rename] at h
        exact h.var_args.substLevels _
      obtain ⟨et₁, et₂⟩ := hNS.args_eq hfree
      have ets : ∀ σ : Subst 0 [] Γ', ((ts.rename β).atLevels ρ).subst σ =
          (ts.atLevels ρ).subst (fun x => σ (β x)) := fun σ => by
        rw [Args.atLevels, Args.substLevels_rename]
        exact Args.subst_rename_of (fun _ => rfl) _
      have hsub : ∀ σ : Subst 0 [] Γ', (((Term.var X ts).rename β).atLevels ρ).subst σ =
          (σ (β X)).subst (((ts.rename β).atLevels ρ).subst σ).toSubst := fun σ => by
        rw [Term.rename, Term.atLevels, Term.substLevels, Term.subst]
        exact Term.instantiate_eq_subst _ _
      have hnest : ∀ ν : Nesting α Γ',
          ((Term.var X ts).rename β).nest (fun _ => none) @ν = ν (β X) := fun ν => by
        rw [Term.rename, Term.nest]
      rw [hsub, hsub, ets, ets] at hr
      rw [hsub, hsub, hnest, hnest, et₁, et₂, ets, ets]
      exact hNS.secondOrder X (hX.substLevels _) hpl s _ _ ((hS.hasArgs hent hts ρ).2 _ _ hE) hr
  | .inst (Δ := Δ) D qs ls ps as, hA, hpos, hE, hNS, s, hr => by
    cases hpl : (((Term.inst D qs ls ps as).rename β).nest (fun _ => none) @ν₁).isPlain with
    | true => exact hNS.reads_of_plain ρ hpos hpl hr
    | false =>
      have args_nestSubst : ∀ {params : Context k Δ}, HasInstanceArgs sigT ctx as params →
          (∀ (e : Scope.Entry) (x : Var Γ' e), (ν₁ x).isPlain = false →
            InstanceArgs.Positive (marks decl) (marks decl D) x (as.rename β)) →
          NestSubst sig ι tie rd (params.atLevels ρ) (fun x => x)
            (Nesting.ofArgs ((as.rename β).nest (fun _ => none) @ν₁))
            (Nesting.ofArgs ((as.rename β).nest (fun _ => none) @ν₂))
            (((as.rename β).atLevels ρ).subst σ₁).toSubst
            (((as.rename β).atLevels ρ).subst σ₂).toSubst
            (((as.rename β).atLevels ρ).subst σ₁').toSubst
            (((as.rename β).atLevels ρ).subst σ₂').toSubst :=
        fun has hp => InstanceArgs.nestSubst hS hent hinst decl fresh ρ β (marks decl D)
          as has hp hE hNS
      exact hinst hA decl fresh ρ β
        (fun e x hx => by
          have h := hpos e x hx
          rw [Term.rename] at h
          exact h.inst_args)
        hE (fun x => hNS.isPlain x)
        (fun has => args_nestSubst has fun e x hx => by
          have h := hpos e x hx
          rw [Term.rename] at h
          exact h.inst_args)
        hpl s hr
  | .sort _, _, hpos, _, hNS, _, hr | .const _ _ _ _, _, hpos, _, hNS, _, hr
  | .ctor _ _ _ _ _ _ _, _, hpos, _, hNS, _, hr
  | .recursor _ _ _ _ _ _ _ _ _ _ _ _, _, hpos, _, hNS, _, hr
  | .obs _ _ _ _ _ _ _ _, _, hpos, _, hNS, _, hr
  | .corec _ _ _ _ _ _ _ _ _, _, hpos, _, hNS, _, hr
  | .equality .., _, hpos, _, hNS, _, hr | .refl .., _, hpos, _, hNS, _, hr
  | .transp .., _, hpos, _, hNS, _, hr | .propExt .., _, hpos, _, hNS, _, hr
  | .coind .., _, hpos, _, hNS, _, hr =>
    hNS.reads_of_plain ρ hpos rfl hr

theorem InstanceArgs.nestSubst (hS : TypingSound sig ι) {sigT : Signature}
    (hent : sig.ValidEntries ι sigT) {marks : TypeDeclaration → Name → Nat → Prop}
    (hinst : ReadsInstances sig ι tie rd sigT marks)
    (decl : TypeDeclaration) (fresh : ∀ e ∈ sigT, ∀ D ∈ decl.names, D ∉ e.names) {k : Nat}
    (ρ : Fin k → Nat) {Γ : Scope} {ctx : Context k Γ} {Γ' : Scope}
    (β : Ren Γ' Γ) {ν₁ ν₂ : Nesting α Γ'} {σ₁ σ₂ σ₁' σ₂' : Subst 0 [] Γ'} (head : Nat → Prop) :
    {Δ : Scope} → (as : InstanceArgs k Γ Δ) → {params : Context k Δ} →
      HasInstanceArgs sigT ctx as params →
      (∀ (e : Scope.Entry) (x : Var Γ' e), (ν₁ x).isPlain = false →
        InstanceArgs.Positive (marks decl) head x (as.rename β)) →
      EqSubst sig ι (ctx.atLevels ρ) (fun x => σ₁ (β x)) (fun x => σ₂ (β x)) →
      NestSubst sig ι tie rd (ctx.atLevels ρ) @β @ν₁ @ν₂ @σ₁ @σ₂ @σ₁' @σ₂' →
      NestSubst sig ι tie rd (params.atLevels ρ) (fun x => x)
        (Nesting.ofArgs ((as.rename β).nest (fun _ => none) @ν₁))
        (Nesting.ofArgs ((as.rename β).nest (fun _ => none) @ν₂))
        (((as.rename β).atLevels ρ).subst σ₁).toSubst (((as.rename β).atLevels ρ).subst σ₂).toSubst
        (((as.rename β).atLevels ρ).subst σ₁').toSubst
        (((as.rename β).atLevels ρ).subst σ₂').toSubst
  | _, .nil, _, .nil _, _, _, _ =>
    { isPlain := fun x => (nomatch x), left := fun x => (nomatch x), right := fun x => (nomatch x),
      tied := fun _ _ x => (nomatch x),
      var := fun x => (nomatch x), secondOrder := fun X => (nomatch X),
      varQuality := fun x => (nomatch x), secondOrderQuality := fun X => (nomatch X) }
  | _, .snoc (e := .var) as a, _, .var (A := A₀) has ha, hpos, hE, hNS => by
    have hposas : ∀ (e : Scope.Entry) (x : Var Γ' e), (ν₁ x).isPlain = false →
        InstanceArgs.Positive (marks decl) head x
          (as.rename β) := fun e x hx => by
      have h := hpos e x hx
      rw [InstanceArgs.rename] at h
      cases h with
      | positive _ h' _ => exact h'
      | absent h' _ => exact h'
    have hposa : ∀ (e : Scope.Entry) (x : Var Γ' e), (ν₁ x).isPlain = false →
        Term.Positive (marks decl) x (a.rename β) := fun e x hx => by
      have h := hpos e x hx
      rw [InstanceArgs.rename] at h
      cases h with
      | positive _ _ hB => exact hB
      | absent _ hB => exact .absent hB
    have ih := InstanceArgs.nestSubst hS hent hinst decl fresh ρ β head as has hposas hE hNS
    exact (ih.params_var (A₀.atLevels ρ)
      (l₁ := (a.rename β).nest (fun _ => none) @ν₁) (l₂ := (a.rename β).nest (fun _ => none) @ν₂)
      (t₁ := ((a.rename β).atLevels ρ).subst σ₁) (t₂ := ((a.rename β).atLevels ρ).subst σ₂)
      (t₁' := ((a.rename β).atLevels ρ).subst σ₁') (t₂' := ((a.rename β).atLevels ρ).subst σ₂')
      (Term.nest_isPlain_congr (fun _ x => hNS.isPlain x) _)
      (fun h => (hNS.plain_eq ρ hposa h).1) (fun h => (hNS.plain_eq ρ hposa h).2)
      (fun t => ⟨Term.subst_congr (fun x => (hNS.tied t x).1) _,
        Term.subst_congr (fun x => (hNS.tied t x).2) _⟩)
      (fun _ s hr => Term.nestReads hS hent hinst decl fresh ρ β a ha hposa hE hNS s
        hr)
      (fun hpl => Term.nestQuality hS hent ρ β a ha hposa hE hNS hpl)).congr_subst
      (fun x => by cases x <;> rfl) (fun x => by cases x <;> rfl) (fun x => by cases x <;> rfl)
      (fun x => by cases x <;> rfl)
  | _, .snoc (e := .secondOrder ps ψ) as B, _, .secondOrder (Θ := Θ₀) (A := A₀) has hB, hpos, hE,
      hNS => by
    have hposas : ∀ (e : Scope.Entry) (x : Var Γ' e), (ν₁ x).isPlain = false →
        InstanceArgs.Positive (marks decl) head x
          (as.rename β) := fun e x hx => by
      have h := hpos e x hx
      rw [InstanceArgs.rename] at h
      cases h with
      | positive _ h' _ => exact h'
      | absent h' _ => exact h'
    have hposB : ∀ (e : Scope.Entry) (x : Var Γ' e), (ν₁ x).isPlain = false →
        Term.Positive (marks decl) (x.weakenN ps.length)
          (B.rename (Ren.liftN ps.length @β)) := fun e x hx => by
      have h := hpos e x hx
      rw [InstanceArgs.rename] at h
      cases h with
      | positive _ _ hB' => exact hB'
      | absent _ hB' => exact .absent hB'
    have ih := InstanceArgs.nestSubst hS hent hinst decl fresh ρ β head as has hposas hE hNS
    have eas : ∀ σ : Subst 0 [] Γ', ((as.rename β).atLevels ρ).subst σ =
        (as.atLevels ρ).subst (fun x => σ (β x)) := fun σ => by
      rw [InstanceArgs.atLevels, InstanceArgs.substLevels_rename]
      exact InstanceArgs.subst_rename_of (fun _ => rfl) _
    have eσ : ∀ (σ : Subst 0 [] Γ') (τ : Subst 0 [] (Scope.extend [] ps.length)),
        @Eq (Subst 0 [] (Γ.extend ps.length))
          (fun x => Subst.append σ τ (Ren.liftN ps.length @β x))
          (Subst.append (fun x => σ (β x)) τ) := fun σ τ =>
      Subst.ext (Subst.append_liftN_rename β (fun _ => rfl) τ)
    have hΘeq : ((Θ₀.subst as.toSubst).atLevels ρ).subst (fun x => σ₁ (β x)) =
        (Θ₀.atLevels ρ).subst (fun x => (((as.rename β).atLevels ρ).subst σ₁).toSubst x) := by
      rw [eas, Telescope.atLevels, Telescope.substLevels_subst_of
        (InstanceArgs.toSubst_substLevels _ as)]
      exact Telescope.subst_subst_of (InstanceArgs.toSubst_subst _ _) _
    have hposB' : ∀ (e : Scope.Entry) (z : Var (Γ'.extend ps.length) e),
        (Nesting.liftN ps.length @ν₁ z).isPlain = false →
        Term.Positive (marks decl) z (B.rename (Ren.liftN ps.length @β)) :=
      fun e z hz => by
        obtain ⟨x, rfl, hx⟩ := Nesting.exists_of_liftN _ z fun h => by
          rw [h] at hz
          exact nomatch hz
        exact hposB e x (Nest.isPlain_eq_false hx)
    refine (ih.params_secondOrder (Θ₀.atLevels ρ) (A₀.atLevels ρ) ψ
      (l₁ := (B.rename (Ren.liftN ps.length @β)).nest (fun _ => none)
        (Nesting.liftN ps.length @ν₁))
      (l₂ := (B.rename (Ren.liftN ps.length @β)).nest (fun _ => none)
        (Nesting.liftN ps.length @ν₂))
      (f₁ := ((B.rename (Ren.liftN ps.length @β)).atLevels ρ).subst (Subst.liftN ps.length @σ₁))
      (f₂ := ((B.rename (Ren.liftN ps.length @β)).atLevels ρ).subst (Subst.liftN ps.length @σ₂))
      (f₁' := ((B.rename (Ren.liftN ps.length @β)).atLevels ρ).subst
        (Subst.liftN ps.length @σ₁'))
      (f₂' := ((B.rename (Ren.liftN ps.length @β)).atLevels ρ).subst
        (Subst.liftN ps.length @σ₂'))
      (Term.nest_isPlain_congr (Nesting.liftN_isPlain_congr ps.length fun _ x => hNS.isPlain x) _)
      (fun h => (hNS.plain_eq_liftN ps.length ρ hposB h).1)
      (fun h => (hNS.plain_eq_liftN ps.length ρ hposB h).2)
      (fun t => ⟨Term.subst_congr (Subst.liftN_congr _ fun x => (hNS.tied t x).1) _,
        Term.subst_congr (Subst.liftN_congr _ fun x => (hNS.tied t x).2) _⟩)
      (fun _ s τ₁ τ₂ hτ hr => ?_) (fun hpl τ₁ τ₂ hτ q v n hv => ?_)).congr_subst
      (fun x => by cases x <;> rfl) (fun x => by cases x <;> rfl) (fun x => by cases x <;> rfl)
      (fun x => by cases x <;> rfl)
    · rw [Term.subst_append, Term.subst_append] at hr ⊢
      refine Term.nestReads hS hent hinst decl fresh ρ (Ren.liftN ps.length @β) B hB hposB' ?_ ?_ s
        hr
      · rw [Context.atLevels, Context.substLevels_append]
        exact (EqSubst.congr (eσ σ₁ τ₁) (eσ σ₂ τ₂)).2
          ((EqSubst.append_append_iff _ _ _ _ τ₁ τ₂).2 ⟨hE, hΘeq ▸ hτ⟩)
      · rw [Context.atLevels, Context.substLevels_append]
        exact hNS.append _ τ₁ τ₂
    · rw [Term.subst_append] at hv
      rw [Term.subst_append, Term.subst_append]
      refine Term.nestQuality (tie := tie) (rd := rd) (ν₂ := Nesting.liftN ps.length @ν₂)
        (σ₂ := Subst.append σ₂ τ₂) hS hent ρ (Ren.liftN ps.length @β) B hB hposB' ?_ ?_ hpl q v n
        hv
      · rw [Context.atLevels, Context.substLevels_append]
        exact (EqSubst.congr (eσ σ₁ τ₁) (eσ σ₂ τ₂)).2
          ((EqSubst.append_append_iff _ _ _ _ τ₁ τ₂).2 ⟨hE, hΘeq ▸ hτ⟩)
      · rw [Context.atLevels, Context.substLevels_append]
        exact hNS.append _ τ₁ τ₂

end

theorem ReadsInstances.readsNested (hS : TypingSound sig ι) {sigT : Signature}
    (hent : sig.ValidEntries ι sigT) {marks : TypeDeclaration → Name → Nat → Prop}
    (hinst : ReadsInstances sig ι tie rd sigT marks) :
    ReadsNested sig ι tie rd sigT marks :=
  fun hA decl fresh ρ _ β _ _ _ _ _ _ hpos hE hNS s hr =>
    Term.nestReads hS hent hinst decl fresh ρ β _ hA hpos hE hNS s hr

/-- A reading reads, at each use, the instances whose head type is marked at this use and whose
arguments are strictly positive at the marks of the inner use in the variables with a position. -/
theorem Reading.readsHeads (R : Reading sig ι α I) (hS : TypingSound sig ι) (hd : sig.Distinct)
    (hpre : sig.HasPrelude) (use : NestUse) :
    (sigT : Signature) → sig.ValidEntries ι sigT →
      ReadsHeads sig ι R.tied (R.rd use.inner) (R.rd use) sigT (use.inner.marks sigT)
        (use.marks sigT)
  | sigT, hent => fun hA decl fresh ρ _ β _ _ _ _ _ _ hposA hE hiso ih hpl s hr => by
    rename_i k Γ Δ ctx D qs ls ps as _ Γ' ν₁ ν₂ σ₁ σ₂ σ₁' σ₂'
    obtain ⟨declF, hΔ, hI, hD, hadm, has⟩ := hA.inst_inv
    subst hΔ
    have hsigT : WfSig sigT := presuppositions.wfCtx (contextPresuppositions.hasType hA)
    have hdT := hsigT.distinct
    have hpl₂ : (((Term.inst D qs ls ps as).rename β).nest (fun _ => none) @ν₂).isPlain =
        false := (Term.nest_isPlain_congr (fun _ x => hiso x) _).symm.trans hpl
    have hall : ∀ ν : Nesting α Γ',
        (((Term.inst D qs ls ps as).rename β).nest (fun _ => none) @ν).isPlain = false →
        ((as.rename β).nest (fun _ => none) @ν).all Nest.isPlain = false ∧
          ((Term.inst D qs ls ps as).rename β).nest (fun _ => none) @ν =
            .inst ((as.rename β).nest (fun _ => none) @ν) := fun ν h => by
      rw [Term.rename, Term.nest] at h ⊢
      rw [Nest.isPlain_ofArgs] at h
      refine ⟨h, ?_⟩
      unfold Nest.ofArgs
      rw [h]
      rfl
    obtain ⟨hall₁, hnest₁⟩ := hall @ν₁ hpl
    obtain ⟨-, hnest₂⟩ := hall @ν₂ hpl₂
    have hmark : ∀ {e' : Scope.Entry} (y : Var declF.scope e'),
        (Nesting.ofArgs ((as.rename β).nest (fun _ => none) @ν₁) y).isPlain = false →
        use.marks sigT decl D y.level := fun y hy =>
      InstanceArgs.marks_of_nest (fun e x hx => hposA e x (Nest.isPlain_eq_false hx)) y
        fun h => by
          rw [h] at hy
          exact nomatch hy
    have hDd : D ∉ decl.names := fun h => fresh _ hD.1 D h hD.mem_names
    obtain ⟨sigF, hsuf, hdecl⟩ := hsigT.wfTypeDeclaration hD.1
    have hdF := (hsigT.of_suffix ((List.suffix_cons _ _).trans hsuf)).distinct
    have hentF : sig.ValidEntries ι sigF :=
      fun e he => hent e (Signature.subset_of_cons_suffix hsuf he)
    have freshF : ∀ e ∈ sigF, ∀ D' ∈ declF.names, D' ∉ e.names := hdecl.fresh
    have hinstF : ReadsInstances sig ι R.tied (R.rd use.inner) sigF (use.inner.marks sigF) := by
      have h : ReadsHeads sig ι R.tied (R.rd use.inner.inner) (R.rd use.inner) sigF
          (use.inner.inner.marks sigF) (use.inner.marks sigF) :=
        Reading.readsHeads R hS hd hpre use.inner sigF hentF
      rwa [use.inner_inner] at h
    have hread : ReadsNested sig ι R.tied (R.rd use.inner) sigF (use.inner.marks sigF) :=
      ReadsInstances.readsNested hS hentF hinstF
    have hI' := hI.atLevels ρ
    have hinst : ∀ σ : Subst 0 [] Γ',
        (((Term.inst D qs ls ps as).rename β).atLevels ρ).subst σ =
          .inst D qs (ls.map (Level.atLevels ρ)) ps
            (((as.rename β).atLevels ρ).subst σ) := fun σ => by
      rw [Term.rename, Term.atLevels, Term.substLevels, Term.subst]
      rfl
    rw [hinst, hinst] at hr
    rw [hinst, hinst, hnest₁, hnest₂]
    let ρF : Fin declF.levels → Nat := fun i =>
      (hI'.levelSubst i).closedValue
    have hget : ∀ i,
        hI'.levelSubst i =
          (hI.levelSubst i).atLevels ρ :=
      fun i => congrFun (Level.getFin_map_subst _ ls hI.levels) i
    have hctxEq : Context.LevelEquiv
        ((hI.params).atLevels ρ)
        ((declF.params hI.inst).atLevels ρF) := by
      rw [Context.atLevels, Context.substLevels_substLevels]
      refine Context.substLevels_levelEquiv (fun i => ?_) _
      show (hI.levelSubst i).atLevels ρ ≈ _
      rw [← hget i]
      exact Level.equivalence.symm (Level.ofNat_closedValue _)
    have hNS₀ := (ih has).levelEquiv hctxEq
    have eas : ∀ σ : Subst 0 [] Γ', ((as.rename β).atLevels ρ).subst σ =
        (as.atLevels ρ).subst (fun x => σ (β x)) := fun σ => by
      rw [InstanceArgs.atLevels, InstanceArgs.substLevels_rename]
      exact InstanceArgs.subst_rename_of (fun _ => rfl) _
    have args_eqSubst : EqSubst sig ι ((declF.params hI.inst).atLevels ρF)
        (fun x => (((as.rename β).atLevels ρ).subst σ₁).toSubst x)
        (fun x => (((as.rename β).atLevels ρ).subst σ₂).toSubst x) := by
      rw [eas, eas]
      exact EqSubst.levelEquiv hctxEq ((hS.hasInstanceArgs hent has ρ).2 _ _ hE)
    obtain ⟨e₀, y₀, hy₀⟩ := InstanceArgs.exists_ofArgs (fun _ => none) (as.rename β) hall₁
    have hW : ∀ a a' : InstanceArgs 0 [] declF.scope,
        (∀ {e : Scope.Entry} (y : Var declF.scope e), declF.uniformScope.length ≤ y.level →
          a'.toSubst y = a.toSubst y) →
        ∀ {e : Scope.Entry} (y : Var declF.scope e),
          ((a.uniform declF.varying).withVarying (a'.varying declF.varying)).toSubst y =
            a.toSubst y := fun a a' h {_} y => by
      rcases Nat.lt_or_ge y.level declF.uniformScope.length with hy | hy
      · exact InstanceArgs.toSubst_uniform_withVarying a (a'.varying declF.varying) y hy
      · exact ((InstanceArgs.toSubst_withVarying_of_le declF.uniformScope.length
          (a.uniform declF.varying) (a'.uniform declF.varying) (a'.varying declF.varying)
          (fun z hz => absurd (Var.level_lt z) (Nat.not_lt.2 hz)) y hy).trans
          (congrArg (fun a'' => InstanceArgs.toSubst a'' y)
            (InstanceArgs.withVarying_split declF.varying a'))).trans (h y hy)
    have hid : ∀ a : InstanceArgs 0 [] declF.scope,
        ((InstanceArgs.identity declF.scope).atLevels ρF).subst (fun x => a.toSubst x) = a :=
      fun a => by
        rw [InstanceArgs.atLevels, InstanceArgs.identity_substLevels,
          InstanceArgs.identity_subst_toSubst]
    have hunif : ∀ (a : InstanceArgs 0 [] declF.scope) (bs : Args 0 [] declF.varyingParams)
        {e' : Scope.Entry} (y : Var declF.scope e'), y.level < declF.uniformScope.length →
        ((a.uniform declF.varying).withVarying bs).toSubst y = a.toSubst y :=
      fun a bs {_} y hy => InstanceArgs.toSubst_uniform_withVarying a bs y hy
    have hblockArgs : (∀ {e' : Scope.Entry} (y : Var declF.scope e'),
        (Nesting.ofArgs ((as.rename β).nest (fun _ => none) @ν₁) y).isPlain = false →
        y.level < declF.uniformScope.length) →
        (EqSubst sig ι ((declF.params hI.inst).atLevels ρF)
            (((((as.rename β).atLevels ρ).subst σ₁).uniform declF.varying).withVarying
              ((((as.rename β).atLevels ρ).subst σ₁').varying declF.varying)).toSubst
            (((((as.rename β).atLevels ρ).subst σ₂).uniform declF.varying).withVarying
              ((((as.rename β).atLevels ρ).subst σ₂').varying declF.varying)).toSubst) ∧
          ∀ bs₁ bs₂ : Args 0 [] declF.varyingParams,
            NestSubst sig ι R.tied (R.rd use.inner) ((declF.params hI.inst).atLevels ρF)
              (fun x => x) (Nesting.ofArgs ((as.rename β).nest (fun _ => none) @ν₁))
              (Nesting.ofArgs ((as.rename β).nest (fun _ => none) @ν₂))
              ((((as.rename β).atLevels ρ).subst σ₁).uniform declF.varying |>.withVarying
                bs₁).toSubst
              ((((as.rename β).atLevels ρ).subst σ₂).uniform declF.varying |>.withVarying
                bs₂).toSubst
              ((((as.rename β).atLevels ρ).subst σ₁').uniform declF.varying |>.withVarying
                bs₁).toSubst
              ((((as.rename β).atLevels ρ).subst σ₂').uniform declF.varying |>.withVarying
                bs₂).toSubst := fun hU => by
      have hvary : ∀ {e : Scope.Entry} (y : Var declF.scope e),
          declF.uniformScope.length ≤ y.level →
          (Nesting.ofArgs ((as.rename β).nest (fun _ => none) @ν₁) y).isPlain = true :=
        fun y hy => by
          cases hp : (Nesting.ofArgs ((as.rename β).nest (fun _ => none) @ν₁) y).isPlain with
          | true => rfl
          | false => exact absurd (hU y hp) (Nat.not_lt.2 hy)
      refine ⟨?_, fun bs₁ bs₂ => ?_⟩
      rotate_left
      exact hNS₀.of_agree
        (θ₁ := ((((as.rename β).atLevels ρ).subst σ₁).uniform declF.varying |>.withVarying
          bs₁).toSubst)
        (θ₂ := ((((as.rename β).atLevels ρ).subst σ₂).uniform declF.varying |>.withVarying
          bs₂).toSubst)
        (θ₁' := ((((as.rename β).atLevels ρ).subst σ₁').uniform declF.varying |>.withVarying
          bs₁).toSubst)
        (θ₂' := ((((as.rename β).atLevels ρ).subst σ₂').uniform declF.varying |>.withVarying
          bs₂).toSubst)
        (fun y hy => ⟨hunif _ _ y (hU y hy), hunif _ _ y (hU y hy), hunif _ _ y (hU y hy),
          hunif _ _ y (hU y hy)⟩)
        (fun y hy => by
          rcases Nat.lt_or_ge y.level declF.uniformScope.length with hl | hl
          · rw [hunif _ _ y hl, hunif _ _ y hl, hunif _ _ y hl, hunif _ _ y hl]
            exact ⟨hNS₀.left y hy, hNS₀.right y hy⟩
          · exact ⟨InstanceArgs.toSubst_withVarying_of_le declF.uniformScope.length _ _ bs₁
              (fun z hz => absurd (Var.level_lt z) (Nat.not_lt.2 hz)) y hl,
              InstanceArgs.toSubst_withVarying_of_le declF.uniformScope.length _ _ bs₂
              (fun z hz => absurd (Var.level_lt z) (Nat.not_lt.2 hz)) y hl⟩)
        (fun {_} {_} X {_} {_} hX hp =>
          hX.subst_eq fun y hy => hunif _ _ y (Nat.lt_trans hy (hU X hp)))
      rw [Subst.ext (hW _ _ fun y hy => hNS₀.left y (hvary y hy)),
        Subst.ext (hW _ _ fun y hy => hNS₀.right y (hvary y hy))]
      exact args_eqSubst
    have huF : ∀ D' ∈ declF.names, ∀ j < declF.uniformScope.length + declF.varying,
        Signature.MapsIn sigF declF D' j → j < declF.uniformScope.length :=
      fun _ hD' _ => hdecl.mapsIn_uniform hD'
    obtain ⟨hDm, ⟨T, hT⟩ | ⟨T, hT⟩⟩ := hD
    case inl =>
      replace hT : Signature.HasDataType sigT D declF T := ⟨hDm, hT⟩
      have data_maps : ∀ {e' : Scope.Entry} (y : Var declF.scope e'),
          (Nesting.ofArgs ((as.rename β).nest (fun _ => none) @ν₁) y).isPlain = false →
          declF.DataMapAt y.level := fun y hy =>
        (use.hasMapAt_of_marks hdT hDd (hmark y hy)).dataMapAt hdT hT
      obtain rfl : use = .map := Decidable.byContradiction fun hu =>
        let ⟨_, _, hT', _⟩ := NestUse.recursiveAt_of_marks hdT hDd hu (hmark y₀ hy₀)
        hdT.not_hasDataType_hasCodataType hT hT'
      have hU : ∀ {e' : Scope.Entry} (y : Var declF.scope e'),
          (Nesting.ofArgs ((as.rename β).nest (fun _ => none) @ν₁) y).isPlain = false →
          y.level < declF.uniformScope.length := fun y hy =>
        hdecl.positive_uniform (Var.level_lt y)
          (.inl ⟨T, hT.2.1, hT.2.2, (data_maps y hy T hT.2.1).1⟩)
      cases hdecl with
      | codata hb _ _ _ _ _ _ _ _ => exact absurd hT.2.1 (by simp [TypeDeclaration.dataTypes, hb])
      | data hb _ _ hΘF hpF _ _ _ =>
        have hTm := (hent.hasDataType hT).1
        obtain ⟨hargs, hNSb⟩ := hblockArgs hU
        obtain ⟨j, hok, hfin⟩ := R.instData
          (νs₁ := (as.rename β).nest (fun _ => none) @ν₁)
          (νs₂ := (as.rename β).nest (fun _ => none) @ν₂)
          (as₁' := ((as.rename β).atLevels ρ).subst σ₁')
          (as₂' := ((as.rename β).atLevels ρ).subst σ₂') hTm hI'
          (fun T' hT' => ((data_maps y₀ hy₀) T' hT').2 hI.inst) hadm
          (ValidTypeDeclaration.params (hent.hasDataType hT).2 hI.inst hadm ρF) hargs hr
        refine hfin fun m₁ m₂ hblock T' hT' c hc bs₁ bs₂ hVR => ?_
        have hNS := hNSb bs₁ bs₂
        have h := WfFields.reads R hS j (hΘF hI.inst hadm T' hT' c hc) hentF hread freshF huF
          ρF m₁ m₂ hVR
          (fun D' hD' c₁ c₂ hc' => by
            simp only [InstanceArgs.uniform_withVarying] at hc' ⊢
            exact hblock D' hD' c₁ c₂ hc')
          (β := fun x => x)
          (fun ν hν => (data_maps y₀ hy₀ T' hT').2 hI.inst c hc ν hν) hok
          (fun e y h => by
            cases hy : (Nesting.ofArgs ((as.rename β).nest (fun _ => none) @ν₁) y).isPlain with
            | true => rfl
            | false =>
              simp only [Nesting.ofPositive, ((data_maps y hy) T' hT').1, ite_true] at h
              exact nomatch h)
          (fun e y hy => by
            rw [Telescope.rename_id_of (fun _ => rfl)]
            exact hpF _ hadm T' hT' y ((data_maps y hy) T' hT').1 c hc)
          (hid _) (hid _) (hid _) hVR hNS
        rw [Telescope.rename_id_of (fun _ => rfl)] at h
        exact h
    replace hT : Signature.HasCodataType sigT D declF T := ⟨hDm, hT⟩
    -- Each type that the type reaches is strictly positive at the positions of the arguments.
    have hTmark : ∀ T' ∈ declF.codataTypes, declF.Reaches hI'.inst D T'.name →
        ∀ {e' : Scope.Entry} (y : Var declF.scope e'),
          (Nesting.ofArgs ((as.rename β).nest (fun _ => none) @ν₁) y).isPlain = false →
          T'.positive y.level = true := fun T' hT' hR _ y hy =>
      (use.hasMapAt_of_marks hdT hDd (hmark y hy)).codataMapAt hdT hT _ T' hT' hR
    have hTdir : use ≠ .map → declF.DirectCodata D := fun hu =>
      (NestUse.recursiveAt_of_marks hdT hDd hu (hmark y₀ hy₀)).directCodata hdT hT
    have hTplain : use = .below → ∀ I, (T.body I).Plain declF.names := fun h => by
      subst h
      rcases hmark y₀ hy₀ with hi | ⟨decl', T', hT', -, hpl⟩
      · exact absurd (TypeDeclaration.Positive.mem_names hi) hDd
      · obtain ⟨rfl, hTT⟩ := hdT.hasCodataType_unique hT hT'
        cases hTT
        exact hpl
    have hU : ∀ {e' : Scope.Entry} (y : Var declF.scope e'),
        (Nesting.ofArgs ((as.rename β).nest (fun _ => none) @ν₁) y).isPlain = false →
        y.level < declF.uniformScope.length := fun y hy =>
      hdecl.positive_uniform (Var.level_lt y)
        (.inr ⟨T, hT.2.1, hT.2.2, hTmark T hT.2.1 (hT.2.2 ▸ .refl) y hy⟩)
    cases hdecl with
    | data hb _ _ _ _ _ _ _ => exact absurd hT.2.1 (by simp [TypeDeclaration.codataTypes, hb])
    | codata hb _ _ hds hpF hfF _ _ _ =>
      have hTm := (hent.hasCodataType hT).1
      obtain ⟨hargs, hNSb⟩ := hblockArgs hU
      have hctxF := ValidTypeDeclaration.params (hent.hasCodataType hT).2 hI.inst hadm ρF
      have hplainOf : ∀ {e' : Scope.Entry} (y : Var declF.scope e'), T.positive y.level = false →
          (Nesting.ofArgs ((as.rename β).nest (fun _ => none) @ν₁) y).isPlain = true :=
        fun y hy => by
          cases h : (Nesting.ofArgs ((as.rename β).nest (fun _ => none) @ν₁) y).isPlain with
          | true => rfl
          | false =>
            rw [hTmark T hT.2.1 (hT.2.2 ▸ .refl) y h] at hy
            exact nomatch hy
      obtain ⟨j, hok, hfin⟩ := R.inst use
        (νs₁ := (as.rename β).nest (fun _ => none) @ν₁)
        (νs₂ := (as.rename β).nest (fun _ => none) @ν₂)
        (as₁' := ((as.rename β).atLevels ρ).subst σ₁')
        (as₂' := ((as.rename β).atLevels ρ).subst σ₂') hTm hI'
        (fun h => hTplain h _) (fun hu => (hTdir hu T hT.2.1 hT.2.2 _).liftable _)
        (fun _ =>
          have hcl := fun {a a' : InstanceArgs 0 [] declF.scope} =>
            WfDestructors.supportClosed hS hd (n := hI'.sort.level.closedValue) (a := a)
              (a' := a') hI' (hds hI.inst hadm T hT.2.1) hentF huF
              (hpF _ hadm T hT.2.1) hctxF
          ⟨hpre, hcl fun y hy => hNS₀.left y (hplainOf y hy),
            hcl fun y hy => hNS₀.right y (hplainOf y hy)⟩)
        hadm hctxF hargs hNS₀ hr
      have hDF : D ∈ declF.names := hT.2.2 ▸ TypeDeclaration.codata_name_mem_names hT.2.1
      refine hfin fun m₁ m₂ hblock T' hT' hTr bs₁ bs₂ hVR => ?_
      -- At a use that no map resumes, the type reaches itself only.
      have hone : use ≠ .map → T'.name = D := fun hu =>
        (TypeDeclaration.reaches_iff_of_direct fun T'' h e => hTdir hu T'' h e _).1 hTr
      have h := WfDestructors.reads R hS hd use.inner (hds hI.inst hadm T' hT') hentF hread freshF
        (fun D' hD' j hj h => huF D' hD' j hj (use.mapsIn_of_inner hdF h))
        (S := declF.Reaches hI'.inst D)
        ⟨hTm.1, hok, hVR, fun D' hD' hS' c₁ c₂ hc' => by
          simp only [InstanceArgs.uniform_withVarying] at hc' ⊢
          exact hblock D' hD' hS' c₁ c₂ hc',
          fun ht D' hD' c₁ c₂ hc' => by
            simp only [InstanceArgs.uniform_withVarying] at hc' ⊢
            rw [InstanceArgs.toSubst_inj fun y => (hNS₀.tied ht y).1,
              InstanceArgs.toSubst_inj fun y => (hNS₀.tied ht y).2]
            exact ValidTypeDeclaration.codataInstanceRel_sort hd hTm.1 (hent.hasCodataType hT).2
              hTm.2.1 hI' hadm D' hD' _ _
              ⟨_, _, hc', Term.LevelEquiv.refl _, Term.LevelEquiv.refl _⟩⟩
        (fun ν hν => ⟨fun D' hD' => .step hTr hT' hν hD', fun hu νs hνs => by
          replace hu : use ≠ .map := fun h => hu (congrArg NestUse.inner h)
          rcases hTdir hu T' hT' (hone hu) _ ν hν with h | h <;> rw [h] at hνs <;> cases hνs⟩)
        (β := fun x => x)
        (fun e y h => by
          cases hy : (Nesting.ofArgs ((as.rename β).nest (fun _ => none) @ν₁) y).isPlain with
          | true => rfl
          | false =>
            simp only [Nesting.ofPositive, hTmark T' hT' hTr y hy, ite_true] at h
            exact nomatch h)
        (fun e y hy => by
          rw [Destructors.rename_id_of (fun _ => rfl)]
          have hp := hTmark T' hT' hTr y hy
          by_cases hu : use = .map
          · exact hu ▸ hpF _ hadm T' hT' y hp
          · exact (hfF _ hadm T' hT' (hone hu ▸ hTdir hu) y hp).mono fun _ _ h => h.inner hdF use)
        ⟨hVR, hNSb bs₁ bs₂, hid _, hid _, hid _⟩
      rw [Destructors.rename_id_of (fun _ => rfl)] at h
      exact h
termination_by sigT => sigT.length
decreasing_by
  have := List.IsSuffix.length_le hsuf
  simp only [List.length_cons] at this ⊢
  omega

theorem Reading.readsInstances (R : Reading sig ι α I) (hS : TypingSound sig ι)
    (hd : sig.Distinct) (hpre : sig.HasPrelude) (use : NestUse) (sigT : Signature)
    (hent : sig.ValidEntries ι sigT) :
    ReadsInstances sig ι R.tied (R.rd use.inner) sigT (use.inner.marks sigT) := by
  have h : ReadsHeads sig ι R.tied (R.rd use.inner.inner) (R.rd use.inner) sigT
      (use.inner.inner.marks sigT) (use.inner.marks sigT) :=
    R.readsHeads hS hd hpre use.inner sigT hent
  rwa [use.inner_inner] at h

end

end

end Sic.Core
