module

public import Sic.Core.Lifting.Neutral
public import Sic.Core.Typing.Block
import Sic.Core.Lifting.Substitution
import Sic.Core.Syntax.Signature

/-!
# Types Over the Types of a Block

This module describes the types that the lifting of a codata type of annex 13 of RFC 36 lifts: the
results of its destructors, at the observations of a term.
Each is a type of the signature before the block, in which the type variables of the block are the
types of the block at one instance and at one list of uniform arguments, and the other variables
are neutral abstractions, parameters or observations.
An instance of a type of the block, at a position of such a type, is thus at the arguments that the
motive of this type is over, and an instance of another type holds such types only.

ADE have no declared types, and no liftings.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {k : Nat} {decl : TypeDeclaration} {qs : List Quality} {ls : List (Level k)}
  {ps : List Grade} {sig : Signature}

/-! ## Substitutions by the Types of the Block -/

/-- The substitution `θ` gives each variable a neutral abstraction, or a type of the block of `decl`
at the instance `qs`, `ls`, `ps` and at the uniform arguments of `ā`. -/
def Subst.OverBlock (decl : TypeDeclaration) (qs : List Quality) (ls : List (Level k))
    (ps : List Grade) {Γ Δ : Scope} (as : InstanceArgs k Γ decl.scope) (θ : Subst k Γ Δ) : Prop :=
  ∀ {e : Scope.Entry} (x : Var Δ e), Term.Neutral e.params.length (θ x) ∨
    ∃ E ∈ decl.names, ∃ bs : Args k (Γ.extend e.params.length) decl.varyingParams,
      θ x = .inst E qs ls ps
        (((as.rename (Ren.weakenN e.params.length)).uniform decl.varying).withVarying bs)

theorem Subst.OverBlock.lift {Γ Δ : Scope} {as : InstanceArgs k Γ decl.scope} {θ : Subst k Γ Δ}
    (h : Subst.OverBlock decl qs ls ps as θ) {e₀ : Scope.Entry} :
    Subst.OverBlock decl qs ls ps (as.rename Ren.weaken) (Subst.lift (e := e₀) θ) := by
  intro e x
  cases x with
  | zero => exact .inl (.var ..)
  | succ x =>
    rcases h x with hn | ⟨E, hE, bs, hθ⟩
    · exact .inl (hn.rename Ren.weaken)
    · refine .inr ⟨E, hE, bs.rename (Ren.liftN _ Ren.weaken), ?_⟩
      show (θ x).rename (Ren.liftN _ Ren.weaken) = _
      rw [show θ x = _ from hθ, Term.rename, InstanceArgs.withVarying_rename,
        ← InstanceArgs.uniform_rename, InstanceArgs.rename_liftN_weakenN]

theorem Subst.OverBlock.liftN : (n : Nat) → {Γ Δ : Scope} → {as : InstanceArgs k Γ decl.scope} →
    {θ : Subst k Γ Δ} → Subst.OverBlock decl qs ls ps as θ →
      Subst.OverBlock decl qs ls ps (as.rename (Ren.weakenN n)) (Subst.liftN n θ)
  | 0, _, _, as, _, h => by
    rw [show as.rename (Ren.weakenN 0) = as from InstanceArgs.rename_id_of (fun _ => rfl) as]
    exact h
  | n + 1, Γ, Δ, as, _, h => by
    intro x
    have h' := Subst.OverBlock.liftN n (Γ := .var :: Γ) (Δ := .var :: Δ) h.lift x
    rwa [InstanceArgs.rename_rename_of (α₁ := Ren.weakenN (Γ := .var :: Γ) n) (α₂ := Ren.weaken)
      (α₃ := Ren.weakenN (n + 1)) (fun _ => rfl)] at h'

/-! ## Types Over the Types of the Block -/

/-- The type `A` is a type of the signature, at a substitution by types of the block at the instance
`qs`, `ls`, `ps` and at the uniform arguments of `ā`. -/
def Term.OverBlock (sig : Signature) (decl : TypeDeclaration) (qs : List Quality)
    (ls : List (Level k)) (ps : List Grade) {Γ : Scope} (as : InstanceArgs k Γ decl.scope)
    (A : Term k Γ) : Prop :=
  ∃ (Δ : Scope) (θ : Subst k Γ Δ) (A₀ : Term k Δ),
    Subst.OverBlock decl qs ls ps as θ ∧ A₀.Instanced sig ∧ A = A₀.subst θ

/-- The arguments `ā'` of an instance are arguments of the signature, at a substitution as for
`Term.OverBlock`. -/
def InstanceArgs.OverBlock (sig : Signature) (decl : TypeDeclaration) (qs : List Quality)
    (ls : List (Level k)) (ps : List Grade) {Γ Ξ : Scope} (as' : InstanceArgs k Γ Ξ)
    (as : InstanceArgs k Γ decl.scope) : Prop :=
  ∃ (Δ : Scope) (θ : Subst k Γ Δ) (as₀ : InstanceArgs k Δ Ξ),
    Subst.OverBlock decl qs ls ps as θ ∧ as₀.Instanced sig ∧ as' = as₀.subst θ

/-- No instantiation of a neutral abstraction is an instance of a declared type. -/
theorem Term.Neutral.instantiate_ne_inst {Γ Ξ : Scope} {ps' : List Parameter}
    {u : Term k (Γ.extend ps'.length)} (h : Term.Neutral ps'.length u) (ts : Args k Γ ps')
    {D : Name} {qs' : List Quality} {ls' : List (Level k)} {ps'' : List Grade}
    {as : InstanceArgs k Γ Ξ} : u.instantiate ts ≠ .inst D qs' ls' ps'' as := by
  rw [Term.instantiate_eq_subst₀]
  cases h with
  | obs => rw [Term.subst₀]; nofun
  | var y us => rw [Term.subst₀_var, Args.toSubst₀_weakenN]; nofun

/-- An instance that is a type over the types of a block, which the signature does not declare, is a
type of the block at its instance and at its uniform arguments, or an instance of another type at
arguments over the types of the block. -/
theorem Term.OverBlock.inst_inv (fresh : ∀ e ∈ sig, ∀ D ∈ decl.names, D ∉ e.names) {Γ Ξ : Scope}
    {as : InstanceArgs k Γ decl.scope} {D : Name} {qs' : List Quality} {ls' : List (Level k)}
    {ps' : List Grade} {as' : InstanceArgs k Γ Ξ}
    (h : (Term.inst D qs' ls' ps' as').OverBlock sig decl qs ls ps as) :
    (D ∈ decl.names ∧ ∃ bs : Args k Γ decl.varyingParams, Term.inst D qs' ls' ps' as' =
      .inst D qs ls ps ((as.uniform decl.varying).withVarying bs)) ∨
      D ∉ decl.names ∧ as'.OverBlock sig decl qs ls ps as := by
  obtain ⟨Δ, θ, A₀, hθ, hA₀, hA⟩ := h
  cases A₀ with
  | var x ts =>
    rw [Term.subst] at hA
    rcases hθ x with hn | ⟨E, hE, bs, hx⟩
    · exact absurd hA.symm (hn.instantiate_ne_inst _)
    · rw [show θ x = _ from hx, Term.instantiate_eq_subst₀, Term.subst₀,
        InstanceArgs.withVarying_subst₀, ← InstanceArgs.uniform_subst₀,
        InstanceArgs.rename_weakenN_instantiate] at hA
      cases (Term.inst.inj hA).2.1
      exact .inl ⟨hE, _, hA⟩
  | inst E _ _ _ as₀ =>
    rw [Term.subst] at hA
    cases hA
    simp only [Term.Instanced] at hA₀
    obtain ⟨_, _, _, hD, -⟩ := hA₀.1
    exact .inr ⟨fun hD' => fresh _ hD.1 _ hD' hD.mem_names, Δ, θ, as₀, hθ, hA₀.2, rfl⟩
  | _ => simp [Term.subst] at hA

theorem InstanceArgs.OverBlock.snoc_inv {Γ Ξ : Scope} {e : Scope.Entry}
    {as : InstanceArgs k Γ decl.scope} {as' : InstanceArgs k Γ Ξ}
    {B : Term k (Γ.extend e.params.length)}
    (h : (InstanceArgs.snoc as' B).OverBlock sig decl qs ls ps as) :
    as'.OverBlock sig decl qs ls ps as ∧
      B.OverBlock sig decl qs ls ps (as.rename (Ren.weakenN e.params.length)) := by
  obtain ⟨Δ, θ, as₀, hθ, has₀, h⟩ := h
  cases as₀ with
  | snoc as₀ B₀ =>
    simp only [InstanceArgs.Instanced] at has₀
    rw [InstanceArgs.subst] at h
    obtain ⟨h₁, h₂⟩ := InstanceArgs.snoc.inj h
    exact ⟨⟨Δ, θ, as₀, hθ, has₀.2, h₁⟩, _, _, B₀, hθ.liftN _, has₀.1, h₂⟩

theorem InstanceArgs.OverBlock.uniform {Γ : Scope} {as : InstanceArgs k Γ decl.scope} :
    {Ξ : Scope} → (n : Nat) → {as' : InstanceArgs k Γ (Ξ.extend n)} →
      as'.OverBlock sig decl qs ls ps as → (as'.uniform n).OverBlock sig decl qs ls ps as
  | _, 0, _, h => h
  | Ξ, n + 1, as', h => by
    have ih := InstanceArgs.OverBlock.uniform (Ξ := .var :: Ξ) n h
    unfold InstanceArgs.uniform at ih ⊢
    simp only [InstanceArgs.split]
    generalize InstanceArgs.split (Δ := .var :: Ξ) n as' = p at ih ⊢
    obtain ⟨as₀, bs⟩ := p
    cases as₀ with
    | snoc as₀ b => exact ih.snoc_inv.1

/-! ## Liftings of the Types of the Block -/

/-- The lifting `ρ` gives the types of the block of `decl` that it lifts motives over the parameters
that vary at the uniform arguments of `ā`, and over a term of the type at them. -/
def Lifting.BlocksOver (hI : decl.AsMany qs ls ps) {Γ' Γ : Scope} (as : InstanceArgs k Γ decl.scope)
    (ρ : Lifting k Γ' Γ) : Prop :=
  ∀ E b, ρ.block E = some b → ∃ M l π χ,
    b = ⟨decl.varying, hI.varyingTelescope as, hI.typeAt E as, M, l, π, χ⟩

variable {hI : decl.AsMany qs ls ps} {Γ' Γ : Scope} {as : InstanceArgs k Γ decl.scope}

theorem Lifting.BlocksOver.weaken {e : Scope.Entry} {ρ : Lifting k Γ' Γ}
    (h : Lifting.BlocksOver hI as ρ) : Lifting.BlocksOver hI as (ρ.weaken (e := e)) :=
  fun E b hb => by
    obtain ⟨b₀, hb₀, rfl⟩ := Option.map_eq_some_iff.1 (show (ρ.block E).map _ = some b from hb)
    obtain ⟨M, l, π, χ, rfl⟩ := h E b₀ hb₀
    exact ⟨_, l, π, χ, rfl⟩

theorem Lifting.BlocksOver.lift {e : Scope.Entry} {ρ : Lifting k Γ' Γ}
    (h : Lifting.BlocksOver hI as ρ) :
    Lifting.BlocksOver hI (as.rename Ren.weaken) (ρ.lift (e := e)) := fun E b hb => by
  obtain ⟨b₀, hb₀, rfl⟩ := Option.map_eq_some_iff.1 (show (ρ.block E).map _ = some b from hb)
  obtain ⟨M, l, π, χ, rfl⟩ := h E b₀ hb₀
  refine ⟨_, l, π, χ, Lifting.BlockMotive.mk_congr _ _ _ ?_ ?_ rfl⟩
  · rw [InstanceArgs.rename_eq_subst, ← hI.varyingTelescope_subst]
    exact Telescope.rename_eq_subst_of (fun _ => rfl) _
  · rw [InstanceArgs.rename_eq_subst, ← hI.typeAt_subst]
    exact Term.rename_eq_subst_of (Subst.liftN_eta_of _ fun _ => rfl) _

theorem Lifting.BlocksOver.liftN : (n : Nat) → {Γ' Γ : Scope} →
    {as : InstanceArgs k Γ decl.scope} → {ρ : Lifting k Γ' Γ} → Lifting.BlocksOver hI as ρ →
      Lifting.BlocksOver hI (as.rename (Ren.weakenN n)) (ρ.liftN n)
  | 0, _, _, as, _, h => by
    rw [show as.rename (Ren.weakenN 0) = as from InstanceArgs.rename_id_of (fun _ => rfl) as]
    exact h
  | n + 1, Γ', Γ, as, _, h => by
    have h' := Lifting.BlocksOver.liftN n (Γ' := .var :: Γ') (Γ := .var :: Γ) h.lift
    rwa [InstanceArgs.rename_rename_of (α₁ := Ren.weakenN (Γ := .var :: Γ) n) (α₂ := Ren.weaken)
      (α₃ := Ren.weakenN (n + 1)) (fun _ => rfl)] at h'

end Sic.Core
