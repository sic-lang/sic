module

public import Sic.Core.Substitution.Heads
import Sic.Core.Substitution.Composition

/-!
# Nestings of a Type

This module defines when a nesting of annex 08 of RFC 36 is one of a type: each of its positions is
that of an instance, and each nesting of an argument that of an argument.
It states that the nesting of a type is one of it at any substitution.
A nesting that holds a position beyond the arguments of an instance says nothing of the type, so
that what a type reads at the positions of its nesting needs this relation.

ADE have no declared types, and no nesting.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {k : Nat} {β : Type}

mutual

/-- The nesting `ν` is one of the type `A`: each of its positions is that of an instance, and each
nesting of an argument that of an argument. -/
def Term.Fits {Γ : Scope} : Nest β → Term k Γ → Prop
  | .plain, _ => True
  | .direct _, A => A.IsInst
  | .inst νs, A => ∃ (Δ : Scope) (D : Name) (qs : List Quality) (ls : List (Level k))
      (ps : List Grade) (as : InstanceArgs k Γ Δ), A = .inst D qs ls ps as ∧
        InstanceArgs.Fits νs as

/-- The nestings `λ̄` are ones of the arguments `ā`, the last one first, as `Term.Fits`. -/
def InstanceArgs.Fits {Γ Δ : Scope} : List (Nest β) → InstanceArgs k Γ Δ → Prop
  | [], _ => True
  | ν :: νs, .snoc as A => A.Fits ν ∧ InstanceArgs.Fits νs as
  | _ :: _, .nil => False

end

mutual

theorem Term.Fits.subst {Γ Δ : Scope} (θ : Subst k Γ Δ) : {ν : Nest β} → {A : Term k Δ} →
    A.Fits ν → (A.subst θ).Fits ν
  | .plain, _, _ => trivial
  | .direct _, _, h => Term.IsInst.subst θ h
  | .inst νs, _, h => by
    obtain ⟨_, _, _, _, _, as, rfl, h⟩ := h
    exact ⟨_, _, _, _, _, _, rfl, InstanceArgs.Fits.subst θ νs as h⟩

theorem InstanceArgs.Fits.subst {Γ Δ Ξ : Scope} (θ : Subst k Γ Δ) : (νs : List (Nest β)) →
    (as : InstanceArgs k Δ Ξ) → as.Fits νs → (as.subst θ).Fits νs
  | [], _, _ => trivial
  | _ :: νs, .snoc as _, h =>
    ⟨Term.Fits.subst (Subst.liftN _ θ) h.1, InstanceArgs.Fits.subst θ νs as h.2⟩

end

theorem Term.Fits.ofArgs {Γ Δ : Scope} {νs : List (Nest β)} {D : Name} {qs : List Quality}
    {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ Δ} (h : as.Fits νs) :
    (Term.inst D qs ls ps as).Fits (Nest.ofArgs νs) := by
  unfold Nest.ofArgs
  split
  · trivial
  · exact ⟨_, _, _, _, _, _, rfl, h⟩

theorem Subst.liftN_fits : {Γ Δ : Scope} → (n : Nat) → (θ : Subst k Γ Δ) → {ν : Nesting β Δ} →
    (∀ (e : Scope.Entry) (x : Var Δ e), (θ x).Fits (ν x)) →
      ∀ (e : Scope.Entry) (x : Var (Δ.extend n) e),
        (Subst.liftN n θ x).Fits (Nesting.liftN n @ν x)
  | _, _, 0, _, _, h => h
  | Γ, Δ, n + 1, θ, _, h =>
    Subst.liftN_fits (Γ := .var :: Γ) (Δ := .var :: Δ) n (Subst.lift θ) fun _ x =>
      match x with
      | .zero => trivial
      | .succ x => by
        show ((θ x).rename _).Fits _
        rw [Term.rename_eq_subst]
        exact (h _ x).subst _

mutual

/-- The nesting of a type is one of it at any substitution whose terms the nestings of its
variables are ones of. -/
theorem Term.fits_nest {l : Nat} (mark : Name → Option β) (L : Fin l → Level k) :
    {Γ Δ : Scope} → (θ : Subst k Γ Δ) → {ν : Nesting β Δ} →
      (∀ (e : Scope.Entry) (x : Var Δ e), (θ x).Fits (ν x)) → (A : Term l Δ) →
        ((A.substLevels L).subst θ).Fits (A.nest mark @ν)
  | _, _, θ, _, h, .var x ts => by
    rw [Term.substLevels, Term.subst, Term.instantiate_eq_subst₀, Term.subst₀_eq_subst]
    exact (h _ x).subst _
  | _, _, θ, _, h, .inst D _ _ _ as => by
    rw [Term.substLevels, Term.subst]
    unfold Term.nest
    cases mark D with
    | some _ => trivial
    | none => exact .ofArgs (InstanceArgs.fits_nest mark L θ h as)
  | _, _, _, _, _, .sort _ | _, _, _, _, _, .const .. | _, _, _, _, _, .ctor ..
  | _, _, _, _, _, .recursor .. | _, _, _, _, _, .obs .. | _, _, _, _, _, .corec ..
  | _, _, _, _, _, .equality .. | _, _, _, _, _, .refl .. | _, _, _, _, _, .transp ..
  | _, _, _, _, _, .propExt .. | _, _, _, _, _, .proj .. | _, _, _, _, _, .coind .. => trivial

theorem InstanceArgs.fits_nest {l : Nat} (mark : Name → Option β) (L : Fin l → Level k) :
    {Γ Δ Ξ : Scope} → (θ : Subst k Γ Δ) → {ν : Nesting β Δ} →
      (∀ (e : Scope.Entry) (x : Var Δ e), (θ x).Fits (ν x)) → (as : InstanceArgs l Δ Ξ) →
        ((as.substLevels L).subst θ).Fits (as.nest mark @ν)
  | _, _, _, _, _, _, .nil => trivial
  | _, _, _, θ, _, h, .snoc as B =>
    ⟨Term.fits_nest mark L _ (Subst.liftN_fits _ θ h) B, InstanceArgs.fits_nest mark L θ h as⟩

end

theorem Destructors.Pos.obsSubst_fits {Γ : Scope} {l : Nat} {d : Name}
    {p q ς : Grade} {ps' : List Parameter}
    {f : Name → (ps' : List Parameter) → Term k (Γ.extend ps'.length)} :
    {Δ : Scope} → {ns : List Name} → {ds : Destructors l Δ ns} → {Ξ : Scope} →
      {Θ : Telescope l Ξ ps'} → {B : Term l (Ξ.extend ps'.length)} →
      {ψ : ResultOwnership Grade ps'.length} → (hpos : ds.Pos d p q ς Ξ Θ B ψ) →
      {θ : Subst k Γ Δ} → {ν : Nesting β Δ} →
      (∀ (e : Scope.Entry) (x : Var Δ e), (θ x).Fits (ν x)) →
      ∀ (e : Scope.Entry) (x : Var Ξ e), (hpos.obsSubst f θ x).Fits (hpos.nesting @ν x)
  | _, _, _, _, _, _, _, .here, _, _, h => h
  | _, _, _, _, _, _, _, .there hpos, _, _, h => hpos.obsSubst_fits fun _ x =>
    match x with
    | .zero => trivial
    | .succ x => h _ x

theorem InstanceArgs.Fits.toSubst {Γ : Scope} : {Δ : Scope} → {νs : List (Nest β)} →
    {as : InstanceArgs k Γ Δ} → as.Fits νs →
      ∀ (e : Scope.Entry) (x : Var Δ e), (as.toSubst x).Fits (Nesting.ofArgs νs x)
  | _, [], _, _, _, x => by cases x <;> trivial
  | _, _ :: _, .snoc _ _, h, _, x =>
    match x with
    | .zero => h.1
    | .succ y => InstanceArgs.Fits.toSubst h.2 _ y

mutual

/-- A type is an instance of the declared types of itself down to the positions of a nesting of it.
-/
theorem Term.Fits.sameHeads {R : List (Level k) → List (Level k) → Prop}
    (hR : ∀ ls, R ls ls) {Γ : Scope} : {ν : Nest β} → {A : Term k Γ} → A.Fits ν →
      A.SameHeads R ν A
  | .plain, _, _ | .direct _, _, _ => trivial
  | .inst νs, _, h => by
    obtain ⟨_, _, _, ls, _, as, rfl, h⟩ := h
    exact ⟨_, _, _, _, _, _, as, as, rfl, rfl, hR ls, InstanceArgs.Fits.sameHeads hR νs as h⟩

theorem InstanceArgs.Fits.sameHeads {R : List (Level k) → List (Level k) → Prop}
    (hR : ∀ ls, R ls ls) {Γ Δ : Scope} :
    (νs : List (Nest β)) → (as : InstanceArgs k Γ Δ) → as.Fits νs → as.SameHeads R νs as
  | [], .nil, _ | [], .snoc _ _, _ => trivial
  | _ :: νs, .snoc as _, h =>
    ⟨Term.Fits.sameHeads hR h.1, InstanceArgs.Fits.sameHeads hR νs as h.2⟩

end

theorem InstanceArgs.Fits.of_withVarying {k : Nat} {β : Type} {Γ : Scope} : {Δ : Scope} →
    (n : Nat) → (νs : List (Nest β)) → {as : InstanceArgs k Γ Δ} →
      {bs : Args k Γ (List.replicate n ⟨.zero, .zero⟩)} → (as.withVarying bs).Fits νs →
        as.Fits (νs.drop n)
  | _, 0, _, _, .nil, h => h
  | Δ, n + 1, νs, as, .cons b bs, h => by
    have h := InstanceArgs.Fits.of_withVarying (Δ := .var :: Δ) n νs
      (as := .snoc (e := .var) as b) h
    rw [show νs.drop (n + 1) = (νs.drop n).tail by rw [List.tail_drop]]
    generalize νs.drop n = μs at h
    cases μs with
    | nil => cases as <;> trivial
    | cons _ _ => exact h.2

theorem InstanceArgs.Fits.withVarying {k : Nat} {β : Type} {Γ : Scope} : {Δ : Scope} →
    (n : Nat) → (νs : List (Nest β)) → {as : InstanceArgs k Γ Δ} → as.Fits (νs.drop n) →
      (∀ μ ∈ νs.take n, μ = .plain) → (bs : Args k Γ (List.replicate n ⟨.zero, .zero⟩)) →
        (as.withVarying bs).Fits νs
  | _, 0, _, _, h, _, .nil => h
  | Δ, n + 1, νs, as, h, hv, .cons b bs => by
    refine InstanceArgs.Fits.withVarying (Δ := .var :: Δ) n νs (as := .snoc (e := .var) as b) ?_
      (fun μ hμ => hv μ (List.mem_of_mem_take (i := n) (by
        rwa [List.take_take, Nat.min_eq_left (Nat.le_succ n)]))) bs
    have hh : ∀ μ, (νs.drop n)[0]? = some μ → μ = .plain := fun μ hμ => by
      rw [List.getElem?_drop] at hμ
      exact hv μ (List.mem_of_getElem? (i := n)
        ((List.getElem?_take_of_lt (Nat.lt_succ_self n)).trans hμ))
    rw [show νs.drop (n + 1) = (νs.drop n).tail by rw [List.tail_drop]] at h
    generalize νs.drop n = μs at h hh ⊢
    cases μs with
    | nil => exact trivial
    | cons μ μs => exact ⟨hh μ rfl ▸ trivial, h⟩

end Sic.Core
