module

public import Sic.Core.Nesting
public import Sic.Core.Substitution
public import Sic.Core.Syntax.LevelEquiv
import Sic.Core.Substitution.Composition

/-!
# Declared Types Down to the Positions of a Nesting

This module defines when two types are instances of the same declared types down to the positions of
a nesting of annex 08 of RFC 36, and states that the substitutions of a type are such types when
they give each variable such types: the positions tell which arguments of an instance hold a type,
and this relation which declared types are above them.
A relation between the levels of the two types is a parameter, since the maps compare types of any
two levels, and the liftings of two types have equal levels only when these types do.

ADE have no declared types, and no nesting.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

/-! ## Same Declared Types -/

mutual

/-- `A` and `A'`, of any two scopes, are instances of the same declared types at the same qualities
and grades, and at levels that `R` relates, down to the positions of the nesting `ν`. -/
def Term.SameHeads {β : Type} {k k' : Nat} (R : List (Level k) → List (Level k') → Prop)
    {Γ Γ' : Scope} : Nest β → Term k Γ → Term k' Γ' → Prop
  | .inst νs, A, A' => ∃ (Δ : Scope) (D : Name) (qs : List Quality) (ls : List (Level k))
      (ls' : List (Level k')) (ps : List Grade) (as : InstanceArgs k Γ Δ)
      (as' : InstanceArgs k' Γ' Δ), A = .inst D qs ls ps as ∧ A' = .inst D qs ls' ps as' ∧
        R ls ls' ∧ InstanceArgs.SameHeads R νs as as'
  | _, _, _ => True

/-- The arguments `ā` and `ā'` are instances of the same declared types, `Term.SameHeads`, down to
the positions of their nestings `λ̄`, the last one first. -/
def InstanceArgs.SameHeads {β : Type} {k k' : Nat} (R : List (Level k) → List (Level k') → Prop)
    {Γ Γ' Δ : Scope} :
    List (Nest β) → InstanceArgs k Γ Δ → InstanceArgs k' Γ' Δ → Prop
  | ν :: νs, .snoc as A, .snoc as' A' =>
    Term.SameHeads R ν A A' ∧ InstanceArgs.SameHeads R νs as as'
  | _, _, _ => True

end

variable {β : Type} {k k' : Nat} {R : List (Level k) → List (Level k') → Prop}

theorem InstanceArgs.SameHeads.toSubst {Γ Γ' : Scope} :
    {Δ : Scope} → {νs : List (Nest β)} → {as : InstanceArgs k Γ Δ} → {as' : InstanceArgs k' Γ' Δ} →
      as.SameHeads R νs as' → ∀ (e : Scope.Entry) (x : Var Δ e),
        (as.toSubst x).SameHeads R (Nesting.ofArgs νs x) (as'.toSubst x)
  | _, [], _, _, _, _, x => by cases x <;> trivial
  | _, _ :: _, .nil, _, _, _, x => nomatch x
  | _, _ :: _, .snoc _ _, .snoc _ _, h, _, x =>
    match x with
    | .zero => h.1
    | .succ y => InstanceArgs.SameHeads.toSubst h.2 _ y

theorem Term.SameHeads.ofArgs {Γ Γ' Δ : Scope} {νs : List (Nest β)}
    {D : Name} {qs : List Quality} {ls : List (Level k)} {ls' : List (Level k')} {ps : List Grade}
    {as : InstanceArgs k Γ Δ} {as' : InstanceArgs k' Γ' Δ} (hls : R ls ls')
    (h : as.SameHeads R νs as') :
    Term.SameHeads R (Nest.ofArgs νs) (.inst D qs ls ps as) (.inst D qs ls' ps as') := by
  unfold Nest.ofArgs
  split
  · trivial
  · exact ⟨_, _, _, _, _, _, _, _, rfl, rfl, hls, h⟩

mutual

theorem Term.SameHeads.subst :
    {Γ Γ' Ψ Ψ' : Scope} → {ν : Nest β} → {A : Term k Γ} → {A' : Term k' Γ'} →
      A.SameHeads R ν A' → (σ : Subst k Ψ Γ) → (σ' : Subst k' Ψ' Γ') →
        (A.subst σ).SameHeads R ν (A'.subst σ')
  | _, _, _, _, .plain, _, _, _, _, _ | _, _, _, _, .direct _, _, _, _, _, _ => trivial
  | _, _, _, _, .inst νs, _, _, ⟨_, _, _, _, _, _, as, as', e, e', hls, h⟩, σ, σ' => by
    subst e e'
    rw [Term.subst, Term.subst]
    exact ⟨_, _, _, _, _, _, _, _, rfl, rfl, hls,
      InstanceArgs.SameHeads.subst νs as as' h σ σ'⟩

theorem InstanceArgs.SameHeads.subst {Γ Γ' Ψ Ψ' : Scope} :
    {Δ : Scope} → (νs : List (Nest β)) → (as : InstanceArgs k Γ Δ) → (as' : InstanceArgs k' Γ' Δ) →
      as.SameHeads R νs as' → (σ : Subst k Ψ Γ) → (σ' : Subst k' Ψ' Γ') →
        (as.subst σ).SameHeads R νs (as'.subst σ')
  | _, [], .nil, .nil, _, _, _ | _, _ :: _, .nil, .nil, _, _, _
  | _, [], .snoc _ _, .snoc _ _, _, _, _ => trivial
  | _, _ :: νs, .snoc as _, .snoc as' _, h, σ, σ' =>
    ⟨Term.SameHeads.subst h.1 _ _, InstanceArgs.SameHeads.subst νs as as' h.2 σ σ'⟩

end

theorem Term.SameHeads.subst₀ {Γ Γ' Ψ Ψ' : Scope} {ν : Nest β}
    {A : Term k Γ} {A' : Term k' Γ'} (h : A.SameHeads R ν A') (σ : Subst₀ k Ψ Γ)
    (σ' : Subst₀ k' Ψ' Γ') : (A.subst₀ σ).SameHeads R ν (A'.subst₀ σ') := by
  rw [Term.subst₀_eq_subst, Term.subst₀_eq_subst]
  exact h.subst _ _

theorem Term.SameHeads.rename {Γ Γ' Ψ Ψ' : Scope} {ν : Nest β}
    {A : Term k Γ} {A' : Term k' Γ'} (h : A.SameHeads R ν A') (α : Ren Ψ Γ) (α' : Ren Ψ' Γ') :
    (A.rename α).SameHeads R ν (A'.rename α') := by
  rw [Term.rename_eq_subst, Term.rename_eq_subst]
  exact h.subst _ _

theorem Term.SameHeads.subst_left {Γ Γ' Ψ : Scope} {ν : Nest β}
    {A : Term k Γ} {A' : Term k' Γ'} (h : A.SameHeads R ν A') (θ : Subst k Ψ Γ) :
    (A.subst θ).SameHeads R ν A' := by
  have h' := h.subst θ fun x => Var.eta x
  rwa [Term.subst_id_of (fun _ => rfl) A'] at h'

theorem Term.SameHeads.subst_right {Γ Γ' Ψ : Scope} {ν : Nest β}
    {A : Term k Γ} {A' : Term k' Γ'} (h : A.SameHeads R ν A') (θ : Subst k' Ψ Γ') :
    A.SameHeads R ν (A'.subst θ) := by
  have h' := h.subst (fun x => Var.eta x) θ
  rwa [Term.subst_id_of (fun _ => rfl) A] at h'

theorem Term.SameHeads.rename_right {Γ Γ' Ψ : Scope} {ν : Nest β}
    {A : Term k Γ} {A' : Term k' Γ'} (h : A.SameHeads R ν A') (α : Ren Ψ Γ') :
    A.SameHeads R ν (A'.rename α) := by
  rw [Term.rename_eq_subst]
  exact h.subst_right _

/-! ### Levels -/

mutual

theorem Term.SameHeads.levelEquiv
    (hR : ∀ {ls ls₁ ls'}, R ls ls' → Level.ListEquiv ls ls₁ → R ls₁ ls') :
    {Γ Γ' : Scope} → {ν : Nest β} → {A A₁ : Term k Γ} → {C : Term k' Γ'} →
      A.SameHeads R ν C → Term.LevelEquiv A A₁ → A₁.SameHeads R ν C
  | _, _, .plain, _, _, _, _, _ | _, _, .direct _, _, _, _, _, _ => trivial
  | _, _, .inst νs, _, _, _, ⟨_, _, _, _, _, _, as, as', e, e', hls, h⟩, hA => by
    subst e
    cases hA with
    | inst _ _ _ hls₁ has =>
      exact ⟨_, _, _, _, _, _, _, _, rfl, e', hR hls hls₁,
        InstanceArgs.SameHeads.levelEquiv hR νs as as' h has⟩

theorem InstanceArgs.SameHeads.levelEquiv
    (hR : ∀ {ls ls₁ ls'}, R ls ls' → Level.ListEquiv ls ls₁ → R ls₁ ls') {Γ Γ' : Scope} :
    {Δ : Scope} → (νs : List (Nest β)) → (as : InstanceArgs k Γ Δ) → {as₁ : InstanceArgs k Γ Δ} →
      (cs : InstanceArgs k' Γ' Δ) → as.SameHeads R νs cs → InstanceArgs.LevelEquiv as as₁ →
        as₁.SameHeads R νs cs
  | _, _, .nil, _, .nil, h, .nil => h
  | _, [], .snoc _ _, _, .snoc _ _, _, .snoc _ _ => trivial
  | _, _ :: νs, .snoc as _, _, .snoc cs _, h, .snoc has hA =>
    ⟨h.1.levelEquiv hR hA, InstanceArgs.SameHeads.levelEquiv hR νs as cs h.2 has⟩

end

mutual

theorem Term.SameHeads.symm {R' : List (Level k') → List (Level k) → Prop}
    (hR : ∀ {l l'}, R l l' → R' l' l)
    {Γ Γ' : Scope} : {ν : Nest β} → {A : Term k Γ} → {A' : Term k' Γ'} →
      A.SameHeads R ν A' → A'.SameHeads R' ν A
  | .plain, _, _, _ | .direct _, _, _, _ => trivial
  | .inst _, _, _, ⟨_, _, _, _, _, _, _, _, e, e', hls, h⟩ =>
    ⟨_, _, _, _, _, _, _, _, e', e, hR hls, InstanceArgs.SameHeads.symm hR _ _ _ h⟩

theorem InstanceArgs.SameHeads.symm {R' : List (Level k') → List (Level k) → Prop}
    (hR : ∀ {l l'}, R l l' → R' l' l)
    {Γ Γ' : Scope} : {Δ : Scope} → (νs : List (Nest β)) → (as : InstanceArgs k Γ Δ) →
      (as' : InstanceArgs k' Γ' Δ) → as.SameHeads R νs as' → as'.SameHeads R' νs as
  | _, νs, .nil, .nil, _ => by cases νs <;> trivial
  | _, [], .snoc _ _, .snoc _ _, _ => trivial
  | _, _ :: _, .snoc _ _, .snoc _ _, h => ⟨h.1.symm hR, InstanceArgs.SameHeads.symm hR _ _ _ h.2⟩

end

/-- Two types of the same declared types at equal levels stay so when each changes up to the values
of its levels. -/
theorem Term.SameHeads.atLevels {ν : Nest β} {A A₁ B B₁ : Term 0 []}
    (h : A.SameHeads Level.ListEquiv ν B) (hA : Term.LevelEquiv A A₁) (hB : Term.LevelEquiv B B₁) :
    A₁.SameHeads Level.ListEquiv ν B₁ :=
  have hR : ∀ {l l₁ l' : List (Level 0)}, Level.ListEquiv l l' → Level.ListEquiv l l₁ →
    Level.ListEquiv l₁ l' := fun h h' => h'.symm.trans h
  have hs : ∀ {l l' : List (Level 0)}, Level.ListEquiv l l' → Level.ListEquiv l' l :=
    fun h => h.symm
  have h₁ : B.SameHeads Level.ListEquiv ν A₁ :=
    Term.SameHeads.symm (R := Level.ListEquiv) (R' := Level.ListEquiv) hs
      (Term.SameHeads.levelEquiv (R := Level.ListEquiv) hR h hA)
  have h₂ : B₁.SameHeads Level.ListEquiv ν A₁ :=
    Term.SameHeads.levelEquiv (R := Level.ListEquiv) hR h₁ hB
  Term.SameHeads.symm (R := Level.ListEquiv) (R' := Level.ListEquiv) hs h₂

/-! ### Arguments of an Instance -/

theorem InstanceArgs.SameHeads.of_nil {Γ Γ' : Scope} : {Δ : Scope} →
      (as : InstanceArgs k Γ Δ) → (as' : InstanceArgs k' Γ' Δ) →
        as.SameHeads R ([] : List (Nest β)) as'
  | _, .nil, .nil | _, .snoc _ _, .snoc _ _ => trivial

theorem InstanceArgs.SameHeads.of_snoc {Γ Γ' Δ : Scope} {e : Scope.Entry} :
    {νs : List (Nest β)} → {as : InstanceArgs k Γ Δ} → {as' : InstanceArgs k' Γ' Δ} →
      {A : Term k (Γ.extend e.params.length)} → {A' : Term k' (Γ'.extend e.params.length)} →
      (InstanceArgs.snoc as A).SameHeads R νs (.snoc as' A') →
        A.SameHeads R (νs.headD .plain) A' ∧ as.SameHeads R νs.tail as'
  | [], _, _, _, _, _ => ⟨trivial, .of_nil _ _⟩
  | _ :: _, _, _, _, _, h => h

theorem InstanceArgs.SameHeads.uniform {Γ Γ' : Scope} : {Δ : Scope} → (n : Nat) →
      {νs : List (Nest β)} → {as : InstanceArgs k Γ (Δ.extend n)} →
      {as' : InstanceArgs k' Γ' (Δ.extend n)} → as.SameHeads R νs as' →
        (as.uniform n).SameHeads R (νs.drop n) (as'.uniform n)
  | _, 0, _, _, _, h => h
  | Δ, n + 1, νs, as, as', h => by
    have ih := InstanceArgs.SameHeads.uniform (Δ := .var :: Δ) n h
    dsimp only [InstanceArgs.uniform] at ih ⊢
    rw [InstanceArgs.split, InstanceArgs.split]
    generalize InstanceArgs.split (Δ := .var :: Δ) n as = p at ih ⊢
    generalize InstanceArgs.split (Δ := .var :: Δ) n as' = p' at ih ⊢
    obtain ⟨as₁, bs⟩ := p
    obtain ⟨as₁', bs'⟩ := p'
    rw [← List.tail_drop]
    cases as₁ with
    | snoc =>
      cases as₁' with
      | snoc => exact ih.of_snoc.2

/-- Arguments that vary have the same declared types as any others at nestings without position. -/
theorem InstanceArgs.SameHeads.withVarying {Γ : Scope}
    {R : List (Level 0) → List (Level 0) → Prop} : {Δ : Scope} → (n : Nat) →
      (νs : List (Nest β)) → {as as' : InstanceArgs 0 Γ Δ} → as.SameHeads R (νs.drop n) as' →
      (∀ μ ∈ νs.take n, μ = .plain) → (bs bs' : Args 0 Γ (List.replicate n ⟨.zero, .zero⟩)) →
        (as.withVarying bs).SameHeads R νs (as'.withVarying bs')
  | _, 0, _, _, _, h, _, .nil, .nil => h
  | Δ, n + 1, νs, as, as', h, hv, .cons b bs, .cons b' bs' => by
    refine InstanceArgs.SameHeads.withVarying (Δ := .var :: Δ) n νs
      (as := .snoc (e := .var) as _) (as' := .snoc (e := .var) as' _) ?_
      (fun μ hμ => by
        obtain ⟨i, hi⟩ := List.getElem?_of_mem hμ
        rw [List.getElem?_take] at hi
        split at hi
        · next h => exact hv μ (List.mem_of_getElem? (i := i)
            ((List.getElem?_take_of_lt (Nat.lt_succ_of_lt h)).trans hi))
        · cases hi) bs bs'
    have e : νs.drop (n + 1) = (νs.drop n).tail := by rw [List.tail_drop]
    rw [e] at h
    have hh : ∀ μ, (νs.drop n)[0]? = some μ → μ = .plain := fun μ hμ => by
      rw [List.getElem?_drop] at hμ
      exact hv μ (List.mem_of_getElem? (i := n)
        ((List.getElem?_take_of_lt (Nat.lt_succ_self n)).trans hμ))
    generalize νs.drop n = μs at h hh ⊢
    cases μs with
    | nil => exact trivial
    | cons μ μs => exact ⟨hh μ rfl ▸ trivial, h⟩

/-! ### Types Under a Substitution -/

theorem Subst.liftN_sameHeads :
    {Γ Γ' Δ : Scope} → (n : Nat) → (θ : Subst k Γ Δ) → (θ' : Subst k' Γ' Δ) → {ν : Nesting β Δ} →
      (∀ (e : Scope.Entry) (x : Var Δ e), (θ x).SameHeads R (ν x) (θ' x)) →
      ∀ (e : Scope.Entry) (x : Var (Δ.extend n) e),
        (Subst.liftN n θ x).SameHeads R (Nesting.liftN n @ν x) (Subst.liftN n θ' x)
  | _, _, _, 0, _, _, _, h => h
  | Γ, Γ', Δ, n + 1, θ, θ', _, h =>
    Subst.liftN_sameHeads (Γ := .var :: Γ) (Γ' := .var :: Γ') (Δ := .var :: Δ) n (Subst.lift θ)
      (Subst.lift θ') fun _ x =>
      match x with
      | .zero => trivial
      | .succ x => (h _ x).rename _ _

mutual

/-- A type at two substitutions, and at levels that give any levels related ones, has the same
declared types down to the positions of its nesting when each variable has them down to those of its
own. -/
theorem Term.sameHeads_subst {l : Nat} (mark : Name → Option β)
    (L : Fin l → Level k) (L' : Fin l → Level k')
    (hL : ∀ ls : List (Level l), R (ls.map (Level.subst L)) (ls.map (Level.subst L'))) :
    {Γ Γ' Δ : Scope} → (θ : Subst k Γ Δ) → (θ' : Subst k' Γ' Δ) → {ν : Nesting β Δ} →
      (∀ (e : Scope.Entry) (x : Var Δ e), (θ x).SameHeads R (ν x) (θ' x)) → (A : Term l Δ) →
        ((A.substLevels L).subst θ).SameHeads R (A.nest mark @ν) ((A.substLevels L').subst θ')
  | _, _, _, θ, θ', _, h, .var x ts => by
    rw [Term.substLevels, Term.substLevels, Term.subst, Term.subst, Term.instantiate_eq_subst₀,
      Term.instantiate_eq_subst₀]
    exact (h _ x).subst₀ _ _
  | _, _, _, θ, θ', _, h, .inst D _ _ _ as => by
    rw [Term.substLevels, Term.substLevels, Term.subst, Term.subst]
    unfold Term.nest
    cases mark D with
    | some _ => trivial
    | none => exact .ofArgs (hL _) (InstanceArgs.sameHeads_subst mark L L' hL θ θ' h as)
  | _, _, _, _, _, _, _, .sort _ | _, _, _, _, _, _, _, .const .. | _, _, _, _, _, _, _, .ctor ..
  | _, _, _, _, _, _, _, .recursor .. | _, _, _, _, _, _, _, .obs ..
  | _, _, _, _, _, _, _, .corec .. | _, _, _, _, _, _, _, .equality ..
  | _, _, _, _, _, _, _, .refl .. | _, _, _, _, _, _, _, .transp ..
  | _, _, _, _, _, _, _, .propExt .. | _, _, _, _, _, _, _, .proj ..
  | _, _, _, _, _, _, _, .coind .. => trivial

/-- Arguments at two substitutions, and at levels that give any levels related ones, have the same
declared types down to the positions of their nestings when each variable has them down to those of
its own. -/
theorem InstanceArgs.sameHeads_subst {l : Nat} (mark : Name → Option β)
    (L : Fin l → Level k) (L' : Fin l → Level k')
    (hL : ∀ ls : List (Level l), R (ls.map (Level.subst L)) (ls.map (Level.subst L'))) :
    {Γ Γ' Δ Ξ : Scope} → (θ : Subst k Γ Δ) → (θ' : Subst k' Γ' Δ) → {ν : Nesting β Δ} →
      (∀ (e : Scope.Entry) (x : Var Δ e), (θ x).SameHeads R (ν x) (θ' x)) →
        (as : InstanceArgs l Δ Ξ) → ((as.substLevels L).subst θ).SameHeads R (as.nest mark @ν)
          ((as.substLevels L').subst θ')
  | _, _, _, _, _, _, _, _, .nil => trivial
  | _, _, _, _, θ, θ', _, h, .snoc as B =>
    ⟨Term.sameHeads_subst mark L L' hL _ _ (Subst.liftN_sameHeads _ θ θ' h) B,
      InstanceArgs.sameHeads_subst mark L L' hL θ θ' h as⟩

end

theorem Destructors.Pos.sameHeads_obsSubst {l : Nat} {Γ Γ' : Scope} {d : Name}
    {p q ς : Grade} {ps' : List Parameter}
    {f : Name → (ps' : List Parameter) → Term k (Γ.extend ps'.length)}
    {f' : Name → (ps' : List Parameter) → Term k' (Γ'.extend ps'.length)} :
    {Δ : Scope} → {ns : List Name} → {ds : Destructors l Δ ns} → {Ξ : Scope} →
      {Θ : Telescope l Ξ ps'} → {B : Term l (Ξ.extend ps'.length)} →
      {ψ : ResultOwnership Grade ps'.length} → (hpos : ds.Pos d p q ς Ξ Θ B ψ) →
      {θ : Subst k Γ Δ} → {θ' : Subst k' Γ' Δ} → {ν : Nesting β Δ} →
      (∀ (e : Scope.Entry) (x : Var Δ e), (θ x).SameHeads R (ν x) (θ' x)) →
      ∀ (e : Scope.Entry) (x : Var Ξ e),
        (hpos.obsSubst f θ x).SameHeads R (hpos.nesting @ν x) (hpos.obsSubst f' θ' x)
  | _, _, _, _, _, _, _, .here, _, _, _, h => h
  | _, _, _, _, _, _, _, .there hpos, _, _, _, h => hpos.sameHeads_obsSubst fun _ x =>
    match x with
    | .zero => trivial
    | .succ x => h _ x

end Sic.Core
