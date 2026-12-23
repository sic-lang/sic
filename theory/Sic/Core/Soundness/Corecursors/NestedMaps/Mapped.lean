module

public import Sic.Core.Soundness.Corecursors.NestedMaps
import Sic.Core.Meaning.Levels
import Sic.Core.Meaning.Levels.Results
import Sic.Core.Positivity.Substitution
import Sic.Core.Resumption.Positions
import Sic.Core.Soundness.Substitution
import Sic.Core.Substitution.Nesting
import Sic.Core.Syntax.Signature

/-!
# Mapped Types

This module states what the resumption of a term along the nesting of its type gives of the
declared types that this type holds above its positions: their maps exist, so that their
destructors and their fields are strictly positive in the parameters with a position, which are
uniform, and have the nestings that the positions of the arguments give.
It reads these facts at any type with the same declared types down to the positions, `Term.Mapped`,
as the coinduction on the observations of a map needs, whose types change at each observation.

ADE have no declared types, and no nesting.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

/-! ## Same Declared Types -/

mutual

/-- `A` and `A'`, of any two scopes, are instances of the same declared types at the same qualities
and grades down to the positions of the nesting `ν`. -/
def Term.SameHeads {β : Type} {k k' : Nat} {Γ Γ' : Scope} : Nest β → Term k Γ → Term k' Γ' → Prop
  | .inst νs, A, A' => ∃ (Δ : Scope) (D : Name) (qs : List Quality) (ls : List (Level k))
      (ls' : List (Level k')) (ps : List Grade) (as : InstanceArgs k Γ Δ)
      (as' : InstanceArgs k' Γ' Δ), A = .inst D qs ls ps as ∧ A' = .inst D qs ls' ps as' ∧
        InstanceArgs.SameHeads νs as as'
  | _, _, _ => True

/-- The arguments `ā` and `ā'` are instances of the same declared types, `Term.SameHeads`, down to
the positions of their nestings `λ̄`, the last one first. -/
def InstanceArgs.SameHeads {β : Type} {k k' : Nat} {Γ Γ' Δ : Scope} :
    List (Nest β) → InstanceArgs k Γ Δ → InstanceArgs k' Γ' Δ → Prop
  | ν :: νs, .snoc as A, .snoc as' A' => Term.SameHeads ν A A' ∧ InstanceArgs.SameHeads νs as as'
  | _, _, _ => True

end

mutual

/-- A type that is an instance at the positions of a nesting has its own declared types. -/
theorem Term.SameHeads.refl {k : Nat} {Γ : Scope} : (ν : Nest Position) → {A : Term k Γ} →
    A.InstancesAt ν.source → A.SameHeads ν A
  | .plain, _, _ | .direct _, _, _ => trivial
  | .inst νs, A, h => by
    cases A with
    | inst _ _ _ _ as =>
      exact ⟨_, _, _, _, _, _, as, as, rfl, rfl, InstanceArgs.SameHeads.refl νs as h⟩
    | _ => exact False.elim h

theorem InstanceArgs.SameHeads.refl {k : Nat} {Γ : Scope} : {Δ : Scope} →
    (νs : List (Nest Position)) → (as : InstanceArgs k Γ Δ) → as.InstancesAt (Nest.sources νs) →
      as.SameHeads νs as
  | _, [], .nil, _ | _, _ :: _, .nil, _ | _, [], .snoc _ _, _ => trivial
  | _, ν :: νs, .snoc as _, h =>
    ⟨Term.SameHeads.refl ν h.1, InstanceArgs.SameHeads.refl νs as h.2⟩

end

theorem InstanceArgs.SameHeads.toSubst {β : Type} {k k' : Nat} {Γ Γ' : Scope} :
    {Δ : Scope} → {νs : List (Nest β)} → {as : InstanceArgs k Γ Δ} → {as' : InstanceArgs k' Γ' Δ} →
      as.SameHeads νs as' → ∀ (e : Scope.Entry) (x : Var Δ e),
        (as.toSubst x).SameHeads (Nesting.ofArgs νs x) (as'.toSubst x)
  | _, [], _, _, _, _, x => by cases x <;> trivial
  | _, _ :: _, .nil, _, _, _, x => nomatch x
  | _, _ :: _, .snoc _ _, .snoc _ _, h, _, x =>
    match x with
    | .zero => h.1
    | .succ y => InstanceArgs.SameHeads.toSubst h.2 _ y

theorem Term.SameHeads.ofArgs {β : Type} {k k' : Nat} {Γ Γ' Δ : Scope} {νs : List (Nest β)}
    {D : Name} {qs : List Quality} {ls : List (Level k)} {ls' : List (Level k')} {ps : List Grade}
    {as : InstanceArgs k Γ Δ} {as' : InstanceArgs k' Γ' Δ} (h : as.SameHeads νs as') :
    Term.SameHeads (Nest.ofArgs νs) (.inst D qs ls ps as) (.inst D qs ls' ps as') := by
  unfold Nest.ofArgs
  split
  · trivial
  · exact ⟨_, _, _, _, _, _, _, _, rfl, rfl, h⟩

mutual

theorem Term.SameHeads.subst {β : Type} {k k' : Nat} :
    {Γ Γ' Ψ Ψ' : Scope} → {ν : Nest β} → {A : Term k Γ} → {A' : Term k' Γ'} →
      A.SameHeads ν A' → (σ : Subst k Ψ Γ) → (σ' : Subst k' Ψ' Γ') →
        (A.subst σ).SameHeads ν (A'.subst σ')
  | _, _, _, _, .plain, _, _, _, _, _ | _, _, _, _, .direct _, _, _, _, _, _ => trivial
  | _, _, _, _, .inst νs, _, _, ⟨_, _, _, _, _, _, as, as', e, e', h⟩, σ, σ' => by
    subst e e'
    rw [Term.subst, Term.subst]
    exact ⟨_, _, _, _, _, _, _, _, rfl, rfl, InstanceArgs.SameHeads.subst νs as as' h σ σ'⟩

theorem InstanceArgs.SameHeads.subst {β : Type} {k k' : Nat} {Γ Γ' Ψ Ψ' : Scope} :
    {Δ : Scope} → (νs : List (Nest β)) → (as : InstanceArgs k Γ Δ) → (as' : InstanceArgs k' Γ' Δ) →
      as.SameHeads νs as' → (σ : Subst k Ψ Γ) → (σ' : Subst k' Ψ' Γ') →
        (as.subst σ).SameHeads νs (as'.subst σ')
  | _, [], .nil, .nil, _, _, _ | _, _ :: _, .nil, .nil, _, _, _
  | _, [], .snoc _ _, .snoc _ _, _, _, _ => trivial
  | _, _ :: νs, .snoc as _, .snoc as' _, h, σ, σ' =>
    ⟨Term.SameHeads.subst h.1 _ _, InstanceArgs.SameHeads.subst νs as as' h.2 σ σ'⟩

end

theorem Term.SameHeads.subst₀ {β : Type} {k k' : Nat} {Γ Γ' Ψ Ψ' : Scope} {ν : Nest β}
    {A : Term k Γ} {A' : Term k' Γ'} (h : A.SameHeads ν A') (σ : Subst₀ k Ψ Γ)
    (σ' : Subst₀ k' Ψ' Γ') : (A.subst₀ σ).SameHeads ν (A'.subst₀ σ') := by
  rw [Term.subst₀_eq_subst, Term.subst₀_eq_subst]
  exact h.subst _ _

theorem Term.SameHeads.rename {β : Type} {k k' : Nat} {Γ Γ' Ψ Ψ' : Scope} {ν : Nest β}
    {A : Term k Γ} {A' : Term k' Γ'} (h : A.SameHeads ν A') (α : Ren Ψ Γ) (α' : Ren Ψ' Γ') :
    (A.rename α).SameHeads ν (A'.rename α') := by
  rw [Term.rename_eq_subst, Term.rename_eq_subst]
  exact h.subst _ _

theorem Term.SameHeads.subst_left {β : Type} {k k' : Nat} {Γ Γ' Ψ : Scope} {ν : Nest β}
    {A : Term k Γ} {A' : Term k' Γ'} (h : A.SameHeads ν A') (θ : Subst k Ψ Γ) :
    (A.subst θ).SameHeads ν A' := by
  have h' := h.subst θ fun x => Var.eta x
  rwa [Term.subst_id_of (fun _ => rfl) A'] at h'

theorem Term.SameHeads.subst_right {β : Type} {k k' : Nat} {Γ Γ' Ψ : Scope} {ν : Nest β}
    {A : Term k Γ} {A' : Term k' Γ'} (h : A.SameHeads ν A') (θ : Subst k' Ψ Γ') :
    A.SameHeads ν (A'.subst θ) := by
  have h' := h.subst (fun x => Var.eta x) θ
  rwa [Term.subst_id_of (fun _ => rfl) A] at h'

theorem Term.SameHeads.rename_right {β : Type} {k k' : Nat} {Γ Γ' Ψ : Scope} {ν : Nest β}
    {A : Term k Γ} {A' : Term k' Γ'} (h : A.SameHeads ν A') (α : Ren Ψ Γ') :
    A.SameHeads ν (A'.rename α) := by
  rw [Term.rename_eq_subst]
  exact h.subst_right _

/-! ### Levels -/

mutual

theorem Term.SameHeads.levelEquiv {β : Type} {k k' : Nat} :
    {Γ Γ' : Scope} → {ν : Nest β} → {A A₁ : Term k Γ} → {C : Term k' Γ'} →
      A.SameHeads ν C → Term.LevelEquiv A A₁ → A₁.SameHeads ν C
  | _, _, .plain, _, _, _, _, _ | _, _, .direct _, _, _, _, _, _ => trivial
  | _, _, .inst νs, _, _, _, ⟨_, _, _, _, _, _, as, as', e, e', h⟩, hA => by
    subst e
    obtain ⟨_, _, rfl, _, has⟩ := hA.inst_inv_left
    exact ⟨_, _, _, _, _, _, _, _, rfl, e', InstanceArgs.SameHeads.levelEquiv νs as as' h has⟩

theorem InstanceArgs.SameHeads.levelEquiv {β : Type} {k k' : Nat} {Γ Γ' : Scope} :
    {Δ : Scope} → (νs : List (Nest β)) → (as : InstanceArgs k Γ Δ) → {as₁ : InstanceArgs k Γ Δ} →
      (cs : InstanceArgs k' Γ' Δ) → as.SameHeads νs cs → InstanceArgs.LevelEquiv as as₁ →
        as₁.SameHeads νs cs
  | _, _, .nil, _, .nil, h, .nil => h
  | _, [], .snoc _ _, _, .snoc _ _, _, .snoc _ _ => trivial
  | _, _ :: νs, .snoc as _, _, .snoc cs _, h, .snoc has hA =>
    ⟨h.1.levelEquiv hA, InstanceArgs.SameHeads.levelEquiv νs as cs h.2 has⟩

end

/-! ### Types Under a Substitution -/

theorem Subst.liftN_sameHeads {β : Type} {k k' : Nat} :
    {Γ Γ' Δ : Scope} → (n : Nat) → (θ : Subst k Γ Δ) → (θ' : Subst k' Γ' Δ) → {ν : Nesting β Δ} →
      (∀ (e : Scope.Entry) (x : Var Δ e), (θ x).SameHeads (ν x) (θ' x)) →
      ∀ (e : Scope.Entry) (x : Var (Δ.extend n) e),
        (Subst.liftN n θ x).SameHeads (Nesting.liftN n @ν x) (Subst.liftN n θ' x)
  | _, _, _, 0, _, _, _, h => h
  | Γ, Γ', Δ, n + 1, θ, θ', _, h =>
    Subst.liftN_sameHeads (Γ := .var :: Γ) (Γ' := .var :: Γ') (Δ := .var :: Δ) n (Subst.lift θ)
      (Subst.lift θ') fun _ x =>
      match x with
      | .zero => trivial
      | .succ x => (h _ x).rename _ _

mutual

/-- A type at two substitutions, and at any two levels, has the same declared types down to the
positions of its nesting when each variable has them down to those of its own. -/
theorem Term.sameHeads_subst {β : Type} {k k' l : Nat} (mark : Name → Option β)
    (L : Fin l → Level k) (L' : Fin l → Level k') :
    {Γ Γ' Δ : Scope} → (θ : Subst k Γ Δ) → (θ' : Subst k' Γ' Δ) → {ν : Nesting β Δ} →
      (∀ (e : Scope.Entry) (x : Var Δ e), (θ x).SameHeads (ν x) (θ' x)) → (A : Term l Δ) →
        ((A.substLevels L).subst θ).SameHeads (A.nest mark @ν) ((A.substLevels L').subst θ')
  | _, _, _, θ, θ', _, h, .var x ts => by
    rw [Term.substLevels, Term.substLevels, Term.subst, Term.subst, Term.instantiate_eq_subst₀,
      Term.instantiate_eq_subst₀]
    exact (h _ x).subst₀ _ _
  | _, _, _, θ, θ', _, h, .inst D _ _ _ as => by
    rw [Term.substLevels, Term.substLevels, Term.subst, Term.subst]
    unfold Term.nest
    cases mark D with
    | some _ => trivial
    | none => exact .ofArgs (InstanceArgs.sameHeads_subst mark L L' θ θ' h as)
  | _, _, _, _, _, _, _, .sort _ | _, _, _, _, _, _, _, .const .. | _, _, _, _, _, _, _, .ctor ..
  | _, _, _, _, _, _, _, .recursor .. | _, _, _, _, _, _, _, .obs ..
  | _, _, _, _, _, _, _, .corec .. | _, _, _, _, _, _, _, .equality ..
  | _, _, _, _, _, _, _, .refl .. | _, _, _, _, _, _, _, .transp ..
  | _, _, _, _, _, _, _, .propExt .. | _, _, _, _, _, _, _, .coind .. => trivial

/-- Arguments at two substitutions, and at any two levels, have the same declared types down to the
positions of their nestings when each variable has them down to those of its own. -/
theorem InstanceArgs.sameHeads_subst {β : Type} {k k' l : Nat} (mark : Name → Option β)
    (L : Fin l → Level k) (L' : Fin l → Level k') :
    {Γ Γ' Δ Ξ : Scope} → (θ : Subst k Γ Δ) → (θ' : Subst k' Γ' Δ) → {ν : Nesting β Δ} →
      (∀ (e : Scope.Entry) (x : Var Δ e), (θ x).SameHeads (ν x) (θ' x)) →
        (as : InstanceArgs l Δ Ξ) → ((as.substLevels L).subst θ).SameHeads (as.nest mark @ν)
          ((as.substLevels L').subst θ')
  | _, _, _, _, _, _, _, _, .nil => trivial
  | _, _, _, _, θ, θ', _, h, .snoc as B =>
    ⟨Term.sameHeads_subst mark L L' _ _ (Subst.liftN_sameHeads _ θ θ' h) B,
      InstanceArgs.sameHeads_subst mark L L' θ θ' h as⟩

end

theorem Destructors.Pos.sameHeads_obsSubst {β : Type} {l k k' : Nat} {Γ Γ' : Scope} {d : Name}
    {p q ς : Grade} {ps' : List Parameter}
    {f : Name → (ps' : List Parameter) → Term k (Γ.extend ps'.length)}
    {f' : Name → (ps' : List Parameter) → Term k' (Γ'.extend ps'.length)} :
    {Δ : Scope} → {ns : List Name} → {ds : Destructors l Δ ns} → {Ξ : Scope} →
      {Θ : Telescope l Ξ ps'} → {B : Term l (Ξ.extend ps'.length)} →
      {ψ : ResultOwnership Grade ps'.length} → (hpos : ds.Pos d p q ς Ξ Θ B ψ) →
      {θ : Subst k Γ Δ} → {θ' : Subst k' Γ' Δ} → {ν : Nesting β Δ} →
      (∀ (e : Scope.Entry) (x : Var Δ e), (θ x).SameHeads (ν x) (θ' x)) →
      ∀ (e : Scope.Entry) (x : Var Ξ e),
        (hpos.obsSubst f θ x).SameHeads (hpos.nesting @ν x) (hpos.obsSubst f' θ' x)
  | _, _, _, _, _, _, _, .here, _, _, _, h => h
  | _, _, _, _, _, _, _, .there hpos, _, _, _, h => hpos.sameHeads_obsSubst fun _ x =>
    match x with
    | .zero => trivial
    | .succ x => h _ x

/-! ## Mapped Types -/

/-- The position of a new state of the map at an instance of the block `decl` whose arguments have
the nestings `λ̄`, or none when they have no position. -/
def Nest.nextOf (decl : TypeDeclaration) (νs : List (Nest Position)) : Nest Position :=
  if νs.all Nest.isPlain then .plain else .direct (.next decl νs)

theorem Nest.nextOf_eq_plain {decl : TypeDeclaration} {νs : List (Nest Position)}
    (h : νs.all Nest.isPlain = true) : Nest.nextOf decl νs = .plain := by
  unfold Nest.nextOf
  rw [h]
  rfl

theorem Nest.source_nextOf (decl : TypeDeclaration) (νs : List (Nest Position)) :
    (Nest.nextOf decl νs).source = Nest.ofArgs (Nest.sources νs) := by
  rw [← Nest.source_ofArgs]
  unfold Nest.nextOf Nest.ofArgs
  split <;> rfl

theorem Nest.source_innerNext {β : Type} (g : β → Nest Position) (decl : TypeDeclaration)
    (νs : List (Nest β)) :
    (fun b => (Sum.elim g (fun _ : Name => Nest.nextOf decl (Nest.bindList g νs)) b).source) =
      innerBase (fun b => (g b).source) νs :=
  funext fun
    | .inl _ => rfl
    | .inr _ => (Nest.source_nextOf _ _).trans (congrArg Nest.ofArgs (Nest.sources_bindList g νs))

/-- The type `A` has the same declared types, down to the positions of the nesting `μ`, as a type of
which some corecursor resumes a term along `μ`, `Term.Resumed`. -/
def Term.Mapped (sig : Signature) (μ : Nest Position) (A : Term 0 []) : Prop :=
  ∃ (names : List Name) (r : Grade) (qs : List Quality) (k : Nat) (ls : List (Level k))
    (ps : List Grade) (κ : Universe k) (χ : Grade) (Γ : Scope) (Ss : States k Γ)
    (gs : DestructorBranches k Γ) (C t w : Term k Γ),
    A.SameHeads μ C ∧ Term.Resumed sig names r qs ls ps κ χ Ss gs μ C t w

/-- A closed type at which a corecursor resumes a term is mapped. -/
theorem Term.Resumed.mapped {sig : Signature} {names : List Name} {r : Grade} {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} {κ : Universe 0} {χ : Grade} {Ss : States 0 []}
    {gs : DestructorBranches 0 []} {ν : Nest Position} {A t w : Term 0 []}
    (h : Term.Resumed sig names r qs ls ps κ χ Ss gs ν A t w) : A.Mapped sig ν :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, .refl ν h.instancesAt, h⟩

theorem Term.Mapped.plain {sig : Signature} (A : Term 0 []) : A.Mapped sig .plain :=
  ⟨[], .one, [], 0, [], [], ⟨.type, .zero⟩, .one, [], .nil, .nil, A, A, A, trivial, .plain⟩

/-- Any type is one at the position of a new state of a map that has an instance. -/
theorem Term.Mapped.next {sig : Signature} {decl : TypeDeclaration} {k : Nat}
    {qs : List Quality} {ls : List (Level k)} {ps : List Grade} (hI : decl.AsMany qs ls ps)
    {Γ : Scope} {as : InstanceArgs k Γ decl.scope} {νs : List (Nest Position)}
    (has : as.InstancesAt (Nest.sources νs)) (D : Name) (A : Term 0 []) :
    A.Mapped sig (.direct (.next decl νs)) :=
  ⟨[], .one, [], k, [], [], ⟨.type, .zero⟩, .one, _, .nil, .nil, (.inst D qs ls ps as),
    (.inst D qs ls ps as), _, trivial,
    .next hI has⟩

variable {sig : Signature}

/-- What the map of a codata type gives at an instance with positions: the parameters with a
position are uniform, and the destructors of the types of the block that the type reaches are
strictly positive in them; any type is mapped at the position of a new state; and each of these
destructors has the nesting of the result that the map resumes, and a mapped result at any arguments
equal up to their levels to those of the instance at the parameters with a position. -/
theorem Term.Mapped.codata (hd : sig.Distinct) {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} (h : sig.HasCodataType D decl T)
    {qs : List Quality} {ls : List (Level 0)} {ps : List Grade} (hI : decl.AsMany qs ls ps)
    {as : InstanceArgs 0 [] decl.scope} {νs : List (Nest Position)}
    (hm : (Term.inst D qs ls ps as).Mapped sig (.inst νs)) :
    (∀ (e : Scope.Entry) (x : Var decl.scope e), Nesting.ofArgs (Nest.sources νs) x ≠ .plain →
      x.level < decl.uniformScope.length ∧
        ∀ T' ∈ decl.codataTypes, decl.Reaches hI.inst D T'.name →
          Destructors.Positive (fun _ _ => True) x (T'.body hI.inst)) ∧
    (∀ A : Term 0 [], A.Mapped sig (.direct (.next decl νs))) ∧
    ∀ T' ∈ decl.codataTypes, decl.Reaches hI.inst D T'.name →
    ∀ {d : Name} {p q ς : Grade} {ps' : List Parameter} {Ξ : Scope}
      {Θ : Telescope decl.levels Ξ ps'} {B : Term decl.levels (Ξ.extend ps'.length)}
      {ψ : ResultOwnership Grade ps'.length} (hpos : (T'.body hI.inst).Pos d p q ς Ξ Θ B ψ),
      B.nest (fun _ => none)
        (Nesting.liftN ps'.length (hpos.nesting (Nesting.ofArgs (Nest.sources νs)))) =
          (B.nest (Nest.marks decl.names fun _ => .next decl νs)
            (Nesting.liftN ps'.length (hpos.nesting (Nesting.ofArgs νs)))).source ∧
      ∀ (L : Fin decl.levels → Level 0) (θ : Subst 0 [] decl.scope) (f : Observations)
        (τ : Subst 0 [] (Scope.extend [] ps'.length)),
        (∀ (e : Scope.Entry) (x : Var decl.scope e), Nesting.ofArgs νs x ≠ .plain →
          Term.LevelEquiv (as.toSubst x) (θ x)) →
        ((B.substLevels L).subst (Subst.append (hpos.obsSubst f θ) τ)).Mapped sig
          (B.nest (Nest.marks decl.names fun _ => .next decl νs)
            (Nesting.liftN ps'.length (hpos.nesting (Nesting.ofArgs νs)))) := by
  obtain ⟨names, r, qs₀, k, ls₀, ps₀, κ, χ, Γ, Ss, gs, C, t, w,
    ⟨Δ, D', qs', ls₁, ls', ps', as₁, as', e, rfl, hs⟩, hr⟩ := hm
  injection e with _ hΔ hD hqs hls hps has
  subst hΔ hD hqs hls hps
  cases eq_of_heq has
  generalize hA : Term.inst D qs ls' ps as' = A at hr
  cases hr with
  | data h' =>
    injection hA with _ _ hD
    subst hD
    exact (hd.not_hasDataType_hasCodataType h' h).elim
  | @codata _ _ _ _ _ _ _ _ _ _ _ _ _ gs' h' hI' hin hpo hind hnest _ hgs _ hgt =>
    injection hA with _ _ hD hqs hls hps has
    subst hD hqs hls hps
    obtain ⟨rfl, hT⟩ := hd.hasCodataType_unique h h'
    cases eq_of_heq hT
    cases eq_of_heq has
    refine ⟨hpo, .next hI' hin D, ?_⟩
    intro T' hTm hR d p q ς ps' Ξ Θ B ψ hpos
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hTm
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1
      (TypeDeclaration.mem_codataCases_of hj hpos.mem)
    let c : decl.CodataCase hI'.inst := ⟨i, j, T', d, p, q, ς, _, Ξ, Θ, B, ψ, hi, hpos⟩
    refine ⟨hnest c hR, fun L θ f τ hθ => ?_⟩
    obtain ⟨g, hg⟩ := hgs c
    refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ?_, hgt c g hR hg⟩
    rw [← Term.subst_append]
    refine Term.SameHeads.subst_left (Term.sameHeads_subst _ _ _ _ _
      (Subst.liftN_sameHeads _ _ _ (hpos.sameHeads_obsSubst fun e x => ?_)) B) _
    rcases Decidable.em (Nesting.ofArgs νs x = .plain) with hx | hx
    · rw [hx]
      trivial
    · rw [← InstanceArgs.toSubst_rename, InstanceArgs.toSubst_boundVarying_of_lt _ _ _
        (hpo e x (Nesting.source_ofArgs_ne_plain.2 hx)).1]
      exact (((hs.toSubst e x).levelEquiv (hθ e x hx)).rename_right _).rename_right _

/-! ### Fields -/

/-- The type of each field of the telescope `Θ` is mapped at its nesting, whose positions `g`
replaces, at any terms of the fields before it. -/
def Telescope.Mapped (sig : Signature) {β : Type} (g : β → Nest Position) (m : Name → Option β) :
    {Γ : Scope} → Nesting β Γ → {ps : List Parameter} → Telescope 0 Γ ps → Subst 0 [] Γ → Prop
  | _, _, _, .nil, _ => True
  | _, ν, _, .cons _ _ A Θ, θ => (A.subst θ).Mapped sig ((A.nest m @ν).bind g) ∧
      ∀ b, Telescope.Mapped sig g m (Nesting.lift @ν) Θ (Subst.snoc (e := .var) θ b)

/-- The fields whose terms some corecursor resumes, where `μ` is the nesting of its recursive
fields, are mapped at any substitution that gives each variable the declared types that it has
there, and the nestings of their types are those at the marks of the block, whose positions `g`
replaces and which hold what `μ` holds. -/
theorem Telescope.mapped_of_resumed {k l : Nat} {names names' : List Name} {r : Grade}
    {qs : List Quality} {ls : List (Level k)} {πs : List Grade} {κ : Universe k} {nv : Nat}
    {μ : Nest Position} {Γ : Scope} {Ss : States k Γ} {gs : DestructorBranches k Γ} {β : Type}
    {g : β → Nest Position} {u : Name → β} (hu : ∀ D (A : Term 0 []), A.Mapped sig (g (u D)))
    (hμ : ∀ D, (g (u D)).source = μ.source) (L : Fin l → Level 0) (L' : Fin l → Level k) :
    {Δ : Scope} → {ps : List Parameter} → (Θ : Telescope l Δ ps) → (θ : Subst 0 [] Δ) →
      (θ' : Subst k Γ Δ) → (ts : Args k Γ ps) → {ν : Nesting β Δ} → {ν' : Nesting Position Δ} →
      {Λ : Nesting Name Δ} → (∀ (e : Scope.Entry) (x : Var Δ e), (ν x).bind g = ν' x) →
      (∀ (e : Scope.Entry) (x : Var Δ e), (ν x).bind (fun b => (g b).source) = Λ x) →
      (∀ (e : Scope.Entry) (x : Var Δ e), (θ x).SameHeads (ν' x) (θ' x)) →
      {ys ws : Terms k Γ} →
      Terms.Resumed sig names r qs ls πs κ nv μ Ss gs (Θ.nest names')
        (Θ.nestIn (fun _ => none) @ν') (((Θ.substLevels L').subst θ').typesAt ts) ts.terms ys ws →
      Telescope.Mapped sig g (Nest.marks names' u) @ν (Θ.substLevels L) θ ∧
        ∀ i, Θ.nestInAt (fun _ => none) @Λ i =
          (Θ.nestInAt (Nest.marks names' u) @ν i).bind fun b => (g b).source
  | _, [], .nil, _, _, .nil, _, _, _, _, _, _, _, _, _ => ⟨trivial, fun _ => rfl⟩
  | _, _ :: _, .cons q₀ p₀ B Θ, θ, θ', .cons t ts, ν, ν', Λ, hν, hΛ, hθ, ys, ws, h => by
    have h' : Terms.Resumed sig names r qs ls πs κ nv μ Ss gs (B.blockNest names' :: Θ.nest names')
        (B.nest (fun _ => none) @ν' :: Θ.nestIn (fun _ => none) (Nesting.lift @ν'))
        (.cons ((B.substLevels L').subst θ') (((Θ.substLevels L').subst
          (fun x => (Subst.lift θ' x).subst
            (Subst.liftN _ (Subst₀.toSubst (Subst₀.single t))))).typesAt ts))
        (.cons t ts.terms) ys ws := by
      have e : ((Θ.substLevels L').subst (Subst.lift θ')).subst₀ (Subst₀.single t) =
          (Θ.substLevels L').subst (fun x => (Subst.lift θ' x).subst
            (Subst.liftN _ (Subst₀.toSubst (Subst₀.single t)))) := by
        rw [Telescope.subst₀_eq_subst]
        exact Telescope.subst_subst_of (fun _ => rfl) _
      rw [← e]
      exact h
    have hrec : ∀ {ys ws : Terms k Γ}, Terms.Resumed sig names r qs ls πs κ nv μ Ss gs
        (Θ.nest names') (Θ.nestIn (fun _ => none) (Nesting.lift @ν')) (((Θ.substLevels L').subst
          (fun x => (Subst.lift θ' x).subst
            (Subst.liftN _ (Subst₀.toSubst (Subst₀.single t))))).typesAt ts) ts.terms ys ws → _ :=
      fun h b => Telescope.mapped_of_resumed hu hμ L L' Θ (Subst.snoc (e := .var) θ b) _ ts
        (Nesting.lift_bind g hν) (Nesting.lift_bind _ hΛ) (fun _ x =>
          match x with
          | .zero => trivial
          | .succ x => by
            show (θ x).SameHeads (ν' x) (((θ' x).rename _).subst _)
            rw [Term.rename_eq_subst]
            exact ((hθ _ x).subst_right _).subst_right _) h
    have hB : ∀ {ys ws : Terms k Γ}, Terms.Resumed sig names r qs ls πs κ nv μ Ss gs
        (Θ.nest names') (Θ.nestIn (fun _ => none) (Nesting.lift @ν')) (((Θ.substLevels L').subst
          (fun x => (Subst.lift θ' x).subst
            (Subst.liftN _ (Subst₀.toSubst (Subst₀.single t))))).typesAt ts) ts.terms ys ws →
        ((B.substLevels L).subst θ).Mapped sig ((B.nest (Nest.marks names' u) @ν).bind g) →
        B.nest (fun _ => none) @Λ =
          (B.nest (Nest.marks names' u) @ν).bind (fun b => (g b).source) →
        Telescope.Mapped sig g (Nest.marks names' u) @ν ((Telescope.cons q₀ p₀ B Θ).substLevels L)
            θ ∧
          ∀ i, (Telescope.cons q₀ p₀ B Θ).nestInAt (fun _ => none) @Λ i =
            ((Telescope.cons q₀ p₀ B Θ).nestInAt (Nest.marks names' u) @ν i).bind
              fun b => (g b).source := fun h h₁ h₂ =>
      ⟨show _ ∧ _ from ⟨by rw [Term.nest_substLevels]; exact h₁, fun b => (hrec h b).1⟩, fun
        | 0 => h₂
        | i + 1 => (hrec h (.sort ⟨.type, .zero⟩)).2 i⟩
    generalize hb : B.nest (fun _ => none) @ν' = νB at h'
    cases hn : B.blockNest names' with
    | plain =>
      have e₁ := Term.nest_marks_bind_of_plain hn g u hν
      have e₂ := Term.nest_marks_bind_of_plain hn _ u hΛ
      rw [hn] at h'
      cases h' with
      | plain h' => exact hB h' (by rw [e₁, hb]; exact .plain _) e₂.symm
      | positioned _ hr h' =>
        exact hB h' (by rw [e₁, hb]; exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _,
          hb ▸ Term.sameHeads_subst _ L L' _ _ hθ B, hr⟩) e₂.symm
    | inst ms =>
      rw [hn] at h'
      cases h'
    | direct D =>
      rw [hn] at h'
      have e : ∀ {γ : Type} (f : β → Nest γ),
          (B.nest (Nest.marks names' u) @ν).bind f = f (u D) := fun f => by
        rw [(Term.nest_marks_of_blockNest_direct names' u _ hn).1]
        rfl
      have hr : ∃ ys' ws', νB = μ ∧ Terms.Resumed sig names r qs ls πs κ nv μ Ss gs
          (Θ.nest names') (Θ.nestIn (fun _ => none) (Nesting.lift @ν')) (((Θ.substLevels L').subst
            (fun x => (Subst.lift θ' x).subst
              (Subst.liftN _ (Subst₀.toSubst (Subst₀.single t))))).typesAt ts) ts.terms ys'
              ws' := by
        generalize (B.substLevels L').subst θ' = A at h'
        cases h' with
        | recursive _ h' => exact ⟨_, _, rfl, h'⟩
      obtain ⟨_, _, rfl, h'⟩ := hr
      refine hB h' (e g ▸ hu D _) ?_
      rw [e, hμ, ← hb, ← Term.nest_bind g (fun _ => .inl ⟨rfl, rfl⟩) hν B, Nest.source_bind,
        Term.nest_bind _ (fun _ => .inl ⟨rfl, rfl⟩) hΛ B]

/-- What the map of a data type gives at an instance with positions: the parameters with a position
are uniform, the fields of the block are strictly positive in them, are mapped at any arguments
equal up to their levels to those of the instance at these parameters, and have the nestings that
the positions of the arguments give, where a recursive field has that of the arguments. -/
theorem Term.Mapped.data (hd : sig.Distinct) {decl : TypeDeclaration} {D : Name}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} (h : sig.HasDataType D decl T)
    {qs : List Quality} {ls : List (Level 0)} {ps : List Grade} (hI : decl.AsMany qs ls ps)
    {as : InstanceArgs 0 [] decl.scope} {νs : List (Nest Position)}
    (hm : (Term.inst D qs ls ps as).Mapped sig (.inst νs)) :
    (∀ (e : Scope.Entry) (x : Var decl.scope e), Nesting.ofArgs (Nest.sources νs) x ≠ .plain →
      x.level < decl.uniformScope.length ∧
        ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors,
          (c.fields hI.inst).Positive (fun _ _ => True) x) ∧
    ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors, ∀ {β : Type} {g : β → Nest Position}
      {u : Name → β} {ν : Nesting β decl.scope} {Λ : Nesting Name decl.scope},
      (∀ D, g (u D) = Nest.nextOf decl νs) →
      (∀ (e : Scope.Entry) (x : Var decl.scope e), (ν x).bind g = Nesting.ofArgs νs x) →
      (∀ (e : Scope.Entry) (x : Var decl.scope e), (ν x).bind (fun b => (g b).source) = Λ x) →
      ∀ (L : Fin decl.levels → Level 0) (θ : Subst 0 [] decl.scope),
        (∀ (e : Scope.Entry) (x : Var decl.scope e), Nesting.ofArgs νs x ≠ .plain →
          Term.LevelEquiv (as.toSubst x) (θ x)) →
        Telescope.Mapped sig g (Nest.marks decl.names u) @ν ((c.fields hI.inst).substLevels L) θ ∧
        ∀ i, (c.fields hI.inst).nestInAt (fun _ => none) @Λ i =
          ((c.fields hI.inst).nestInAt (Nest.marks decl.names u) @ν i).bind
            fun b => (g b).source := by
  obtain ⟨names, r, qs₀, k, ls₀, ps₀, κ, χ, Γ, Ss, gs, C, t, w,
    ⟨Δ, D', qs', ls₁, ls', ps', as₁, as', e, rfl, hs⟩, hr⟩ := hm
  injection e with _ hΔ hD hqs hls hps has
  subst hΔ hD hqs hls hps
  cases eq_of_heq has
  generalize hA : Term.inst D qs ls' ps as' = A at hr
  cases hr with
  | codata h' =>
    injection hA with _ _ hD
    subst hD
    exact (hd.not_hasDataType_hasCodataType h h').elim
  | data h' hI' hin hpo _ _ _ hus hut =>
    injection hA with _ hΔ hD hqs hls hps has
    subst hD hqs hls hps
    obtain ⟨rfl, hT⟩ := hd.hasDataType_unique h h'
    cases eq_of_heq hT
    cases eq_of_heq has
    refine ⟨fun e x hx => ⟨(hpo e x hx).1, (hpo e x hx).2.2⟩, ?_⟩
    intro T' hT' con hcon β g u ν Λ hu hν hΛ L θ hθ
    obtain ⟨i, j, hi, -⟩ := TypeDeclaration.exists_cases hT' hcon
    let c : decl.DataCase := ⟨i, j, T', con, hi⟩
    obtain ⟨-, ws, hw⟩ := hus c
    have hr := hut c ws hw
    rw [Telescope.typesAt_rename, Constructor.fieldsAt_rename, Constructor.fieldsAt_rename,
      ← Args.terms_rename] at hr
    refine Telescope.mapped_of_resumed (names' := decl.names) (fun D A => ?_) (fun D => ?_) L
      hI'.levelSubst (con.fields hI'.inst) θ _ _ hν hΛ (fun e x => ?_) hr
    · rw [hu]
      unfold Nest.nextOf
      split
      · exact .plain A
      · exact .next hI' hin D A
    · rw [hu, Nest.source_nextOf]
      unfold Nest.ofArgs
      rw [Nest.all_isPlain_sources]
      split <;> rfl
    · rcases Decidable.em (Nesting.ofArgs νs x = .plain) with hx | hx
      · rw [hx]
        trivial
      · rw [← InstanceArgs.toSubst_rename, ← InstanceArgs.toSubst_rename,
          InstanceArgs.toSubst_boundVarying_of_lt _ _ _
          (hpo e x (Nesting.source_ofArgs_ne_plain.2 hx)).1]
        exact ((((hs.toSubst e x).levelEquiv (hθ e x hx)).rename_right _).rename_right _
          ).rename_right _

/-! ## Positions of a Mapped Instance

The positions of an instance of a mapped type, and those of the instances of its block that have its
arguments at them, keep the nestings that the block of the corecursor gives them. -/

section

variable {β : Type} {g : β → Nest Position} {νs : List (Nest β)} {decl : TypeDeclaration} {D : Name}
  {qs : List Quality} {ls ls' : List (Level 0)} {ps : List Grade}
  {as as' : InstanceArgs 0 [] decl.scope}

theorem Term.Mapped.codataPositions (hd : sig.Distinct)
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} (h : sig.HasCodataType D decl T)
    (hI : decl.AsMany qs ls ps)
    (hin : as.InstancesAt (Nest.bindList (fun b => (g b).source) νs))
    (hm : (Term.inst D qs ls ps as).Mapped sig (Nest.ofArgs (Nest.bindList g νs))) :
    (∀ (e : Scope.Entry) (x : Var decl.scope e),
      Nesting.ofArgs (Nest.bindList (fun b => (g b).source) νs) x ≠ .plain →
        x.level < decl.uniformScope.length) ∧
    ∀ (hI' : decl.AsMany qs ls' ps),
      (∀ (e : Scope.Entry) (x : Var decl.scope e),
        Nesting.ofArgs (Nest.bindList (fun b => (g b).source) νs) x ≠ .plain →
          Term.LevelEquiv (as.toSubst x) (as'.toSubst x)) →
      ∀ T' ∈ decl.codataTypes, decl.Reaches hI.inst D T'.name →
      CodataPositions (fun b => (g b).source) νs hI T' hI' as' ∧
      ∀ {d : Name} {p q ς : Grade} {ps' : List Parameter} {Ξ : Scope}
        {Θ : Telescope 0 Ξ ps'} {B : Term 0 (Ξ.extend ps'.length)}
        {ψ : ResultOwnership Grade ps'.length}
        (hpos : ((T'.body hI.inst).substLevels hI'.levelSubst).Pos d p q ς Ξ Θ B ψ)
        (f : Observations) (τ : Subst 0 [] (Scope.extend [] ps'.length)),
        (B.subst (Subst.append (hpos.obsSubst f as'.toSubst) τ)).Mapped sig
          ((B.nest (Nest.marks decl.names .inr)
            (Nesting.liftN ps'.length (hpos.nesting (innerNesting νs)))).bind
              (Sum.elim g fun _ => Nest.nextOf decl (Nest.bindList g νs))) := by
  let q := fun b => (g b).source
  have hsrc : Nest.sources (Nest.bindList g νs) = Nest.bindList q νs := Nest.sources_bindList g νs
  have hbind := fun (e : Scope.Entry) (x : Var decl.scope e) =>
    innerNesting_bind (Sum.elim g fun _ => Nest.nextOf decl (Nest.bindList g νs)) νs e x
  have hbind' : ∀ (e : Scope.Entry) (x : Var decl.scope e), (innerNesting νs x).bind
      (innerBase q νs) = Nesting.ofArgs (Nest.bindList q νs) x := fun e x =>
    innerNesting_bind (innerBase q νs) νs e x
  rcases Bool.eq_false_or_eq_true ((Nest.bindList g νs).all Nest.isPlain) with hp | hp
  · -- No argument has a position.
    have hq : (Nest.bindList q νs).all Nest.isPlain = true := by
      rw [← hsrc, Nest.all_isPlain_sources, hp]
    have hpl := fun (e : Scope.Entry) (x : Var decl.scope e) => Nesting.ofArgs_all_plain hq e x
    refine ⟨fun e x hx => absurd (hpl e x) hx, fun hI' ha T' hT' hR =>
      ⟨⟨⟨fun e x hx => absurd (hpl e x) hx, fun i => ?_⟩,
        InstanceArgs.instancesAt_of_levelEquiv hin ha⟩, ?_⟩⟩
    · refine Destructors.nestInAt_bind_of_pos _ (fun hpos => ?_) i
      have hpl' := fun (e : Scope.Entry) x =>
        hpos.nesting_bind_plain (fun e x => (hbind' e x).trans (hpl e x)) e x
      rw [Term.nest_plain (Nesting.liftN_plain _ fun e x =>
          (hpos.nesting_bind (innerBase q νs) hbind' e x).symm.trans (hpl' e x)),
        Term.nest_bind_plain (f := innerBase q νs)
          (Nest.marks_bind_plain (u := Sum.inr) fun _ => ite_eq_left hq)
          (Nesting.liftN_bind_plain _ hpl')]
    · intro d p q' ς ps' Ξ Θ B ψ hpos f τ
      rw [Term.nest_bind_plain
        (f := Sum.elim g fun _ => Nest.nextOf decl (Nest.bindList g νs))
        (Nest.marks_bind_plain (u := Sum.inr) fun _ => Nest.nextOf_eq_plain hp)
        (Nesting.liftN_bind_plain _ (hpos.nesting_bind_plain fun e x => (hbind e x).trans
          (Nesting.ofArgs_all_plain hp e x)))]
      exact .plain _
  · have hq : (Nest.bindList q νs).all Nest.isPlain = false := by
      rw [← hsrc, Nest.all_isPlain_sources, hp]
    rw [Nest.ofArgs, hp] at hm
    obtain ⟨hpo, hnx, hs⟩ := hm.codata hd h hI
    rw [hsrc] at hpo hs
    have hnext : Nest.nextOf decl (Nest.bindList g νs) =
        .direct (.next decl (Nest.bindList g νs)) := by
      rw [Nest.nextOf, hp]
      rfl
    have hnext' : ∀ D : Name, Sum.elim g (fun _ => Nest.nextOf decl (Nest.bindList g νs))
        (Sum.inr D) = .direct ((fun _ : Name => .next decl (Nest.bindList g νs)) D) :=
      fun _ => hnext
    have hinner : ∀ {T' : CodataType decl.sorts decl.grades decl.levels decl.scope} {d : Name}
        {p q ς : Grade} {ps' : List Parameter} {Ξ : Scope} {Θ : Telescope decl.levels Ξ ps'}
        {B : Term decl.levels (Ξ.extend ps'.length)} {ψ : ResultOwnership Grade ps'.length}
        (hpos : (T'.body hI.inst).Pos d p q ς Ξ Θ B ψ),
        (B.nest (Nest.marks decl.names .inr)
          (Nesting.liftN ps'.length (hpos.nesting (innerNesting νs)))).bind
            (Sum.elim g fun _ => Nest.nextOf decl (Nest.bindList g νs)) =
          B.nest (Nest.marks decl.names fun _ => .next decl (Nest.bindList g νs))
            (Nesting.liftN ps'.length (hpos.nesting (Nesting.ofArgs (Nest.bindList g νs)))) :=
      fun {_ _ _ _ _ _ _ _ B _} hpos =>
        Term.nest_bind _ (Nest.marksBind_marks decl.names hnext')
          (Nesting.liftN_bind _ _ (hpos.nesting_bind _ hbind)) B
    refine ⟨fun e x hx => (hpo e x hx).1, fun hI' ha T' hT' hR =>
      ⟨⟨⟨fun e x hx => ((hpo e x hx).2 T' hT' hR).substLevels _, fun i => ?_⟩,
        InstanceArgs.instancesAt_of_levelEquiv hin ha⟩, ?_⟩⟩
    · rw [Destructors.nestInAt_substLevels, Destructors.nestInAt_substLevels]
      refine Destructors.nestInAt_bind_of_pos _ (fun {d p q' ς ps' Ξ Θ B ψ} hpos => ?_) i
      rw [(hs T' hT' hR hpos).1, ← hinner hpos, Nest.source_bind, Nest.source_innerNext]
    · intro d p q' ς ps' Ξ Θ B ψ hpos f τ
      revert f τ
      refine Destructors.Pos.substLevels_rec hI'.levelSubst (T'.body hI.inst) ?_ Ξ Θ B ψ hpos
      intro Ξ Θ B ψ hpos f τ
      have h₁ := (hs T' hT' hR hpos).2 hI'.levelSubst as'.toSubst f τ fun e x hx =>
        ha e x (by rw [← hsrc]; exact Nesting.source_ofArgs_ne_plain.2 hx)
      rw [Destructors.Pos.obsSubst_posSubstLevels_eq, hpos.nesting_substLevels,
        Term.nest_substLevels, hinner hpos]
      exact h₁

/-- Fields whose nestings have no position once `g` replaces them are mapped. -/
theorem Telescope.mapped_of_plain {m : Name → Option β} (hm : ∀ D b, m D = some b → g b = .plain) :
    {Γ : Scope} → {ps : List Parameter} → (Θ : Telescope 0 Γ ps) → (θ : Subst 0 [] Γ) →
      {ν : Nesting β Γ} → {Λ : Nesting Name Γ} →
      (∀ (e : Scope.Entry) (x : Var Γ e), (ν x).bind g = .plain) →
      (∀ (e : Scope.Entry) (x : Var Γ e), Λ x = .plain) →
      Telescope.Mapped sig g m @ν Θ θ ∧
        ∀ i, Θ.nestInAt (fun _ => none) @Λ i = (Θ.nestInAt m @ν i).bind fun b => (g b).source
  | _, [], .nil, _, _, _, _, _ => ⟨trivial, fun _ => rfl⟩
  | _, _ :: _, .cons _ _ A Θ, θ, ν, Λ, hν, hΛ => by
    have ih := fun b => Telescope.mapped_of_plain hm Θ (Subst.snoc (e := .var) θ b)
      (Nesting.liftN_bind_plain 1 hν) (Nesting.lift_plain hΛ)
    have hA := Term.nest_bind_plain hm hν A
    refine ⟨show _ ∧ _ from ⟨hA ▸ .plain _, fun b => (ih b).1⟩, fun
      | 0 => ?_
      | i + 1 => (ih (.sort ⟨.type, .zero⟩)).2 i⟩
    show A.nest _ @Λ = (A.nest m @ν).bind _
    rw [Term.nest_plain hΛ, ← Nest.source_bind, hA]
    rfl

theorem Term.Mapped.dataPositions (hd : sig.Distinct)
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} (h : sig.HasDataType D decl T)
    (hI : decl.AsMany qs ls ps)
    (hin : as.InstancesAt (Nest.bindList (fun b => (g b).source) νs))
    (hm : (Term.inst D qs ls ps as).Mapped sig (Nest.ofArgs (Nest.bindList g νs))) :
    (∀ (e : Scope.Entry) (x : Var decl.scope e),
      Nesting.ofArgs (Nest.bindList (fun b => (g b).source) νs) x ≠ .plain →
        x.level < decl.uniformScope.length) ∧
    ∀ T' ∈ decl.dataTypes, ∀ (hI' : decl.AsMany qs ls' ps),
      (∀ (e : Scope.Entry) (x : Var decl.scope e),
        Nesting.ofArgs (Nest.bindList (fun b => (g b).source) νs) x ≠ .plain →
          Term.LevelEquiv (as.toSubst x) (as'.toSubst x)) →
      DataPositions (fun b => (g b).source) νs hI T' hI' as' ∧
      ∀ c ∈ T'.constructors, Telescope.Mapped sig
        (Sum.elim g fun _ => Nest.nextOf decl (Nest.bindList g νs)) (Nest.marks decl.names .inr)
        (innerNesting νs) ((c.fields hI.inst).substLevels hI'.levelSubst) as'.toSubst := by
  let q := fun b => (g b).source
  let g' := Sum.elim g fun (_ : Name) => Nest.nextOf decl (Nest.bindList g νs)
  have hsrc : Nest.sources (Nest.bindList g νs) = Nest.bindList q νs := Nest.sources_bindList g νs
  have hbind : ∀ (e : Scope.Entry) (x : Var decl.scope e), (innerNesting νs x).bind g' =
      Nesting.ofArgs (Nest.bindList g νs) x := fun e x => innerNesting_bind g' νs e x
  have hg' : (fun b => (g' b).source) = innerBase q νs := Nest.source_innerNext g decl νs
  have hbind' : ∀ (e : Scope.Entry) (x : Var decl.scope e), (innerNesting νs x).bind
      (fun b => (g' b).source) = Nesting.ofArgs (Nest.bindList q νs) x := fun e x =>
    hg' ▸ innerNesting_bind (innerBase q νs) νs e x
  rcases Bool.eq_false_or_eq_true ((Nest.bindList g νs).all Nest.isPlain) with hp | hp
  · have hq : (Nest.bindList q νs).all Nest.isPlain = true := by
      rw [← hsrc, Nest.all_isPlain_sources, hp]
    have hpl := fun (e : Scope.Entry) (x : Var decl.scope e) => Nesting.ofArgs_all_plain hq e x
    have hall := fun {ps' : List Parameter} (Θ : Telescope 0 decl.scope ps') =>
      Telescope.mapped_of_plain (sig := sig) (g := g') (m := Nest.marks decl.names .inr)
        (Nest.marks_bind_plain fun _ => Nest.nextOf_eq_plain hp) Θ as'.toSubst
        (fun e x => (hbind e x).trans (Nesting.ofArgs_all_plain hp e x)) hpl
    rw [hg'] at hall
    exact ⟨fun e x hx => absurd (hpl e x) hx, fun T' _ hI' ha =>
      ⟨⟨fun c _ => ⟨fun e x hx => absurd (hpl e x) hx, (hall _).2⟩,
        InstanceArgs.instancesAt_of_levelEquiv hin ha⟩, fun c _ => (hall _).1⟩⟩
  · rw [Nest.ofArgs, hp] at hm
    obtain ⟨hpo, hs⟩ := hm.data hd h hI
    rw [hsrc] at hpo
    refine ⟨fun e x hx => (hpo e x hx).1, fun T' hT' hI' ha => ?_⟩
    have hall := fun c hc => hs T' hT' c hc (g := g') (u := .inr) (fun _ => rfl) hbind hbind'
      hI'.levelSubst as'.toSubst fun e x hx =>
        ha e x (by rw [← hsrc]; exact Nesting.source_ofArgs_ne_plain.2 hx)
    rw [hg'] at hall
    refine ⟨⟨fun c hc => ⟨fun e x hx => ((hpo e x hx).2 T' hT' c hc).substLevels _, ?_⟩,
      InstanceArgs.instancesAt_of_levelEquiv hin ha⟩, fun c hc => (hall c hc).1⟩
    rw [Telescope.nestInAt_substLevels, Telescope.nestInAt_substLevels]
    exact (hall c hc).2

end

end Sic.Core
