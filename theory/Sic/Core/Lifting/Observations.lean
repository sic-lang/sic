module

public import Sic.Core.Lifting.Instantiation
public import Sic.Core.Lifting.Shape
import Sic.Core.Lifting.Functionality
import Sic.Core.Lifting.Nesting
import Sic.Core.Lifting.Strengthening
import Sic.Core.Substitution.Closed
import Sic.Core.Substitution.Levels
import Sic.Core.Substitution.Nesting
import Sic.Core.Syntax.Signature

/-!
# Liftings at the Observations of a Term

This module states that the result of a destructor of the lifting of a codata type of annex 13 of
RFC 36, at an instance of the lifting, at arguments lifted and at a term `t` of the instance lifted,
is the result of the destructor that it lifts, at the arguments of the instance and at the
observations of `t`, lifted at the observation of `t` by this destructor: the type of the recursive
result of this observation.

The declaration lifts this result at the parameters of the type, where a parameter lifted becomes
its motive.
The instance gives each parameter its argument and each motive the argument lifted, so that the
result is the instantiation of a lifting, whose nesting is that of the result of the destructor,
where the parameters have the nestings of the arguments.

ADE have no declared types, and no liftings.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {k : Nat} {sig : Signature} {v : Lifting.Variables}

/-! ## Nestings of the Parameters of an Instance

The nestings of the parameters of an instance are those of its arguments, the last one first, and no
position for the parameters after them. -/

theorem Nesting.ofArgs_nil {α : Type} {Δ : Scope} {a : Scope.Entry} (x : Var Δ a) :
    Nesting.ofArgs (α := α) [] x = .plain := by
  cases x <;> rfl

theorem Nesting.ofArgs_zero {α : Type} {Δ : Scope} {e : Scope.Entry} (ns : List (Nest α)) :
    Nesting.ofArgs (Δ := e :: Δ) ns .zero = ns.headD .plain := by
  cases ns <;> rfl

theorem Nesting.ofArgs_succ {α : Type} {Δ : Scope} {e a : Scope.Entry} (ns : List (Nest α))
    (x : Var Δ a) : Nesting.ofArgs (Δ := e :: Δ) ns (.succ x) = Nesting.ofArgs ns.tail x := by
  cases ns with
  | nil => exact (Nesting.ofArgs_nil x).symm
  | cons _ _ => rfl

theorem Nesting.ofArgs_weakenN {α : Type} (n : Nat) {Δ : Scope} (νs : List (Nest α))
    {a : Scope.Entry} (x : Var Δ a) :
    Nesting.ofArgs (Δ := Δ.extend n) νs (x.weakenN n) = Nesting.ofArgs (νs.drop n) x := by
  induction n generalizing Δ with
  | zero => rfl
  | succ n ih =>
    show Nesting.ofArgs (Δ := Scope.extend (.var :: Δ) n) νs (x.succ.weakenN n) = _
    rw [ih (Δ := .var :: Δ) x.succ, Nesting.ofArgs_succ, List.tail_drop]

theorem Nesting.liftN_congr {α : Type} : (n : Nat) → {Γ : Scope} → {ν ν' : Nesting α Γ} →
    (∀ {e : Scope.Entry} (x : Var Γ e), ν x = ν' x) →
      ∀ {e : Scope.Entry} (x : Var (Γ.extend n) e), Nesting.liftN n @ν x = Nesting.liftN n @ν' x
  | 0, _, _, _, h, _, x => h x
  | n + 1, Γ, _, _, h, _, x =>
    Nesting.liftN_congr n (Γ := .var :: Γ) (fun y => by
      cases y with
      | zero => rfl
      | succ y => exact h y) x

/-- The nestings of the parameters of an instance, when its `n` last arguments have none, are those
of its first arguments, under `n` new variables. -/
theorem Nesting.ofArgs_liftN_drop {α : Type} : (n : Nat) → {Δ : Scope} → (ns : List (Nest α)) →
    (∀ μ ∈ ns.take n, μ = .plain) → ∀ {e : Scope.Entry} (x : Var (Δ.extend n) e),
      Nesting.ofArgs ns x = Nesting.liftN n (Nesting.ofArgs (ns.drop n)) x
  | 0, _, _, _, _, _ => rfl
  | n + 1, Δ, ns, h, _, x => by
    refine (Nesting.ofArgs_liftN_drop n (Δ := .var :: Δ) ns
      (fun μ hμ => h μ (by rw [List.take_succ_eq_append]; exact List.mem_append_left _ hμ))
        x).trans ?_
    refine Nesting.liftN_congr n (fun y => ?_) x
    cases y with
    | zero =>
      rw [Nesting.ofArgs_zero]
      cases hd : ns.drop n with
      | nil => rfl
      | cons μ _ =>
        apply h
        rw [List.take_succ_eq_append, hd]
        exact List.mem_append_right _ (.head _)
    | succ y =>
      rw [Nesting.ofArgs_succ, List.tail_drop]
      rfl

/-- The nestings of the parameters of an instance, when its `n` last arguments have none. -/
theorem Nesting.ofArgs_eq_liftN_drop {α : Type} (n : Nat) {Δ : Scope} (ns : List (Nest α))
    (h : ∀ μ ∈ ns.take n, μ = .plain) :
    @Eq (Nesting α (Δ.extend n)) (fun {_} => Nesting.ofArgs ns)
      (fun {_} => Nesting.liftN n (Nesting.ofArgs (Δ := Δ) (ns.drop n))) := by
  funext e x
  exact Nesting.ofArgs_liftN_drop n ns h x

/-! ## Nesting of a Type Substituted

A substitution that keeps the nestings of the variables keeps the nesting of a type.
The substitution of the destructors before a position by the observations of a term gives a variable
an observation, without position, or a variable of the scope at arguments, so that it keeps the
nestings. -/

/-- The substitution `θ` keeps the nestings `Λ` of the variables of its scope, at the nestings `Λ'`
of the variables of the other. -/
def Subst.Nests {α : Type} {Γ Δ : Scope} (θ : Subst k Γ Δ) (Λ : Nesting α Δ) (Λ' : Nesting α Γ) :
    Prop :=
  ∀ {e : Scope.Entry} (x : Var Δ e),
    (Λ x = .plain ∧
      ∃ (Ξ : Scope) (D : Name) (qs : List Quality) (ls : List (Level k)) (ps : List Grade)
        (as : InstanceArgs k (Γ.extend e.params.length) Ξ) (t : Term k (Γ.extend e.params.length))
        (d : Name) (bs : Terms k (Γ.extend e.params.length)), θ x = .obs D qs ls ps as t d bs) ∨
      ∃ (y : Var Γ e) (us : Args k (Γ.extend e.params.length) e.params),
        θ x = .var (y.weakenN e.params.length) us ∧ Λ' y = Λ x

theorem Subst.Nests.lift {α : Type} {Γ Δ : Scope} {e₀ : Scope.Entry} {θ : Subst k Γ Δ}
    {ν : Nesting α Δ} {ν' : Nesting α Γ} (h : Subst.Nests θ @ν @ν') :
    Subst.Nests (Subst.lift (e := e₀) θ) (Nesting.lift @ν) (Nesting.lift @ν') := by
  intro e x
  cases x with
  | zero => exact .inr ⟨.zero, Args.bound _, rfl, rfl⟩
  | succ x =>
    have e' : Subst.lift (e := e₀) θ (.succ x) = (θ x).rename (Ren.liftN _ Ren.weaken) := rfl
    rcases h x with ⟨hν, Ξ, D, qs, ls, ps, as, t, d, bs, hθ⟩ | ⟨y, us, hθ, hν⟩
    · rw [show θ x = _ from hθ, Term.rename] at e'
      exact .inl ⟨hν, _, _, _, _, _, _, _, _, _, e'⟩
    · rw [show θ x = _ from hθ, Term.rename, Ren.liftN_weakenN] at e'
      exact .inr ⟨.succ y, _, e', hν⟩

theorem Subst.Nests.liftN {α : Type} :
    (n : Nat) → {Γ Δ : Scope} → {θ : Subst k Γ Δ} → {ν : Nesting α Δ} → {ν' : Nesting α Γ} →
      Subst.Nests θ @ν @ν' →
        Subst.Nests (Subst.liftN n θ) (Nesting.liftN n @ν) (Nesting.liftN n @ν')
  | 0, _, _, _, _, _, h => h
  | n + 1, Γ, Δ, _, _, _, h => Subst.Nests.liftN n (Γ := .var :: Γ) (Δ := .var :: Δ) h.lift

theorem Subst.Nests.snocObs {α : Type} {Γ Δ : Scope} {θ : Subst k Γ Δ} {ν : Nesting α Δ}
    {ν' : Nesting α Γ} (h : Subst.Nests θ @ν @ν') {e : Scope.Entry} {Ξ : Scope} (D : Name)
    (qs : List Quality) (ls : List (Level k)) (ps : List Grade)
    (as : InstanceArgs k (Γ.extend e.params.length) Ξ) (t : Term k (Γ.extend e.params.length))
    (d : Name) (bs : Terms k (Γ.extend e.params.length)) :
    Subst.Nests (Subst.snoc (e := e) θ (.obs D qs ls ps as t d bs)) (Nesting.lift @ν) @ν' := by
  intro a x
  cases x with
  | zero => exact .inl ⟨rfl, Ξ, D, qs, ls, ps, as, t, d, bs, rfl⟩
  | succ x => exact h x

mutual

theorem Term.nest_subst_of {α : Type} :
    {Γ Δ : Scope} → {θ : Subst k Γ Δ} → {ν : Nesting α Δ} → {ν' : Nesting α Γ} →
      Subst.Nests θ @ν @ν' → (A : Term k Δ) →
        (A.subst θ).nest (fun _ => none) @ν' = A.nest (fun _ => none) @ν
  | _, _, θ, _, _, h, .var x ts => by
    rw [Term.subst]
    rcases h x with ⟨hν, Ξ, D, qs, ls, ps, as, t, d, bs, hθ⟩ | ⟨y, us, hθ, hν⟩
    · rw [show θ x = _ from hθ, Term.instantiate_eq_subst₀, Term.subst₀]
      exact hν.symm
    · rw [show θ x = _ from hθ, Term.instantiate_eq_subst₀, Term.subst₀_var,
        Args.toSubst₀_weakenN]
      exact hν
  | _, _, _, _, _, h, .inst _ _ _ _ as => by
    rw [Term.subst, Term.nest, Term.nest, InstanceArgs.nest_subst_of h as]
  | _, _, _, _, _, _, .sort _ => by rw [Term.subst]; rfl
  | _, _, _, _, _, _, .const _ _ _ _ => by rw [Term.subst]; rfl
  | _, _, _, _, _, _, .ctor _ _ _ _ _ _ _ => by rw [Term.subst]; rfl
  | _, _, _, _, _, _, .recursor _ _ _ _ _ _ _ _ _ _ _ _ => by rw [Term.subst]; rfl
  | _, _, _, _, _, _, .obs _ _ _ _ _ _ _ _ => by rw [Term.subst]; rfl
  | _, _, _, _, _, _, .corec _ _ _ _ _ _ _ _ _ => by rw [Term.subst]; rfl
  | _, _, _, _, _, _, .equality .. | _, _, _, _, _, _, .refl ..
  | _, _, _, _, _, _, .transp .. | _, _, _, _, _, _, .propExt .. | _, _, _, _, _, _, .coind .. => by
    rw [Term.subst]; rfl

theorem InstanceArgs.nest_subst_of {α : Type} :
    {Γ Δ Ξ : Scope} → {θ : Subst k Γ Δ} → {ν : Nesting α Δ} → {ν' : Nesting α Γ} →
      Subst.Nests θ @ν @ν' → (as : InstanceArgs k Δ Ξ) →
        (as.subst θ).nest (fun _ => none) @ν' = as.nest (fun _ => none) @ν
  | _, _, _, _, _, _, _, .nil => rfl
  | _, _, _, _, _, _, h, .snoc as B => by
    rw [InstanceArgs.subst, InstanceArgs.nest, InstanceArgs.nest,
      Term.nest_subst_of (h.liftN _) B, InstanceArgs.nest_subst_of h as]

end

/-- A substitution that keeps the nestings substitutes no instance for a variable: the instances of
a type substituted are those of the type. -/
theorem Term.subst_eq_inst {α : Type} {Γ Δ Ξ : Scope} {θ : Subst k Γ Δ} {ν : Nesting α Δ}
    {ν' : Nesting α Γ} (h : Subst.Nests θ @ν @ν') {F : Name} {qs : List Quality}
    {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ Ξ} :
    (A : Term k Δ) → A.subst θ = .inst F qs ls ps as →
      ∃ (Ξ₀ : Scope) (as₀ : InstanceArgs k Δ Ξ₀), A = .inst F qs ls ps as₀
  | .var x ts, he => by
    rw [Term.subst] at he
    rcases h x with ⟨-, Ξ, D, qs, ls, ps, as, t, d, bs, hθ⟩ | ⟨y, us, hθ, -⟩
    · rw [show θ x = _ from hθ, Term.instantiate_eq_subst₀, Term.subst₀] at he
      cases he
    · rw [show θ x = _ from hθ, Term.instantiate_eq_subst₀, Term.subst₀_var,
        Args.toSubst₀_weakenN] at he
      cases he
  | .inst _ _ _ _ as₀, he => by
    rw [Term.subst] at he
    injection he with _ _ hF hqs hls hps
    subst hF hqs hls hps
    exact ⟨_, as₀, rfl⟩
  | .sort _, he | .const .., he | .ctor .., he | .recursor .., he | .obs .., he | .corec .., he
  | .equality .., he | .refl .., he | .transp .., he | .propExt .., he | .coind .., he => by
    rw [Term.subst] at he
    cases he

theorem Destructors.Pos.nests {α : Type} {k' : Nat} {Γ' : Scope}
    {o : Name → (ps' : List Parameter) → Term k (Γ'.extend ps'.length)}
    (ho : ∀ d ps', ∃ (Ξ : Scope) (D : Name) (qs : List Quality) (ls : List (Level k))
      (ps : List Grade) (as : InstanceArgs k (Γ'.extend ps'.length) Ξ)
      (t : Term k (Γ'.extend ps'.length)) (d' : Name) (bs : Terms k (Γ'.extend ps'.length)),
      o d ps' = .obs D qs ls ps as t d' bs)
    {ν' : Nesting α Γ'} {d : Name} {p q ς : Grade} {ps : List Parameter} :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors k' Γ ns} → {Ξ : Scope} →
      {Θ : Telescope k' Ξ ps} → {B : Term k' (Ξ.extend ps.length)} →
      {ψ : ResultOwnership Grade ps.length} → (hd : Destructors.Pos d p q ς ds Ξ Θ B ψ) →
      {θ : Subst k Γ' Γ} → {ν : Nesting α Γ} → Subst.Nests θ @ν @ν' →
        Subst.Nests (hd.obsSubst o θ) (hd.nesting @ν) @ν'
  | _, _, _, _, _, _, _, .here, _, _, h => h
  | _, _, _, _, _, _, _, .there (d' := d') (ps' := ps') (ψ' := ψ') hd, _, _, h => by
    obtain ⟨Ξ, D, qs, ls, ps, as, t, d'', bs, e⟩ := ho d' ps'
    refine hd.nests ho ?_
    show Subst.Nests (Subst.snoc (e := .secondOrder ps' ψ') _ (o d' ps')) _ _
    rw [e]
    exact h.snocObs (e := .secondOrder ps' ψ') D qs ls ps as t d'' bs

/-! ## Telescopes Used More

A telescope used more commutes with the substitutions and the instantiation of the level variables.
-/

theorem Telescope.scale_substLevels {k' : Nat} (r : Grade) (ls' : Fin k → Level k') :
    {Γ : Scope} → {ps : List Parameter} → (Θ : Telescope k Γ ps) →
      (Θ.scale r).substLevels ls' = (Θ.substLevels ls').scale r
  | _, _, .nil => rfl
  | _, _, .cons _ p A Θ =>
    congrArg (Telescope.cons .unrestrictedUnrestricted (p.scale r) (A.substLevels ls'))
      (Telescope.scale_substLevels r ls' Θ)

theorem Telescope.scale_subst (r : Grade) :
    {Γ Δ : Scope} → {ps : List Parameter} → (θ : Subst k Γ Δ) → (Θ : Telescope k Δ ps) →
      (Θ.scale r).subst θ = (Θ.subst θ).scale r
  | _, _, _, _, .nil => rfl
  | _, _, _, θ, .cons _ p A Θ =>
    congrArg (Telescope.cons .unrestrictedUnrestricted (p.scale r) (A.subst θ))
      (Telescope.scale_subst r (Subst.lift θ) Θ)

/-! ## Destructors of a Lifting at a Position

A destructor of a lifting is the destructor of the same name of the codata type lifted, at its
arguments used more, with its result lifted at its observation. -/

theorem Term.cast_cast {Γ : Scope} {n m : Nat} (h : n = m) (h' : m = n) (t : Term k (Γ.extend n)) :
    (h' ▸ (h ▸ t : Term k (Γ.extend m)) : Term k (Γ.extend n)) = t := by
  subst h
  rfl

theorem Destructors.Lifts.pos {Γ₀ : Scope} {κ : Universe k} {names : List Name}
    {o : Name → (ps : List Parameter) → Term k (Γ₀.extend ps.length)} :
    {Γ' : Scope} → {ρ : Lifting k Γ' Γ₀} → {Ξ₀ : Scope} → {θ : Subst k Γ₀ Ξ₀} → {ns : List Name} →
      {ds : Destructors k Ξ₀ ns} → {ns' : List Name} → {ds' : Destructors k Γ' ns'} →
      Destructors.Lifts sig v κ names o ρ @θ ds ds' → ns.Nodup →
      ∀ {d : Name} {p q ς : Grade} {ps : List Parameter} {Ξ : Scope} {Θ : Telescope k Ξ ps}
        {B : Term k (Ξ.extend ps.length)} {ψ : ResultOwnership Grade ps.length}
        (hd : Destructors.Pos d p q ς ds Ξ Θ B ψ) {p' q' ς' : Grade} {ps' : List Parameter}
        {Ξ' : Scope} {Θ' : Telescope k Ξ' ps'} {B' : Term k (Ξ'.extend ps'.length)}
        {ψ' : ResultOwnership Grade ps'.length}
        (hd' : Destructors.Pos d p' q' ς' ds' Ξ' Θ' B' ψ'),
        ∃ (m : Lifting.Result k) (hps : ps' = ps.map (Parameter.scale (v.recursion * m.factor)))
          (ρ₁ : Lifting k Ξ' Γ₀) (β : Ren Ξ' Γ'),
          (∀ {a} (x : Var Γ₀ a), ρ₁.ren x = β (ρ.ren x)) ∧
          (∀ {a} (x : Var Γ₀ a),
            ρ₁.motive x = (ρ.motive x).map (Prod.map (fun y => β y) id)) ∧
          (∀ {k'' : Nat} {Γ'' : Scope}
            (o' : Name → (ps : List Parameter) → Term k'' (Γ''.extend ps.length))
            (θ' : Subst k'' Γ'' Γ') {a} (z : Var Γ' a), hd'.obsSubst o' @θ' (β z) = θ' z) ∧
          (hps ▸ Θ' : Telescope k Ξ' (ps.map (Parameter.scale (v.recursion * m.factor)))) =
            ((Θ.subst (hd.obsSubst o @θ)).rename ρ₁.ren).scale (v.recursion * m.factor) ∧
          Term.Lifts sig v (ρ₁.liftN ps.length) (B.blockNest names)
            ((o d ps).rename (Ren.liftN ps.length ρ₁.ren))
            (B.subst (Subst.liftN ps.length (hd.obsSubst o @θ)))
            (((congrArg List.length hps).trans (List.length_map _)) ▸ B') m ∧
          ∀ E, ρ₁.block E = (ρ.block E).map (·.rename β)
  | _, _, _, _, _, _, _, _, .nil, _ => fun hd => nomatch hd
  | _, ρ, _, _, _, _, _, _, .lifted (B' := B₀') (m := m₀) hB _ hds, hnd => by
    intro hd p' q' ς' ps' Ξ' Θ' B' ψ' hd'
    have hnd' := List.nodup_cons.1 hnd
    cases hd' with
    | here =>
      cases hd with
      | here =>
        exact ⟨m₀, rfl, ρ, fun z => z, fun _ => rfl, fun x => by cases ρ.motive x <;> rfl,
          fun {_ _} _ _ {_} _ => rfl, rfl, hB.congr rfl rfl rfl (Term.cast_cast _ _ B₀').symm,
          fun E => by cases ρ.block E <;> simp [Lifting.BlockMotive.rename_id]⟩
      | there hd₀ => exact absurd hd₀.mem hnd'.1
    | there hd'' =>
      cases hd with
      | here => exact absurd ((Destructors.Lifts.sublist hds).subset hd''.mem) hnd'.1
      | there hd₀ =>
        obtain ⟨m, hps, ρ₁, β, hr, hm, ho', hΘ, hL, hb⟩ :=
          Destructors.Lifts.pos hds hnd'.2 hd₀ hd''
        refine ⟨m, hps, ρ₁, fun z => β (.succ z), fun x => hr x, fun x => ?_,
          fun {_ _} o' θ' {_} z => ho' o' _ (.succ z), hΘ, hL, fun E => (hb E).trans ?_⟩
        · rw [hm x]
          show ((ρ.motive x).map _).map _ = _
          cases ρ.motive x <;> rfl
        · show ((ρ.block E).map Lifting.BlockMotive.weaken).map _ = _
          cases ρ.block E with
          | none => rfl
          | some b => exact congrArg some (Lifting.BlockMotive.rename_rename _ _ b)
  | _, _, _, _, _, _, _, _, .absent _ _ hds, hnd => by
    intro hd p' q' ς' ps' Ξ' Θ' B' ψ' hd'
    have hnd' := List.nodup_cons.1 hnd
    cases hd with
    | here => exact absurd ((Destructors.Lifts.sublist hds).subset hd'.mem) hnd'.1
    | there hd₀ => exact Destructors.Lifts.pos hds hnd'.2 hd₀ hd'

/-- A destructor of a lifting records its result in a sort of the quality of the motives. -/
theorem Destructors.Lifts.pos_quality {Γ₀ : Scope} {κ : Universe k} {names : List Name}
    {o : Name → (ps : List Parameter) → Term k (Γ₀.extend ps.length)} {d : Name} {p q ς : Grade}
    {ps : List Parameter} :
    {Γ' : Scope} → {ρ : Lifting k Γ' Γ₀} → {Ξ₀ : Scope} → {θ : Subst k Γ₀ Ξ₀} → {ns : List Name} →
      {ds : Destructors k Ξ₀ ns} → {ns' : List Name} → {ds' : Destructors k Γ' ns'} →
      Destructors.Lifts sig v κ names o ρ @θ ds ds' → {Ξ : Scope} → {Θ : Telescope k Ξ ps} →
      {B : Term k (Ξ.extend ps.length)} → {ψ : ResultOwnership Grade ps.length} →
      (hpos : Destructors.Pos d p q ς ds' Ξ Θ B ψ) → hpos.sort.quality = v.quality
  | _, _, _, _, _, _, _, _, .nil, _, _, _, _, hpos => nomatch hpos
  | _, _, _, _, _, _, _, _, .lifted _ _ hds, _, _, _, _, hpos => by
    cases hpos with
    | here => rfl
    | there hpos => exact hds.pos_quality hpos
  | _, _, _, _, _, _, _, _, .absent _ _ hds, _, _, _, _, hpos => hds.pos_quality hpos

/-- A destructor of the lifting of a codata type records its result in a sort of the quality of the
motives of its instance. -/
theorem TypeDeclaration.Lifts.pos_quality {decl : TypeDeclaration} {D : Name} {S : List Nat}
    {ns : List Name} {body : decl.LiftingBody S ns} (h : decl.Lifts sig D S body)
    (I : Instance (decl.sorts + 1) (decl.liftingGrades S)) {d : Name} {p q ς : Grade}
    {ps : List Parameter} {Ξ : Scope} {Θ : Telescope (decl.levels + S.length) Ξ ps}
    {B : Term (decl.levels + S.length) (Ξ.extend ps.length)} {ψ : ResultOwnership Grade ps.length}
    (hpos : (body I).Pos d p q ς Ξ Θ B ψ) : hpos.sort.quality = I.liftingVariables.quality := by
  obtain ⟨_, _, _, hb⟩ := h
  exact (hb I).pos_quality hpos

/-! ## Arguments Lifted as an Instantiation

The arguments of an instance, lifted, give an instantiation of the lifting of the parameters: each
parameter its argument, and each motive the argument lifted. -/

theorem Lifting.Instantiates.consLifted {Γ' Γ Δ' Δ : Scope} {ρ : Lifting k Γ' Γ}
    {ρb : Lifting k Δ' Δ} {a : Scope.Entry} {ns : List (Nest Name)} {as : InstanceArgs k Γ Δ}
    {as' : InstanceArgs k Γ' Δ'} {B : Term k (Γ.extend a.params.length)}
    {B' : Term k (.var :: Γ'.extend a.params.length)} {m : Lifting.Result k}
    (h : Lifting.Instantiates sig v as.toSubst as'.toSubst ρb ρ (Nesting.ofArgs ns.tail))
    (hB : Term.Lifts sig v (ρ.liftN a.params.length).weaken (ns.headD .plain) (.var₀ .zero) B B'
      m) :
    (b : Bool) → b = true → ∃ hΔ : a.motive :: a :: Δ' = Scope.liftedCons b a Δ',
      Lifting.Instantiates sig v (InstanceArgs.snoc as B).toSubst
        (hΔ ▸ InstanceArgs.snoc (e := a.motive)
          (.snoc as' (B.rename (Ren.liftN a.params.length ρ.ren)))
          (Scope.extend_snoc Γ' a.params Lifting.termParam ▸ B')).toSubst
        (Lifting.cons m b ρb) ρ (Nesting.ofArgs ns)
  | true, _ =>
    ⟨rfl, {
      ren := fun x =>
        match x with
        | .zero => rfl
        | .succ x => h.ren x
      motive' := h.motive'
      plain := fun x =>
        match x with
        | .zero => fun hx => nomatch hx
        | .succ x => fun hx =>
          (Nesting.ofArgs_succ ns x).trans
            (h.plain x (Option.map_eq_none_iff.1 (hx : (ρb.motive x).map _ = none)))
      lifted := fun x =>
        match x with
        | .zero => fun y l' hx => by
          cases hx
          exact ⟨B', rfl, hB.congr (Nesting.ofArgs_zero ns).symm rfl rfl rfl⟩
        | .succ x => fun y l' hx => by
          obtain ⟨⟨y₀, l₀⟩, hy₀, he⟩ := Option.map_eq_some_iff.1
            (hx : (ρb.motive x).map (Prod.map (fun y => .succ (.succ y)) id) = some (y, l'))
          cases he
          obtain ⟨B₀', hB₀', hL⟩ := h.lifted x y₀ l₀ hy₀
          exact ⟨B₀', hB₀', hL.congr (Nesting.ofArgs_succ ns x).symm rfl rfl rfl⟩ }⟩
  | false, hb => nomatch hb

theorem Lifting.Instantiates.consAbsent {Γ' Γ Δ' Δ : Scope} {ρ : Lifting k Γ' Γ}
    {ρb : Lifting k Δ' Δ} {a : Scope.Entry} {ns : List (Nest Name)} {as : InstanceArgs k Γ Δ}
    {as' : InstanceArgs k Γ' Δ'} {B : Term k (Γ.extend a.params.length)} (m : Lifting.Result k)
    (h : Lifting.Instantiates sig v as.toSubst as'.toSubst ρb ρ (Nesting.ofArgs ns.tail))
    (hn : ns.headD .plain = .plain) :
    (b : Bool) → b = false → ∃ hΔ : a :: Δ' = Scope.liftedCons b a Δ',
      Lifting.Instantiates sig v (InstanceArgs.snoc as B).toSubst
        (hΔ ▸ InstanceArgs.snoc as' (B.rename (Ren.liftN a.params.length ρ.ren))).toSubst
        (Lifting.cons m b ρb) ρ (Nesting.ofArgs ns)
  | false, _ =>
    ⟨rfl, {
      ren := fun x =>
        match x with
        | .zero => rfl
        | .succ x => h.ren x
      motive' := h.motive'
      plain := fun x =>
        match x with
        | .zero => fun _ => (Nesting.ofArgs_zero ns).trans hn
        | .succ x => fun hx =>
          (Nesting.ofArgs_succ ns x).trans
            (h.plain x (Option.map_eq_none_iff.1 (hx : (ρb.motive x).map _ = none)))
      lifted := fun x =>
        match x with
        | .zero => fun _ _ hx => nomatch hx
        | .succ x => fun y l' hx => by
          obtain ⟨⟨y₀, l₀⟩, hy₀, he⟩ := Option.map_eq_some_iff.1
            (hx : (ρb.motive x).map (Prod.map .succ id) = some (y, l'))
          cases he
          obtain ⟨B₀', hB₀', hL⟩ := h.lifted x y₀ l₀ hy₀
          exact ⟨B₀', hB₀', hL.congr (Nesting.ofArgs_succ ns x).symm rfl rfl rfl⟩ }⟩
  | true, hb => nomatch hb

theorem InstanceArgs.Lifts.instantiates {Γ' Γ : Scope} {ρ : Lifting k Γ' Γ}
    (hρ : ∀ {a} (x : Var Γ a), ρ.motive x = none) :
    {ns : List (Nest Name)} → {Δ : Scope} → {as : InstanceArgs k Γ Δ} → {S : List Nat} →
      {ms : List (Lifting.Result k)} → {Δ' : Scope} → {as' : InstanceArgs k Γ' Δ'} →
      InstanceArgs.Lifts sig v ρ ns as S ms as' → ∀ (S₂ : List Nat) (mv : Nat → Lifting.Result k),
        (∀ i, i < Δ.length → (i ∈ S₂ ↔ i ∈ S)) →
          (∀ j (h₁ : j < S.length) (h₂ : j < ms.length), mv S[j] = ms[j]) →
            ∃ hΔ : Δ' = Δ.lifted S₂,
              Lifting.Instantiates sig v as.toSubst (hΔ ▸ as').toSubst (Lifting.base S₂ mv Δ) ρ
                (Nesting.ofArgs ns)
  | _, _, _, _, _, _, _, .nil, _, _, _, _ =>
    ⟨rfl, {
      ren := fun x => nomatch x
      motive' := hρ
      plain := fun x => nomatch x
      lifted := fun x => nomatch x }⟩
  | _, _, _, _, _, _, _, .lifted (Δ := Δ₀) (S := S) (ms := ms) (m := m) has hB, S₂, mv, hS,
      hlv => by
    have hlen := has.length_eq
    obtain ⟨hΔ, ih⟩ := InstanceArgs.Lifts.instantiates hρ has S₂ mv
      (fun i hi => (hS i (Nat.lt_succ_of_lt hi)).trans
        ⟨fun h => (List.mem_append.1 h).elim id fun h' =>
          absurd (List.mem_singleton.1 h') (Nat.ne_of_lt hi), List.mem_append_left _⟩)
      (fun j h₁ h₂ => by
        have h := hlv j (by rw [List.length_append]; omega) (by rw [List.length_append]; omega)
        rwa [List.getElem_append_left h₁, List.getElem_append_left h₂] at h)
    subst hΔ
    have hl : mv Δ₀.length = m := by
      have h := hlv S.length (by simp) (by simp [hlen])
      simpa [hlen] using h
    subst hl
    exact ih.consLifted hB _
      (decide_eq_true ((hS _ (Nat.lt_succ_self _)).2 (List.mem_append_right _ (.head _))))
  | _, _, _, _, _, _, _, .absent (Δ := Δ₀) has _ hn, S₂, mv, hS, hlv => by
    obtain ⟨hΔ, ih⟩ := InstanceArgs.Lifts.instantiates hρ has S₂ mv
      (fun i hi => hS i (Nat.lt_succ_of_lt hi)) hlv
    subst hΔ
    exact ih.consAbsent (mv Δ₀.length) hn _
      (decide_eq_false fun h => Nat.lt_irrefl _ (has.lt _ ((hS _ (Nat.lt_succ_self _)).1 h)))

theorem Lifting.Instantiates.snocTerm {Γ' Γ Δ' Δ : Scope} {ρ : Lifting k Γ' Γ}
    {ρb : Lifting k Δ' Δ} {ν : Nesting Name Δ} {as : InstanceArgs k Γ Δ}
    {as' : InstanceArgs k Γ' Δ'}
    (h : Lifting.Instantiates sig v as.toSubst as'.toSubst ρb ρ @ν) (t : Term k Γ) :
    Lifting.Instantiates sig v (InstanceArgs.snoc (e := .var) as t).toSubst
      (InstanceArgs.snoc (e := .var) as' (t.rename ρ.ren)).toSubst (ρb.lift (e := .var)) ρ
      (Nesting.lift @ν) where
  ren := fun x =>
    match x with
    | .zero => rfl
    | .succ x => h.ren x
  motive' := h.motive'
  plain := fun x =>
    match x with
    | .zero => fun _ => rfl
    | .succ x => fun hx =>
      h.plain x (Option.map_eq_none_iff.1 (hx : (ρb.motive x).map _ = none))
  lifted := fun x =>
    match x with
    | .zero => fun _ _ hx => nomatch hx
    | .succ x => fun y l hx => by
      obtain ⟨⟨y₀, l₀⟩, hy₀, he⟩ := Option.map_eq_some_iff.1
        (hx : (ρb.motive x).map (Prod.map .succ id) = some (y, l))
      cases he
      exact h.lifted x y₀ l₀ hy₀

theorem Lifting.Instantiates.ofRen {Γ' Γ Δ' Δ Δ₂' : Scope} {θ : Subst k Γ Δ}
    {θ' : Subst k Γ' Δ'} {ρa : Lifting k Δ' Δ} {ρ : Lifting k Γ' Γ} {ν : Nesting Name Δ}
    (h : Lifting.Instantiates sig v θ θ' ρa ρ @ν) {θ₂' : Subst k Γ' Δ₂'} {ρ₂ : Lifting k Δ₂' Δ}
    (β : Ren Δ₂' Δ') (hθ : ∀ {a} (z : Var Δ' a), θ₂' (β z) = θ' z)
    (hr : ∀ {a} (x : Var Δ a), ρ₂.ren x = β (ρa.ren x))
    (hm : ∀ {a} (x : Var Δ a), ρ₂.motive x = (ρa.motive x).map (Prod.map (fun y => β y) id)) :
    Lifting.Instantiates sig v θ θ₂' ρ₂ ρ @ν where
  ren := fun x => by
    rw [hr x, hθ]
    exact h.ren x
  motive' := h.motive'
  plain := fun x hx => h.plain x (Option.map_eq_none_iff.1 ((hm x).symm.trans hx))
  lifted := fun x y l hx => by
    obtain ⟨⟨y₀, l₀⟩, hy₀, he⟩ := Option.map_eq_some_iff.1 ((hm x).symm.trans hx)
    cases he
    obtain ⟨B', hB', hL⟩ := h.lifted x y₀ l₀ hy₀
    exact ⟨B', (hθ y₀).trans hB', hL⟩

/-- The arguments `ā, b̄`, lifted, give an instantiation of the lifting of the parameters under the
parameters that vary, which none of them lifts. -/
theorem Lifting.Instantiates.withVarying {Γ' Γ : Scope} {ρ : Lifting k Γ' Γ} :
    {Δ' Δ : Scope} → {n : Nat} → {ρb : Lifting k Δ' Δ} → {ν : Nesting Name Δ} →
      {as : InstanceArgs k Γ Δ} → {as' : InstanceArgs k Γ' Δ'} →
      Lifting.Instantiates sig v as.toSubst as'.toSubst ρb ρ @ν →
        (bs : Args k Γ (List.replicate n ⟨.zero, .zero⟩)) →
          Lifting.Instantiates sig v (as.withVarying bs).toSubst
            (as'.withVarying (bs.rename ρ.ren)).toSubst (ρb.liftN n) ρ (Nesting.liftN n @ν)
  | _, _, 0, _, _, _, _, h, .nil => h
  | _, _, _ + 1, _, _, _, _, h, .cons B bs => Lifting.Instantiates.withVarying (h.snocTerm B) bs

/-! ## Types of the Block Lifted

An instance of a type of the block lifted, at a position that holds this type, is the motive of
this type at the arguments that vary of the instance and at the term. -/

theorem Term.Lifts.direct_inv {v : Lifting.Variables} {Γ' Γ : Scope} {ρ : Lifting k Γ' Γ}
    {E D : Name} {u : Term k Γ'} {A : Term k Γ} {A' : Term k Γ'} {m : Lifting.Result k}
    (h : Term.Lifts sig v ρ (.direct E) u A A' m) {b : Lifting.BlockMotive k Γ' Γ}
    (hb : ρ.block E = some b) {Δ : Scope} {qs : List Quality} {ls : List (Level k)}
    {ps : List Grade} {as : InstanceArgs k Γ (Δ.extend b.varying)}
    (hA : A = .inst D qs ls ps as) :
    A' = b.motive.motiveAt ((as.varying b.varying).rename ρ.ren) u ∧
      m = ⟨b.level, b.factor, b.ownership⟩ := by
  generalize hn : Nest.direct E = n at h
  cases h with
  | var => cases hn
  | block hD =>
    cases hn
    rw [hb] at hD
    cases hD
    injection hA with _ hΔ _ _ _ _ has
    obtain rfl := Scope.extend_inj _ hΔ
    cases eq_of_heq has
    exact ⟨rfl, rfl⟩
  | inst _ _ hn' => exact absurd hn.symm (hn' E)

/-! ## Motive of the Lifting Itself

The motive that the lifting gives its own type, in a scope renamed, at arguments that vary and at a
term, is the lifting at the uniform parameters renamed, these arguments and this term. -/

theorem TypeDeclaration.liftingBound_motiveAt (decl : TypeDeclaration) (S : List Nat)
    {Γ₂ : Scope} (α : Ren Γ₂ ((decl.uniformScope.lifted S).extend (decl.varying + 1)))
    (N : Name) (qs : List Quality) (ls : List (Level k)) (ps : List Grade)
    (bs : Args k Γ₂ decl.varyingParams) (e : Term k Γ₂) :
    ((Term.inst N qs ls ps (decl.liftingBound S)).rename
        (Ren.liftN 1 (Ren.liftN decl.varyingParams.length α))).motiveAt bs e =
      .inst N qs ls ps
        ((((InstanceArgs.identity _).rename α).uniform (decl.varying + 1)).withVarying
          (bs.snocVarying e)) := by
  rw [Term.motiveAt, Term.instantiate_eq_subst₀]
  simp only [Term.rename, Term.subst₀]
  congr 1
  refine (InstanceArgs.subst₀_subst₀_of (fun _ => rfl) _).trans ?_
  refine (InstanceArgs.subst₀_rename_of (fun _ => rfl) _).trans ?_
  refine (InstanceArgs.withVarying_subst₀ _ _ _).trans ?_
  refine congr (congrArg InstanceArgs.withVarying ?_) ((Args.snocVarying_subst₀ _ _ _).trans ?_)
  · refine (InstanceArgs.subst₀_rename_of (fun _ => rfl) _).trans ?_
    refine (InstanceArgs.subst₀_isVar (α := α) (fun x => ?_) _).trans
      (InstanceArgs.uniform_rename α _ _).symm
    show Val.IsVar (α x) (bs.toSubst₀ (Ren.liftN _ α (x.weakenN _)))
    rw [Ren.liftN_weakenN, Args.toSubst₀_weakenN]
    exact .var _
  · refine congr (congrArg Args.snocVarying ?_) ?_
    · refine (Args.subst₀_rename_of (α := Ren.weaken)
        (σ' := fun y => bs.toSubst₀ (Ren.liftN _ α y)) (fun _ => rfl) _).trans ?_
      rw [← Args.subst₀_rename_of (σ := bs.toSubst₀) (α := Ren.liftN _ α) (fun _ => rfl),
        Args.bound_rename, Args.bound_toSubst₀]
    · show (e.rename (Ren.weakenN _)).subst₀ bs.toSubst₀ = e
      refine (Term.subst₀_rename_of (α := Ren.weakenN _) (σ' := fun y => .var y)
        (fun y => Args.toSubst₀_weakenN bs y) e).trans ?_
      exact Term.subst₀_id e

theorem TypeDeclaration.liftingBound_substLevels {k' : Nat} (ls' : Fin k → Level k')
    (decl : TypeDeclaration) (S : List Nat) :
    (decl.liftingBound (k := k) S).substLevels ls' = decl.liftingBound S := by
  rw [TypeDeclaration.liftingBound, TypeDeclaration.liftingBound]
  erw [InstanceArgs.withVarying_substLevels, InstanceArgs.substLevels_rename]
  congr 1
  · congr 1
    exact (InstanceArgs.uniform_substLevels ls' (decl.varying + 1) _).symm.trans
      (congrArg (InstanceArgs.uniform (decl.varying + 1)) (InstanceArgs.identity_substLevels ls' _))
  · erw [Args.snocVarying_substLevels, Args.substLevels_rename, Args.bound_substLevels]
    rfl

/-! ## Results of the Destructors of a Lifting

The result of a destructor of a lifting at an instance is the result of the destructor that it
lifts, lifted at the observation of the term. -/

theorem Term.substLevels_subst_cast {k' : Nat} {Γ Δ : Scope} {n m : Nat} (h : n = m)
    (ls' : Fin k → Level k') (θ : Subst k' Γ Δ) (B : Term k (Δ.extend n)) :
    ((h ▸ B : Term k (Δ.extend m)).substLevels ls').subst (Subst.liftN m θ) =
      (h ▸ (B.substLevels ls').subst (Subst.liftN n θ) : Term k' (Γ.extend m)) := by
  subst h
  rfl

/-- Takes two signatures, since the declaration lifts the result in the signature `sig₁` before the
lifting, while the arguments of the instance are lifted in the whole signature `sig`. -/
theorem TypeDeclaration.Lifts.result {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {S : List Nat}
    {ns : List Name}
    {body : decl.LiftingBody S ns}
    {sig₁ : Signature} (hsig : sig.Distinct) (hT : sig.HasCodataType D decl T)
    (hL : decl.Lifts sig₁ D S body)
    {Γ' Γ : Scope} {ρ : Lifting k Γ' Γ} (hρ : ∀ {a} (x : Var Γ a), ρ.motive x = none)
    {qs : List Quality} {ls : List (Level k)} {ms : List (Lifting.Result k)} {ps : List Grade}
    (hI : decl.AsMany qs ls ps)
    {nsA : List (Nest Name)} {as : InstanceArgs k Γ decl.uniformScope}
    {as' : InstanceArgs k Γ' (decl.uniformScope.lifted S)}
    (has : InstanceArgs.Lifts sig v ρ nsA as S ms as')
    (bs : Args k Γ (List.replicate decl.varying ⟨.zero, .zero⟩)) (t : Term k Γ) {d : Name}
    {p q ς : Grade} {ps₁ : List Parameter} {Ξ : Scope} {Θ : Telescope decl.levels Ξ ps₁}
    {B : Term decl.levels (Ξ.extend ps₁.length)} {ψ : ResultOwnership Grade ps₁.length}
    (hd : Destructors.Pos d p q ς (T.body hI.inst) Ξ Θ B ψ)
    {p' q' ς' : Grade}
    {ps₁' : List Parameter} {Ξ' : Scope} {Θ' : Telescope (decl.levels + S.length) Ξ' ps₁'}
    {B' : Term (decl.levels + S.length) (Ξ'.extend ps₁'.length)}
    {ψ' : ResultOwnership Grade ps₁'.length}
    (hd' : Destructors.Pos d p' q' ς'
      (body (hI.lifting v has.length_eq).inst) Ξ' Θ' B' ψ')
    (o' : Name → (ps' : List Parameter) → Term k (Γ'.extend ps'.length)) :
    ∃ (m : Lifting.Result k) (hps : ps₁' = ps₁.map (Parameter.scale (v.recursion * m.factor)))
      (ρ₁ : Lifting k Ξ' (decl.uniformScope.extend (decl.varying + 1)))
      (e₀ : Term k (Ξ'.extend ps₁.length))
      (A₀ : Term k (Scope.extend (decl.uniformScope.extend (decl.varying + 1)) ps₁.length))
      (A₀' : Term k (Ξ'.extend ps₁.length)),
      Term.Lifts sig₁ v (ρ₁.liftN ps₁.length) (B.blockNest decl.names) e₀ A₀ A₀' m ∧
      (∃ β : Ren Ξ' ((decl.uniformScope.lifted S).extend (decl.varying + 1)),
        (∀ {a} (z : Var ((decl.uniformScope.lifted S).extend (decl.varying + 1)) a),
          hd'.obsSubst o' (as'.withVarying ((bs.rename ρ.ren).snocVarying
            (t.rename ρ.ren))).toSubst (β z) =
          (as'.withVarying ((bs.rename ρ.ren).snocVarying (t.rename ρ.ren))).toSubst z) ∧
        ∀ E, ρ₁.block E =
          ((decl.liftingScope D S (hI.lifting v has.length_eq).inst).block E).map fun b =>
            (b.rename β).substLevels
              ((ls ++ ms.map (·.level)).getFin (hI.length_lifted has.length_eq))) ∧
      Lifting.Instantiates sig v (as.withVarying (bs.snocVarying t)).toSubst
        (hd'.obsSubst o' (as'.withVarying ((bs.rename ρ.ren).snocVarying
          (t.rename ρ.ren))).toSubst) ρ₁ ρ
        (Nesting.liftN (decl.varying + 1) (Nesting.ofArgs nsA)) ∧
      (hps ▸ (Θ'.substLevels
            ((ls ++ ms.map (·.level)).getFin (hI.length_lifted has.length_eq))).subst
          (hd'.obsSubst o' (as'.withVarying ((bs.rename ρ.ren).snocVarying
            (t.rename ρ.ren))).toSubst) :
        Telescope k Γ' (ps₁.map (Parameter.scale (v.recursion * m.factor)))) =
        (((Θ.substLevels hI.levelSubst).subst
          (hd.obsSubstOf D qs ls ps (as.withVarying bs) t)).rename
            ρ.ren).scale (v.recursion * m.factor) ∧
      A₀.nest (fun _ => none)
          (Nesting.liftN ps₁.length (Nesting.liftN (decl.varying + 1) (Nesting.ofArgs nsA))) =
        B.nest (fun _ => none)
          (Nesting.liftN ps₁.length (hd.nesting (Nesting.liftN decl.varying
            (Nesting.ofArgs nsA)))) ∧
      (∃ β : Subst (decl.levels + S.length) (decl.uniformScope.extend (decl.varying + 1)) Ξ,
        A₀ = ((B.substLevels (Level.lifted S.length)).subst (Subst.liftN ps₁.length β)).substLevels
          ((ls ++ ms.map (·.level)).getFin (hI.length_lifted has.length_eq)) ∧
        ∀ {α : Type} (ν : Nesting α decl.uniformScope),
          Subst.Nests β (hd.nesting (Nesting.liftN decl.varying ν))
            (Nesting.liftN (decl.varying + 1) ν)) ∧
      e₀.subst (Subst.liftN ps₁.length
          (hd'.obsSubst o' (as'.withVarying ((bs.rename ρ.ren).snocVarying
            (t.rename ρ.ren))).toSubst)) =
        (t.observation D qs ls ps (as.withVarying bs) d ps₁).rename (Ren.liftN ps₁.length ρ.ren) ∧
      A₀.subst (Subst.liftN ps₁.length (as.withVarying (bs.snocVarying t)).toSubst) =
        (B.substLevels hI.levelSubst).subst
          (Subst.liftN ps₁.length (hd.obsSubstOf D qs ls ps (as.withVarying bs) t)) ∧
      A₀'.subst (Subst.liftN ps₁.length
          (hd'.obsSubst o' (as'.withVarying ((bs.rename ρ.ren).snocVarying
            (t.rename ρ.ren))).toSubst)) =
        (((congrArg List.length hps).trans (List.length_map _)) ▸
          (B'.substLevels ((ls ++ ms.map (·.level)).getFin (hI.length_lifted has.length_eq))).subst
            (Subst.liftN ps₁'.length
              (hd'.obsSubst o' (as'.withVarying ((bs.rename ρ.ren).snocVarying
                (t.rename ρ.ren))).toSubst))) := by
  obtain ⟨T₀, hT₀, hn₀, hb⟩ := hL
  cases eq_of_heq (hsig.hasCodataType_unique ⟨hT.1, hT₀, hn₀⟩ hT).2
  have hb' := hb (hI.lifting v has.length_eq).inst
  rw [hI.liftingVariables_inst v has.length_eq,
    hI.lifted_inst (hI.lifting v has.length_eq)] at hb'
  obtain ⟨m, hps, ρ₁, β, hr, hm, ho, hΘ, hL₀, hbl⟩ :=
    hb'.pos (hsig.destructors_nodup hT) (hd.substLevels (Level.lifted S.length)) hd'
  rw [Term.blockNest_substLevels] at hL₀
  subst hps
  cases (hΘ : Θ' = _)
  obtain ⟨_, hI₀⟩ := has.instantiates hρ S
    (fun i => (decl.liftingMotive S (hI.lifting v has.length_eq).inst i).substLevels
      ((ls ++ ms.map (·.level)).getFin (hI.length_lifted has.length_eq)))
    (fun _ _ => Iff.rfl)
    (fun j h₁ h₂ => TypeDeclaration.liftingMotive_inst has.nodup hI has.length_eq j h₁ h₂)
  have hIs : Lifting.Instantiates sig v (as.withVarying (bs.snocVarying t)).toSubst
      (hd'.obsSubst o' (as'.withVarying ((bs.rename ρ.ren).snocVarying (t.rename ρ.ren))).toSubst)
      (ρ₁.substLevels ((ls ++ ms.map (·.level)).getFin (hI.length_lifted has.length_eq))) ρ
      (Nesting.liftN (decl.varying + 1) (Nesting.ofArgs nsA)) := by
    have h₁ := hI₀.withVarying (bs.snocVarying t)
    rw [Args.snocVarying_rename, ← Lifting.base_substLevels, ← Lifting.substLevels_liftN] at h₁
    exact h₁.ofRen (fun z => β z) (fun z => ho _ _ z) (fun x => hr x) (fun x => by
      show (ρ₁.motive x).map _ =
        ((((Lifting.base S _ decl.uniformScope).liftN (decl.varying + 1)).motive x).map _).map _
      rw [hm x]
      unfold TypeDeclaration.liftingScope TypeDeclaration.liftingUniform
      cases ((Lifting.base S _ decl.uniformScope).liftN (decl.varying + 1)).motive x <;> rfl)
  have parameters_at_instance :
      (((InstanceArgs.identity (k := decl.levels + S.length) decl.scope).rename
        (Ren.weakenTop decl.varying)).substLevels
          ((ls ++ ms.map (·.level)).getFin (hI.length_lifted has.length_eq))).subst
      (as.withVarying (bs.snocVarying t)).toSubst = as.withVarying bs := by
    rw [InstanceArgs.substLevels_rename, InstanceArgs.identity_substLevels]
    exact (InstanceArgs.subst_rename_of (α := Ren.weakenTop decl.varying)
      (θ' := (as.withVarying bs).toSubst)
      (fun x => InstanceArgs.toSubst_snocVarying_weakenTop as bs t x) _).trans
        (InstanceArgs.identity_subst_toSubst _)
  have hobs : ∀ d' ps',
      ((decl.liftedObservation D S.length hI.inst d' ps').substLevels
          ((ls ++ ms.map (·.level)).getFin (hI.length_lifted has.length_eq))).subst
        (Subst.liftN ps'.length (as.withVarying (bs.snocVarying t)).toSubst) =
      t.observation D qs ls ps (as.withVarying bs) d' ps' := fun d' ps' => by
    have e_l : (List.ofFn (Level.lifted (k := decl.levels) S.length)).map
        (Level.subst ((ls ++ ms.map (·.level)).getFin (hI.length_lifted has.length_eq))) = ls :=
      (List.map_ofFn ..).trans
        ((congrArg List.ofFn
            (Level.lifted_subst ls (ms.map fun m : Lifting.Result k => m.level) hI.levels
              (hI.length_lifted has.length_eq))).trans
          (List.ofFn_getFin ls hI.levels))
    show ((Term.observation D (List.ofFn (qs.getFin hI.sorts)) (List.ofFn (Level.lifted S.length))
      (List.ofFn (ps.getFin hI.grades))
      ((InstanceArgs.identity decl.scope).rename (Ren.weakenTop decl.varying))
      (.var₀ (Var.top decl.varying)) d' ps').substLevels _).subst _ = _
    rw [Term.observation_substLevels, Term.observation_subst, parameters_at_instance, e_l,
      List.ofFn_getFin, List.ofFn_getFin]
    exact congrArg (fun u => Term.observation D qs ls ps (as.withVarying bs) u d' ps')
      (InstanceArgs.toSubst_snocVarying_top as bs t)
  have hθ₀ : ∀ {a} (y : Var decl.scope a),
      ((((InstanceArgs.identity (k := decl.levels + S.length) decl.scope).rename
          (Ren.weakenTop decl.varying)).toSubst y).substLevels
            ((ls ++ ms.map (·.level)).getFin (hI.length_lifted has.length_eq))).subst
        (Subst.liftN a.params.length (as.withVarying (bs.snocVarying t)).toSubst) =
      (as.withVarying bs).toSubst y := fun y => by
    rw [InstanceArgs.toSubst_substLevels, InstanceArgs.toSubst_subst, parameters_at_instance]
  have hσ : ∀ {a} (x : Var Ξ a),
      ((hd.obsSubst (decl.liftedObservation D S.length hI.inst)
          ((InstanceArgs.identity decl.scope).rename
            (Ren.weakenTop decl.varying)).toSubst x).substLevels
          ((ls ++ ms.map (·.level)).getFin (hI.length_lifted has.length_eq))).subst
        (Subst.liftN a.params.length (as.withVarying (bs.snocVarying t)).toSubst) =
      hd.obsSubstOf D qs ls ps (as.withVarying bs) t x := fun x => by
    have e₁ := hd.obsSubst_substLevels
      ((ls ++ ms.map (·.level)).getFin (hI.length_lifted has.length_eq))
      (o := decl.liftedObservation D S.length hI.inst)
      (o' := fun d' ps' => (decl.liftedObservation D S.length hI.inst d'
        ps').substLevels ((ls ++ ms.map (·.level)).getFin (hI.length_lifted has.length_eq)))
      (fun _ _ => rfl)
      (θ := ((InstanceArgs.identity decl.scope).rename (Ren.weakenTop decl.varying)).toSubst)
      (θ' := fun y => (((InstanceArgs.identity decl.scope).rename
        (Ren.weakenTop decl.varying)).toSubst
        y).substLevels ((ls ++ ms.map (·.level)).getFin (hI.length_lifted has.length_eq)))
      (fun _ => rfl) x
    rw [e₁]
    exact hd.obsSubst_subst (as.withVarying (bs.snocVarying t)).toSubst hobs (fun y => hθ₀ y) x
  have result_lifted_at_instance := (hL₀.congr rfl rfl
    (Term.subst_congr (Subst.liftN_congr ps₁.length fun x =>
      hd.obsSubst_posSubstLevels (Level.lifted S.length) _ _ x) _) rfl).substLevels
    ((ls ++ ms.map (·.level)).getFin (hI.length_lifted has.length_eq))
  rw [Lifting.substLevels_liftN] at result_lifted_at_instance
  have hN : ∀ {α : Type} (ν : Nesting α decl.uniformScope), Subst.Nests
      (hd.obsSubst (decl.liftedObservation D S.length hI.inst)
        ((InstanceArgs.identity decl.scope).rename (Ren.weakenTop decl.varying)).toSubst)
      (hd.nesting (Nesting.liftN decl.varying ν)) (Nesting.liftN (decl.varying + 1) ν) := fun ν =>
    Destructors.Pos.nests (o := decl.liftedObservation D S.length hI.inst)
      (ν' := Nesting.liftN (decl.varying + 1) ν) (fun _ _ => ⟨_, _, _, _, _, _, _, _, _, rfl⟩) hd
      (θ := ((InstanceArgs.identity decl.scope).rename (Ren.weakenTop decl.varying)).toSubst)
      (ν := Nesting.liftN decl.varying ν) fun x =>
        .inr ⟨Ren.weakenTop decl.varying x, Args.bound _,
          InstanceArgs.identity_rename_toSubst (Ren.weakenTop decl.varying) x,
          Nesting.liftN_weakenTop decl.varying ν x⟩
  refine ⟨m.substLevels ((ls ++ ms.map (·.level)).getFin (hI.length_lifted has.length_eq)),
    rfl, _, _, _, _, result_lifted_at_instance,
    ⟨β, fun z => ho _ _ z, fun E => by
      show ((ρ₁.block E).map _) = _
      rw [hbl E, Option.map_map]
      rfl⟩, hIs, ?_, ?_, ⟨_, rfl, hN⟩, ?_, ?_, ?_⟩
  · refine (?_ : ∀ θ' : Subst k Γ' Ξ',
      (∀ {a} (x : Var (decl.uniformScope.extend (decl.varying + 1)) a), θ' (ρ₁.ren x) =
        ((as.withVarying (bs.snocVarying t)).toSubst x).rename
          (Ren.liftN a.params.length ρ.ren)) → Telescope.subst θ' _ = _) _ hIs.ren
    intro θ' hθ'
    rw [Telescope.subst_congr (fun x =>
        hd.obsSubst_posSubstLevels (Level.lifted S.length) _ _ x) (Θ.substLevels _),
      Telescope.scale_substLevels, Telescope.scale_subst, Telescope.substLevels_rename,
      (Telescope.subst_rename_of (fun _ => rfl) _).trans
        (Telescope.rename_subst_of (fun x => (hθ' x).symm) _).symm,
      Telescope.substLevels_subst_of
        (ls' := (ls ++ ms.map (·.level)).getFin (hI.length_lifted has.length_eq))
        (θ' := fun x =>
          (hd.obsSubst (decl.liftedObservation D S.length hI.inst)
            ((InstanceArgs.identity decl.scope).rename
              (Ren.weakenTop decl.varying)).toSubst x).substLevels
            ((ls ++ ms.map (·.level)).getFin (hI.length_lifted has.length_eq)))
        (fun _ => rfl),
      Telescope.subst_subst_of hσ, Telescope.substLevels_substLevels,
      Level.lifted_subst ls (ms.map fun m : Lifting.Result k => m.level) hI.levels
        (hI.length_lifted has.length_eq)]
    rfl
  · rw [Term.nest_substLevels,
      Term.nest_subst_of (Subst.Nests.liftN ps₁.length (@hN _ (Nesting.ofArgs nsA))),
      Term.nest_substLevels]
  · rw [Term.substLevels_rename]
    exact (hIs.subst_rename ps₁.length _).trans (congrArg (Term.rename _) (hobs d ps₁))
  · rw [Term.substLevels_subst_of
        (ls' := (ls ++ ms.map (·.level)).getFin (hI.length_lifted has.length_eq))
        (θ' := Subst.liftN ps₁.length fun x =>
          (hd.obsSubst (decl.liftedObservation D S.length hI.inst)
            ((InstanceArgs.identity decl.scope).rename
              (Ren.weakenTop decl.varying)).toSubst x).substLevels
            ((ls ++ ms.map (·.level)).getFin (hI.length_lifted has.length_eq)))
        (Subst.liftN_substLevels_of ps₁.length fun _ => rfl),
      Term.subst_subst_of (Subst.liftN_subst_of ps₁.length hσ), Term.substLevels_substLevels,
      Level.lifted_subst ls (ms.map fun m : Lifting.Result k => m.level) hI.levels
        (hI.length_lifted has.length_eq)]
  · exact Term.substLevels_subst_cast _ _ _ B'

/-- A type lifted at a position of a type `E` of the block is an instance of a declared type, whose
arguments that vary are those of the motive that the lifting gives `E`. -/
theorem Term.Lifts.direct_scope {Γ' Γ : Scope} {ρ : Lifting k Γ' Γ} {E : Name}
    {u : Term k Γ'} {A : Term k Γ} {A' : Term k Γ'} {m : Lifting.Result k}
    (h : Term.Lifts sig v ρ (.direct E) u A A' m) :
    ∃ (b : Lifting.BlockMotive k Γ' Γ) (Δ : Scope) (D : Name) (qs : List Quality)
      (ls : List (Level k)) (ps : List Grade) (as : InstanceArgs k Γ (Δ.extend b.varying)),
      ρ.block E = some b ∧ A = .inst D qs ls ps as := by
  generalize hn : Nest.direct E = n at h
  cases h with
  | var => cases hn
  | block hD =>
    cases hn
    exact ⟨_, _, _, _, _, _, _, hD, rfl⟩
  | inst _ _ hn' => exact absurd hn.symm (hn' E)

/-- The declared result of a destructor of a codata type, recursive to this type, is an instance of
it at arguments of its scope, whose arguments that vary the lifting of the type reads. -/
theorem TypeDeclaration.Lifts.result_direct {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {S : List Nat}
    {ns : List Name} {body : decl.LiftingBody S ns} {sig₁ : Signature} (hsig : sig.Distinct)
    (hT : sig.HasCodataType D decl T) (hL : decl.Lifts sig₁ D S body) {qs : List Quality}
    {ls : List (Level k)} {ps : List Grade} (hI : decl.AsMany qs ls ps)
    {ms : List (Lifting.Result k)} (hm : ms.length = S.length) {d : Name} {p q ς : Grade}
    {ps₁ : List Parameter} {Ξ : Scope} {Θ : Telescope decl.levels Ξ ps₁}
    {B : Term decl.levels (Ξ.extend ps₁.length)} {ψ : ResultOwnership Grade ps₁.length}
    (hd : Destructors.Pos d p q ς (T.body hI.inst) Ξ Θ B ψ)
    (hB : B.blockNest decl.names = .direct D) {p' q' ς' : Grade} {ps₁' : List Parameter}
    {Ξ' : Scope} {Θ' : Telescope (decl.levels + S.length) Ξ' ps₁'}
    {B' : Term (decl.levels + S.length) (Ξ'.extend ps₁'.length)}
    {ψ' : ResultOwnership Grade ps₁'.length}
    (hd' : Destructors.Pos d p' q' ς' (body (hI.lifting v hm).inst) Ξ' Θ' B' ψ') :
    ∃ (Δ : Scope) (qs' : List Quality) (ls' : List (Level decl.levels)) (ps' : List Grade)
      (bs : InstanceArgs decl.levels (Ξ.extend ps₁.length) (Δ.extend decl.varying)),
      B = .inst D qs' ls' ps' bs := by
  obtain ⟨T₀, hT₀, hn₀, hb⟩ := hL
  cases eq_of_heq (hsig.hasCodataType_unique ⟨hT.1, hT₀, hn₀⟩ hT).2
  have hb' := hb (hI.lifting v hm).inst
  rw [hI.liftingVariables_inst v hm, hI.lifted_inst (hI.lifting v hm)] at hb'
  obtain ⟨_, _, ρ₁, _, -, -, -, -, hL₀, hbl⟩ :=
    hb'.pos (hsig.destructors_nodup hT) (hd.substLevels (Level.lifted S.length)) hd'
  rw [Term.blockNest_substLevels, hB] at hL₀
  obtain ⟨-, qs', ls', ps', Δ₀, bs₀, rfl⟩ := Term.blockNest_direct_inv B hB
  obtain ⟨b, Δ, _, _, _, _, as, hbD, hA⟩ := hL₀.direct_scope
  injection hA with _ hΔ
  rw [Lifting.liftN_block] at hbD
  have hv := hbl D
  cases hρ : ρ₁.block D with
  | none => rw [hρ] at hbD; cases hbD
  | some b₀ =>
    rw [hρ] at hbD hv
    cases hbD
    simp only [TypeDeclaration.liftingScope, ↓reduceIte, Option.map_some,
      Option.some.injEq] at hv
    rw [hv] at hΔ
    subst hΔ
    exact ⟨_, _, _, _, bs₀, rfl⟩

/-- The result of a destructor of a lifting at an instance.
RFC: `\mathsf{inst}_{\uparrow}` -/
theorem TypeDeclaration.Lifts.observation {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {S : List Nat}
    {ns : List Name}
    {body : decl.LiftingBody S ns}
    (hsig : sig.Distinct) (hT : sig.HasCodataType D decl T) (hL : decl.Lifts sig D S body)
    {Γ' Γ : Scope} {ρ : Lifting k Γ' Γ} (hρ : ∀ {a} (x : Var Γ a), ρ.motive x = none)
    {qs : List Quality} {ls : List (Level k)} {ms : List (Lifting.Result k)} {ps : List Grade}
    (hI : decl.AsMany qs ls ps)
    {nsA : List (Nest Name)} {as : InstanceArgs k Γ decl.uniformScope}
    {as' : InstanceArgs k Γ' (decl.uniformScope.lifted S)}
    (has : InstanceArgs.Lifts sig v ρ nsA as S ms as')
    (bs : Args k Γ (List.replicate decl.varying ⟨.zero, .zero⟩)) (t : Term k Γ) {d : Name}
    {p q ς : Grade} {ps₁ : List Parameter} {Ξ : Scope} {Θ : Telescope decl.levels Ξ ps₁}
    {B : Term decl.levels (Ξ.extend ps₁.length)} {ψ : ResultOwnership Grade ps₁.length}
    (hd : Destructors.Pos d p q ς (T.body hI.inst) Ξ Θ B ψ) (hP : B.blockNest decl.names = .plain)
    {p' q' ς' : Grade}
    {ps₁' : List Parameter} {Ξ' : Scope} {Θ' : Telescope (decl.levels + S.length) Ξ' ps₁'}
    {B' : Term (decl.levels + S.length) (Ξ'.extend ps₁'.length)}
    {ψ' : ResultOwnership Grade ps₁'.length}
    (hd' : Destructors.Pos d p' q' ς'
      (body (hI.lifting v has.length_eq).inst) Ξ' Θ' B' ψ')
    (o' : Name → (ps' : List Parameter) → Term k (Γ'.extend ps'.length)) :
    ∃ (m : Lifting.Result k) (hps : ps₁' = ps₁.map (Parameter.scale (v.recursion * m.factor))),
      (hps ▸ (Θ'.substLevels
            ((ls ++ ms.map (·.level)).getFin (hI.length_lifted has.length_eq))).subst
          (hd'.obsSubst o' (as'.withVarying ((bs.rename ρ.ren).snocVarying
            (t.rename ρ.ren))).toSubst) :
        Telescope k Γ' (ps₁.map (Parameter.scale (v.recursion * m.factor)))) =
        (((Θ.substLevels hI.levelSubst).subst
          (hd.obsSubstOf D qs ls ps (as.withVarying bs) t)).rename
            ρ.ren).scale (v.recursion * m.factor) ∧
      Term.Lifts sig v (ρ.liftN ps₁.length)
        (B.nest (fun _ => none)
          (Nesting.liftN ps₁.length (hd.nesting (Nesting.liftN decl.varying (Nesting.ofArgs nsA)))))
        ((t.observation D qs ls ps (as.withVarying bs) d ps₁).rename (Ren.liftN ps₁.length ρ.ren))
        ((B.substLevels hI.levelSubst).subst
          (Subst.liftN ps₁.length (hd.obsSubstOf D qs ls ps (as.withVarying bs) t)))
        (((congrArg List.length hps).trans (List.length_map _)) ▸
          (B'.substLevels ((ls ++ ms.map (·.level)).getFin (hI.length_lifted has.length_eq))).subst
            (Subst.liftN ps₁'.length
              (hd'.obsSubst o' (as'.withVarying ((bs.rename ρ.ren).snocVarying
                (t.rename ρ.ren))).toSubst)))
        m := by
  obtain ⟨m, hps, _, _, _, _, hL₁, -, hIs, hΘ, h₁, -, h₂, h₃, h₄⟩ :=
    hL.result hsig hT hρ hI has bs t hd hd' o'
  rw [hP] at hL₁
  exact ⟨m, hps, hΘ, (hL₁.instantiate rfl (hIs.liftN ps₁.length)).congr h₁ h₂ h₃ h₄⟩

/-- The result of a recursive destructor of a lifting at an instance is the lifting itself, at the
arguments that vary of the result of the destructor that it lifts and at the observation of the
term. -/
theorem TypeDeclaration.Lifts.observation_direct {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {S : List Nat}
    {ns : List Name} {body : decl.LiftingBody S ns}
    (hsig : sig.Distinct) (hT : sig.HasCodataType D decl T) (hL : decl.Lifts sig D S body)
    {Γ' Γ : Scope} {ρ : Lifting k Γ' Γ} (hρ : ∀ {a} (x : Var Γ a), ρ.motive x = none)
    {qs : List Quality} {ls : List (Level k)} {ms : List (Lifting.Result k)} {ps : List Grade}
    (hI : decl.AsMany qs ls ps)
    {nsA : List (Nest Name)} {as : InstanceArgs k Γ decl.uniformScope}
    {as' : InstanceArgs k Γ' (decl.uniformScope.lifted S)}
    (has : InstanceArgs.Lifts sig v ρ nsA as S ms as')
    (bs : Args k Γ (List.replicate decl.varying ⟨.zero, .zero⟩)) (t : Term k Γ) {d : Name}
    {p q ς : Grade} {ps₁ : List Parameter} {Ξ : Scope} {Θ : Telescope decl.levels Ξ ps₁}
    {B : Term decl.levels (Ξ.extend ps₁.length)} {ψ : ResultOwnership Grade ps₁.length}
    (hd : Destructors.Pos d p q ς (T.body hI.inst) Ξ Θ B ψ)
    (hB : B.blockNest decl.names = .direct D) {p' q' ς' : Grade}
    {ps₁' : List Parameter} {Ξ' : Scope} {Θ' : Telescope (decl.levels + S.length) Ξ' ps₁'}
    {B' : Term (decl.levels + S.length) (Ξ'.extend ps₁'.length)}
    {ψ' : ResultOwnership Grade ps₁'.length}
    (hd' : Destructors.Pos d p' q' ς'
      (body (hI.lifting v has.length_eq).inst) Ξ' Θ' B' ψ')
    (o' : Name → (ps' : List Parameter) → Term k (Γ'.extend ps'.length)) :
    ∃ (m : Lifting.Result k) (hps : ps₁' = ps₁.map (Parameter.scale (v.recursion * m.factor))),
      (hps ▸ (Θ'.substLevels
            ((ls ++ ms.map (·.level)).getFin (hI.length_lifted has.length_eq))).subst
          (hd'.obsSubst o' (as'.withVarying ((bs.rename ρ.ren).snocVarying
            (t.rename ρ.ren))).toSubst) :
        Telescope k Γ' (ps₁.map (Parameter.scale (v.recursion * m.factor)))) =
        (((Θ.substLevels hI.levelSubst).subst
          (hd.obsSubstOf D qs ls ps (as.withVarying bs) t)).rename
            ρ.ren).scale (v.recursion * m.factor) ∧
      ∀ {Δ : Scope} {qs' : List Quality} {ls' : List (Level k)} {ps' : List Grade}
        (bsB : InstanceArgs k (Γ.extend ps₁.length) (Δ.extend decl.varying)),
        (B.substLevels hI.levelSubst).subst
            (Subst.liftN ps₁.length (hd.obsSubstOf D qs ls ps (as.withVarying bs) t)) =
          .inst D qs' ls' ps' bsB →
        (((congrArg List.length hps).trans (List.length_map _)) ▸
          (B'.substLevels ((ls ++ ms.map (·.level)).getFin (hI.length_lifted has.length_eq))).subst
            (Subst.liftN ps₁'.length
              (hd'.obsSubst o' (as'.withVarying ((bs.rename ρ.ren).snocVarying
                (t.rename ρ.ren))).toSubst)) : Term k (Γ'.extend ps₁.length)) =
          .inst (Lifting.name D S) (qs ++ [v.quality]) (ls ++ ms.map (·.level)) (v.grades ps ms)
            ((as'.rename (Ren.weakenN ps₁.length)).withVarying
              (((bsB.varying decl.varying).rename (Ren.liftN ps₁.length ρ.ren)).snocVarying
                ((t.observation D qs ls ps (as.withVarying bs) d ps₁).rename
                  (Ren.liftN ps₁.length ρ.ren)))) := by
  obtain ⟨m, hps, ρ₁, e₀, A₀, A₀', hL₁, ⟨β, hβ, hbl⟩, hIs, hΘ, -, ⟨β₂, hA₀def, -⟩, he₀, hA₀,
    hA₀'⟩ := hL.result hsig hT hρ hI has bs t hd hd' o'
  refine ⟨m, hps, hΘ, fun {Δ qs' ls' ps'} bsB hbsB => ?_⟩
  rw [hB] at hL₁
  rw [← hA₀']
  obtain ⟨b, Δ₀, _, qs₀, ls₀, ps₀, as₀, hbD, rfl⟩ := hL₁.direct_scope
  obtain ⟨rfl, -⟩ := hL₁.direct_inv hbD rfl
  rw [Lifting.liftN_block, hbl] at hbD
  simp only [TypeDeclaration.liftingScope, ↓reduceIte, Option.map_some, Option.some.injEq] at hbD
  subst hbD
  dsimp only [Lifting.BlockMotive.substLevels, Lifting.BlockMotive.rename,
    TypeDeclaration.liftingBlock]
  rw [Term.substLevels_rename, Term.rename_rename_of (α₃ := Ren.liftN 1 (Ren.liftN _ fun x =>
      Ren.weakenN ps₁.length (β x))) (Ren.liftN_comp_of 1 (Ren.liftN_comp_of _ fun _ => rfl)),
    Lifting.liftN_ren]
  erw [Term.substLevels, TypeDeclaration.liftingBound_substLevels,
    decl.liftingBound_motiveAt S (fun x => Ren.weakenN ps₁.length (β x))]
  have hU : ((InstanceArgs.identity ((decl.uniformScope.lifted S).extend (decl.varying + 1))).rename
      (fun x => Ren.weakenN ps₁.length (β x))).subst (Subst.liftN ps₁.length
        (hd'.obsSubst o' (as'.withVarying ((bs.rename ρ.ren).snocVarying
          (t.rename ρ.ren))).toSubst)) =
      (as'.withVarying ((bs.rename ρ.ren).snocVarying (t.rename ρ.ren))).rename
        (Ren.weakenN ps₁.length) := by
    refine (InstanceArgs.subst_rename_of (θ' := ((as'.withVarying ((bs.rename ρ.ren).snocVarying
        (t.rename ρ.ren))).rename (Ren.weakenN ps₁.length)).toSubst) (fun x => ?_) _).trans
      (InstanceArgs.identity_subst_toSubst _)
    refine (Subst.liftN_weakenN ps₁.length _ (β x)).trans ?_
    rw [hβ, InstanceArgs.toSubst_rename]
  have hA := hA₀.trans hbsB
  simp only [Term.subst] at hA ⊢
  obtain ⟨hΔ, -, -, -, -, has₀⟩ := Term.inst.inj hA
  obtain rfl := Scope.extend_inj _ hΔ
  have hX : ((as₀.varying decl.varying).rename (Ren.liftN ps₁.length ρ₁.ren)).subst
      (Subst.liftN ps₁.length (hd'.obsSubst o' (as'.withVarying ((bs.rename ρ.ren).snocVarying
        (t.rename ρ.ren))).toSubst)) =
      (bsB.varying decl.varying).rename (Ren.liftN ps₁.length ρ.ren) := by
    rw [(Args.subst_rename_of (fun _ => rfl) _).trans (Args.rename_subst_of
      (fun x => (Subst.liftN_rename_comm_of ps₁.length hIs.ren x).symm) _).symm]
    exact congrArg _ ((InstanceArgs.varying_subst (n := decl.varying) _ as₀).symm.trans
      (congrArg _ (eq_of_heq has₀)))
  congr 1
  · exact List.ofFn_getFin _ (hI.lifting v has.length_eq).sorts
  · rw [List.map_ofFn]
    exact List.ofFn_getFin _ (hI.length_lifted has.length_eq)
  · exact List.ofFn_getFin _ (hI.lifting v has.length_eq).grades
  · rw [InstanceArgs.withVarying_subst, Args.snocVarying_subst, he₀, hX]
    erw [← InstanceArgs.uniform_subst, hU, InstanceArgs.uniform_rename,
      InstanceArgs.uniform_withVarying]

/-- The destructor of a lifting that lifts a recursive destructor is recursive to the lifting. -/
theorem TypeDeclaration.Lifts.blockNest_direct {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {S : List Nat}
    {ns : List Name} {body : decl.LiftingBody S ns} {sig₁ : Signature} (hsig : sig.Distinct)
    (hT : sig.HasCodataType D decl T) (hL : decl.Lifts sig₁ D S body)
    (I : Instance (decl.sorts + 1) (decl.liftingGrades S)) {d : Name} {p q ς : Grade}
    {ps₁ : List Parameter} {Ξ : Scope} {Θ : Telescope decl.levels Ξ ps₁}
    {B : Term decl.levels (Ξ.extend ps₁.length)} {ψ : ResultOwnership Grade ps₁.length}
    (hd : Destructors.Pos d p q ς (T.body I.lifted) Ξ Θ B ψ)
    (hB : B.blockNest decl.names = .direct D) {p' q' ς' : Grade} {ps₁' : List Parameter}
    {Ξ' : Scope} {Θ' : Telescope (decl.levels + S.length) Ξ' ps₁'}
    {B' : Term (decl.levels + S.length) (Ξ'.extend ps₁'.length)}
    {ψ' : ResultOwnership Grade ps₁'.length}
    (hd' : Destructors.Pos d p' q' ς' (body I) Ξ' Θ' B' ψ') :
    B'.blockNest (decl.lifting D S ns body).names = .direct (Lifting.name D S) := by
  obtain ⟨T₀, hT₀, hn₀, hb⟩ := hL
  cases eq_of_heq (hsig.hasCodataType_unique ⟨hT.1, hT₀, hn₀⟩ hT).2
  obtain ⟨_, hps, ρ₁, _, -, -, -, -, hL₀, hbl⟩ :=
    (hb I).pos (hsig.destructors_nodup hT) (hd.substLevels (Level.lifted S.length)) hd'
  rw [Term.blockNest_substLevels, hB] at hL₀
  obtain ⟨b, _, _, _, _, _, _, hbD, hA⟩ := hL₀.direct_scope
  obtain ⟨hB', -⟩ := hL₀.direct_inv hbD hA
  rw [Lifting.liftN_block, hbl] at hbD
  simp only [TypeDeclaration.liftingScope, ↓reduceIte, Option.map_some, Option.some.injEq] at hbD
  subst hbD
  rw [← Term.blockNest_cast _ ((congrArg List.length hps).trans (List.length_map _)), hB']
  dsimp only [Lifting.BlockMotive.rename, TypeDeclaration.liftingBlock]
  rw [Term.motiveAt]
  simp only [Term.rename, Term.subst₀]
  obtain ⟨_, _, h⟩ := Term.instantiate_inst (N := Lifting.name D S) (qs := List.ofFn I.sorts)
    (ls := List.ofFn Level.var) (ps' := List.ofFn I.grades) _ _
  rw [h]
  simp only [TypeDeclaration.lifting, TypeDeclaration.names, TypeDeclaration.liftingType,
    Term.blockNest, Term.nest, Nest.marks, List.map_cons, List.map_nil, List.mem_singleton,
    ↓reduceIte, id]

/-- The destructor of a lifting that lifts a destructor neither recursive nor nested, whose result
does not hold the lifting, is neither recursive nor nested. -/
theorem TypeDeclaration.Lifts.blockNest_plain {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {S : List Nat}
    {ns : List Name} {body : decl.LiftingBody S ns} {sig₁ : Signature} (hsig : sig.Distinct)
    (hT : sig.HasCodataType D decl T) (hL : decl.Lifts sig₁ D S body)
    (I : Instance (decl.sorts + 1) (decl.liftingGrades S)) {d : Name} {p q ς : Grade}
    {ps₁ : List Parameter} {Ξ : Scope} {Θ : Telescope decl.levels Ξ ps₁}
    {B : Term decl.levels (Ξ.extend ps₁.length)} {ψ : ResultOwnership Grade ps₁.length}
    (hd : Destructors.Pos d p q ς (T.body I.lifted) Ξ Θ B ψ)
    (hB : B.blockNest decl.names = .plain) (hBL : B.blockNest [Lifting.name D S] = .plain)
    {p' q' ς' : Grade} {ps₁' : List Parameter}
    {Ξ' : Scope} {Θ' : Telescope (decl.levels + S.length) Ξ' ps₁'}
    {B' : Term (decl.levels + S.length) (Ξ'.extend ps₁'.length)}
    {ψ' : ResultOwnership Grade ps₁'.length}
    (hd' : Destructors.Pos d p' q' ς' (body I) Ξ' Θ' B' ψ') :
    B'.blockNest (decl.lifting D S ns body).names = .plain := by
  obtain ⟨T₀, hT₀, hn₀, hb⟩ := hL
  cases eq_of_heq (hsig.hasCodataType_unique ⟨hT.1, hT₀, hn₀⟩ hT).2
  have hd₀ := hd.substLevels (Level.lifted S.length)
  obtain ⟨_, hps, ρ₁, _, -, -, -, -, hL₀, -⟩ := (hb I).pos (hsig.destructors_nodup hT) hd₀ hd'
  have hθ : Subst.Neutral (hd₀.obsSubst (decl.liftedObservation D S.length I.lifted)
      ((InstanceArgs.identity decl.scope).rename (Ren.weakenTop decl.varying)).toSubst) :=
    hd₀.obsSubst_neutral (fun _ _ => .obs ..) (InstanceArgs.identity_rename_neutral _)
  have hp : ∀ {N : List Name}, (B.substLevels (Level.lifted S.length)).blockNest N = .plain →
      ((B.substLevels (Level.lifted S.length)).subst (Subst.liftN _ (hd₀.obsSubst
        (decl.liftedObservation D S.length I.lifted)
        ((InstanceArgs.identity decl.scope).rename (Ren.weakenTop decl.varying)).toSubst))).nest
          (Nest.marks N id) Nesting.plain = .plain := fun hB' =>
    (Term.nest_subst_neutral _ (hθ.liftN _) (fun _ _ => rfl) (fun _ _ => rfl) _).trans hB'
  rw [← Term.blockNest_cast _ ((congrArg List.length hps).trans (List.length_map _))]
  exact Term.Lifts.nest_eq_plain (hn₀ ▸ TypeDeclaration.codata_name_mem_names hT₀) S hL₀
    (by rw [Term.blockNest_substLevels, hB]) (fun _ _ => rfl)
    (hp (by rw [Term.blockNest_substLevels, hB])) (hp (by rw [Term.blockNest_substLevels, hBL]))
    (fun hν' => ((Term.Neutral.obs ..).rename _).nest_eq_plain _ hν') fun _ _ => rfl

end Sic.Core
