module

public import Sic.Core.Positivity
import Sic.Core.Soundness.Substitution
import Sic.Core.Substitution.Nesting
import Sic.Core.Syntax.Signature
public import Sic.Core.Substitution.Closed

/-!
# Positions of the Closed Types

This module reads, on the closed types of the graph, what the formation of a signature checks of the
positions of its fields and of its destructors: they lie at the parameters in which the types are
declared strictly positive, at every depth, and nothing after a position depends on it.

The proof that a cast between two equal types keeps the equality of the terms follows the fields of
a constructor and the destructors of a codata type.
At an entry without position, the cast of a term is equal to the term in the graph, so that the
types after the entry are compared at the two terms.
At an entry with a position, the relation of its terms is one that an induction or a coinduction
gives, which says nothing of the types after the entry: these types do not depend on it.
Below a nested type the parameters whose arguments have a position have one in turn, so that the
independence of what follows them holds only when the type is declared strictly positive in them,
which the predicate `Held` keeps from one type to those that it holds.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

/-- What a nesting asks of a closed type `A`: nothing without position, the predicate that a
position holds at it, and, at the nestings of the arguments of an instance, that the declared type
be strictly positive in each parameter whose argument has a position, and that each closed instance
of this argument satisfy what its nesting asks. -/
inductive Held (sig : Signature) : Nest (Term 0 [] → Prop) → Term 0 [] → Prop where
  /-- A type without position. -/
  | plain (A : Term 0 []) : Held sig .plain A
  /-- A position. -/
  | direct {g : Term 0 [] → Prop} {A : Term 0 []} (h : g A) : Held sig (.direct g) A
  /-- An instance, whose arguments have nestings. -/
  | inst {σs : List (Nest (Term 0 [] → Prop))} {Δ : Scope} (D : Name) (qs : List Quality)
      (ls : List (Level 0)) (ps : List Grade) (as : InstanceArgs 0 [] Δ)
      (hD : ∀ {e : Scope.Entry} (y : Var Δ e), Nesting.ofArgs σs y ≠ .plain →
        sig.Declares D y.level)
      (h : ∀ {e : Scope.Entry} (y : Var Δ e) (τ : Subst 0 [] (Scope.extend [] e.params.length)),
        Nesting.ofArgs σs y ≠ .plain → Held sig (Nesting.ofArgs σs y) ((as.toSubst y).subst τ)) :
      Held sig (.inst σs) (.inst D qs ls ps as)

/-- What the types of the entries of a closed telescope satisfy: each one what its nesting asks, and
those after an entry with a position do not depend on it. -/
inductive Telescope.Held (sig : Signature) : (Nat → Nest (Term 0 [] → Prop)) →
    {ps : List Parameter} → Telescope 0 [] ps → Prop where
  /-- No entry. -/
  | nil {σs : Nat → Nest (Term 0 [] → Prop)} : Telescope.Held sig σs .nil
  /-- An entry, then the others at each of its terms. -/
  | cons {σs : Nat → Nest (Term 0 [] → Prop)} {q : Grade} {p : Parameter} {ps : List Parameter}
      {A : Term 0 []} {Θ : Telescope 0 [.var] ps} (hA : Core.Held sig (σs 0) A)
      (hΘ : σs 0 ≠ .plain → ∀ a b, Θ.subst₀ (Subst₀.single a) = Θ.subst₀ (Subst₀.single b))
      (h : ∀ a, Telescope.Held sig (fun i => σs (i + 1)) (Θ.subst₀ (Subst₀.single a))) :
      Telescope.Held sig σs (.cons q p A Θ)

theorem Telescope.Held.cons_inv {sig : Signature} {σs : Nat → Nest (Term 0 [] → Prop)} {q : Grade}
    {p : Parameter} {ps : List Parameter} {A : Term 0 []} {Θ : Telescope 0 [.var] ps}
    (h : Telescope.Held sig σs (.cons q p A Θ)) :
    Core.Held sig (σs 0) A ∧
      (σs 0 ≠ .plain → ∀ a b, Θ.subst₀ (Subst₀.single a) = Θ.subst₀ (Subst₀.single b)) ∧
      ∀ a, Telescope.Held sig (fun i => σs (i + 1)) (Θ.subst₀ (Subst₀.single a)) := by
  cases h with
  | cons hA hΘ h => exact ⟨hA, hΘ, h⟩

/-- What the types of the results of destructors satisfy at a closed substitution of their scope:
each one what its nesting asks, and the destructors after one whose result has a position do not
depend on it. -/
inductive Destructors.Held (sig : Signature) : (Nat → Nest (Term 0 [] → Prop)) →
    {Γ : Scope} → {ns : List Name} → Destructors 0 Γ ns → Subst 0 [] Γ → Prop where
  /-- No destructor. -/
  | nil {σs : Nat → Nest (Term 0 [] → Prop)} {Γ : Scope} {θ : Subst 0 [] Γ} :
      Destructors.Held sig σs .nil @θ
  /-- A destructor, then the others at each abstraction for it. -/
  | cons {σs : Nat → Nest (Term 0 [] → Prop)} {Γ : Scope} {d : Name} {ns : List Name}
      {ps : List Parameter} {p q ς : Grade} {Θ : Telescope 0 Γ ps} {κs : List (Universe 0)}
      {B : Term 0 (Γ.extend ps.length)} {κ : Universe 0} {ψ : ResultOwnership Grade ps.length}
      {ds : Destructors 0 (.secondOrder ps ψ :: Γ) ns} {θ : Subst 0 [] Γ}
      (hB : ∀ τ : Subst 0 [] (Scope.extend [] ps.length),
        Core.Held sig (σs 0) (B.subst (Subst.append θ τ)))
      (hds : σs 0 ≠ .plain → ∃ ds' : Destructors 0 Γ ns, ds = ds'.rename Ren.weaken)
      (h : ∀ f, Destructors.Held sig (fun i => σs (i + 1)) ds (Subst.snoc θ f)) :
      Destructors.Held sig σs (.cons (d := d) p q ς Θ κs B κ ψ ds) @θ

theorem Destructors.Held.cons_inv {sig : Signature} {σs : Nat → Nest (Term 0 [] → Prop)}
    {Γ : Scope} {d : Name} {ns : List Name} {ps : List Parameter} {p q ς : Grade}
    {Θ : Telescope 0 Γ ps} {κs : List (Universe 0)} {B : Term 0 (Γ.extend ps.length)}
    {κ : Universe 0} {ψ : ResultOwnership Grade ps.length}
    {ds : Destructors 0 (.secondOrder ps ψ :: Γ) ns} {θ : Subst 0 [] Γ}
    (h : Destructors.Held sig σs (.cons (d := d) p q ς Θ κs B κ ψ ds) @θ) :
    (∀ τ : Subst 0 [] (Scope.extend [] ps.length),
      Core.Held sig (σs 0) (B.subst (Subst.append θ τ))) ∧
      (σs 0 ≠ .plain → ∃ ds' : Destructors 0 Γ ns, ds = ds'.rename Ren.weaken) ∧
      ∀ f, Destructors.Held sig (fun i => σs (i + 1)) ds
        (Subst.snoc (e := .secondOrder ps ψ) θ f) := by
  cases h with
  | cons hB hds h => exact ⟨hB, hds, h⟩

/-- What the nestings `λ̄` ask of the closed types of a block at its positions: what they ask of the
arguments of the parameters. -/
abbrev Held.mark (sig : Signature) (names : List Name) (σs : List (Nest (Term 0 [] → Prop))) :
    Name → Option (Term 0 [] → Prop) :=
  Nest.marks names fun _ => Held sig (.inst σs)

variable {sig : Signature}

/-- What the nestings `Λ` ask of the values of a closed substitution. -/
def Subst.Held (sig : Signature) {Γ : Scope} (Λ : Nesting (Term 0 [] → Prop) Γ)
    (θ : Subst 0 [] Γ) : Prop :=
  ∀ {e : Scope.Entry} (x : Var Γ e) (τ : Subst 0 [] (Scope.extend [] e.params.length)),
    Core.Held sig (Λ x) ((θ x).subst τ)

theorem Subst.Held.append {Γ : Scope} {Λ : Nesting (Term 0 [] → Prop) Γ} {θ : Subst 0 [] Γ}
    (h : Subst.Held sig @Λ @θ) {n : Nat} (τ : Subst 0 [] (Scope.extend [] n)) :
    Subst.Held sig (Nesting.liftN n @Λ) (Subst.append θ τ) := by
  intro e x τ'
  rcases Var.cases_extend n x with ⟨y, rfl⟩ | ⟨z, rfl⟩
  · show Core.Held sig (Nesting.liftN n @Λ _) ((Subst.append θ τ _).subst _)
    rw [Nesting.liftN_weakenN, Subst.append_weakenN]
    exact h y τ'
  · show Core.Held sig (Nesting.liftN n @Λ _) _
    rw [Nesting.liftN_rename n (ν := Nesting.plain) (ν' := @Λ) (fun _ x => by cases x) _ z,
      Nesting.liftN_plain n (ν := Nesting.plain) (fun _ _ => rfl) _ z]
    exact .plain _

theorem Subst.Held.snoc {Γ : Scope} {Λ : Nesting (Term 0 [] → Prop) Γ} {θ : Subst 0 [] Γ}
    (h : Subst.Held sig @Λ @θ) {e : Scope.Entry} (f : Term 0 (Scope.extend [] e.params.length)) :
    Subst.Held sig (Nesting.lift (e := e) @Λ) (Subst.snoc θ f) := by
  intro e' x τ
  cases x with
  | zero => exact .plain _
  | succ x => exact h x τ

section Placed

variable {k : Nat} {names : List Name} {σs : List (Nest (Term 0 [] → Prop))}

mutual

/-- A closed instance of a type whose positions are placed satisfies what its nesting asks, when the
values of the variables do. -/
theorem Term.WellPlaced.held (L : Fin k → Level 0) :
    {Γ : Scope} → {Λ : Nesting (Term 0 [] → Prop) Γ} → {θ : Subst 0 [] Γ} →
      Subst.Held sig @Λ @θ → (A : Term k Γ) →
      A.WellPlaced sig.Declares (Held.mark sig names σs) σs @Λ →
      Held sig (A.nest (Held.mark sig names σs) @Λ) ((A.substLevels L).subst θ)
  | _, _, θ, hθ, .var x ts, _ => by
    rw [Term.nest, Term.substLevels, Term.subst, Term.instantiate_eq_subst]
    exact hθ x _
  | _, Λ, θ, hθ, .inst D _ _ _ as, h => by
    unfold Term.WellPlaced at h
    unfold Term.nest
    rw [Term.substLevels, Term.subst]
    cases hD : Held.mark sig names σs D with
    | some g =>
      rw [hD] at h
      have hg : g = Held sig (.inst σs) := by
        unfold Held.mark Nest.marks at hD
        split at hD <;> cases hD
        rfl
      subst hg
      refine .direct (.inst _ _ _ _ _ (fun y hy => (h _ y hy).1) fun y τ hy => ?_)
      obtain ⟨-, x, hx, hΛ⟩ := h _ y hy
      rw [← hΛ, ← InstanceArgs.toSubst_subst, ← InstanceArgs.toSubst_substLevels, hx,
        Var.eta_substLevels, Var.eta_subst]
      exact hθ x τ
    | none =>
      rw [hD] at h
      show Held sig (Nest.ofArgs _) _
      unfold Nest.ofArgs
      split
      · exact .plain _
      · exact .inst _ _ _ _ _ (fun y hy => h.1 _ y hy) fun y τ _ =>
          InstanceArgs.WellPlaced.held L hθ as h.2 y τ
  | _, _, _, _, .sort _, _ | _, _, _, _, .const .., _ | _, _, _, _, .ctor .., _
  | _, _, _, _, .recursor .., _ | _, _, _, _, .obs .., _ | _, _, _, _, .corec .., _
  | _, _, _, _, .equality .., _ | _, _, _, _, .refl .., _ | _, _, _, _, .transp .., _
  | _, _, _, _, .propExt .., _ | _, _, _, _, .proj .., _ | _, _, _, _, .coind .., _ => .plain _

/-- `Term.WellPlaced.held` for each closed instance of each argument. -/
theorem InstanceArgs.WellPlaced.held (L : Fin k → Level 0) :
    {Γ Δ : Scope} → {Λ : Nesting (Term 0 [] → Prop) Γ} → {θ : Subst 0 [] Γ} →
      Subst.Held sig @Λ @θ → (as : InstanceArgs k Γ Δ) →
      as.WellPlaced sig.Declares (Held.mark sig names σs) σs @Λ →
      ∀ {e : Scope.Entry} (y : Var Δ e) (τ : Subst 0 [] (Scope.extend [] e.params.length)),
        Held sig (Nesting.ofArgs (as.nest (Held.mark sig names σs) @Λ) y)
          ((((as.substLevels L).subst θ).toSubst y).subst τ)
  | _, _, _, θ, hθ, .snoc as B, h, _, .zero, τ => by
    show Held sig (B.nest _ _) (((B.substLevels L).subst (Subst.liftN _ θ)).subst τ)
    rw [Term.subst_append]
    exact Term.WellPlaced.held L (hθ.append τ) B h.1
  | _, _, _, _, hθ, .snoc as _, h, _, .succ y, τ => InstanceArgs.WellPlaced.held L hθ as h.2 y τ

end

theorem Telescope.WellPlaced.held (L : Fin k → Level 0) :
    {Γ : Scope} → {Λ : Nesting (Term 0 [] → Prop) Γ} → {θ : Subst 0 [] Γ} →
      Subst.Held sig @Λ @θ → {ps : List Parameter} → (Θ : Telescope k Γ ps) →
      Θ.WellPlaced sig.Declares (Held.mark sig names σs) σs @Λ →
      Θ.Independent (Held.mark sig names σs) @Λ →
      Telescope.Held sig (Θ.nestInAt (Held.mark sig names σs) @Λ) ((Θ.substLevels L).subst θ)
  | _, _, _, _, [], .nil, _, _ => .nil
  | _, _, θ, hθ, _ :: _, .cons _ _ A Θ, h, hi => by
    refine .cons (Term.WellPlaced.held L hθ A h.1) (fun hp a b => ?_) fun a => ?_
    · obtain ⟨Θ', rfl⟩ := hi.1 hp
      rw [Telescope.subst_lift_single_snoc, Telescope.subst_lift_single_snoc,
        Telescope.substLevels_rename, Telescope.subst_weaken, Telescope.subst_weaken]
      rfl
    · rw [Telescope.subst_lift_single_snoc]
      exact Telescope.WellPlaced.held L (hθ.snoc (e := .var) a) Θ h.2 hi.2

theorem Destructors.WellPlaced.held (L : Fin k → Level 0) :
    {Γ : Scope} → {Λ : Nesting (Term 0 [] → Prop) Γ} → {θ : Subst 0 [] Γ} →
      Subst.Held sig @Λ @θ → {ns : List Name} → (ds : Destructors k Γ ns) →
      ds.WellPlaced sig.Declares (Held.mark sig names σs) σs @Λ →
      ds.Independent (Held.mark sig names σs) @Λ →
      Destructors.Held sig (ds.nestInAt (Held.mark sig names σs) @Λ) (ds.substLevels L) θ
  | _, _, _, _, _, .nil, _, _ => .nil
  | _, _, _, hθ, _, .cons (ps := ps) _ _ _ _ _ B _ ψ ds, h, hi =>
    .cons (fun τ => Term.WellPlaced.held L (hθ.append τ) B h.1)
      (fun hp => have ⟨ds', e⟩ := hi.1 hp
        ⟨ds'.substLevels L, e ▸ Destructors.substLevels_rename L Ren.weaken ds'⟩)
      fun f => Destructors.WellPlaced.held L (hθ.snoc (e := .secondOrder ps ψ) f) ds h.2 hi.2

end Placed

/-! ## Instances of the Declared Types -/

theorem Held.exists_inst {σs : List (Nest (Term 0 [] → Prop))} {A : Term 0 []}
    (h : Held sig (.inst σs) A) :
    ∃ (Δ : Scope) (D : Name) (qs : List Quality) (ls : List (Level 0)) (ps : List Grade)
      (as : InstanceArgs 0 [] Δ), A = .inst D qs ls ps as := by
  cases h
  exact ⟨_, _, _, _, _, _, rfl⟩

/-- Every instance satisfies what a nesting without position asks. -/
theorem Held.inst_nil {Δ : Scope} (D : Name) (qs : List Quality) (ls : List (Level 0))
    (ps : List Grade) (as : InstanceArgs 0 [] Δ) : Held sig (.inst []) (.inst D qs ls ps as) :=
  .inst _ _ _ _ _ (fun y hy => (hy (Nesting.ofArgs_nil y)).elim) fun y _ hy =>
    (hy (Nesting.ofArgs_nil y)).elim

theorem Telescope.Held.of_plain : {ps : List Parameter} → (Θ : Telescope 0 [] ps) →
    Telescope.Held sig (fun _ => .plain) Θ
  | [], .nil => .nil
  | _ :: _, .cons _ _ _ _ => .cons (.plain _) (fun h => (h rfl).elim) fun _ => .of_plain _

section Instances

variable {σs : List (Nest (Term 0 [] → Prop))} {decl : TypeDeclaration} {D : Name}
  {qs : List Quality} {ls : List (Level 0)} {ps : List Grade} {as : InstanceArgs 0 [] decl.scope}

theorem Held.subst (h : Held sig (.inst σs) (.inst D qs ls ps as)) :
    Subst.Held sig (Nesting.ofArgs σs) as.toSubst := by
  cases h with
  | inst _ _ _ _ _ _ h =>
    intro e x τ
    have h := h x τ
    show Core.Held sig (Nesting.ofArgs σs x) _
    revert h
    cases Nesting.ofArgs σs x with
    | plain => exact fun _ => .plain _
    | direct | inst => exact fun h => h nofun

theorem Held.positive (h : Held sig (.inst σs) (.inst D qs ls ps as)) {e : Scope.Entry}
    (x : Var decl.scope e) (hx : ¬ sig.Declares D x.level) : Nesting.ofArgs σs x = .plain := by
  cases h with
  | inst _ _ _ _ _ hD _ =>
    have hD := hD x
    revert hD
    cases Nesting.ofArgs σs x with
    | plain => exact fun _ => rfl
    | direct | inst => exact fun hD => (hx (hD nofun)).elim

variable (hd : sig.Distinct) (hp : sig.Positions) {I : Instance decl.sorts decl.grades}
  (hI : decl.constraint I) (L : Fin decl.levels → Level 0)
include hd hp hI

/-- The fields of a constructor at an instance of a data type satisfy what the nestings of the
arguments of the instance ask of it. -/
theorem Held.fields {T : DataType decl.sorts decl.grades decl.levels decl.scope}
    (hT : sig.HasDataType D decl T) {c : Constructor decl.sorts decl.grades decl.levels decl.scope}
    (hc : c ∈ T.constructors) (h : Held sig (.inst σs) (.inst D qs ls ps as)) :
    Telescope.Held sig ((c.fields I).nestInAt (Held.mark sig decl.names σs) (Nesting.ofArgs σs))
      (c.fieldsAt I L as) := by
  have hσ : ∀ {e : Scope.Entry} (x : Var decl.scope e), T.positive x.level = false →
      Nesting.ofArgs σs x = .plain := fun x hx => h.positive x fun ⟨decl', hdecl, h⟩ => by
    rcases h with ⟨T', hT', hD, h⟩ | ⟨T', hT', hD, -⟩
    · obtain ⟨rfl, ⟨⟩⟩ := hd.hasDataType_unique hT ⟨hdecl, hT', hD⟩
      exact Bool.false_ne_true (hx.symm.trans h)
    · exact hd.not_hasDataType_hasCodataType hT ⟨hdecl, hT', hD⟩
  exact Telescope.WellPlaced.held L h.subst _ (hp.wellPlaced.data hT I hI c hc _ σs hσ)
    (hp.independent.data hT I hI c hc _ _ hσ)

/-- The destructors at an instance of a codata type satisfy what the nestings of the arguments of
the instance ask of it. -/
theorem Held.destructors {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (hT : sig.HasCodataType D decl T) (h : Held sig (.inst σs) (.inst D qs ls ps as)) :
    Destructors.Held sig ((T.body I).nestInAt (Held.mark sig decl.names σs) (Nesting.ofArgs σs))
      ((T.body I).substLevels L) as.toSubst := by
  have hσ : ∀ {e : Scope.Entry} (x : Var decl.scope e), T.positive x.level = false →
      Nesting.ofArgs σs x = .plain := fun x hx => h.positive x fun ⟨decl', hdecl, h⟩ => by
    rcases h with ⟨T', hT', hD, -⟩ | ⟨T', hT', hD, h⟩
    · exact hd.not_hasDataType_hasCodataType ⟨hdecl, hT', hD⟩ hT
    · obtain ⟨rfl, ⟨⟩⟩ := hd.hasCodataType_unique hT ⟨hdecl, hT', hD⟩
      exact Bool.false_ne_true (hx.symm.trans h)
  exact Destructors.WellPlaced.held L h.subst _ (hp.wellPlaced.codata hT I hI _ σs hσ)
    (hp.independent.codata hT I hI _ _ hσ)

end Instances

end Sic.Core
