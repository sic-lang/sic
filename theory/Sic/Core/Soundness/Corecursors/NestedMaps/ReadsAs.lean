module

public import Sic.Core.Meaning.Levels.Substitution
public import Sic.Core.Nesting.Binding
import Sic.Core.Meaning.Levels.Results
import Sic.Core.Positivity.Nesting
import Sic.Core.Positivity.Substitution
import Sic.Core.Resumption.Positivity
import Sic.Core.Substitution.Nesting

/-!
# Types Read Alike

This module relates two types that a map reads in place of each other: the type that the relation
of the positions gives, and the one at which the corecursor of the map resumes a term.
They are equal up to the values of their levels where the nesting has no position, and differ only
at the positions of the nesting, where a given relation relates them.
A type strictly positive in the variables with a position keeps this relation when it replaces its
variables, so that the uniform arguments of an instance are replaced below the types that hold them.

ADE have no declared types, and no nesting.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

/-! ## Definition -/

section

variable {β : Type} (q : β → Nest Name) (g : β → Nest Position)
  (S : β → Term 0 [] → Term 0 [] → Prop)

mutual

/-- The type `A'` is read as the type `A` along the nesting `λ`: they are equal up to the values of
their levels when `q` leaves `λ` no position, and, when `g` leaves it one, `S` relates them at each
position, under the variables that the abstractions of the arguments bind, and they are instances of
the same type above it. -/
def Term.ReadsAs {Γ : Scope} : Nest β → Term 0 Γ → Term 0 Γ → Prop
  | .plain, A, A' => Term.LevelEquiv A A'
  | .direct b, A, A' => (q b = .plain → Term.LevelEquiv A A') ∧
      (g b ≠ .plain → ∀ τ : Subst 0 [] Γ, S b (A.subst τ) (A'.subst τ))
  | .inst νs, A, A' => ((Nest.inst νs).bind q = .plain → Term.LevelEquiv A A') ∧
      ((Nest.inst νs).bind g ≠ .plain → ∃ (Δ : Scope) (D : Name) (qs : List Quality)
        (ls ls' : List (Level 0)) (ps : List Grade) (as as' : InstanceArgs 0 Γ Δ),
        A = .inst D qs ls ps as ∧ A' = .inst D qs ls' ps as' ∧ Level.ListEquiv ls ls' ∧
          InstanceArgs.ReadsAs νs as as')

/-- The arguments `ā'` are read as the arguments `ā` along their nestings `λ̄`, `Term.ReadsAs`, the
last one first. -/
def InstanceArgs.ReadsAs {Γ Δ : Scope} :
    List (Nest β) → InstanceArgs 0 Γ Δ → InstanceArgs 0 Γ Δ → Prop
  | ν :: νs, .snoc as A, .snoc as' A' => Term.ReadsAs ν A A' ∧ InstanceArgs.ReadsAs νs as as'
  | _, as, as' => InstanceArgs.LevelEquiv as as'

end

/-- The substitution `θ'` gives each variable a type read as the one that `θ` gives it, along the
nesting of the variable. -/
def Subst.ReadsAs {Γ Δ : Scope} (ν : Nesting β Δ) (θ θ' : Subst 0 Γ Δ) : Prop :=
  ∀ (e : Scope.Entry) (x : Var Δ e), Term.ReadsAs q g S (ν x) (θ x) (θ' x)

end

/-- The relation `S` holds of types equal up to the values of their levels to those that it relates,
at each position. -/
def Term.RespectsLevels {β : Type} (S : β → Term 0 [] → Term 0 [] → Prop) : Prop :=
  ∀ b A₁ A₂ A₁' A₂', Term.LevelEquiv A₁ A₂ → Term.LevelEquiv A₁' A₂' → S b A₁ A₁' → S b A₂ A₂'

/-- The relation `S` holds, at each position that `mark` gives a declared type and that `g` keeps,
of any two instances of this type whose arguments are equal up to the values of their levels where
`q` leaves their nestings no position. -/
def Term.MarksReadAs {β : Type} (q : β → Nest Name) (g : β → Nest Position)
    (S : β → Term 0 [] → Term 0 [] → Prop) (mark : Name → Option β) : Prop :=
  ∀ D b, mark D = some b → g b ≠ .plain → ∀ (Δ : Scope) (qs : List Quality)
    (ls ls' : List (Level 0)) (ps : List Grade) (as as' : InstanceArgs 0 [] Δ)
    (μs : List (Nest Name)), Level.ListEquiv ls ls' → Nest.ofArgs μs = q b →
    (∀ (e : Scope.Entry) (y : Var Δ e), Nesting.ofArgs μs y = .plain →
      Term.LevelEquiv (as.toSubst y) (as'.toSubst y)) →
    S b (.inst D qs ls ps as) (.inst D qs ls' ps as')

section

variable {β : Type} {q : β → Nest Name} {g : β → Nest Position}
  {S : β → Term 0 [] → Term 0 [] → Prop}

/-! ## Laws -/

theorem Term.ReadsAs.levelEquiv_of_plain {Γ : Scope} {ν : Nest β} {A A' : Term 0 Γ}
    (h : Term.ReadsAs q g S ν A A') (hν : ν.bind q = .plain) : Term.LevelEquiv A A' := by
  cases ν with
  | plain => exact h
  | direct | inst => exact h.1 hν

/-- Any two types equal up to the values of their levels when `q` leaves the nesting no position are
read as each other when `g` leaves it none. -/
theorem Term.ReadsAs.of_plain {Γ : Scope} {ν : Nest β} {A A' : Term 0 Γ}
    (h : ν.bind q = .plain → Term.LevelEquiv A A') (hν : ν.bind g = .plain) :
    Term.ReadsAs q g S ν A A' := by
  cases ν with
  | plain => exact h rfl
  | direct | inst => exact ⟨h, fun hg => absurd hν hg⟩

mutual

/-- The relation reads a mapped nesting at the objects that the map gives. -/
theorem Term.ReadsAs.map {α : Type} (f : α → β) {Γ : Scope} : (ν : Nest α) → {A A' : Term 0 Γ} →
    Term.ReadsAs (fun a => q (f a)) (fun a => g (f a)) (fun a => S (f a)) ν A A' →
      Term.ReadsAs q g S (ν.map f) A A'
  | .plain, _, _, h => h
  | .direct _, _, _, h => h
  | .inst νs, _, _, h => by
    refine ⟨fun hq => h.1 ((Nest.map_bind f q (.inst νs)).symm.trans hq), fun hg => ?_⟩
    obtain ⟨Δ, D, qs, ls, ls', ps, as, as', e, e', hl, h⟩ :=
      h.2 fun e => hg ((Nest.map_bind f g (.inst νs)).trans e)
    exact ⟨Δ, D, qs, ls, ls', ps, as, as', e, e', hl, InstanceArgs.ReadsAs.map f νs as as' h⟩

theorem InstanceArgs.ReadsAs.map {α : Type} (f : α → β) {Γ : Scope} : {Δ : Scope} →
    (νs : List (Nest α)) → (as as' : InstanceArgs 0 Γ Δ) →
    InstanceArgs.ReadsAs (fun a => q (f a)) (fun a => g (f a)) (fun a => S (f a)) νs as as' →
      InstanceArgs.ReadsAs q g S (Nest.mapList f νs) as as'
  | _, [], .nil, .nil, _ | _, _ :: _, .nil, .nil, _ => .nil
  | _, [], .snoc _ _, .snoc _ _, h => h
  | _, ν :: νs, .snoc as _, .snoc as' _, h =>
    ⟨Term.ReadsAs.map f ν h.1, InstanceArgs.ReadsAs.map f νs as as' h.2⟩

end

mutual

/-- A type that is an instance above the positions of its nesting is read as itself. -/
theorem Term.ReadsAs.refl (hS : ∀ b A, S b A A) {Γ : Scope} : (ν : Nest β) → {A : Term 0 Γ} →
    A.InstancesAt ν → Term.ReadsAs q g S ν A A
  | .plain, _, _ => Term.LevelEquiv.refl _
  | .direct b, _, _ => ⟨fun _ => Term.LevelEquiv.refl _, fun _ _ => hS b _⟩
  | .inst νs, A, h => by
    refine ⟨fun _ => Term.LevelEquiv.refl _, fun _ => ?_⟩
    cases A with
    | inst _ _ _ _ as =>
      exact ⟨_, _, _, _, _, _, as, as, rfl, rfl, Level.ListEquiv.refl _,
        InstanceArgs.ReadsAs.refl hS νs as h⟩
    | _ => exact False.elim h

theorem InstanceArgs.ReadsAs.refl (hS : ∀ b A, S b A A) {Γ : Scope} : {Δ : Scope} →
    (νs : List (Nest β)) → (as : InstanceArgs 0 Γ Δ) → as.InstancesAt νs →
      InstanceArgs.ReadsAs q g S νs as as
  | _, [], .nil, _ | _, _ :: _, .nil, _ | _, [], .snoc _ _, _ => InstanceArgs.LevelEquiv.refl _
  | _, ν :: νs, .snoc as _, h =>
    ⟨Term.ReadsAs.refl hS ν h.1, InstanceArgs.ReadsAs.refl hS νs as h.2⟩

end

theorem InstanceArgs.ReadsAs.toSubst {Γ : Scope} :
    {Δ : Scope} → (νs : List (Nest β)) → (as as' : InstanceArgs 0 Γ Δ) →
      InstanceArgs.ReadsAs q g S νs as as' →
      Subst.ReadsAs q g S (Nesting.ofArgs νs) as.toSubst as'.toSubst
  | _ :: _, [], .snoc _ _, .snoc _ _, h, _, x => by
    have h := InstanceArgs.LevelEquiv.toSubst (show InstanceArgs.LevelEquiv _ _ from h) x
    cases x <;> exact h
  | _, ν :: νs, .snoc as _, .snoc as' _, h, _, x =>
    match x with
    | .zero => h.1
    | .succ y => InstanceArgs.ReadsAs.toSubst νs as as' h.2 _ y
  | [], _, _, _, _, _, x => nomatch x

mutual

/-- The relation reads the types up to the values of their levels, and at any two substitutions
equal up to these values. -/
theorem Term.ReadsAs.subst (hS : Term.RespectsLevels S) {Γ Δ : Scope} : (ν : Nest β) →
    {A₁ A₁' A₂ A₂' : Term 0 Δ} →
    Term.ReadsAs q g S ν A₁ A₁' → Term.LevelEquiv A₁ A₂ → Term.LevelEquiv A₁' A₂' →
    {σ σ' : Subst 0 Γ Δ} → Subst.LevelEquiv σ σ' →
      Term.ReadsAs q g S ν (A₂.subst σ) (A₂'.subst σ')
  | .plain, _, _, _, _, h, h₁, h₂, _, _, hσ => (h₁.symm.trans (h.trans h₂)).subst hσ
  | .direct b, _, _, _, _, h, h₁, h₂, σ, σ', hσ => by
    refine ⟨fun hq => (h₁.symm.trans ((h.1 hq).trans h₂)).subst hσ, fun hg τ => ?_⟩
    let τ' : Subst 0 [] Δ := fun {e} x => (σ x).subst (Subst.liftN e.params.length τ)
    refine hS _ _ _ _ _ ?_ ?_ (h.2 hg τ')
    · rw [Term.subst_subst_of (θ₃ := τ') (fun _ => rfl)]
      exact h₁.subst (Subst.LevelEquiv.refl τ')
    · refine (h₂.subst (Subst.LevelEquiv.refl τ')).trans ?_
      rw [← Term.subst_subst_of (θ₁ := σ) (θ₂ := τ) (θ₃ := τ') (fun _ => rfl)]
      exact ((Term.LevelEquiv.refl _).subst hσ).subst (Subst.LevelEquiv.refl τ)
  | .inst νs, _, _, _, _, h, h₁, h₂, σ, σ', hσ => by
    refine ⟨fun hq => (h₁.symm.trans ((h.1 hq).trans h₂)).subst hσ, fun hg => ?_⟩
    obtain ⟨Δ, D, qs, ls, ls', ps, as, as', rfl, rfl, hl, h⟩ := h.2 hg
    obtain ⟨ls₁, as₁, rfl, hl₁, ha₁⟩ := h₁.inst_inv_left
    obtain ⟨ls₂, as₂, rfl, hl₂, ha₂⟩ := h₂.inst_inv_left
    exact ⟨_, _, _, _, _, _, _, _, by rw [Term.subst], by rw [Term.subst],
      hl₁.symm.trans (hl.trans hl₂), InstanceArgs.ReadsAs.subst hS νs as as' h ha₁ ha₂ hσ⟩

theorem InstanceArgs.ReadsAs.subst (hS : Term.RespectsLevels S) {Γ Δ : Scope} : {Ξ : Scope} →
    (νs : List (Nest β)) → (as₁ as₁' : InstanceArgs 0 Δ Ξ) →
    InstanceArgs.ReadsAs q g S νs as₁ as₁' →
    {as₂ as₂' : InstanceArgs 0 Δ Ξ} → InstanceArgs.LevelEquiv as₁ as₂ →
    InstanceArgs.LevelEquiv as₁' as₂' → {σ σ' : Subst 0 Γ Δ} → Subst.LevelEquiv σ σ' →
      InstanceArgs.ReadsAs q g S νs (as₂.subst σ) (as₂'.subst σ')
  | _, [], .nil, .nil, _, _, _, .nil, .nil, _, _, _ => .nil
  | _, _ :: _, .nil, .nil, _, _, _, .nil, .nil, _, _, _ => .nil
  | _, [], .snoc _ _, .snoc _ _, h, _, _, h₁, h₂, _, _, hσ =>
    InstanceArgs.LevelEquiv.subst hσ
      (h₁.symm.trans ((show InstanceArgs.LevelEquiv _ _ from h).trans h₂))
  | _, ν :: νs, .snoc as₁ _, .snoc as₁' _, h, _, _, .snoc h₁ e₁, .snoc h₂ e₂, _, _, hσ =>
    ⟨Term.ReadsAs.subst hS ν h.1 e₁ e₂ (Subst.LevelEquiv.liftN _ hσ),
      InstanceArgs.ReadsAs.subst hS νs as₁ as₁' h.2 h₁ h₂ hσ⟩

end

theorem Term.ReadsAs.congr (hS : Term.RespectsLevels S) {Γ : Scope} {ν : Nest β}
    {A₁ A₁' A₂ A₂' : Term 0 Γ} (h : Term.ReadsAs q g S ν A₁ A₁') (h₁ : Term.LevelEquiv A₁ A₂)
    (h₂ : Term.LevelEquiv A₁' A₂') : Term.ReadsAs q g S ν A₂ A₂' := by
  have h := h.subst hS ν h₁ h₂ (Subst.LevelEquiv.refl fun x => Var.eta x)
  rwa [Term.subst_id_of (fun _ => rfl), Term.subst_id_of (fun _ => rfl)] at h

theorem Subst.ReadsAs.lift (hS : Term.RespectsLevels S) {Γ Δ : Scope} {e₀ : Scope.Entry}
    {ν : Nesting β Δ} {θ θ' : Subst 0 Γ Δ} (h : Subst.ReadsAs q g S @ν θ θ') :
    Subst.ReadsAs q g S (Nesting.lift (e := e₀) @ν) (Subst.lift θ) (Subst.lift θ') := fun e x =>
  match x with
  | .zero => Term.LevelEquiv.refl _
  | .succ y => by
    show Term.ReadsAs q g S (ν y) ((θ y).rename _) ((θ' y).rename _)
    rw [Term.rename_eq_subst, Term.rename_eq_subst]
    exact (h e y).subst hS _ (Term.LevelEquiv.refl _) (Term.LevelEquiv.refl _)
      (Subst.LevelEquiv.refl _)

theorem Subst.ReadsAs.liftN (hS : Term.RespectsLevels S) : (n : Nat) → {Γ Δ : Scope} →
    {ν : Nesting β Δ} → {θ θ' : Subst 0 Γ Δ} → Subst.ReadsAs q g S @ν θ θ' →
      Subst.ReadsAs q g S (Nesting.liftN n @ν) (Subst.liftN n θ) (Subst.liftN n θ')
  | 0, _, _, _, _, _, h => h
  | n + 1, _, _, _, _, _, h => Subst.ReadsAs.liftN hS n (h.lift hS)

theorem Subst.ReadsAs.append {Γ : Scope} {ν : Nesting β Γ} {θ θ' : Subst 0 [] Γ}
    (h : Subst.ReadsAs q g S @ν θ θ') {n : Nat} (τ : Subst 0 [] (Scope.extend [] n)) :
    Subst.ReadsAs q g S (Nesting.liftN n @ν) (Subst.append θ τ) (Subst.append θ' τ) :=
  fun e x => by
  rcases Var.cases_extend n x with ⟨y, rfl⟩ | ⟨z, rfl⟩
  · dsimp only
    rw [Subst.append_weakenN, Subst.append_weakenN, Nesting.liftN_weakenN]
    exact h e y
  · have hz : Nesting.liftN n @ν (Ren.liftN n Ren.empty z) = .plain :=
      (Nesting.liftN_rename n (ν := Nesting.plain) (fun _ y => by cases y) e z).trans
        (Nesting.liftN_plain n (fun _ _ => rfl) e z)
    dsimp only
    rw [Subst.append_liftN_empty, Subst.append_liftN_empty, hz]
    exact Term.LevelEquiv.refl _

/-- The substitutions of the scope of a destructor, from substitutions of the scope of the
destructors read alike and the same observations, are read alike. -/
theorem Destructors.Pos.readsAs {k : Nat} {Γ' : Scope} {d : Name} {p q₀ ς : Grade}
    {ps' : List Parameter} (o : Name → (ps'' : List Parameter) → Term 0 (Γ'.extend ps''.length)) :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors k Γ ns} → {Ξ : Scope} →
      {Θ : Telescope k Ξ ps'} → {B : Term k (Ξ.extend ps'.length)} →
      {ψ : ResultOwnership Grade ps'.length} → (hd : Destructors.Pos d p q₀ ς ds Ξ Θ B ψ) →
      {ν : Nesting β Γ} → {θ θ' : Subst 0 Γ' Γ} → Subst.ReadsAs q g S @ν θ θ' →
      Subst.ReadsAs q g S (hd.nesting @ν) (hd.obsSubst o θ) (hd.obsSubst o θ')
  | _, _, _, _, _, _, _, .here, _, _, _, h => h
  | _, _, _, _, _, _, _, .there (d' := d') (ps' := ps'') hd, _, _, _, h =>
    hd.readsAs o fun
      | _, .zero => Term.LevelEquiv.refl (o d' ps'')
      | _, .succ x => h _ x

/-! ## Substitution

A type strictly positive in the variables whose nestings have a position for `q` avoids them where
its own nesting has none, so that two substitutions read alike give it types equal up to their
levels there. -/

section

variable {marks : Name → Nat → Prop} {k : Nat} {L L' : Fin k → Level 0} (hL : ∀ i, L i ≈ L' i)
include hL

theorem Term.ReadsAs.levelEquiv_subst {Γ Ψ : Scope} {A : Term k Ψ} {ν : Nesting β Ψ}
    {θ θ' : Subst 0 Γ Ψ} (h : Subst.ReadsAs q g S @ν θ θ')
    (hpos : ∀ (e : Scope.Entry) (x : Var Ψ e), (ν x).bind q ≠ .plain → Term.Positive marks x A)
    (hA : A.nest (fun _ => none) (fun x => (ν x).bind q) = .plain) :
    Term.LevelEquiv ((A.substLevels L).subst θ) ((A.substLevels L').subst θ') :=
  (Term.subst_levelEquiv_of_avoids (fun x => ((ν x).bind q).isPlain)
    (fun x hx => (h _ x).levelEquiv_of_plain (Nest.isPlain_iff.1 hx))
    (fun x hx => ((hpos _ x fun e => by rw [e] at hx; cases hx).avoids (fun e => by
      rw [e] at hx; cases hx) hA).substLevels L)).trans
    ((Term.substLevels_levelEquiv hL A).subst (Subst.LevelEquiv.refl _))

theorem InstanceArgs.ReadsAs.levelEquiv_subst (hS : Term.RespectsLevels S) {head : Nat → Prop}
    {Γ Ψ : Scope} : {Δ : Scope} → (as : InstanceArgs k Ψ Δ) → {ν : Nesting β Ψ} →
    {θ θ' : Subst 0 Γ Ψ} → Subst.ReadsAs q g S @ν θ θ' →
    (∀ (e : Scope.Entry) (x : Var Ψ e), (ν x).bind q ≠ .plain →
      InstanceArgs.Positive marks head x as) →
    ∀ (e : Scope.Entry) (y : Var Δ e),
      Nesting.ofArgs (as.nest (fun _ => none) (fun x => (ν x).bind q)) y = .plain →
      Term.LevelEquiv (((as.substLevels L).subst θ).toSubst y)
        (((as.substLevels L').subst θ').toSubst y)
  | _, .snoc (e := e') as B, ν, θ, θ', h, hpos, _, y, hy =>
    match y with
    | .zero => by
      refine Term.ReadsAs.levelEquiv_subst (marks := marks) (A := B) hL
        (h.liftN hS e'.params.length) (fun e z hz => ?_) ?_
      · rw [Nesting.liftN_bind q _ (fun _ _ => rfl)] at hz
        obtain ⟨x, rfl, hx⟩ := Nesting.exists_of_liftN _ z hz
        exact (hpos e x hx).snoc_inv.2
      · refine Eq.trans ?_ hy
        show _ = B.nest _ _
        congr 1
        funext e x
        exact Nesting.liftN_bind q _ (fun _ _ => rfl) _ x
    | .succ y => InstanceArgs.ReadsAs.levelEquiv_subst hS as h
      (fun e x hx => (hpos e x hx).snoc_inv.1) _ y hy

end

mutual

/-- A type strictly positive in the variables whose nestings have a position for `q`, substituted by
two substitutions read alike, gives two types read alike along its nesting, whose positions are
those that the variables bring and those that `mark` gives. -/
theorem Term.ReadsAs.of_subst {marks : Name → Nat → Prop} {k : Nat} {L L' : Fin k → Level 0}
    (hL : ∀ i, L i ≈ L' i) (hS : Term.RespectsLevels S)
    {mark : Name → Option β} (hmark : Term.MarksReadAs q g S mark) {Γ : Scope} :
    {Ψ : Scope} → (A : Term k Ψ) → {ν : Nesting β Ψ} → {θ θ' : Subst 0 Γ Ψ} →
    Subst.ReadsAs q g S @ν θ θ' →
    (∀ (e : Scope.Entry) (x : Var Ψ e), (ν x).bind q ≠ .plain → Term.Positive marks x A) →
    (A.nest mark @ν).bind q = A.nest (fun _ => none) (fun x => (ν x).bind q) →
      Term.ReadsAs q g S (A.nest mark @ν) ((A.substLevels L).subst θ)
        ((A.substLevels L').subst θ')
  | _, .var x ts, ν, θ, θ', h, hpos, _ => by
    have hts : Args.LevelEquiv ((ts.substLevels L).subst θ) ((ts.substLevels L').subst θ') :=
      (Args.subst_levelEquiv_of_avoids (fun x => ((ν x).bind q).isPlain)
        (fun x hx => (h _ x).levelEquiv_of_plain (Nest.isPlain_iff.1 hx))
        (fun x hx => ((hpos _ x fun e => by rw [e] at hx; cases hx).var_args).substLevels L)).trans
        ((Args.substLevels_levelEquiv hL ts).subst (Subst.LevelEquiv.refl _))
    rw [Term.substLevels, Term.substLevels, Term.subst, Term.subst, Term.nest]
    have hx := (h _ x).subst hS _ (Term.LevelEquiv.refl _) (Term.LevelEquiv.refl _)
      (Subst.LevelEquiv.refl (Subst₀.toSubst (Args.toSubst₀ ((ts.substLevels L).subst θ))))
    rw [← Term.subst₀_eq_subst, ← Term.subst₀_eq_subst, ← Term.instantiate_eq_subst₀,
      ← Term.instantiate_eq_subst₀] at hx
    exact hx.congr hS (Term.LevelEquiv.refl _)
      (Term.LevelEquiv.instantiate (Term.LevelEquiv.refl _) hts)
  | _, .inst D qs ls ps as, ν, θ, θ', h, hpos, hn => by
    have hplain := fun he => Term.ReadsAs.levelEquiv_subst hL h hpos (hn.symm.trans he)
    have hl : Level.ListEquiv (ls.map (Level.subst L)) (ls.map (Level.subst L')) :=
      Level.ListEquiv.map_subst hL ls
    have hposa := fun e x hx => (hpos e x hx).inst_args
    unfold Term.nest at hn hplain ⊢
    cases hD : mark D with
    | some b =>
      rw [hD] at hn hplain
      refine ⟨hplain, fun hg τ => ?_⟩
      simp only [Term.substLevels, Term.subst]
      refine hmark D b hD hg _ _ _ _ _ _ _ _ hl hn.symm fun e y hy => ?_
      have hτ : Subst.ReadsAs q g S @ν (fun x => (θ x).subst (Subst.liftN _ τ))
          (fun x => (θ' x).subst (Subst.liftN _ τ)) := fun e x =>
        (h e x).subst hS _ (Term.LevelEquiv.refl _) (Term.LevelEquiv.refl _)
          (Subst.LevelEquiv.refl _)
      rw [InstanceArgs.subst_subst_of (fun _ => rfl), InstanceArgs.subst_subst_of (fun _ => rfl)]
      exact InstanceArgs.ReadsAs.levelEquiv_subst hL hS as hτ hposa e y hy
    | none =>
      rw [hD] at hn hplain
      dsimp only at hn hplain ⊢
      have hargs := InstanceArgs.ReadsAs.of_subst hL hS hmark as h hposa (by
        rw [Nest.ofArgs_bind] at hn
        exact Nest.ofArgs_inj ((Nest.length_bindList _ _).trans
          ((InstanceArgs.length_nest _ _ as).trans (InstanceArgs.length_nest _ _ as).symm)) hn)
      revert hplain
      generalize as.nest mark @ν = νs at hargs ⊢
      unfold Nest.ofArgs
      split
      · exact fun hplain => hplain rfl
      · exact fun hplain => ⟨hplain, fun _ => ⟨_, _, _, _, _, _, _, _, rfl, rfl, hl, hargs⟩⟩
  | _, .sort _, _, _, _, h, hpos, _ | _, .const .., _, _, _, h, hpos, _
  | _, .ctor .., _, _, _, h, hpos, _ | _, .recursor .., _, _, _, h, hpos, _
  | _, .obs .., _, _, _, h, hpos, _ | _, .corec .., _, _, _, h, hpos, _
  | _, .equality .., _, _, _, h, hpos, _ | _, .refl .., _, _, _, h, hpos, _
  | _, .transp .., _, _, _, h, hpos, _ | _, .propExt .., _, _, _, h, hpos, _
  | _, .proj .., _, _, _, h, hpos, _
  | _, .coind .., _, _, _, h, hpos, _ => Term.ReadsAs.levelEquiv_subst hL h hpos rfl

theorem InstanceArgs.ReadsAs.of_subst {marks : Name → Nat → Prop} {k : Nat}
    {L L' : Fin k → Level 0} (hL : ∀ i, L i ≈ L' i) (hS : Term.RespectsLevels S)
    {mark : Name → Option β} (hmark : Term.MarksReadAs q g S mark)
    {head : Nat → Prop} {Γ : Scope} : {Ψ Δ : Scope} → (as : InstanceArgs k Ψ Δ) →
    {ν : Nesting β Ψ} → {θ θ' : Subst 0 Γ Ψ} → Subst.ReadsAs q g S @ν θ θ' →
    (∀ (e : Scope.Entry) (x : Var Ψ e), (ν x).bind q ≠ .plain →
      InstanceArgs.Positive marks head x as) →
    Nest.bindList q (as.nest mark @ν) = as.nest (fun _ => none) (fun x => (ν x).bind q) →
      InstanceArgs.ReadsAs q g S (as.nest mark @ν) ((as.substLevels L).subst θ)
        ((as.substLevels L').subst θ')
  | _, _, .nil, _, _, _, _, _, _ => .nil
  | _, _, .snoc (e := e') as B, ν, θ, θ', h, hpos, hn => by
    simp only [InstanceArgs.nest, Nest.bindList, List.cons.injEq] at hn
    refine ⟨Term.ReadsAs.of_subst (marks := marks) hL hS hmark B
      (h.liftN hS e'.params.length) (fun e z hz => ?_)
      (hn.1.trans ?_), InstanceArgs.ReadsAs.of_subst hL hS hmark as h
      (fun e x hx => (hpos e x hx).snoc_inv.1) hn.2⟩
    · rw [Nesting.liftN_bind q _ (fun _ _ => rfl)] at hz
      obtain ⟨x, rfl, hx⟩ := Nesting.exists_of_liftN _ z hz
      exact (hpos e x hx).snoc_inv.2
    · congr 1
      funext e x
      exact (Nesting.liftN_bind q _ (fun _ _ => rfl) _ x).symm

end

end

end Sic.Core
