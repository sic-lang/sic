module

public import Sic.Core.Usage
import Sic.Core.Usage.Substitution
import Sic.Core.Usage.Substitution.Mode

/-!
# Usage in the Mode `00ᵐ`

This module proves how the judgments of usage of annex 17 of RFC 36 read the syntax in the mode
`00ᵐ`, in which the types, the proofs and the arguments of the instances are checked: a part checked
in any mode is checked in this mode, in which it uses no variable, so that the arguments and the
telescopes are checked entry by entry, and that a part checked in this mode stays so under every
substitution whose abstractions are.
-/

@[expose] public section

namespace Sic.Grading.GradeVector

open Sic.Core

theorem zero_extend {n : Nat} {p : Grade} (hp : p = .zero) :
    ((𝟘ᶜ : GradeVector n) ∙ p) = 𝟘ᶜ := by
  subst hp
  funext i
  cases i using Fin.cases <;> rfl

theorem zero_extendParams {Γ : Scope} : (ps : List Parameter) →
    extendParams (Γ := Γ) 𝟘ᶜ Mode.zeroZero.grade ps = 𝟘ᶜ
  | [] => rfl
  | p :: ps => by
    show extendParams (Γ := .var :: Γ) (𝟘ᶜ ∙ (Mode.zeroZero.grade * p.usage)) _ ps = _
    rw [zero_extend ((by decide : ∀ p : Grade, Mode.zeroZero.grade * p = .zero) p.usage)]
    exact zero_extendParams (Γ := .var :: Γ) ps

theorem zero_extendTelescope {k : Nat} : {Γ : Scope} → {ps : List Parameter} →
    (Θ : Telescope k Γ ps) →
      extendTelescope (Γ := Γ) 𝟘ᶜ Mode.zeroZero.grade Θ = 𝟘ᶜ
  | _, [], .nil => rfl
  | Γ, _ :: _, .cons q _ _ Θ => by
    show extendTelescope (Γ := .var :: Γ) (𝟘ᶜ ∙ (Mode.zeroZero.grade * q)) _ Θ = _
    rw [zero_extend ((by decide : ∀ q : Grade, Mode.zeroZero.grade * q = .zero) q)]
    exact zero_extendTelescope (Γ := .var :: Γ) Θ

theorem smul_zero_add_zero {n : Nat} (p : Grade) :
    ((p ·ᶜ (𝟘ᶜ : GradeVector n)) +ᶜ 𝟘ᶜ) = 𝟘ᶜ :=
  funext fun _ => (by decide : ∀ p : Grade, p * .zero + .zero = .zero) p

theorem zero_add_zero {n : Nat} : ((𝟘ᶜ : GradeVector n) +ᶜ 𝟘ᶜ) = 𝟘ᶜ :=
  funext fun _ => (by decide : Grade.zero + Grade.zero = Grade.zero)

end Sic.Grading.GradeVector

namespace Sic.Core

open Sic.Grading

variable {sig : Signature} {k : Nat} {Γ : Scope}

/-! ## From Any Mode to the Mode `00ᵐ`

The product of the mode `00ᵐ` and of any mode is `00ᵐ`, whose grade is `0`. -/

theorem Mode.zeroZero_mul (m : Mode) : Mode.zeroZero ·ᵐ m = .zeroZero :=
  (by decide : ∀ m : Mode, Mode.zeroZero ·ᵐ m = .zeroZero) m

theorem Mode.zeroZero_smul {n : Nat} (γ : GradeVector n) : Mode.zeroZero.grade ·ᶜ γ = 𝟘ᶜ :=
  (GradeVector.module Grade.modality).zero_smul γ

theorem Usage.zeroZero {γ : GradeVector Γ.length} {m : Mode} {t : Term k Γ} (h : Usage sig γ m t) :
    Usage sig 𝟘ᶜ .zeroZero t := by
  have h' := usageStableUnderModeProduct.usage .zeroZero h
  rwa [Mode.zeroZero_mul, Mode.zeroZero_smul] at h'

theorem UsageArgs.zeroZero {γ : GradeVector Γ.length} {m : Mode} {ps : List Parameter}
    {ts : Args k Γ ps} (h : UsageArgs sig γ m ts) : UsageArgs sig 𝟘ᶜ .zeroZero ts := by
  have h' := usageStableUnderModeProduct.usageArgs .zeroZero h
  rwa [Mode.zeroZero_mul, Mode.zeroZero_smul] at h'

theorem UsageTelescope.zeroZero {γ : GradeVector Γ.length} {m : Mode} {ps : List Parameter}
    {Θ : Telescope k Γ ps} (h : UsageTelescope sig γ m Θ) :
    UsageTelescope sig 𝟘ᶜ .zeroZero Θ := by
  have h' := usageStableUnderModeProduct.usageTelescope .zeroZero h
  rwa [Mode.zeroZero_mul, Mode.zeroZero_smul] at h'

/-! ## Entries

The arguments and the telescopes are checked in the mode `00ᵐ` when each of their entries is. -/

theorem UsageArgs.zeroZero_cons {p : Parameter} {ps : List Parameter} {t : Term k Γ}
    {ts : Args k Γ ps} (ht : Usage sig 𝟘ᶜ .zeroZero t) (hts : UsageArgs sig 𝟘ᶜ .zeroZero ts) :
    UsageArgs sig 𝟘ᶜ .zeroZero (.cons t ts : Args k Γ (p :: ps)) := by
  have h := UsageArgs.cons (p := p) (m := .zeroZero) ht hts
  rwa [GradeVector.smul_zero_add_zero] at h

theorem UsageArgs.get : {ps : List Parameter} → {γ : GradeVector Γ.length} → {m : Mode} →
    {ts : Args k Γ ps} → UsageArgs sig γ m ts → ∀ {j : Nat} {u : Term k Γ},
      ts.terms.get j = some u → Usage sig 𝟘ᶜ .zeroZero u
  | _, _, _, _, .nil, _, _, h => nomatch h
  | _, _, _, _, .cons ht _, 0, _, h => by cases h; exact ht.zeroZero
  | _, _, _, _, .cons _ hts, _ + 1, _, h => hts.get h

theorem UsageArgs.of_get : {ps : List Parameter} → {ts : Args k Γ ps} →
    (∀ {j : Nat} {u : Term k Γ}, ts.terms.get j = some u → Usage sig 𝟘ᶜ .zeroZero u) →
      UsageArgs sig 𝟘ᶜ .zeroZero ts
  | [], .nil, _ => .nil
  | _ :: _, .cons _ _, h =>
    .zeroZero_cons (h (j := 0) rfl) (.of_get fun {j _} hj => h (j := j + 1) hj)

theorem UsageTelescope.zeroZero_cons {q : Grade} {p : Parameter} {ps : List Parameter}
    {A : Term k Γ} {Θ : Telescope k (.var :: Γ) ps} (hA : Usage sig 𝟘ᶜ .zeroZero A)
    (hΘ : UsageTelescope sig 𝟘ᶜ .zeroZero Θ) :
    UsageTelescope sig 𝟘ᶜ .zeroZero (.cons q p A Θ) := by
  have h := UsageTelescope.cons (q := q) (p := p) (m := .zeroZero) (δ := 𝟘ᶜ) hA (by
    rw [GradeVector.zero_extend ((by decide : ∀ q : Grade, Mode.zeroZero.grade * q = .zero) q)]
    exact hΘ)
  rwa [GradeVector.smul_zero_add_zero] at h

/-- What the usage of a telescope gives its first entry and the entries after it. -/
theorem UsageTelescope.entries : {ps : List Parameter} → {γ : GradeVector Γ.length} → {m : Mode} →
    {Θ : Telescope k Γ ps} → UsageTelescope sig γ m Θ →
      match Θ with
      | .nil => True
      | .cons _ _ A Θ => Usage sig 𝟘ᶜ .zeroZero A ∧ UsageTelescope sig 𝟘ᶜ .zeroZero Θ
  | _, _, _, _, .nil => trivial
  | _, _, _, _, .cons hA hΘ => ⟨hA.zeroZero, hΘ.zeroZero⟩
  | _, _, _, _, .sub h _ => h.entries

theorem UsageInstanceArgs.zeroZero_snoc {e : Scope.Entry} {Δ : Scope} {as : InstanceArgs k Γ Δ}
    {B : Term k (Γ.extend e.params.length)} (has : UsageInstanceArgs sig 𝟘ᶜ .zeroZero as)
    (hB : Usage sig 𝟘ᶜ .zeroZero B) :
    UsageInstanceArgs sig 𝟘ᶜ .zeroZero (.snoc (e := e) as B) := by
  rw [← GradeVector.zero_add_zero]
  match e with
  | .var => exact .var has hB
  | .secondOrder ps _ => exact .secondOrder has (by rw [GradeVector.zero_extendParams]; exact hB)

theorem UsageInstanceArgs.toSubst : {Δ : Scope} → {γ : GradeVector Γ.length} → {m : Mode} →
    {as : InstanceArgs k Γ Δ} → UsageInstanceArgs sig γ m as →
      ∀ {e : Scope.Entry} (x : Var Δ e), Usage sig 𝟘ᶜ .zeroZero (as.toSubst x)
  | _, _, _, _, .var _ ha, _, .zero => ha.zeroZero
  | _, _, _, _, .var has _, _, .succ x => has.toSubst x
  | _, _, _, _, .secondOrder _ hB, _, .zero => hB.zeroZero
  | _, _, _, _, .secondOrder has _, _, .succ x => has.toSubst x

theorem UsageInstanceArgs.of_toSubst : {Δ : Scope} → {as : InstanceArgs k Γ Δ} →
    (∀ {e : Scope.Entry} (x : Var Δ e), Usage sig 𝟘ᶜ .zeroZero (as.toSubst x)) →
      UsageInstanceArgs sig 𝟘ᶜ .zeroZero as
  | _, .nil, _ => .nil
  | _, .snoc _ _, h => .zeroZero_snoc (.of_toSubst fun x => h (.succ x)) (h .zero)

/-! ## Substitutions -/

/-- The variables of a scope, as arguments, are checked in the mode `00ᵐ`. -/
theorem UsageArgs.bound : {Γ : Scope} → (ps : List Parameter) →
    UsageArgs sig 𝟘ᶜ .zeroZero (Args.bound (k := k) (Γ := Γ) ps)
  | _, [] => .nil
  | Γ, _ :: ps =>
    .zeroZero_cons (Usage.var (m := .zeroZero) .nil).zeroZero (UsageArgs.bound (Γ := .var :: Γ) ps)

theorem Usage.zeroZero_eta {e : Scope.Entry} (x : Var Γ e) :
    Usage sig 𝟘ᶜ .zeroZero (Var.eta (k := k) x) :=
  (Usage.var (UsageArgs.bound e.params)).zeroZero

theorem Usage.zeroZero_rename {Γ' : Scope} (α : Ren Γ' Γ) {t : Term k Γ}
    (h : Usage sig 𝟘ᶜ .zeroZero t) : Usage sig 𝟘ᶜ .zeroZero (t.rename α) :=
  (usageStableUnderRenaming.usage α h).zeroZero

theorem UsageArgs.zeroZero_rename {Γ' : Scope} (α : Ren Γ' Γ) {ps : List Parameter}
    {ts : Args k Γ ps} (h : UsageArgs sig 𝟘ᶜ .zeroZero ts) :
    UsageArgs sig 𝟘ᶜ .zeroZero (ts.rename α) :=
  (usageStableUnderRenaming.usageArgs α h).zeroZero

theorem UsageInstanceArgs.zeroZero_rename {Γ' Δ : Scope} (α : Ren Γ' Γ) {as : InstanceArgs k Γ Δ}
    (h : UsageInstanceArgs sig 𝟘ᶜ .zeroZero as) :
    UsageInstanceArgs sig 𝟘ᶜ .zeroZero (as.rename α) :=
  .of_toSubst (usageStableUnderRenaming.usageInstanceArgs α h).toSubst

theorem UsageInstanceArgs.zeroZero_identity : (Δ : Scope) →
    UsageInstanceArgs sig 𝟘ᶜ .zeroZero (InstanceArgs.identity (k := k) Δ)
  | [] => .nil
  | _ :: Δ => .zeroZero_snoc ((UsageInstanceArgs.zeroZero_identity Δ).zeroZero_rename _)
    (.zeroZero_eta _)

theorem Usage.zeroZero_instantiate {ps : List Parameter} {B : Term k (Γ.extend ps.length)}
    {ts : Args k Γ ps} (hB : Usage sig 𝟘ᶜ .zeroZero B) (hts : UsageArgs sig 𝟘ᶜ .zeroZero ts) :
    Usage sig 𝟘ᶜ .zeroZero (B.instantiate ts) :=
  (Usage.instantiate (η := 𝟘ᶜ) (by rwa [GradeVector.zero_extendParams]) hts).zeroZero

private theorem Subst.Uses.zeroZero {Δ : Scope} {θ : Subst k Γ Δ}
    (hθ : ∀ {e : Scope.Entry} (x : Var Δ e), Usage sig 𝟘ᶜ .zeroZero (θ x)) :
    Subst.Uses sig θ (fun _ => 𝟘ᶜ) (fun _ => .zeroZero) := by
  intro e y Γ' α m' ts ξ hm hts
  cases (Mode.zeroZero_mul m').symm.trans hm
  rw [GradeVector.rename_commutes.rename_zero]
  exact Usage.instantiate (by
    rw [Mode.zeroZero_smul, GradeVector.zero_extendParams]
    exact (hθ y).zeroZero_rename _) hts

private theorem Mode.Bounds.zeroZero {n : Nat} (μ : Fin n → Mode) :
    Mode.Bounds μ .zeroZero 𝟘ᶜ := fun i =>
  (by decide : ∀ μ : Mode, μ ·ᵐ (Mode.zeroZero ⊙ .zero) = Mode.zeroZero ⊙ .zero) (μ i)

section

variable {Δ : Scope} {θ : Subst k Γ Δ}
  (hθ : ∀ {e : Scope.Entry} (x : Var Δ e), Usage sig 𝟘ᶜ .zeroZero (θ x))

include hθ

theorem Usage.zeroZero_subst {t : Term k Δ} (h : Usage sig 𝟘ᶜ .zeroZero t) :
    Usage sig 𝟘ᶜ .zeroZero (t.subst θ) :=
  (usageStableUnderSimultaneousSubstitution.usage (Ψ := fun _ => 𝟘ᶜ) h
    (Mode.Bounds.zeroZero fun _ => .zeroZero) (Subst.Uses.zeroZero hθ)).zeroZero

theorem UsageTelescope.zeroZero_subst {ps : List Parameter} {Θ : Telescope k Δ ps}
    (h : UsageTelescope sig 𝟘ᶜ .zeroZero Θ) : UsageTelescope sig 𝟘ᶜ .zeroZero (Θ.subst θ) :=
  (usageStableUnderSimultaneousSubstitution.usageTelescope (Ψ := fun _ => 𝟘ᶜ) h
    (Mode.Bounds.zeroZero fun _ => .zeroZero) (Subst.Uses.zeroZero hθ)).zeroZero

theorem Usage.zeroZero_lift {e' : Scope.Entry} {e : Scope.Entry} (x : Var (e' :: Δ) e) :
    Usage sig 𝟘ᶜ .zeroZero (Subst.lift (e := e') θ x) :=
  match x with
  | .zero => .zeroZero_eta _
  | .succ x => (hθ x).zeroZero_rename _

end

theorem Usage.zeroZero_liftN : (n : Nat) → {Γ Δ : Scope} → {θ : Subst k Γ Δ} →
    (∀ {e : Scope.Entry} (x : Var Δ e), Usage sig 𝟘ᶜ .zeroZero (θ x)) →
      ∀ {e : Scope.Entry} (x : Var (Δ.extend n) e),
        Usage sig 𝟘ᶜ .zeroZero (Subst.liftN n θ x)
  | 0, _, _, _, hθ => hθ
  | n + 1, Γ, Δ, _, hθ =>
    Usage.zeroZero_liftN n (Γ := .var :: Γ) (Δ := .var :: Δ) (.zeroZero_lift hθ)

private theorem Usage.zeroZero_single {t : Term k Γ} (ht : Usage sig 𝟘ᶜ .zeroZero t)
    {e : Scope.Entry} (x : Var (.var :: Γ) e) :
    Usage sig 𝟘ᶜ .zeroZero (Subst₀.toSubst (Subst₀.single t) x) :=
  match x with
  | .zero => ht
  | .succ x => .zeroZero_eta x

theorem Usage.zeroZero_subst₀ {C : Term k (.var :: Γ)} {t : Term k Γ}
    (hC : Usage sig 𝟘ᶜ .zeroZero C) (ht : Usage sig 𝟘ᶜ .zeroZero t) :
    Usage sig 𝟘ᶜ .zeroZero (C.subst₀ (Subst₀.single t)) :=
  (congrArg (Usage sig 𝟘ᶜ .zeroZero)
    (Term.subst₀_liftN_eq_subst 0 (Subst₀.single t) C)).mpr
      (hC.zeroZero_subst (Usage.zeroZero_single ht))

theorem UsageTelescope.zeroZero_subst₀ {ps : List Parameter} {Θ : Telescope k (.var :: Γ) ps}
    {t : Term k Γ} (hΘ : UsageTelescope sig 𝟘ᶜ .zeroZero Θ) (ht : Usage sig 𝟘ᶜ .zeroZero t) :
    UsageTelescope sig 𝟘ᶜ .zeroZero (Θ.subst₀ (Subst₀.single t)) := by
  rw [Telescope.subst₀_eq_subst]
  exact hΘ.zeroZero_subst (Usage.zeroZero_single ht)

/-! ## Arguments That Vary

The uniform arguments and the arguments that vary of an instance are checked in the mode `00ᵐ` as
its arguments are. -/

theorem UsageInstanceArgs.split : {Δ : Scope} → (n : Nat) → {as : InstanceArgs k Γ (Δ.extend n)} →
    UsageInstanceArgs sig 𝟘ᶜ .zeroZero as →
      UsageInstanceArgs sig 𝟘ᶜ .zeroZero (as.uniform n) ∧
        UsageArgs sig 𝟘ᶜ .zeroZero (as.varying n)
  | _, 0, _, h => ⟨h, .nil⟩
  | Δ, n + 1, as, h => by
    have ih := UsageInstanceArgs.split (Δ := .var :: Δ) n h
    unfold InstanceArgs.uniform InstanceArgs.varying at ih ⊢
    rw [InstanceArgs.split]
    generalize InstanceArgs.split (Δ := .var :: Δ) n as = p at ih ⊢
    obtain ⟨as₀, bs⟩ := p
    cases as₀ with
    | snoc as' B =>
      exact ⟨.of_toSubst fun x => ih.1.toSubst (.succ x), .zeroZero_cons (ih.1.toSubst .zero) ih.2⟩

theorem UsageInstanceArgs.withVarying : {Δ : Scope} → {n : Nat} → {as : InstanceArgs k Γ Δ} →
    {bs : Args k Γ (List.replicate n ⟨.zero, .zero⟩)} → UsageInstanceArgs sig 𝟘ᶜ .zeroZero as →
      UsageArgs sig 𝟘ᶜ .zeroZero bs → UsageInstanceArgs sig 𝟘ᶜ .zeroZero (as.withVarying bs)
  | _, 0, _, .nil, has, _ => has
  | Δ, n + 1, _, .cons _ _, has, hbs =>
    UsageInstanceArgs.withVarying (Δ := .var :: Δ) (n := n)
      (.zeroZero_snoc (e := .var) has (hbs.get (j := 0) rfl))
      (.of_get fun {_ _} h => hbs.get (j := _ + 1) h)

theorem UsageArgs.snocVarying : {n : Nat} →
    {bs : Args k Γ (List.replicate n ⟨.zero, .zero⟩)} → {t : Term k Γ} →
      UsageArgs sig 𝟘ᶜ .zeroZero bs → Usage sig 𝟘ᶜ .zeroZero t →
        UsageArgs sig 𝟘ᶜ .zeroZero (bs.snocVarying t)
  | 0, .nil, _, _, ht => .zeroZero_cons ht .nil
  | _ + 1, .cons _ _, _, hbs, ht =>
    .zeroZero_cons (hbs.get (j := 0) rfl)
      (UsageArgs.snocVarying (.of_get fun {_ _} h => hbs.get (j := _ + 1) h) ht)

/-! ## Destructors

The destructors are checked in the mode `00ᵐ` when the arguments and the result of each of them are,
and so are the observations of a term by them. -/

theorem UsageDestructors.zeroZero_cons {d : Name} {ns : List Name} {ps : List Parameter}
    {p q ς : Grade} {Θ : Telescope k Γ ps} {κs : List (Universe k)}
    {B : Term k (Γ.extend ps.length)} {κ : Universe k} {ψ : ResultOwnership Grade ps.length}
    {ds : Destructors k (.secondOrder ps ψ :: Γ) ns} (hΘ : UsageTelescope sig 𝟘ᶜ .zeroZero Θ)
    (hB : Usage sig 𝟘ᶜ .zeroZero B) (hds : UsageDestructors sig 𝟘ᶜ .zeroZero ds) :
    UsageDestructors sig 𝟘ᶜ .zeroZero (.cons (d := d) p q ς Θ κs B κ ψ ds) := by
  have h := UsageDestructors.cons (d := d) (p := p) (q := q) (ς := ς) (κs := κs) (κ := κ) (ψ := ψ)
    (δ := 𝟘ᶜ) (η := 𝟘ᶜ) (m := .zeroZero) hΘ
    (by
      rw [show (Mode.zeroZero ⊙ p) = .zeroZero from Mode.zeroZero_mul _,
        GradeVector.zero_extendTelescope]
      exact hB)
    (by
      rw [GradeVector.zero_extend ((by decide : ∀ q, Mode.zeroZero.grade * q = Grade.zero) q)]
      exact hds)
  rwa [GradeVector.zero_add_zero, GradeVector.smul_zero_add_zero] at h

/-- The arguments and the result of each destructor of destructors checked in any mode. -/
theorem UsageDestructors.pos {d : Name} {p q ς : Grade} {ps : List Parameter} :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors k Γ ns} → {γ : GradeVector Γ.length} →
      {m : Mode} → UsageDestructors sig γ m ds → {Ξ : Scope} → {Θ : Telescope k Ξ ps} →
      {B : Term k (Ξ.extend ps.length)} → {ψ : ResultOwnership Grade ps.length} →
      Destructors.Pos d p q ς ds Ξ Θ B ψ →
        UsageTelescope sig 𝟘ᶜ .zeroZero Θ ∧ Usage sig 𝟘ᶜ .zeroZero B
  | _, _, _, _, _, .cons hΘ hB _, _, _, _, _, .here => ⟨hΘ.zeroZero, hB.zeroZero⟩
  | _, _, _, _, _, .cons _ _ hds, _, _, _, _, .there h => hds.pos h
  | _, _, _, _, _, .sub hds _, _, _, _, _, h => hds.pos h

theorem Usage.zeroZero_observation {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
    {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ decl.scope} {t : Term k Γ}
    {d : Name} {p q ς : Grade} {ps' : List Parameter} {Ξ : Scope}
    {Θ : Telescope decl.levels Ξ ps'} {B : Term decl.levels (Ξ.extend ps'.length)}
    {ψ : ResultOwnership Grade ps'.length} (hT : sig.HasCodataType D decl T)
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (hpos : (T.body hqp.inst).Pos d p q ς Ξ Θ B ψ) (ht : Usage sig 𝟘ᶜ .zeroZero t) :
    Usage sig 𝟘ᶜ .zeroZero (t.observation D qs ls ps as d ps') :=
  (Usage.obs hT hqp hpos (ht.zeroZero_rename _) (.bound ps') (Mode.zeroZero_mul _)).zeroZero

/-- The substitution at the position of a destructor, when the abstraction `o d'` of each destructor
`d'` is checked in the mode `00ᵐ`, as the substitution of the scope is. -/
theorem Usage.zeroZero_obsSubst {k' : Nat} {d : Name} {p q ς : Grade} {ps : List Parameter}
    {o : Name → (ps' : List Parameter) → Term k (Γ.extend ps'.length)} :
    {Δ : Scope} → {ns : List Name} → {ds : Destructors k' Δ ns} → {Ξ : Scope} →
      {Θ : Telescope k' Ξ ps} → {B : Term k' (Ξ.extend ps.length)} →
      {ψ : ResultOwnership Grade ps.length} → (h : Destructors.Pos d p q ς ds Ξ Θ B ψ) →
      {θ : Subst k Γ Δ} → (∀ {e : Scope.Entry} (x : Var Δ e), Usage sig 𝟘ᶜ .zeroZero (θ x)) →
      (∀ {d' : Name} {p' q' ς' : Grade} {ps' : List Parameter} {Ξ' : Scope}
        {Θ' : Telescope k' Ξ' ps'} {B' : Term k' (Ξ'.extend ps'.length)}
        {ψ' : ResultOwnership Grade ps'.length},
        Destructors.Pos d' p' q' ς' ds Ξ' Θ' B' ψ' → Usage sig 𝟘ᶜ .zeroZero (o d' ps')) →
      ∀ {e : Scope.Entry} (x : Var Ξ e), Usage sig 𝟘ᶜ .zeroZero (h.obsSubst o θ x)
  | _, _, _, _, _, _, _, .here, _, hθ, _, _, x => hθ x
  | _, _, _, _, _, _, _, .there h, _, hθ, ho, _, x =>
    Usage.zeroZero_obsSubst h (fun
      | .zero => ho .here
      | .succ x => hθ x) (fun h' => ho (.there h')) x

end Sic.Core
