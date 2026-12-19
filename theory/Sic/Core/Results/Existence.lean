module

public import Sic.Core.Lifting.Extension
public import Sic.Core.Lifting.Instantiation
public import Sic.Core.Results
import Sic.Core.Lifting.Functionality
import Sic.Core.Lifting.Observations
import Sic.Core.Results.Substitution
import Sic.Core.Substitution.Nesting
import Sic.Core.Syntax.Signature

/-!
# Existence of the Recursive Results

This module states that a term of a type that is lifted has a recursive result, in a signature whose
names are distinct and that declares each lifting after the destructors that it lifts: the recursive
results of the terms of fields exist when the types of these results do, and so do those of the
terms of the fields of a constructor.

The result of a term of an instance of a codata type is a corecursor whose branches are the results
of the observations of the term, at the variables of their arguments.
The type of an observation is not a part of the type of the term: it is the result of a destructor,
as the declaration of the type gives it, at the arguments of the instance, and the declaration of
the lifting lifts it, in the signature before the lifting.
The proof thus follows the signature, entry by entry: the result of a destructor is lifted by the
liftings declared before, which have results, and its parameters are given the arguments of the
instance, which have results since they are lifted where the instance is.

A branch is a term under the arguments of its destructor, and the result of a parameter applied to
arguments is that of its argument at these arguments: a type has results under every substitution of
its lifting, so that the property goes under the variables and to the arguments.

ADE have no declared types, and no recursive results of this form.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {k : Nat} {sig sig₁ : Signature} {v : Lifting.Variables} {nv : Nat}

/-! ## Liftings Over Parameters That Vary

The results of the terms of a block are over as many parameters that vary as the motives that the
lifting gives the types of the block, which its lifts and its substitutions keep. -/

theorem Lifting.Varying.liftN {Γ' Γ : Scope} {ρ : Lifting k Γ' Γ} {n : Nat} (h : ρ.Varying n)
    (m : Nat) : (ρ.liftN m).Varying n := by
  intro D b hb
  rw [Lifting.liftN_block] at hb
  obtain ⟨b₀, hb₀, rfl⟩ := Option.map_eq_some_iff.1 hb
  exact h D b₀ hb₀

theorem Lifting.Varying.of_substitutes {Γ' Γ Δ' Δ : Scope} {θ : Subst k Γ Δ} {θ' : Subst k Γ' Δ'}
    {ρ : Lifting k Δ' Δ} {ρ' : Lifting k Γ' Γ} {n : Nat} (hs : Lifting.Substitutes θ θ' ρ ρ')
    (h : ρ'.Varying n) : ρ.Varying n :=
  fun D b hb => h D _ ((hs.block D).trans (by rw [hb]; rfl))

theorem Lifting.ofMotives_varying {Γ Δ : Scope} (names : List Name) (qs : List Quality)
    (ls : List (Level k)) (ps : List Grade) {n : Nat}
    (Θ : Telescope k Γ (List.replicate n ⟨.zero, .zero⟩)) (as : InstanceArgs k Γ (Δ.extend n))
    (l : Level k) (χ : Grade) (Cs : Motives k Γ) :
    (Lifting.ofMotives names qs ls ps Θ as l χ Cs).Varying n := fun _ _ hb => by
  obtain ⟨-, -, -, rfl⟩ := Lifting.ofMotives_block_inv hb
  rfl

/-! ## Types Whose Terms Have Results

A type has results when each of its terms, under each substitution of its lifting, has a recursive
result, which the substitutions, the lifts and the weakenings of the type keep. -/

/-- Each term of the type `A`, whose nesting is `λ`, substituted by a substitution of its lifting
`ρ`, has a recursive result, whatever the results of the terms of the types of the block are.
The binder `n` stands for `λ`. -/
def Term.HasResult (sig : Signature) (v : Lifting.Variables) {Γ' Γ : Scope} (ρ : Lifting k Γ' Γ)
    (n : Nest Name) (A : Term k Γ) : Prop :=
  ∀ (Γ₂ : Scope) (θ : Subst k Γ₂ Γ) (θ' : Subst k Γ₂ Γ') (ρ₂ : Lifting k Γ₂ Γ₂),
    Lifting.Substitutes θ θ' ρ ρ₂ → ∀ {nv : Nat}, ρ₂.Varying nv →
      ∀ (φ : Name → Term k
        ((Γ₂.extend (List.replicate nv (⟨.zero, .zero⟩ : Parameter)).length).extend 1))
          (t : Term k Γ₂),
      ∃ e, Term.NestedResult sig v ρ₂ φ n (A.subst θ) t e

namespace Term.HasResult

variable {Γ' Γ : Scope} {ρ : Lifting k Γ' Γ} {n : Nest Name}

theorem subst {A : Term k Γ} (h : Term.HasResult sig v ρ n A) {Δ' Δ : Scope} {θ : Subst k Δ Γ}
    {θ' : Subst k Δ' Γ'} {ρ' : Lifting k Δ' Δ} (hs : Lifting.Substitutes θ θ' ρ ρ') :
    Term.HasResult sig v ρ' n (A.subst θ) := by
  intro Γ₂ θ₂ θ₂' ρ₂ hs₂ _ hv φ t
  obtain ⟨e, he⟩ := h _ _ _ _ (hs.comp hs₂) hv φ t
  rw [← Term.subst_subst_of (fun _ => rfl) A] at he
  exact ⟨e, he⟩

theorem of_weaken {e : Scope.Entry} {A : Term k Γ}
    (h : Term.HasResult sig v (ρ.weaken (e := e)) n A) : Term.HasResult sig v ρ n A := by
  intro Γ₂ θ θ' ρ₂ hs _ hv φ t
  exact h _ _ _ _ (hs.ofSnoc (.sort ⟨.prop, .zero⟩)) hv φ t

theorem lift (hρ : ∀ {a} (x : Var Γ a), ρ.motive x = none) {e : Scope.Entry} (m : Nat)
    {A : Term k (Γ.extend m)} (h : Term.HasResult sig v (ρ.liftN m) n A) :
    Term.HasResult sig v ((ρ.lift (e := e)).liftN m) n (A.rename (Ren.liftN m Ren.weaken)) := by
  have h' := h.subst ((Lifting.Substitutes.ofLift (e := e) hρ).liftN m)
  have e₁ : A.subst (Subst.liftN m (Ren.toSubst (Ren.weaken (e := e)))) =
      A.rename (Ren.liftN m Ren.weaken) :=
    (Term.rename_eq_subst_of (Subst.liftN_eta_of m fun _ => rfl) A).symm
  rw [e₁] at h'
  exact h'

theorem weaken (hρ : ∀ {a} (x : Var Γ a), ρ.motive x = none) {e : Scope.Entry} (m : Nat)
    {A : Term k (Γ.extend m)} (h : Term.HasResult sig v (ρ.liftN m) n A) :
    Term.HasResult sig v ((ρ.weaken (e := e)).liftN m) n A := by
  have h' := h.subst ((Lifting.Substitutes.ofWeaken (e := e) hρ).liftN m)
  have e₁ : A.subst (Subst.liftN m (Ren.toSubst fun x => x)) = A :=
    Term.subst_id_of (Subst.liftN_id_of m fun _ => rfl) A
  rw [e₁] at h'
  exact h'

theorem instantiate (hρ : ∀ {a} (x : Var Γ a), ρ.motive x = none) :
    {ps : List Parameter} → {A : Term k (Γ.extend ps.length)} → (us : Args k Γ ps) →
      Term.HasResult sig v (ρ.liftN ps.length) n A → Term.HasResult sig v ρ n (A.instantiate us)
  | [], _, .nil, h => h
  | _ :: ps, A, .cons u us, h => by
    have h' : Term.HasResult sig v (ρ.liftN ps.length) n
        (A.subst (Subst.liftN ps.length (Subst₀.toSubst (Subst₀.single u)))) :=
      Term.HasResult.subst (ρ := ρ.lift.liftN ps.length) h
        ((Lifting.Substitutes.single hρ u).liftN ps.length)
    exact (congrArg (fun B : Term k (Γ.extend ps.length) =>
        Term.HasResult sig v ρ n (B.instantiate us))
      (Term.subst₀_liftN_eq_subst ps.length (Subst₀.single u) A)).mpr
      (Term.HasResult.instantiate hρ us h')

end Term.HasResult

/-! ## Substitutions Whose Abstractions Have Results

A substitution has results when the abstraction that it gives each variable lifted has results,
which its lifts, its weakenings and its extensions keep. -/

/-- The terms of the abstraction that the substitution `θ` gives each variable with a position,
where `Λ` gives the nestings of the variables, have results at the nesting of the variable, by the
lifting `ρ` under the variables of the abstraction. -/
def Subst.HasResults (sig : Signature) (v : Lifting.Variables) {Γ' Γ Δ : Scope} (θ : Subst k Γ Δ)
    (ρ : Lifting k Γ' Γ) (Λ : Nesting Name Δ) : Prop :=
  ∀ (a : Scope.Entry) (x : Var Δ a), Λ x ≠ .plain →
    Term.HasResult sig v (ρ.liftN a.params.length) (Λ x) (θ x)

theorem Lifting.lift_motive_eq_none {Γ' Γ : Scope} {ρ : Lifting k Γ' Γ}
    (hρ : ∀ {a} (x : Var Γ a), ρ.motive x = none) {e : Scope.Entry} :
    ∀ {a} (x : Var (e :: Γ) a), (ρ.lift (e := e)).motive x = none
  | _, .zero => rfl
  | _, .succ x => by
    show (ρ.motive x).map _ = none
    rw [hρ x]
    rfl

namespace Subst.HasResults

variable {Γ' Γ Δ : Scope} {θ : Subst k Γ Δ} {ρ : Lifting k Γ' Γ} {ν : Nesting Name Δ}

theorem lift (hρ : ∀ {a} (x : Var Γ a), ρ.motive x = none) {e : Scope.Entry}
    (h : Subst.HasResults sig v θ ρ @ν) :
    Subst.HasResults sig v (Subst.lift (e := e) θ) ρ.lift (Nesting.lift @ν) := fun _ x =>
  match x with
  | .zero => fun hx => absurd rfl hx
  | .succ x => fun hx => (h _ x hx).lift hρ _

theorem liftN : (m : Nat) → {Γ' Γ Δ : Scope} → {θ : Subst k Γ Δ} → {ρ : Lifting k Γ' Γ} →
    {ν : Nesting Name Δ} → (∀ {a} (x : Var Γ a), ρ.motive x = none) →
      Subst.HasResults sig v θ ρ @ν →
        Subst.HasResults sig v (Subst.liftN m θ) (ρ.liftN m) (Nesting.liftN m @ν)
  | 0, _, _, _, _, _, _, _, h => h
  | m + 1, Γ', Γ, Δ, _, _, _, hρ, h =>
    liftN (Γ' := .var :: Γ') (Γ := .var :: Γ) (Δ := .var :: Δ) m
      (Lifting.lift_motive_eq_none hρ) (h.lift hρ)

theorem weaken (hρ : ∀ {a} (x : Var Γ a), ρ.motive x = none) {e : Scope.Entry}
    (h : Subst.HasResults sig v θ ρ @ν) : Subst.HasResults sig v θ (ρ.weaken (e := e)) @ν :=
  fun _ x hx => (h _ x hx).weaken hρ _

theorem snocTerm {Δ : Scope} {as : InstanceArgs k Γ Δ} {ν : Nesting Name Δ}
    (h : Subst.HasResults sig v as.toSubst ρ @ν) (t : Term k Γ) :
    Subst.HasResults sig v (InstanceArgs.snoc (e := .var) as t).toSubst ρ (Nesting.lift @ν) :=
  fun _ x =>
    match x with
    | .zero => fun hx => absurd rfl hx
    | .succ x => fun hx => h _ x hx

theorem withVarying : {Δ : Scope} → {n : Nat} → {as : InstanceArgs k Γ Δ} → {ν : Nesting Name Δ} →
    Subst.HasResults sig v as.toSubst ρ @ν → (bs : Args k Γ (List.replicate n ⟨.zero, .zero⟩)) →
      Subst.HasResults sig v (as.withVarying bs).toSubst ρ (Nesting.liftN n @ν)
  | _, 0, _, _, h, .nil => h
  | _, _ + 1, _, _, h, .cons B bs => withVarying (h.snocTerm B) bs

theorem substArgs {Δ : Scope} {as : InstanceArgs k Γ Δ} {ν : Nesting Name Δ}
    (h : Subst.HasResults sig v as.toSubst ρ @ν) {Ξ' Ξ : Scope} {w : Subst k Ξ Γ}
    {w' : Subst k Ξ' Γ'} {ρ₂ : Lifting k Ξ' Ξ} (hs : Lifting.Substitutes w w' ρ ρ₂) :
    Subst.HasResults sig v (as.subst w).toSubst ρ₂ @ν := fun a x hx => by
  show Term.HasResult sig v _ _ ((as.subst w).toSubst x)
  rw [← InstanceArgs.toSubst_subst w as x]
  exact (h _ x hx).subst (hs.liftN a.params.length)

theorem ofArgs_args {ns : List (Nest Name)} (h : Subst.HasResults sig v θ ρ (Nesting.ofArgs ns)) :
    Subst.HasResults sig v θ ρ (Nesting.ofArgs (Nest.ofArgs ns).args) := by
  unfold Nest.ofArgs
  split
  · exact fun _ x hx => absurd (Nesting.ofArgs_nil x) hx
  · exact h

/-- The arguments of an instance have results at the nestings of its uniform parameters when its
uniform arguments have results at their nestings. -/
theorem ofArgs_drop {Ξ Δ : Scope} {n : Nat} {as : InstanceArgs k Ξ (Δ.extend n)}
    {Λ : Nesting Name Ξ} {θ₀ : Subst k Γ Δ}
    (h : Subst.HasResults sig v θ₀ ρ (Nesting.ofArgs ((as.uniform n).nest (fun _ => none) Λ))) :
    Subst.HasResults sig v θ₀ ρ
      (Nesting.ofArgs ((Nest.ofArgs (as.nest (fun _ => none) Λ)).args.drop n)) := by
  unfold Nest.ofArgs
  split
  · exact fun _ x hx => absurd (by simpa [Nest.args] using Nesting.ofArgs_nil x) hx
  · rw [Nest.args, InstanceArgs.drop_nest]
    exact h

end Subst.HasResults

/-! ## Liftings Whose Instances Have Results

A signature has the results of its liftings when every instance of each lifting that it declares has
results. -/

/-- Each term of an instance of a type lifted by a lifting that the signature `Σ₁` declares has a
recursive result in the signature `Σ`, when the terms of the arguments of the instance with a
position have. -/
def Signature.LiftingsHaveResults (sig₁ sig : Signature) : Prop :=
  ∀ (k : Nat) (v : Lifting.Variables) {decl : TypeDeclaration} {D : Name} {S : List Nat}
    {ns : List Name}
    {body : decl.LiftingBody S ns},
    .typeDeclaration decl ∈ sig → D ∈ decl.names →
    .typeDeclaration (decl.lifting D S ns body) ∈ sig₁ →
    ∀ {Γ : Scope} {ρ : Lifting k Γ Γ}, (∀ {a} (x : Var Γ a), ρ.motive x = none) →
    ∀ {n : Nest Name} {qs : List Quality} {ls : List (Level k)} {ms : List (Lifting.Result k)}
      {ps : List Grade} {as : InstanceArgs k Γ decl.scope} {νs : List (Nest Name)}
      {asu : InstanceArgs k Γ decl.uniformScope} {Δ' : Scope} {as' : InstanceArgs k Γ Δ'},
      (∀ E, n ≠ .direct E) → decl.AsMany qs ls ps → n.args.drop decl.varying = νs →
      as.uniform decl.varying = asu → InstanceArgs.Lifts sig v ρ νs asu S ms as' →
      (∀ μ ∈ n.args.take decl.varying, μ = .plain) → S ≠ [] →
      Subst.HasResults sig v asu.toSubst ρ (Nesting.ofArgs νs) →
      ∀ {nv : Nat}, ρ.Varying nv →
        ∀ (φ : Name →
            Term k ((Γ.extend (List.replicate nv (⟨.zero, .zero⟩ : Parameter)).length).extend 1))
          (t : Term k Γ),
        ∃ e, Term.NestedResult sig v ρ φ n (.inst D qs ls ps as) t e

/-! ## Results of a Type Lifted by a Declaration

A type that the declaration of a lifting lifts has results under each instantiation of the lifting
whose arguments have results. -/

mutual

theorem Term.Lifts.hasResult_instantiate
    (hsub : ∀ decl, Entry.typeDeclaration decl ∈ sig₁ → Entry.typeDeclaration decl ∈ sig)
    (hM : Signature.LiftingsHaveResults sig₁ sig) :
    {Δ' Δ : Scope} → {ρ : Lifting k Δ' Δ} → {n : Nest Name} → {e : Term k Δ'} → {A : Term k Δ} →
      {A' : Term k Δ'} → {m : Lifting.Result k} → Term.Lifts sig₁ v ρ n e A A' m → n = .plain →
      ∀ {Γ' Γ : Scope} {θ : Subst k Γ Δ} {θ' : Subst k Γ' Δ'} {ρ' : Lifting k Γ' Γ}
        {ν : Nesting Name Δ}, Lifting.Instantiates sig v θ θ' ρ ρ' @ν →
          Subst.HasResults sig v θ ρ' @ν →
            Term.HasResult sig v ρ' (A.nest (fun _ => none) @ν) (A.subst θ)
  | _, _, _, _, _, _, _, _, .var (x := x) (y := y) (m := m) (ts := ts) hx _, _, _, _, θ, _, ρ',
      ν, hI, ho => by
    obtain ⟨B', -, hL⟩ := hI.lifted x y m hx
    have hν : ν x ≠ .plain := fun h =>
      hL.not_avoidsLifted h (Term.avoidsLifted_of_none hI.motive' _ (θ x))
    rw [Term.subst]
    exact (ho _ x hν).instantiate hI.motive' (ts.subst θ)
  | _, _, _, _, _, _, _, _, .block _, hn, _, _, _, _, _, _, _, _ => nomatch hn
  | _, _, ρ, _, _, _, _, _, .inst (decl := decl) (as := as) h hD _ hInst hνs hasu has hvl _ hS hL
      _, hn, _, _, θ, _, _, ν, hI, ho => by
    intro Γ₂ w w' ρ₂ hs _ hv φ t
    have hνs' : _ = ([] : List (Nest Name)) := hνs.symm.trans (by simp [hn, Nest.args])
    have has₀ := (has.ofTypeDeclarations hsub).instantiate hνs' hI
    have ho₀ := has.hasResults_instantiate hsub hM hνs' hI ho
    rw [← hasu] at has₀ ho₀
    have has' := (InstanceArgs.Lifts.ofArgs_drop has₀).subst hs
    have ho' := (Subst.HasResults.ofArgs_drop ho₀).substArgs hs
    rw [← InstanceArgs.uniform_subst, ← InstanceArgs.uniform_subst] at has' ho'
    simp only [Term.subst, Term.nest]
    refine hM _ v (hsub _ h) hD hL hs.motive' (fun E => Nest.ofArgs_ne_direct _ E) hInst rfl rfl
      has' (Nest.ofArgs_take_plain (Args.nest_eq_plain_of_avoids fun x hx => hvl x ?_)) hS ho' hv
      φ t
    cases hm : ρ.motive x with
    | none => exact absurd (hI.plain x hm) hx
    | some _ => rfl

theorem InstanceArgs.Lifts.hasResults_instantiate
    (hsub : ∀ decl, Entry.typeDeclaration decl ∈ sig₁ → Entry.typeDeclaration decl ∈ sig)
    (hM : Signature.LiftingsHaveResults sig₁ sig) :
    {Δ' Δ : Scope} → {ρ : Lifting k Δ' Δ} → {ns : List (Nest Name)} → {Ξ : Scope} →
      {as : InstanceArgs k Δ Ξ} → {S : List Nat} → {ms : List (Lifting.Result k)} → {Ξ' : Scope} →
      {as' : InstanceArgs k Δ' Ξ'} → InstanceArgs.Lifts sig₁ v ρ ns as S ms as' → ns = [] →
      ∀ {Γ' Γ : Scope} {θ : Subst k Γ Δ} {θ' : Subst k Γ' Δ'} {ρ' : Lifting k Γ' Γ}
        {ν : Nesting Name Δ}, Lifting.Instantiates sig v θ θ' ρ ρ' @ν →
          Subst.HasResults sig v θ ρ' @ν →
            Subst.HasResults sig v (as.subst θ).toSubst ρ'
              (Nesting.ofArgs (as.nest (fun _ => none) @ν))
  | _, _, _, _, _, _, _, _, _, _, .nil, _, _, _, _, _, _, _, _, _ => fun _ x => nomatch x
  | _, _, _, _, _, _, _, _, _, _, .lifted (a := a) has hB, hns, _, _, _, _, _, _, hI, ho => by
    intro a' x
    cases x with
    | zero =>
      exact fun _ => (hB.hasResult_instantiate hsub hM (by rw [hns]; rfl)
        (hI.liftN a.params.length).weaken
        ((ho.liftN a.params.length hI.motive').weaken
          (hI.liftN a.params.length).motive')).of_weaken
    | succ x => exact fun hx =>
      has.hasResults_instantiate hsub hM (by rw [hns]; rfl) hI ho _ x hx
  | _, _, _, _, _, _, _, _, _, _, .absent (a := a) has hB _, hns, _, _, _, _, _, _, hI, ho => by
    intro a' x
    cases x with
    | zero =>
      intro hx
      refine absurd (Term.nest_eq_plain_of_avoids fun z hz => hB z ?_) hx
      cases hm : (Lifting.liftN a.params.length _).motive z with
      | none => exact absurd ((hI.liftN a.params.length).plain z hm) hz
      | some _ => rfl
    | succ x => exact fun hx =>
      has.hasResults_instantiate hsub hM (by rw [hns]; rfl) hI ho _ x hx

end

/-! ## Results of a Type Lifted

A type lifted has results when the liftings of the signature have them. -/

mutual

theorem Term.Lifts.hasResult (hM : Signature.LiftingsHaveResults sig sig) :
    {Γ' Γ : Scope} → {ρ : Lifting k Γ' Γ} → {n : Nest Name} → {e : Term k Γ'} → {A : Term k Γ} →
      {A' : Term k Γ'} → {m : Lifting.Result k} → Term.Lifts sig v ρ n e A A' m →
        Term.HasResult sig v ρ n A
  | _, _, _, _, _, _, _, _, .var hx _ => by
    intro Γ₂ θ θ' ρ₂ hs
    exact nomatch (hs.motive _).symm.trans hx
  | _, _, _, _, _, _, _, _, .block (D := D) (b := b) hD => by
    intro Γ₂ θ θ' ρ₂ hs nv hv φ t
    obtain rfl := hv D _ ((hs.block D).trans (by rw [hD]; rfl))
    rw [Term.subst]
    refine ⟨_, Term.NestedResult.block (b := b.subst θ θ') ?_⟩
    rw [hs.block, hD]
    rfl
  | _, _, _, _, _, _, _, _, .inst h hD hn hI hνs hasu has _ hvn hS hL _ => by
    intro Γ₂ θ θ' ρ₂ hs _ hv φ t
    rw [Term.subst]
    exact hM _ v h hD hL hs.motive' hn hI hνs (by rw [InstanceArgs.uniform_subst, hasu])
      (has.subst hs) hvn hS ((has.hasResults hM).substArgs hs) hv φ t

theorem InstanceArgs.Lifts.hasResults (hM : Signature.LiftingsHaveResults sig sig) :
    {Γ' Γ : Scope} → {ρ : Lifting k Γ' Γ} → {ns : List (Nest Name)} → {Δ : Scope} →
      {as : InstanceArgs k Γ Δ} → {S : List Nat} → {ms : List (Lifting.Result k)} → {Δ' : Scope} →
      {as' : InstanceArgs k Γ' Δ'} → InstanceArgs.Lifts sig v ρ ns as S ms as' →
        Subst.HasResults sig v as.toSubst ρ (Nesting.ofArgs ns)
  | _, _, _, _, _, _, _, _, _, _, .nil => fun _ x => nomatch x
  | _, _, _, ns, _, _, _, _, _, _, .lifted has hB => fun _ x =>
    match x with
    | .zero => fun _ => by
      show Term.HasResult sig v _ (Nesting.ofArgs ns .zero) _
      rw [Nesting.ofArgs_zero]
      exact (hB.hasResult hM).of_weaken
    | .succ x => fun hx => by
      show Term.HasResult sig v _ (Nesting.ofArgs ns (.succ x)) _
      rw [Nesting.ofArgs_succ]
      exact has.hasResults hM _ x fun h => hx ((Nesting.ofArgs_succ ns x).trans h)
  | _, _, _, ns, _, _, _, _, _, _, .absent has _ hn => fun _ x =>
    match x with
    | .zero => fun hx => absurd ((Nesting.ofArgs_zero ns).trans hn) hx
    | .succ x => fun hx => by
      show Term.HasResult sig v _ (Nesting.ofArgs ns (.succ x)) _
      rw [Nesting.ofArgs_succ]
      exact has.hasResults hM _ x fun h => hx ((Nesting.ofArgs_succ ns x).trans h)

end

/-! ## Results of an Instance Lifted

An instance of a lifting that the signature declares has results when the arguments lifted have
them. -/

theorem TypeDeclaration.Lifts.hasResult (hsig : sig.Distinct)
    (hsub : ∀ decl, Entry.typeDeclaration decl ∈ sig₁ → Entry.typeDeclaration decl ∈ sig)
    (hM : Signature.LiftingsHaveResults sig₁ sig) {decl : TypeDeclaration} {D : Name}
    {S : List Nat} {ns : List Name}
    {body : decl.LiftingBody S ns}
    (hdecl : .typeDeclaration decl ∈ sig) (hLd : decl.Lifts sig₁ D S body)
    (hP : decl.DirectCodata D)
    (hL : .typeDeclaration (decl.lifting D S ns body) ∈ sig) {Γ : Scope} {ρ : Lifting k Γ Γ}
    (hρ : ∀ {a} (x : Var Γ a), ρ.motive x = none) {n : Nest Name} {qs : List Quality}
    {ls : List (Level k)} {ms : List (Lifting.Result k)} {ps : List Grade}
    {as : InstanceArgs k Γ decl.scope} {νs : List (Nest Name)}
    {asu : InstanceArgs k Γ decl.uniformScope} {Δ' : Scope}
    {as' : InstanceArgs k Γ Δ'} (hn : ∀ E, n ≠ .direct E)
    (hI : decl.AsMany qs ls ps) (hνs : n.args.drop decl.varying = νs)
    (hasu : as.uniform decl.varying = asu) (has : InstanceArgs.Lifts sig v ρ νs asu S ms as')
    (hvn : ∀ μ ∈ n.args.take decl.varying, μ = .plain) (hS : S ≠ [])
    (ho : Subst.HasResults sig v asu.toSubst ρ (Nesting.ofArgs νs)) (hv : ρ.Varying nv)
    (φ : Name → Term k
      ((Γ.extend (List.replicate nv (⟨.zero, .zero⟩ : Parameter)).length).extend 1))
        (t : Term k Γ) :
    ∃ e, Term.NestedResult sig v ρ φ n (.inst D qs ls ps as) t e := by
  obtain ⟨T, hT, hn', hb⟩ := id hLd
  have hTs : sig.HasCodataType D decl T := ⟨hdecl, hT, hn'⟩
  have hqp' := hI.lifting v has.length_eq
  obtain ⟨hΔ, -⟩ := has.instantiates hρ S
    (fun i => (decl.liftingMotive S hqp'.inst i).substLevels
      ((ls ++ ms.map (·.level)).getFin (hI.length_lifted has.length_eq)))
    (fun _ _ => Iff.rfl)
    (fun j h₁ h₂ => TypeDeclaration.liftingMotive_inst has.nodup hI has.length_eq j h₁ h₂)
  subst hΔ
  -- The branches are over the new variables `x̄` of the parameters that vary and `y` of the term.
  have hW := Lifting.Substitutes.weakenN hρ (decl.varyingParams.length + 1)
  have hρ₁ : ∀ {a} (x : Var (Γ.extend (decl.varyingParams.length + 1)) a),
      (ρ.liftN (decl.varyingParams.length + 1)).motive x = none :=
    Lifting.liftN_motive_eq_none hρ _
  have has₁ := has.subst hW
  have ho₁ := ho.substArgs hW
  have hbound : as.liftingBound decl =
      (asu.subst (Ren.toSubst (Ren.weakenN (decl.varyingParams.length + 1)))).withVarying
        ((Args.bound decl.varyingParams).rename (Ren.weakenTop _)) := by
    rw [InstanceArgs.liftingBound_eq, hasu, InstanceArgs.rename_eq_subst]
  -- The branch `g` of a destructor: the result of its observation, or its position.
  let Branch : ∀ {d : Name} {p q ς : Grade} {ps₁ : List Parameter} {Ξ : Scope}
      {Θ : Telescope decl.levels Ξ ps₁} {B : Term decl.levels (Ξ.extend ps₁.length)}
      {ψ : ResultOwnership Grade ps₁.length}, (T.body hI.inst).Pos d p q ς Ξ Θ B ψ →
        Term k (((Γ.extend (decl.varyingParams.length + 1)).extend 0).extend ps₁.length) → Prop :=
    fun {d _ _ _ ps₁ _ _ B _} hd g =>
      (B.blockNest decl.names ≠ .direct D →
        Term.NestedResult sig v ((ρ.liftN (decl.varyingParams.length + 1)).liftN ps₁.length)
          (fun E => ((φ E).rename (Ren.liftN 1 (Ren.liftN _
            (Ren.weakenN (decl.varyingParams.length + 1))))).rename
              (Ren.liftN 1 (Ren.liftN _ (Ren.weakenN ps₁.length))))
          (B.nest (fun _ => none) (Nesting.liftN ps₁.length
            (hd.nesting (Nesting.liftN decl.varying (Nesting.ofArgs νs)))))
          ((B.substLevels hI.levelSubst).subst
            (Subst.liftN _ (hd.obsSubstOf D qs ls ps (as.liftingBound decl) decl.liftingTop)))
          (decl.liftingTop.observation D qs ls ps (as.liftingBound decl) d ps₁) g) ∧
      (B.blockNest decl.names = .direct D →
        ∃ (Δ : Scope) (qs' : List Quality) (ls' : List (Level k)) (ps' : List Grade)
          (bs : InstanceArgs k ((Γ.extend (decl.varyingParams.length + 1)).extend ps₁.length)
            (Δ.extend decl.varying)),
          (B.substLevels hI.levelSubst).subst
              (Subst.liftN _ (hd.obsSubstOf D qs ls ps (as.liftingBound decl) decl.liftingTop)) =
            .inst D qs' ls' ps' bs ∧
          g = Term.emptyPosition (hI.lifted D ns body v has.length_eq).sort v.recursion
            Grade.linearLinear
            (.inst (Lifting.name D S) (qs ++ [v.quality]) (ls ++ ms.map (·.level)) (v.grades ps ms)
              (((as'.rename (Ren.weakenN (decl.varyingParams.length + 1))).rename
                  (Ren.weakenN ps₁.length)).withVarying
                ((bs.varying decl.varying).snocVarying
                  (decl.liftingTop.observation D qs ls ps (as.liftingBound decl) d ps₁)))))
  have destructor_branches : ∀ i, i < ns.length →
      ∃ b : (Σ n m a, Term k (((Γ.extend n).extend m).extend a)), ∀ d, ns[i]? = some d →
        ∃ (p q ς : Grade) (ps₁ : List Parameter) (Ξ : Scope) (Θ : Telescope decl.levels Ξ ps₁)
          (B : Term decl.levels (Ξ.extend ps₁.length)) (ψ : ResultOwnership Grade ps₁.length)
          (hd : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ)
          (g : Term k (((Γ.extend (decl.varyingParams.length + 1)).extend 0).extend ps₁.length)),
          b = ⟨decl.varyingParams.length + 1, 0, ps₁.length, g⟩ ∧
          Branch hd g := by
    intro i hi
    have hmem : ns[i] ∈ ns := List.getElem_mem hi
    obtain ⟨p', q', ς', ps₁', Ξ', Θ', B', ψ', ⟨hd'⟩⟩ := Destructors.exists_pos
      (body hqp'.inst) hmem
    obtain ⟨p, q, ς, ps₁, Ξ, Θ, B, ψ, ⟨hpos⟩⟩ := Destructors.exists_pos
      (T.body hI.inst)
      ((Destructors.Lifts.sublist (hb hqp'.inst)).subset hmem)
    rcases (hP T hT hn' hI.inst).pos hpos with hB | hB
    · obtain ⟨_, -, ρ₁, e₀, A₀, A₀', hL₁, hIs, -, hnest, -, -, hA, -⟩ :=
        hLd.result hsig hTs hρ₁ hI has₁ ((Args.bound decl.varyingParams).rename (Ren.weakenTop _))
          decl.liftingTop hpos hB hd' (fun _ _ => .sort ⟨.prop, .zero⟩)
      have hres := hL₁.hasResult_instantiate hsub hM rfl (hIs.liftN ps₁.length)
        ((ho₁.withVarying _).liftN ps₁.length hρ₁)
      rw [hnest, hA, ← hbound] at hres
      obtain ⟨g, hg⟩ := hres _ _ _ _ (Lifting.Substitutes.refl (hIs.liftN ps₁.length).motive')
        ((hv.liftN _).liftN ps₁.length)
          (fun E => ((φ E).rename (Ren.liftN 1 (Ren.liftN _
            (Ren.weakenN (decl.varyingParams.length + 1))))).rename
              (Ren.liftN 1 (Ren.liftN _ (Ren.weakenN ps₁.length))))
        (decl.liftingTop.observation D qs ls ps (as.liftingBound decl) ns[i] ps₁)
      rw [Term.subst_id_of (fun _ => rfl)] at hg
      refine ⟨⟨decl.varyingParams.length + 1, 0, ps₁.length, g⟩, fun d hd'' => ?_⟩
      cases (List.getElem?_eq_getElem hi).symm.trans hd''
      exact ⟨p, q, ς, ps₁, Ξ, Θ, B, ψ, hpos, g, rfl, fun _ => hg,
        fun h => nomatch hB.symm.trans h⟩
    · obtain ⟨Δ₀, qs', ls', ps', bs₀, rfl⟩ :=
        hLd.result_direct hsig hTs hI has.length_eq hpos hB hd'
      let bs := (bs₀.substLevels hI.levelSubst).subst (Subst.liftN ps₁.length
        (hpos.obsSubstOf D qs ls ps (as.liftingBound decl) decl.liftingTop))
      refine ⟨⟨decl.varyingParams.length + 1, 0, ps₁.length,
        Term.emptyPosition (hI.lifted D ns body v has.length_eq).sort v.recursion
          Grade.linearLinear
          (.inst (Lifting.name D S) (qs ++ [v.quality]) (ls ++ ms.map (·.level)) (v.grades ps ms)
            (((as'.rename (Ren.weakenN (decl.varyingParams.length + 1))).rename
                (Ren.weakenN ps₁.length)).withVarying
              ((bs.varying decl.varying).snocVarying
                (decl.liftingTop.observation D qs ls ps (as.liftingBound decl) ns[i] ps₁))))⟩,
        fun d hd'' => ?_⟩
      cases (List.getElem?_eq_getElem hi).symm.trans hd''
      exact ⟨p, q, ς, ps₁, Ξ, _, _, ψ, hpos, _, rfl, fun h => absurd hB h,
        fun _ => ⟨Δ₀, qs', ls'.map (Level.subst hI.levelSubst), ps', bs, rfl, rfl⟩⟩
  obtain ⟨gs, hgl, hgs⟩ := DestructorBranches.exists_of_forall ns.length _ destructor_branches
  refine ⟨_, .inst hTs hn hI hνs hasu has hvn hS hL hgl ?_ ?_ ?_⟩
  · intro i d hi
    obtain ⟨b, hb', hQ⟩ := hgs i (List.getElem?_eq_some_iff.1 hi).1
    obtain ⟨p, q, ς, ps₁, Ξ, Θ, B, ψ, hpos, g, rfl, -⟩ := hQ d hi
    exact ⟨p, q, ς, ps₁, Ξ, Θ, B, ψ, hpos, g, hb'⟩
  · intro i d p q ς ps₁ Ξ Θ B ψ g hi hpos hB hg
    obtain ⟨b, hb', hQ⟩ := hgs i (List.getElem?_eq_some_iff.1 hi).1
    obtain ⟨p₀, q₀, ς₀, ps₀, Ξ₀, Θ₀, B₀, ψ₀, hpos₀, g₀, rfl, hN⟩ := hQ d hi
    exact Destructors.Pos.forall_of (hsig.destructors_nodup hTs)
      (motive := fun {_ _ _ ps₂ _ _ _ _} h =>
        ∀ g' : Term k (((Γ.extend (decl.varyingParams.length + 1)).extend 0).extend ps₂.length),
          gs.get i = some ⟨decl.varyingParams.length + 1, 0, ps₂.length, g'⟩ → Branch h g')
      hpos₀ (fun g' hg' => DestructorBranches.get_inj hb' hg' ▸ hN) hpos g hg |>.1 hB
  · intro i d p q ς ps₁ Ξ Θ B ψ g hi hpos hB hg
    obtain ⟨b, hb', hQ⟩ := hgs i (List.getElem?_eq_some_iff.1 hi).1
    obtain ⟨p₀, q₀, ς₀, ps₀, Ξ₀, Θ₀, B₀, ψ₀, hpos₀, g₀, rfl, hN⟩ := hQ d hi
    exact Destructors.Pos.forall_of (hsig.destructors_nodup hTs)
      (motive := fun {_ _ _ ps₂ _ _ _ _} h =>
        ∀ g' : Term k (((Γ.extend (decl.varyingParams.length + 1)).extend 0).extend ps₂.length),
          gs.get i = some ⟨decl.varyingParams.length + 1, 0, ps₂.length, g'⟩ → Branch h g')
      hpos₀ (fun g' hg' => DestructorBranches.get_inj hb' hg' ▸ hN) hpos g hg |>.2 hB

/-! ## Signatures Whose Liftings Have Results

A signature that declares each lifting after the destructors that it lifts has the results of all
its liftings. -/

theorem Signature.LiftsInOrder.liftingsHaveResults (hsig : sig.Distinct)
    (hord : sig.LiftsInOrder) :
    ∀ (sig₁ pre : Signature), sig = pre ++ sig₁ → Signature.LiftingsHaveResults sig₁ sig
  | [], _, _ => by
    intro k v decl D S ns body _ _ hL
    exact nomatch hL
  | e :: sig₁, pre, he => by
    have ih := Signature.LiftsInOrder.liftingsHaveResults hsig hord sig₁ (pre ++ [e])
      (by rw [List.append_assoc]; exact he)
    intro k v decl D S ns body hdecl hD hL Γ ρ hρ n qs ls ls' ps as νs asu Δ' as' hn hI hνs hasu
      has hvn hS ho _ hv φ t
    rcases List.mem_cons.1 hL with heq | hL'
    · subst heq
      have hO := hord pre sig₁ decl D S ns body he hdecl hD
      exact hO.2.1.hasResult hsig
        (fun _ h => he ▸ List.mem_append_right pre (List.mem_cons_of_mem _ h)) ih hdecl
        (fun T hT hn I => (hO.2.2.1 T hT hn I).direct D)
        (he ▸ List.mem_append_right pre List.mem_cons_self) hρ hn hI hνs hasu has hvn hS ho hv
        φ t
    · exact ih _ v hdecl hD hL' hρ hn hI hνs hasu has hvn hS ho hv φ t

/-! ## Existence

The recursive results of the terms of fields, and of the terms of the fields of a constructor, exist
when the types of these results do. -/

theorem Term.Lifts.exists_nestedResult (hsig : sig.Distinct) (hord : sig.LiftsInOrder)
    {Γ : Scope} {ρ : Lifting k Γ Γ} (hρ : ∀ {a} (x : Var Γ a), ρ.motive x = none) {n : Nest Name}
    {u A A' : Term k Γ} {m : Lifting.Result k} (h : Term.Lifts sig v ρ n u A A' m)
    (hv : ρ.Varying nv)
      (φ : Name → Term k
        ((Γ.extend (List.replicate nv (⟨.zero, .zero⟩ : Parameter)).length).extend 1))
          (t : Term k Γ) :
    ∃ e, Term.NestedResult sig v ρ φ n A t e := by
  obtain ⟨e, he⟩ := h.hasResult (hord.liftingsHaveResults hsig sig [] rfl) _ _ _ _
    (Lifting.Substitutes.refl hρ) hv φ t
  rw [Term.subst_id_of (fun _ => rfl)] at he
  exact ⟨e, he⟩

theorem Terms.ResultTypes.exists_resultTerms (hM : Signature.LiftingsHaveResults sig sig) :
    {Δ' Δ : Scope} → {ρ : Lifting k Δ' Δ} → {ns : List (Nest Name)} → {ps : List Parameter} →
      {As xs : Terms k Δ} → {ps' : List Parameter} → {R : Telescope k Δ' ps'} → {πs : List Grade} →
      Terms.ResultTypes sig v ρ ns ps As xs R πs →
      ∀ {Γ : Scope} {θ : Subst k Γ Δ} {θ' : Subst k Γ Δ'} {ρ₂ : Lifting k Γ Γ},
        Lifting.Substitutes θ θ' ρ ρ₂ → ρ₂.Varying nv → ∀ φ : Name →
          Term k ((Γ.extend (List.replicate nv (⟨.zero, .zero⟩ : Parameter)).length).extend 1),
          ∃ (ps'' : List Parameter) (rs : Args k Γ ps''),
            Terms.ResultTerms sig v ρ₂ φ ns ps (As.subst θ) (xs.subst θ) rs
  | _, _, _, _, _, _, _, _, _, _, .nil, _, _, _, _, _, _, _ => ⟨[], .nil, .nil⟩
  | _, _, _, _, _, _, _, _, _, _, .plain h, _, _, _, _, hs, hv, φ => by
    obtain ⟨_, rs, hr⟩ := h.exists_resultTerms hM hs hv φ
    rw [Terms.subst, Terms.subst]
    exact ⟨_, rs, .plain hr⟩
  | _, _, _, _, _, _, _, _, _, _, .recursive (D := D) (b := b) hD h, _, _, _, _, hs, hv, φ => by
    obtain ⟨_, rs, hr⟩ := h.exists_resultTerms hM (hs.ofSnoc (.sort ⟨.prop, .zero⟩)) hv φ
    have hb : b.varying = nv := hv.of_substitutes hs D b hD
    subst hb
    rw [Terms.subst, Terms.subst]
    exact ⟨_, .cons _ rs, .recursive hr⟩
  | _, _, _, _, _, _, _, _, _, _, .nested (x := x) hA h, _, θ, _, _, hs, hv, φ => by
    obtain ⟨_, rs, hr⟩ := h.exists_resultTerms hM (hs.ofSnoc (.sort ⟨.prop, .zero⟩)) hv φ
    obtain ⟨e, he⟩ := hA.hasResult hM _ _ _ _ hs hv φ (x.subst θ)
    rw [Terms.subst, Terms.subst]
    exact ⟨_, .cons e rs, .nested he hr⟩

theorem Lifting.Substitutes.args {Γ : Scope} {ρ : Lifting k Γ Γ}
    (hρ : ∀ {a} (x : Var Γ a), ρ.motive x = none) (hid : ∀ {a} (x : Var Γ a), ρ.ren x = x)
    {ps : List Parameter} (ts : Args k Γ ps) :
    Lifting.Substitutes (Subst₀.toSubst ts.toSubst₀) (Subst₀.toSubst ts.toSubst₀)
      (ρ.liftN ps.length) ρ :=
  have hts : ∀ {a} (x : Var Γ a),
      Subst₀.toSubst ts.toSubst₀ (x.weakenN ps.length) = Var.eta x :=
    fun x => by
      show (ts.toSubst₀ (x.weakenN ps.length)).eta = _
      rw [Args.toSubst₀_weakenN]
      rfl
  Lifting.Substitutes.ofLiftN hρ ps.length hts hts fun x => by
    rw [Lifting.liftN_ren]
    show Subst₀.toSubst ts.toSubst₀ (Ren.liftN ps.length ρ.ren x) = _
    rw [Ren.liftN_id_of ps.length hid x, Term.rename_id_of (Ren.liftN_id_of _ hid)]

theorem Telescope.exists_resultTerms (hsig : sig.Distinct) (hord : sig.LiftsInOrder) {Γ : Scope}
    {ρ : Lifting k Γ Γ} (hρ : ∀ {a} (x : Var Γ a), ρ.motive x = none)
    (hid : ∀ {a} (x : Var Γ a), ρ.ren x = x) {ns : List (Nest Name)} {ps ps' : List Parameter}
    {Θ : Telescope k Γ ps} {R : Telescope k (Γ.extend ps.length) ps'} {πs : List Grade}
    (h : Terms.ResultTypes sig v (ρ.liftN ps.length) ns ps Θ.types (Args.bound (Γ := Γ) ps).terms
      R πs) (hv : ρ.Varying nv)
    (φ : Name → Term k
      ((Γ.extend (List.replicate nv (⟨.zero, .zero⟩ : Parameter)).length).extend 1))
        (ts : Args k Γ ps) :
    ∃ rs : Args k Γ ps', Terms.ResultTerms sig v ρ φ ns ps (Θ.typesAt ts) ts.terms rs := by
  obtain ⟨ps'', rs, hr⟩ := Terms.ResultTypes.exists_resultTerms
    (hord.liftingsHaveResults hsig sig [] rfl) h (Lifting.Substitutes.args hρ hid ts) hv φ
  rw [← Terms.subst₀_eq_subst, ← Terms.subst₀_eq_subst, Telescope.types_toSubst₀,
    ← Args.terms_subst₀, Args.bound_toSubst₀] at hr
  obtain rfl : ps'' = ps' := hr.params_eq.trans h.params_eq.symm
  exact ⟨rs, hr⟩

theorem Constructor.ResultTypes.exists_resultTerms (hsig : sig.Distinct)
    (hord : sig.LiftsInOrder) {j g k' : Nat} {Δ Γ : Scope} {c : Constructor j g k' Δ}
    {I : Instance j g} {names : List Name} {ls : Fin k' → Level k} {as : InstanceArgs k Γ Δ}
    {ρ : Lifting k Γ Γ} (hρ : ∀ {a} (x : Var Γ a), ρ.motive x = none)
    (hid : ∀ {a} (x : Var Γ a), ρ.ren x = x) {ps' : List Parameter}
    {R : Telescope k (Γ.extend (c.params I).length) ps'} {πs : List Grade}
    (h : Constructor.ResultTypes sig v c I names ls as ρ R πs) (hv : ρ.Varying nv)
    (φ : Name → Term k
      ((Γ.extend (List.replicate nv (⟨.zero, .zero⟩ : Parameter)).length).extend 1))
    (ts : Args k Γ (c.params I)) :
    ∃ rs : Args k Γ ps', Constructor.ResultTerms sig v c I names ls as ρ φ ts rs :=
  Telescope.exists_resultTerms hsig hord hρ hid h hv φ ts

end Sic.Core
