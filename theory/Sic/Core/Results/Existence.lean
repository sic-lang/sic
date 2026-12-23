module

public import Sic.Core.Lifting.Extension
public import Sic.Core.Lifting.Instantiation
public import Sic.Core.Results.Agreement
import Sic.Core.Lifting.Functionality
import Sic.Core.Lifting.Observations
import Sic.Core.Results.Branches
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

/-- The results `ℱ` of the types that the nesting `λ` holds are over as many parameters that vary as
the motives that the lifting `ρ` gives these types. -/
def BlockResults.OverVarying {Γ : Scope} (ℱ : BlockResults k Γ) (ρ : Lifting k Γ Γ)
    (n : Nest Name) : Prop :=
  ∀ E b, n.Holds E → ρ.block E = some b → b.varying = (ℱ E).1

theorem Lifting.Varying.overVarying {Γ : Scope} {ρ : Lifting k Γ Γ} (h : ρ.Varying nv)
    (ℱ : Name →
      Term k ((Γ.extend (List.replicate nv (⟨.zero, .zero⟩ : Parameter)).length).extend 1))
    (n : Nest Name) : (BlockResults.ofBlock ℱ).OverVarying ρ n :=
  fun E b _ hb => h E b hb

/-- Each term of the type `A`, whose nesting is `λ`, substituted by a substitution of its lifting
`ρ`, has a recursive result, whatever the results of the terms of the types of the block are.
The binder `n` stands for `λ`. -/
def Term.HasResult (sig : Signature) (v : Lifting.Variables) {Γ' Γ : Scope} (ρ : Lifting k Γ' Γ)
    (n : Nest Name) (A : Term k Γ) : Prop :=
  ∀ (Γ₂ : Scope) (θ : Subst k Γ₂ Γ) (θ' : Subst k Γ₂ Γ') (ρ₂ : Lifting k Γ₂ Γ₂),
    Lifting.Substitutes θ θ' ρ ρ₂ → ∀ ℱ : BlockResults k Γ₂, ℱ.OverVarying ρ₂ n → ∀ t : Term k Γ₂,
      ∃ e, Term.NestedResult sig v ρ₂ ℱ n (A.subst θ) t e

namespace Term.HasResult

variable {Γ' Γ : Scope} {ρ : Lifting k Γ' Γ} {n : Nest Name}

theorem subst {A : Term k Γ} (h : Term.HasResult sig v ρ n A) {Δ' Δ : Scope} {θ : Subst k Δ Γ}
    {θ' : Subst k Δ' Γ'} {ρ' : Lifting k Δ' Δ} (hs : Lifting.Substitutes θ θ' ρ ρ') :
    Term.HasResult sig v ρ' n (A.subst θ) := by
  intro Γ₂ θ₂ θ₂' ρ₂ hs₂ ℱ hℱ t
  obtain ⟨e, he⟩ := h _ _ _ _ (hs.comp hs₂) ℱ hℱ t
  rw [← Term.subst_subst_of (fun _ => rfl) A] at he
  exact ⟨e, he⟩

theorem of_weaken {e : Scope.Entry} {A : Term k Γ}
    (h : Term.HasResult sig v (ρ.weaken (e := e)) n A) : Term.HasResult sig v ρ n A := by
  intro Γ₂ θ θ' ρ₂ hs ℱ hℱ t
  exact h _ _ _ _ (hs.ofSnoc (.sort ⟨.prop, .zero⟩)) ℱ hℱ t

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

/-- The motives of the types that the nesting of a type does not hold do not matter to its results.
-/
theorem agree {P : Name → Prop} {ρ' : Lifting k Γ' Γ} {A : Term k Γ}
    (h : Term.HasResult sig v ρ n A) (hP : ∀ E, n.Holds E → P E)
    (hρ : Lifting.AgreesOn P ρ ρ') : Term.HasResult sig v ρ' n A := by
  intro Γ₂ θ θ' ρ₂ hs ℱ hℱ t
  let ρ₃ : Lifting k Γ₂ Γ₂ := { ρ₂ with block := fun E => (ρ.block E).map (·.subst θ θ') }
  have hs₃ : Lifting.Substitutes θ θ' ρ ρ₃ :=
    { ren := fun x => (congrArg (fun α : Ren Γ' Γ => θ' (α x)) hρ.ren.symm).trans (hs.ren x)
      motive := fun x => (hρ.motive x).symm.trans (hs.motive x)
      motive' := hs.motive'
      block := fun _ => rfl }
  have hρ₃ : Lifting.AgreesOn P ρ₃ ρ₂ :=
    ⟨rfl, fun _ => rfl, fun E hE => (hs.block E).trans (congrArg _ (hρ.block E hE))⟩
  obtain ⟨e, he⟩ := h _ _ _ _ hs₃ ℱ
    (fun E b hE hb => hℱ E b hE ((hρ₃.block E (hP E hE)).trans hb)) t
  exact ⟨e, he.agree hP hρ₃ fun _ _ => rfl⟩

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

/-- The motives of the types that the nestings of the variables do not hold do not matter to the
results of a substitution. -/
theorem agree {P : Name → Prop} {ρ' : Lifting k Γ' Γ} (h : Subst.HasResults sig v θ ρ @ν)
    (hP : ∀ E, Nesting.Holds E @ν → P E) (hρ : Lifting.AgreesOn P ρ ρ') :
    Subst.HasResults sig v θ ρ' @ν :=
  fun a x hx => (h a x hx).agree (fun E hE => hP E ⟨a, x, hE⟩) (hρ.liftN _)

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
theorem ofArgs_drop {Ξ Δ : Scope} {n : Nat} {mark : Name → Option Name}
    {as : InstanceArgs k Ξ (Δ.extend n)} {Λ : Nesting Name Ξ} {θ₀ : Subst k Γ Δ}
    (h : Subst.HasResults sig v θ₀ ρ (Nesting.ofArgs ((as.uniform n).nest mark Λ))) :
    Subst.HasResults sig v θ₀ ρ
      (Nesting.ofArgs ((Nest.ofArgs (as.nest mark Λ)).args.drop n)) := by
  unfold Nest.ofArgs
  split
  · exact fun _ x hx => absurd (by simpa [Nest.args] using Nesting.ofArgs_nil x) hx
  · rw [Nest.args, InstanceArgs.drop_nest]
    exact h

end Subst.HasResults

/-! ## Liftings Whose Instances Have Results

A signature has the results of its liftings when every instance of each lifting that it declares has
results. -/

/-- The name `E` is not that of a lifting that the signature declares: a position that holds `E` is
not one that a corecursor of these liftings gives the type that it lifts. -/
def Signature.NotLifting (sig₁ : Signature) (E : Name) : Prop :=
  ∀ (decl : TypeDeclaration) (D : Name) (S : List Nat) (ns : List Name)
    (body : decl.LiftingBody S ns),
    .typeDeclaration (decl.lifting D S ns body) ∈ sig₁ → E ≠ Lifting.name D S

/-- Each term of an instance of a type lifted by a lifting that the signature `Σ₁` declares has a
recursive result in the signature `Σ`, when the terms of the arguments of the instance with a
position have, and when these positions hold none of the liftings that `Σ₁` declares. -/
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
      (∀ E, n.Holds E → sig₁.NotLifting E) →
      ∀ ℱ : BlockResults k Γ, ℱ.OverVarying ρ n → ∀ t : Term k Γ,
        ∃ e, Term.NestedResult sig v ρ ℱ n (.inst D qs ls ps as) t e

/-! ## Results of a Type Lifted by a Declaration

A type that the declaration of a lifting lifts has results under each instantiation of the lifting
whose arguments have results. -/

/-- A term of a type of the block, at a position to which the lifting gives a motive, has a
recursive result. -/
theorem Term.HasResult.block {Γ' Γ Δ : Scope} {ρ : Lifting k Γ' Γ} {E D : Name}
    {qs : List Quality} {ls : List (Level k)} {ps : List Grade} {b : Lifting.BlockMotive k Γ' Γ}
    {as : InstanceArgs k Γ (Δ.extend b.varying)} (hE : ρ.block E = some b) :
    Term.HasResult sig v ρ (.direct E) (.inst D qs ls ps as) := by
  intro Γ₂ θ θ' ρ₂ hs ℱ hℱ t
  have hb : ρ₂.block E = some (b.subst θ θ') := (hs.block E).trans (by rw [hE]; rfl)
  have hv := hℱ E _ .direct hb
  rcases hr : ℱ E with ⟨n, r⟩
  rw [hr] at hv
  obtain rfl : b.varying = n := hv
  rw [Term.subst]
  exact ⟨_, .block_of hb hr⟩

mutual

theorem Term.Lifts.hasResult_instantiate
    (hsub : ∀ decl, Entry.typeDeclaration decl ∈ sig₁ → Entry.typeDeclaration decl ∈ sig)
    (hM : Signature.LiftingsHaveResults sig₁ sig) {mark mark' : Name → Option Name}
    (hmark : ∀ D E, mark' D = some E → sig₁.NotLifting E) :
    {Δ' Δ : Scope} → {ρ : Lifting k Δ' Δ} → {n : Nest Name} → {e : Term k Δ'} → {A : Term k Δ} →
      {A' : Term k Δ'} → {m : Lifting.Result k} → Term.Lifts sig₁ v ρ n e A A' m →
      n = A.nest mark Nesting.plain →
      ∀ {Γ' Γ : Scope} {θ : Subst k Γ Δ} {θ' : Subst k Γ' Δ'} {ρ' : Lifting k Γ' Γ}
        {ν : Nesting Name Δ}, Lifting.Instantiates sig v θ θ' ρ ρ' @ν →
          Lifting.InstantiatesBlocks θ θ' ρ ρ' mark mark' →
          (∀ E, Nesting.Holds E @ν → sig₁.NotLifting E) → Subst.HasResults sig v θ ρ' @ν →
            Term.HasResult sig v ρ' (A.nest mark' @ν) (A.subst θ)
  | _, _, _, _, _, _, _, _, .var (x := x) (y := y) (m := m) (ts := ts) hx _, _, _, _, θ, _, ρ',
      ν, hI, _, _, ho => by
    obtain ⟨B', -, hL⟩ := hI.lifted x y m hx
    have hν : ν x ≠ .plain := fun h =>
      hL.not_avoidsLifted h (Term.avoidsLifted_of_none hI.motive' _ (θ x))
    rw [Term.subst]
    exact (ho _ x hν).instantiate hI.motive' (ts.subst θ)
  | _, _, _, _, _, _, _, _, .block (E := E) (D := D) (b := b) hE, hn, _, _, θ, θ', _, _, _, hB, _,
      _ => by
    have hD : mark D = some E := by
      rw [Term.nest] at hn
      cases hD : mark D with
      | none =>
        rw [hD] at hn
        exact absurd hn.symm (Nest.ofArgs_ne_direct _ _)
      | some E' =>
        rw [hD] at hn
        cases hn
        rfl
    obtain ⟨E', hE', hb⟩ := hB.marked D E b hD hE
    simp only [Term.subst, Term.nest, hE']
    exact .block (b := b.subst θ θ') hb
  | _, _, ρ, _, _, _, _, _, .inst (decl := decl) (D := D) (qs := qs) (ls := ls) (ps := ps)
      (as := as) (νs := νs) (asu := asu) h hD hn hInst hνs hasu has hvl hvn hS hL _, hn₀, _, _, θ,
      _, _, ν, hI, hB, hν, ho => by
    intro Γ₂ w w' ρ₂ hs ℱ hℱ t
    obtain ⟨hm, hm'⟩ := hB.of_not_direct hn hn₀
    have hns : ∀ (a : Scope.Entry) (x : Var _ a),
        Nesting.ofArgs νs x = Nesting.ofArgs (asu.nest mark Nesting.plain) x := fun a x => by
      rw [← hνs, hn₀, ← hasu, Term.nest, hm]
      exact Nesting.ofArgs_args_drop decl.varying mark Nesting.plain as x
    have has₀ := (has.ofTypeDeclarations hsub).instantiate hns hI hB
    have ho₀ := has.hasResults_instantiate hsub hM hmark hns hI hB hν ho
    rw [← hasu] at has₀ ho₀
    have has' := (InstanceArgs.Lifts.ofArgs_drop has₀).subst hs
    have ho' := (Subst.HasResults.ofArgs_drop ho₀).substArgs hs
    rw [← InstanceArgs.uniform_subst, ← InstanceArgs.uniform_subst] at has' ho'
    have hN : ∀ E, ((Term.inst D qs ls ps as).nest mark' @ν).Holds E → sig₁.NotLifting E :=
      fun E hE => (Term.holds_nest _ hE).elim (fun ⟨D, hD⟩ => hmark D E hD) (hν E)
    simp only [Term.subst, Term.nest, hm'] at hN hℱ ⊢
    refine hM _ v (hsub _ h) hD hL hs.motive' (fun E => Nest.ofArgs_ne_direct _ E) hInst rfl rfl
      has' (Nest.ofArgs_take_plain ?_) hS ho' hN ℱ hℱ t
    rw [Args.nest_of_unmarked hB.unmarked _ _ (Nest.varying_plain_of_ofArgs
      (by rwa [hn₀, Term.nest, hm] at hvn))]
    refine Args.nest_eq_plain_of_avoids fun x hx => hvl x ?_
    cases hm : ρ.motive x with
    | none => exact absurd (hI.plain x hm) hx
    | some _ => rfl

theorem InstanceArgs.Lifts.hasResults_instantiate
    (hsub : ∀ decl, Entry.typeDeclaration decl ∈ sig₁ → Entry.typeDeclaration decl ∈ sig)
    (hM : Signature.LiftingsHaveResults sig₁ sig) {mark mark' : Name → Option Name}
    (hmark : ∀ D E, mark' D = some E → sig₁.NotLifting E) :
    {Δ' Δ : Scope} → {ρ : Lifting k Δ' Δ} → {ns : List (Nest Name)} → {Ξ : Scope} →
      {as : InstanceArgs k Δ Ξ} → {S : List Nat} → {ms : List (Lifting.Result k)} → {Ξ' : Scope} →
      {as' : InstanceArgs k Δ' Ξ'} → InstanceArgs.Lifts sig₁ v ρ ns as S ms as' →
      (∀ (a : Scope.Entry) (x : Var Ξ a),
        Nesting.ofArgs ns x = Nesting.ofArgs (as.nest mark Nesting.plain) x) →
      ∀ {Γ' Γ : Scope} {θ : Subst k Γ Δ} {θ' : Subst k Γ' Δ'} {ρ' : Lifting k Γ' Γ}
        {ν : Nesting Name Δ}, Lifting.Instantiates sig v θ θ' ρ ρ' @ν →
          Lifting.InstantiatesBlocks θ θ' ρ ρ' mark mark' →
          (∀ E, Nesting.Holds E @ν → sig₁.NotLifting E) → Subst.HasResults sig v θ ρ' @ν →
            Subst.HasResults sig v (as.subst θ).toSubst ρ' (Nesting.ofArgs (as.nest mark' @ν))
  | _, _, _, _, _, _, _, _, _, _, .nil, _, _, _, _, _, _, _, _, _, _, _ => fun _ x => nomatch x
  | _, _, _, ns, _, _, _, _, _, _, .lifted (a := a) (as := as) (B := B) has hB, hns, _, _, _, _, _,
      _, hI, hBl, hν, ho => by
    have hz : ns.headD .plain = B.nest mark Nesting.plain := by
      have h := hns _ .zero
      rw [Nesting.ofArgs_zero, Nesting.ofArgs_zero, InstanceArgs.nest, Nesting.liftN_plain_eq] at h
      exact h
    have hs : ∀ (a : Scope.Entry) (x : Var _ a), Nesting.ofArgs ns.tail x =
        Nesting.ofArgs (as.nest mark Nesting.plain) x := fun _ x => by
      have h := hns _ (.succ x)
      rw [Nesting.ofArgs_succ, Nesting.ofArgs_succ] at h
      exact h
    intro a' x
    cases x with
    | zero =>
      exact fun _ => (hB.hasResult_instantiate hsub hM hmark hz
        (hI.liftN a.params.length).weaken (hBl.liftN a.params.length).weaken
        (fun E hE => hν E (hE.of_liftN _)) ((ho.liftN a.params.length hI.motive').weaken
          (hI.liftN a.params.length).motive')).of_weaken
    | succ x => exact fun hx =>
      has.hasResults_instantiate hsub hM hmark hs hI hBl hν ho _ x hx
  | _, _, _, ns, _, _, _, _, _, _, .absent (a := a) (as := as) (B := B) has hB hn, hns, _, _, _, _,
      _, _, hI, hBl, hν, ho => by
    have hz : B.nest mark Nesting.plain = .plain := by
      have h := hns _ .zero
      rw [Nesting.ofArgs_zero, Nesting.ofArgs_zero, InstanceArgs.nest, Nesting.liftN_plain_eq] at h
      exact h.symm.trans hn
    have hs : ∀ (a : Scope.Entry) (x : Var _ a), Nesting.ofArgs ns.tail x =
        Nesting.ofArgs (as.nest mark Nesting.plain) x := fun _ x => by
      have h := hns _ (.succ x)
      rw [Nesting.ofArgs_succ, Nesting.ofArgs_succ] at h
      exact h
    intro a' x
    cases x with
    | zero =>
      intro hx
      refine absurd ((Term.nest_of_unmarked hBl.unmarked (fun _ _ => rfl) _ B hz).trans
        (Term.nest_eq_plain_of_avoids fun z hz => hB z ?_)) hx
      cases hm : (Lifting.liftN a.params.length _).motive z with
      | none => exact absurd ((hI.liftN a.params.length).plain z hm) hz
      | some _ => rfl
    | succ x => exact fun hx =>
      has.hasResults_instantiate hsub hM hmark hs hI hBl hν ho _ x hx

end

/-! ## Results of a Type Lifted

A type lifted has results when the liftings of the signature have them and when its positions hold
none of these liftings. -/

mutual

theorem Term.Lifts.hasResult (hM : Signature.LiftingsHaveResults sig sig) :
    {Γ' Γ : Scope} → {ρ : Lifting k Γ' Γ} → {n : Nest Name} → {e : Term k Γ'} → {A : Term k Γ} →
      {A' : Term k Γ'} → {m : Lifting.Result k} → Term.Lifts sig v ρ n e A A' m →
      (∀ E, n.Holds E → sig.NotLifting E) → Term.HasResult sig v ρ n A
  | _, _, _, _, _, _, _, _, .var hx _, _ => by
    intro Γ₂ θ θ' ρ₂ hs
    exact nomatch (hs.motive _).symm.trans hx
  | _, _, _, _, _, _, _, _, .block hE, _ => .block hE
  | _, _, _, _, _, _, _, _, .inst h hD hn hI hνs hasu has _ hvn hS hL _, hN => by
    intro Γ₂ θ θ' ρ₂ hs ℱ hℱ t
    rw [Term.subst]
    exact hM _ v h hD hL hs.motive' hn hI hνs (by rw [InstanceArgs.uniform_subst, hasu])
      (has.subst hs) hvn hS ((has.hasResults hM fun μ hμ E hE =>
        hN E (.of_args (hνs ▸ hμ) hE)).substArgs hs) hN ℱ hℱ t

theorem InstanceArgs.Lifts.hasResults (hM : Signature.LiftingsHaveResults sig sig) :
    {Γ' Γ : Scope} → {ρ : Lifting k Γ' Γ} → {ns : List (Nest Name)} → {Δ : Scope} →
      {as : InstanceArgs k Γ Δ} → {S : List Nat} → {ms : List (Lifting.Result k)} → {Δ' : Scope} →
      {as' : InstanceArgs k Γ' Δ'} → InstanceArgs.Lifts sig v ρ ns as S ms as' →
      (∀ μ ∈ ns, ∀ E, μ.Holds E → sig.NotLifting E) →
        Subst.HasResults sig v as.toSubst ρ (Nesting.ofArgs ns)
  | _, _, _, _, _, _, _, _, _, _, .nil, _ => fun _ x => nomatch x
  | _, _, _, ns, _, _, _, _, _, _, .lifted has hB, hN => fun _ x =>
    match x with
    | .zero => fun _ => by
      show Term.HasResult sig v _ (Nesting.ofArgs ns .zero) _
      rw [Nesting.ofArgs_zero]
      exact (hB.hasResult hM fun E hE => hN _ (Nest.mem_of_headD hE) E hE).of_weaken
    | .succ x => fun hx => by
      show Term.HasResult sig v _ (Nesting.ofArgs ns (.succ x)) _
      rw [Nesting.ofArgs_succ]
      exact has.hasResults hM (fun μ hμ => hN μ (List.mem_of_mem_tail hμ)) _ x
        fun h => hx ((Nesting.ofArgs_succ ns x).trans h)
  | _, _, _, ns, _, _, _, _, _, _, .absent has _ hn, hN => fun _ x =>
    match x with
    | .zero => fun hx => absurd ((Nesting.ofArgs_zero ns).trans hn) hx
    | .succ x => fun hx => by
      show Term.HasResult sig v _ (Nesting.ofArgs ns (.succ x)) _
      rw [Nesting.ofArgs_succ]
      exact has.hasResults hM (fun μ hμ => hN μ (List.mem_of_mem_tail hμ)) _ x
        fun h => hx ((Nesting.ofArgs_succ ns x).trans h)

end

/-! ## Results of an Instance Lifted

An instance of a lifting that the signature declares has results when the arguments lifted have
them. -/

/-- The lifting of the results of a type declaration gives, at an instance, the motives of the
branches of the corecursor: the lifting of `D` in the scope of a destructor marks `D` by its name,
and the branches mark it by the name of the lifting. -/
theorem TypeDeclaration.AsMany.instantiatesBlocks_inBranches {decl : TypeDeclaration}
    {qs : List Quality} {ls : List (Level k)} {ps : List Grade} (hI : decl.AsMany qs ls ps)
    {D : Name} (hD : D ∈ decl.names) {S : List Nat} {ns : List Name} {body : decl.LiftingBody S ns}
    {ms : List (Lifting.Result k)} (hm : ms.length = S.length) {Γ Ξ : Scope} {ρ : Lifting k Γ Γ}
    {as : InstanceArgs k Γ decl.scope} {asu : InstanceArgs k Γ decl.uniformScope}
    (hasu : as.uniform decl.varying = asu)
    (as' : InstanceArgs k Γ (decl.uniformScope.lifted S))
    (bs' : Args k (Γ.extend (decl.varyingParams.length + 1))
      (List.replicate (decl.varying + 1) ⟨.zero, .zero⟩))
    (β : Ren Ξ ((decl.uniformScope.lifted S).extend (decl.varying + 1)))
    {θ' : Subst k (Γ.extend (decl.varyingParams.length + 1)) Ξ}
    (hβ : ∀ {a} (z : Var ((decl.uniformScope.lifted S).extend (decl.varying + 1)) a),
      θ' (β z) =
        ((as'.subst (Ren.toSubst (Ren.weakenN (decl.varyingParams.length + 1)))).withVarying
          bs').toSubst z)
    {ρ₁ : Lifting k Ξ (decl.uniformScope.extend (decl.varying + 1))}
    (hρ₁ : ∀ E, ρ₁.block E = ((decl.liftingScope D S (hI.lifting v hm).inst).block E).map fun b =>
      (b.rename β).substLevels ((ls ++ ms.map (·.level)).getFin (hI.length_lifted hm))) :
    Lifting.InstantiatesBlocks
      ((asu.subst (Ren.toSubst (Ren.weakenN (decl.varyingParams.length + 1)))).withVarying
        (((Args.bound decl.varyingParams).rename (Ren.weakenTop _)).snocVarying
          decl.liftingTop)).toSubst θ'
      (ρ₁.positions (hI.lifted D ns body v hm).sort v.recursion)
      (ρ.inBranches hI D (Lifting.name D S) (hI.lifted D ns body v hm).sort v.recursion as
        (decl.liftedInstanceAt (Lifting.name D S) (qs ++ [v.quality]) (ls ++ ms.map (·.level))
          (v.grades ps ms) (as'.rename (Ren.weakenN (decl.varyingParams.length + 1)))))
      (Nest.marks decl.names id) (Nest.marks [D] fun _ => Lifting.name D S) where
  unmarked := Nest.marks_singleton_eq_none hD id _
  marked := fun E E' b hE hb => by
    have hEE : E' = E := by
      unfold Nest.marks at hE
      split at hE <;> cases hE
      rfl
    subst hEE
    obtain ⟨b₁, hb₁, rfl⟩ := Option.map_eq_some_iff.1 (show (ρ₁.block E').map _ = some b from hb)
    rw [hρ₁ E'] at hb₁
    obtain ⟨b₂, hb₂, rfl⟩ := Option.map_eq_some_iff.1 hb₁
    have hb₂' : (if E' = D then some (decl.liftingBlock D S (hI.lifting v hm).inst) else none) =
      some b₂ := hb₂
    split at hb₂'
    · next h =>
      subst h
      cases hb₂'
      refine ⟨_, ite_eq_left (List.mem_singleton.2 rfl), ?_⟩
      rw [Lifting.BlockMotive.positions_subst,
        hI.liftingBlock_instantiate _ hm _ _ _ _ bs' β _ hβ, ← InstanceArgs.rename_eq_subst,
        ← InstanceArgs.rename_eq_subst, ← hasu, ← InstanceArgs.liftingBound_eq]
      exact ite_eq_left rfl
    · cases hb₂'

theorem TypeDeclaration.Lifts.hasResult (hsig : sig.Distinct)
    (hsub : ∀ decl, Entry.typeDeclaration decl ∈ sig₁ → Entry.typeDeclaration decl ∈ sig)
    (hM : Signature.LiftingsHaveResults sig₁ sig) {decl : TypeDeclaration} {D : Name}
    {S : List Nat} {ns : List Name}
    {body : decl.LiftingBody S ns}
    (hdecl : .typeDeclaration decl ∈ sig) (hLd : decl.Lifts sig₁ D S body)
    (hNS : sig₁.NotLifting (Lifting.name D S))
    (hL : .typeDeclaration (decl.lifting D S ns body) ∈ sig) {Γ : Scope} {ρ : Lifting k Γ Γ}
    (hρ : ∀ {a} (x : Var Γ a), ρ.motive x = none) {n : Nest Name} {qs : List Quality}
    {ls : List (Level k)} {ms : List (Lifting.Result k)} {ps : List Grade}
    {as : InstanceArgs k Γ decl.scope} {νs : List (Nest Name)}
    {asu : InstanceArgs k Γ decl.uniformScope} {Δ' : Scope}
    {as' : InstanceArgs k Γ Δ'} (hn : ∀ E, n ≠ .direct E)
    (hI : decl.AsMany qs ls ps) (hνs : n.args.drop decl.varying = νs)
    (hasu : as.uniform decl.varying = asu) (has : InstanceArgs.Lifts sig v ρ νs asu S ms as')
    (hvn : ∀ μ ∈ n.args.take decl.varying, μ = .plain) (hS : S ≠ [])
    (ho : Subst.HasResults sig v asu.toSubst ρ (Nesting.ofArgs νs))
    (hN : ∀ E, n.Holds E → E ≠ Lifting.name D S ∧ sig₁.NotLifting E)
    (ℱ : BlockResults k Γ) (hℱ : ℱ.OverVarying ρ n) (t : Term k Γ) :
    ∃ e, Term.NestedResult sig v ρ ℱ n (.inst D qs ls ps as) t e := by
  obtain ⟨T, hT, hn', hb⟩ := id hLd
  have hTs : sig.HasCodataType D decl T := ⟨hdecl, hT, hn'⟩
  have hqp' := hI.lifting v has.length_eq
  obtain ⟨hΔ, -⟩ := has.instantiates hρ S
    (fun i => (decl.liftingMotive S hqp'.inst i).substLevels
      ((ls ++ ms.map (·.level)).getFin (hI.length_lifted has.length_eq)))
    (fun _ _ => Iff.rfl)
    (fun j h₁ h₂ => TypeDeclaration.liftingMotive_inst has.nodup hI has.length_eq j h₁ h₂)
  subst hΔ
  have hNs : ∀ μ ∈ νs, ∀ E, μ.Holds E → n.Holds E := fun μ hμ E hE => .of_args (hνs ▸ hμ) hE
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
  let κ := (hI.lifted D ns body v has.length_eq).sort
  let T' := decl.liftedInstanceAt (Lifting.name D S) (qs ++ [v.quality]) (ls ++ ms.map (·.level))
    (v.grades ps ms) (as'.rename (Ren.weakenN (decl.varyingParams.length + 1)))
  -- The branches differ from the scope of the term by the motive of the type lifted alone.
  have hag := Lifting.AgreesOn.of_set (ρ.liftN (decl.varyingParams.length + 1)) (Lifting.name D S)
    ((hI.liftedMotive D κ.level (as.liftingBound decl) T').positions κ v.recursion)
  have hargs : ∀ E, Nesting.Holds E (Nesting.liftN (decl.varying + 1)
      (Nesting.ofArgs (Δ := decl.uniformScope) νs)) → n.Holds E := fun E hE =>
    have ⟨μ, hμ, h⟩ := (hE.of_liftN _).of_ofArgs
    hNs μ hμ E h
  -- The branch `g` of a destructor: the result of its observation.
  let Branch : ∀ {d : Name} {p q ς : Grade} {ps₁ : List Parameter} {Ξ : Scope}
      {Θ : Telescope decl.levels Ξ ps₁} {B : Term decl.levels (Ξ.extend ps₁.length)}
      {ψ : ResultOwnership Grade ps₁.length}, (T.body hI.inst).Pos d p q ς Ξ Θ B ψ →
        Term k (((Γ.extend (decl.varyingParams.length + 1)).extend 0).extend ps₁.length) → Prop :=
    fun {d _ _ _ ps₁ _ _ B _} hd g =>
      Term.NestedResult sig v
        ((ρ.inBranches hI D (Lifting.name D S) κ v.recursion as T').liftN ps₁.length)
        ((ℱ.inBranches decl (Lifting.name D S) κ v.recursion T').weakenN ps₁.length)
        (B.nest (Nest.marks [D] fun _ => Lifting.name D S)
          (Nesting.liftN ps₁.length (hd.nesting (Nesting.liftN decl.varying (Nesting.ofArgs νs)))))
        ((B.substLevels hI.levelSubst).subst
          (Subst.liftN _ (hd.obsSubstOf D qs ls ps (as.liftingBound decl) decl.liftingTop)))
        (decl.liftingTop.observation D qs ls ps (as.liftingBound decl) d ps₁) g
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
    obtain ⟨_, -, ρ₁, e₀, A₀, A₀', hL₁, ⟨β, hβ, hbl⟩, hIs, -, -, ⟨β', hA₀, hNests⟩, -, hA, -⟩ :=
      hLd.result hsig hTs hρ₁ hI has₁ ((Args.bound decl.varyingParams).rename (Ren.weakenTop _))
        decl.liftingTop hpos hd' (fun _ _ => .sort ⟨.prop, .zero⟩)
    obtain ⟨_, -, hL₂⟩ := hL₁.positions κ v.recursion
    rw [Lifting.positions_liftN] at hL₂
    have hnest : ∀ (mark : Name → Option Name) (Λ : Nesting Name decl.uniformScope),
        A₀.nest mark (Nesting.liftN ps₁.length (Nesting.liftN (decl.varying + 1) Λ)) =
          B.nest mark (Nesting.liftN ps₁.length (hpos.nesting (Nesting.liftN decl.varying Λ))) :=
      fun mark Λ => by
        rw [hA₀, Term.nest_substLevels,
          Term.nest_subst_of (Subst.Nests.liftN ps₁.length (@hNests _ Λ)),
          Term.nest_substLevels]
    have hplain : B.blockNest decl.names = A₀.nest (Nest.marks decl.names id) Nesting.plain := by
      have h := hnest (Nest.marks decl.names id) Nesting.plain
      rw [Nesting.liftN_plain_eq, Nesting.liftN_plain_eq, Nesting.liftN_plain_eq,
        hpos.nesting_plain, Nesting.liftN_plain_eq] at h
      exact h.symm
    have hBl := hI.instantiatesBlocks_inBranches (body := body) (ρ := ρ)
      (hn' ▸ decl.codata_name_mem_names hT) has.length_eq
      hasu as' _ β hβ hbl
    have hIs' : Lifting.Instantiates sig v _ _ (ρ₁.positions κ v.recursion)
        (ρ.inBranches hI D (Lifting.name D S) κ v.recursion as T') _ :=
      { ren := hIs.ren
        motive' := hIs.motive'
        plain := hIs.plain
        lifted := fun x y m hx => by
          obtain ⟨B', hB', hL⟩ := hIs.lifted x y m hx
          exact ⟨B', hB', hL.agree (fun E hE => (hN E (hargs E ⟨_, x, hE⟩)).1)
            (hag.liftN _).weaken⟩ }
    have ho₂ := (ho₁.withVarying (((Args.bound decl.varyingParams).rename
      (Ren.weakenTop _)).snocVarying decl.liftingTop)).agree (fun E hE => (hN E (hargs E hE)).1) hag
    have hres := hL₂.hasResult_instantiate (mark := Nest.marks decl.names id)
      (mark' := Nest.marks [D] fun _ => Lifting.name D S) hsub hM (fun E E' hE => by
        unfold Nest.marks at hE
        split at hE <;> cases hE
        exact hNS) hplain (hIs'.liftN ps₁.length) (hBl.liftN ps₁.length)
      (fun E hE => (hN E (hargs E (hE.of_liftN _))).2) (ho₂.liftN ps₁.length hIs'.motive')
    rw [hnest, hA, ← hbound] at hres
    obtain ⟨g, hg⟩ := hres _ _ _ _ (Lifting.Substitutes.refl (hIs'.liftN ps₁.length).motive')
      ((ℱ.inBranches decl (Lifting.name D S) κ v.recursion T').weakenN ps₁.length)
      (fun E b hE hb => by
        rw [Lifting.liftN_block] at hb
        obtain ⟨b₀, hb₀, rfl⟩ := Option.map_eq_some_iff.1 hb
        show b₀.varying = (ℱ.inBranches decl (Lifting.name D S) κ v.recursion T' E).1
        unfold BlockResults.inBranches BlockResults.set
        have hb₀' : (if E = Lifting.name D S then some _ else _) = some b₀ := hb₀
        split at hb₀'
        · next h =>
          rw [ite_eq_left h]
          cases hb₀'
          rfl
        · next h =>
          rw [ite_eq_right h]
          obtain ⟨μ, hμ, h'⟩ := (hpos.holds_nest hE).resolve_left h
          rw [Lifting.liftN_block] at hb₀'
          obtain ⟨b₁, hb₁, rfl⟩ := Option.map_eq_some_iff.1 hb₀'
          exact hℱ E b₁ (hNs μ hμ E h') hb₁)
      (decl.liftingTop.observation D qs ls ps (as.liftingBound decl) ns[i] ps₁)
    rw [Term.subst_id_of (fun _ => rfl)] at hg
    refine ⟨⟨decl.varyingParams.length + 1, 0, ps₁.length, g⟩, fun d hd'' => ?_⟩
    cases (List.getElem?_eq_getElem hi).symm.trans hd''
    exact ⟨p, q, ς, ps₁, Ξ, Θ, B, ψ, hpos, g, rfl, hg⟩
  obtain ⟨gs, hgl, hgs⟩ := DestructorBranches.exists_of_forall ns.length _ destructor_branches
  refine ⟨_, .inst hTs hn hI hνs hasu has hvn hS hL hgl ?_
    (fun μ hμ hE => (hN _ (hNs μ hμ _ hE)).1 rfl) ?_⟩
  · intro i d hi
    obtain ⟨b, hb', hQ⟩ := hgs i (List.getElem?_eq_some_iff.1 hi).1
    obtain ⟨p, q, ς, ps₁, Ξ, Θ, B, ψ, hpos, g, rfl, -⟩ := hQ d hi
    exact ⟨p, q, ς, ps₁, Ξ, Θ, B, ψ, hpos, g, hb'⟩
  · intro i d p q ς ps₁ Ξ Θ B ψ g hi hpos hg
    obtain ⟨b, hb', hQ⟩ := hgs i (List.getElem?_eq_some_iff.1 hi).1
    obtain ⟨p₀, q₀, ς₀, ps₀, Ξ₀, Θ₀, B₀, ψ₀, hpos₀, g₀, rfl, hN⟩ := hQ d hi
    exact Destructors.Pos.forall_of (hsig.destructors_nodup hTs)
      (motive := fun {_ _ _ ps₂ _ _ _ _} h =>
        ∀ g' : Term k (((Γ.extend (decl.varyingParams.length + 1)).extend 0).extend ps₂.length),
          gs.get i = some ⟨decl.varyingParams.length + 1, 0, ps₂.length, g'⟩ → Branch h g')
      hpos₀ (fun g' hg' => DestructorBranches.get_inj hb' hg' ▸ hN) hpos g hg

/-! ## Signatures Whose Liftings Have Results

A signature that declares each lifting after the destructors that it lifts has the results of all
its liftings. -/

/-- The name of a lifting that a signature of distinct names declares is that of no lifting declared
before it. -/
theorem Signature.Distinct.notLifting {decl : TypeDeclaration} {D : Name} {S : List Nat}
    {ns : List Name} {body : decl.LiftingBody S ns} : {pre sig : Signature} → sig.Distinct →
      sig = pre ++ .typeDeclaration (decl.lifting D S ns body) :: sig₁ →
        sig₁.NotLifting (Lifting.name D S)
  | [], _, h, he => by
    subst he
    intro decl' D' S' ns' body' h' hE
    exact h.2.2.1 _ h' (Lifting.name D S) (List.mem_cons_self) (hE ▸ List.mem_cons_self)
  | _ :: pre, _, h, he => by
    subst he
    exact Signature.Distinct.notLifting (pre := pre) h.1 rfl

/-- The fields of a constructor of a block of data types hold at their positions no lifting that the
signature declares, since a lifting is a codata type. -/
theorem Signature.Distinct.notLifting_of_nest (hsig : sig.Distinct) {decl : TypeDeclaration}
    (h : .typeDeclaration decl ∈ sig)
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} (hT : T ∈ decl.dataTypes)
    (c : Constructor decl.sorts decl.grades decl.levels decl.scope)
    (I : Instance decl.sorts decl.grades) :
    ∀ μ ∈ (c.fields I).nest decl.names, ∀ E, μ.Holds E → sig.NotLifting E := by
  intro μ hμ E hE decl' D S ns body h' hN
  have hE' : E ∈ decl.names := Telescope.mem_names_of_nest _ hμ hE
  cases Entry.typeDeclaration.inj (hsig.entry_unique h h' (n := E) hE'
    (hN ▸ List.mem_cons_self))
  exact nomatch hT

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
      has hvn hS ho hN ℱ hℱ t
    rcases List.mem_cons.1 hL with heq | hL'
    · subst heq
      have hO := hord pre sig₁ decl D S ns body he hdecl hD
      exact hO.2.1.hasResult hsig
        (fun _ h => he ▸ List.mem_append_right pre (List.mem_cons_of_mem _ h)) ih hdecl
        (hsig.notLifting he) (he ▸ List.mem_append_right pre List.mem_cons_self) hρ hn hI hνs hasu
        has hvn hS ho (fun E hE => ⟨hN E hE decl D S ns body List.mem_cons_self,
          fun decl' D' S' ns' body' h => hN E hE decl' D' S' ns' body' (List.mem_cons_of_mem _ h)⟩)
        ℱ hℱ t
    · exact ih _ v hdecl hD hL' hρ hn hI hνs hasu has hvn hS ho
        (fun E hE decl' D' S' ns' body' h => hN E hE decl' D' S' ns' body'
          (List.mem_cons_of_mem _ h)) ℱ hℱ t

/-! ## Existence

The recursive results of the terms of fields, and of the terms of the fields of a constructor, exist
when the types of these results do. -/

theorem Term.Lifts.exists_nestedResult (hsig : sig.Distinct) (hord : sig.LiftsInOrder)
    {Γ : Scope} {ρ : Lifting k Γ Γ} (hρ : ∀ {a} (x : Var Γ a), ρ.motive x = none) {n : Nest Name}
    {u A A' : Term k Γ} {m : Lifting.Result k} (h : Term.Lifts sig v ρ n u A A' m)
    (hN : ∀ E, n.Holds E → sig.NotLifting E) (ℱ : BlockResults k Γ) (hℱ : ℱ.OverVarying ρ n)
    (t : Term k Γ) : ∃ e, Term.NestedResult sig v ρ ℱ n A t e := by
  obtain ⟨e, he⟩ := h.hasResult (hord.liftingsHaveResults hsig sig [] rfl) hN _ _ _ _
    (Lifting.Substitutes.refl hρ) ℱ hℱ t
  rw [Term.subst_id_of (fun _ => rfl)] at he
  exact ⟨e, he⟩

theorem Terms.ResultTypes.exists_resultTerms (hM : Signature.LiftingsHaveResults sig sig) :
    {Δ' Δ : Scope} → {ρ : Lifting k Δ' Δ} → {ns : List (Nest Name)} → {ps : List Parameter} →
      {As xs : Terms k Δ} → {ps' : List Parameter} → {R : Telescope k Δ' ps'} → {πs : List Grade} →
      Terms.ResultTypes sig v ρ ns ps As xs R πs →
      (∀ μ ∈ ns, ∀ E, μ.Holds E → sig.NotLifting E) →
      ∀ {Γ : Scope} {θ : Subst k Γ Δ} {θ' : Subst k Γ Δ'} {ρ₂ : Lifting k Γ Γ},
        Lifting.Substitutes θ θ' ρ ρ₂ → ρ₂.Varying nv → ∀ φ : Name →
          Term k ((Γ.extend (List.replicate nv (⟨.zero, .zero⟩ : Parameter)).length).extend 1),
          ∃ (ps'' : List Parameter) (rs : Args k Γ ps''),
            Terms.ResultTerms sig v ρ₂ φ ns ps (As.subst θ) (xs.subst θ) rs
  | _, _, _, _, _, _, _, _, _, _, .nil, _, _, _, _, _, _, _, _ => ⟨[], .nil, .nil⟩
  | _, _, _, _, _, _, _, _, _, _, .plain h, hN, _, _, _, _, hs, hv, φ => by
    obtain ⟨_, rs, hr⟩ := h.exists_resultTerms hM (fun μ hμ => hN μ (.tail _ hμ)) hs hv φ
    rw [Terms.subst, Terms.subst]
    exact ⟨_, rs, .plain hr⟩
  | _, _, _, _, _, _, _, _, _, _, .recursive (D := D) (b := b) hD h, hN, _, _, _, _, hs, hv, φ => by
    obtain ⟨_, rs, hr⟩ := h.exists_resultTerms hM (fun μ hμ => hN μ (.tail _ hμ))
      (hs.ofSnoc (.sort ⟨.prop, .zero⟩)) hv φ
    have hb : b.varying = nv := hv.of_substitutes hs D b hD
    subst hb
    rw [Terms.subst, Terms.subst]
    exact ⟨_, .cons _ rs, .recursive hr⟩
  | _, _, _, _, _, _, _, _, _, _, .nested (x := x) hA h, hN, _, θ, _, _, hs, hv, φ => by
    obtain ⟨_, rs, hr⟩ := h.exists_resultTerms hM (fun μ hμ => hN μ (.tail _ hμ))
      (hs.ofSnoc (.sort ⟨.prop, .zero⟩)) hv φ
    obtain ⟨e, he⟩ := hA.hasResult hM (hN _ (.head _)) _ _ _ _ hs (.ofBlock φ)
      (hv.overVarying φ _) (x.subst θ)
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
      R πs) (hN : ∀ μ ∈ ns, ∀ E, μ.Holds E → sig.NotLifting E) (hv : ρ.Varying nv)
    (φ : Name → Term k
      ((Γ.extend (List.replicate nv (⟨.zero, .zero⟩ : Parameter)).length).extend 1))
        (ts : Args k Γ ps) :
    ∃ rs : Args k Γ ps', Terms.ResultTerms sig v ρ φ ns ps (Θ.typesAt ts) ts.terms rs := by
  obtain ⟨ps'', rs, hr⟩ := Terms.ResultTypes.exists_resultTerms
    (hord.liftingsHaveResults hsig sig [] rfl) h hN (Lifting.Substitutes.args hρ hid ts) hv φ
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
    (h : Constructor.ResultTypes sig v c I names ls as ρ R πs)
    (hN : ∀ μ ∈ (c.fields I).nest names, ∀ E, μ.Holds E → sig.NotLifting E) (hv : ρ.Varying nv)
    (φ : Name → Term k
      ((Γ.extend (List.replicate nv (⟨.zero, .zero⟩ : Parameter)).length).extend 1))
    (ts : Args k Γ (c.params I)) :
    ∃ rs : Args k Γ ps', Constructor.ResultTerms sig v c I names ls as ρ φ ts rs :=
  Telescope.exists_resultTerms hsig hord hρ hid h hN hv φ ts

end Sic.Core
