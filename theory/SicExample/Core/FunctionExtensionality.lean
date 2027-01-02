module

public import Sic.Core.Typing.Renaming
import Sic.Core.Resumption.Positivity
import Sic.Core.Typing.Inversion
import Sic.Core.Typing.Lifting.Destructors
import Sic.Core.Typing.Prelude
import Sic.Core.Typing.Presuppositions
import SicExample.Core.Coinduction

/-!
# Extensionality of the Functions

This module derives from the rule `(coind)` that two dependent functions equal at every argument
are equal, one of the two uses on which RFC 36 rests its choice of one rule of coinduction.
The function is a codata type whose destructor takes the argument and is not recursive.
The relation that the rule takes is the equality of two functions at every argument, itself a
function whose results are proofs, so that the proof of this equality over a variable gives, by a
corecursor, the proof that the two functions are related.
-/

@[expose] public section

namespace SicExample.Core

open Sic.Core Sic.Grading

variable {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ}

/-! ## Declaration

The ownerships state nothing, since the ownership of a term is no premise of its typing. -/

/-- The parameter of an argument of the grade `p`. -/
abbrev Function.parameter (p : Grade) : Parameter := ⟨p, .unrestrictedUnrestricted⟩

/-- The variable `B` of the scope of the declaration, a family over an argument. -/
abbrev Function.family : Scope.Entry :=
  .secondOrder [Function.parameter .unrestrictedUnrestricted]
    ⟨some .unrestrictedUnrestricted, fun _ => none⟩

/-- `Function ⊕ ∅ ≔ app : (x : A ▶ p; ωωᵖ ◀ ωωᵖ : s_l ⊢ B[x] : s'_l' ◀ ωωᵖ) ▶ q; 00ᵖ ◀ ωωᵖ`, the
type of the dependent functions, whose destructor `app` takes the argument. -/
def Function.codata : CodataType 2 2 2 [Function.family, .var] where
  name := "Function"
  positive _ := false
  destructors := ["app"]
  body ι := .cons (ι.grades 1) .zero .unrestrictedUnrestricted
    (.cons .unrestrictedUnrestricted (Function.parameter (ι.grades 0)) (.var₀ (.succ .zero)) .nil)
    [⟨ι.sorts 0, .var 0⟩] (.var (.succ .zero) (.cons (.var₀ .zero) .nil)) ⟨ι.sorts 1, .var 1⟩
    ⟨some .unrestrictedUnrestricted, fun _ => none⟩ .nil

/-- `codata.{s, s'; l, l'; p, q | (s = Ω → ⌞p⌟ ≠ 11ᵐ) ∧ (s' = Ω → ⌞q⌟ ≠ 11ᵐ)}
(A : s_l, B : (x : A ▶ ωωᵖ; ωωᵖ ◀ ωωᵖ ⊢ s'_l' ◀ ωωᵖ)) : s'_{l ⊔ l'} where Function ⊕ ∅ ≔ …`: the
functions of the results `B[x]` at the arguments `x` of `A`, of any sorts, `p` the grade of the
argument and `q` that of the function in its application; the constraint admits the instances where
a proposition has a grade without use at run time, which the formation requires.
The sort of the functions is that of their results, so that the functions whose results are proofs
are proofs. -/
def Function.declaration : TypeDeclaration where
  sorts := 2
  levels := 2
  grades := 2
  constraint ι := (ι.sorts 0 = .prop → (ι.grades 0).mode ≠ .oneOne) ∧
    (ι.sorts 1 = .prop → (ι.grades 1).mode ≠ .oneOne)
  uniformScope := [Function.family, .var]
  varying := 0
  params ι := (Context.empty.var (.sort ⟨ι.sorts 0, .var 0⟩)).secondOrder
    (.cons .unrestrictedUnrestricted (Function.parameter .unrestrictedUnrestricted) (.var₀ .zero)
      .nil)
    (.sort ⟨ι.sorts 1, .var 1⟩) ⟨some .unrestrictedUnrestricted, fun _ => none⟩
  sort ι := ⟨ι.sorts 1, .max (.var 0) (.var 1)⟩
  body := .codata [Function.codata]

theorem Function.wfCtx_params (h : WfSig sig) (ι : Instance 2 2) :
    WfCtx sig (Function.declaration.params ι) := by
  have hA : WfCtx sig (Context.empty.var (.sort ⟨ι.sorts 0, .var 0⟩) : Context 2 [.var]) :=
    .var (WfType.ofSort (HasType.sort (.empty h) _))
  have hx := WfCtx.var (WfType.ofSort (HasType.var hA .zero))
  exact .secondOrder (WfType.ofSort (HasType.sort hx ⟨ι.sorts 1, .var 1⟩))

theorem Function.wfTypeDeclaration (h : WfSig sig)
    (fresh : ∀ e ∈ sig, ∀ D ∈ Function.declaration.names, D ∉ e.names) :
    WfTypeDeclaration sig Function.declaration :=
  .codata (Ts := _) rfl ⟨⟨fun _ => .type, fun _ => .zero⟩, nofun, nofun⟩
    (fun ι _ => Function.wfCtx_params h ι)
    (fun ι hι T hT => by
      obtain rfl := List.mem_singleton.1 hT
      have hctx := Function.wfCtx_params h ι
      have hA : HasType sig (Function.declaration.params ι) (.var₀ (.succ .zero))
          (.sort ⟨ι.sorts (0 : Fin 2), .var (0 : Fin 2)⟩) :=
        .var hctx (.succSecondOrder .zero)
      have hx := WfCtx.var (WfType.ofSort hA)
      have hB : HasType sig ((Function.declaration.params ι).var (.var₀ (.succ .zero)))
          (.var (.succ .zero) (.cons (.var₀ .zero) .nil))
          (.sort ⟨ι.sorts (1 : Fin 2), .var (1 : Fin 2)⟩) :=
        .secondOrder (.succVar .zero) (.cons (.var hx .zero) (.nil hx))
      exact .cons rfl rfl
        (.cons hA (fun _ => by simp [Function.declaration, Level.value]; omega) (.nil hx) hι.1) hB
        ⟨id, fun _ => by simp [Function.declaration, Level.value]; omega⟩ hι.2
        (.nil (.secondOrder (WfType.ofSort hB))))
    (fun _ _ T hT _ x hx => by
      obtain rfl := List.mem_singleton.1 hT
      exact nomatch hx)
    (fun T hT => by
      obtain rfl := List.mem_singleton.1 hT
      decide)
    fresh (fun T hT _ _ hi => by
      obtain rfl := List.mem_singleton.1 hT
      exact nomatch hi)
    (fun T hT _ => by
      obtain rfl := List.mem_singleton.1 hT
      exact ⟨by simp only [Term.LevelsBounded], trivial⟩)
    fun T hT _ _ => by
      obtain rfl := List.mem_singleton.1 hT
      exact ⟨rfl, rfl⟩

/-- The signature that declares the functions alone is well formed. -/
theorem Function.wfSig : WfSig [.typeDeclaration Function.declaration] :=
  .typeDeclaration (Function.wfTypeDeclaration .empty nofun) (by decide)
    fun _ _ h => nomatch List.mem_singleton.1 h

/-! ## Terms -/

/-- The arguments `A` and `x. B` of an instance of the functions. -/
abbrev Function.args (A : Term k Γ) (B : Term k (Γ.extend 1)) :
    InstanceArgs k Γ Function.declaration.scope :=
  .snoc (e := Function.family) (.snoc (e := .var) .nil A) B

/-- `Function.{s, s'; l, l'; p, q} A (x. B)`: the functions from the type `A` of the sort `κA = s_l`
to the types `B` of the sort `κB = s'_l'`. -/
abbrev Function.type (κA κB : Universe k) (p q : Grade) (A : Term k Γ) (B : Term k (Γ.extend 1)) :
    Term k Γ :=
  .inst "Function" [κA.quality, κB.quality] [κA.level, κB.level] [p, q] (Function.args A B)

/-- `f.(T.app)(x)`: the application of the function `f` of the type
`T = Function.{s, s'; l, l'; p, q} A (x. B)` to a variable `x`. -/
abbrev Function.apply (κA κB : Universe k) (p q : Grade) (A : Term k Γ) (B : Term k (Γ.extend 1))
    (f : Term k Γ) : Term k (Γ.extend 1) :=
  f.observation "Function" [κA.quality, κB.quality] [κA.level, κB.level] [p, q]
    (Function.args A B) "app" [Function.parameter p]

/-- The function of the type `Function.{s, s'; l, l'; p, q} A (x. B)` whose result at `x` is `b`, a
corecursor without state. -/
abbrev Function.lambda (κA κB : Universe k) (p q : Grade) (A : Term k Γ) (B : Term k (Γ.extend 1))
    (b : Term k (Γ.extend 1)) : Term k Γ :=
  .corec .one "Function" [κA.quality, κB.quality] [κA.level, κB.level] [p, q]
    (Function.args A B) .nil (.cons 0 .nil [] .nil) (.cons 0 0 1 b .nil)

variable {κA κB κ : Universe k} {p q : Grade} {A f g : Term k Γ} {B b : Term k (Γ.extend 1)}

/-! ## Formation and Application -/

/-- The conditions of the formation of the type `Function.{s, s'; l, l'; p, q} A (x. B)`: `A` and
`B` are types, and the grades satisfy the constraint of the declaration. -/
structure Function.Formed (sig : Signature) (ctx : Context k Γ) (κA κB : Universe k) (p q : Grade)
    (A : Term k Γ) (B : Term k (Γ.extend 1)) : Prop where
  /-- The type of the arguments is a type of the sort `κA`. -/
  domain : HasType sig ctx A (.sort κA)
  /-- The type of the results is a type of the sort `κB` over an argument. -/
  codomain : HasType sig (ctx.var A) B (.sort κB)
  /-- An argument that is a proof has a grade without use at run time. -/
  argument : κA.quality = .prop → p.mode ≠ .oneOne
  /-- The application whose result is a proof uses the function without use at run time. -/
  result : κB.quality = .prop → q.mode ≠ .oneOne

theorem Function.asMany :
    Function.declaration.AsMany [κA.quality, κB.quality] [κA.level, κB.level] [p, q] :=
  ⟨⟨rfl, rfl⟩, rfl⟩

theorem Function.Formed.hasInstanceArgs (hF : Function.Formed sig ctx κA κB p q A B) :
    HasInstanceArgs sig ctx (Function.args A B)
      (Function.asMany (κA := κA) (κB := κB) (p := p) (q := q)).params :=
  .secondOrder (ps := [Function.parameter .unrestrictedUnrestricted])
    (Θ := .cons .unrestrictedUnrestricted (Function.parameter .unrestrictedUnrestricted)
      (.var₀ .zero) .nil)
    (A := .sort κB)
    (.var (A := .sort κA) (.nil (contextPresuppositions.hasType hF.domain)) hF.domain) hF.codomain

theorem Function.formed_of_hasType (h : .typeDeclaration Function.declaration ∈ sig)
    {C : Term k Γ} (hF : HasType sig ctx (Function.type κA κB p q A B) C) :
    Function.Formed sig ctx κA κB p q A B := by
  obtain ⟨hI, _, hadm, has⟩ := hF.inst_inv_of_mem h (List.mem_singleton_self _)
  change HasInstanceArgs sig ctx (Function.args A B)
    ((Context.empty.var (.sort κA)).secondOrder _ (.sort κB) _) at has
  cases has with
  | secondOrder has hB =>
    cases has with
    | var _ hA => exact ⟨hA, hB, hadm.1, hadm.2⟩

theorem Function.Formed.hasType (hF : Function.Formed sig ctx κA κB p q A B)
    (h : .typeDeclaration Function.declaration ∈ sig) :
    HasType sig ctx (Function.type κA κB p q A B)
      (.sort ⟨κB.quality, .max κA.level κB.level⟩) :=
  .inst ⟨h, .inr ⟨_, List.mem_singleton_self _, rfl⟩⟩ Function.asMany ⟨hF.argument, hF.result⟩
    hF.hasInstanceArgs

theorem Function.hasCodataType (h : .typeDeclaration Function.declaration ∈ sig) :
    sig.HasCodataType "Function" Function.declaration Function.codata :=
  ⟨h, List.mem_singleton_self _, rfl⟩

theorem Function.result_eq (B : Term k (Γ.extend 1)) :
    (B.rename (Ren.liftN 1 Ren.weaken)).instantiate
      (ps := [Function.parameter .unrestrictedUnrestricted])
      (.cons (Term.var₀ .zero) .nil) = B :=
  Term.subst₀_single_zero_rename_lift_weaken B

theorem Function.Formed.rename (hF : Function.Formed sig ctx κA κB p q A B) {Δ : Scope}
    {ctx' : Context k Δ} {α : Ren Δ Γ} (hα : TypedRen sig ctx' α ctx) :
    Function.Formed sig ctx' κA κB p q (A.rename α) (B.rename (Ren.liftN 1 α)) :=
  have hA := stableUnderRenaming.hasType hF.domain hα
  ⟨hA, stableUnderRenaming.hasType hF.codomain (hα.lift (WfType.ofSort hA)), hF.argument, hF.result⟩

theorem Function.Formed.hasType_apply (hF : Function.Formed sig ctx κA κB p q A B)
    (h : .typeDeclaration Function.declaration ∈ sig)
    (hf : HasType sig ctx f (Function.type κA κB p q A B)) :
    HasType sig (ctx.var A) (Function.apply κA κB p q A B f) B := by
  have ho := HasType.observation (hI := Function.asMany) (Function.hasCodataType h)
    ⟨hF.argument, hF.result⟩ hF.hasInstanceArgs hf .here (.var (WfType.ofSort hF.domain))
  exact (congrArg (HasType sig (ctx.var A) (Function.apply κA κB p q A B f))
    (Function.result_eq B)).mp ho

/-! ## Corecursion -/

theorem Function.not_hasPositions (ι : Instance 2 2) : ¬ Function.declaration.HasPositions ι := by
  rintro ⟨j, T, i, hT, hn⟩
  match j, i with
  | 0, 0 => cases hT; exact hn rfl
  | 0, i + 1 => cases hT; exact hn rfl
  | j + 1, _ => cases hT

theorem Function.not_hasNested (ι : Instance 2 2) : ¬ Function.declaration.HasNested ι :=
  fun ⟨j, T, i, _, hT, hn⟩ =>
    Function.not_hasPositions ι ⟨j, T, i, hT, fun h => nomatch h.symm.trans hn⟩

theorem Function.boundVarying (as : InstanceArgs k Γ Function.declaration.scope) :
    as.boundVarying Function.declaration.varying = as :=
  InstanceArgs.boundVarying_zero as

/-- The case of the destructor `app`, the only one of the declaration. -/
def Function.case (ι : Instance 2 2) : Function.declaration.CodataCase ι where
  i := 0
  j := 0
  T' := Function.codata
  d := "app"
  p := _
  q := _
  ς := _
  ps₁ := _
  Ξ := _
  Θ := _
  B := _
  ψ := _
  hi := rfl
  hd := .here

theorem Function.eq_case {ι : Instance 2 2} (c : Function.declaration.CodataCase ι) :
    c = Function.case ι := by
  obtain ⟨i, j, T', d, _, _, _, _, _, _, _, _, hi, hd⟩ := c
  match i with
  | 0 =>
    cases (show some (0, Function.codata, (("app" : String) : Name)) = some (j, T', d) from hi)
    cases hd with
    | here => rfl
    | there hd => cases hd
  | i + 1 => cases hi

theorem Function.Formed.hasType_lambda (hF : Function.Formed sig ctx κA κB p q A B)
    (h : .typeDeclaration Function.declaration ∈ sig) (hb : HasType sig (ctx.var A) b B) :
    HasType sig ctx (Function.lambda κA κB p q A B b) (Function.type κA κB p q A B) := by
  have hctx := contextPresuppositions.hasType hF.domain
  refine .corec (h' := 0) (ps' := []) (S := .nil) (ss := .nil) (Function.hasCodataType h)
    Function.asMany ⟨hF.argument, hF.result⟩ (fun hp => absurd hp (Function.not_hasPositions _))
    (fun hn => absurd hn (Function.not_hasNested _)) hF.hasInstanceArgs rfl rfl (.nil hctx) rfl
    ?_ ?_ rfl ?_ ?_
  · intro j T' hj
    match j, hj with
    | 0, _ => exact ⟨[], .nil, rfl⟩
  · intro j T' ps'' S' hj hS
    match j, hj, hS with
    | 0, _, rfl => exact .nil hctx
  · intro c ps'' S' hS
    obtain rfl := Function.eq_case c
    cases hS
    exact ⟨b, rfl⟩
  · intro c ps'' S' b' hS hg
    obtain rfl := Function.eq_case c
    cases hS
    cases hg
    have hbranch : ∀ as : InstanceArgs k Γ Function.declaration.scope, as = Function.args A B →
        HasType sig (ctx.var (as.toSubst (.succ .zero))) b
          (((as.toSubst .zero).rename (Ren.liftN 1 Ren.weaken)).instantiate
            (ps := [Function.parameter .unrestrictedUnrestricted])
            (.cons (Term.var₀ .zero) .nil)) := by
      rintro _ rfl
      exact (congrArg (HasType sig (ctx.var A) b) (Function.result_eq B)).mpr hb
    refine (congrArg (HasType sig _ b) (Term.positionsIn_plain _ _ _ _ _ _)).mpr ?_
    exact hbranch _ ((InstanceArgs.rename_id_of (fun _ => rfl) _).trans (Function.boundVarying _))

/-! ## Pointwise Equality -/

/-- `Function.{s, Ω; l, l'; p, 00ᵖ} A (x. f.(T.app)(x) ∼.{s'; l'}_B g.(T.app)(x))`: the equality of
the functions `f` and `g` at every argument, a proposition. -/
abbrev Function.pointwise (κA κB : Universe k) (p q : Grade) (A : Term k Γ)
    (B : Term k (Γ.extend 1)) (f g : Term k Γ) : Term k Γ :=
  Function.type κA ⟨.prop, κB.level⟩ p .zero A
    (.equality κB.quality κB.level B (Function.apply κA κB p q A B f)
      (Function.apply κA κB p q A B g))

theorem Function.Formed.pointwise (hF : Function.Formed sig ctx κA κB p q A B)
    (h : .typeDeclaration Function.declaration ∈ sig)
    (hf : HasType sig ctx f (Function.type κA κB p q A B))
    (hg : HasType sig ctx g (Function.type κA κB p q A B)) :
    Function.Formed sig ctx κA ⟨.prop, κB.level⟩ p .zero A
      (.equality κB.quality κB.level B (Function.apply κA κB p q A B f)
        (Function.apply κA κB p q A B g)) :=
  ⟨hF.domain, .equality hF.codomain (hF.hasType_apply h hf) (hF.hasType_apply h hg), hF.argument,
    fun _ => nofun⟩

/-- The equality at every argument of two functions `x₁` and `x₂`, the relation of the
coinduction. -/
abbrev Function.relation (κA κB : Universe k) (p q : Grade) (A : Term k Γ)
    (B : Term k (Γ.extend 1)) : Term k (Γ.extend 2) :=
  Function.pointwise κA κB p q (A.rename (Ren.weakenN 2)) (B.rename (Ren.liftN 1 (Ren.weakenN 2)))
    (.var₀ (.succ .zero)) (.var₀ .zero)

theorem Function.apply_rename {Δ : Scope} (α : Ren Δ Γ) (κA κB : Universe k) (p q : Grade)
    (A : Term k Γ) (B : Term k (Γ.extend 1)) (f : Term k Γ) :
    (Function.apply κA κB p q A B f).rename (Ren.liftN 1 α) =
      Function.apply κA κB p q (A.rename α) (B.rename (Ren.liftN 1 α)) (f.rename α) :=
  Term.observation_rename α "Function" [κA.quality, κB.quality] [κA.level, κB.level] [p, q]
    (Function.args A B) f "app" [Function.parameter p]

theorem Function.apply_subst {Δ : Scope} (θ : Subst k Δ Γ) (κA κB : Universe k) (p q : Grade)
    (A : Term k Γ) (B : Term k (Γ.extend 1)) (f : Term k Γ) :
    (Function.apply κA κB p q A B f).subst (Subst.liftN 1 θ) =
      Function.apply κA κB p q (A.subst θ) (B.subst (Subst.liftN 1 θ)) (f.subst θ) :=
  Term.observation_subst θ "Function" [κA.quality, κB.quality] [κA.level, κB.level] [p, q]
    (Function.args A B) f "app" [Function.parameter p]

theorem Function.pointwise_rename {Δ : Scope} (α : Ren Δ Γ) (κA κB : Universe k) (p q : Grade)
    (A : Term k Γ) (B : Term k (Γ.extend 1)) (f g : Term k Γ) :
    (Function.pointwise κA κB p q A B f g).rename α =
      Function.pointwise κA κB p q (A.rename α) (B.rename (Ren.liftN 1 α)) (f.rename α)
        (g.rename α) := by
  exact congr (congrArg (fun t u => Function.type κA ⟨.prop, κB.level⟩ p .zero (A.rename α)
    (.equality κB.quality κB.level (B.rename (Ren.liftN 1 α)) t u))
    (Function.apply_rename α κA κB p q A B f)) (Function.apply_rename α κA κB p q A B g)

theorem Function.pointwise_subst {Δ : Scope} (θ : Subst k Δ Γ) (κA κB : Universe k) (p q : Grade)
    (A : Term k Γ) (B : Term k (Γ.extend 1)) (f g : Term k Γ) :
    (Function.pointwise κA κB p q A B f g).subst θ =
      Function.pointwise κA κB p q (A.subst θ) (B.subst (Subst.liftN 1 θ)) (f.subst θ)
        (g.subst θ) := by
  exact congr (congrArg (fun t u => Function.type κA ⟨.prop, κB.level⟩ p .zero (A.subst θ)
    (.equality κB.quality κB.level (B.subst (Subst.liftN 1 θ)) t u))
    (Function.apply_subst θ κA κB p q A B f)) (Function.apply_subst θ κA κB p q A B g)

/-- The substitution of the terms `t` and `u` for the last two variables. -/
def pair (t u : Term k Γ) : Subst₀ k Γ (.var :: .var :: Γ) := fun x =>
  match x with
  | .zero => .term u
  | .succ y => Subst₀.single t y

theorem relationAt_nil (R : Term k (Γ.extend 2)) (t u : Term k Γ) :
    R.relationAt (ps := []) .nil t u = R.subst (Subst₀.toSubst (pair t u)) := by
  have hu : u.rename (Ren.weakenN 0) = u := Term.rename_id_of (fun _ => rfl) u
  have ht : t.rename (Ren.weakenN 0) = t := Term.rename_id_of (fun _ => rfl) t
  refine (Term.subst₀_subst₀_of (Ξ := .var :: .var :: Γ) (fun x => ?_) R).trans
    (Term.subst₀_eq_subst (pair t u) R)
  cases x with
  | zero => exact congrArg Val.term hu
  | succ y =>
    cases y with
    | zero =>
      exact congrArg Val.term
        ((Term.subst₀_single_rename_weaken (t.rename (Ren.weakenN 0)) _).trans ht)
    | succ y => rfl

theorem Function.relationAt_relation (f g : Term k Γ) :
    (Function.relation κA κB p q A B).relationAt (ps := []) .nil f g =
      Function.pointwise κA κB p q A B f g := by
  have hw : ∀ {a} (x : Var Γ a), Subst₀.toSubst (pair f g) (Ren.weakenN 2 x) = Var.eta x :=
    fun _ => rfl
  refine (relationAt_nil _ f g).trans
    ((Function.pointwise_subst (Subst₀.toSubst (pair f g)) _ _ _ _ _ _ _ _).trans ?_)
  exact (congrArg (Function.pointwise κA κB p q · _ f g)
      ((Term.subst_rename_of hw A).trans (Term.subst_id_of (fun _ => rfl) A))).trans
    (congrArg (Function.pointwise κA κB p q A · f g)
      ((Term.subst_rename_of (Subst.liftN_rename_of 1 hw) B).trans
        (Term.subst_id_of (Subst.liftN_id_of 1 fun _ => rfl) B)))

/-! ## Extensionality -/

/-- The branch of `app` in the coinduction: the application of the hypothesis `y` that the functions
`x₁` and `x₂` are equal at every argument to the variable `x`. -/
abbrev Function.branch (κA κB : Universe k) (p q : Grade) (A : Term k Γ)
    (B : Term k (Γ.extend 1)) : Term k ((Γ.extend 3).extend 1) :=
  Function.apply κA ⟨.prop, κB.level⟩ p .zero (A.rename (Ren.weakenN 3))
    (.equality κB.quality κB.level (B.rename (Ren.liftN 1 (Ren.weakenN 3)))
      (Function.apply κA κB p q (A.rename (Ren.weakenN 3)) (B.rename (Ren.liftN 1 (Ren.weakenN 3)))
        (.var₀ (.succ (.succ .zero))))
      (Function.apply κA κB p q (A.rename (Ren.weakenN 3)) (B.rename (Ren.liftN 1 (Ren.weakenN 3)))
        (.var₀ (.succ .zero))))
    (.var₀ .zero)

/-- The proof by coinduction of the equality of the functions `f` and `g`, from the proof `e` over a
variable `x` that their applications to `x` are equal. -/
def Function.extensionality (κA κB : Universe k) (p q : Grade) (A : Term k Γ)
    (B : Term k (Γ.extend 1)) (f g : Term k Γ) (e : Term k (Γ.extend 1)) : Term k Γ :=
  .coind "Function" [κA.quality, κB.quality] [κA.level, κB.level] [p, q] (Function.args A B) f g 0
    (.cons (Function.relation κA κB p q A B) .nil)
    (Function.lambda κA ⟨.prop, κB.level⟩ p .zero A
      (.equality κB.quality κB.level B (Function.apply κA κB p q A B f)
        (Function.apply κA κB p q A B g)) e)
    (.cons 0 3 1 (Function.branch κA κB p q A B) .nil)

/-- Two functions `f` and `g` whose applications to a variable `x` are equal, by the proof `e`, are
equal. -/
theorem Function.hasType_extensionality (h : .typeDeclaration Function.declaration ∈ sig)
    {e : Term k (Γ.extend 1)}
    (hF : HasType sig ctx (Function.type κA κB p q A B) (.sort κ))
    (hf : HasType sig ctx f (Function.type κA κB p q A B))
    (hg : HasType sig ctx g (Function.type κA κB p q A B))
    (he : HasType sig (ctx.var A) e (.equality κB.quality κB.level B
      (Function.apply κA κB p q A B f) (Function.apply κA κB p q A B g))) :
    HasType sig ctx (Function.extensionality κA κB p q A B f g e)
      (.equality κB.quality (.max κA.level κB.level) (Function.type κA κB p q A B) f g) := by
  have hF := Function.formed_of_hasType h hF
  have hT := WfType.ofSort (hF.hasType h)
  have hR := ((hF.rename (typedRen_twoTerms hT)).pointwise h (hasType_twoTerms hT).1
    (hasType_twoTerms hT).2).hasType h
  have hα := typedRen_related (WfType.ofSort hR) hT
  have hx := hasType_related (WfType.ofSort hR) hT
  have hF₃ := hF.rename hα
  have hA₃ : (A.rename (Ren.weakenN (Γ := Γ) 2)).rename Ren.weaken =
      A.rename (Ren.weakenN (Γ := Γ) 3) :=
    Term.rename_rename_of (fun _ => rfl) A
  have hB₃ : (B.rename (Ren.liftN 1 (Ren.weakenN (Γ := Γ) 2))).rename (Ren.liftN 1 Ren.weaken) =
      B.rename (Ren.liftN 1 (Ren.weakenN (Γ := Γ) 3)) :=
    Term.rename_rename_of (Ren.liftN_comp_of 1 fun _ => rfl) B
  have hR₃ : (Function.relation κA κB p q A B).rename Ren.weaken =
      Function.pointwise κA κB p q (A.rename (Ren.weakenN 3))
        (B.rename (Ren.liftN 1 (Ren.weakenN 3))) (.var₀ (.succ (.succ .zero)))
        (.var₀ (.succ .zero)) :=
    (Function.pointwise_rename _ _ _ _ _ _ _ _ _).trans
      ((congrArg (Function.pointwise κA κB p q · _ (.var₀ (.succ (.succ .zero)))
          (.var₀ (.succ .zero))) hA₃).trans
        (congrArg (Function.pointwise κA κB p q _ · (.var₀ (.succ (.succ .zero)))
          (.var₀ (.succ .zero))) hB₃))
  have hb := (hF₃.pointwise h hx.1 hx.2).hasType_apply h (hR₃ ▸ HasType.var hα.wfCtx .zero)
  have ho : ∀ x : Var (Γ.extend 2) .var,
      ((Term.var₀ x : Term k (Γ.extend 2)).observation "Function" [κA.quality, κB.quality]
        [κA.level, κB.level] [p, q] ((Function.args A B).rename (Ren.weakenN 2)) "app"
        [Function.parameter p]).rename (Ren.liftN 1 Ren.weaken) =
      Function.apply κA κB p q (A.rename (Ren.weakenN 3)) (B.rename (Ren.liftN 1 (Ren.weakenN 3)))
        (.var₀ (.succ x)) := fun x =>
    (Function.apply_rename Ren.weaken _ _ _ _ _ _ _).trans
      ((congrArg (Function.apply κA κB p q · _ (.var₀ (.succ x))) hA₃).trans
        (congrArg (Function.apply κA κB p q _ · (.var₀ (.succ x))) hB₃))
  -- The premises read the arguments of the instance under a renaming that weakens by no variable,
  -- equal to them but not by computation, so each is proved for any arguments equal to them.
  refine hasType_coind_same (decl := Function.declaration) (T := Function.codata) (h' := 0)
    (l' := .max κA.level κB.level) (κs := fun _ => κB) (Function.hasCodataType h) Function.asMany
    ⟨hF.argument, hF.result⟩ hF.hasInstanceArgs rfl rfl rfl ?_ hf hg ?_ (fun c => ?_) (fun c => ?_)
    rfl (fun c => ?_) ?_ ?_ ?_
  · intro j T' A' hj hA'
    match j with
    | 0 =>
      cases hj
      cases hA'
      dsimp only [TypeDeclaration.AsMany.coindContext, TypeDeclaration.AsMany.typeAt]
      rw [Function.boundVarying]
      exact hR
  · exact Function.relationAt_relation f g ▸ (hF.pointwise h hf hg).hasType_lambda h he
  · obtain rfl := Function.eq_case c
    rfl
  · obtain rfl := Function.eq_case c
    rfl
  · obtain rfl := Function.eq_case c
    exact ⟨_, rfl⟩
  · intro c A' hA' _
    obtain rfl := Function.eq_case c
    cases hA'
    have hresult : ∀ as : InstanceArgs k Γ Function.declaration.scope, as = Function.args A B →
        HasType sig (((twoTerms ctx (.inst "Function" [κA.quality, κB.quality] [κA.level, κB.level]
          [p, q] as)).var (Function.relation κA κB p q A B)).var
            (((as.rename (Ren.weakenN 2)).toSubst (.succ .zero)).rename Ren.weaken))
          (((((as.rename (Ren.weakenN 2)).toSubst .zero).rename
            (Ren.liftN 1 Ren.weaken)).instantiate
              (ps := [Function.parameter .unrestrictedUnrestricted])
              (.cons (Term.var₀ .zero) .nil)).rename (Ren.liftN 1 Ren.weaken)) (.sort κB) := by
      rintro _ rfl
      exact (congrArg (HasType sig _ · _) ((congrArg _ (Function.result_eq _)).trans hB₃)).mpr
        ((congrArg (fun A' => HasType sig (.var _ A') _ _) hA₃).mpr hF₃.codomain)
    exact hresult _ (Function.boundVarying _)
  · intro c A' b hA' _ hb'
    obtain rfl := Function.eq_case c
    cases hA'
    cases hb'
    have hbranch : ∀ as : InstanceArgs k Γ Function.declaration.scope, as = Function.args A B →
        HasType sig (((twoTerms ctx (.inst "Function" [κA.quality, κB.quality] [κA.level, κB.level]
          [p, q] as)).var (Function.relation κA κB p q A B)).var
            (((as.rename (Ren.weakenN 2)).toSubst (.succ .zero)).rename Ren.weaken))
          (Function.branch κA κB p q A B)
          (.equality κB.quality κB.level
            (((((as.rename (Ren.weakenN 2)).toSubst .zero).rename
            (Ren.liftN 1 Ren.weaken)).instantiate
              (ps := [Function.parameter .unrestrictedUnrestricted])
              (.cons (Term.var₀ .zero) .nil)).rename (Ren.liftN 1 Ren.weaken))
            ((Term.observation "Function" [κA.quality, κB.quality] [κA.level, κB.level] [p, q]
            (as.rename (Ren.weakenN 2)) (.var₀ (.succ .zero)) "app" [Function.parameter p]).rename
              (Ren.liftN 1 Ren.weaken))
            ((Term.observation "Function" [κA.quality, κB.quality] [κA.level, κB.level] [p, q]
            (as.rename (Ren.weakenN 2)) (.var₀ .zero) "app" [Function.parameter p]).rename
              (Ren.liftN 1 Ren.weaken))) := by
      rintro _ rfl
      refine (congrArg (HasType sig _ _) (congr (congr (congrArg
        (Term.equality κB.quality κB.level) ((congrArg _ (Function.result_eq _)).trans hB₃))
        (ho _)) (ho _))).mpr ?_
      exact (congrArg (fun A' => HasType sig (.var _ A') _ _) hA₃).mpr hb
    exact hbranch _ (Function.boundVarying _)
  · intro c _ _ _ _ _ _ _ _ _ _ hD
    obtain rfl := Function.eq_case c
    exact nomatch hD

end SicExample.Core
