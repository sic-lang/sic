module

public import Sic.Core.Lifting.Abstraction
public import Sic.Core.Typing.Lifting.Types
import Sic.Core.Lifting.Substitution
import Sic.Core.Positivity.Reflection
import Sic.Core.Syntax.Signature
import Sic.Core.Typing.Identity
import Sic.Core.Typing.Lifting.Context
import Sic.Core.Typing.Lifting.Recursive
import Sic.Core.Typing.Prelude
import Sic.Core.Typing.Presuppositions

/-!
# Typing of the Nested Results Lifted

This module proves that the lifting of a type that holds the type lifted, below declared types that
have a map, is a type over a type variable that stands for the lifting of annex 13 of RFC 36 itself.

The result of a nested destructor of a codata type holds this type below other declared types.
Its lifting holds the lifting of the type in its place, which the signature does not declare yet:
the rule of a nested destructor of a block asks for a type over a type variable for each type of the
block, in which this type is strictly positive, and whose instance at the types of the block is the
result.
The lifting by a type variable as the motive of the type lifted gives this type, whose instance at
the lifting itself is the result lifted.

ADE have no declared types, and no liftings.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {sig : Signature} {k : Nat}

/-! ## Contexts Split at Their Last Variables -/

/-- A context is the one of its first variables extended by the telescope of its last ones. -/
theorem WfCtx.append_split : (n : Nat) → {Δ : Scope} → {params : Context k (Δ.extend n)} →
    WfCtx sig params → WfCtx sig ((params.split n).1.append (params.split n).2)
  | 0, _, _, h => h
  | n + 1, Δ, params, h => by
    have ih := WfCtx.append_split (Δ := .var :: Δ) n h
    simp only [Context.split]
    generalize Context.split (Δ := .var :: Δ) n params = q at ih ⊢
    obtain ⟨c, Θ⟩ := q
    cases c with
    | var c B => exact ih

/-- The first variables of a context are variables of it. -/
theorem TypedRen.weakenN_split : (n : Nat) → {Δ : Scope} → {params : Context k (Δ.extend n)} →
    WfCtx sig params → TypedRen sig params (Ren.weakenN n) (params.split n).1
  | 0, _, _, h => TypedRen.weakenN (ps := []) (Θ := .nil) h
  | n + 1, Δ, params, h => by
    have ih := TypedRen.weakenN_split (Δ := .var :: Δ) n h
    have hc := WfCtx.append_split (Δ := .var :: Δ) n h
    simp only [Context.split]
    generalize Context.split (Δ := .var :: Δ) n params = q at ih hc ⊢
    obtain ⟨c, Θ⟩ := q
    cases c with
    | var c B => exact ih.comp (TypedRen.weaken (WfCtx.of_append (Γ := .var :: Δ) hc))

/-- The parameters that vary of a declaration at an instance extend a context in which its
parameters are renamed. -/
theorem TypeDeclaration.wfCtx_append_varyingTelescope {decl : TypeDeclaration}
    {I : Instance decl.sorts decl.grades} {ls : Fin decl.levels → Level k} {Γ : Scope}
    {ctx : Context k Γ} (hP : WfCtx sig ((decl.params I).substLevels ls)) {α : Ren Γ decl.scope}
    (hα : TypedRen sig ctx α ((decl.params I).substLevels ls)) :
    WfCtx sig (ctx.append (decl.varyingTelescope I ls
      ((InstanceArgs.identity decl.scope).rename α))) := by
  have h := ((hα.comp (TypedRen.weakenN_split decl.varying hP)).liftN
    (WfCtx.append_split decl.varying hP)).wfCtx
  rw [Telescope.rename_eq_subst_of (θ := (((InstanceArgs.identity decl.scope).rename α).uniform
    decl.varying).toSubst) fun x => by
      rw [InstanceArgs.uniform_toSubst, InstanceArgs.identity_rename_toSubst]
      rfl, congrArg Prod.snd (Context.split_substLevels ls decl.varying (decl.params I))] at h
  exact h

/-- The type `D` of a block at an instance, at its parameters renamed and at new variables of the
parameters that vary, is a type. -/
theorem TypeDeclaration.AsMany.wfCtx_typeAt {decl : TypeDeclaration} {qs : List Quality}
    {ls : List (Level k)} {ps : List Grade} (hI : decl.AsMany qs ls ps)
    (hdecl : .typeDeclaration decl ∈ sig) (hadm : decl.constraint hI.inst) {D : Name}
    (hD : D ∈ decl.names) {Γ : Scope} {ctx : Context k Γ} (hP : WfCtx sig hI.params)
    {α : Ren Γ decl.scope} (hα : TypedRen sig ctx α hI.params) :
    WfCtx sig ((ctx.append (hI.varyingTelescope ((InstanceArgs.identity decl.scope).rename α))).var
      (hI.typeAt D ((InstanceArgs.identity decl.scope).rename α))) := by
  have h := TypeDeclaration.wfCtx_append_varyingTelescope hP hα
  have has := stableUnderRenaming.hasInstanceArgs
    (stableUnderRenaming.hasInstanceArgs (HasInstanceArgs.identity hP) hα) (TypedRen.weakenN h)
  refine .var (.ofSort (HasType.inst (.of_mem_names hdecl hD) hI hadm ?_))
  rw [InstanceArgs.boundVarying, ← InstanceArgs.uniform_rename]
  refine HasInstanceArgs.withVarying decl.varying (HasInstanceArgs.uniform decl.varying has) ?_
  have hbs := HasArgs.bound h
  rw [TypeDeclaration.varyingTelescope_rename] at hbs
  rw [congrArg Prod.snd (Context.split_substLevels hI.levelSubst decl.varying
    (decl.params hI.inst))]
  exact hbs

/-! ## The Lifting Itself Abstracted -/

/-- A typed lifting is typed without the motives of the types of the block. -/
theorem Lifting.Typed.withoutBlocks {s : Quality} {Γ' Γ : Scope} {ctx' : Context k Γ'}
    {ρ : Lifting k Γ' Γ} {ctx : Context k Γ} (hρ : Lifting.Typed sig s ctx' ρ ctx) :
    Lifting.Typed sig s ctx' ρ.withoutBlocks ctx where
  ren := hρ.ren
  var := hρ.var
  block := fun h => nomatch h
  secondOrder := hρ.secondOrder

/-- A lifting whose variables are typed gives the type `D` a type variable, declared after its
context, as the motive when the variable is a motive over a term of this type. -/
theorem Lifting.Typed.abstracted {s : Quality} {Γ' Γ : Scope} {ctx' : Context k Γ'}
    {ρ : Lifting k Γ' Γ} {ctx : Context k Γ} (hρ : Lifting.Typed sig s ctx' ρ.withoutBlocks ctx)
    {D : Name} {b : Lifting.BlockMotive k Γ' Γ}
    {Θ : Telescope k Γ' (List.replicate (b.varying + 1) ⟨.zero, .zero⟩)} {κ : Universe k}
    (hw : WfCtx sig (ctx'.secondOrder Θ (.sort κ) ⟨none, fun _ => none⟩))
    (hb : HasType sig (((ctx'.secondOrder Θ (.sort κ) ⟨none, fun _ => none⟩).append
      (b.telescope.rename (ρ.abstracted D b).ren)).var
        (b.type.rename (Ren.liftN _ (ρ.abstracted D b).ren))) b.abstracted.motive
      (.sort ⟨s, b.level⟩)) :
    Lifting.Typed sig s (ctx'.secondOrder Θ (.sort κ) ⟨none, fun _ => none⟩) (ρ.abstracted D b)
      ctx where
  ren := (hρ.weakenSecondOrder hw).ren
  var := fun hx => (hρ.weakenSecondOrder hw).var hx
  block := fun {E b'} hE => by
    have hE : (if E = D then some b.abstracted else none) = some b' := hE
    by_cases h : E = D
    · rw [ite_eq_left h] at hE
      cases hE
      exact hb
    · rw [ite_eq_right h] at hE
      exact nomatch hE
  secondOrder := fun hx => (hρ.weakenSecondOrder hw).secondOrder hx

/-- The lifting of a type that holds the type `D` of a block, by motives of which the one of `D` is
the lifting itself at its parameters renamed by `β`, is a type `A₀` over a type variable that stands
for the lifting, at the lifting: `A₀` is typed in the context extended by this type variable, and
is strictly positive in it. -/
theorem Term.Lifts.abstract_lifting {v : Lifting.Variables} {sig₀ : Signature}
    {decl : TypeDeclaration} {D : Name} {S : List Nat} {ns₀ : List Name}
    {body : decl.LiftingBody S ns₀}
    {I : Instance (decl.sorts + 1) (decl.liftingGrades S)}
    (fresh : ∀ e ∈ sig₀, ∀ E ∈ decl.names, E ∉ e.names) (hdecl : .typeDeclaration decl ∈ sig)
    (hD : D ∈ decl.names)
    (hI : decl.AsMany (List.ofFn I.lifted.sorts) (List.ofFn (Level.lifted (k := decl.levels)
      S.length)) (List.ofFn I.lifted.grades))
    (hL : WfCtx sig (decl.liftingParams D S I))
    {Γ₁ Γ₂ : Scope} {ctx₁ : Context (decl.levels + S.length) Γ₁}
    {ctx₂ : Context (decl.levels + S.length) Γ₂} {ρ : Lifting (decl.levels + S.length) Γ₂ Γ₁}
    (hρ : Lifting.Typed sig v.quality ctx₂ ρ.withoutBlocks ctx₁)
    {β : Ren Γ₂ ((decl.uniformScope.lifted S).extend (decl.varying + 1))}
    (hβ : TypedRen sig ctx₂ β (decl.liftingParams D S I))
    (hadm : decl.constraint hI.inst) (hP : WfCtx sig hI.params) {α : Ren Γ₁ decl.scope}
    (hα : TypedRen sig ctx₁ α hI.params)
    {as : InstanceArgs (decl.levels + S.length) Γ₁ decl.scope}
    (has : as = (InstanceArgs.identity decl.scope).rename α)
    (hU : ∀ {a} (x : Var decl.uniformScope a),
      (((InstanceArgs.identity _).rename β).uniform (decl.varying + 1)).toSubst
          ((decl.liftingUniform S I).ren x) =
        ((as.uniform decl.varying).toSubst x).rename (Ren.liftN _ ρ.ren))
    {b : Lifting.BlockMotive (decl.levels + S.length) Γ₂ Γ₁}
    (hb : b = ⟨decl.varying, hI.varyingTelescope as, hI.typeAt D as,
      (decl.liftingBlock D S I).motive.rename (Ren.liftN 1 (Ren.liftN _ β)),
      (decl.liftingSort S I).level, .unrestrictedUnrestricted, .linearLinear⟩)
    (hblk : ∀ E, ρ.block E = if E = D then some b else none)
    {A : Term (decl.levels + S.length) Γ₁} {T : Term (decl.levels + S.length) Γ₁}
    {t B' : Term (decl.levels + S.length) Γ₂} {m : Lifting.Result (decl.levels + S.length)}
    (hB : Term.Lifts sig v ρ (A.blockNest decl.names) t A B' m)
    (hO : A.OverBlock sig₀ decl (List.ofFn I.lifted.sorts) (List.ofFn (Level.lifted S.length))
      (List.ofFn I.lifted.grades) as)
    (hA : HasType sig ctx₁ A T) (ht : HasType sig ctx₂ t (A.rename ρ.ren))
    {marks marks' : Name → Nat → Prop} (hm : Lifting.Marks sig marks marks') {Γ₀ : Scope}
    {θ : Subst (decl.levels + S.length) Γ₁ Γ₀} (hθ : Subst.Neutral @θ)
    {A₁ : Term (decl.levels + S.length) Γ₀} (hA₁ : A = A₁.subst θ)
    (hn : A.blockNest decl.names = A₁.blockNest decl.names)
    (hpos : A₁.BlockPositive marks decl.names) :
    ∃ A₀ : Term (decl.levels + S.length)
        (Γ₂.extendBy (.family (decl.lifting D S ns₀ body).varyingParams) 1),
      A₀.subst ((decl.lifting D S ns₀ body).blockFamilies I ((InstanceArgs.identity _).rename β)) =
          B' ∧
        HasType sig (ctx₂.blockVariables ((decl.lifting D S ns₀ body).varyingTelescope I Level.var
          ((InstanceArgs.identity _).rename β)) ⟨v.quality, (decl.liftingSort S I).level⟩ 1) A₀
          (.sort ⟨v.quality, m.level⟩) ∧
        Term.Positive marks' (.zero : Var (Γ₂.extendBy (.family
          (decl.lifting D S ns₀ body).varyingParams) 1) _) A₀ := by
  subst hb
  let as' := (InstanceArgs.identity (k := decl.levels + S.length)
    ((decl.uniformScope.lifted S).extend (decl.varying + 1))).rename β
  have hY : (((decl.lifting D S ns₀ body).blockInstance I (Lifting.name D S)
      (as'.boundVarying (decl.varying + 1))).rename (Ren.liftN _ fun x =>
        .succ (Ren.weakenN _ x))).instantiate
      (((Args.bound decl.varyingParams).rename Ren.weaken).snocVarying (.var₀ .zero)) =
      (decl.liftingBlock D S I).motive.rename (Ren.liftN 1 (Ren.liftN _ β)) := by
    refine ((decl.lifting D S ns₀ body).blockInstance_boundVarying_instantiate I _ as' _ _).trans ?_
    refine congrArg (Term.inst _ _ _ _) ?_
    refine Eq.trans ?_ (InstanceArgs.withVarying_rename _ _ _).symm
    refine congr (congrArg InstanceArgs.withVarying ?_) ?_
    · refine (congrArg (InstanceArgs.rename _)
        (InstanceArgs.uniform_rename β (decl.varying + 1) _)).trans ?_
      refine (InstanceArgs.rename_rename_of (fun _ => rfl) _).trans ?_
      exact (InstanceArgs.rename_rename_of
        (α₁ := Ren.liftN 1 (Ren.liftN decl.varyingParams.length β))
        (α₂ := fun x => .succ (Ren.weakenN decl.varyingParams.length x))
        (α₃ := fun x => .succ (Ren.weakenN decl.varyingParams.length (β x)))
        (fun x => congrArg Var.succ (Ren.liftN_weakenN _ _ x)) _).symm
    · refine Eq.trans ?_ (Args.snocVarying_rename _ _ _).symm
      refine congr (congrArg Args.snocVarying ?_) rfl
      refine Eq.trans ?_ (Args.rename_rename_of (fun _ => rfl) _).symm
      refine (congrArg (Args.rename Ren.weaken) (Args.bound_rename _ β).symm).trans ?_
      exact Args.rename_rename_of (fun _ => rfl) _
  obtain ⟨A₀, hA₀, hB₀⟩ := hB.abstract (Lifting.abstracts_abstracted hblk hY)
    (u₀ := t.rename Ren.weaken)
    ((Term.subst_snoc_rename_weaken ..).trans (Term.subst_id_of (fun _ => rfl) t))
  refine ⟨A₀, hA₀, ?_, ?_⟩
  · have htel := TypeDeclaration.wfCtx_append_varyingTelescope (decl := decl.lifting D S ns₀ body)
      (I := I) (ls := Level.var) (ctx := ctx₂) (by rw [Context.substLevels_var]; exact hL)
      (by rw [Context.substLevels_var]; exact hβ)
    have hw := WfCtx.secondOrder (ψ := ⟨none, fun _ => none⟩) (WfType.ofSort (HasType.sort htel
      ⟨v.quality, (decl.liftingSort S I).level⟩))
    show HasType sig (Context.secondOrder ctx₂ (Telescope.rename (fun x => x) _) _ _) _ _
    rw [Telescope.rename_id_of fun _ => rfl]
    have hρw := hρ.weakenSecondOrder hw
    have hsrc := hI.wfCtx_typeAt hdecl hadm hD hP hα
    subst has
    refine Term.Lifts.hasType fresh hdecl hI (ρ := ρ.abstracted D _) ?_ (fun E b' hE => ?_) hB₀ hO
      hA ?_
    · refine hρ.abstracted (b := ⟨decl.varying, _, _, _, _, _, _⟩) hw ?_
      obtain ⟨hT⟩ : ∃ _ : WfType sig _ _, True := match hsrc with | .var hT => ⟨hT, trivial⟩
      have hγN := hρw.ren.liftN (contextPresuppositions.wfType hT)
      have hγ := hγN.lift (stableUnderRenaming.wfType hT hγN)
      have hδ := (TypedRen.weaken hsrc).comp
        (TypedRen.weakenN (contextPresuppositions.wfType hT))
      have hδ' := (TypedRen.weaken hγ.wfCtx).comp
        (TypedRen.weakenN (contextPresuppositions.wfType (stableUnderRenaming.wfType hT hγN)))
      have hX := hδ'.secondOrderIn (.zero (ctx := ctx₂))
      have hbs := stableUnderRenaming.hasArgs
        (HasArgs.bound (contextPresuppositions.wfType hT)) (TypedRen.weaken hsrc)
      rw [TypeDeclaration.AsMany.varyingTelescope, TypeDeclaration.varyingTelescope_rename,
        TypeDeclaration.varyingTelescope_rename, InstanceArgs.rename_rename_of
          (fun _ => rfl)] at hbs
      have hu := Eq.mp (congrArg (HasType sig _ (.var₀ .zero)) (by
        rw [TypeDeclaration.AsMany.typeAt, InstanceArgs.boundVarying, Term.rename,
          InstanceArgs.withVarying_rename, ← InstanceArgs.uniform_rename,
          ← InstanceArgs.uniform_rename, InstanceArgs.rename_rename_of (α₁ := Ren.weaken)
            (α₂ := Ren.weakenN _) (fun _ => rfl)])) (HasType.var hsrc .zero)
      have hargs := TypeDeclaration.lifting_hasArgs_varying (ns₀ := ns₀) (body := body) hI hL hγ
        ((hδ'.comp (TypedRen.weakenSecondOrder hw)).comp hβ) rfl
        (stableUnderRenaming.hasInstanceArgs
          (stableUnderRenaming.hasInstanceArgs (HasInstanceArgs.identity hP) hα) hδ)
        (fun x => ?_) hbs hu
      · have := HasType.secondOrder (sig := sig) (ts := ((Args.bound decl.varyingParams).rename
          Ren.weaken).snocVarying (.var₀ .zero)) hX ?_
        · exact Eq.mp (congrArg (HasType sig _ _) (Term.instantiate_eq_subst₀ (.sort _) _)) this
        · refine Eq.mp (congr (congrArg (HasArgs sig _) ?_) ?_) hargs
          rotate_left
          · refine ((congrArg (Telescope.rename _)
              ((decl.lifting D S ns₀ body).varyingTelescope_rename _ I Level.var _)).trans
              (((decl.lifting D S ns₀ body).varyingTelescope_rename _ I Level.var _).trans
                (congrArg ((decl.lifting D S ns₀ body).varyingTelescope I Level.var) ?_))).symm
            exact (congrArg (InstanceArgs.rename _) (InstanceArgs.rename_rename_of
              (fun _ => rfl) _)).trans (InstanceArgs.rename_rename_of (fun _ => rfl) _)
          refine congr (congrArg Args.snocVarying ?_) rfl
          refine (Args.rename_rename_of (α₁ := Ren.lift (Ren.liftN decl.varyingParams.length
            ρ.withoutBlocks.weaken.ren)) (α₂ := Ren.weaken) (fun _ => rfl) _).trans ?_
          refine (Args.rename_rename_of (α₁ := Ren.weaken) (α₂ := Ren.liftN
            decl.varyingParams.length ρ.withoutBlocks.weaken.ren) (fun _ => rfl) _).symm.trans ?_
          exact congrArg (Args.rename Ren.weaken) (Args.bound_rename _ _)
      · have h := congrArg (Term.rename (Ren.liftN _ fun {a} (y : Var Γ₂ a) =>
          (.succ (Ren.weakenN decl.varyingParams.length (.succ y)) : Var (.var :: Scope.extend
            (.family (decl.lifting D S ns₀ body).varyingParams :: Γ₂)
              decl.varyingParams.length) a))) (hU x)
        rw [InstanceArgs.toSubst_rename, ← InstanceArgs.uniform_rename,
          InstanceArgs.rename_rename_of (fun _ => rfl)] at h
        refine Eq.trans h ?_
        rw [InstanceArgs.uniform_rename (fun x => Ren.weaken (Ren.weakenN
          decl.varyingParams.length x)), ← InstanceArgs.toSubst_rename]
        refine (Term.rename_rename_of (Ren.liftN_comp_of _ fun _ => rfl) _).trans
          (Term.rename_rename_of (Ren.liftN_comp_of _ fun y => ?_) _).symm
        exact congrArg Var.succ (Ren.liftN_weakenN _ _ y)
    · have hE : (if E = D then some _ else none) = some b' := hE
      by_cases h : E = D
      · subst h
        rw [ite_eq_left rfl] at hE
        cases hE
        exact ⟨_, _, _, _, rfl⟩
      · rw [ite_eq_right h] at hE
        exact nomatch hE
    · have := stableUnderRenaming.hasType ht (TypedRen.weakenSecondOrder hw)
      rwa [Term.rename_rename_of (fun _ => rfl)] at this
  · subst hA₁
    have hu : (t.rename Ren.weaken).Avoids (.zero : Var (.family
        (List.replicate (decl.varying + 1) ⟨.zero, .zero⟩) :: Γ₂) _) := ⟨t, rfl⟩
    exact Term.Lifts.positive_abstracted hm hθ hpos hu (hn ▸ hB₀)

/-- The motive of the type lifted, the lifting itself, in the scope of the lifting renamed by `β'`
and extended by `n` variables, is over the parameters of the block renamed. -/
theorem TypeDeclaration.liftingScope_block_liftN {decl : TypeDeclaration} {D : Name} {S : List Nat}
    {I : Instance (decl.sorts + 1) (decl.liftingGrades S)}
    (hI : decl.AsMany (List.ofFn I.lifted.sorts) (List.ofFn (Level.lifted (k := decl.levels)
      S.length)) (List.ofFn I.lifted.grades))
    {α : Ren (decl.uniformScope.extend (decl.varying + 1)) decl.scope}
    (hα₀ : ∀ {a} (x : Var decl.scope a), α x = Ren.weakenTop decl.varying x) {Γ' : Scope}
    {ρ : Lifting (decl.levels + S.length) Γ' (decl.uniformScope.extend (decl.varying + 1))}
    {β' : Ren Γ' ((decl.uniformScope.lifted S).extend (decl.varying + 1))}
    (hblk : ∀ E, ρ.block E =
      ((decl.liftingScope D S I).block E).map (Lifting.BlockMotive.rename β')) (n : Nat)
    (E : Name) :
    (ρ.liftN n).block E = if E = D then some ⟨decl.varying,
      hI.varyingTelescope ((InstanceArgs.identity decl.scope).rename fun x =>
        Ren.weakenN n (α x)),
      hI.typeAt D ((InstanceArgs.identity decl.scope).rename fun x =>
        Ren.weakenN n (α x)),
      (decl.liftingBlock D S I).motive.rename
        (Ren.liftN 1 (Ren.liftN _ fun x => Ren.weakenN n (β' x))),
      (decl.liftingSort S I).level, .unrestrictedUnrestricted, .linearLinear⟩ else none := by
  obtain rfl : @α = fun {_} x => Ren.weakenTop decl.varying x := by
    funext a x
    exact hα₀ x
  rw [Lifting.liftN_block, hblk]
  by_cases h : E = D
  · rw [ite_eq_left h, show (decl.liftingScope D S I).block E = some (decl.liftingBlock D S I) from
      ite_eq_left h]
    refine congrArg some (Lifting.BlockMotive.mk_congr _ _ _ ?_ ?_ ?_)
    · have e : decl.varyingTelescope I.lifted (Level.lifted S.length) =
          hI.varyingTelescope (Γ := decl.uniformScope.extend (decl.varying + 1)) := by
        funext as
        simp only [TypeDeclaration.AsMany.varyingTelescope, TypeDeclaration.AsMany.inst,
          TypeDeclaration.AsMany.levelSubst, List.getFin_ofFn, Instance.AsMany.inst_ofFn]
      refine (congrArg (Telescope.rename _) (congrFun e _)).trans ?_
      refine (decl.varyingTelescope_rename _ _ _ _).trans ?_
      exact congrArg _ (InstanceArgs.rename_rename_of (fun _ => rfl) _)
    · refine (Term.rename_eq_subst_of (θ := Subst.liftN _ (Ren.toSubst (Ren.weakenN n)))
        (Subst.liftN_eta_of _ fun _ => rfl) _).trans ?_
      refine (hI.typeAt_subst _ D _).trans ?_
      rw [← InstanceArgs.rename_eq_subst, InstanceArgs.rename_rename_of (fun _ => rfl)]
    · exact Term.rename_rename_of (Ren.liftN_comp_of 1 (Ren.liftN_comp_of _ fun _ => rfl)) _
  · rw [ite_eq_right h, show (decl.liftingScope D S I).block E = none from ite_eq_right h]
    rfl

end Sic.Core
