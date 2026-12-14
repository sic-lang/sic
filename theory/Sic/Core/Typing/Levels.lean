module

public import Sic.Core.Typing
import Sic.Core.Coinduction.Substitution
import Sic.Core.Results.Substitution
import Sic.Core.Resumption.Substitution
import Sic.Core.Typing.Induction

/-!
# Typing at Instantiated Levels

This module proves that the judgments in a context of annex 15 of RFC 36 hold once levels replace
their level variables, in the context, the terms, the types, the telescopes and the sorts.
A rule reads the levels only by the equality and the order of levels, which every instantiation
keeps, and by the instances of the entries of the signature, whose levels are instantiated in turn.

The entries of the signature are checked once with their level variables, and the rules use them at
the levels of each instance.
The lifting of a codata type has more level variables than the type, whose parameters and
destructors it reads at its own.
The proof is by the induction on the derivations, `Derivations.induction`, with the fields of
`StableUnderLevels` as its motives.

ADE have no level variables: their levels are terms, which their substitutions instantiate.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

/-- The judgments in a context hold once levels replace their level variables. -/
structure StableUnderLevels : Prop where
  /-- A well-formed context is well formed at instantiated levels.
  RFC: `\mathsf{lvl}_\vdash.\Gamma` -/
  wfCtx : ∀ {sig : Signature} {k k' : Nat} (ls' : Fin k → Level k') {Γ : Scope}
    {ctx : Context k Γ}, WfCtx sig ctx → WfCtx sig (ctx.substLevels ls')
  /-- A type is a type at instantiated levels.
  RFC: `\mathsf{lvl}_\vdash.A` -/
  wfType : ∀ {sig : Signature} {k k' : Nat} (ls' : Fin k → Level k') {Γ : Scope}
    {ctx : Context k Γ} {A : Term k Γ},
    WfType sig ctx A → WfType sig (ctx.substLevels ls') (A.substLevels ls')
  /-- Equal types are equal at instantiated levels.
  RFC: `\mathsf{lvl}_\vdash.A_\equiv` -/
  eqType : ∀ {sig : Signature} {k k' : Nat} (ls' : Fin k → Level k') {Γ : Scope}
    {ctx : Context k Γ} {A B : Term k Γ},
    EqType sig ctx A B → EqType sig (ctx.substLevels ls') (A.substLevels ls') (B.substLevels ls')
  /-- A term of a type is a term of it at instantiated levels.
  RFC: `\mathsf{lvl}_\vdash.t` -/
  hasType : ∀ {sig : Signature} {k k' : Nat} (ls' : Fin k → Level k') {Γ : Scope}
    {ctx : Context k Γ} {t A : Term k Γ},
    HasType sig ctx t A → HasType sig (ctx.substLevels ls') (t.substLevels ls') (A.substLevels ls')
  /-- Equal terms are equal at instantiated levels.
  RFC: `\mathsf{lvl}_\vdash.t_\equiv` -/
  eqTerm : ∀ {sig : Signature} {k k' : Nat} (ls' : Fin k → Level k') {Γ : Scope}
    {ctx : Context k Γ} {t u A : Term k Γ},
    EqTerm sig ctx t u A →
      EqTerm sig (ctx.substLevels ls') (t.substLevels ls') (u.substLevels ls') (A.substLevels ls')
  /-- Arguments of a telescope are arguments of it at instantiated levels.
  RFC: `\mathsf{lvl}_\vdash.\bar t` -/
  hasArgs : ∀ {sig : Signature} {k k' : Nat} (ls' : Fin k → Level k') {Γ : Scope}
    {ps : List Parameter} {ctx : Context k Γ} {ts : Args k Γ ps} {Θ : Telescope k Γ ps},
    HasArgs sig ctx ts Θ →
      HasArgs sig (ctx.substLevels ls') (ts.substLevels ls') (Θ.substLevels ls')
  /-- Equal arguments of a telescope are equal at instantiated levels.
  RFC: `\mathsf{lvl}_\vdash.\bar t_\equiv` -/
  eqArgs : ∀ {sig : Signature} {k k' : Nat} (ls' : Fin k → Level k') {Γ : Scope}
    {ps : List Parameter} {ctx : Context k Γ} {ts us : Args k Γ ps} {Θ : Telescope k Γ ps},
    EqArgs sig ctx ts us Θ →
      EqArgs sig (ctx.substLevels ls') (ts.substLevels ls') (us.substLevels ls')
        (Θ.substLevels ls')
  /-- Arguments of an instance are arguments of its parameters at instantiated levels.
  RFC: `\mathsf{lvl}_\vdash.\bar a` -/
  hasInstanceArgs : ∀ {sig : Signature} {k k' : Nat} (ls' : Fin k → Level k') {Γ Δ : Scope}
    {ctx : Context k Γ} {as : InstanceArgs k Γ Δ} {params : Context k Δ},
    HasInstanceArgs sig ctx as params →
      HasInstanceArgs sig (ctx.substLevels ls') (as.substLevels ls') (params.substLevels ls')
  /-- Equal arguments of instances are equal at instantiated levels.
  RFC: `\mathsf{lvl}_\vdash.\bar a_\equiv` -/
  eqInstanceArgs : ∀ {sig : Signature} {k k' : Nat} (ls' : Fin k → Level k') {Γ Δ : Scope}
    {ctx : Context k Γ} {as₁ as₂ : InstanceArgs k Γ Δ} {params : Context k Δ},
    EqInstanceArgs sig ctx as₁ as₂ params →
      EqInstanceArgs sig (ctx.substLevels ls') (as₁.substLevels ls') (as₂.substLevels ls')
        (params.substLevels ls')
  /-- A telescope in a sort is in the sort at instantiated levels.
  RFC: `\mathsf{lvl}_\vdash.\Theta` -/
  wfTelescope : ∀ {sig : Signature} {k k' : Nat} (ls' : Fin k → Level k') {Γ : Scope}
    {ps : List Parameter} {ctx : Context k Γ} {Θ : Telescope k Γ ps} {κ : Universe k},
    WfTelescope sig ctx Θ κ →
      WfTelescope sig (ctx.substLevels ls') (Θ.substLevels ls') (κ.substLevels ls')
  /-- A telescope in sorts is in the sorts at instantiated levels.
  RFC: `\mathsf{lvl}_\vdash.\Theta_{\bar\kappa}` -/
  wfTelescopeSorts : ∀ {sig : Signature} {k k' : Nat} (ls' : Fin k → Level k') {Γ : Scope}
    {ps : List Parameter} {ctx : Context k Γ} {Θ : Telescope k Γ ps} {κs : List (Universe k)}
    {l : Level k},
    WfTelescopeSorts sig ctx Θ κs l →
      WfTelescopeSorts sig (ctx.substLevels ls') (Θ.substLevels ls')
        (κs.map (Universe.substLevels ls')) (l.subst ls')
  /-- Equal telescopes in a sort are equal in the sort at instantiated levels.
  RFC: `\mathsf{lvl}_\vdash.\Theta_\equiv` -/
  eqTelescope : ∀ {sig : Signature} {k k' : Nat} (ls' : Fin k → Level k') {Γ : Scope}
    {ps : List Parameter} {ctx : Context k Γ} {Θ₁ Θ₂ : Telescope k Γ ps} {κ : Universe k},
    EqTelescope sig ctx Θ₁ Θ₂ κ →
      EqTelescope sig (ctx.substLevels ls') (Θ₁.substLevels ls') (Θ₂.substLevels ls')
        (κ.substLevels ls')

/-- The induction hypothesis of the arguments of an instance, at the levels `ls'`. -/
theorem HasInstanceArgs.substLevels_getFin {sig : Signature} {k k' : Nat} {Γ : Scope}
    {ctx : Context k' Γ} {decl : TypeDeclaration} {I : Instance decl.sorts decl.grades}
    {ls : List (Level k)} (hl : ls.length = decl.levels) {ls' : Fin k → Level k'}
    {as : InstanceArgs k' Γ decl.scope}
    (h : HasInstanceArgs sig ctx as
      (((decl.params I).substLevels (ls.getFin hl)).substLevels ls')) :
    HasInstanceArgs sig ctx as ((decl.params I).substLevels
      ((ls.map (Level.subst ls')).getFin ((List.length_map _).trans hl))) := by
  rw [Context.substLevels_substLevels_getFin] at h
  exact h

/-- The induction hypothesis of the arguments of two equal instances, at the levels `ls'`. -/
theorem EqInstanceArgs.substLevels_getFin {sig : Signature} {k k' : Nat} {Γ : Scope}
    {ctx : Context k' Γ} {decl : TypeDeclaration} {I : Instance decl.sorts decl.grades}
    {ls : List (Level k)} (hl : ls.length = decl.levels) {ls' : Fin k → Level k'}
    {as₁ as₂ : InstanceArgs k' Γ decl.scope}
    (h : EqInstanceArgs sig ctx as₁ as₂
      (((decl.params I).substLevels (ls.getFin hl)).substLevels ls')) :
    EqInstanceArgs sig ctx as₁ as₂ ((decl.params I).substLevels
      ((ls.map (Level.subst ls')).getFin ((List.length_map _).trans hl))) := by
  rw [Context.substLevels_substLevels_getFin] at h
  exact h

/-- The judgments in a context hold once levels replace their level variables.
RFC: `\mathsf{lvl}_\vdash.\Gamma`
RFC: `\mathsf{lvl}_\vdash.A`
RFC: `\mathsf{lvl}_\vdash.A_\equiv`
RFC: `\mathsf{lvl}_\vdash.t`
RFC: `\mathsf{lvl}_\vdash.t_\equiv`
RFC: `\mathsf{lvl}_\vdash.\bar t`
RFC: `\mathsf{lvl}_\vdash.\bar t_\equiv`
RFC: `\mathsf{lvl}_\vdash.\bar a`
RFC: `\mathsf{lvl}_\vdash.\bar a_\equiv`
RFC: `\mathsf{lvl}_\vdash.\Theta`
RFC: `\mathsf{lvl}_\vdash.\Theta_{\bar\kappa}`
RFC: `\mathsf{lvl}_\vdash.\Theta_\equiv` -/
theorem stableUnderLevels : StableUnderLevels := by
  suffices H : Derivations.Conclusion
      (wfCtx := fun sig {k Γ} ctx _ => ∀ {k'} (ls' : Fin k → Level k'),
        WfCtx sig (ctx.substLevels ls'))
      (wfType := fun sig {k Γ} ctx A _ => ∀ {k'} (ls' : Fin k → Level k'),
        WfType sig (ctx.substLevels ls') (A.substLevels ls'))
      (eqType := fun sig {k Γ} ctx A B _ => ∀ {k'} (ls' : Fin k → Level k'),
        EqType sig (ctx.substLevels ls') (A.substLevels ls') (B.substLevels ls'))
      (hasType := fun sig {k Γ} ctx t A _ => ∀ {k'} (ls' : Fin k → Level k'),
        HasType sig (ctx.substLevels ls') (t.substLevels ls') (A.substLevels ls'))
      (eqTerm := fun sig {k Γ} ctx t u A _ => ∀ {k'} (ls' : Fin k → Level k'),
        EqTerm sig (ctx.substLevels ls') (t.substLevels ls') (u.substLevels ls')
          (A.substLevels ls'))
      (hasArgs := fun sig {k Γ ps} ctx ts Θ _ => ∀ {k'} (ls' : Fin k → Level k'),
        HasArgs sig (ctx.substLevels ls') (ts.substLevels ls') (Θ.substLevels ls'))
      (eqArgs := fun sig {k Γ ps} ctx ts us Θ _ => ∀ {k'} (ls' : Fin k → Level k'),
        EqArgs sig (ctx.substLevels ls') (ts.substLevels ls') (us.substLevels ls')
          (Θ.substLevels ls'))
      (hasInstanceArgs := fun sig {k Γ Δ} ctx as params _ => ∀ {k'} (ls' : Fin k → Level k'),
        HasInstanceArgs sig (ctx.substLevels ls') (as.substLevels ls') (params.substLevels ls'))
      (eqInstanceArgs := fun sig {k Γ Δ} ctx as₁ as₂ params _ => ∀ {k'} (ls' : Fin k → Level k'),
        EqInstanceArgs sig (ctx.substLevels ls') (as₁.substLevels ls') (as₂.substLevels ls')
          (params.substLevels ls'))
      (wfTelescope := fun sig {k Γ ps} ctx Θ κ _ => ∀ {k'} (ls' : Fin k → Level k'),
        WfTelescope sig (ctx.substLevels ls') (Θ.substLevels ls') (κ.substLevels ls'))
      (wfTelescopeSorts := fun sig {k Γ ps} ctx Θ κs l _ => ∀ {k'} (ls' : Fin k → Level k'),
        WfTelescopeSorts sig (ctx.substLevels ls') (Θ.substLevels ls')
          (κs.map (Universe.substLevels ls')) (l.subst ls'))
      (eqTelescope := fun sig {k Γ ps} ctx Θ₁ Θ₂ κ _ => ∀ {k'} (ls' : Fin k → Level k'),
        EqTelescope sig (ctx.substLevels ls') (Θ₁.substLevels ls') (Θ₂.substLevels ls')
          (κ.substLevels ls')) from
    ⟨fun ls' => fun h => H.wfCtx h ls', fun ls' => fun h => H.wfType h ls',
      fun ls' => fun h => H.eqType h ls', fun ls' => fun h => H.hasType h ls',
      fun ls' => fun h => H.eqTerm h ls', fun ls' => fun h => H.hasArgs h ls',
      fun ls' => fun h => H.eqArgs h ls', fun ls' => fun h => H.hasInstanceArgs h ls',
      fun ls' => fun h => H.eqInstanceArgs h ls', fun ls' => fun h => H.wfTelescope h ls',
      fun ls' => fun h => H.wfTelescopeSorts h ls', fun ls' => fun h => H.eqTelescope h ls'⟩
  apply Derivations.induction
  case wfCtx_empty => exact fun h h_ih => fun ls' => .empty h
  case wfCtx_var => exact fun h h_ih => fun ls' => .var (h_ih ls')
  case wfCtx_secondOrder =>
    refine fun h h_ih => fun ls' => ?_
    have ih := h_ih ls'
    rw [Context.substLevels_append] at ih
    exact .secondOrder ih
  case wfType_univType => exact fun h h_ih => fun ls' => .univType (h_ih ls')
  case wfType_propType => exact fun h h_ih => fun ls' => .propType (h_ih ls')
  case eqType_refl => exact fun h h_ih => fun ls' => .refl (h_ih ls')
  case eqType_symm => exact fun h h_ih => fun ls' => .symm (h_ih ls')
  case eqType_trans => exact fun h₁ h₂ h₁_ih h₂_ih => fun ls' => .trans (h₁_ih ls') (h₂_ih ls')
  case eqType_univType => exact fun h h_ih => fun ls' => .univType (h_ih ls')
  case eqType_propType => exact fun h h_ih => fun ls' => .propType (h_ih ls')
  case hasType_var =>
    exact fun hctx hx hctx_ih => fun ls' =>
      .var (hctx_ih ls') (hx.substLevels ls')
  case hasType_secondOrder =>
    refine fun hX hts hts_ih => fun ls' => ?_
    rw [Term.substLevels_instantiate]
    exact .secondOrder (hX.substLevels ls') (hts_ih ls')
  case hasType_const =>
    intro sig k Γ ctx f j k' g m p A κ qs ls ps hctx h hqp hl hctx_ih _ ls'
    rw [Signature.instanceType_substLevels, ← Level.getFin_map_subst ls' ls hl]
    exact .const (hctx_ih ls') h hqp _
  case hasType_univ => exact fun hctx hctx_ih => fun ls' => .univ (hctx_ih ls')
  case hasType_prop => exact fun hctx hctx_ih => fun ls' => .prop (hctx_ih ls')
  case hasType_inst =>
    refine fun h hqp hl hadm has has_ih => fun ls' => ?_
    have has' := (has_ih ls').substLevels_getFin hl
    rw [Term.substLevels, Term.substLevels, Universe.substLevels_substLevels_getFin]
    exact .inst h hqp _ hadm has'
  case hasType_equality =>
    exact fun hA ht hu hA_ih ht_ih hu_ih => fun ls' =>
      .equality (hA_ih ls') (ht_ih ls') (hu_ih ls')
  case hasType_reflProof =>
    exact fun hA ht hA_ih ht_ih => fun ls' =>
      .reflProof (hA_ih ls') (ht_ih ls')
  case hasType_transp =>
    intro sig k Γ ctx s l κ A t₁ t₂ t u C hA ht₁ ht₂ hC ht hu hA_ih ht₁_ih ht₂_ih hC_ih ht_ih hu_ih
      k' ls'
    have hu' := hu_ih ls'
    rw [Term.substLevels_subst₀_single] at hu'
    rw [Term.substLevels_subst₀_single]
    exact .transp (κ := κ.substLevels ls') (hA_ih ls') (ht₁_ih ls') (ht₂_ih ls')
      (hC_ih ls') (ht_ih ls') hu'
  case hasType_propExt =>
    refine fun hA hB ht hu hA_ih hB_ih ht_ih hu_ih => fun ls' => ?_
    have ht' := ht_ih ls'
    have hu' := hu_ih ls'
    rw [Term.substLevels_rename] at ht' hu'
    exact .propExt (hA_ih ls') (hB_ih ls') ht' hu'
  case hasType_coind =>
    intro sig k Γ ctx decl D T qs ls ps as l' t₁ t₂ t As gs h' A κs κΘs h hqp hl hadm hpre has hh
      hA hAl hAt ht₁ ht₂ ht hΘt hgl hgs hgsB hBt hBt₂ hgt hgtB hgr hgrB has_ih hAt_ih ht₁_ih
      ht₂_ih ht_ih hΘt_ih hBt_ih hBt₂_ih hgt_ih hgtB_ih hgr_ih hgrB_ih k' ls'
    have has' := (has_ih ls').substLevels_getFin hl
    have hsort := congrArg Universe.level
      (Universe.substLevels_substLevels_getFin ls' (decl.sort hqp.inst) ls hl)
    -- The arguments over the parameters that vary and the context extended by these parameters, at
    -- the levels `ls'`.
    have hB := InstanceArgs.boundVarying_substLevels ls' decl.varying as
    have hV := Context.substLevels_append_varyingTelescope ls' ctx decl hqp.inst hl as
    -- The telescopes, the results and the observations of a destructor at the levels `ls'`.
    have eΘ := fun {ps₁ : List Parameter} {Ξ : Scope} {Θ : Telescope decl.levels Ξ ps₁}
        {B : Term decl.levels (Ξ.extend ps₁.length)} {ψ : ResultOwnership Grade ps₁.length}
        {T' : CodataType decl.sorts decl.grades decl.levels decl.scope} {d : Name}
        {p q ς : Grade} (hd : (T'.body hqp.inst).Pos d p q ς Ξ Θ B ψ) x =>
      hd.coindTelescope_substLevels_getFin ls hl T'.name qs ps (as.boundVarying decl.varying) x ls'
    have eB := fun {ps₁ : List Parameter} {Ξ : Scope} {Θ : Telescope decl.levels Ξ ps₁}
        {B : Term decl.levels (Ξ.extend ps₁.length)} {ψ : ResultOwnership Grade ps₁.length}
        {T' : CodataType decl.sorts decl.grades decl.levels decl.scope} {d : Name}
        {p q ς : Grade} (hd : (T'.body hqp.inst).Pos d p q ς Ξ Θ B ψ) x =>
      hd.coindResult_substLevels_getFin ls hl T'.name qs ps (as.boundVarying decl.varying) x ls'
    have eo : ∀ (D' d : Name) (ps₁ : List Parameter)
        (x : Var ((Γ.extend decl.varyingParams.length).extend 2) .var),
        ((Term.var₀ x : Term k ((Γ.extend decl.varyingParams.length).extend 2)).observation D' qs
          ls ps ((as.boundVarying decl.varying).rename (Ren.weakenN 2)) d ps₁).substLevels ls' =
        (Term.var₀ x : Term k' ((Γ.extend decl.varyingParams.length).extend 2)).observation D' qs
          (ls.map (Level.subst ls')) ps
          (((as.boundVarying decl.varying).substLevels ls').rename (Ren.weakenN 2)) d ps₁ :=
      fun D' d ps₁ x => by
        rw [Term.observation_substLevels, InstanceArgs.substLevels_rename]
        rfl
    have ectx : ∀ (T' : CodataType decl.sorts decl.grades decl.levels decl.scope),
        (((ctx.append (decl.varyingTelescope hqp.inst (ls.getFin hl) as)).var
          (.inst T'.name qs ls ps (as.boundVarying decl.varying))).var
          ((Term.inst T'.name qs ls ps (as.boundVarying decl.varying)).rename
            Ren.weaken)).substLevels ls' =
        (((ctx.append (decl.varyingTelescope hqp.inst (ls.getFin hl) as)).substLevels ls').var
          (.inst T'.name qs (ls.map (Level.subst ls')) ps
            ((as.boundVarying decl.varying).substLevels ls'))).var
          ((Term.inst T'.name qs (ls.map (Level.subst ls')) ps
            ((as.boundVarying decl.varying).substLevels ls')).rename Ren.weaken) := fun T' => by
      simp only [Context.substLevels, Term.substLevels_rename]
      rfl
    have ectx3 : ∀ (T' : CodataType decl.sorts decl.grades decl.levels decl.scope)
        (A₀ : Term k ((Γ.extend decl.varyingParams.length).extend 2)),
        ((((ctx.append (decl.varyingTelescope hqp.inst (ls.getFin hl) as)).var
          (.inst T'.name qs ls ps (as.boundVarying decl.varying))).var
          ((Term.inst T'.name qs ls ps (as.boundVarying decl.varying)).rename
            Ren.weaken)).var A₀).substLevels ls' =
        ((((ctx.append (decl.varyingTelescope hqp.inst (ls.getFin hl) as)).substLevels ls').var
          (.inst T'.name qs (ls.map (Level.subst ls')) ps
            ((as.boundVarying decl.varying).substLevels ls'))).var
          ((Term.inst T'.name qs (ls.map (Level.subst ls')) ps
            ((as.boundVarying decl.varying).substLevels ls')).rename Ren.weaken)).var
          (A₀.substLevels ls') := fun T' A₀ =>
      congrArg (fun c => Context.var c (A₀.substLevels ls')) (ectx T')
    have cast : ∀ {Ψ : Scope} {c c' : Context k' Ψ} {t t' B B' : Term k' Ψ},
        HasType sig c t B → c = c' → t = t' → B = B' → HasType sig c' t' B' :=
      fun h e₀ e₁ e₂ => e₀ ▸ e₁ ▸ e₂ ▸ h
    rw [Term.substLevels, show ((decl.sort hqp.inst).substLevels
      (ls.getFin hl)).level.subst ls' = _ from hsort]
    refine .coind (l' := l'.subst ls') (κs := fun i => (κs i).substLevels ls')
      (κΘs := fun i => (κΘs i).map (Universe.substLevels ls')) h hqp _ hadm ?_ has'
      hh (Terms.get_substLevels_of ls' hA) ((Terms.length_substLevels ls' As).trans hAl) ?_
      (ht₁_ih ls') (ht₂_ih ls') ?_ ?_
      ((DestructorBranches.length_substLevels ls' gs).trans hgl) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals try rw [← hB]
    all_goals try rw [← hV]
    · rintro ⟨i, j, T', d, p, q, ς, ps₁, Ξ, Θ, B, ψ, hd, hi, hne⟩
      exact hpre ⟨i, j, T', d, p, q, ς, ps₁, Ξ, Θ, B, ψ, hd, hi, fun e =>
        hne ((eΘ hd _).symm.trans ((congrArg _ e).trans (eΘ hd _)))⟩
    · intro j T' A' hj hA'
      obtain ⟨A₀, hA₀, rfl⟩ := Terms.get_substLevels ls' hA'
      have ih := hAt_ih j T' A₀ hj hA₀ ls'
      simp only [Context.substLevels, Term.substLevels_rename] at ih
      exact ih
    · have ih := ht_ih ls'
      rw [Term.relationAt_substLevels, ← InstanceArgs.varying_substLevels] at ih
      exact ih
    · intro i j T' d p q ς ps₁ Ξ Θ B ψ hi hd hne
      have ih := hΘt_ih i j T' d p q ς ps₁ Ξ Θ B ψ hi hd
        (fun e => hne ((eΘ hd _).symm.trans ((congrArg _ e).trans (eΘ hd _)))) ls'
      rw [Telescope.packLevel_subst] at ih
      exact (ectx T') ▸ (eΘ hd _) ▸ ih
    · intro i j T' d p q ς ps₁ Ξ Θ B ψ A' cb' hi hA' hd hcb' he
      obtain ⟨A₀, hA₀, rfl⟩ := Terms.get_substLevels ls' hA'
      obtain ⟨cb, hcb, rfl⟩ := hd.coindBranch_of_substLevels ls hl T'.name qs ps
        (as.boundVarying decl.varying) ls' (ectx3 T' A₀) hcb'
      obtain ⟨g, hg⟩ := hgs i j T' d p q ς ps₁ Ξ Θ B ψ A₀ cb hi hA₀ hd hcb
        ((hd.coindResult_rename_substLevels_iff ls hl T'.name qs ps (as.boundVarying decl.varying)
          ls' cb).1 he)
      exact ⟨_, DestructorBranches.get_substLevels_of ls' hg⟩
    · intro i j T' d p q ς ps₁ Ξ Θ B ψ A' cb' hi hA' hd hcb' hne
      obtain ⟨A₀, hA₀, rfl⟩ := Terms.get_substLevels ls' hA'
      obtain ⟨cb, hcb, rfl⟩ := hd.coindBranch_of_substLevels ls hl T'.name qs ps
        (as.boundVarying decl.varying) ls' (ectx3 T' A₀) hcb'
      obtain ⟨g, hg⟩ := hgsB i j T' d p q ς ps₁ Ξ Θ B ψ A₀ cb hi hA₀ hd hcb fun e =>
        hne ((hd.coindResult_rename_substLevels_iff ls hl T'.name qs ps
          (as.boundVarying decl.varying) ls' cb).2 e)
      exact ⟨_, DestructorBranches.get_substLevels_of ls' hg⟩
    · intro i j T' d p q ς ps₁ Ξ Θ B ψ A' cb' hi hA' hd hcb' hn
      obtain ⟨A₀, hA₀, rfl⟩ := Terms.get_substLevels ls' hA'
      obtain ⟨cb, hcb, rfl⟩ := hd.coindBranch_of_substLevels ls hl T'.name qs ps
        (as.boundVarying decl.varying) ls' (ectx3 T' A₀) hcb'
      have ih := hBt_ih i j T' d p q ς ps₁ Ξ Θ B ψ A₀ cb hi hA₀ hd hcb hn ls'
      exact cast ih rfl ((Term.substLevels_rename _ _ _).trans (congrArg (Term.rename _) (eB hd _)))
        rfl
    · intro i j T' d p q ς ps₁ Ξ Θ B ψ A' cb' hi hA' hd hcb' hn hne
      obtain ⟨A₀, hA₀, rfl⟩ := Terms.get_substLevels ls' hA'
      obtain ⟨cb, hcb, rfl⟩ := hd.coindBranch_of_substLevels ls hl T'.name qs ps
        (as.boundVarying decl.varying) ls' (ectx3 T' A₀) hcb'
      have ih := hBt₂_ih i j T' d p q ς ps₁ Ξ Θ B ψ A₀ cb hi hA₀ hd hcb hn (fun e =>
        hne ((hd.coindResult_rename_substLevels_iff ls hl T'.name qs ps
          (as.boundVarying decl.varying) ls' cb).2 e)) ls'
      exact cast ih rfl ((Term.substLevels_rename _ _ _).trans (congrArg (Term.rename _) (eB hd _)))
        rfl
    · intro i j T' d p q ς ps₁ Ξ Θ B ψ A' cb' g hi hA' hd hcb' hn heq hg
      obtain ⟨A₀, hA₀, rfl⟩ := Terms.get_substLevels ls' hA'
      obtain ⟨cb, hcb, rfl⟩ := hd.coindBranch_of_substLevels ls hl T'.name qs ps
        (as.boundVarying decl.varying) ls' (ectx3 T' A₀) hcb'
      obtain ⟨g₀, hg₀, rfl⟩ := DestructorBranches.get_substLevels ls' hg
      have ih := hgt_ih i j T' d p q ς ps₁ Ξ Θ B ψ A₀ cb g₀ hi hA₀ hd hcb hn
        ((hd.coindResult_rename_substLevels_iff ls hl T'.name qs ps (as.boundVarying decl.varying)
          ls' cb).1 heq) hg₀ ls'
      exact cast ih rfl (Term.substLevels_rename _ _ _)
        ((cb.obsEq_substLevels ls' _ _ _ _).trans (congr (congr (congrArg
          (CoindBranch.obsEq _ _) (eB hd _)) (eo _ _ _ _)) (eo _ _ _ _)))
    · intro i j T' d p q ς ps₁ Ξ Θ B ψ A' cb' g hi hA' hd hcb' hn hne hg
      obtain ⟨A₀, hA₀, rfl⟩ := Terms.get_substLevels ls' hA'
      obtain ⟨cb, hcb, rfl⟩ := hd.coindBranch_of_substLevels ls hl T'.name qs ps
        (as.boundVarying decl.varying) ls' (ectx3 T' A₀) hcb'
      obtain ⟨g₀, hg₀, rfl⟩ := DestructorBranches.get_substLevels ls' hg
      have ih := hgtB_ih i j T' d p q ς ps₁ Ξ Θ B ψ A₀ cb g₀ hi hA₀ hd hcb hn (fun e =>
        hne ((hd.coindResult_rename_substLevels_iff ls hl T'.name qs ps
          (as.boundVarying decl.varying) ls' cb).2 e)) hg₀ ls'
      exact cast ih (congrArg (Context.var _) ((cb.resultEq_substLevels ls' _ _ _).trans
          (congr (congrArg (CoindBranch.resultEq _ _) (eB hd _)) (eB hd _))))
        (Term.substLevels_rename _ _ _)
        ((cb.castEq_substLevels ls' _ _ _ _ _).trans (congr (congr (congr (congrArg
          (CoindBranch.castEq _ _) (eB hd _)) (eB hd _)) (eo _ _ _ _)) (eo _ _ _ _)))
    · intro i j T' d p q ς ps₁ Ξ Θ B ψ A' D' j' A'' cb' qsR lsR psR asR g hi hA' hd hcb' hn hj'
        hA'' hR he hg
      obtain ⟨A₀, hA₀, rfl⟩ := Terms.get_substLevels ls' hA'
      obtain ⟨A₀', hA₀', rfl⟩ := Terms.get_substLevels ls' hA''
      obtain ⟨cb, hcb, rfl⟩ := hd.coindBranch_of_substLevels ls hl T'.name qs ps
        (as.boundVarying decl.varying) ls' (ectx3 T' A₀) hcb'
      obtain ⟨g₀, hg₀, rfl⟩ := DestructorBranches.get_substLevels ls' hg
      obtain ⟨lsR₀, asR₀, hR₀, rfl, rfl⟩ := Term.eq_inst_of_substLevels ((eB hd .zero).trans hR)
      have ih := hgr_ih i j T' d p q ς ps₁ Ξ Θ B ψ A₀ D' j' A₀' cb qsR lsR₀ psR asR₀ g₀ hi hA₀ hd
        hcb hn hj' hA₀' hR₀ ((hd.coindResult_rename_substLevels_iff ls hl T'.name qs ps
          (as.boundVarying decl.varying) ls' cb).1 he) hg₀ ls'
      exact cast ih rfl (Term.substLevels_rename _ _ _) (by
        erw [CoindBranch.relAt_substLevels, InstanceArgs.varying_substLevels, eo, eo])
    · intro i j T' d p q ς ps₁ Ξ Θ B ψ A' D' j' A'' cb' qsR lsR psR asR g hi hA' hd hcb' hn hj'
        hA'' hR hne hg
      obtain ⟨A₀, hA₀, rfl⟩ := Terms.get_substLevels ls' hA'
      obtain ⟨A₀', hA₀', rfl⟩ := Terms.get_substLevels ls' hA''
      obtain ⟨cb, hcb, rfl⟩ := hd.coindBranch_of_substLevels ls hl T'.name qs ps
        (as.boundVarying decl.varying) ls' (ectx3 T' A₀) hcb'
      obtain ⟨g₀, hg₀, rfl⟩ := DestructorBranches.get_substLevels ls' hg
      obtain ⟨lsR₀, asR₀, hR₀, rfl, rfl⟩ := Term.eq_inst_of_substLevels ((eB hd .zero).trans hR)
      have ih := hgrB_ih i j T' d p q ς ps₁ Ξ Θ B ψ A₀ D' j' A₀' cb qsR lsR₀ psR asR₀ g₀ hi hA₀
        hd hcb hn hj' hA₀' hR₀ (fun e => hne ((hd.coindResult_rename_substLevels_iff ls hl
          T'.name qs ps (as.boundVarying decl.varying) ls' cb).2 e)) hg₀ ls'
      exact cast ih (by
          erw [show ∀ (c : Context k _) (X : Term k _),
              (c.var X).substLevels ls' = (c.substLevels ls').var (X.substLevels ls') from
                fun _ _ => rfl, CoindBranch.resultEq_substLevels,
            Universe.substLevels_substLevels_getFin, eB hd, eB hd]
          rfl)
        (Term.substLevels_rename _ _ _) (by
          erw [CoindBranch.castRel_substLevels, Universe.substLevels_substLevels_getFin,
            InstanceArgs.varying_substLevels, eB hd, eB hd, eo, eo])
  case hasType_ctor =>
    intro sig k Γ ctx decl D T con qs ls ps as h hc hqp hl hadm has ts hts has_ih hts_ih k' ls'
    have has' := (has_ih ls').substLevels_getFin hl
    have hts' := hts_ih ls'
    rw [Constructor.fieldsAt_substLevels, ← Level.getFin_map_subst ls' ls hl] at hts'
    rw [Term.ctor_substLevels]
    exact .ctor h hc hqp _ hadm has' hts'
  case hasType_recursor =>
    intro sig k Γ ctx decl D T qs ls ps as r ς χ t Cs us κ h' C h hqp hl hadm has ht hh hC hCl hCs
      hCt hul hus Rs hRs hut hκ has_ih ht_ih hCt_ih hut_ih k' ls'
    have has' := (has_ih ls').substLevels_getFin hl
    have hB := InstanceArgs.boundVarying_substLevels ls' decl.varying as
    have hV := Context.substLevels_append_varyingTelescope ls' ctx decl hqp.inst hl as
    rw [Term.motiveAt_substLevels, ← InstanceArgs.varying_substLevels]
    refine .recursor (κ := κ.substLevels ls') (Rs := fun con => (Rs con).substLevels ls') h hqp _
      hadm has' (ht_ih ls') hh (Motives.get_substLevels_of ls' hC)
      ((Motives.length_substLevels ls' Cs).trans hCl) ?_ ?_
      ((Branches.length_substLevels ls' us).trans hul) ?_ ?_ ?_ hκ
    all_goals try rw [← hB]
    all_goals try rw [← hV]
    · intro j T' hj
      obtain ⟨C', hC'⟩ := hCs j T' hj
      exact ⟨_, Motives.get_substLevels_of ls' hC'⟩
    · intro j T' C' hj hC'
      obtain ⟨C₀, hC₀, rfl⟩ := Motives.get_substLevels ls' hC'
      exact hCt_ih j T' C₀ hj hC₀ ls'
    · intro i j T' con hi
      obtain ⟨u, hu⟩ := hus i j T' con hi
      exact ⟨_, Branches.get_substLevels_of ls' hu⟩
    · intro i j T' con hi
      refine (hRs i j T' con hi).imp fun _ h => ?_
      have h' := Constructor.ResultTypes.substLevels_ofMotives ls' h
      unfold TypeDeclaration.motivesLifting
      rw [← hB]
      rw [TypeDeclaration.varyingTelescope_substLevels, Motives.substLevels_rename,
        ← Level.getFin_map_subst ls' ls hl] at h'
      exact h'
    · intro i j T' con C' u hi hC' hu
      obtain ⟨C₀, hC₀, rfl⟩ := Motives.get_substLevels ls' hC'
      obtain ⟨u₀, hu₀, rfl⟩ := Branches.get_substLevels ls' hu
      have ih := hut_ih i j T' con C₀ u₀ hi hC₀ hu₀ ls'
      rw [Context.substLevels_append, Context.substLevels_append,
        Constructor.fieldsAt_substLevels, Term.substLevels_rename,
        Term.atCtor_substLevels ls' C₀,
        ← Level.getFin_map_subst ls' ls hl] at ih
      exact ih
  case hasType_obs =>
    intro sig k Γ ctx decl D T qs ls ps as t d p q ς ps' Ξ Θ B ψ bs h hqp hl hadm hd has ht hbs
      has_ih ht_ih hbs_ih k' ls'
    have has' := (has_ih ls').substLevels_getFin hl
    have ho {a : Scope.Entry} (x : Var Ξ a) :=
      hd.obsSubstOf_substLevels ls' D qs ls ps as t x
    have hbs' := hbs_ih ls'
    rw [Telescope.substLevels_subst_of ho, Telescope.substLevels_substLevels_getFin] at hbs'
    rw [Term.substLevels_instantiate, Term.substLevels_subst_of (Subst.liftN_substLevels_of _ ho),
      Term.substLevels_substLevels_getFin, Term.obs_substLevels]
    exact .obs h hqp _ hadm hd has' (ht_ih ls') hbs'
  case hasType_corec =>
    intro sig k Γ ctx decl D T qs ls ps as r Ss gs h' ps' S ss h hqp hl hadm hpre hlev has hh hS
      hss hSl hSs hSt hgl hgs hgt has_ih hss_ih hSt_ih hgt_ih k' ls'
    have has' := (has_ih ls').substLevels_getFin hl
    have hB := InstanceArgs.boundVarying_substLevels ls' decl.varying as
    have hV := Context.substLevels_append_varyingTelescope ls' ctx decl hqp.inst hl as
    have hss' := hss_ih ls'
    rw [Telescope.substLevels_subst₀_toSubst₀, ← InstanceArgs.varying_substLevels] at hss'
    rw [Term.corec_substLevels]
    refine .corec h hqp _ hadm hpre (fun hn => (hlev hn).substLevels_getFin ls') has' hh
      (States.get_substLevels_of ls' hS) hss' ((States.length_substLevels ls' Ss).trans hSl) ?_ ?_
      ((DestructorBranches.length_substLevels ls' gs).trans hgl) ?_ ?_
    all_goals try rw [← hB]
    all_goals try rw [← hV]
    · intro j T' hj
      obtain ⟨ps'', S', hS'⟩ := hSs j T' hj
      exact ⟨ps'', _, States.get_substLevels_of ls' hS'⟩
    · intro j T' ps'' S' hj hS'
      obtain ⟨S₀, hS₀, rfl⟩ := States.get_substLevels ls' hS'
      have ih := hSt_ih j T' ps'' S₀ hj hS₀ ls'
      rw [Telescope.packLevel_subst, ← States.sorts_substLevels] at ih
      exact ih
    · intro i j T' d ps'' S' hi hS' p q ς ps₁ Ξ Θ B ψ hd
      obtain ⟨S₀, hS₀, rfl⟩ := States.get_substLevels ls' hS'
      obtain ⟨g, hg⟩ := hgs i j T' d ps'' S₀ hi hS₀ p q ς ps₁ Ξ Θ B ψ hd
      exact ⟨_, DestructorBranches.get_substLevels_of ls' hg⟩
    · intro i j T' d ps'' S' p q ς ps₁ Ξ Θ B ψ g hi hS' hd hg
      obtain ⟨S₀, hS₀, rfl⟩ := States.get_substLevels ls' hS'
      obtain ⟨g₀, hg₀, rfl⟩ := DestructorBranches.get_substLevels ls' hg
      have ho {a : Scope.Entry} (x : Var Ξ a) :
          (hd.obsSubstOf T'.name qs ls ps
            ((as.boundVarying decl.varying).rename (Ren.weakenN ps''.length))
            (Term.corecAt r T'.name qs ls ps (as.boundVarying decl.varying)
              (Ss.rename (Ren.weakenN _)) (gs.rename (Ren.weakenN _)) ps'') x).substLevels ls' =
          hd.obsSubstOf T'.name qs (ls.map (Level.subst ls')) ps
            (((as.boundVarying decl.varying).substLevels ls').rename (Ren.weakenN ps''.length))
            (Term.corecAt r T'.name qs (ls.map (Level.subst ls')) ps
              ((as.boundVarying decl.varying).substLevels ls')
              ((Ss.substLevels ls').rename (Ren.weakenN _))
              ((gs.substLevels ls').rename (Ren.weakenN _)) ps'') x := by
        rw [hd.obsSubstOf_substLevels, Term.corecAt_substLevels, InstanceArgs.substLevels_rename,
          States.substLevels_rename, DestructorBranches.substLevels_rename]
      have ih := hgt_ih i j T' d ps'' S₀ p q ς ps₁ Ξ Θ B ψ g₀ hi hS₀ hd hg₀ ls'
      rw [Context.substLevels_append, Context.substLevels_append ls' _ S₀,
        Telescope.substLevels_subst_of ho, Telescope.substLevels_substLevels_getFin,
        Term.branchResult_substLevels, Universe.substLevels_substLevels_getFin,
        Term.substLevels_subst_of (Subst.liftN_substLevels_of _ ho),
        Term.substLevels_substLevels_getFin] at ih
      simp only [States.substLevels_rename] at ih
      exact ih
  case hasType_conv => exact fun ht h ht_ih h_ih => fun ls' => .conv (ht_ih ls') (h_ih ls')
  case eqTerm_refl => exact fun h h_ih => fun ls' => .refl (h_ih ls')
  case eqTerm_symm => exact fun h h_ih => fun ls' => .symm (h_ih ls')
  case eqTerm_trans => exact fun h₁ h₂ h₁_ih h₂_ih => fun ls' => .trans (h₁_ih ls') (h₂_ih ls')
  case eqTerm_conv => exact fun h hA h_ih hA_ih => fun ls' => .conv (h_ih ls') (hA_ih ls')
  case eqTerm_irr =>
    exact fun ht hu hA ht_ih hu_ih hA_ih => fun ls' =>
      .irr (ht_ih ls') (hu_ih ls') (hA_ih ls')
  case eqTerm_secondOrder =>
    refine fun hX hts hts_ih => fun ls' => ?_
    rw [Term.substLevels_instantiate]
    exact .secondOrder (hX.substLevels ls') (hts_ih ls')
  case eqTerm_delta =>
    intro sig k Γ ctx d qs ls ps hctx h hqp hl hctx_ih k' ls'
    rw [Signature.instanceType_substLevels, Signature.instanceType_substLevels,
      ← Level.getFin_map_subst ls' ls hl]
    exact .delta (hctx_ih ls') h hqp _
  case eqTerm_const =>
    intro sig k Γ ctx f j k' g m p A κ qs ls₁ ls₂ ps hctx h hqp hl₁ hl₂ hls hctx_ih _ ls'
    rw [Signature.instanceType_substLevels, ← Level.getFin_map_subst ls' ls₁ hl₁]
    exact .const (hctx_ih ls') h hqp _ _ (Level.getFin_map_subst_equal ls' hls)
  case eqTerm_univ =>
    exact fun hctx hl hctx_ih => fun ls' =>
      .univ (hctx_ih ls') (Level.subst_equal ls' hl)
  case eqTerm_prop =>
    exact fun hctx hl hctx_ih => fun ls' =>
      .prop (hctx_ih ls') (Level.subst_equal ls' hl)
  case eqTerm_inst =>
    refine fun h hqp hl₁ hl₂ hadm has hls has_ih => fun ls' => ?_
    have has' := (has_ih ls').substLevels_getFin hl₁
    rw [Term.substLevels, Term.substLevels, Term.substLevels,
      Universe.substLevels_substLevels_getFin]
    exact .inst h hqp _ _ hadm has' (Level.getFin_map_subst_equal ls' hls)
  case eqTerm_equality =>
    exact fun hA ht hu hl hA_ih ht_ih hu_ih => fun ls' =>
      .equality (hA_ih ls') (ht_ih ls') (hu_ih ls') (Level.subst_equal ls' hl)
  case eqTerm_transp =>
    intro sig k Γ ctx s l κ A A' t₁ t₁' t₂ t₂' t t' u u' C C' hA ht₁ ht₂ hC ht hu hA_ih ht₁_ih
      ht₂_ih hC_ih ht_ih hu_ih k' ls'
    have hu' := hu_ih ls'
    rw [Term.substLevels_subst₀_single] at hu'
    rw [Term.substLevels_subst₀_single]
    exact .transp (κ := κ.substLevels ls') (hA_ih ls') (ht₁_ih ls') (ht₂_ih ls')
      (hC_ih ls') (ht_ih ls') hu'
  case eqTerm_transpSame =>
    intro sig k Γ ctx s l κ A t₁ t₂ t u C hA ht₁ ht₂ hC ht hu hCC hA_ih ht₁_ih ht₂_ih hC_ih ht_ih
      hu_ih hCC_ih k' ls'
    have hu' := hu_ih ls'
    have hCC' := hCC_ih ls'
    rw [Term.substLevels_subst₀_single] at hu' hCC'
    rw [Term.substLevels_subst₀_single] at hCC' ⊢
    exact .transpSame (κ := κ.substLevels ls') (hA_ih ls') (ht₁_ih ls')
      (ht₂_ih ls') (hC_ih ls') (ht_ih ls') hu' hCC'
  case eqTerm_ctor =>
    intro sig k Γ ctx decl D T con qs ls₁ ls₂ ps as₁ as₂ h hc hqp hl₁ hl₂ hadm has hls ts us hts
      has_ih hts_ih k' ls'
    have has' := (has_ih ls').substLevels_getFin hl₁
    have hts' := hts_ih ls'
    rw [Constructor.fieldsAt_substLevels, ← Level.getFin_map_subst ls' ls₁ hl₁] at hts'
    rw [Term.ctor_substLevels, Term.ctor_substLevels]
    exact .ctor h hc hqp _ _ hadm has' (Level.getFin_map_subst_equal ls' hls) hts'
  case eqTerm_recursor =>
    intro sig k Γ ctx decl D T qs ls₁ ls₂ ps as₁ as₂ r ς χ t₁ t₂ Cs₁ Cs₂ us₁ us₂ κ h' C₁ h hqp hl₁
      hl₂ hadm has hls ht hh hC hCl₁ hCl₂ hCs₁ hCs₂ hCt hul₁ hul₂ hus₁ hus₂ hes Rs₁ Rs₂ hRs₁ hRs₂
      hut hκ has_ih ht_ih hCt_ih hut_ih k' ls'
    have has' := (has_ih ls').substLevels_getFin hl₁
    have hB₁ := InstanceArgs.boundVarying_substLevels ls' decl.varying as₁
    have hB₂ := InstanceArgs.boundVarying_substLevels ls' decl.varying as₂
    have hV := Context.substLevels_append_varyingTelescope ls' ctx decl hqp.inst hl₁ as₁
    rw [Term.motiveAt_substLevels, ← InstanceArgs.varying_substLevels]
    refine .recursor (κ := κ.substLevels ls') (Rs₁ := fun con => (Rs₁ con).substLevels ls')
      (Rs₂ := fun con => (Rs₂ con).substLevels ls') h hqp _ _ hadm has'
      (Level.getFin_map_subst_equal ls' hls) (ht_ih ls') hh
      (Motives.get_substLevels_of ls' hC) ((Motives.length_substLevels ls' Cs₁).trans hCl₁)
      ((Motives.length_substLevels ls' Cs₂).trans hCl₂) ?_ ?_ ?_
      ((Branches.length_substLevels ls' us₁).trans hul₁)
      ((Branches.length_substLevels ls' us₂).trans hul₂) ?_ ?_
      (by funext i; rw [Branches.grades_substLevels, Branches.grades_substLevels, hes]) ?_ ?_ ?_
      hκ
    all_goals try rw [← hB₁]
    all_goals try rw [← hB₂]
    all_goals try rw [← hV]
    · intro j T' hj
      obtain ⟨C', hC'⟩ := hCs₁ j T' hj
      exact ⟨_, Motives.get_substLevels_of ls' hC'⟩
    · intro j T' hj
      obtain ⟨C', hC'⟩ := hCs₂ j T' hj
      exact ⟨_, Motives.get_substLevels_of ls' hC'⟩
    · intro j T' C₁' C₂' hj h₁ h₂
      obtain ⟨C₁₀, hC₁₀, rfl⟩ := Motives.get_substLevels ls' h₁
      obtain ⟨C₂₀, hC₂₀, rfl⟩ := Motives.get_substLevels ls' h₂
      exact hCt_ih j T' C₁₀ C₂₀ hj hC₁₀ hC₂₀ ls'
    · intro i j T' con hi
      obtain ⟨u, hu⟩ := hus₁ i j T' con hi
      exact ⟨_, Branches.get_substLevels_of ls' hu⟩
    · intro i j T' con hi
      obtain ⟨u, hu⟩ := hus₂ i j T' con hi
      exact ⟨_, Branches.get_substLevels_of ls' hu⟩
    · intro i j T' con hi
      refine (hRs₁ i j T' con hi).imp fun _ h => ?_
      have h' := Constructor.ResultTypes.substLevels_ofMotives ls' h
      unfold TypeDeclaration.motivesLifting
      rw [← hB₁]
      rw [TypeDeclaration.varyingTelescope_substLevels, Motives.substLevels_rename,
        ← Level.getFin_map_subst ls' ls₁ hl₁] at h'
      exact h'
    · intro i j T' con hi
      refine (hRs₂ i j T' con hi).imp fun _ h => ?_
      have h' := Constructor.ResultTypes.substLevels_ofMotives ls' h
      unfold TypeDeclaration.motivesLifting
      rw [← hB₂]
      rw [TypeDeclaration.varyingTelescope_substLevels, Motives.substLevels_rename,
        ← Level.getFin_map_subst ls' ls₂ hl₂] at h'
      exact h'
    · intro i j T' con C' u₁ u₂ hi hC' hu₁ hu₂
      obtain ⟨C₀, hC₀, rfl⟩ := Motives.get_substLevels ls' hC'
      obtain ⟨u₁₀, hu₁₀, rfl⟩ := Branches.get_substLevels ls' hu₁
      obtain ⟨u₂₀, hu₂₀, rfl⟩ := Branches.get_substLevels ls' hu₂
      have ih := hut_ih i j T' con C₀ u₁₀ u₂₀ hi hC₀ hu₁₀ hu₂₀ ls'
      rw [Context.substLevels_append, Context.substLevels_append,
        Constructor.fieldsAt_substLevels, Term.substLevels_rename,
        Term.atCtor_substLevels ls' C₀, ← Level.getFin_map_subst ls' ls₁ hl₁] at ih
      exact ih
  case eqTerm_obs =>
    intro sig k Γ ctx decl D T qs ls₁ ls₂ ps as₁ as₂ t₁ t₂ d p q ς ps' Ξ Θ B ψ bs₁ bs₂ h hqp hl₁ hl₂
      hadm hd has hls ht hbs has_ih ht_ih hbs_ih k' ls'
    have has' := (has_ih ls').substLevels_getFin hl₁
    have ho {a : Scope.Entry} (x : Var Ξ a) :=
      hd.obsSubstOf_substLevels ls' D qs ls₁ ps as₁ t₁ x
    have hbs' := hbs_ih ls'
    rw [Telescope.substLevels_subst_of ho, Telescope.substLevels_substLevels_getFin] at hbs'
    rw [Term.substLevels_instantiate, Term.substLevels_subst_of (Subst.liftN_substLevels_of _ ho),
      Term.substLevels_substLevels_getFin, Term.obs_substLevels, Term.obs_substLevels]
    exact .obs h hqp _ _ hadm hd has' (Level.getFin_map_subst_equal ls' hls) (ht_ih ls')
      hbs'
  case eqTerm_corec =>
    intro sig k Γ ctx decl D T qs ls₁ ls₂ ps as₁ as₂ r Ss₁ Ss₂ gs₁ gs₂ h' ps' S₁ S₂ ss₁ ss₂ h hqp
      hl₁ hl₂ hadm hpre hlev has hls hh hS₁ hS₂ hss hSl₁ hSl₂ hSs hSk hSt hSe hgl₁ hgl₂ hgs hgt
      has_ih hss_ih hSt_ih hSe_ih hgt_ih k' ls'
    have has' := (has_ih ls').substLevels_getFin hl₁
    have hB := InstanceArgs.boundVarying_substLevels ls' decl.varying as₁
    have hV := Context.substLevels_append_varyingTelescope ls' ctx decl hqp.inst hl₁ as₁
    have hss' := hss_ih ls'
    rw [Telescope.substLevels_subst₀_toSubst₀, ← InstanceArgs.varying_substLevels] at hss'
    rw [Term.corec_substLevels, Term.corec_substLevels]
    refine .corec h hqp _ _ hadm hpre (fun hn => (hlev hn).substLevels_getFin ls') has'
      (Level.getFin_map_subst_equal ls' hls) hh
      (States.get_substLevels_of ls' hS₁) (States.get_substLevels_of ls' hS₂) hss'
      ((States.length_substLevels ls' Ss₁).trans hSl₁)
      ((States.length_substLevels ls' Ss₂).trans hSl₂) ?_
      (fun j => by rw [States.sorts_substLevels, States.sorts_substLevels, hSk j]) ?_ ?_
      ((DestructorBranches.length_substLevels ls' gs₁).trans hgl₁)
      ((DestructorBranches.length_substLevels ls' gs₂).trans hgl₂) ?_ ?_
    all_goals try rw [← hB]
    all_goals try rw [← hV]
    · intro j T' hj
      obtain ⟨ps'', S₁', S₂', h₁, h₂⟩ := hSs j T' hj
      exact ⟨ps'', _, _, States.get_substLevels_of ls' h₁, States.get_substLevels_of ls' h₂⟩
    · intro j T' ps'' S₁' hj h₁
      obtain ⟨S₁₀, hS₁₀, rfl⟩ := States.get_substLevels ls' h₁
      have ih := hSt_ih j T' ps'' S₁₀ hj hS₁₀ ls'
      rw [Telescope.packLevel_subst, ← States.sorts_substLevels] at ih
      exact ih
    · intro j T' ps'' S₁' S₂' hj h₁ h₂
      obtain ⟨S₁₀, hS₁₀, rfl⟩ := States.get_substLevels ls' h₁
      obtain ⟨S₂₀, hS₂₀, rfl⟩ := States.get_substLevels ls' h₂
      have ih : EqTelescope sig _ _ _
          ⟨.type, (Telescope.packLevel (Ss₁.sorts j) .zero).subst ls'⟩ :=
        hSe_ih j T' ps'' S₁₀ S₂₀ hj hS₁₀ hS₂₀ ls'
      rw [Telescope.packLevel_subst, ← States.sorts_substLevels] at ih
      exact ih
    · intro i j T' d ps'' S' hi hS' p q ς ps₁ Ξ Θ B ψ hd
      obtain ⟨S₀, hS₀, rfl⟩ := States.get_substLevels ls' hS'
      obtain ⟨g₁, g₂, hg₁, hg₂⟩ := hgs i j T' d ps'' S₀ hi hS₀ p q ς ps₁ Ξ Θ B ψ hd
      exact ⟨_, _, DestructorBranches.get_substLevels_of ls' hg₁,
        DestructorBranches.get_substLevels_of ls' hg₂⟩
    · intro i j T' d ps'' S' p q ς ps₁ Ξ Θ B ψ g₁ g₂ hi hS' hd hg₁ hg₂
      obtain ⟨S₀, hS₀, rfl⟩ := States.get_substLevels ls' hS'
      obtain ⟨g₁₀, hg₁₀, rfl⟩ := DestructorBranches.get_substLevels ls' hg₁
      obtain ⟨g₂₀, hg₂₀, rfl⟩ := DestructorBranches.get_substLevels ls' hg₂
      have ho {a : Scope.Entry} (x : Var Ξ a) :
          (hd.obsSubstOf T'.name qs ls₁ ps
            ((as₁.boundVarying decl.varying).rename (Ren.weakenN ps''.length))
            (Term.corecAt r T'.name qs ls₁ ps (as₁.boundVarying decl.varying)
              (Ss₁.rename (Ren.weakenN _)) (gs₁.rename (Ren.weakenN _)) ps'') x).substLevels ls' =
          hd.obsSubstOf T'.name qs (ls₁.map (Level.subst ls')) ps
            (((as₁.boundVarying decl.varying).substLevels ls').rename (Ren.weakenN ps''.length))
            (Term.corecAt r T'.name qs (ls₁.map (Level.subst ls')) ps
              ((as₁.boundVarying decl.varying).substLevels ls')
              ((Ss₁.substLevels ls').rename (Ren.weakenN _))
              ((gs₁.substLevels ls').rename (Ren.weakenN _)) ps'') x := by
        rw [hd.obsSubstOf_substLevels, Term.corecAt_substLevels, InstanceArgs.substLevels_rename,
          States.substLevels_rename, DestructorBranches.substLevels_rename]
      have ih := hgt_ih i j T' d ps'' S₀ p q ς ps₁ Ξ Θ B ψ g₁₀ g₂₀ hi hS₀ hd hg₁₀ hg₂₀ ls'
      rw [Context.substLevels_append, Context.substLevels_append ls' _ S₀,
        Telescope.substLevels_subst_of ho, Telescope.substLevels_substLevels_getFin,
        Term.branchResult_substLevels, Universe.substLevels_substLevels_getFin,
        Term.substLevels_subst_of (Subst.liftN_substLevels_of _ ho),
        Term.substLevels_substLevels_getFin] at ih
      simp only [States.substLevels_rename] at ih
      exact ih
  case eqTerm_iota =>
    intro sig k Γ ctx decl D T con qs ls ps as r ς χ Cs us κ i j C h hc hqp hl hadm u has ts hts
      hi hC hu rs hrs hCl hCs hCt hul hus Rs hRs hut hκ has_ih hts_ih hCt_ih hut_ih k' ls'
    have has' := (has_ih ls').substLevels_getFin hl
    have hts' := hts_ih ls'
    have hB := InstanceArgs.boundVarying_substLevels ls' decl.varying as
    have hV := Context.substLevels_append_varyingTelescope ls' ctx decl hqp.inst hl as
    have hrs' := hrs.substLevels_recursorAt ls'
    rw [TypeDeclaration.varyingTelescope_substLevels, ← Level.getFin_map_subst ls' ls hl] at hrs'
    rw [Constructor.fieldsAt_substLevels, ← Level.getFin_map_subst ls' ls hl] at hts'
    rw [Term.motiveAt_substLevels, Term.substLevels_instantiate, Term.substLevels_instantiate,
      Term.substLevels_instantiate, Args.substLevels_rename, Args.substLevels_rename,
      Args.substLevels_rename, ← InstanceArgs.varying_substLevels]
    show EqTerm sig _ (.recursor _ _ _ _ _ _ _ _ (Term.substLevels ls' (.ctor _ _ _ _ _ _ _)) _ _ _)
      _ _
    rw [Term.ctor_substLevels]
    refine .iota (κ := κ.substLevels ls') (Rs := fun con => (Rs con).substLevels ls') h hc hqp _
      hadm has' hts' hi (Motives.get_substLevels_of ls' hC)
      (Branches.get_substLevels_of ls' hu) hrs'
      ((Motives.length_substLevels ls' Cs).trans hCl) ?_ ?_
      ((Branches.length_substLevels ls' us).trans hul) ?_ ?_ ?_ hκ
    all_goals try rw [← hB]
    all_goals try rw [← hV]
    · intro j T' hj
      obtain ⟨C', hC'⟩ := hCs j T' hj
      exact ⟨_, Motives.get_substLevels_of ls' hC'⟩
    · intro j T' C' hj hC'
      obtain ⟨C₀, hC₀, rfl⟩ := Motives.get_substLevels ls' hC'
      exact hCt_ih j T' C₀ hj hC₀ ls'
    · intro i j T' con hi
      obtain ⟨u, hu⟩ := hus i j T' con hi
      exact ⟨_, Branches.get_substLevels_of ls' hu⟩
    · intro i j T' con hi
      refine (hRs i j T' con hi).imp fun _ h => ?_
      have h' := Constructor.ResultTypes.substLevels_ofMotives ls' h
      unfold TypeDeclaration.motivesLifting
      rw [← hB]
      rw [TypeDeclaration.varyingTelescope_substLevels, Motives.substLevels_rename,
        ← Level.getFin_map_subst ls' ls hl] at h'
      exact h'
    · intro i j T' con C' u hi hC' hu
      obtain ⟨C₀, hC₀, rfl⟩ := Motives.get_substLevels ls' hC'
      obtain ⟨u₀, hu₀, rfl⟩ := Branches.get_substLevels ls' hu
      have ih := hut_ih i j T' con C₀ u₀ hi hC₀ hu₀ ls'
      rw [Context.substLevels_append, Context.substLevels_append,
        Constructor.fieldsAt_substLevels, Term.substLevels_rename,
        Term.atCtor_substLevels ls' C₀, ← Level.getFin_map_subst ls' ls hl] at ih
      exact ih
  case eqTerm_etaCtor =>
    intro sig k Γ ctx decl D T con qs ls ps as r ς χ t Cs us κ i j C e h hc hqp hl hadm hr has ht
      he hi hC hu hCl hCs hCt hul hus Rs hRs hut hκ has_ih ht_ih he_ih hCt_ih hut_ih k' ls'
    have has' := (has_ih ls').substLevels_getFin hl
    have hB := InstanceArgs.boundVarying_substLevels ls' decl.varying as
    have hV := Context.substLevels_append_varyingTelescope ls' ctx decl hqp.inst hl as
    have hu' := Branches.get_substLevels_of ls' hu
    erw [show Term.substLevels ls'
          (e.atCtor T.name qs ls ps (as.boundVarying decl.varying) con.name
            (con.params hqp.inst) : Term k (((Γ.extend decl.varyingParams.length).extend
              (con.params hqp.inst).length).extend 0)) =
        (e.substLevels ls').atCtor T.name qs (ls.map (Level.subst ls')) ps
          ((as.boundVarying decl.varying).substLevels ls') con.name (con.params hqp.inst) from
      Term.atCtor_substLevels ls' e _ _ _ _ _ _ _] at hu'
    rw [Term.motiveAt_substLevels, Term.motiveAt_substLevels, ← InstanceArgs.varying_substLevels]
    refine .etaCtor (κ := κ.substLevels ls') (Rs := fun con => (Rs con).substLevels ls') h hc hqp
      _ hadm hr has' (ht_ih ls') ?_ hi (Motives.get_substLevels_of ls' hC)
      ?_ ((Motives.length_substLevels ls' Cs).trans hCl) ?_ ?_
      ((Branches.length_substLevels ls' us).trans hul) ?_ ?_ ?_ hκ
    all_goals try rw [← hB]
    all_goals try rw [← hV]
    · exact he_ih ls'
    · exact hu'
    · intro j T' hj
      obtain ⟨C', hC'⟩ := hCs j T' hj
      exact ⟨_, Motives.get_substLevels_of ls' hC'⟩
    · intro j T' C' hj hC'
      obtain ⟨C₀, hC₀, rfl⟩ := Motives.get_substLevels ls' hC'
      exact hCt_ih j T' C₀ hj hC₀ ls'
    · intro i j T' con hi
      obtain ⟨u, hu⟩ := hus i j T' con hi
      exact ⟨_, Branches.get_substLevels_of ls' hu⟩
    · intro i j T' con hi
      refine (hRs i j T' con hi).imp fun _ h => ?_
      have h' := Constructor.ResultTypes.substLevels_ofMotives ls' h
      unfold TypeDeclaration.motivesLifting
      rw [← hB]
      rw [TypeDeclaration.varyingTelescope_substLevels, Motives.substLevels_rename,
        ← Level.getFin_map_subst ls' ls hl] at h'
      exact h'
    · intro i j T' con C' u hi hC' hu
      obtain ⟨C₀, hC₀, rfl⟩ := Motives.get_substLevels ls' hC'
      obtain ⟨u₀, hu₀, rfl⟩ := Branches.get_substLevels ls' hu
      have ih := hut_ih i j T' con C₀ u₀ hi hC₀ hu₀ ls'
      rw [Context.substLevels_append, Context.substLevels_append,
        Constructor.fieldsAt_substLevels, Term.substLevels_rename,
        Term.atCtor_substLevels ls' C₀, ← Level.getFin_map_subst ls' ls hl] at ih
      exact ih
  case eqTerm_beta =>
    intro sig k Γ ctx decl D T qs ls ps as r Ss gs h' i ps' S ss d p q ς ps₀ Ξ₀ Θ₀ B₀ ψ₀ g bs w h
      hqp hl hadm hpre hlev has hh hS hss hi hd hg hbs hSl hSs hSt hgl hgs hgt hres has_ih hss_ih
      hbs_ih hSt_ih hgt_ih k' ls'
    have has' := (has_ih ls').substLevels_getFin hl
    have ho₀ {a : Scope.Entry} (x : Var Ξ₀ a) :=
      hd.obsSubstOf_substLevels ls' D qs ls ps as
        (.corec r D qs ls ps as ss.terms Ss gs) x
    have hbs' := hbs_ih ls'
    rw [Telescope.substLevels_subst_of ho₀, Telescope.substLevels_substLevels_getFin,
      Term.corec_substLevels] at hbs'
    have hB := InstanceArgs.boundVarying_substLevels ls' decl.varying as
    have hV := Context.substLevels_append_varyingTelescope ls' ctx decl hqp.inst hl as
    have hss' := hss_ih ls'
    rw [Telescope.substLevels_subst₀_toSubst₀, ← InstanceArgs.varying_substLevels] at hss'
    have hr := hres.substLevels ls'
    repeat rw [Term.substLevels_instantiate] at hr
    repeat rw [Args.substLevels_rename] at hr
    rw [← InstanceArgs.varying_substLevels,
      Term.substLevels_subst_of (Subst.liftN_substLevels_of _ ho₀),
      Term.substLevels_substLevels_getFin, Universe.substLevels_substLevels_getFin,
      Term.corec_substLevels] at hr
    rw [Term.obs_substLevels, Term.substLevels_instantiate,
      Term.substLevels_subst_of (Subst.liftN_substLevels_of _ ho₀),
      Term.substLevels_substLevels_getFin, Term.corec_substLevels]
    refine .beta h hqp _ hadm hpre (fun hn => (hlev hn).substLevels_getFin ls') has' hh
      (States.get_substLevels_of ls' hS) hss' hi hd (DestructorBranches.get_substLevels_of ls' hg)
      hbs' ((States.length_substLevels ls' Ss).trans hSl) ?_ ?_
      ((DestructorBranches.length_substLevels ls' gs).trans hgl) ?_ ?_ hr
    all_goals try rw [← hB]
    all_goals try rw [← hV]
    · intro j T' hj
      obtain ⟨ps'', S', hS'⟩ := hSs j T' hj
      exact ⟨ps'', _, States.get_substLevels_of ls' hS'⟩
    · intro j T' ps'' S' hj hS'
      obtain ⟨S₀, hS₀, rfl⟩ := States.get_substLevels ls' hS'
      have ih := hSt_ih j T' ps'' S₀ hj hS₀ ls'
      rw [Telescope.packLevel_subst, ← States.sorts_substLevels] at ih
      exact ih
    · intro i j T' d ps'' S' hi hS' p q ς ps₁ Ξ Θ B ψ hd
      obtain ⟨S₀, hS₀, rfl⟩ := States.get_substLevels ls' hS'
      obtain ⟨g, hg⟩ := hgs i j T' d ps'' S₀ hi hS₀ p q ς ps₁ Ξ Θ B ψ hd
      exact ⟨_, DestructorBranches.get_substLevels_of ls' hg⟩
    · intro i j T' d ps'' S' p q ς ps₁ Ξ Θ B ψ g hi hS' hd hg
      obtain ⟨S₀, hS₀, rfl⟩ := States.get_substLevels ls' hS'
      obtain ⟨g₀, hg₀, rfl⟩ := DestructorBranches.get_substLevels ls' hg
      have ho {a : Scope.Entry} (x : Var Ξ a) :
          (hd.obsSubstOf T'.name qs ls ps
            ((as.boundVarying decl.varying).rename (Ren.weakenN ps''.length))
            (Term.corecAt r T'.name qs ls ps (as.boundVarying decl.varying)
              (Ss.rename (Ren.weakenN _)) (gs.rename (Ren.weakenN _)) ps'') x).substLevels ls' =
          hd.obsSubstOf T'.name qs (ls.map (Level.subst ls')) ps
            (((as.boundVarying decl.varying).substLevels ls').rename (Ren.weakenN ps''.length))
            (Term.corecAt r T'.name qs (ls.map (Level.subst ls')) ps
              ((as.boundVarying decl.varying).substLevels ls')
              ((Ss.substLevels ls').rename (Ren.weakenN _))
              ((gs.substLevels ls').rename (Ren.weakenN _)) ps'') x := by
        rw [hd.obsSubstOf_substLevels, Term.corecAt_substLevels, InstanceArgs.substLevels_rename,
          States.substLevels_rename, DestructorBranches.substLevels_rename]
      have ih := hgt_ih i j T' d ps'' S₀ p q ς ps₁ Ξ Θ B ψ g₀ hi hS₀ hd hg₀ ls'
      rw [Context.substLevels_append, Context.substLevels_append ls' _ S₀,
        Telescope.substLevels_subst_of ho, Telescope.substLevels_substLevels_getFin,
        Term.branchResult_substLevels, Universe.substLevels_substLevels_getFin,
        Term.substLevels_subst_of (Subst.liftN_substLevels_of _ ho),
        Term.substLevels_substLevels_getFin] at ih
      simp only [States.substLevels_rename] at ih
      exact ih
  case eqTerm_etaObs =>
    intro sig k Γ ctx decl D T qs ls ps as t u h hqp hl hadm hr has ht hu hobs has_ih ht_ih hu_ih
      hobs_ih k' ls'
    have has' := (has_ih ls').substLevels_getFin hl
    rw [Term.substLevels]
    refine .etaObs h hqp _ hadm hr has' (ht_ih ls') (hu_ih ls') ?_
    intro d p q ς ps' Ξ Θ B ψ hd
    have ho {a : Scope.Entry} (x : Var Ξ a) :=
      hd.obsSubstOf_substLevels ls' D qs ls ps as t x
    have ih := hobs_ih d p q ς ps' Ξ Θ B ψ hd ls'
    rw [Context.substLevels_append, Telescope.substLevels_subst_of ho,
      Telescope.substLevels_substLevels_getFin, Term.observation_substLevels ls' D qs ls ps as t,
      Term.observation_substLevels ls' D qs ls ps as u,
      Term.substLevels_subst_of (Subst.liftN_substLevels_of _ ho),
      Term.substLevels_substLevels_getFin] at ih
    exact ih
  case hasArgs_nil => exact fun hctx hctx_ih => fun ls' => .nil (hctx_ih ls')
  case hasArgs_cons =>
    intro sig k Γ ps ctx q p t A ts Θ ht hts ht_ih hts_ih k' ls'
    refine .cons (ht_ih ls') ?_
    have ih := hts_ih ls'
    rw [Telescope.substLevels_subst₀_single] at ih
    exact ih
  case eqArgs_nil => exact fun hctx hctx_ih => fun ls' => .nil (hctx_ih ls')
  case eqArgs_cons =>
    intro sig k Γ ps ctx q p t u A ts us Θ ht hts ht_ih hts_ih k' ls'
    refine .cons (ht_ih ls') ?_
    have ih := hts_ih ls'
    rw [Telescope.substLevels_subst₀_single] at ih
    exact ih
  case hasInstanceArgs_nil => exact fun hctx hctx_ih => fun ls' => .nil (hctx_ih ls')
  case hasInstanceArgs_var =>
    intro sig k Γ Δ ctx as params a A has ha has_ih ha_ih k' ls'
    refine .var (has_ih ls') ?_
    have ih := ha_ih ls'
    rw [Term.substLevels_subst_of (fun x => InstanceArgs.toSubst_substLevels ls' as x)] at ih
    exact ih
  case hasInstanceArgs_secondOrder =>
    intro sig k Γ Δ ps ψ ctx as params Θ A B has hB has_ih hB_ih k' ls'
    refine .secondOrder (has_ih ls') ?_
    have ih := hB_ih ls'
    rw [Context.substLevels_append,
      Telescope.substLevels_subst_of (fun x => InstanceArgs.toSubst_substLevels ls' as x),
      Term.substLevels_subst_of (Subst.liftN_substLevels_of _
        (fun x => InstanceArgs.toSubst_substLevels ls' as x))] at ih
    exact ih
  case eqInstanceArgs_nil => exact fun hctx hctx_ih => fun ls' => .nil (hctx_ih ls')
  case eqInstanceArgs_var =>
    intro sig k Γ Δ ctx as₁ as₂ params a₁ a₂ A has ha has_ih ha_ih k' ls'
    refine .var (has_ih ls') ?_
    have ih := ha_ih ls'
    rw [Term.substLevels_subst_of (fun x => InstanceArgs.toSubst_substLevels ls' as₁ x)] at ih
    exact ih
  case eqInstanceArgs_secondOrder =>
    intro sig k Γ Δ ps ψ ctx as₁ as₂ params Θ A B₁ B₂ has hB has_ih hB_ih k' ls'
    refine .secondOrder (has_ih ls') ?_
    have ih := hB_ih ls'
    rw [Context.substLevels_append,
      Telescope.substLevels_subst_of (fun x => InstanceArgs.toSubst_substLevels ls' as₁ x),
      Term.substLevels_subst_of (Subst.liftN_substLevels_of _
        (fun x => InstanceArgs.toSubst_substLevels ls' as₁ x))] at ih
    exact ih
  case wfTelescope_nil => exact fun hctx hctx_ih => fun ls' => .nil (hctx_ih ls')
  case wfTelescope_cons =>
    exact fun hA hκ hΘ hp hA_ih hΘ_ih => fun ls' =>
      .cons (hA_ih ls') (Universe.substLevels_bounded ls' hκ) (hΘ_ih ls') hp
  case wfTelescopeSorts_nil => exact fun hctx hctx_ih => fun ls' => .nil (hctx_ih ls')
  case wfTelescopeSorts_cons =>
    exact fun hA hl hΘ hp hA_ih hΘ_ih => fun ls' =>
      .cons (hA_ih ls') (Level.subst_le ls' hl) (hΘ_ih ls') hp
  case eqTelescope_nil => exact fun hctx hctx_ih => fun ls' => .nil (hctx_ih ls')
  case eqTelescope_cons =>
    exact fun hA hκ hΘ hp hA_ih hΘ_ih => fun ls' =>
      .cons (hA_ih ls') (Universe.substLevels_bounded ls' hκ) (hΘ_ih ls') hp
  all_goals intros; trivial
end Sic.Core
