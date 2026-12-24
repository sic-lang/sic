module

public import Sic.Core.Lifting.Neutral
public import Sic.Core.Typing.Lifting.Types
import Sic.Core.Lifting.Functionality
import Sic.Core.Lifting.Nesting
import Sic.Core.Lifting.Observations
import Sic.Core.Lifting.Strengthening
import Sic.Core.Substitution.Nesting
import Sic.Core.Typing.Identity
import Sic.Core.Typing.Levels
import Sic.Core.Typing.Lifting.Context
import Sic.Core.Typing.Lifting.Observations
import Sic.Core.Typing.Lifting.Recursive
import Sic.Core.Typing.Prelude
import Sic.Core.Typing.Presuppositions
import Sic.Core.Typing.Signature

/-!
# Typing of the Destructors Lifted

This module proves that the destructors of the lifting of a codata type of annex 13 of RFC 36 are
destructors of the sort of the lifting, in the context of a typed lifting, when the type that they
lift is a codata type of a well-formed signature whose destructors are plain or recursive to this
type, and the level of its sort is below the level of the sort of the lifting.

The destructors lifted are those of the type at the observations of a term `t` of an instance of it
at variables, which the lifting takes as its parameter `y`: the arguments of a destructor, at these
observations, are a telescope of the context of `t`, and so are they, renamed and used more, in the
context of the lifting.
Its result, at these observations, is a type of which the observation of `t` by the destructor is a
term, so that its lifting at this observation is a type.
The result of a recursive destructor, the type at arguments that vary, is lifted to the lifting
itself at these arguments and at the observation, which a recursive destructor of the lifting has:
these arguments renamed, followed by the observation, are arguments of the parameters that vary of
the lifting.
The destructors after a recursive one do not depend on it, as in the type, so that their lifting,
in the context extended by it, is renamed from their lifting in the context without it.

The proof is by structural recursion on the destructors that are lifted, as the relation of their
lifting is: each destructor lifted extends the context of the lifting by a second-order variable,
which no variable lifted is.
The destructors are the last ones of the type, as `link` states, as for their typing at the
observations of a term.

ADE have no declared types, and no liftings.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {sig : Signature} {k : Nat}

/-! ## Telescopes in a Sort

A telescope in a sort is a telescope in each sort that bounds it. -/

theorem WfTelescope.mono {Γ : Scope} {κ κ' : Universe k} (hκ : κ ≼ κ') :
    {ps : List Parameter} → {ctx : Context k Γ} → {Θ : Telescope k Γ ps} →
      WfTelescope sig ctx Θ κ → WfTelescope sig ctx Θ κ'
  | _, _, _, .nil hctx => .nil hctx
  | _, _, _, .cons hA hκ₁ hΘ hp =>
    .cons hA (Universe.preorder.trans hκ₁ hκ) (WfTelescope.mono (Γ := .var :: Γ) hκ hΘ) hp

/-! ## Telescopes Used More

A telescope whose entries are used more stays a telescope of its sort, and extends a context with
the same types. -/

theorem WfTelescope.scale {Γ : Scope} {κ : Universe k} (r : Grade) :
    {ps : List Parameter} → {ctx : Context k Γ} → {Θ : Telescope k Γ ps} →
      WfTelescope sig ctx Θ κ → WfTelescope sig ctx (Θ.scale r) κ
  | _, _, _, .nil hctx => .nil hctx
  | _, _, _, .cons hA hκ₁ hΘ hp =>
    .cons hA hκ₁ (WfTelescope.scale (Γ := .var :: Γ) r hΘ)
      (fun h => Mode.mul_mode_ne_oneOne r _ (hp h))

theorem Term.cast_extend_succ {Γ : Scope} {n m : Nat} (h' : n = m) (h : n + 1 = m + 1)
    (B : Term k (Γ.extend (n + 1))) :
    (h ▸ B : Term k (Γ.extend (m + 1))) = (h' ▸ B : Term k (Scope.extend (.var :: Γ) m)) := by
  subst h'
  rfl

theorem HasType.append_scale {Γ : Scope} (r : Grade) {κ : Universe k} :
    {ps : List Parameter} → {ctx : Context k Γ} → {Θ : Telescope k Γ ps} →
      {B : Term k (Γ.extend ps.length)} →
      (h : ps.length = (ps.map (Parameter.scale r)).length) →
      HasType sig (ctx.append Θ) B (.sort κ) →
        HasType sig (ctx.append (Θ.scale r)) (h ▸ B) (.sort κ)
  | [], _, .nil, _, _, hB => hB
  | _ :: ps, _, .cons _ _ _ _, B, h, hB => by
    have h' : ps.length = (ps.map (Parameter.scale r)).length := (List.length_map _).symm
    rw [Term.cast_extend_succ h' h B]
    exact HasType.append_scale (Γ := .var :: Γ) r h' hB

/-! ## Observation of a Term

The observation of a term by a destructor, as an abstraction over the variables of its telescope, is
a term of its result. -/

variable {decl : TypeDeclaration} {D : Name}
  {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
  {ls : List (Level k)} {ps : List Grade} {hI : decl.AsMany qs ls ps}

theorem HasType.observation (hT : sig.HasCodataType D decl T)
    (hadm : decl.constraint hI.inst) {Γ : Scope} {ctx : Context k Γ}
    {as : InstanceArgs k Γ decl.scope} {t : Term k Γ}
    (has : HasInstanceArgs sig ctx as hI.params)
    (ht : HasType sig ctx t (.inst D qs ls ps as)) {d : Name} {p q ς : Grade}
    {ps' : List Parameter} {Ξ : Scope} {Θ : Telescope decl.levels Ξ ps'}
    {B : Term decl.levels (Ξ.extend ps'.length)} {ψ : ResultOwnership Grade ps'.length}
    (hd : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ)
    (hΘ : WfCtx sig (ctx.append ((Θ.substLevels hI.levelSubst).subst
      (hd.obsSubstOf D qs ls ps as t)))) :
    HasType sig
      (ctx.append ((Θ.substLevels hI.levelSubst).subst
        (hd.obsSubstOf D qs ls ps as t)))
      (t.observation D qs ls ps as d ps')
      ((B.substLevels hI.levelSubst).subst
        (Subst.liftN _ (hd.obsSubstOf D qs ls ps as t))) := by
  have hw := TypedRen.weakenN hΘ
  have hbs := HasArgs.bound hΘ
  rw [Telescope.rename_subst_of
    (fun x => hd.obsSubstOf_rename (Ren.weakenN ps'.length) D qs ls ps as t x)] at hbs
  have h := HasType.obs hT hI hadm hd (stableUnderRenaming.hasInstanceArgs has hw)
    (stableUnderRenaming.hasType ht hw) hbs
  rw [← Term.rename_subst_of (Subst.liftN_rename_after_of ps'.length
      (fun x => hd.obsSubstOf_rename (Ren.weakenN ps'.length) D qs ls ps as t x)),
    Term.instantiate_bound_rename] at h
  exact h

/-! ## Sort and Names of a Lifting

The level of the sort of a lifting is that of the type lifted joined to the levels of the motives,
so that it bounds every level below that of the type. -/

theorem Level.le_joins {l' : Level k} :
    (ls : List (Level k)) → (l : Level k) → l' ≤ l → l' ≤ l.joins ls
  | [], _, h => h
  | l₁ :: ls, l, h =>
    Level.le_joins ls (.max l l₁) fun ρ => Nat.le_trans (h ρ) (Nat.le_max_left _ _)

/-! ## Typing of the Destructors Lifted

The destructors lifted are destructors of the sort of the lifting, whose grades have no use at run
time when the motives are propositions. -/

theorem Lifting.resultGrade_prop_mode (p : Grade) :
    (Lifting.resultGrade .prop p).mode ≠ .oneOne :=
  Mode.mul_zeroOne_grade_mode_ne_oneOne p.mode

/-- The destructors are the last ones of the type `T`, at the observations of the term by those
before them, as `link` states. -/
theorem Destructors.Lifts.wfDestructors {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {S : List Nat}
    {ns₀ : List Name}
    {body : decl.LiftingBody S ns₀}
    {I : Instance (decl.sorts + 1) (decl.liftingGrades S)}
    {hI : decl.AsMany (List.ofFn I.lifted.sorts) (List.ofFn (Level.lifted (k := decl.levels)
      S.length)) (List.ofFn I.lifted.grades)}
    (hT : sig.HasCodataType D decl T) (hadm : decl.constraint hI.inst)
    (hL : WfCtx sig (decl.liftingParams D S I))
    {ctx₀ : Context (decl.levels + S.length) (decl.uniformScope.extend (decl.varying + 1))}
    {α : Ren (decl.uniformScope.extend (decl.varying + 1)) decl.scope}
    (hα : TypedRen sig ctx₀ α hI.params)
    {t : Term (decl.levels + S.length) (decl.uniformScope.extend (decl.varying + 1))}
    (ht : HasType sig ctx₀ t (.inst D (List.ofFn I.lifted.sorts) (List.ofFn (Level.lifted S.length))
      (List.ofFn I.lifted.grades) ((InstanceArgs.identity decl.scope).rename α)))
    {v : Lifting.Variables} {κ : Universe (decl.levels + S.length)}
    (hκ : hI.sort.level ≤ κ.level)
    (hvκ : (⟨v.quality, (decl.liftingSort S I).level⟩ : Universe _) = κ) :
    {Ξ : Scope} → {ns : List Name} → (ds : Destructors decl.levels Ξ ns) →
      ∀ (Γ' : Scope)
        (ρ : Lifting (decl.levels + S.length) Γ' (decl.uniformScope.extend (decl.varying + 1)))
        (θ : Subst (decl.levels + S.length) (decl.uniformScope.extend (decl.varying + 1)) Ξ)
        (ns' : List Name)
        (ds' : Destructors (decl.levels + S.length) Γ' ns')
        (ctx' : Context (decl.levels + S.length) Γ')
        (as' : InstanceArgs (decl.levels + S.length) Γ'
          ((decl.uniformScope.lifted S).extend (decl.varying + 1)))
        (β' : Ren Γ' ((decl.uniformScope.lifted S).extend (decl.varying + 1)))
        (ν' : Nesting Nat Γ'),
        Destructors.Lifts sig v κ decl.names
          (t.observation D (List.ofFn I.lifted.sorts) (List.ofFn (Level.lifted S.length))
            (List.ofFn I.lifted.grades) ((InstanceArgs.identity decl.scope).rename α)) ρ @θ
          (ds.substLevels hI.levelSubst) ds' →
        Lifting.Typed sig v.quality ctx' ρ.withoutBlocks ctx₀ →
        TypedRen sig ctx' β' (decl.liftingParams D S I) →
        (∀ E, ρ.block E = ((decl.liftingScope D S I).block E).map (Lifting.BlockMotive.rename β')) →
        as' = (InstanceArgs.identity _).rename β' →
        (∀ {a} (x : Var decl.uniformScope a),
          (as'.uniform (decl.varying + 1)).toSubst ((decl.liftingUniform S I).ren x) =
            ((((InstanceArgs.identity decl.scope).rename α).uniform decl.varying).toSubst x).rename
              (Ren.liftN _ ρ.ren)) →
        Subst.Neutral @θ → ds.Direct decl.names D → ds.Plain [Lifting.name D S] →
        (∀ {d : Name} {p q ς : Grade} {ps' : List Parameter} {Ξ' : Scope}
          {Θ : Telescope decl.levels Ξ' ps'} {B : Term decl.levels (Ξ'.extend ps'.length)}
          {ψ : ResultOwnership Grade ps'.length} (h : Destructors.Pos d p q ς ds Ξ' Θ B ψ),
          ∃ hd : (T.body hI.inst).Pos d p q ς Ξ' Θ B ψ, ∀ {a} (x : Var Ξ' a),
            hd.obsSubstOf D (List.ofFn I.lifted.sorts) (List.ofFn (Level.lifted S.length))
                (List.ofFn I.lifted.grades) ((InstanceArgs.identity decl.scope).rename α) t x =
              h.obsSubst
                (t.observation D (List.ofFn I.lifted.sorts) (List.ofFn (Level.lifted S.length))
                  (List.ofFn I.lifted.grades) ((InstanceArgs.identity decl.scope).rename α)) @θ x) →
        WfDestructors sig (decl.lifting D S ns₀ body) I @ν' as' ctx' ds' κ
  | _, _, .nil => fun _ _ _ _ _ _ _ _ _ h hρ _ _ _ _ _ _ _ _ => by
    cases h
    exact .nil hρ.ren.wfCtx
  | _, _, .cons (d := d) (ps := ps') p q ς Θ B _ ψ ds =>
    fun Γ' ρ θ ns' ds' ctx' as' β' ν' h hρ hβ' hblk has' hU hθ hrec hrecN link => by
    have hrec' : ds.Direct decl.names D := hrec.cons_inv.2
    have hrecN' : ds.Plain [Lifting.name D S] := hrecN.cons_inv.2
    cases h with
    | absent _ _ hds =>
      exact Destructors.Lifts.wfDestructors hT hadm hL hα ht hκ hvκ ds _ _ _ _ _ _ as' β' @ν'
        hds hρ hβ' hblk has' hU (hθ.snoc (.obs ..)) hrec' hrecN' (fun h' => link (.there h'))
    | @lifted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B' m _ hB hκ' hds =>
      obtain ⟨hd, hx⟩ := link .here
      have hx : ∀ {a} (x : Var _ a),
          hd.obsSubstOf D (List.ofFn I.lifted.sorts) (List.ofFn (Level.lifted S.length))
            (List.ofFn I.lifted.grades) ((InstanceArgs.identity decl.scope).rename α) t x =
            θ x := hx
      have hP := stableUnderLevels.wfCtx hI.levelSubst
        ((presuppositions.wfCtx hα.wfCtx).wfCtx_params hT.1 hadm)
      have has₀ := stableUnderRenaming.hasInstanceArgs (HasInstanceArgs.identity hP) hα
      obtain ⟨hΘ₀, hB₀, hB₁⟩ := hd.hasType_observations hT hadm hα ht
      have hκ₀ : (⟨.type, hI.sort.level⟩ :
          Universe (decl.levels + S.length)) ≼ ⟨.type, κ.level⟩ := ⟨fun h => h, hκ⟩
      rcases hrec.cons_inv.1 with hn | hn
      · rw [Term.blockNest_substLevels, hn] at hB
        obtain ⟨κ₁, _, hBσ⟩ := hB₀ hn
        have hΘctx := contextPresuppositions.hasType hBσ
        have hobs := HasType.observation hT hadm has₀ ht hd hΘctx
        rw [Telescope.subst_congr hx] at hΘ₀ hBσ hobs hΘctx
        rw [Term.subst_congr (Subst.liftN_congr ps'.length hx)] at hBσ hobs
        have he := stableUnderRenaming.hasType hobs (hρ.ren.liftN hΘctx)
        have hB' := HasType.append_scale (v.recursion * m.factor) (List.length_map _).symm
          (Term.Lifts.hasType (hρ.liftN hΘctx)
            (fun D => by rw [Lifting.liftN_block]; rfl)
            (Term.Lifts.of_withoutBlocks
              (Lifting.withoutBlocks_liftN (ρ := ρ) (ρ' := ρ.withoutBlocks) _ rfl) hB rfl) hBσ
            (by rw [Lifting.liftN_ren]; exact he))
        have hΘ' := ((stableUnderRenaming.wfTelescope hΘ₀ hρ.ren).mono hκ₀).scale
          (v.recursion * m.factor)
        have hp' : v.quality = .prop → (Lifting.resultGrade v.quality p).mode ≠ .oneOne :=
          fun hs => hs ▸ Lifting.resultGrade_prop_mode p
        have hn' : ((List.length_map (Parameter.scale (v.recursion * m.factor))).symm ▸ B' :
            Term (decl.levels + S.length) (Γ'.extend _)).blockNest [Lifting.name D S] =
              .plain := by
          have hp : ∀ {N : List Name}, B.blockNest N = .plain →
              (((B.substLevels hI.levelSubst).subst (Subst.liftN _ θ)).nest
                (Nest.marks N id) Nesting.plain) = .plain := fun h' =>
            (Term.nest_subst_neutral _ (hθ.liftN _) (fun _ _ => rfl) (fun _ _ => rfl) _).trans
              ((Term.nest_substLevels _ _ B).trans h')
          exact (Term.blockNest_cast _ _ _).trans
            (Term.Lifts.nest_eq_plain (hT.2.2 ▸ TypeDeclaration.codata_name_mem_names hT.2.1) S hB
              rfl (fun _ _ => rfl) (hp hn) (hp hrecN.cons_inv.1)
              (fun hν' => (Term.Neutral.rename (.obs ..) _).nest_eq_plain _ hν') fun _ _ => rfl)
        obtain ⟨ds₀, rfl, hds₀⟩ := Destructors.Lifts.of_rename (Lifting.renames_weaken ρ) hds
        by_cases hν : Term.nest (fun _ => none) (Nesting.liftN _ @ν')
            ((List.length_map (Parameter.scale (v.recursion * m.factor))).symm ▸ B' :
              Term (decl.levels + S.length) (Γ'.extend _)) = .plain
        · refine .cons hn' hν hΘ' hB' hκ' hp' ?_
          have hw : WfCtx sig (ctx'.secondOrder
              (((Θ.substLevels hI.levelSubst).subst θ).rename ρ.ren |>.scale
                (v.recursion * m.factor))
              ((List.length_map (Parameter.scale (v.recursion * m.factor))).symm ▸ _)
              (Lifting.resultOwnership m.ownership _)) := .secondOrder (.ofSort hB')
          exact Destructors.Lifts.wfDestructors hT hadm hL hα ht hκ hvκ ds _ _ _ _ _ _
            (as'.rename Ren.weaken) (fun x => Ren.weaken (β' x)) (Nesting.lift @ν')
            hds (hρ.weakenSecondOrder hw)
            ((TypedRen.weakenSecondOrder hw).comp hβ')
            (fun E => by
              show (ρ.block E).map Lifting.BlockMotive.weaken = _
              rw [hblk, Option.map_map]
              exact congrArg (Option.map · _)
                (funext fun b => Lifting.BlockMotive.rename_rename Ren.weaken β' b))
            (by rw [has', InstanceArgs.rename_rename_of (fun _ => rfl)])
            (fun x => by
              rw [InstanceArgs.uniform_rename, ← InstanceArgs.toSubst_rename, hU x,
                Term.rename_rename_of (Ren.liftN_comp_of _ fun _ => rfl)]
              rfl)
            (hθ.snoc (.obs ..)) hrec' hrecN'
            (fun h' => link (.there h'))
        · exact .nested hn' hν hΘ' hB' hκ' hp'
            (Destructors.Lifts.wfDestructors hT hadm hL hα ht hκ hvκ ds _ _ _ _ _ _ as' β' @ν'
              hds₀ hρ hβ' hblk has' hU (hθ.snoc (.obs ..)) hrec' hrecN'
              (fun h' => link (.there h')))
      · obtain ⟨bs, hBσ, hbs⟩ := hB₁ D hn
        have hΘctx := contextPresuppositions.hasArgs hbs
        have hobs := HasType.observation hT hadm has₀ ht hd hΘctx
        rw [Telescope.subst_congr hx] at hΘ₀ hobs hΘctx hbs
        rw [Term.subst_congr (Subst.liftN_congr ps'.length hx)] at hBσ hobs
        rw [hBσ] at hobs
        rw [Term.blockNest_substLevels, hn, hBσ] at hB
        have hb := Lifting.liftN_block ps'.length ρ D
        rw [hblk] at hb
        simp only [TypeDeclaration.liftingScope, ↓reduceIte, Option.map_some] at hb
        obtain ⟨rfl, rfl⟩ := Term.Lifts.direct_inv hB hb rfl
        obtain ⟨ds₀, rfl, hds₀⟩ := Destructors.Lifts.of_rename (Lifting.renames_weaken ρ) hds
        subst hvκ
        dsimp only [Lifting.BlockMotive.rename, TypeDeclaration.liftingBlock]
        rw [Term.rename_rename_of (α₃ := Ren.liftN 1 (Ren.liftN _ fun x =>
            Ren.weakenN ps'.length (β' x)))
            (Ren.liftN_comp_of 1 (Ren.liftN_comp_of _ fun _ => rfl)),
          Lifting.liftN_ren, InstanceArgs.varying_withVarying]
        erw [decl.liftingBound_motiveAt S (fun x => Ren.weakenN ps'.length (β' x))]
        rw [← InstanceArgs.rename_rename_of (α₁ := Ren.weakenN ps'.length) (α₂ := β')
          (fun _ => rfl), ← has']
        have hc := Term.inst_cast (List.length_map
            (Parameter.scale (v.recursion * Grade.unrestrictedUnrestricted)) (as := ps')).symm
          (Lifting.name D S) (List.ofFn I.sorts) (List.ofFn Level.var) (List.ofFn I.grades)
          (fun m => (as'.rename (Ren.weakenN m)).uniform (decl.varying + 1))
          ((bs.rename (Ren.liftN ps'.length ρ.ren)).snocVarying
            ((t.observation D (List.ofFn I.lifted.sorts) (List.ofFn (Level.lifted S.length))
              (List.ofFn I.lifted.grades) ((InstanceArgs.identity decl.scope).rename α) d
                ps').rename (Ren.liftN ps'.length ρ.ren)))
        rw [hc]
        have hγ := hρ.ren.liftN hΘctx
        have e : as'.rename (Ren.weakenN ps'.length) =
            InstanceArgs.rename (fun x => Ren.weakenN ps'.length (β' x))
              (InstanceArgs.identity _) := by
          rw [has', InstanceArgs.rename_rename_of (fun _ => rfl)]
        have hbs₁ := TypeDeclaration.lifting_hasArgs_varying (ns₀ := ns₀) (body := body) hI hL hγ
          ((TypedRen.weakenN hγ.wfCtx).comp hβ') e
          (stableUnderRenaming.hasInstanceArgs has₀ (TypedRen.weakenN hΘctx)) (fun x => by
            rw [InstanceArgs.uniform_rename, InstanceArgs.uniform_rename]
            simp only [← InstanceArgs.toSubst_rename]
            rw [hU x]
            exact (Term.rename_rename_of (Ren.liftN_comp_of _ fun _ => rfl) _).trans
              (Term.rename_rename_of (α₁ := Ren.liftN _ (Ren.liftN ps'.length ρ.ren))
                (α₂ := Ren.liftN _ (Ren.weakenN ps'.length))
                (α₃ := Ren.liftN _ fun y => Ren.weakenN ps'.length (ρ.ren y))
                (Ren.liftN_comp_of _ fun y => Ren.liftN_weakenN _ _ y) _).symm)
          hbs hobs
        have hbs₂ := HasArgs.append_scale (v.recursion * Grade.unrestrictedUnrestricted)
          (List.length_map _).symm hbs₁
        have hcT := TypeDeclaration.varyingTelescope_cast (List.length_map
            (Parameter.scale (v.recursion * Grade.unrestrictedUnrestricted)) (as := ps')).symm
          (decl.lifting D S ns₀ body) I Level.var (fun m => as'.rename (Ren.weakenN m))
        exact .recursive List.mem_cons_self
          (((stableUnderRenaming.wfTelescope hΘ₀ hρ.ren).mono hκ₀).scale _) (hcT ▸ hbs₂)
          (fun hs => (show v.quality = .prop from hs) ▸ Lifting.resultGrade_prop_mode p)
          (Destructors.Lifts.wfDestructors hT hadm hL hα ht hκ rfl ds _ _ _ _ _ _ as' β' @ν'
            hds₀ hρ hβ' hblk has' hU (hθ.snoc (.obs ..)) hrec' hrecN'
            (fun h' => link (.there h')))

end Sic.Core
