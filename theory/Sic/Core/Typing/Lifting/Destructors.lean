module

public import Sic.Core.Lifting.Positivity
public import Sic.Core.Typing.Lifting.Types
import Sic.Core.Lifting.Functionality
import Sic.Core.Lifting.Nesting
import Sic.Core.Lifting.Nesting.Lifted
import Sic.Core.Lifting.Observations
import Sic.Core.Lifting.Strengthening
import Sic.Core.Typing.Identity
import Sic.Core.Typing.Levels
import Sic.Core.Typing.Lifting.Context
import Sic.Core.Typing.Lifting.Nested
import Sic.Core.Typing.Lifting.Observations
import Sic.Core.Typing.Lifting.Recursive
import Sic.Core.Typing.Prelude
import Sic.Core.Typing.Presuppositions
import Sic.Core.Typing.Signature

/-!
# Typing of the Destructors Lifted

This module proves that the destructors of the lifting of a codata type of annex 13 of RFC 36 are
destructors of the sort of the lifting, in the context of a typed lifting, when the type that they
lift is a codata type of a well-formed signature whose destructors hold no other type of its block,
and the level of its sort is below the level of the sort of the lifting.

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
The result of a nested destructor, which holds the type below other declared types, is lifted to a
type that holds the lifting itself below the liftings of these types, and which is a type over a
type variable that stands for the lifting itself, as a nested destructor of the lifting has.
The motives of a lifting with a nested destructor are types, so that its sort is a sort of types.
The destructors after a recursive or nested one do not depend on it, as in the type, so that their
lifting, in the context extended by it, is renamed from their lifting in the context without it.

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

theorem WfTelescopeSorts.mono {l l' : Level k} (hl : l ≤ l') :
    {Γ : Scope} → {ps : List Parameter} → {ctx : Context k Γ} → {Θ : Telescope k Γ ps} →
      {κs : List (Universe k)} → WfTelescopeSorts sig ctx Θ κs l → WfTelescopeSorts sig ctx Θ κs l'
  | _, _, _, _, _, .nil hctx => .nil hctx
  | _, _, _, _, _, .cons hA hκ hΘ hp =>
    .cons hA (fun ρ => Nat.le_trans (hκ ρ) (hl ρ)) (hΘ.mono hl) hp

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

theorem WfTelescopeSorts.scale (r : Grade) {l : Level k} :
    {Γ : Scope} → {ps : List Parameter} → {ctx : Context k Γ} → {Θ : Telescope k Γ ps} →
      {κs : List (Universe k)} → WfTelescopeSorts sig ctx Θ κs l →
      WfTelescopeSorts sig ctx (Θ.scale r) κs l
  | _, _, _, _, _, .nil hctx => .nil hctx
  | _, _, _, _, _, .cons hA hκ hΘ hp =>
    .cons hA hκ (hΘ.scale r) (fun h => Mode.mul_mode_ne_oneOne r _ (hp h))

theorem HasType.append_scale {Γ : Scope} (r : Grade) {κ : Universe k} {ps : List Parameter}
    {ctx : Context k Γ} {Θ : Telescope k Γ ps} {B : Term k (Γ.extend ps.length)}
    (h : ps.length = (ps.map (Parameter.scale r)).length)
    (hB : HasType sig (ctx.append Θ) B (.sort κ)) :
    HasType sig (ctx.append (Θ.scale r)) (h ▸ B) (.sort κ) := by
  rw [Context.append_scale r h]
  generalize (ps.map (Parameter.scale r)).length = n at h
  subst h
  exact hB

/-- A nested destructor of a block whose arguments are used more is a nested destructor: the type
over the type variables of the block that its result instantiates is so at these arguments. -/
theorem WfDestructors.nestedBlock_scale {decl : TypeDeclaration}
    {ι : Instance decl.sorts decl.grades} {Γ : Scope} {ν : Nesting Nat Γ}
    {as : InstanceArgs decl.levels Γ decl.scope} {d : Name} {ns : List Name} {ps : List Parameter}
    {ctx : Context decl.levels Γ} {p q ς : Grade} {Θ : Telescope decl.levels Γ ps}
    {κs : List (Universe decl.levels)}
    {A₀ : Term decl.levels
      ((Γ.extend ps.length).extendBy (.family decl.varyingParams) decl.names.length)}
    {B : Term decl.levels (Γ.extend ps.length)} (r : Grade)
    {ψ : ResultOwnership Grade (ps.map (Parameter.scale r)).length}
    {ds : Destructors decl.levels Γ ns} {κ₁ κ : Universe decl.levels} {νs : List (Nest Name)}
    (h : ps.length = (ps.map (Parameter.scale r)).length)
    (hB : A₀.subst (decl.blockFamilies ι (as.rename (Ren.weakenN ps.length))) = B)
    (hn : B.blockNest decl.names = .inst νs) (hΘ : WfTelescopeSorts sig ctx Θ κs κ.level)
    (hA₀ : HasType sig
      ((ctx.append Θ).blockVariables
        (decl.varyingTelescope ι Level.var (as.rename (Ren.weakenN ps.length))) κ
        decl.names.length) A₀ (.sort κ₁))
    (hκ : κ₁ ≼ κ) (hq : κ.quality = .type)
    (hpos : ∀ {e : Scope.Entry}
      (z : Var (Scope.extendBy [] (.family decl.varyingParams) decl.names.length) e),
      Term.Positive (sig.MapsIn decl) (Ren.liftBy _ _ Ren.empty z) A₀)
    (hpre : sig.HasPrelude) (hp : κ₁.quality = .prop → p.mode ≠ .oneOne)
    (hds : WfDestructors sig decl ι @ν as ctx ds κ) :
    WfDestructors sig decl ι @ν as ctx
      (.cons (d := d) p q ς (Θ.scale r) κs (h ▸ B) κ₁ ψ (ds.rename Ren.weaken)) κ := by
  have H : ∀ {n : Nat} (h : ps.length = n), ∃ A₁ : Term decl.levels
      ((Γ.extend n).extendBy (.family decl.varyingParams) decl.names.length),
      h ▸ B = A₁.subst (decl.blockFamilies ι (as.rename (Ren.weakenN n))) ∧
        HasType sig (Context.blockVariables (h ▸ ctx.append Θ)
          (decl.varyingTelescope ι Level.var (as.rename (Ren.weakenN n))) κ decl.names.length)
          A₁ (.sort κ₁) ∧
        ∀ {e : Scope.Entry}
          (z : Var (Scope.extendBy [] (.family decl.varyingParams) decl.names.length) e),
          Term.Positive (sig.MapsIn decl) (Ren.liftBy _ _ Ren.empty z) A₁ := by
    intro n h
    subst h
    exact ⟨A₀, hB.symm, hA₀, hpos⟩
  obtain ⟨A₁, hB₁, hA₁, hpos₁⟩ := H h
  have hn₁ := (Term.blockNest_cast decl.names h B).trans hn
  rw [← Context.append_scale r h] at hA₁
  rw [hB₁] at hn₁ ⊢
  exact .nestedBlock hn₁ (hΘ.scale r) hA₁ hκ hq hpos₁ hpre hp hds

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
    (hα₀ : ∀ {a} (x : Var decl.scope a), α x = Ren.weakenTop decl.varying x)
    {t : Term (decl.levels + S.length) (decl.uniformScope.extend (decl.varying + 1))}
    (ht : HasType sig ctx₀ t (.inst D (List.ofFn I.lifted.sorts) (List.ofFn (Level.lifted S.length))
      (List.ofFn I.lifted.grades) ((InstanceArgs.identity decl.scope).rename α)))
    {sig₀ : Signature} (hs : sig₀ ⊆ sig) (hdecl : WfTypeDeclaration sig₀ decl)
    (hN : ∀ e ∈ sig, Lifting.name D S ∉ e.names)
    (hm : Lifting.Marks sig (sig.MapsIn decl) (sig.MapsIn (decl.lifting D S ns₀ body)))
    {v : Lifting.Variables} (hq : decl.DirectCodata D ∨ v.quality = .type)
    {κ : Universe (decl.levels + S.length)}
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
        Subst.Neutral @θ → ds.HoldsOnly decl.names D →
        ds.BlockPositive (sig.MapsIn decl) decl.names → ds.Plain [Lifting.name D S] →
        (∀ {d : Name} {p q ς : Grade} {ps' : List Parameter} {Ξ' : Scope}
          {Θ : Telescope decl.levels Ξ' ps'} {B : Term decl.levels (Ξ'.extend ps'.length)}
          {ψ : ResultOwnership Grade ps'.length} (h : Destructors.Pos d p q ς ds Ξ' Θ B ψ),
          ∃ hd : (T.body hI.inst).Pos d p q ς Ξ' Θ B ψ, hd.argumentSorts = h.argumentSorts ∧
            ∀ {a} (x : Var Ξ' a),
            hd.obsSubstOf D (List.ofFn I.lifted.sorts) (List.ofFn (Level.lifted S.length))
                (List.ofFn I.lifted.grades) ((InstanceArgs.identity decl.scope).rename α) t x =
              h.obsSubst
                (t.observation D (List.ofFn I.lifted.sorts) (List.ofFn (Level.lifted S.length))
                  (List.ofFn I.lifted.grades) ((InstanceArgs.identity decl.scope).rename α)) @θ x) →
        WfDestructors sig (decl.lifting D S ns₀ body) I @ν' as' ctx' ds' κ
  | _, _, .nil => fun _ _ _ _ _ _ _ _ _ h hρ _ _ _ _ _ _ _ _ _ => by
    cases h
    exact .nil hρ.ren.wfCtx
  | _, _, .cons (d := d) (ps := ps') p q ς Θ _ B _ ψ ds =>
    fun Γ' ρ θ ns' ds' ctx' as' β' ν' h hρ hβ' hblk has' hU hθ hrec hbp hrecN link => by
    have hrec' : ds.HoldsOnly decl.names D := fun ν hν => hrec ν (List.mem_cons_of_mem _ hν)
    have hrecN' : ds.Plain [Lifting.name D S] := hrecN.cons_inv.2
    have ih := Destructors.Lifts.wfDestructors (ns₀ := ns₀) (body := body) hT hadm hL hα hα₀ ht hs
      hdecl hN hm hq hκ hvκ ds
    cases h with
    | absent _ _ hds =>
      exact ih _ _ _ _ _ _ as' β' @ν'
        hds hρ hβ' hblk has' hU (hθ.snoc (.obs ..)) hrec' hbp.2 hrecN' (fun h' => link (.there h'))
    | @lifted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B' m _ hB hκ' hds =>
      obtain ⟨hd, hκs, hx⟩ := link .here
      have hx : ∀ {a} (x : Var _ a),
          hd.obsSubstOf D (List.ofFn I.lifted.sorts) (List.ofFn (Level.lifted S.length))
            (List.ofFn I.lifted.grades) ((InstanceArgs.identity decl.scope).rename α) t x =
            θ x := hx
      have hP := stableUnderLevels.wfCtx hI.levelSubst
        ((presuppositions.wfCtx hα.wfCtx).wfCtx_params hT.1 hadm)
      have has₀ := stableUnderRenaming.hasInstanceArgs (HasInstanceArgs.identity hP) hα
      obtain ⟨hΘ₀, hB₀, hprelude, hB₁⟩ := hd.hasType_observations hT hadm hα ht hs hdecl
      rw [hκs] at hΘ₀
      have hθN : Subst.Neutral (Subst.liftN ps'.length θ) := hθ.liftN _
      have hnest : ∀ N : List Name, ((B.substLevels hI.levelSubst).subst
          (Subst.liftN ps'.length θ)).blockNest N = B.blockNest N := fun N =>
        (Term.nest_subst_neutral _ hθN (fun _ _ => rfl) (fun _ _ => rfl) _).trans
          (Term.nest_substLevels _ _ B)
      have hN₀ : (t.observation D (List.ofFn I.lifted.sorts) (List.ofFn (Level.lifted S.length))
          (List.ofFn I.lifted.grades) ((InstanceArgs.identity decl.scope).rename α) d ps' |>.rename
            (Ren.liftN ps'.length ρ.ren)).blockNest [Lifting.name D S] = .plain :=
        (Term.Neutral.rename (.obs ..) _).nest_eq_plain _ fun _ _ => rfl
      have hU' : ∀ (n : Nat) {a : Scope.Entry} (x : Var decl.uniformScope a),
          (((InstanceArgs.identity _).rename fun x => Ren.weakenN n (β' x)).uniform
              (decl.varying + 1)).toSubst ((decl.liftingUniform S I).ren x) =
            ((((InstanceArgs.identity decl.scope).rename fun x => Ren.weakenN n (α x)).uniform
              decl.varying).toSubst x).rename (Ren.liftN _ (ρ.liftN n).ren) := fun n a x => by
        have h := congrArg (Term.rename (Ren.liftN _ (Ren.weakenN n))) (hU x)
        rw [InstanceArgs.toSubst_rename, ← InstanceArgs.uniform_rename, has',
          InstanceArgs.rename_rename_of (fun _ => rfl)] at h
        refine h.trans ?_
        rw [← InstanceArgs.rename_rename_of (α₁ := Ren.weakenN n) (α₂ := α)
          (fun _ => rfl) (InstanceArgs.identity decl.scope),
          InstanceArgs.uniform_rename (Ren.weakenN n), ← InstanceArgs.toSubst_rename,
          Lifting.liftN_ren]
        exact (Term.rename_rename_of (Ren.liftN_comp_of _ fun _ => rfl) _).trans
          (Term.rename_rename_of (Ren.liftN_comp_of _ fun y => Ren.liftN_weakenN _ _ y) _).symm
      have hdirect : (∀ E, B.blockNest decl.names ≠ .direct E) ∨
          B.blockNest decl.names = .direct D := by
        have h := hrec _ List.mem_cons_self
        cases hn : B.blockNest decl.names with
        | direct E =>
          rw [hn] at h
          exact .inr (congrArg _ h)
        | _ => exact .inl nofun
      rcases hdirect with hn | hn
      · obtain ⟨⟨κ₁, _, hBσ⟩, hO⟩ := hB₀ hn
        have hΘctx := contextPresuppositions.hasType hBσ
        have hobs := HasType.observation hT hadm has₀ ht hd hΘctx
        rw [Telescope.subst_congr hx] at hΘ₀ hBσ hobs hΘctx
        rw [Term.subst_congr (Subst.liftN_congr ps'.length hx)] at hBσ hobs hO
        have he : HasType sig (ctx'.append (((Θ.substLevels hI.levelSubst).subst θ).rename ρ.ren))
            ((t.observation D (List.ofFn I.lifted.sorts) (List.ofFn (Level.lifted S.length))
              (List.ofFn I.lifted.grades) ((InstanceArgs.identity decl.scope).rename α) d
                ps').rename (Ren.liftN ps'.length ρ.ren))
            (((B.substLevels hI.levelSubst).subst (Subst.liftN ps'.length θ)).rename
              (ρ.liftN ps'.length).ren) := by
          rw [Lifting.liftN_ren]
          exact stableUnderRenaming.hasType hobs (hρ.ren.liftN hΘctx)
        have hΘ' := (stableUnderRenaming.wfTelescopeSorts hΘ₀ hρ.ren).mono hκ
        have hp' : v.quality = .prop → (Lifting.resultGrade v.quality p).mode ≠ .oneOne :=
          fun hs => hs ▸ Lifting.resultGrade_prop_mode p
        obtain ⟨ds₀, rfl, hds₀⟩ := Destructors.Lifts.of_rename (Lifting.renames_weaken ρ) hds
        rw [Term.blockNest_substLevels, ← hnest] at hB
        cases hn₀ : B.blockNest decl.names with
        | direct E => exact absurd hn₀ (hn E)
        | inst νs =>
          have hq' : v.quality = .type := hq.resolve_left fun hdir => by
            rcases (hdir T hT.2.1 hT.2.2 hI.inst).pos hd with h | h
            · exact nomatch hn₀.symm.trans h
            · exact nomatch hn₀.symm.trans h
          rw [InstanceArgs.rename_rename_of (α₃ := fun x => Ren.weakenN ps'.length (α x))
            (fun _ => rfl)] at hO
          have hblk' := decl.liftingScope_block_liftN hI hα₀ hblk ps'.length
          have hnames := hT.2.2 ▸ TypeDeclaration.codata_name_mem_names hT.2.1
          have hw := TypedRen.weakenN (contextPresuppositions.hasType he)
          obtain ⟨A₀, hA₀, hA₀t, hA₀p⟩ := Term.Lifts.abstract_lifting (ns₀ := ns₀) (body := body)
            hdecl.fresh hT.1 hnames hI hL
            (Lifting.withoutBlocks_liftN (ρ := ρ) (ρ' := ρ.withoutBlocks) ps'.length rfl ▸
              (hρ.liftN hΘctx).withoutBlocks) (hw.comp hβ') hadm hP
            ((TypedRen.weakenN hΘctx).comp hα) rfl (hU' _) rfl hblk' hB hO hBσ he hm hθN rfl
            ((hnest _).trans (Term.blockNest_substLevels _ _ B).symm) (hbp.1.substLevels _)
          have has'' : (InstanceArgs.identity _).rename (fun x => Ren.weakenN ps'.length (β' x)) =
              as'.rename (Ren.weakenN ps'.length) := by
            rw [has', InstanceArgs.rename_rename_of (fun _ => rfl)]
          replace hA₀ := (congrArg (fun as =>
            A₀.subst ((decl.lifting D S ns₀ body).blockFamilies I as)) has''.symm).trans hA₀
          replace hA₀t := Eq.mp (congrArg (fun as => HasType sig (Context.blockVariables _
            ((decl.lifting D S ns₀ body).varyingTelescope I Level.var as) _ 1) A₀ _) has'') hA₀t
          obtain ⟨νs', hn'⟩ := hB.exists_blockNest_eq_inst hnames hN (fun E b hE => by
            rw [hblk'] at hE
            by_cases h : E = D
            · rw [ite_eq_left h] at hE
              cases hE
              exact ⟨h, _, _, _, _, _, rfl⟩
            · rw [ite_eq_right h] at hE
              exact nomatch hE) ((hnest _).trans hn₀)
            ((hnest _).symm ▸ hrec _ List.mem_cons_self)
            ((hnest _).trans hrecN.cons_inv.1) hN₀
          subst hvκ
          exact .nestedBlock_scale (v.recursion * m.factor) (List.length_map _).symm hA₀ hn' hΘ'
            hA₀t hκ' hq' (fun z => match z with | .zero => hA₀p) (hprelude νs hn₀) hp'
            (ih _ _ _ _ _ _ as' β' @ν' hds₀ hρ hβ' hblk has' hU (hθ.snoc (.obs ..)) hrec' hbp.2
              hrecN' (fun h' => link (.there h')))
        | plain =>
          have hB' := HasType.append_scale (v.recursion * m.factor) (List.length_map _).symm
            (Term.Lifts.hasType hdecl.fresh hT.1 hI (hρ.liftN hΘctx)
              (fun E b hE => by rw [Lifting.liftN_block] at hE; exact nomatch hE)
              (Term.Lifts.of_withoutBlocks
                (Lifting.withoutBlocks_liftN (ρ := ρ) (ρ' := ρ.withoutBlocks) _ rfl) hB
                ((hnest _).trans hn₀)) hO hBσ (by rw [Lifting.liftN_ren] at he ⊢; exact he))
          replace hΘ' := hΘ'.scale (v.recursion * m.factor)
          have hn' : ((List.length_map (Parameter.scale (v.recursion * m.factor))).symm ▸ B' :
              Term (decl.levels + S.length) (Γ'.extend _)).blockNest [Lifting.name D S] =
                .plain :=
            (Term.blockNest_cast _ _ _).trans
              (Term.Lifts.nest_eq_plain (hT.2.2 ▸ TypeDeclaration.codata_name_mem_names hT.2.1) S hB
                ((hnest _).trans hn₀) (fun _ _ => rfl) ((hnest _).trans hn₀)
                ((hnest _).trans hrecN.cons_inv.1)
                (fun hν' => (Term.Neutral.rename (.obs ..) _).nest_eq_plain _ hν') fun _ _ => rfl)
          by_cases hν : Term.nest (fun _ => none) (Nesting.liftN _ @ν')
              ((List.length_map (Parameter.scale (v.recursion * m.factor))).symm ▸ B' :
                Term (decl.levels + S.length) (Γ'.extend _)) = .plain
          · refine .cons hn' hν hΘ' hB' hκ' hp' ?_
            have hw : WfCtx sig (ctx'.secondOrder
                (((Θ.substLevels hI.levelSubst).subst θ).rename ρ.ren |>.scale
                  (v.recursion * m.factor))
                ((List.length_map (Parameter.scale (v.recursion * m.factor))).symm ▸ _)
                (Lifting.resultOwnership m.ownership _)) := .secondOrder (.ofSort hB')
            exact ih _ _ _ _ _ _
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
              (hθ.snoc (.obs ..)) hrec' hbp.2 hrecN'
              (fun h' => link (.there h'))
          · exact .nested hn' hν hΘ' hB' hκ' hp'
              (ih _ _ _ _ _ _ as' β' @ν'
                hds₀ hρ hβ' hblk has' hU (hθ.snoc (.obs ..)) hrec' hbp.2 hrecN'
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
          (((stableUnderRenaming.wfTelescopeSorts hΘ₀ hρ.ren).mono hκ).scale _) (hcT ▸ hbs₂)
          (fun hs => (show v.quality = .prop from hs) ▸ Lifting.resultGrade_prop_mode p)
          (ih _ _ _ _ _ _ as' β' @ν'
            hds₀ hρ hβ' hblk has' hU (hθ.snoc (.obs ..)) hrec' hbp.2 hrecN'
            (fun h' => link (.there h')))

end Sic.Core
