module

public import Sic.Core.Meaning
public import Sic.Core.Resumption.Positivity
import Sic.Core.Meaning.Levels
import Sic.Core.Resumption.Positions
import Sic.Core.Resumption.Substitution
import Sic.Core.Soundness.Corecursors
import Sic.Core.Soundness.DeclaredTypes
import Sic.Core.Soundness.Substitution
import Sic.Core.Substitution.Nesting
import Sic.Core.Syntax.Signature

/-!
# Maps of the Data Types

This module states how the map of a data type, the recursor of its block whose branches rebuild
each constructor, computes on a constructor: it rebuilds it from the resumptions of its fields with
a position and from the recursive results of its recursive fields.
It reads the positions of the fields of the constructor, and those of the recursive fields of the
instances of the block that `TypeDeclaration.EqualInstances` relates.

ADE have no declared types, and no nesting.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

section

variable {sig : Signature}

/-! ## Positions of the Fields

The positions of an instance of a data type relate it to an instance of the same type whose fields
hold related types at their positions. -/

variable {ι : Interpretation} in
/-- The positions of an instance of a data type relate it to an instance of the same type at levels
of the same values, whose fields hold related types at their positions, those of the nestings of
the arguments and those of the block. -/
theorem NestPos.data_inv (hd : sig.Distinct) {α : Type}
    {E : α → Term 0 [] → Term 0 [] → Prop} {decl : TypeDeclaration}
    {D : Name} {T : DataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasDataType D decl T) {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hI : decl.AsMany qs ls ps)
    {as : InstanceArgs 0 [] decl.scope} {νs : List (Nest α)} {A₂ : Term 0 []}
    (hP : NestPos sig ι E .map (.inst νs) (.inst νs) (.inst D qs ls ps as) A₂) :
    ∃ (ls₂ : List (Level 0)) (as₂ : InstanceArgs 0 [] decl.scope)
      (_ : ls₂.length = decl.levels), A₂ = .inst D qs ls₂ ps as₂ ∧ Level.ListEquiv ls ls₂ ∧
      ∃ a₁ a₂ : InstanceArgs 0 [] decl.scope,
        ValidCtx₀ sig ι ((decl.params hI.inst).atLevels fun x => (hI.levelSubst x).closedValue) ∧
        EqSubst sig ι ((decl.params hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
          ((a₁.uniform decl.varying).withVarying (as.varying decl.varying)).toSubst
          ((a₂.uniform decl.varying).withVarying (as₂.varying decl.varying)).toSubst ∧
        ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors, ∀ bs₁ bs₂ : Args 0 [] decl.varyingParams,
          EqSubst sig ι ((decl.params hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
            ((a₁.uniform decl.varying).withVarying bs₁).toSubst
            ((a₂.uniform decl.varying).withVarying bs₂).toSubst →
          NestTelPos sig ι
            (Sum.elim E (decl.EqualInstances sig ι hI.toAsMany
              (fun x => (hI.levelSubst x).closedValue) as as₂ a₁ a₂)) .map
            (Nest.marks decl.names .inr) (Nest.marks decl.names .inr)
            (innerNesting νs) (innerNesting νs)
            ((c.fields hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
            ((as.uniform decl.varying).withVarying bs₁).toSubst
            ((as₂.uniform decl.varying).withVarying bs₂).toSubst := by
  generalize hA : Term.inst D qs ls ps as = A at hP
  cases hP with
  | data h₂ _ hls _ a₁ a₂ hctx ha hS =>
    injection hA with _ _ hD hqs hls' hps has
    subst hD hqs hls' hps
    obtain ⟨rfl, hT⟩ := hd.hasDataType_unique h h₂
    cases eq_of_heq hT
    cases eq_of_heq has
    exact ⟨_, _, (hI.levelEquiv hls).levels, rfl, hls, a₁, a₂, hctx, ha, hS⟩
  | codata h₂ => exact (hd.inst_data_codata h h₂ hA).elim

/-! ## Resumptions at a Data Type

The resumption of a term at an instance of a data type is the map of its block, whose recursor
rebuilds a constructor from the resumptions of its fields and from the recursive results of its
recursive fields, which the fields have when some terms rebuild them. -/

/-- The fields of a telescope at any substitution and at any terms have recursive results when some
terms rebuild them at one substitution and at some terms, which gives each of its recursive fields
the shape of an instance whose last `nv` parameters vary. -/
theorem Telescope.exists_resultTerms_of_resumed {k : Nat} {names : List Name} {r : Grade}
    {qs : List Quality} {ls : List (Level k)} {πs : List Grade} {κ : Universe k} {nv : Nat}
    {μ : Nest Position}
    {Γ : Scope} {Ss : States k Γ} {gs : DestructorBranches k Γ} {v : Lifting.Variables}
    {ρ : Lifting k Γ Γ}
    (φ : Name → Term k
      ((Γ.extend (List.replicate nv (⟨.zero, .zero⟩ : Parameter)).length).extend 1))
    (names' : List Name) {k' : Nat} (L : Fin k' → Level k) :
    {Δ : Scope} → {ps : List Parameter} → (Θ : Telescope k' Δ ps) → (θ₁ θ₂ : Subst k Γ Δ) →
      (ts₁ ts₂ : Args k Γ ps) → {νs : List (Nest Position)} → {ys ws : Terms k Γ} →
      Terms.Resumed sig names r qs ls πs κ nv μ Ss gs (Θ.nest names') νs
        (((Θ.substLevels L).subst θ₁).typesAt ts₁) ts₁.terms ys ws →
      ∃ rs : Args k Γ (Telescope.nestResultParams (Θ.nest names') ps),
        Terms.ResultTerms sig v ρ φ (Θ.nest names') ps (((Θ.substLevels L).subst θ₂).typesAt ts₂)
          ts₂.terms rs
  | _, [], .nil, _, _, .nil, .nil, _, _, _, h => by
    cases h
    exact ⟨.nil, .nil⟩
  | _, _ :: _, .cons _ _ B Θ, θ₁, θ₂, .cons t₁ ts₁, .cons t₂ ts₂, νs, ys, ws, h => by
    have hΘ : ∀ (θ : Subst k Γ _) (t : Term k Γ),
        ((Θ.substLevels L).subst (Subst.lift θ)).subst₀ (Subst₀.single t) =
          (Θ.substLevels L).subst
            (fun x => (Subst.lift θ x).subst (Subst.liftN _ (Subst₀.toSubst (Subst₀.single t)))) :=
      fun θ t => by
        rw [Telescope.subst₀_eq_subst]
        exact Telescope.subst_subst_of (fun _ => rfl) _
    have h' : Terms.Resumed sig names r qs ls πs κ nv μ Ss gs (B.blockNest names' :: Θ.nest names')
        νs (.cons ((B.substLevels L).subst θ₁) (((Θ.substLevels L).subst
          (fun x => (Subst.lift θ₁ x).subst
            (Subst.liftN _ (Subst₀.toSubst (Subst₀.single t₁))))).typesAt ts₁))
        (.cons t₁ ts₁.terms) ys ws := by
      rw [← hΘ]
      exact h
    show ∃ rs : Args k Γ (Telescope.nestResultParams (B.blockNest names' :: Θ.nest names') _),
      Terms.ResultTerms sig v ρ φ (B.blockNest names' :: Θ.nest names') _
        (.cons ((B.substLevels L).subst θ₂) ((((Θ.substLevels L).subst
          (Subst.lift θ₂)).subst₀ (Subst₀.single t₂)).typesAt ts₂)) (.cons t₂ ts₂.terms) rs
    rw [hΘ]
    cases hn : B.blockNest names' with
    | plain =>
      rw [hn] at h'
      cases h' with
      | plain h' =>
        obtain ⟨rs, hr⟩ := Telescope.exists_resultTerms_of_resumed (v := v) (ρ := ρ) φ names' L Θ _
            (fun x => (Subst.lift θ₂ x).subst (Subst.liftN _ (Subst₀.toSubst (Subst₀.single t₂))))
            ts₁ ts₂ h'
        exact ⟨rs, .plain hr⟩
      | positioned _ _ h' =>
        obtain ⟨rs, hr⟩ := Telescope.exists_resultTerms_of_resumed (v := v) (ρ := ρ) φ names' L Θ _
            (fun x => (Subst.lift θ₂ x).subst (Subst.liftN _ (Subst₀.toSubst (Subst₀.single t₂))))
            ts₁ ts₂ h'
        exact ⟨rs, .plain hr⟩
    | inst ms =>
      rw [hn] at h'
      cases h'
    | direct D =>
      have hb := (Term.blockNest_eq_direct B).1 hn
      cases B with
      | inst D' qs₀ ls₀ ps₀ as₀ =>
        rw [hn] at h'
        cases h' with
        | recursive hΔ h' =>
          obtain ⟨rs, hr⟩ := Telescope.exists_resultTerms_of_resumed (v := v) (ρ := ρ) φ names' L
            Θ _
            (fun x => (Subst.lift θ₂ x).subst (Subst.liftN _ (Subst₀.toSubst (Subst₀.single t₂))))
            ts₁ ts₂ h'
          obtain ⟨Ξ, rfl⟩ := hΔ
          exact ⟨.cons _ rs, .recursive hr⟩
      | _ => simp [Term.blockName] at hb

/-- The nestings of the fields of a telescope whose variables have the nestings of arguments mapped
by `Position.corec` are those that the nestings of the arguments give, mapped by it. -/
theorem Telescope.nestIn_corec {k : Nat} {Γ : Scope} {ps : List Parameter} (νs : List (Nest Name))
    (Θ : Telescope k Γ ps) :
    Θ.nestIn (fun _ => none) (Nesting.ofArgs (Nest.mapList Position.corec νs)) =
      Nest.mapList .corec (Θ.nestIn (fun _ => none) (Nesting.ofArgs νs)) :=
  (Telescope.nestIn_map Position.corec (fun _ => none) (Nesting.ofArgs_map _ νs) Θ).symm

/-- The resumption of a term at an instance of a data type is the map of its block at the term,
whose parameters with positions are uniform and whose branches rebuild each constructor. -/
theorem Term.Resumed.inst_data_map (hd : sig.Distinct) {names : List Name} {r : Grade}
    {qs : List Quality} {ls : List (Level 0)} {ps : List Grade} {κ : Universe 0} {χ : Grade}
    {decl : TypeDeclaration} {D : Name}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasDataType D decl T) {qs₀ : List Quality} {ps₀ : List Grade}
    {ls' : List (Level 0)} (hI : decl.AsMany qs₀ ls' ps₀) {as' : InstanceArgs 0 [] decl.scope}
    {νs : List (Nest Position)} {Ss : States 0 []} {gs : DestructorBranches 0 []} {t w : Term 0 []}
    (hr : Term.Resumed sig names r qs ls ps κ χ Ss gs (.inst νs)
      (.inst D qs₀ ls' ps₀ as') t w) :
    ∃ (Cs : Motives 0 []) (us : Branches 0 []),
      w = .recursor Grade.one Grade.one Grade.one D qs₀ ls' ps₀
        (InstanceArgs.positionsIn names κ r Ss (Nest.sources νs) as') t
        hI.sort Cs us ∧
      as'.InstancesAt (Nest.sources νs) ∧
      (∀ (e : Scope.Entry) (x : Var decl.scope e), Nesting.ofArgs (Nest.sources νs) x ≠ .plain →
        x.level < decl.uniformScope.length ∧ decl.DataMapAt x.level ∧
        ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors, (c.fields hI.inst).Positive
          (fun _ _ => True) x) ∧
      (∀ c : decl.DataCase,
        us.grades c.i = (c.con.nestResultParams hI.inst decl.names).map Parameter.usage ∧ ∃ ws,
        us.get c.i = some ⟨decl.varyingParams.length, (c.con.params hI.inst).length,
          (c.con.nestResultParams hI.inst decl.names).length,
          .ctor c.T'.name qs₀ ls' ps₀
            ((((InstanceArgs.targetIn names κ r Ss νs as').boundVarying decl.varying).rename
              (Ren.weakenN _)).rename (Ren.weakenN _))
            c.con.name ws⟩) ∧
      (∀ (c : decl.DataCase) ws,
        us.get c.i = some ⟨decl.varyingParams.length, (c.con.params hI.inst).length,
          (c.con.nestResultParams hI.inst decl.names).length,
          .ctor c.T'.name qs₀ ls' ps₀
            ((((InstanceArgs.targetIn names κ r Ss νs as').boundVarying decl.varying).rename
              (Ren.weakenN _)).rename (Ren.weakenN _))
            c.con.name ws⟩ →
        Terms.Resumed sig names r qs ls ps κ decl.varying (Nest.ofArgs νs)
          (((Ss.rename (Ren.weakenN _)).rename (Ren.weakenN _)).rename (Ren.weakenN _))
          (((gs.rename (Ren.weakenN _)).rename (Ren.weakenN _)).rename (Ren.weakenN _))
          ((c.con.fields hI.inst).nest decl.names)
          ((c.con.fields hI.inst).nestIn (fun _ => none) (Nesting.ofArgs νs))
          ((((c.con.fieldsAt hI.inst hI.levelSubst (as'.boundVarying decl.varying)).rename
            (Ren.weakenN (c.con.params hI.inst).length)).typesAt (Args.bound _)).rename
            (Ren.weakenN (c.con.nestResultParams hI.inst decl.names).length))
          ((Args.bound (c.con.params hI.inst)).terms.rename (Ren.weakenN _))
          (Args.bound (c.con.nestResultParams hI.inst decl.names)).terms ws) := by
  generalize hA : Term.inst D qs₀ ls' ps₀ as' = A at hr
  cases hr with
  | data h' _ has hpos _ _ _ hus hut =>
    injection hA with _ hΔ hD hqs hls hps has'
    subst hD hqs hls hps
    obtain ⟨rfl, hT⟩ := hd.hasDataType_unique h h'
    cases eq_of_heq hT
    cases eq_of_heq has'
    exact ⟨_, _, rfl, has, hpos, hus, hut⟩
  | codata h' =>
    injection hA with _ _ hD
    subst hD
    exact (hd.not_hasDataType_hasCodataType h h').elim

/-- The resumption of a term into a corecursor at the positions of an instance of a data type is the
map of its block at the term, whose parameters with positions are uniform and whose branches rebuild
each constructor. -/
theorem Term.Resumed.inst_data (hd : sig.Distinct) {names : List Name} {r : Grade}
    {qs : List Quality} {ls : List (Level 0)} {ps : List Grade} {κ : Universe 0} {χ : Grade}
    {decl : TypeDeclaration} {D : Name}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasDataType D decl T) {qs₀ : List Quality} {ps₀ : List Grade}
    {ls' : List (Level 0)} (hI : decl.AsMany qs₀ ls' ps₀) {as' : InstanceArgs 0 [] decl.scope}
    {νs : List (Nest Name)} {Ss : States 0 []} {gs : DestructorBranches 0 []} {t w : Term 0 []}
    (hr : Term.Resumed sig names r qs ls ps κ χ Ss gs ((Nest.inst νs).map .corec)
      (.inst D qs₀ ls' ps₀ as') t w) :
    ∃ (Cs : Motives 0 []) (us : Branches 0 []),
      w = .recursor Grade.one Grade.one Grade.one D qs₀ ls' ps₀
        (InstanceArgs.positionsIn names κ r Ss νs as') t
        hI.sort Cs us ∧
      as'.InstancesAt νs ∧
      (∀ (e : Scope.Entry) (x : Var decl.scope e), Nesting.ofArgs νs x ≠ .plain →
        x.level < decl.uniformScope.length ∧ decl.DataMapAt x.level ∧
        ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors, (c.fields hI.inst).Positive
          (fun _ _ => True) x) ∧
      (∀ c : decl.DataCase,
        us.grades c.i = (c.con.nestResultParams hI.inst decl.names).map Parameter.usage ∧ ∃ ws,
        us.get c.i = some ⟨decl.varyingParams.length, (c.con.params hI.inst).length,
          (c.con.nestResultParams hI.inst decl.names).length,
          .ctor c.T'.name qs₀ ls' ps₀
            (((as'.boundVarying decl.varying).rename (Ren.weakenN _)).rename (Ren.weakenN _))
            c.con.name ws⟩) ∧
      (∀ (c : decl.DataCase) ws,
        us.get c.i = some ⟨decl.varyingParams.length, (c.con.params hI.inst).length,
          (c.con.nestResultParams hI.inst decl.names).length,
          .ctor c.T'.name qs₀ ls' ps₀
            (((as'.boundVarying decl.varying).rename (Ren.weakenN _)).rename (Ren.weakenN _))
            c.con.name ws⟩ →
        Terms.Resumed sig names r qs ls ps κ decl.varying ((Nest.ofArgs νs).map .corec)
          (((Ss.rename (Ren.weakenN _)).rename (Ren.weakenN _)).rename (Ren.weakenN _))
          (((gs.rename (Ren.weakenN _)).rename (Ren.weakenN _)).rename (Ren.weakenN _))
          ((c.con.fields hI.inst).nest decl.names)
          (Nest.mapList .corec
            ((c.con.fields hI.inst).nestIn (fun _ => none) (Nesting.ofArgs νs)))
          ((((c.con.fieldsAt hI.inst hI.levelSubst (as'.boundVarying decl.varying)).rename
            (Ren.weakenN (c.con.params hI.inst).length)).typesAt (Args.bound _)).rename
            (Ren.weakenN (c.con.nestResultParams hI.inst decl.names).length))
          ((Args.bound (c.con.params hI.inst)).terms.rename (Ren.weakenN _))
          (Args.bound (c.con.nestResultParams hI.inst decl.names)).terms ws) := by
  have h' := hr.inst_data_map hd h hI
  simp only [Nest.sources_corec, InstanceArgs.targetIn_corec, ← Nest.ofArgs_map,
    Telescope.nestIn_corec] at h'
  exact h'

/-- The recursor of a data map, at closed arguments that vary of its instance, has recursive results
on a constructor, and rebuilds it from the resumptions of its fields, which `Terms.Resumed` gives at
the terms of its fields and at their recursive results.
The fields that it takes have the types that the arguments `as` give, and the constructor that it
rebuilds has the arguments `ac`. -/
theorem Term.Resumed.data_map_red {names : List Name} {r : Grade} {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} {κ : Universe 0} {Ss : States 0 []}
    {gs : DestructorBranches 0 []} {decl : TypeDeclaration}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} {E : Name} {qs' : List Quality}
    {ls' : List (Level 0)} {ps' : List Grade} {as ac : InstanceArgs 0 [] decl.scope}
    {νs : List (Nest Position)} {Cs : Motives 0 []} {us : Branches 0 []}
    (h : sig.HasDataType E decl T) (hI : decl.AsMany qs' ls' ps')
    (hus : ∀ c : decl.DataCase,
      us.grades c.i = (c.con.nestResultParams hI.inst decl.names).map Parameter.usage ∧ ∃ ws,
      us.get c.i = some ⟨decl.varyingParams.length, (c.con.params hI.inst).length,
        (c.con.nestResultParams hI.inst decl.names).length,
        .ctor c.T'.name qs' ls' ps'
          (((ac.boundVarying decl.varying).rename (Ren.weakenN _)).rename (Ren.weakenN _))
          c.con.name ws⟩)
    (hut : ∀ (c : decl.DataCase) ws,
      us.get c.i = some ⟨decl.varyingParams.length, (c.con.params hI.inst).length,
        (c.con.nestResultParams hI.inst decl.names).length,
        .ctor c.T'.name qs' ls' ps'
          (((ac.boundVarying decl.varying).rename (Ren.weakenN _)).rename (Ren.weakenN _))
          c.con.name ws⟩ →
      Terms.Resumed sig names r qs ls ps κ decl.varying (Nest.ofArgs νs)
        (((Ss.rename (Ren.weakenN _)).rename (Ren.weakenN _)).rename (Ren.weakenN _))
        (((gs.rename (Ren.weakenN _)).rename (Ren.weakenN _)).rename (Ren.weakenN _))
        ((c.con.fields hI.inst).nest decl.names)
        ((c.con.fields hI.inst).nestIn (fun _ => none) (Nesting.ofArgs νs))
        ((((c.con.fieldsAt hI.inst hI.levelSubst (as.boundVarying decl.varying)).rename
          (Ren.weakenN (c.con.params hI.inst).length)).typesAt (Args.bound _)).rename
          (Ren.weakenN (c.con.nestResultParams hI.inst decl.names).length))
        ((Args.bound (c.con.params hI.inst)).terms.rename (Ren.weakenN _))
        (Args.bound (c.con.nestResultParams hI.inst decl.names)).terms ws)
    {i j : Nat} {T' : DataType decl.sorts decl.grades decl.levels decl.scope}
    {con : Constructor decl.sorts decl.grades decl.levels decl.scope}
    (hi : decl.cases[i]? = some (j, T', con)) (a : InstanceArgs 0 [] decl.scope)
    (ts : Args 0 [] (con.params hI.inst)) {r' ς χ : Grade} {κ' : Universe 0}
    (hκ : κ'.quality = .type) {D' : Name} {qs'' : List Quality} {ls'' : List (Level 0)}
    {ps'' : List Grade} {Δ : Scope} {as'' : InstanceArgs 0 [] Δ} :
    ∃ (rs : Args 0 [] (con.nestResultParams hI.inst decl.names)) (ws : Terms 0 []),
      Constructor.ResultTerms sig ⟨κ'.quality, r', ς⟩ con hI.inst decl.names hI.levelSubst a
        (Lifting.ofMotives decl.names qs' ls' ps'
          (hI.varyingTelescope a) a κ'.level χ Cs)
        (Term.recursorAt r' ς χ qs' ls' ps' a κ' Cs us) ts rs ∧
      Red sig
        (.recursor r' ς χ D' qs' ls' ps' a (.ctor T'.name qs'' ls'' ps'' as'' con.name ts.terms) κ'
          Cs us)
        (.ctor T'.name qs' ls' ps' ((ac.uniform decl.varying).withVarying (a.varying decl.varying))
          con.name ws) ∧
      Terms.Resumed sig names r qs ls ps κ decl.varying (Nest.ofArgs νs) Ss gs
        ((con.fields hI.inst).nest decl.names)
        ((con.fields hI.inst).nestIn (fun _ => none) (Nesting.ofArgs νs))
        ((con.fieldsAt hI.inst hI.levelSubst
          ((as.uniform decl.varying).withVarying (a.varying decl.varying))).typesAt ts)
        ts.terms rs.terms ws := by
  obtain ⟨-, ws, hu⟩ := hus ⟨i, j, T', con, hi⟩
  have hR := hut ⟨i, j, T', con, hi⟩ ws hu
  let σ : Subst 0 [] [] := fun x => by cases x
  have hσ : ∀ {e} (x : Var [] e), σ x = Var.eta x := fun x => by cases x
  have hargs : ∀ rs : Args 0 [] (con.nestResultParams hI.inst decl.names),
      (((ac.boundVarying decl.varying).rename (Ren.weakenN _)).rename (Ren.weakenN _)).subst
        (Subst.append (Subst.append (Subst.append σ (a.varying decl.varying).toSubst)
          ts.toSubst) rs.toSubst) =
      (ac.uniform decl.varying).withVarying (a.varying decl.varying) := fun rs => by
    rw [InstanceArgs.subst_rename_of (α := Ren.weakenN _) (fun y => Subst.append_weakenN _ _ y),
      InstanceArgs.subst_rename_of (α := Ren.weakenN _) (fun y => Subst.append_weakenN _ _ y),
      InstanceArgs.boundVarying_subst_append, InstanceArgs.subst_id_of hσ]
  have hSs : ∀ {Γ₁ Γ₂ Γ₃ : Scope} (α₁ : Ren Γ₁ []) (α₂ : Ren Γ₂ Γ₁) (α₃ : Ren Γ₃ Γ₂)
      (θ : Subst 0 [] Γ₃) (Ss : States 0 []), (((Ss.rename α₁).rename α₂).rename α₃).subst θ = Ss :=
    fun α₁ α₂ α₃ θ Ss => by
      rw [States.subst_rename_of (fun _ => rfl), States.subst_rename_of (fun _ => rfl),
        States.subst_rename_of (Ξ := []) (θ' := fun x => by cases x) (fun x => by cases x),
        States.subst_id_of (fun x => by cases x)]
  have hgs : ∀ {Γ₁ Γ₂ Γ₃ : Scope} (α₁ : Ren Γ₁ []) (α₂ : Ren Γ₂ Γ₁) (α₃ : Ren Γ₃ Γ₂)
      (θ : Subst 0 [] Γ₃) (gs : DestructorBranches 0 []),
      (((gs.rename α₁).rename α₂).rename α₃).subst θ = gs :=
    fun α₁ α₂ α₃ θ gs => by
      rw [DestructorBranches.subst_rename_of (fun _ => rfl),
        DestructorBranches.subst_rename_of (fun _ => rfl),
        DestructorBranches.subst_rename_of (Ξ := []) (θ' := fun x => by cases x)
          (fun x => by cases x),
        DestructorBranches.subst_id_of (fun x => by cases x)]
  have hb : ∀ {Γ : Scope} (θ : Subst 0 [] Γ) {ps : List Parameter} (xs : Args 0 [] ps),
      (Args.bound (Γ := Γ) ps).subst (Subst.append θ xs.toSubst) = xs := fun θ _ xs => by
    rw [← Args.subst_append, Args.bound_subst, Args.bound_subst_toSubst]
  have hR' : ∀ rs : Args 0 [] (con.nestResultParams hI.inst decl.names),
      Terms.Resumed sig names r qs ls ps κ decl.varying (Nest.ofArgs νs) Ss gs
        ((con.fields hI.inst).nest decl.names)
        ((con.fields hI.inst).nestIn (fun _ => none) (Nesting.ofArgs νs))
        ((con.fieldsAt hI.inst hI.levelSubst
          ((as.uniform decl.varying).withVarying (a.varying decl.varying))).typesAt ts)
        ts.terms rs.terms
        (ws.subst (Subst.append (Subst.append (Subst.append σ (a.varying decl.varying).toSubst)
          ts.toSubst) rs.toSubst)) := fun rs => by
    have hR' := Terms.Resumed.subst hR (Subst.append (Subst.append
      (Subst.append σ (a.varying decl.varying).toSubst) ts.toSubst) rs.toSubst)
    rw [hSs, hgs] at hR'
    rw [Terms.subst_rename_of (α := Ren.weakenN _) (fun y => Subst.append_weakenN _ _ y),
      Telescope.typesAt_subst,
      Telescope.subst_rename_of (α := Ren.weakenN _) (fun y => Subst.append_weakenN _ _ y),
      Constructor.fieldsAt_subst, InstanceArgs.boundVarying_subst_append,
      InstanceArgs.subst_id_of hσ, hb,
      Terms.subst_rename_of (α := Ren.weakenN _) (fun y => Subst.append_weakenN _ _ y),
      ← Args.terms_subst, hb, ← Args.terms_subst, hb] at hR'
    exact hR'
  have hne : ∀ ps : List Parameter, Nonempty (Args 0 [] ps) := fun ps => by
    induction ps with
    | nil => exact ⟨.nil⟩
    | cons _ _ ih =>
      obtain ⟨xs⟩ := ih
      exact ⟨.cons (.sort κ) xs⟩
  obtain ⟨rs₀⟩ := hne (con.nestResultParams hI.inst decl.names)
  obtain ⟨rs, hrs⟩ := Telescope.exists_resultTerms_of_resumed
    (v := ⟨κ'.quality, r', ς⟩)
    (ρ := Lifting.ofMotives decl.names qs' ls' ps'
      (hI.varyingTelescope a) a κ'.level χ Cs)
    (Term.recursorAt r' ς χ qs' ls' ps' a κ' Cs us) decl.names hI.levelSubst
    (con.fields hI.inst) _ a.toSubst ts ts (hR' rs₀)
  have hu0 : (Term.ctor T'.name qs' ls' ps'
      (((ac.boundVarying decl.varying).rename (Ren.weakenN _)).rename (Ren.weakenN _))
      con.name ws : Term 0 (((Scope.extend [] decl.varyingParams.length).extend
        (con.params hI.inst).length).extend
          (con.nestResultParams hI.inst decl.names).length)).subst
        (Subst.liftN _ (Subst.liftN _ (Subst.liftN _ σ))) =
      .ctor T'.name qs' ls' ps'
        (((ac.boundVarying decl.varying).rename (Ren.weakenN _)).rename (Ren.weakenN _))
        con.name ws :=
    Term.subst_id_of (Subst.liftN_id_of _ (Subst.liftN_id_of _ (Subst.liftN_id_of _ hσ))) _
  have hv := Term.instantiateTerms₃_subst_append σ (Term.ctor T'.name qs' ls' ps'
      (((ac.boundVarying decl.varying).rename (Ren.weakenN _)).rename (Ren.weakenN _))
      con.name ws) (a.varying decl.varying) ts rs
  rw [hu0] at hv
  have hred : Red sig (.recursor r' ς χ D' qs' ls' ps' a
      (.ctor T'.name qs'' ls'' ps'' as'' con.name ts.terms) κ' Cs us) _ :=
    Red.iota (sig := sig) h.1 hi rfl rfl hI hu hrs
    (by rw [InstanceArgs.varyingTerms_varyingParams]; exact hv) hκ
  refine ⟨rs, _, hrs, ?_, hR' rs⟩
  have e : (Term.ctor T'.name qs' ls' ps'
      (((ac.boundVarying decl.varying).rename (Ren.weakenN _)).rename (Ren.weakenN _))
      con.name ws).subst (Subst.append (Subst.append
        (Subst.append σ (a.varying decl.varying).toSubst) ts.toSubst) rs.toSubst) =
      .ctor T'.name qs' ls' ps' ((ac.uniform decl.varying).withVarying (a.varying decl.varying))
        con.name (ws.subst (Subst.append (Subst.append
          (Subst.append σ (a.varying decl.varying).toSubst) ts.toSubst) rs.toSubst)) := by
    rw [← hargs rs]
    rfl
  exact e ▸ hred

/-- The recursor of a data map into a corecursor, at closed arguments that vary of its instance, has
recursive results on a constructor, and rebuilds it from the resumptions of its fields, which
`Terms.Resumed` gives at the terms of its fields and at their recursive results. -/
theorem Term.Resumed.data_red {names : List Name} {r : Grade} {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} {κ : Universe 0} {Ss : States 0 []}
    {gs : DestructorBranches 0 []} {decl : TypeDeclaration}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} {E : Name} {qs' : List Quality}
    {ls' : List (Level 0)} {ps' : List Grade} {as : InstanceArgs 0 [] decl.scope}
    {νs : List (Nest Name)} {Cs : Motives 0 []} {us : Branches 0 []}
    (h : sig.HasDataType E decl T) (hI : decl.AsMany qs' ls' ps')
    (hus : ∀ c : decl.DataCase,
      us.grades c.i = (c.con.nestResultParams hI.inst decl.names).map Parameter.usage ∧ ∃ ws,
      us.get c.i = some ⟨decl.varyingParams.length, (c.con.params hI.inst).length,
        (c.con.nestResultParams hI.inst decl.names).length,
        .ctor c.T'.name qs' ls' ps'
          (((as.boundVarying decl.varying).rename (Ren.weakenN _)).rename (Ren.weakenN _))
          c.con.name ws⟩)
    (hut : ∀ (c : decl.DataCase) ws,
      us.get c.i = some ⟨decl.varyingParams.length, (c.con.params hI.inst).length,
        (c.con.nestResultParams hI.inst decl.names).length,
        .ctor c.T'.name qs' ls' ps'
          (((as.boundVarying decl.varying).rename (Ren.weakenN _)).rename (Ren.weakenN _))
          c.con.name ws⟩ →
      Terms.Resumed sig names r qs ls ps κ decl.varying ((Nest.ofArgs νs).map .corec)
        (((Ss.rename (Ren.weakenN _)).rename (Ren.weakenN _)).rename (Ren.weakenN _))
        (((gs.rename (Ren.weakenN _)).rename (Ren.weakenN _)).rename (Ren.weakenN _))
        ((c.con.fields hI.inst).nest decl.names)
        (Nest.mapList .corec
          ((c.con.fields hI.inst).nestIn (fun _ => none) (Nesting.ofArgs νs)))
        ((((c.con.fieldsAt hI.inst hI.levelSubst (as.boundVarying decl.varying)).rename
          (Ren.weakenN (c.con.params hI.inst).length)).typesAt (Args.bound _)).rename
          (Ren.weakenN (c.con.nestResultParams hI.inst decl.names).length))
        ((Args.bound (c.con.params hI.inst)).terms.rename (Ren.weakenN _))
        (Args.bound (c.con.nestResultParams hI.inst decl.names)).terms ws)
    {i j : Nat} {T' : DataType decl.sorts decl.grades decl.levels decl.scope}
    {con : Constructor decl.sorts decl.grades decl.levels decl.scope}
    (hi : decl.cases[i]? = some (j, T', con)) (a : InstanceArgs 0 [] decl.scope)
    (ts : Args 0 [] (con.params hI.inst)) {r' ς χ : Grade} {κ' : Universe 0}
    (hκ : κ'.quality = .type) {D' : Name} {qs'' : List Quality} {ls'' : List (Level 0)}
    {ps'' : List Grade} {Δ : Scope} {as'' : InstanceArgs 0 [] Δ} :
    ∃ (rs : Args 0 [] (con.nestResultParams hI.inst decl.names)) (ws : Terms 0 []),
      Constructor.ResultTerms sig ⟨κ'.quality, r', ς⟩ con hI.inst decl.names hI.levelSubst a
        (Lifting.ofMotives decl.names qs' ls' ps'
          (hI.varyingTelescope a) a κ'.level χ Cs)
        (Term.recursorAt r' ς χ qs' ls' ps' a κ' Cs us) ts rs ∧
      Red sig
        (.recursor r' ς χ D' qs' ls' ps' a (.ctor T'.name qs'' ls'' ps'' as'' con.name ts.terms) κ'
          Cs us)
        (.ctor T'.name qs' ls' ps' ((as.uniform decl.varying).withVarying (a.varying decl.varying))
          con.name ws) ∧
      Terms.Resumed sig names r qs ls ps κ decl.varying ((Nest.ofArgs νs).map .corec) Ss gs
        ((con.fields hI.inst).nest decl.names)
        (Nest.mapList .corec
          ((con.fields hI.inst).nestIn (fun _ => none) (Nesting.ofArgs νs)))
        ((con.fieldsAt hI.inst hI.levelSubst
          ((as.uniform decl.varying).withVarying (a.varying decl.varying))).typesAt ts)
        ts.terms rs.terms ws := by
  simp only [Nest.ofArgs_map, ← Telescope.nestIn_corec] at hut ⊢
  exact Term.Resumed.data_map_red h hI hus hut hi a ts hκ

/-! ## Positions of the Equal Instances

A recursive field whose instances at two substitutions `TypeDeclaration.EqualInstances` relates is
at its positions an instance of the block, when only the uniform parameters have positions. -/

/-- A recursive field of a constructor whose instances at two substitutions are related by
`TypeDeclaration.EqualInstances`, at the arguments that vary `b̄₁` and `b̄₂`, is at the first one an
instance of the block at the uniform arguments of `ā₁` and at `b̄₁`, and at its positions the same
instance at the types of the positions, when its nesting is that of the arguments and only the
uniform parameters have positions; the arguments that vary of the instances at the positions are
`b̄₁` and `b̄₂`. -/
theorem TypeDeclaration.EqualInstances.positions_inv {ι : Interpretation} {decl : TypeDeclaration}
    {qs : List Quality} {ps : List Grade} {hqp : Instance.AsMany decl.sorts decl.grades qs ps}
    {ρ : Fin decl.levels → Nat} {as₁ as₂ a₁ a₂ : InstanceArgs 0 [] decl.scope} {names : List Name}
    {κ : Universe 0} {r : Grade} {Ss₁ Ss₂ : States 0 []} {νs : List (Nest Name)}
    (hu : ∀ (e : Scope.Entry) (x : Var decl.scope e), Nesting.ofArgs νs x ≠ .plain →
      x.level < decl.uniformScope.length)
    {marks : Name → Nat → Prop} {Ψ : Scope} {Λ : Nesting Name Ψ} {σ σ' θ₂ θ₂' : Subst 0 [] Ψ}
    (hσ : Subst.PositionsOf names κ r Grade.one Ss₁ Λ σ σ')
    (hθ : Subst.PositionsOf names κ r Grade.one Ss₂ Λ θ₂ θ₂') {B : Term decl.levels Ψ}
    (L : Fin decl.levels → Level 0) (hBμ : B.nest (fun _ => none) @Λ = Nest.ofArgs νs)
    (hBpos : ∀ (e : Scope.Entry) (x : Var Ψ e), Λ x ≠ .plain → Term.Positive marks x B) {D : Name}
    (hP : decl.EqualInstances sig ι hqp ρ as₁ as₂ a₁ a₂ D ((B.substLevels L).subst σ)
      ((B.substLevels L).subst θ₂))
    {Ξ₁ Ξ₂ : Scope} {qs₁ qs₂ : List Quality} {ls₁ ls₂ : List (Level 0)} {ps₁ ps₂ : List Grade}
    {b₁ : InstanceArgs 0 [] (Ξ₁.extend decl.varying)}
    {b₂ : InstanceArgs 0 [] (Ξ₂.extend decl.varying)}
    (hb₁ : Term.LevelEquiv ((B.substLevels L).subst σ') (.inst D qs₁ ls₁ ps₁ b₁))
    (hb₂ : Term.LevelEquiv ((B.substLevels L).subst θ₂') (.inst D qs₂ ls₂ ps₂ b₂)) :
    ∃ bs₁ bs₂ : Args 0 [] decl.varyingParams,
      EqSubst sig ι ((decl.params hqp.inst).atLevels ρ)
        ((a₁.uniform decl.varying).withVarying bs₁).toSubst
        ((a₂.uniform decl.varying).withVarying bs₂).toSubst ∧
      Term.LevelEquiv ((B.substLevels L).subst σ')
        (.inst D qs (List.ofFn fun i => Level.ofNat (ρ i)) ps
          (InstanceArgs.positionsIn names κ r Ss₁ νs
            ((as₁.uniform decl.varying).withVarying bs₁))) ∧
      Term.LevelEquiv ((B.substLevels L).subst σ)
        (.inst D qs (List.ofFn fun i => Level.ofNat (ρ i)) ps
          ((as₁.uniform decl.varying).withVarying bs₁)) ∧
      Args.LevelEquiv bs₁ (b₁.varying decl.varying) ∧
      Args.LevelEquiv bs₂ (b₂.varying decl.varying) := by
  obtain ⟨bs₁, bs₂, hEq, hB₁, hB₂⟩ := hP
  rw [TypeDeclaration.blockInstance_atLevels_toSubst] at hB₁ hB₂
  have e₁ := Term.subst_positionsOf L B hσ hBpos
  have e₂ := Term.subst_positionsOf L B hθ hBpos
  rw [hBμ] at e₁ e₂
  obtain ⟨lsx, ax, hBx, hlsx, haxs⟩ := hB₁.inst_inv_right
  obtain ⟨lsy, ay, hBy, -, hays⟩ := hB₂.inst_inv_right
  rw [hBx, Term.positionsIn_ofArgs_inst] at e₁
  rw [hBy, Term.positionsIn_ofArgs_inst] at e₂
  rw [e₁] at hb₁ ⊢
  rw [e₂] at hb₂
  have hv₁ := Term.LevelEquiv.inst_varying (Δ := decl.uniformScope) (n := decl.varying) hb₁
  have hv₂ := Term.LevelEquiv.inst_varying (Δ := decl.uniformScope) (n := decl.varying) hb₂
  rw [InstanceArgs.varying_positionsIn _ _ _ _ _ _ _ hu] at hv₁ hv₂
  have hbs₁ : Args.LevelEquiv bs₁ (ax.varying decl.varying) :=
    InstanceArgs.varying_withVarying (as₁.uniform decl.varying) bs₁ ▸
      (haxs.symm.split decl.varying).2
  have hbs₂ : Args.LevelEquiv bs₂ (ay.varying decl.varying) :=
    InstanceArgs.varying_withVarying (as₂.uniform decl.varying) bs₂ ▸
      (hays.symm.split decl.varying).2
  exact ⟨bs₁, bs₂, hEq, .inst D qs ps hlsx (InstanceArgs.LevelEquiv.positionsIn names r κ.quality
    (Level.equivalence.refl _) (States.LevelEquiv.refl _) νs haxs), hB₁, hbs₁.trans hv₁,
    hbs₂.trans hv₂⟩

end

end Sic.Core
