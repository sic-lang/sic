module

public import Sic.Core.RunTime.Relation
public import Sic.Core.Soundness.Corecursors
import Sic.Core.Erasure.Renaming
import Sic.Core.Meaning.Judgments
import Sic.Core.RunTime.Monotonicity
import Sic.Core.RunTime.Relation.Computation
import Sic.Core.RunTime.Relation.Corecursors.Erasure
import Sic.Core.RunTime.Relation.Corecursors.Maps
import Sic.Core.RunTime.Relation.DeclaredTypes
import Sic.Core.RunTime.Relation.Levels
import Sic.Core.RunTime.Relation.Observations
import Sic.Core.RunTime.Relation.Recursors.Erasure
import Sic.Core.RunTime.Relation.Substitution
import Sic.Core.RunTime.Subsumption
import Sic.Core.Soundness.Closed
import Sic.Core.Soundness.Corecursors.Nested
import Sic.Core.Soundness.Levels
import Sic.Core.Soundness.Nesting.Positions
import Sic.Core.Soundness.Substitution
import Sic.Core.Syntax.Signature

/-!
# Run Time of the Corecursors

This module states that the corecursors are valid at run time, `(corec)`.
A corecursor is related to the address of the closure of its branches that its erasure allocates, by
coinduction: the relations of `(®_ν)`, joined with the corecursors of the block from states related
to the addresses of such closures, at the instances that the relation of the instances relates to
their own, are consistent with the clauses of `(®_ν)`, since an observation by a destructor whose
grade is used at run time runs its branch, valid at run time at the arguments of the parameters
that vary, the state and the arguments, and gives the observation, or a position that it resumes
into a new closure of the same branches or into a term already built.
The parameters that vary have the grade `0` in the branches: the evaluation binds them to no cell.

The position that the branch of a recursive destructor gives is a constructor of the type of
positions of the prelude, which has no recursive field.
It is a new state, or a term already built.
The packing of a new state unpacks into the nested pairs of its arguments, related to the addresses
that the evaluation unpacks when the grade of the corecursor is used at run time.
Otherwise the entries of the state have grades without use at run time, so that the evaluation does
not read it.
A term already built is related to the address of its field.

ADE have no codata types.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

section

variable {sig : Signature} {ι : Interpretation} {P : Program}

/-! ## Corecursors

A corecursor whose branches are valid at run time is related to the address of the closure of its
branches. -/

/-- The branches of a corecursor whose destructors have a grade used at run time are valid at run
time, at the grades that the usage of `(corec)` premises in the mode `11ᵐ`, in every environment
that binds their scope through a renaming: the premise that the Lean of `(corec)` at run time reads.
-/
def RunValidCorecBranches (sig : Signature) (ι : Interpretation) (P : Program) {Γ : Scope}
    (hΓ : Γ.FirstOrder) (ctx : Context 0 Γ) (decl : TypeDeclaration) (qs : List Quality)
    (ls : List (Level 0)) (ps : List Grade) (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (hl : ls.length = decl.levels)
    (as : InstanceArgs 0 Γ decl.scope) (r : Grade) (Ss : States 0 Γ) (gs : DestructorBranches 0 Γ)
    (δs : Nat → GradeVector Γ.length) : Prop :=
  ∀ i j T' d (ps'' : List Parameter) (S' : Telescope 0 (Γ.extend decl.varyingParams.length) ps'')
    (p q ς : Grade) (ps₁ : List Parameter) (Ξ : Scope) (Θ : Telescope decl.levels Ξ ps₁)
    (B : Term decl.levels (Ξ.extend ps₁.length)) (ψ : ResultOwnership Grade ps₁.length)
    (g : Term 0 (((Γ.extend decl.varyingParams.length).extend ps''.length).extend ps₁.length)),
    decl.codataCases[i]? = some (j, T', d) →
    Ss.get j = some ⟨decl.varyingParams.length, ps'', S'⟩ →
    (hd : (T'.body hqp.inst).Pos d p q ς Ξ Θ B ψ) →
    gs.get i = some ⟨decl.varyingParams.length, ps''.length, ps₁.length, g⟩ →
    p ∉ Mode.oneOne.erased →
    RunValidRen sig ι P (((hΓ.extend _).extend _).extend _)
      (((ctx.append (decl.varyingTelescope hqp.inst (ls.getFin hl) as)).append S').append
        ((Θ.substLevels (ls.getFin hl)).subst
          (hd.obsSubstOf T'.name qs ls ps
            ((as.boundVarying decl.varying).rename (Ren.weakenN ps''.length))
            (Term.corecAt r T'.name qs ls ps (as.boundVarying decl.varying)
              (Ss.rename (Ren.weakenN _)) (gs.rename (Ren.weakenN _)) ps''))))
      ((((δs i).extendParams (Mode.oneOne.grade * r) decl.varyingParams).extendParams
        (Mode.oneOne.grade * r) ps'').extendParams Mode.oneOne.grade ps₁) g
      (Term.branchResult decl.names B
        ((decl.sort hqp.inst).substLevels (ls.getFin hl)) r
        (ψ.constant.getD .unrestrictedUnrestricted)
        (((Ss.rename (Ren.weakenN _)).rename (Ren.weakenN ps''.length)).rename
          (Ren.weakenN ps₁.length))
        ((B.substLevels (ls.getFin hl)).subst (Subst.liftN _
          (hd.obsSubstOf T'.name qs ls ps
            ((as.boundVarying decl.varying).rename (Ren.weakenN ps''.length))
            (Term.corecAt r T'.name qs ls ps (as.boundVarying decl.varying)
              (Ss.rename (Ren.weakenN _)) (gs.rename (Ren.weakenN _)) ps'')))))

/-- The rule `(corec)` at run time, for closed terms. -/
theorem RunsAs.corec (hd : sig.Distinct) {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) (hv : ValidTypeDeclaration sig ι decl) {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (hl : ls.length = decl.levels)
    (hadm : decl.constraint hqp.inst) {Γ : Scope} {hΓ : Γ.FirstOrder}
    {ctx : Context 0 Γ} {as : InstanceArgs 0 Γ decl.scope}
    (has : ValidInstanceArgsΓ sig ι ctx as
      ((decl.params hqp.inst).substLevels (ls.getFin hl)))
    (hpre : decl.HasPositions hqp.inst → sig.HasPrelude)
    (hnq : decl.HasNested hqp.inst → (decl.sort hqp.inst).quality = .type)
    {r : Grade}
    (hres : decl.Resumes (sig.interpret ι) hqp hl r)
    (hagree : sig.ResumedNestsAgree D decl hqp)
    {Ss : States 0 Γ} {gs : DestructorBranches 0 Γ} {δ : GradeVector Γ.length}
    {δs : Nat → GradeVector Γ.length}
    (hSs : ∀ j T', decl.codataTypes[j]? = some T' →
      ∃ (ps'' : List Parameter) (S' : Telescope 0 (Γ.extend decl.varyingParams.length) ps''),
        Ss.get j = some ⟨decl.varyingParams.length, ps'', S'⟩)
    (hgv : CorecBranchesValid sig ι ctx decl qs ls ps hqp hl as r Ss gs)
    (hgr : RunValidCorecBranches sig ι P hΓ ctx decl qs ls ps hqp hl as r Ss gs δs)
    (hδ : ∀ i j T' d (p q ς : Grade) (ps₁ : List Parameter) (Ξ : Scope)
      (Θ : Telescope decl.levels Ξ ps₁) (B : Term decl.levels (Ξ.extend ps₁.length))
      (ψ : ResultOwnership Grade ps₁.length), decl.codataCases[i]? = some (j, T', d) →
      (T'.body hqp.inst).Pos d p q ς Ξ Θ B ψ → δ ≤ᶜ p ·ᶜ δs i)
    (hdata : ∀ i j T' d (p q ς : Grade) (ps₁ : List Parameter) (Ξ : Scope)
      (Θ : Telescope decl.levels Ξ ps₁) (B : Term decl.levels (Ξ.extend ps₁.length))
      (ψ : ResultOwnership Grade ps₁.length), decl.codataCases[i]? = some (j, T', d) →
      (T'.body hqp.inst).Pos d p q ς Ξ Θ B ψ → (sig.resumedNestAt D qs ps i).hasData = true →
      p.run = .zero)
    (hpropd : ∀ {E : Name} {decl' : TypeDeclaration}
      {T'' : CodataType decl'.sorts decl'.grades decl'.levels decl'.scope},
      sig.HasCodataType E decl' T'' → ∀ {I : Instance decl'.sorts decl'.grades},
      decl'.constraint I → ∀ {d : Name} {p q ς : Grade} {ps₁ : List Parameter} {Ξ : Scope}
      {Θ : Telescope decl'.levels Ξ ps₁} {B : Term decl'.levels (Ξ.extend ps₁.length)}
      {ψ : ResultOwnership Grade ps₁.length} (hpos : (T''.body I).Pos d p q ς Ξ Θ B ψ),
      hpos.sort.quality = .prop → p.mode ≠ .oneOne)
    {σ : Subst 0 [] Γ} {H : Heap} {E V : List Nat} (hσ : EqSubst sig ι ctx σ σ)
    (hEV : H.BindsAt δ E V) (hE : RunsAsSubst sig ι P H ctx δ σ V) {j : Nat}
    {T' : CodataType decl.sorts decl.grades decl.levels decl.scope} {ps'' : List Parameter}
    {S' : Telescope 0 (Γ.extend decl.varyingParams.length) ps''}
    (hj : decl.codataTypes[j]? = some T')
    (hS' : Ss.get j = some ⟨decl.varyingParams.length, ps'', S'⟩) {ts : Args 0 [] ps''}
    {bs : List Nat}
    (hts : EqSubst sig ι (Context.empty.append
      (S'.subst (Subst.append σ ((as.subst σ).varying decl.varying).toSubst)))
      ts.toSubst ts.toSubst)
    (hbs : RunsAsArgs sig ι P H (fun l => r * Parameter.grades ps'' l) ts bs
      (S'.subst (Subst.append σ ((as.subst σ).varying decl.varying).toSubst)))
    {m : Nat} {g : TargetRen m Γ.length} {E' : List Nat}
    (hg : ∀ x : Fin Γ.length, δ x ∉ Mode.oneOne.erased →
      ∃ y : Fin m, g x = some y ∧ E'[(y : Nat)]? = E[(x : Nat)]?)
    {a : Nat} (ha : H[a]? = some (.corec m E'
      ((gs.erase sig Mode.oneOne.erased hΓ ((sig.destructorGrades D qs ps).getD [])
        (((sig.resumedNests D qs ps).getD []).map (·.erase fun j =>
          Resumption.ofArity (decide (r ∈ Mode.oneOne.erased)) (some ((Ss.arity j).getD 0))))
        (((sig.destructorArguments D qs ps).getD []).map fun ⟨j, as⟩ =>
          ((Ss.get j).elim [] fun ⟨_, ps, _⟩ => ps.map fun p => ⟨r * p.usage, p.requirement⟩,
            as))).rename g)
      (ps''.map fun p => (r * p.usage).run) (ps''.map (·.requirement.run)) bs)) :
    RunsAs sig ι P H (.corec r T'.name qs ls ps (as.subst σ) ts.terms (Ss.subst σ) (gs.subst σ)) a
      (.inst T'.name qs ls ps (as.subst σ)) := by
  obtain ⟨hdecl, hT, hD⟩ := id h
  have hnd : decl.names.Nodup := hd.nodup hdecl
  have hn := TypeDeclaration.codataTypes_nodup hnd
  have hT' : T' ∈ decl.codataTypes := List.mem_of_getElem? hj
  have hasσ := has.2 σ σ hσ
  let L := ls.getFin hl
  let ρ : Fin decl.levels → Nat := fun i => (L i).closedValue
  let Lρ : Fin decl.levels → Level 0 := fun i => .ofNat (ρ i)
  let I : Instance decl.sorts decl.grades := hqp.inst
  have hw : ∀ D' (a₁ : InstanceArgs 0 [] decl.scope), Computesι sig ι (.inst D' qs ls ps a₁)
      (.inst D' qs ls ps a₁) := fun _ _ => (Whnf.inst ..).computes
  have hEd := decl.instanceRel_indexData (sig := sig) (ι := ι) hqp hl (hv.params I hadm _)
  have hA : ∀ D' {a₁ : InstanceArgs 0 [] decl.scope},
      EqSubst sig ι ((decl.params I).substLevels L) a₁.toSubst a₁.toSubst →
      decl.instanceRel sig ι I ρ D' (.inst D' qs ls ps a₁) (.inst D' qs ls ps a₁) :=
    fun D' _ has₁ => (hEd.isPer D').left (decl.instanceRel_inst hqp hl D' has₁)
  cases hs : (decl.sort I).quality with
  | prop =>
    exact ⟨_, hw _ _, .inl ⟨_, _, levelRel_prop_iff.2
      (hv.codataPropRel_at hd hdecl hqp hl hadm hs hT' hl (Level.ListEquiv.refl _)
        (hA T'.name hasσ))⟩⟩
  | type => ?_
  have hCE : Context.LevelEquiv ((decl.params I).substLevels L) ((decl.params I).atLevels ρ) :=
    Context.substLevels_levelEquiv
      (fun i => Level.equivalence.symm (Level.ofNat_closedValue (L i))) _
  have hlev : ∀ {a₁ a₂ : InstanceArgs 0 [] decl.scope},
      EqSubst sig ι ((decl.params I).substLevels L) a₁.toSubst a₁.toSubst →
      InstanceArgs.LevelEquiv a₁ a₂ →
      EqSubst sig ι ((decl.params I).substLevels L) a₂.toSubst a₂.toSubst :=
    fun h h₁ => EqSubst.levelEquiv hCE.symm (EqSubst.levelEquiv_subst
      (hv.params I hadm ρ) h₁.toSubst h₁.toSubst (EqSubst.levelEquiv hCE h))
  obtain ⟨hS, -, hb, hm⟩ := hv.codataRunPremises hd hdecl hqp hl hadm hs P
  have hU : ∀ T₁ ∈ decl.codataTypes, ∀ {a₁ : InstanceArgs 0 [] decl.scope},
      EqSubst sig ι ((decl.params I).substLevels L) a₁.toSubst a₁.toSubst →
      RunUnivRel sig ι P (decl.sortAt I L).level.closedValue (fun m _ => levelRel sig ι m)
        (.inst T₁.name qs ls ps a₁)
        (CodataType.runBlockRel decl.codataTypes (decl.instanceRel sig ι I ρ)
          (fun X => decl.runDesRelAt sig ι hqp hl P (X.leaf sig ι)) T₁.name
          (.inst T₁.name qs ls ps a₁)) := fun T₁ hT₁ _ has₁ =>
    hv.codataRunUnivRel_at hd hdecl hqp hl hadm hs P hT₁ hl (Level.ListEquiv.refl _)
      (hA T₁.name has₁)
  obtain ⟨grs, hgrs, hgrs'⟩ := hd.destructorGrades h hqp
  let ks : List Resumption := ((sig.resumedNests D qs ps).getD []).map (·.erase fun j =>
    Resumption.ofArity (decide (r ∈ Mode.oneOne.erased)) (some ((Ss.arity j).getD 0)))
  let pss :
      List (List Parameter × Σ ps : List Parameter, ResultOwnership Grade ps.length × Grade) :=
    ((sig.destructorArguments D qs ps).getD []).map fun ⟨j, as⟩ =>
      ((Ss.get j).elim [] fun ⟨_, ps, _⟩ => ps.map fun p => ⟨r * p.usage, p.requirement⟩, as)
  let Ps := gs.erase sig Mode.oneOne.erased hΓ ((sig.destructorGrades D qs ps).getD []) ks pss
  -- A closure of the instance `A` holds a corecursor at closed instance arguments `a₁` whose
  -- instance `E` relates to `A`, and stores any requirements of the entries of its state when `r`
  -- has no use at run time, since no branch reads them.
  let Clo : RunBlockFamily := fun D' A x =>
    ∃ a₁ : InstanceArgs 0 [] decl.scope, decl.instanceRel sig ι I ρ D' (.inst D' qs ls ps a₁) A ∧
      ∃ (j₁ : Nat) (T₁ : CodataType decl.sorts decl.grades decl.levels decl.scope)
        (ps₁ : List Parameter) (S₁ : Telescope 0 (Γ.extend decl.varyingParams.length) ps₁)
        (ts₁ : Args 0 [] ps₁)
        (bs₁ : List Nat) (ϱs₁ : List Multiplicity) (m : Nat) (g : TargetRen m Γ.length)
        (E' : List Nat),
        decl.codataTypes[j₁]? = some T₁ ∧ T₁.name = D' ∧
        Ss.get j₁ = some ⟨decl.varyingParams.length, ps₁, S₁⟩ ∧
        EqSubst sig ι ((decl.params I).substLevels L) a₁.toSubst a₁.toSubst ∧
        InstanceArgs.LevelEquiv (a₁.uniform decl.varying) ((as.subst σ).uniform decl.varying) ∧
        EqSubst sig ι (Context.empty.append
          (S₁.subst (Subst.append σ (a₁.varying decl.varying).toSubst)))
          ts₁.toSubst ts₁.toSubst ∧
        H.Extends x.1 ∧
        RunsAsArgs sig ι P x.1 (fun l => r * Parameter.grades ps₁ l) ts₁ bs₁
          (S₁.subst (Subst.append σ (a₁.varying decl.varying).toSubst)) ∧
        (∀ y : Fin Γ.length, δ y ∉ Mode.oneOne.erased →
          ∃ y' : Fin m, g y = some y' ∧ E'[(y' : Nat)]? = E[(y : Nat)]?) ∧
        x.1[x.2.2]? =
          some (.corec m E' (Ps.rename g) (ps₁.map fun p => (r * p.usage).run) ϱs₁ bs₁) ∧
        ϱs₁.length = ps₁.length ∧ (r ∉ Mode.oneOne.erased → ϱs₁ = ps₁.map (·.requirement.run)) ∧
        x.2.1 = .corec r D' qs ls ps a₁ ts₁.terms (Ss.subst σ) (gs.subst σ)
  have hClo : Clo.Respects (decl.instanceRel sig ι I ρ) := fun D' _ _ hbb _ =>
    exists_congr fun _ => and_congr_left'
      ⟨fun h => (hEd.isPer D').trans h hbb,
        fun h => (hEd.isPer D').trans h ((hEd.isPer D').symm hbb)⟩
  let X : RunBlockFamily := fun D' A x =>
    Family.gfp (decl.instanceRel sig ι I ρ) (CodataType.runBlockStep decl.codataTypes
      fun X => decl.runDesRelAt sig ι hqp hl P (X.leaf sig ι)) D' A x ∨ Clo D' A x
  have hXr : X.Respects (decl.instanceRel sig ι I ρ) := fun D' b b' hbb x =>
    or_congr (Family.gfp_respects D' b b' hbb x) (hClo D' b b' hbb x)
  have hcons : ∀ D' A, decl.instanceRel sig ι I ρ D' A A → ∀ x, Clo D' A x →
      CodataType.runBlockStep decl.codataTypes
        (fun X => decl.runDesRelAt sig ι hqp hl P (X.leaf sig ι)) X D' A x := by
    rintro D' A - ⟨H₁, v, b⟩ ⟨a₁, hAb, j₁, T₁, ps₁, S₁, ts₁, bs₁, ϱs₁, m, g₁, E₁, hj₁, rfl, hS₁,
      has₁, hu₁, hts₁, hH₁, hbs₁, hg₁, hb₁, hϱl, hϱs₁, rfl⟩
    have hT₁ : T₁ ∈ decl.codataTypes := List.mem_of_getElem? hj₁
    have h₀ : sig.HasCodataType T₁.name decl T₁ := ⟨hdecl, hT₁, rfl⟩
    refine ⟨T₁, hT₁, rfl, runCorecRel_mono (fun o b' h' => (hb X hXr T₁ hT₁ _ _ hAb H₁ o b').1 h')
      ⟨_, ⟨r, qs, ls, ps, _, a₁, ts₁.terms, Ss.subst σ, gs.subst σ, rfl, rfl⟩, ?_⟩⟩
    have hSρ : RunDesRel sig ι P ((decl.sort I).atLevels ρ).level.closedValue
        (fun m _ => levelRel sig ι m) T₁.name
        (fun i => ((T₁.body I).nestAt decl.names i).map (X.leaf sig ι))
        ((T₁.body I).substLevels Lρ) a₁.toSubst
        (decl.runDesRelAt sig ι hqp hl P (X.leaf sig ι) T₁ (.inst T₁.name qs ls ps a₁)) := by
      rw [decl.sort_atLevels_closedValue hqp hl]
      exact RunDesRel.atLevels_of_substLevels hd
        (fun _ => Nest.map_rel₃ (fun D' _ _ hB => RunBlockFamily.leaf_levelEquiv _ D' hB) _)
        (hS X hXr T₁ hT₁ ls hl a₁ (hA T₁.name has₁))
    -- The branch of a destructor at the state and arguments equal up to their levels, its type at
    -- the instance `a₁` that the closure observes.
    have key : ∀ {d p q ς ps' Ξ} {Θ : Telescope decl.levels Ξ ps'}
        {B : Term decl.levels (Ξ.extend ps'.length)} {ψ : ResultOwnership Grade ps'.length}
        (hpos : (T₁.body I).Pos d p q ς Ξ Θ B ψ) {ts₂ us₂ : Args 0 [] ps'},
        EqSubst sig ι (Context.empty.append ((Θ.substLevels Lρ).subst
          (hpos.obsSubstOf T₁.name qs ls ps a₁
            (.corec r T₁.name qs ls ps a₁ ts₁.terms (Ss.subst σ) (gs.subst σ)))))
          ts₂.toSubst us₂.toSubst →
        ∃ i g, decl.codataCases[i]? = some (j₁, T₁, d) ∧
          gs.get i = some ⟨decl.varyingParams.length, ps₁.length, ps'.length, g⟩ ∧
          EqSubst sig ι (Context.empty.append ((Θ.substLevels L).subst
            (hpos.obsSubstOf T₁.name qs ls ps
              ((as.boundVarying decl.varying).subst
                (Subst.append σ (a₁.varying decl.varying).toSubst))
              (.corec r T₁.name qs ls ps ((as.boundVarying decl.varying).subst
                  (Subst.append σ (a₁.varying decl.varying).toSubst)) ts₁.terms
                ((Ss.rename (Ren.weakenN decl.varyingParams.length)).subst
                  (Subst.append σ (a₁.varying decl.varying).toSubst))
                ((gs.rename (Ren.weakenN decl.varyingParams.length)).subst
                  (Subst.append σ (a₁.varying decl.varying).toSubst))))))
            ts₂.toSubst us₂.toSubst ∧
          ValidEqTerm₀ sig ι
            (g.subst (Subst.append (Subst.append (Subst.append σ
              (a₁.varying decl.varying).toSubst) ts₁.toSubst) ts₂.toSubst))
            (g.subst (Subst.append (Subst.append (Subst.append σ
              (a₁.varying decl.varying).toSubst) ts₁.toSubst) us₂.toSubst))
            (Term.branchResult decl.names B ((decl.sort I).substLevels L) r
              (ψ.constant.getD .unrestrictedUnrestricted) (Ss.subst σ)
              ((B.substLevels L).subst (Subst.append (hpos.obsSubstOf T₁.name qs ls ps a₁
                (.corec r T₁.name qs ls ps a₁ ts₁.terms (Ss.subst σ) (gs.subst σ)))
                ts₂.toSubst))) := by
      intro d p q ς ps' Ξ Θ B ψ hpos ts₂ us₂ hτ
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 (TypeDeclaration.mem_codataCases_of hj₁ hpos.mem)
      obtain ⟨g, -, hg, -⟩ := hgv.1 i j₁ T₁ d ps₁ S₁ hi hS₁ p q ς ps' Ξ Θ B ψ hpos
      have hθ : Subst.LevelEquiv _ _ :=
        hpos.obsSubstOf_corec_withVarying (ls := ls) r hu₁ ts₁.terms (Ss.subst σ) (gs.subst σ)
      have hτ' := EqSubst.levelEquiv (Context.LevelEquiv.append .empty
        (Telescope.LevelEquiv.subst hθ (Telescope.LevelEquiv.refl _)))
        ((EqSubst.substLevels_iff_atLevels L Θ (Subst.LevelEquiv.refl _)).2 hτ)
      rw [← InstanceArgs.boundVarying_subst_append,
        ← States.subst_rename_weakenN_append σ (a₁.varying decl.varying),
        ← DestructorBranches.subst_rename_weakenN_append σ (a₁.varying decl.varying)] at hτ'
      have hbr := ValidEqTerm₀.corecBranch hpos
        (hgv.2 i j₁ T₁ d ps₁ S₁ p q ς ps' Ξ Θ B ψ g g hi hS₁ hpos hg hg)
        (EqSubst.append_varyingTelescope I L as hσ has₁ hu₁) hts₁ hτ'
      rw [InstanceArgs.boundVarying_subst_append, States.subst_rename_weakenN_append,
        DestructorBranches.subst_rename_weakenN_append] at hbr
      exact ⟨i, g, hi, hg, hτ', hbr.levelEquiv (Term.LevelEquiv.refl _) (Term.LevelEquiv.refl _)
        (Term.LevelEquiv.branchResult _ _ _ _ _ _ (Term.LevelEquiv.subst
          (Subst.LevelEquiv.append hθ.symm (Subst.LevelEquiv.refl _)) (Term.LevelEquiv.refl _)))⟩
    -- A position of the block, at an instance that the closure relates to itself, resumes the
    -- value of a term of its type into a value of the type of the position.
    have hleaf : sig.HasPrelude → RunResumedLeaf sig ι P decl.names r qs ls ps
        ((decl.sort I).substLevels L) (Ss.subst σ) (gs.subst σ) m E₁ (Ps.rename g₁)
        (fun j => Resumption.ofArity (decide (r ∈ Mode.oneOne.erased))
          (some ((Ss.arity j).getD 0))) H₁
        (fun D A₁ A₂ => D ∈ decl.names ∧ ((decl.params I).atLevels ρ).positionRel sig ι
          (fun D => (decl.blockInstance I D (.identity decl.scope)).atLevels ρ) decl.varying
          a₁.toSubst a₁.toSubst D A₁ A₂)
        (X.leaf sig ι) := by
      intro hpre' χ D₃ A A₂ A' x H₄ b' c ψ' hH₄ ⟨hD₃, hPA⟩ hAA hx hrx hψ'
      obtain ⟨T₃, hT₃, rfl⟩ := TypeDeclaration.mem_names_of_codataTypes hT hD₃
      obtain ⟨j₃, hj₃⟩ := List.mem_iff_getElem?.1 hT₃
      obtain ⟨ps₃, S₃, hS₃⟩ := hSs j₃ T₃ hj₃
      have hst : (Ss.subst σ).stateOf decl.names T₃.name =
          some ⟨decl.varyingParams.length, ps₃, S₃.subst (Subst.liftN _ σ), Ss.sorts j₃⟩ := by
        rw [States.stateOf_subst, States.stateOf_of_get hnd hj₃ hS₃]
        rfl
      -- The instance is at a position of the arguments `a₁`.
      obtain ⟨lsb, -, b₁, b₂, rfl, -, hlsb, -, hbb, hub, -⟩ :=
        decl.positionRel_inv_args hqp hl (hv.params I hadm _) hPA
      obtain ⟨lsa, a', rfl, hlsa, haE⟩ := hAA.symm.inst_inv_right
      have has' := hlev (EqSubst.levelEquiv hCE.symm
        ((EqSubst.levelEquiv hCE hbb).left (hv.params I hadm ρ))) haE.symm
      have hEA : ∀ A'', Term.LevelEquiv (.inst T₃.name qs lsb ps b₁) A'' →
          decl.instanceRel sig ι I ρ T₃.name (.inst T₃.name qs ls ps a') A'' := fun A'' hA'' =>
        hEd.levelEquiv _ _ _ _ (hA T₃.name has') ((Term.LevelEquiv.inst _ _ _ hlsb haE).trans hA'')
      have hPA' := Term.LevelEquiv.positionAt decl.names r χ ((decl.sort I).substLevels L).quality
        T₃.name (Level.equivalence.refl ((decl.sort I).substLevels L).level)
        (States.LevelEquiv.refl (Ss.subst σ)) hAA
      replace hx := hx.levelEquiv (Term.LevelEquiv.refl _) (Term.LevelEquiv.refl _) hPA'
      replace hrx := hrx.levelEquiv hd hPA'
      simp only [Term.positionAt, hst, Term.varyingTerms, InstanceArgs.varyingTerms_varyingParams,
        Telescope.instantiateTerms_terms] at hx hrx
      have hk : Resumption.ofArity (decide (r ∈ Mode.oneOne.erased))
          (some ((Ss.arity (decl.names.idxOf T₃.name)).getD 0)) =
          Resumption.ofArity (decide (r ∈ Mode.oneOne.erased)) (some ps₃.length) := by
        simp only [TypeDeclaration.idxOf_codataTypes hnd hj₃, States.arity, hS₃]
        rfl
      simp only [hk]
      obtain ⟨v', H₅, hres, hH₅, hnext | ⟨rfl, hdone⟩⟩ := RunsAs.resume hd hpre' hs hx hrx
        m E₁ (Ps.rename g₁) T₃.name qs ls ps a' (Ss.subst σ) (gs.subst σ) ψ' hψ'
      · obtain ⟨ts₃, bs₃, ϱs₃, hred', hτ₃, hbs₃, rfl, hϱs₃, rfl⟩ := hnext
        rw [Telescope.subst_liftN_subst₀_closed] at hτ₃ hbs₃
        refine ⟨_, _, hres, hH₅, fun H'' hH'' y hy A'' hA'' => ?_⟩
        simp only [Term.observed, hst, InstanceArgs.varyingTerms_varyingParams,
          Telescope.instantiateTerms_terms] at hy
        exact ⟨_, (hy _).2 ⟨hred', .corec _ _ _ _ _ _ _ _ _⟩, .inr ⟨a', hEA A'' hA'', j₃, T₃,
          ps₃, S₃, ts₃, bs₃, ϱs₃, m, g₁, E₁, hj₃, rfl, hS₃, has',
          ((InstanceArgs.LevelEquiv.split decl.varying haE).1.trans hub).trans hu₁, hτ₃,
          hH₁.trans (hH₄.trans (hH₅.trans hH'')),
          hbs₃.mono hd ((List.prefix_append _ _).trans hH''), hg₁, hH''.getElem? (by simp),
          hϱs₃.1, hϱs₃.2, rfl⟩⟩
      · refine ⟨_, _, hres, hH₅, fun H'' hH'' y hy A'' hA'' => ?_⟩
        simp only [Term.observed, hst, InstanceArgs.varyingTerms_varyingParams,
          Telescope.instantiateTerms_terms] at hy
        have h₁ := ((RunsAs.congr_computes hy).2 (hdone.mono hd hH'')).levelEquiv hd
          (Term.LevelEquiv.inst _ _ _ (hlsa.trans hlsb.symm) (InstanceArgs.LevelEquiv.refl _))
        exact RunRel.computed_mono
          (fun v b' h' => .inl ((Family.gfp_respects T₃.name _ _ (hEA A'' hA'') _).1 h'))
          (RunFieldRel.of_runsAs hd (.univ (hU T₃ hT₃ has')) (hw _ _) h₁)
    -- The instances at the positions are types of the sort of the block.
    have hPosV : ∀ D' ∈ decl.names, ∀ B₁ B₂, ((decl.params I).atLevels ρ).positionRel sig ι
        (fun D => (decl.blockInstance I D (.identity decl.scope)).atLevels ρ) decl.varying
        a₁.toSubst a₁.toSubst D' B₁ B₂ →
        ValidEqTerm₀ sig ι B₁ B₂ (.sort ((decl.sort I).atLevels ρ)) := by
      intro D' hD' B₁ B₂ hPB
      obtain ⟨T₃, hT₃, rfl⟩ := TypeDeclaration.mem_names_of_codataTypes hT hD'
      obtain ⟨ls₁', ls₂', b₁, b₂, rfl, rfl, hls₁, hls₂, hbb, -, -⟩ :=
        decl.positionRel_inv_args hqp hl (hv.params I hadm _) hPB
      exact (ValidEqTerm₀.codataInst hd ⟨hdecl, hT₃, rfl⟩ hv hqp hl hadm hbb).levelEquiv
        (.inst _ _ _ hls₁ (InstanceArgs.LevelEquiv.refl _))
        (.inst _ _ _ hls₂ (InstanceArgs.LevelEquiv.refl _))
        (.sort _ (Level.subst_equiv
          (fun i => Level.equivalence.symm (Level.ofNat_closedValue (L i))) _))
    refine RunDesRel.of_obs hd Lρ hPosV (T₁.body I)
      (hv.destructorsAtClosedLevels hqp hl hadm has₁ T₁ hT₁) hSρ ?_ ?_
    · -- The corecursor is valid in the meaning, so that its observations are equal.
      intro d p q ς ps' Ξ Θ B ψ hpos ts₂ us₂ hτ _ _
      have hSs₂ : ∀ j T', decl.codataTypes[j]? = some T' →
          ∃ (ps'' : List Parameter)
            (S₁' S₂' : Telescope 0 (Γ.extend decl.varyingParams.length) ps''),
            Ss.get j = some ⟨decl.varyingParams.length, ps'', S₁'⟩ ∧
            Ss.get j = some ⟨decl.varyingParams.length, ps'', S₂'⟩ := fun j T' hj => by
        obtain ⟨ps'', S', hS'⟩ := hSs j T' hj
        exact ⟨ps'', S', S', hS', hS'⟩
      have hc := ValidEqTerm₀.corecStates hd hdecl hv hqp hl hadm hpre hnq hres hSs₂ hgv hσ
        hj₁ hS₁ has₁ hu₁ hts₁
      have ho := (ValidEqTerm₀.obs hd h₀ hv hqp hl hadm hpos has₁ hc
        ((EqSubst.substLevels_iff_atLevels L Θ (Subst.LevelEquiv.refl _)).2 hτ)).1
      rw [Term.observation_subst_args, Term.observation_subst_args]
      rw [Term.instantiate_eq_subst, Term.subst_append] at ho
      exact ho.levelEquiv (Term.LevelEquiv.refl _) (Term.LevelEquiv.refl _)
        (Term.closedValues_levelEquiv L B (Subst.LevelEquiv.refl _))
    · intro d p q ς ps' Ξ Θ B ψ hpos i' hpr hi' H₂ hH₂ ts₂ bs₂ hτ hbs₂ hrec hnp hcty R hR ϖ₀
      obtain ⟨i, g, hi, hg, hτ', hb⟩ := key hpos hτ
      obtain rfl : i' = i :=
        Option.some.inj (hi'.symm.trans (hd.destructorCase_of_codataCases hdecl hi))
      have hθ : Subst.LevelEquiv _ _ :=
        hpos.obsSubstOf_corec_withVarying (ls := ls) r hu₁ ts₁.terms (Ss.subst σ) (gs.subst σ)
      have hbs₂' := RunsAsArgs.levelEquiv hd
        (Telescope.LevelEquiv.subst hθ (Telescope.LevelEquiv.refl _))
        (RunsAsArgs.levelEquiv hd (Θ.closedValues_levelEquiv L (Subst.LevelEquiv.refl _)).symm
          hbs₂)
      rw [← InstanceArgs.boundVarying_subst_append,
        ← States.subst_rename_weakenN_append σ (a₁.varying decl.varying),
        ← DestructorBranches.subst_rename_weakenN_append σ (a₁.varying decl.varying)] at hbs₂'
      have hpg : ((sig.destructorGrades D qs ps).getD [])[i']? = some p := by
        rw [hgrs]
        exact hgrs' i' j₁ T₁ d hi p (hpos.grade (hd.destructors_nodup h₀))
      have hget :=
        DestructorBranches.get_erase (sig := sig) Mode.oneOne.erased hΓ gs _ ks pss hg hpg
      simp only [hpr, ↓reduceIte] at hget
      have hpss : (pss.drop i').headD ([], ResultOwnership.noArguments) =
          (ps₁.map fun p => ⟨r * p.usage, p.requirement⟩, ⟨ps', ψ, ς⟩) :=
        List.headD_drop (by
          simp [pss, hd.destructorArguments h hqp, hi, hS₁]
          rw [hpos.arguments (hd.destructors_nodup h₀)]
          rfl)
      rw [hpss, Mode.grade_odot_of_not_erased p hpr, ResultOwnership.toArity_self] at hget
      have hπ₁ : ∀ j : Fin ps₁.length, ∃ π₁,
          (ps₁.map fun p => (r * p.usage).run)[(j : Nat)]? = some π₁ ∧
          π₁ ≤ ((ps₁.map fun p => (⟨r * p.usage, p.requirement⟩ : Parameter))[(j : Nat)]?.map
            fun q => (Grade.one * q.usage).run).getD .omega := fun j =>
        ⟨_, List.getElem?_eq_getElem (by simp), by
          simp only [List.getElem?_map, List.getElem?_eq_getElem j.2, Option.map_some,
            Option.getD_some, List.getElem_map, Grade.modality.semiring.one_mul]
          exact Multiplicity.le_refl' _⟩
      have hπ₂ : ∀ j : Fin ps'.length, ∃ π₂,
          (ps'.map (·.usage.run))[(j : Nat)]? = some π₂ ∧
          π₂ ≤ (ps'[(j : Nat)]?.map
            fun q => (Grade.one * q.usage).run).getD .omega := fun j =>
        ⟨_, List.getElem?_eq_getElem (by simp), by
          simp only [List.getElem?_eq_getElem j.2, Option.map_some,
            Option.getD_some, List.getElem_map, Grade.modality.semiring.one_mul]
          exact Multiplicity.le_refl' _⟩
      have hϱ₁ : ∀ j : Fin ps₁.length, ∃ ϱ₁, ϱs₁[(j : Nat)]? = some ϱ₁ ∧
          ((ps₁.map fun p => (⟨r * p.usage, p.requirement⟩ : Parameter))[(j : Nat)]?.map
            (·.requirement.run)).getD .omega *
          ((ps₁.map fun p => (⟨r * p.usage, p.requirement⟩ : Parameter))[(j : Nat)]?.map
            fun q => (Grade.one * q.usage).run).getD .omega ≤
          ϱ₁ * ((ps₁.map fun p => (⟨r * p.usage, p.requirement⟩ : Parameter))[(j : Nat)]?.map
            fun q => (Grade.one * q.usage).run).getD .omega := fun j => by
        obtain ⟨ϱ₁, hϱ₁⟩ : ∃ ϱ₁, ϱs₁[(j : Nat)]? = some ϱ₁ :=
          ⟨_, List.getElem?_eq_getElem (by rw [hϱl]; exact j.2)⟩
        refine ⟨ϱ₁, hϱ₁, ?_⟩
        simp only [List.getElem?_map, List.getElem?_eq_getElem j.2, Option.map_some,
          Option.getD_some, Grade.modality.semiring.one_mul]
        by_cases hr : r ∈ Mode.oneOne.erased
        · rw [(Mode.erased_values.1 _).1 ((by decide : ∀ r u : Grade, r ∈ Mode.oneOne.erased →
            r * u ∈ Mode.oneOne.erased) r _ hr)]
          exact (by decide : ∀ π π' : Multiplicity, π * .zero ≤ π' * .zero) _ _
        · rw [hϱs₁ hr, List.getElem?_map, List.getElem?_eq_getElem j.2] at hϱ₁
          cases hϱ₁
          exact Multiplicity.le_refl' _
      have hϱ₂ : ∀ j : Fin ps'.length, ∃ ϱ₂, (ps'.map (·.requirement.run))[(j : Nat)]? = some ϱ₂ ∧
          (ps'[(j : Nat)]?.map (·.requirement.run)).getD .omega ≤ ϱ₂ := fun j =>
        ⟨_, List.getElem?_eq_getElem (by simp), by
          simp only [List.getElem?_eq_getElem j.2, Option.map_some, Option.getD_some,
            List.getElem_map]
          exact Multiplicity.le_refl' _⟩
      have result_ownership_constant : (ψ.map Grade.run).constant.getD .omega ≤
          (ψ.constant.getD .unrestrictedUnrestricted).run := by
        simp only [ResultOwnership.map]
        cases ψ.constant <;> exact Multiplicity.le_refl' _
      -- The scope of the branch binds the parameters that vary, the state and the arguments, at
      -- the arguments `a₁` that vary, after the variables of the corecursor.
      let σv : Subst 0 [] (Γ.extend decl.varyingParams.length) :=
        Subst.append σ (a₁.varying decl.varying).toSubst
      have hc := fun (a' : Scope.Entry) (x : Var Ξ a') =>
        hpos.obsSubstOf_corecAt σv r T₁.name qs ls ps (as.boundVarying decl.varying)
          (Ss.rename (Ren.weakenN _)) (gs.rename (Ren.weakenN _)) ts₁
          (InstanceArgs.toSubst_rename_subst_append σv _ ts₁) x
      have hσv : EqSubst sig ι (ctx.append (decl.varyingTelescope I L as)) σv σv :=
        EqSubst.append_varyingTelescope I L as hσ has₁ hu₁
      have hEq := (EqSubst.append_append_iff
        ((ctx.append (decl.varyingTelescope I L as)).append S₁) _ _ _ _ _).2
        ⟨(EqSubst.append_append_iff _ S₁ _ _ _ _).2 ⟨hσv, hts₁⟩,
          by rw [Telescope.subst_subst_of (fun x => hc _ x)]; exact hτ'⟩
      have hδc : ∀ x, δs i' x ∉ Mode.oneOne.erased → δ x ∉ Mode.oneOne.erased := fun x hx =>
        (by decide : ∀ c p u : Grade, c ≤ p * u → p ∉ Mode.oneOne.erased →
          u ∉ Mode.oneOne.erased → c ∉ Mode.oneOne.erased) _ _ _
          (hδ i' j₁ T₁ d p q ς ps' Ξ Θ B ψ hi hpos x) hpr hx
      have hδi : RunsAsSubst sig ι P H₂ ctx (δs i') σ V :=
        RunsAsSubst.of_counted ctx hδc (hE.mono hd (hH₁.trans hH₂))
      let zs : List Nat := List.replicate decl.varyingParams.length 0
      have hvar : RunsAsArgs sig ι P H₂
          (fun l => (Mode.oneOne.grade * r) * Parameter.grades decl.varyingParams l)
          (a₁.varying decl.varying) zs ((decl.varyingTelescope I L as).subst σ) :=
        RunsAsArgs.of_erased _ zs _
          (fun l _ _ => Parameter.grades_varyingParams_erased decl _ l) (List.length_replicate ..)
      have hbs₁' : RunsAsArgs sig ι P H₂
          (fun l => (Mode.oneOne.grade * r) * Parameter.grades ps₁ l) ts₁ bs₁ (S₁.subst σv) :=
        RunsAsArgs.of_counted (fun l h' => (by decide : ∀ r u : Grade,
          (Mode.oneOne.grade * r) * u ∉ Mode.oneOne.erased → r * u ∉ Mode.oneOne.erased) r _ h')
          (hbs₁.mono hd hH₂)
      have hbs₂'' := RunsAsArgs.of_counted (g' := fun l => Mode.oneOne.grade *
        Parameter.grades ps' l) (fun l h' => (by decide : ∀ u : Grade,
          Mode.oneOne.grade * u ∉ Mode.oneOne.erased → u ∉ Mode.oneOne.erased) _ h') hbs₂'
      have hσr := RunsAsSubst.append ((ctx.append (decl.varyingTelescope I L as)).append S₁) _
        (RunsAsSubst.append _ S₁ (RunsAsSubst.append ctx _ hδi hvar) hbs₁')
        (by rw [Telescope.subst_subst_of (fun x => hc _ x)]; exact hbs₂'')
      have hbr := hgr i' j₁ T₁ d ps₁ S₁ p q ς ps' Ξ Θ B ψ g hi hS₁ hpos hg hpr
      rw [GradeVector.extendParams_eq_extendGrades, GradeVector.extendParams_eq_extendGrades,
        GradeVector.extendParams_eq_extendGrades] at hbr
      let πs₁ : Fin ps₁.length → Multiplicity := fun j =>
        ((ps₁.map fun p => (⟨r * p.usage, p.requirement⟩ : Parameter))[(j : Nat)]?.map
          fun q => (Grade.one * q.usage).run).getD .omega
      let πs₂ : Fin ps'.length → Multiplicity := fun j =>
        (ps'[(j : Nat)]?.map fun q => (Grade.one * q.usage).run).getD .omega
      have hlen₁ := RunsAsArgs.length hbs₁
      have hlen₂ := RunsAsArgs.length hbs₂
      have hlen : ((List.ofFn πs₁ ++ List.ofFn πs₂).map (ϖ₀ * ·)).length =
          (bs₁ ++ bs₂).length := by
        simp only [List.length_map, List.length_append, List.length_ofFn, hlen₁, hlen₂]
      let H₂' := H₂.bind ((List.ofFn πs₁ ++ List.ofFn πs₂).map (ϖ₀ * ·)) (bs₁ ++ bs₂)
      have hH₂' : H₂.Extends H₂' := List.prefix_append _ _
      -- The cells of the state and of the arguments, then no cell for the parameters that vary,
      -- whose grade `0` the erasure does not keep.
      let cs₁ := List.range' H₂.length bs₁.length
      let cs₂ := List.range' (H₂.length + bs₁.length) bs₂.length
      let Lb := (List.range' H₂.length (bs₁ ++ bs₂).length).reverse
      have hLb : Lb = cs₂.reverse ++ cs₁.reverse := by
        simp only [Lb, cs₁, cs₂, List.length_append, ← List.range'_append_1, List.reverse_append]
      obtain ⟨hB₁, hB₂⟩ := Heap.Binds.of_append (List.length_range' ..) (by
        have h' := Heap.binds_bind H₂ hlen
        rwa [List.length_append, ← List.range'_append_1] at h')
      have hEVb : H₂'.BindsAt ((((δs i').extendGrades (fun l => (Mode.oneOne.grade * r) *
            Parameter.grades decl.varyingParams l) decl.varyingParams).extendGrades
            (fun l => (Mode.oneOne.grade * r) * Parameter.grades ps₁ l) ps₁).extendGrades
            (fun l => Mode.oneOne.grade * Parameter.grades ps' l) ps')
          (cs₂.reverse ++ (cs₁.reverse ++ (zs.reverse ++ E)))
          (bs₂.reverse ++ (bs₁.reverse ++ (zs.reverse ++ V))) :=
        (((((hEV.of_counted hδc).mono (hH₁.trans hH₂)).mono hH₂').extendGrades (cs := zs) (bs := zs)
        (List.length_replicate ..) (List.length_replicate ..)
        (fun l _ _ _ _ h' =>
          (h' (Parameter.grades_varyingParams_erased decl _ l)).elim)).extendGrades
        (cs := cs₁) ((List.length_range' ..).trans hlen₁) hlen₁
        (fun _ _ _ hc hb _ => hB₁.cell hc hb)).extendGrades
        (cs := cs₂) ((List.length_range' ..).trans hlen₂) hlen₂
        (fun _ _ _ hc hb _ => hB₂.cell hc hb)
      rw [← List.append_assoc, ← hLb] at hEVb
      have hcast := Scope.length_extend_extend (Γ.extend decl.varyingParams.length) ps₁.length
        ps'.length
      have hLl : Lb.length = ps₁.length + ps'.length := by
        simp only [Lb, List.length_reverse, List.length_range', List.length_append, hlen₁, hlen₂]
      obtain ⟨w₀, H₃, tr, hev, hH₃, hrun⟩ := hbr ϖ₀ _ H₂' _ _ hEq hEVb (hσr.mono hd hH₂')
        (fun x => TargetRen.lift (fun y => (TargetRen.drop Γ decl.varyingParams.length y).bind g₁)
          (ps₁.length + ps'.length) (Fin.cast hcast x))
        (Lb ++ E₁) (fun x hx => by
          refine TargetRen.getElem?_lift (u := fun y =>
              (δs i').extendGrades (fun l => (Mode.oneOne.grade * r) *
                Parameter.grades decl.varyingParams l) decl.varyingParams y ∉ Mode.oneOne.erased)
            (fun y hy => TargetRen.getElem?_drop_bind (u := fun z => δ z ∉ Mode.oneOne.erased)
              hg₁ zs.reverse (by simp [zs]) (u' := fun z => (δs i').extendGrades
                (fun l => (Mode.oneOne.grade * r) * Parameter.grades decl.varyingParams l)
                decl.varyingParams z ∉ Mode.oneOne.erased)
              (fun z hz => Nat.le_of_not_lt fun h' => hz (by
                rw [GradeVector.extendGrades_lt _ _ _ z h']
                exact Parameter.grades_varyingParams_erased decl _ _))
              (fun z hz => hδc z (by rwa [GradeVector.extendGrades_addNat] at hz)) y hy)
            Lb hLl (u' := fun y => (((δs i').extendGrades (fun l => (Mode.oneOne.grade * r) *
              Parameter.grades decl.varyingParams l) decl.varyingParams).extendGrades
              (fun l => (Mode.oneOne.grade * r) * Parameter.grades ps₁ l) ps₁).extendGrades
              (fun l => Mode.oneOne.grade * Parameter.grades ps' l) ps' (Fin.cast hcast.symm y) ∉
                Mode.oneOne.erased) (fun y hy => ?_)
            (Fin.cast hcast x) hx
          have e : Fin.cast hcast.symm (y.addNat (ps₁.length + ps'.length)) =
              (((y.addNat ps₁.length).cast (Scope.length_extend _ ps₁.length).symm).addNat
                ps'.length).cast (Scope.length_extend _ ps'.length).symm :=
            Fin.ext (by simp only [Fin.val_cast, Fin.val_addNat]; omega)
          rwa [e, GradeVector.extendGrades_addNat, GradeVector.extendGrades_addNat] at hy)
      have hev' : Eval P ϖ₀ H₂' (Lb ++ E₁) ((((Scope.length_extend_extend
          (Γ.extend decl.varyingParams.length) ps₁.length ps'.length) ▸
          g.erase sig Mode.oneOne.erased (((hΓ.extend _).extend _).extend _)).rename
          ((TargetRen.drop Γ decl.varyingParams.length).lift (ps₁.length + ps'.length))).rename
          (g₁.lift (ps₁.length + ps'.length))) w₀ H₃ tr := by
        rw [Target.rename_rename, TargetRen.lift_comp, Target.rename_cast]
        exact hev
      have hTba : Term.LevelEquiv
          ((B.substLevels L).subst (Subst.append (hpos.obsSubstOf T₁.name qs ls ps
            (((as.subst σ).uniform decl.varying).withVarying (a₁.varying decl.varying))
            (.corec r T₁.name qs ls ps
              (((as.subst σ).uniform decl.varying).withVarying (a₁.varying decl.varying))
              ts₁.terms (Ss.subst σ) (gs.subst σ))) ts₂.toSubst))
          ((B.substLevels L).subst (Subst.append (hpos.obsSubstOf T₁.name qs ls ps a₁
            (.corec r T₁.name qs ls ps a₁ ts₁.terms (Ss.subst σ) (gs.subst σ))) ts₂.toSubst)) :=
        Term.LevelEquiv.subst (Subst.LevelEquiv.append hθ.symm (Subst.LevelEquiv.refl _))
          (Term.LevelEquiv.refl _)
      rw [Term.branchResult_corecAt, InstanceArgs.boundVarying_subst_append,
        States.subst_rename_weakenN_append, DestructorBranches.subst_rename_weakenN_append] at hrun
      replace hrun := hrun.levelEquiv hd (Term.LevelEquiv.branchResult _ _ _ _ _ _ hTba)
      have hclo : H₂[b]? =
          some (.corec m E₁ (Ps.rename g₁) (ps₁.map fun p => (r * p.usage).run) ϱs₁ bs₁) :=
        hH₂.getElem? hb₁
      have hsd : hpos.sort.quality = .type := by
        cases hsd : hpos.sort.quality with
        | type => rfl
        | prop =>
          exact absurd ((by decide : ∀ p : Grade, p ∉ Mode.oneOne.erased → p.mode = .oneOne) p
            hpr) (hpropd h₀ hadm hpos hsd)
      obtain ⟨w, hw⟩ := hres hj₁ hpos (Subst.append (hpos.obsSubstOf T₁.name qs ls ps a₁
          (.corec r T₁.name qs ls ps a₁ ts₁.terms (Ss.subst σ) (gs.subst σ))) ts₂.toSubst)
        (Ss.subst σ) (gs.subst σ) (g.subst (Subst.append (Subst.append (Subst.append σ
          (a₁.varying decl.varying).toSubst) ts₁.toSubst) ts₂.toSubst))
      have hred := Red.beta_corec (ι := ι) hd h₀ hqp hl hi hpos hsd hg σ ts₁ ts₂
        (D' := T₁.name) (qs' := qs) (ls' := ls) (ps'' := ps) (as' := a₁) (hw := hw)
      rw [Term.observation_subst_args]
      obtain ⟨sig', hrn⟩ := hd.resumedNestCase h hqp hi hpos
      generalize hmaps : Signature.resumedMaps sig' = maps at hrn
      have hks : ks.getD i' .none = (B.resumedNest maps decl.names ResumedNesting.plain).erase
          fun j => Resumption.ofArity (decide (r ∈ Mode.oneOne.erased))
            (some ((Ss.arity j).getD 0)) := by
        simp only [ks, List.getD_eq_getElem?_getD, List.getElem?_map, hrn, Option.map_some,
          Option.getD_some]
      cases hbn : B.blockName decl.names with
      | none =>
        cases hpl : B.blockNest decl.names with
        | direct D' => exact absurd ((Term.blockNest_eq_direct B).1 hpl) (by rw [hbn]; nofun)
        | inst νs =>
          have hν : (T₁.body I).nestAt decl.names hpos.index = .inst νs := by
            rw [hpos.nestAt_index, hpl]
          have hpre' : sig.HasPrelude := hpre ⟨j₁, T₁, hpos.index, hj₁, by
            rw [hν]
            nofun⟩
          rw [hks] at hget
          rw [hpl] at hw
          simp only [Term.branchResult, hpl] at hb hrun
          -- The resumed nesting of the destructor agrees with the nesting of its result.
          have hag := hagree hi hpos (ls.getFin hl) (Subst.append
            (hpos.obsSubstOf T₁.name qs ls ps a₁
              (.corec r T₁.name qs ls ps a₁ ts₁.terms (Ss.subst σ) (gs.subst σ))) ts₂.toSubst)
            (fun x => nomatch x)
          rw [Term.subst_id_of (Γ := []) (fun x => nomatch x), hpl] at hag
          simp only [Signature.resumedNestAt, List.getD_eq_getElem?_getD, hrn,
            Option.getD_some] at hag
          have hnd : (B.resumedNest maps decl.names ResumedNesting.plain).hasData = false := by
            have hdi := hdata i' j₁ T₁ d p q ς ps' Ξ Θ B ψ hi hpos
            simp only [Signature.resumedNestAt, List.getD_eq_getElem?_getD, hrn,
              Option.getD_some] at hdi
            cases hx : (B.resumedNest maps decl.names ResumedNesting.plain).hasData with
            | false => rfl
            | true =>
              exact ((by decide : ∀ p : Grade, p ∉ Mode.oneOne.erased → p.run ≠ .zero) p hpr
                (hdi hx)).elim
          have hall : Nest.All (· ∈ decl.names) (Nest.inst νs) :=
            hpl ▸ Term.blockNest_all decl.names B
          have hBL := Term.closedValues_levelEquiv L B (Subst.LevelEquiv.refl (Subst.append
            (hpos.obsSubstOf T₁.name qs ls ps a₁
              (.corec r T₁.name qs ls ps a₁ ts₁.terms (Ss.subst σ) (gs.subst σ))) ts₂.toSubst))
          have hPB := Term.LevelEquiv.positionsIn decl.names r
            (ψ.constant.getD .unrestrictedUnrestricted) ((decl.sort I).substLevels L).quality
            (Level.equivalence.refl ((decl.sort I).substLevels L).level)
            (States.LevelEquiv.refl (Ss.subst σ)) (.inst νs) hBL
          obtain ⟨v, H₄, hres, -, hR'⟩ := RunNestRel.resumed hd hpropd (hleaf hpre') (hR νs hν)
            (fun _ => hcty νs hν hsd)
            (Nest.rel_map (r := fun D Y => Y = X.leaf sig ι D) (f := X.leaf sig ι)
              (fun _ => rfl) _)
            ((hnp νs hν).restrict hall) hBL.symm hag hnd hw
            (hb.levelEquiv (Term.LevelEquiv.refl _) (Term.LevelEquiv.refl _) hPB)
            (hH₂.trans (hH₂'.trans hH₃)) (hrun.levelEquiv hd hPB) (ψ.map Grade.run)
            result_ownership_constant
          refine ⟨v, H₄, tr, .beta hclo
            (by rw [TargetCorecBranches.get_rename, hget]; rfl) hlen₁ hlen₂ hπ₁ hπ₂ hϱ₁ hϱ₂ rfl
            (Multiplicity.le_refl' _) hev' hres, fun h0 => ?_,
            fun _ _ => hR' _ (List.prefix_refl _) _ fun z => Computesι.red_iff hd hred,
            fun D' hD' => ?_⟩
          · exact nomatch hν.symm.trans h0
          · exact nomatch hν.symm.trans hD'
        | plain =>
          have hk : ks.getD i' .none = .none := by
            have hX := Term.resumedNest_plain_isPlain (names := decl.names)
              (hmaps ▸ Signature.resumedMaps_isPlain sig') B
            rw [hpl] at hX
            rw [hks]
            generalize B.resumedNest maps decl.names ResumedNesting.plain = X at hX
            cases X <;> first | rfl | cases hX
          rw [hk] at hget
          rw [hpl] at hw
          cases hw
          simp only [Term.branchResult, hpl, Term.positionsIn] at hrun
          refine ⟨w₀, H₃, tr, .beta hclo
            (by rw [TargetCorecBranches.get_rename, hget]; rfl) hlen₁ hlen₂ hπ₁ hπ₂ hϱ₁ hϱ₂ rfl
            (Multiplicity.le_refl' _) hev' .none,
            fun _ => ?_,
            fun νs hνs => (by rw [hpos.nestAt_index, hpl] at hνs; cases hνs),
            fun D' hD' => ?_⟩
          · exact ((RunsAs.redStar_iff hd (.step hred (.refl _))).2 hrun).levelEquiv hd
              (Term.closedValues_levelEquiv L B (Subst.LevelEquiv.refl _))
          · have hY := (Destructors.nestAt_eq_direct _ _).1 hD'
            rw [hpos.recursionAt_index, hbn] at hY
            cases hY
      | some D₃ =>
        have hr₃ : (T₁.body I).recursionAt decl.names hpos.index = some D₃ := by
          rw [hpos.recursionAt_index]
          exact hbn
        have hpre' : sig.HasPrelude := hpre ⟨j₁, T₁, hpos.index, hj₁, by
          rw [hpos.nestAt_index, (Term.blockNest_eq_direct B).2 hbn]
          nofun⟩
        rw [(Term.blockNest_eq_direct B).2 hbn] at hw
        cases hw
        rw [hks, Term.resumedNest_of_blockName hbn] at hget
        simp only [Term.branchResult, (Term.blockNest_eq_direct B).2 hbn, Term.positionsIn]
          at hb hrun
        have hBL := Term.closedValues_levelEquiv L B (Subst.LevelEquiv.refl (Subst.append
          (hpos.obsSubstOf T₁.name qs ls ps a₁
            (.corec r T₁.name qs ls ps a₁ ts₁.terms (Ss.subst σ) (gs.subst σ))) ts₂.toSubst))
        have hPB := Term.LevelEquiv.positionAt decl.names r
          (ψ.constant.getD .unrestrictedUnrestricted) ((decl.sort I).substLevels L).quality D₃
          (Level.equivalence.refl ((decl.sort I).substLevels L).level)
          (States.LevelEquiv.refl (Ss.subst σ)) hBL
        obtain ⟨v, H₄, hres, -, hQ⟩ := hleaf hpre' _ D₃ _ _ _ _ H₃ w₀ (ψ.map Grade.run)
          (hH₂.trans (hH₂'.trans hH₃))
          ⟨Term.blockName_mem hbn, hrec D₃ ((Destructors.nestAt_eq_direct _ _).2 hr₃)⟩ hBL.symm
          (hb.levelEquiv (Term.LevelEquiv.refl _) (Term.LevelEquiv.refl _) hPB)
          (hrun.levelEquiv hd hPB) result_ownership_constant
        refine ⟨v, H₄, tr, .beta hclo
          (by rw [TargetCorecBranches.get_rename, hget]; rfl) hlen₁ hlen₂ hπ₁ hπ₂ hϱ₁ hϱ₂ rfl
          (Multiplicity.le_refl' _) hev' hres, fun hr0 => ?_, fun νs hνs => ?_, fun D' hD' => ?_⟩
        · exact nomatch ((Destructors.nestAt_eq_direct _ _).2 hr₃).symm.trans hr0
        · exact nomatch ((Destructors.nestAt_eq_direct _ _).2 hr₃).symm.trans hνs
        obtain rfl : D' = D₃ :=
          Option.some.inj (((Destructors.nestAt_eq_direct _ _).1 hD').symm.trans hr₃)
        exact hQ _ (List.prefix_refl _) _ fun z => Computesι.red_iff hd hred
  exact ⟨_, hw _ _, .inr ⟨_, .univ _ (levelRel_run_iff.2 (hU T' hT' hasσ)), _,
    (Whnf.corec ..).computes, Family.gfp_coind hEd.isPer hm hClo hcons (hA T'.name hasσ)
      ⟨as.subst σ, hA T'.name hasσ, j, T', ps'', S', ts, bs, _, m, g, E', hj, rfl, hS', hasσ,
        InstanceArgs.LevelEquiv.refl _, hts, List.prefix_refl _, hbs, hg, ha, List.length_map ..,
        fun _ => rfl, rfl⟩⟩⟩

/-- The rule `(corec)` at run time. -/
theorem RunValidRen.corec (hd : sig.Distinct) {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) (hv : ValidTypeDeclaration sig ι decl) {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (hl : ls.length = decl.levels)
    (hadm : decl.constraint hqp.inst) {Γ : Scope} {hΓ : Γ.FirstOrder}
    {ctx : Context 0 Γ} {as : InstanceArgs 0 Γ decl.scope}
    (has : ValidInstanceArgsΓ sig ι ctx as
      ((decl.params hqp.inst).substLevels (ls.getFin hl)))
    (hpre : decl.HasPositions hqp.inst → sig.HasPrelude)
    (hnq : decl.HasNested hqp.inst → (decl.sort hqp.inst).quality = .type)
    {r : Grade}
    (hres : decl.Resumes (sig.interpret ι) hqp hl r)
    (hagree : sig.ResumedNestsAgree D decl hqp)
    {Ss : States 0 Γ} {gs : DestructorBranches 0 Γ} {γ δ : GradeVector Γ.length}
    {δs : Nat → GradeVector Γ.length} {h' : Nat} {ps' : List Parameter}
    {S : Telescope 0 (Γ.extend decl.varyingParams.length) ps'} {ss : Args 0 Γ ps'}
    (hh : decl.codataTypes[h']? = some T)
    (hS : Ss.get h' = some ⟨decl.varyingParams.length, ps', S⟩)
    (hss : ValidArgsΓ sig ι ctx ss (S.subst₀ (as.varying decl.varying).toSubst₀))
    (hssr : r ∉ Mode.oneOne.erased →
      RunValidArgsRen sig ι P hΓ ctx γ ss (S.subst₀ (as.varying decl.varying).toSubst₀))
    (hSs : ∀ j T', decl.codataTypes[j]? = some T' →
      ∃ (ps'' : List Parameter) (S' : Telescope 0 (Γ.extend decl.varyingParams.length) ps''),
        Ss.get j = some ⟨decl.varyingParams.length, ps'', S'⟩)
    (hgv : CorecBranchesValid sig ι ctx decl qs ls ps hqp hl as r Ss gs)
    (hgr : RunValidCorecBranches sig ι P hΓ ctx decl qs ls ps hqp hl as r Ss gs δs)
    (hδ : ∀ i j T' d (p q ς : Grade) (ps₁ : List Parameter) (Ξ : Scope)
      (Θ : Telescope decl.levels Ξ ps₁) (B : Term decl.levels (Ξ.extend ps₁.length))
      (ψ : ResultOwnership Grade ps₁.length), decl.codataCases[i]? = some (j, T', d) →
      (T'.body hqp.inst).Pos d p q ς Ξ Θ B ψ → δ ≤ᶜ p ·ᶜ δs i)
    (hdata : ∀ i j T' d (p q ς : Grade) (ps₁ : List Parameter) (Ξ : Scope)
      (Θ : Telescope decl.levels Ξ ps₁) (B : Term decl.levels (Ξ.extend ps₁.length))
      (ψ : ResultOwnership Grade ps₁.length), decl.codataCases[i]? = some (j, T', d) →
      (T'.body hqp.inst).Pos d p q ς Ξ Θ B ψ → (sig.resumedNestAt D qs ps i).hasData = true →
      p.run = .zero)
    (hpropd : ∀ {E : Name} {decl' : TypeDeclaration}
      {T'' : CodataType decl'.sorts decl'.grades decl'.levels decl'.scope},
      sig.HasCodataType E decl' T'' → ∀ {I : Instance decl'.sorts decl'.grades},
      decl'.constraint I → ∀ {d : Name} {p q ς : Grade} {ps₁ : List Parameter} {Ξ : Scope}
      {Θ : Telescope decl'.levels Ξ ps₁} {B : Term decl'.levels (Ξ.extend ps₁.length)}
      {ψ : ResultOwnership Grade ps₁.length} (hpos : (T''.body I).Pos d p q ς Ξ Θ B ψ),
      hpos.sort.quality = .prop → p.mode ≠ .oneOne) :
    RunValidRen sig ι P hΓ ctx ((r ·ᶜ γ) +ᶜ δ) (.corec r D qs ls ps as ss.terms Ss gs)
      (.inst D qs ls ps as) := by
  intro ϖ₀ σ H E V hσ hEV hE _ g E' hg
  obtain ⟨hdecl, hT, rfl⟩ := id h
  have hS₀ := Mode.erasesUncounted .oneOne
  have hδc : ∀ x, δ x ∉ Mode.oneOne.erased → ((r ·ᶜ γ) +ᶜ δ) x ∉ Mode.oneOne.erased :=
    fun x h h' => h (hS₀.add _ _ (by rw [Grade.modality.semiring.add_comm]; exact h'))
  have hEδ : RunsAsSubst sig ι P H ctx δ σ V := RunsAsSubst.of_counted ctx hδc hE
  have eS : ((S.subst₀ (as.varying decl.varying).toSubst₀).subst σ) =
      S.subst (Subst.append σ ((as.subst σ).varying decl.varying).toSubst) := by
    rw [Telescope.subst_subst₀_toSubst₀, ← InstanceArgs.varying_subst,
      Telescope.subst_liftN_subst₀_closed]
  have hst : (((sig.position T.name).bind Ss.get).elim [] fun ⟨_, ps, _⟩ =>
      ps.map fun p => (⟨r * p.usage, p.requirement⟩ : Parameter)) =
      ps'.map fun p => ⟨r * p.usage, p.requirement⟩ := by
    rw [hd.position h hh, Option.bind_some, hS]
    rfl
  obtain ⟨bs, H', tr, hev, hH', hbs⟩ : ∃ bs H' tr, EvalAll P ϖ₀ H E'
      ((ss.terms.erase sig Mode.oneOne.erased hΓ
        (ps'.map fun p => ⟨r * p.usage, p.requirement⟩)).rename g) bs H' tr ∧
      H.Extends H' ∧
      RunsAsArgs sig ι P H' (fun l => r * Parameter.grades ps' l) (ss.subst σ) bs
        ((S.subst₀ (as.varying decl.varying).toSubst₀).subst σ) := by
    by_cases hr : r ∈ Mode.oneOne.erased
    · have hrS := (by decide : ∀ r u : Grade, r ∈ Mode.oneOne.erased → r * u ∈ Mode.oneOne.erased)
        r
      obtain ⟨bs, H', hev, hH', hl⟩ := Args.evalAll_erased (sig := sig) (P := P)
        Mode.oneOne.erased hΓ g ϖ₀ E' ss (ps'.map fun p => ⟨r * p.usage, p.requirement⟩)
          (fun u hu => by
            obtain ⟨u', -, rfl⟩ := List.mem_map.1 hu
            exact hrS u'.usage hr) H
      exact ⟨bs, H', [], hev, hH', RunsAsArgs.of_erased (ss.subst σ) bs _
        (fun _ _ _ => hrS _ hr) hl⟩
    · have hγc : ∀ x, γ x ∉ Mode.oneOne.erased → ((r ·ᶜ γ) +ᶜ δ) x ∉ Mode.oneOne.erased :=
        fun x h h' => h ((by decide : ∀ r u : Grade, r ∉ Mode.oneOne.erased →
          r * u ∈ Mode.oneOne.erased → u ∈ Mode.oneOne.erased) r _ hr (hS₀.add _ _ h'))
      have hEγ : RunsAsSubst sig ι P H ctx γ σ V := RunsAsSubst.of_counted ctx hγc hE
      obtain ⟨bs, H', tr, hev, hH', hrs⟩ := hssr hr (ϖ₀ * r.run) σ H E V hσ (hEV.of_counted hγc)
        hEγ g E' fun x hx => hg x (hγc x hx)
      refine ⟨bs, H', tr, ?_, hH', RunsAsArgs.of_counted (fun l h' => (by decide : ∀ r u : Grade,
        r * u ∉ Mode.oneOne.erased → u ∉ Mode.oneOne.erased) r _ h') hrs⟩
      exact Terms.evalAll_erase_mul_of_not_erased hΓ hr g _ _ hev
  refine ⟨H'.length, H' ++ [.corec _ E' ((gs.erase sig Mode.oneOne.erased hΓ
    ((sig.destructorGrades T.name qs ps).getD []) (((sig.resumedNests T.name qs ps).getD []).map
      (·.erase fun j => Resumption.ofArity (decide (r ∈ Mode.oneOne.erased))
        (some ((Ss.arity j).getD 0))))
    (((sig.destructorArguments T.name qs ps).getD []).map fun ⟨j, as⟩ =>
      ((Ss.get j).elim [] fun ⟨_, ps, _⟩ => ps.map fun p => ⟨r * p.usage, p.requirement⟩,
        as))).rename g)
    (ps'.map fun p => (r * p.usage).run) (ps'.map (·.requirement.run)) bs], tr, ?_,
    hH'.trans (List.prefix_append _ _), ?_⟩
  · have hev' := Eval.corec (Ps := (gs.erase sig Mode.oneOne.erased hΓ
      ((sig.destructorGrades T.name qs ps).getD []) (((sig.resumedNests T.name qs ps).getD []).map
        (·.erase fun j => Resumption.ofArity (decide (r ∈ Mode.oneOne.erased))
          (some ((Ss.arity j).getD 0))))
      (((sig.destructorArguments T.name qs ps).getD []).map fun ⟨j, as⟩ =>
        ((Ss.get j).elim [] fun ⟨_, ps, _⟩ => ps.map fun p => ⟨r * p.usage, p.requirement⟩,
          as))).rename g) hev
    rw [Targets.multiplicities_rename, Targets.requirements_rename,
      Args.multiplicities_erase_map sig Mode.oneOne.erased hΓ (r * ·) ss,
      Args.requirements_erase_map sig Mode.oneOne.erased hΓ (r * ·) ss] at hev'
    rw [Term.erase, hst]
    exact hev'
  · rw [Term.corec_subst]
    rw [eS] at hbs
    exact RunsAs.corec hd h hv hqp hl hadm has hpre hnq hres hagree hSs hgv hgr hδ hdata hpropd
      hσ
      (((hEV.of_counted hδc).mono hH').mono (List.prefix_append _ _))
      ((hEδ.mono hd hH').mono hd (List.prefix_append _ _)) hh hS (eS ▸ hss.2 σ σ hσ)
      (hbs.mono hd (List.prefix_append _ _)) (fun x hx => hg x (hδc x hx)) (by simp)

end

end Sic.Core
