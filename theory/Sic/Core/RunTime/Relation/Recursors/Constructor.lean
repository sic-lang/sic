module

public import Sic.Core.Lifting.Extension
public import Sic.Core.RunTime.Relation.Recursors.Results
public import Sic.Core.Soundness.Recursors.Premises
import Sic.Core.Erasure.Fields
import Sic.Core.Meaning.Uniqueness
import Sic.Core.Results.Existence
import Sic.Core.Results.Substitution
import Sic.Core.RunTime.Monotonicity
import Sic.Core.RunTime.Relation.Computation
import Sic.Core.RunTime.Relation.DeclaredTypes
import Sic.Core.RunTime.Relation.Recursors.Erasure
import Sic.Core.RunTime.Relation.Substitution
import Sic.Core.RunTime.Subsumption
import Sic.Core.Shape.Results.Fields
import Sic.Core.Soundness.Closed
import Sic.Core.Soundness.Recursors
import Sic.Core.Soundness.Recursors.Results
import Sic.Core.Soundness.Substitution
import Sic.Core.Syntax.Signature
import Sic.Core.Usage.Absence

/-!
# Constructors at Run Time

This module states that the erasure of a recursor eliminates the address of a constructor of a type
of a block by the branch of its case, as both cases of the recursors at run time do.

ADE have no declared types.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {sig : Signature} {ι : Interpretation} {P : Program}

theorem Terms.RecRel.of_diag {Q Q' : Name → TermRel} :
    (rs : List (Option Name)) → {ts : Terms 0 []} →
      (∀ D, some D ∈ rs → ∀ t, Q D t t → Q' D t t) → Terms.RecRel Q rs ts ts →
        Terms.RecRel Q' rs ts ts
  | some D :: rs, .cons _ _, h, hqs =>
    ⟨h D (List.mem_cons_self ..) _ hqs.1,
      Terms.RecRel.of_diag rs (fun D hD => h D (List.mem_cons_of_mem _ hD)) hqs.2⟩
  | none :: rs, .cons _ _, h, hs =>
    Terms.RecRel.of_diag (Q := Q) rs (fun D hD => h D (List.mem_cons_of_mem _ hD)) hs
  | [], _, _, _ | some _ :: _, .nil, _, _ | none :: _, .nil, _, _ => trivial

/-! ## Branches

The branches of a recursor are valid at run time, and the relation of run time of a recursor takes
them as a premise, with those of its meaning. -/

section

variable {Γ : Scope} {hΓ : Γ.FirstOrder} {ctx : Context 0 Γ} {decl : TypeDeclaration} {D : Name}
  {T : DataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
  {ls : List (Level 0)} {ps : List Grade} {hqp : Instance.AsMany decl.sorts decl.grades qs ps}
  {hl : ls.length = decl.levels}
  {as : InstanceArgs 0 Γ decl.scope} {r ς χ' : Grade} {Cs : Motives 0 Γ} {us : Branches 0 Γ}
  {δ : GradeVector Γ.length} {δs : Nat → GradeVector Γ.length} {gs : Nat → Nat → Grade}
  {κ : Universe 0}

/-- The branches of a recursor are valid at run time, at the grades that the usage of `(rec)`
premises in the mode `11ᵐ`, in every environment that binds their scope through a renaming. -/
def RunValidBranches (sig : Signature) (ι : Interpretation) (P : Program) (hΓ : Γ.FirstOrder)
    (ctx : Context 0 Γ) (decl : TypeDeclaration) (qs : List Quality) (ls : List (Level 0))
    (ps : List Grade) (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (hl : ls.length = decl.levels)
    (as : InstanceArgs 0 Γ decl.scope) (r : Grade) (Cs : Motives 0 Γ)
    (us : Branches 0 Γ) (δs : Nat → GradeVector Γ.length) (gs : Nat → Nat → Grade)
    (Rs : (con : Constructor decl.sorts decl.grades decl.levels decl.scope) →
      Telescope 0 ((Γ.extend decl.varyingParams.length).extend (con.params hqp.inst).length)
        (con.nestResultParams hqp.inst decl.names)) : Prop :=
  ∀ i j T' con C' u, decl.cases[i]? = some (j, T', con) →
    Cs.get j = some ⟨decl.varyingParams.length, C'⟩ →
    us.get i = some ⟨decl.varyingParams.length, (con.params hqp.inst).length,
      (con.nestResultParams hqp.inst decl.names).length, u⟩ →
    RunValidRen sig ι P (((hΓ.extend _).extend _).extend _)
      (((ctx.append (decl.varyingTelescope hqp.inst (ls.getFin hl) as)).append
        (con.fieldsAt hqp.inst (ls.getFin hl) (as.boundVarying decl.varying))).append (Rs con))
      ((((δs i).extendParams (Mode.oneOne.grade * r) decl.varyingParams).extendGrades (gs i)
        (con.params hqp.inst)).extendResults
        (Telescope.resultGrades ((con.fields hqp.inst).nest decl.names) (us.grades i))
        ((con.fields hqp.inst).nest decl.names)
        (con.params hqp.inst)) u
      ((C'.atCtor T'.name qs ls ps (as.boundVarying decl.varying) con.name
        (con.params hqp.inst)).rename (Ren.weakenN _))

/-- The premises `hRs`, `hctx`, `hsorts`, `hrec`, `hg` and `hδ` of the relation of run time of a
recursor, `(rec▶)`, in the meaning at levels without variables.
The premises on the motives and on the branches are those of `ValidRecursorPremises`, and the
validity of the branches at run time is `RunValidBranches`. -/
structure RunRecursorPremises (sig : Signature) (ι : Interpretation) (ctx : Context 0 Γ)
    (decl : TypeDeclaration) (qs : List Quality) (ls : List (Level 0)) (ps : List Grade)
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl : ls.length = decl.levels)
    (as : InstanceArgs 0 Γ decl.scope) (r ς χ' : Grade) (κ : Universe 0) (Cs : Motives 0 Γ)
    (us : Branches 0 Γ) (δ : GradeVector Γ.length) (δs : Nat → GradeVector Γ.length)
    (gs : Nat → Nat → Grade)
    (Rs : (con : Constructor decl.sorts decl.grades decl.levels decl.scope) →
      Telescope 0 ((Γ.extend decl.varyingParams.length).extend (con.params hqp.inst).length)
        (con.nestResultParams hqp.inst decl.names))
    (πs : Nat → List Grade) : Prop where
  /-- `hRs`: the recursive results of each constructor have the types `Rs`, at the grades `πs`. -/
  results : ∀ i j T' con, decl.cases[i]? = some (j, T', con) →
    Constructor.ResultTypes sig ⟨κ.quality, r, ς⟩ con hqp.inst decl.names
      (ls.getFin hl) (as.boundVarying decl.varying)
      (decl.motivesLifting hqp.inst qs ls ps hl as κ.level χ' Cs) (Rs con) (πs i)
  /-- `hctx`: the context of each branch, extended by the parameters that vary, the fields and the
  recursive results, is meaningful. -/
  contexts : ∀ (i : Nat) j T' con, decl.cases[i]? = some (j, T', con) →
    ValidCtx₀ sig ι (((ctx.append (decl.varyingTelescope hqp.inst (ls.getFin hl) as)).append
      (con.fieldsAt hqp.inst (ls.getFin hl) (as.boundVarying decl.varying))).append (Rs con))
  /-- `hsorts`: the recursive results have sorts at the equal substitutions of the parameters that
  vary and of the fields. -/
  sorts : ∀ (i : Nat) j T' con, decl.cases[i]? = some (j, T', con) → ∀ θ,
    EqSubst sig ι ((ctx.append (decl.varyingTelescope hqp.inst (ls.getFin hl) as)).append
      (con.fieldsAt hqp.inst (ls.getFin hl) (as.boundVarying decl.varying))) θ θ →
    Telescope.ValidSorts₀ sig ι ((Rs con).subst θ)
  /-- `hrec`: the recursors on equal terms of two instances of the block that the relation between
  the instances relates, at the uniform arguments of the recursor, are equal terms of the motive at
  the first one. -/
  recursor : ∀ j T' C', decl.dataTypes[j]? = some T' →
    Cs.get j = some ⟨decl.varyingParams.length, C'⟩ → ∀ σ, EqSubst sig ι ctx σ σ →
    ∀ bs₁ bs₂ : Args 0 [] decl.varyingParams,
    decl.instanceRel sig ι hqp.inst (fun i => (ls.getFin hl i).closedValue) T'.name
      (.inst T'.name qs ls ps (((as.subst σ).uniform decl.varying).withVarying bs₁))
      (.inst T'.name qs ls ps (((as.subst σ).uniform decl.varying).withVarying bs₂)) →
    ∀ t₁ t₂, ValidEqTerm₀ sig ι t₁ t₂
      (.inst T'.name qs ls ps (((as.subst σ).uniform decl.varying).withVarying bs₁)) →
    ValidEqTerm₀ sig ι
      (.recursor r ς χ' T'.name qs ls ps (((as.subst σ).uniform decl.varying).withVarying bs₁)
        t₁ κ (Cs.subst σ) (us.subst σ))
      (.recursor r ς χ' T'.name qs ls ps (((as.subst σ).uniform decl.varying).withVarying bs₂)
        t₂ κ (Cs.subst σ) (us.subst σ))
      ((C'.subst (Subst.lift (Subst.append σ bs₁.toSubst))).subst₀ (Subst₀.single t₁))
  /-- `hg`: the grade of each field, and those of the recursive results, bound the use of the
  recursor. -/
  grades : ∀ i j T' con l (p : Parameter), decl.cases[i]? = some (j, T', con) →
    (con.params hqp.inst)[l]? = some p →
    r * p.usage ≤ gs i l +
      (Telescope.resultGrades ((con.fields hqp.inst).nest decl.names)
        (List.zipWith (· * ·) (us.grades i) (πs i)) l) * r
  /-- `hδ`: the grades `δs` of each branch, with those of its recursive results, bound `δ`. -/
  bound : ∀ i j T' con, decl.cases[i]? = some (j, T', con) →
    δ ≤ᶜ δs i +ᶜ Telescope.resultSum
      (Telescope.resultGrades ((con.fields hqp.inst).nest decl.names)
        (List.zipWith (· * ·) (us.grades i) (πs i)))
      ((con.fields hqp.inst).nest decl.names) ·ᶜ δ

/-! ## Motives of a Block

The motives that give a motive to each data type of a block give one to each of its names, at the
index of the name. -/

theorem Motives.get_idxOf (hT : T ∈ decl.dataTypes) (hnd : decl.names.Nodup)
    (hCs : ∀ j T', decl.dataTypes[j]? = some T' →
      ∃ C', Cs.get j = some ⟨decl.varyingParams.length, C'⟩) {D' : Name}
    (hD' : D' ∈ decl.names) :
    ∃ C, Cs.get (decl.names.idxOf D') = some ⟨decl.varyingParams.length, C⟩ := by
  obtain ⟨T', hT', rfl⟩ := TypeDeclaration.mem_names_of_dataTypes hT hD'
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hT'
  rw [TypeDeclaration.idxOf_dataTypes hnd hj]
  exact hCs j T' hj

theorem Motives.get_subst_idxOf (hT : T ∈ decl.dataTypes) (hnd : decl.names.Nodup)
    (hCs : ∀ j T', decl.dataTypes[j]? = some T' →
      ∃ C', Cs.get j = some ⟨decl.varyingParams.length, C'⟩)
    (σ : Subst 0 [] Γ) {D' : Name} (hD' : D' ∈ decl.names) {C}
    (hC : (Cs.subst σ).get (decl.names.idxOf D') = some ⟨decl.varyingParams.length, C⟩) :
    ∃ j T' C', decl.dataTypes[j]? = some T' ∧ T'.name = D' ∧
      Cs.get j = some ⟨decl.varyingParams.length, C'⟩ ∧
      C = C'.subst (Subst.liftN 1 (Subst.liftN decl.varyingParams.length σ)) := by
  obtain ⟨T', hT', rfl⟩ := TypeDeclaration.mem_names_of_dataTypes hT hD'
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hT'
  obtain ⟨C', hC'⟩ := hCs j T' hj
  rw [TypeDeclaration.idxOf_dataTypes hnd hj, Motives.get_subst σ hC'] at hC
  cases hC
  exact ⟨j, T', C', hj, rfl, hC', rfl⟩

/-! ## Elimination of a Constructor

A recursor on a term that computes to a constructor runs the branch of its case, at the arguments
that vary of the instance of the constructor, at its fields and at its recursive results. -/

/-- A recursor at an instance of the support of the relation between the instances, at the uniform
arguments of the recursor, runs as the recursor on the value of its term does. -/
theorem RunsAs.recursor_of_redStar (hd : sig.Distinct) (hv : ValidTypeDeclaration sig ι decl)
    (hadm : decl.constraint hqp.inst)
    (hprem : ValidRecursorPremises sig ι ctx decl qs ls ps hqp hl as Cs us κ)
    (hrec : ∀ j T' C', decl.dataTypes[j]? = some T' →
      Cs.get j = some ⟨decl.varyingParams.length, C'⟩ → ∀ σ, EqSubst sig ι ctx σ σ →
      ∀ bs₁ bs₂ : Args 0 [] decl.varyingParams,
      decl.instanceRel sig ι hqp.inst (fun i => (ls.getFin hl i).closedValue) T'.name
        (.inst T'.name qs ls ps (((as.subst σ).uniform decl.varying).withVarying bs₁))
        (.inst T'.name qs ls ps (((as.subst σ).uniform decl.varying).withVarying bs₂)) →
      ∀ t₁ t₂, ValidEqTerm₀ sig ι t₁ t₂
        (.inst T'.name qs ls ps (((as.subst σ).uniform decl.varying).withVarying bs₁)) →
      ValidEqTerm₀ sig ι
        (.recursor r ς χ' T'.name qs ls ps (((as.subst σ).uniform decl.varying).withVarying bs₁)
          t₁ κ (Cs.subst σ) (us.subst σ))
        (.recursor r ς χ' T'.name qs ls ps (((as.subst σ).uniform decl.varying).withVarying bs₂)
          t₂ κ (Cs.subst σ) (us.subst σ))
        ((C'.subst (Subst.lift (Subst.append σ bs₁.toSubst))).subst₀ (Subst₀.single t₁)))
    {σ : Subst 0 [] Γ} (hσ : EqSubst sig ι ctx σ σ) {bs : Args 0 [] decl.varyingParams} {j : Nat}
    {T' : DataType decl.sorts decl.grades decl.levels decl.scope}
    {C' : Term 0 ((Γ.extend decl.varyingParams.length).extend 1)}
    (hj : decl.dataTypes[j]? = some T') (hCj : Cs.get j = some ⟨decl.varyingParams.length, C'⟩)
    (hb : decl.instanceRel sig ι hqp.inst (fun i => (ls.getFin hl i).closedValue) T'.name
      (.inst T'.name qs ls ps (((as.subst σ).uniform decl.varying).withVarying bs))
      (.inst T'.name qs ls ps (((as.subst σ).uniform decl.varying).withVarying bs)))
    {t v : Term 0 []} (htv : RedStar (sig.interpret ι) t v)
    (hvt : ValidTerm₀ sig ι t
      (.inst T'.name qs ls ps (((as.subst σ).uniform decl.varying).withVarying bs)))
    {H : Heap} {b : Nat}
    (hrun : RunsAs sig ι P H
      (.recursor r ς χ' T'.name qs ls ps (((as.subst σ).uniform decl.varying).withVarying bs) v κ
        (Cs.subst σ) (us.subst σ)) b
      ((C'.subst (Subst.lift (Subst.append σ bs.toSubst))).subst₀ (Subst₀.single v))) :
    RunsAs sig ι P H
      (.recursor r ς χ' T'.name qs ls ps (((as.subst σ).uniform decl.varying).withVarying bs) t κ
        (Cs.subst σ) (us.subst σ)) b
      ((C'.subst (Subst.lift (Subst.append σ bs.toSubst))).subst₀ (Subst₀.single t)) := by
  cases hq : κ.quality
  · have hvv := (ValidEqTerm₀.redStar_iff hd htv).1 hvt
    have hrv := hrec j T' C' hj hCj σ hσ bs bs hb v v (hvv.trans hvv.symm)
    have hmot := (hprem.motive hv hadm hσ hj hCj bs hb hvv).1
    exact (RunsAs.redStar_iff hd (RedStar.recursor htv hq)).2 (hrun.conv hd hrv.2 hmot.2)
  · exact .of_computesToProp ((hprem.motive hv hadm hσ hj hCj bs hb hvt).2 hq)

/-- A recursor on a constructor at an instance of the support of the relation between the
instances, at the uniform arguments of the recursor, whose address holds the constructor of its
case, evaluates by its branch to an address related to the recursor at its motive, when the fields
are related to their addresses and the recursive results evaluate to addresses related to them. -/
theorem RunsAs.recursor_ctor (hd : sig.Distinct) (hord : sig.LiftsInOrder)
    (h : sig.HasDataType D decl T)
    (hv : ValidTypeDeclaration sig ι decl) (hadm : decl.constraint hqp.inst)
    (hprem : ValidRecursorPremises sig ι ctx decl qs ls ps hqp hl as Cs us κ)
    {Rs : (con : Constructor decl.sorts decl.grades decl.levels decl.scope) →
      Telescope 0 ((Γ.extend decl.varyingParams.length).extend (con.params hqp.inst).length)
        (con.nestResultParams hqp.inst decl.names)} {πs : Nat → List Grade}
    (hrp : RunRecursorPremises sig ι ctx decl qs ls ps hqp hl as r ς χ' κ Cs us δ δs gs Rs πs)
    (husr : RunValidBranches sig ι P hΓ ctx decl qs ls ps hqp hl as r Cs us δs gs Rs)
    (hs : (decl.sort hqp.inst).quality = .type) {σ : Subst 0 [] Γ} {H : Heap}
    {E V : List Nat} (hσ : EqSubst sig ι ctx σ σ) (hEV : H.BindsAt δ E V)
    (hE : RunsAsSubst sig ι P H ctx δ σ V) {m : Nat} (g : TargetRen m Γ.length) (E' : List Nat)
    (hgE : ∀ x : Fin Γ.length, δ x ∉ Mode.oneOne.erased →
      ∃ y : Fin m, g x = some y ∧ E'[(y : Nat)]? = E[(x : Nat)]?)
    {i j : Nat} {T' : DataType decl.sorts decl.grades decl.levels decl.scope}
    {con : Constructor decl.sorts decl.grades decl.levels decl.scope}
    (hj : decl.dataTypes[j]? = some T') (hcon : con ∈ T'.constructors)
    (hi : decl.cases[i]? = some (j, T', con)) {a : InstanceArgs 0 [] decl.scope}
    (hu : a.uniform decl.varying = (as.subst σ).uniform decl.varying)
    (hA : decl.instanceRel sig ι hqp.inst (fun i => (ls.getFin hl i).closedValue) T'.name
      (.inst T'.name qs ls ps a) (.inst T'.name qs ls ps a))
    {fs : Terms 0 []} {w : Term 0 []} (hw : w.IsCtor T'.name con.name fs)
    (hwv : ValidTerm₀ sig ι w (.inst T'.name qs ls ps a)) {H' : Heap}
    (hH' : H.Extends H') (ϖ₀ : Multiplicity) {c₀ : Nat} {πv ϱv : List Multiplicity}
    {bs : List Nat} (hc₀ : H'[c₀]? = some (.ctor i πv ϱv bs))
    (hπv : ∀ (l : Nat) (p : Parameter), (con.params hqp.inst)[l]? = some p →
      ∃ π₀, πv[l]? = some π₀ ∧ r.run * π₀ ≤ r.run * p.usage.run)
    (hκv : ∀ (l : Nat) (p : Parameter), (con.params hqp.inst)[l]? = some p →
      ∃ π₀ ϱ₀, πv[l]? = some π₀ ∧ ϱv[l]? = some ϱ₀ ∧
        (p.requirement * (r * p.usage)).run ≤ ϱ₀ * (r.run * π₀))
    {ϱ : Multiplicity}
    (hϱv : ∀ l D', (con.fields hqp.inst).recursionAt decl.names l = some D' →
      ∃ π₀ ϱ₀, πv[l]? = some π₀ ∧ ϱv[l]? = some ϱ₀ ∧
        (r.run * π₀ ≠ .zero → ϱ ≤ ϱ₀ * (r.run * π₀)))
    (hϱ0 : r.run = .zero → ϱ = .omega)
    (hfr : ∀ ts : Args 0 [] (con.params hqp.inst), ts.terms = fs →
      EqSubst sig ι (Context.empty.append (con.fieldsAt hqp.inst (ls.getFin hl) a)) ts.toSubst
        ts.toSubst →
      RunsAsArgs sig ι P H' (gs i) ts bs (con.fieldsAt hqp.inst (ls.getFin hl) a) ∧
      Terms.RecAt
        (fun D' A t b => ∀ (e A' : Term 0 []) (mr : Lifting.Result 0),
          Term.NestedResult sig ⟨κ.quality, r, ς⟩
            (Lifting.ofMotives decl.names qs ls ps
              (decl.varyingTelescope hqp.inst (ls.getFin hl) (as.subst σ)) (as.subst σ) κ.level χ'
              (Cs.subst σ))
            (Term.recursorAt r ς χ' qs ls ps (as.subst σ) κ (Cs.subst σ) (us.subst σ))
            (.direct D') A t e →
          Term.Lifts sig ⟨κ.quality, r, ς⟩
            (Lifting.ofMotives decl.names qs ls ps
              (decl.varyingTelescope hqp.inst (ls.getFin hl) (as.subst σ)) (as.subst σ) κ.level χ'
              (Cs.subst σ))
            (.direct D') t A A' mr →
          ∀ ϖ' H'', H'.Extends H'' → ∀ {m' : Nat} (g' : TargetRen m' Γ.length)
          (E'' : List Nat), (∀ x : Fin Γ.length, δ x ∉ Mode.oneOne.erased →
            ∃ y : Fin m', g' x = some y ∧ E''[(y : Nat)]? = E[(x : Nat)]?) →
          ∃ v H₂ tr, EvalRec P ϖ' H'' E'' r.run ϱ ((us.erase sig Mode.oneOne.erased hΓ r
            (sig.recursiveResults D qs ps ⟨κ.quality, r, ς⟩ χ')
            ((sig.caseFieldParams D qs ps).getD [])).rename g') b v H₂ tr ∧ H''.Extends H₂ ∧
            RunsAs sig ι P H₂ e v A')
        (fun ν A t b => ∀ (σ' : Shape) (π χ'' : Grade) (e A' : Term 0 [])
          (mr : Lifting.Result 0),
          A.shape ⟨κ.quality, r, ς⟩ (Signature.shapes ⟨κ.quality, r, ς⟩ .oneOne Grade.run sig)
            (sig.blockShapes decl.names qs ps χ') Nesting.plain ν = some ⟨.lifting σ', π, χ''⟩ →
          Term.NestedResult sig ⟨κ.quality, r, ς⟩
            (Lifting.ofMotives decl.names qs ls ps
              (decl.varyingTelescope hqp.inst (ls.getFin hl) (as.subst σ)) (as.subst σ) κ.level χ'
              (Cs.subst σ))
            (Term.recursorAt r ς χ' qs ls ps (as.subst σ) κ (Cs.subst σ) (us.subst σ)) ν A t e →
          Term.Lifts sig ⟨κ.quality, r, ς⟩
            (Lifting.ofMotives decl.names qs ls ps
              (decl.varyingTelescope hqp.inst (ls.getFin hl) (as.subst σ)) (as.subst σ) κ.level χ'
              (Cs.subst σ))
            ν t A A' mr →
          (∃ vA R', Computesι sig ι A' vA ∧ HasRun sig ι P vA R') → ValidTerm₀ sig ι e A' →
          ∀ ϖ' H'' (c : Nat) (π' : Multiplicity), H'.Extends H'' →
          H''[c]? = some (.cell π' b) → ∀ {m' : Nat} (g' : TargetRen m' Γ.length)
          (E'' : List Nat), (∀ x : Fin Γ.length, δ x ∉ Mode.oneOne.erased →
            ∃ y : Fin m', g' x = some y ∧ E''[(y : Nat)]? = E[(x : Nat)]?) →
          ∃ w H₂ tr, Eval P ϖ' H'' (c :: E'') (Target.nested r.run ϱ σ'
            ((us.erase sig Mode.oneOne.erased hΓ r
              (sig.recursiveResults D qs ps ⟨κ.quality, r, ς⟩ χ')
              ((sig.caseFieldParams D qs ps).getD [])).rename g')) w H₂ tr ∧
            H''.Extends H₂ ∧ RunsAs sig ι P H₂ e w A')
        ((con.fields hqp.inst).nest decl.names)
        ((con.fieldsAt hqp.inst (ls.getFin hl) a).typesAt ts)
        (us.grades i) ts.terms bs) :
    ∃ v H₃ tr, EvalRec P ϖ₀ H' E' r.run ϱ ((us.erase sig Mode.oneOne.erased hΓ r
        (sig.recursiveResults D qs ps ⟨κ.quality, r, ς⟩ χ')
        ((sig.caseFieldParams D qs ps).getD [])).rename g) c₀ v H₃ tr ∧
      H'.Extends H₃ ∧
      ∀ C' : Term 0 ((Γ.extend decl.varyingParams.length).extend 1),
        Cs.get j = some ⟨decl.varyingParams.length, C'⟩ →
        RunsAs sig ι P H₃ (.recursor r ς χ' T'.name qs ls ps a w κ (Cs.subst σ) (us.subst σ)) v
          ((C'.subst (Subst.lift (Subst.append σ (a.varying decl.varying).toSubst))).subst₀
            (Subst₀.single w)) := by
  have ⟨hRs, hctx, hsorts, hrec, hg, hδ⟩ := hrp
  obtain ⟨hdecl, hT, rfl⟩ := id h
  have hT' : T' ∈ decl.dataTypes := List.mem_of_getElem? hj
  obtain ⟨qs', ls', ps', Δ', as', rfl⟩ := hw
  have hRt := hRs i j T' con hi
  -- The fields, the equality of the constructor at the instance, the substitution of the scope of
  -- the branch, and the recursive results.
  obtain ⟨ts, rfl, hts, hca, hθ, hEqR⟩ := EqSubst.recursorResults hd hord hdecl hv hadm hs hσ
    (fun j T' C' hj hC => hrec j T' C' hj hC σ hσ) hT' hcon hu hA hwv hRt (hctx i j T' con hi)
  obtain ⟨hfa, hQ⟩ := hfr ts rfl hts
  obtain ⟨u, hu'⟩ := hprem.branches i j T' con hi
  have hρ := TypeDeclaration.motivesLifting_substitutes_append σ decl hqp.inst qs ls ps hl as
    κ.level χ' Cs hu
  have hba := InstanceArgs.boundVarying_subst_append_of σ as hu
  obtain ⟨rs, hrs⟩ := Constructor.ResultTypes.exists_resultTerms hd hord (fun _ => rfl)
    (fun _ => rfl) (hRt.subst hρ) (Lifting.ofMotives_varying _ _ _ _ _ _ _ _ _)
    (Term.recursorAt r ς χ' qs ls ps a κ (Cs.subst σ) (us.subst σ)) ts
  have hEq := hEqR rs hrs
  have hrsa := hrs
  rw [hba] at hrsa
  obtain ⟨gs₀, hgs, hget⟩ := Branches.get_erase sig Mode.oneOne.erased hΓ r us
    (sig.recursiveResults T.name qs ps ⟨κ.quality, r, ς⟩ χ')
    ((sig.caseFieldParams T.name qs ps).getD []) hu'
  have hws : ((sig.recursiveResults T.name qs ps ⟨κ.quality, r, ς⟩ χ').drop i).headD [] =
      con.recursiveResults sig ⟨κ.quality, r, ς⟩ decl.names qs ps χ' hqp.inst := by
    rw [hd.recursiveResults ⟨hdecl, hT, rfl⟩ hqp, TypeDeclaration.recursiveResults]
    exact List.headD_drop (by rw [List.getElem?_map, hi]; rfl)
  rw [hws] at hget
  rw [hgs] at hQ
  have hfac := Constructor.ResultTypes.factors_recursiveResults hd hord hRt
  have hfac' : ∀ (j : Nat) (w : RecursiveResult), ((Telescope.nestPositions
      ((con.fields hqp.inst).nest decl.names) 0).map fun l =>
        RecursiveResult.ofField ((con.fields hqp.inst).recursionAt decl.names l)
          (con.nestedShapes sig ⟨κ.quality, r, ς⟩ .oneOne Grade.run decl.names qs ps χ'
            hqp.inst)[l]?.join l)[j]? = some w →
      ∃ π : Grade, (πs i)[j]? = some π ∧ w.factor = π.run := by
    rw [← Constructor.recursiveResults_eq_map]
    exact hfac
  have hAs : ((con.fieldsAt hqp.inst (ls.getFin hl) (as.boundVarying decl.varying)).types.subst
      (Subst.append (Subst.append σ (a.varying decl.varying).toSubst) ts.toSubst)) =
      (con.fieldsAt hqp.inst (ls.getFin hl) a).typesAt ts := by
    rw [Telescope.types_subst_append, Constructor.fieldsAt_subst, hba]
  have hxs := Args.bound_terms_subst_append (Γ := Γ.extend decl.varyingParams.length)
    (Subst.append σ (a.varying decl.varying).toSubst) ts
  have hrs' := hrsa
  unfold Constructor.ResultTerms at hrs'
  rw [← hAs, ← hxs] at hrs'
  -- The lifting and the recursive results read only the uniform arguments of the instance.
  have hρa : Lifting.ofMotives decl.names qs ls ps (decl.varyingTelescope hqp.inst (ls.getFin hl) a)
      a κ.level χ' (Cs.subst σ) = Lifting.ofMotives decl.names qs ls ps
        (decl.varyingTelescope hqp.inst (ls.getFin hl) (as.subst σ)) (as.subst σ) κ.level χ'
        (Cs.subst σ) := by
    rw [TypeDeclaration.varyingTelescope_of_uniform decl hqp.inst (ls.getFin hl) hu,
      Lifting.ofMotives_of_uniform _ _ _ _ _ _ _ _ hu]
  have hφa := Term.recursorAt_of_uniform r ς χ' qs ls ps κ (Cs.subst σ) (us.subst σ) hu
  rw [hρa, hφa] at hrs'
  have hρ' := hρ.appendArgs ts
  rw [hρa] at hρ'
  rw [← hAs, ← hxs] at hQ
  obtain ⟨vs, H₂, tr₁, hevs, hH₂, hruns⟩ := Args.evalResults hd (h := hRt)
    (f := (con.fields hqp.inst).recursionAt decl.names)
    (s := fun l => (con.nestedShapes sig ⟨κ.quality, r, ς⟩ .oneOne Grade.run decl.names qs ps χ'
      hqp.inst)[l]?.join)
    (lookup := Signature.shapes ⟨κ.quality, r, ς⟩ .oneOne Grade.run sig)
    (block := sig.blockShapes decl.names qs ps χ')
    hρ' 0 bs List.drop_zero
    (RunsAsArgs.length hfa) gs₀.toList
    gs₀.length_toList
    (fun l D' hl => by
      rw [Nat.zero_add]
      unfold Telescope.recursionAt
      rw [Telescope.recursion_eq_map_nest, List.getElem?_map, hl]
      rfl)
    (fun l ms hl => by
      rw [Nat.zero_add]
      unfold Telescope.recursionAt
      rw [Telescope.recursion_eq_map_nest, List.getElem?_map, hl]
      rfl)
    (fun l ms A hn hA' => by
      rw [Nat.zero_add]
      rw [hAs] at hA'
      obtain ⟨j', hj'⟩ := List.mem_iff_getElem?.1
        (Telescope.mem_nestPositions.2 ⟨_, hn, rfl⟩ : 0 + l ∈ _)
      rw [Nat.zero_add] at hj'
      obtain ⟨σ', hσ'⟩ := hRt.nestedShapes_isSome (md := .oneOne) (ax := Grade.run) hd hord hj' hn
      obtain ⟨π, χ'', hsh⟩ := (Constructor.nestedShapes_shape (ls.getFin hl) a ts hA' hn
        σ').1 hσ'
      exact ⟨σ', π, χ'', by rw [hσ']; rfl, hsh⟩)
    hrs' hEq (hsorts i j T' con hi _ hθ) hQ ϖ₀ H' (List.prefix_refl _) g E' hgE
  have hEqbr := (EqSubst.append_append_iff _ (Rs con) _ _ _ _).2 ⟨hθ, hEq⟩
  -- The environment of the branch: the cells of the fields and of the recursive results, then no
  -- cell for the parameters that vary, whose grade `0` the erasure does not keep.
  have hδc : ∀ x, δs i x ∉ Mode.oneOne.erased → δ x ∉ Mode.oneOne.erased := fun x hx =>
    (by decide : ∀ c d x : Grade, c ≤ d + x → d ∉ Mode.oneOne.erased →
      c ∉ Mode.oneOne.erased) _ _ _ (hδ i j T' con hi x) hx
  have hχi : RunsAsSubst sig ι P H₂ ctx (δs i) σ V :=
    RunsAsSubst.of_counted ctx hδc (hE.mono hd (hH'.trans hH₂))
  let zs : List Nat := List.replicate decl.varyingParams.length 0
  have hvar : RunsAsArgs sig ι P H₂
      (fun l => (Mode.oneOne.grade * r) * Parameter.grades decl.varyingParams l)
      (a.varying decl.varying) zs
      ((decl.varyingTelescope hqp.inst (ls.getFin hl) as).subst σ) :=
    RunsAsArgs.of_erased _ zs _
      (fun l _ _ => Parameter.grades_varyingParams_erased decl _ l) (List.length_replicate ..)
  have hfa₂ : RunsAsArgs sig ι P H₂ (gs i) ts bs
      ((con.fieldsAt hqp.inst (ls.getFin hl) (as.boundVarying decl.varying)).subst
        (Subst.append σ (a.varying decl.varying).toSubst)) := by
    rw [Constructor.fieldsAt_subst, hba]
    exact hfa.mono hd hH₂
  have hσr := RunsAsSubst.append _ (Rs con)
    (RunsAsSubst.append _ _ (RunsAsSubst.append ctx _ hχi hvar) hfa₂) hruns
  obtain ⟨C', hC'⟩ := hprem.motives j T' hj
  have hbr := husr i j T' con C' u hi hC' hu'
  rw [hgs, GradeVector.extendResults_resultGrades,
    GradeVector.extendParams_eq_extendGrades] at hbr
  let ws := con.recursiveResults sig ⟨κ.quality, r, ς⟩ decl.names qs ps χ' hqp.inst
  let πs₀ : Fin (con.params hqp.inst).length → Multiplicity := fun l =>
    r.fieldMultiplicity
      (((((sig.caseFieldParams T.name qs ps).getD []).drop i).headD [])[(l : Nat)]?.map (·.usage))
      ((ws.zip gs₀.toList).find? fun x => x.1.fieldPosition == some (l : Nat))
  let πs₀' : Fin (con.nestResultParams hqp.inst decl.names).length → Multiplicity :=
    fun j => gs₀[j].run
  have hlen₁ := RunsAsArgs.length hfa
  have hlen₂ := RunsAsArgs.length hruns
  have hlen : ((List.ofFn πs₀ ++ List.ofFn πs₀').map (ϖ₀ * ·)).length = (bs ++ vs).length := by
    simp only [List.length_map, List.length_append, List.length_ofFn, hlen₁, hlen₂]
  let H₂' := H₂.bind ((List.ofFn πs₀ ++ List.ofFn πs₀').map (ϖ₀ * ·)) (bs ++ vs)
  have hH₂' : H₂.Extends H₂' := List.prefix_append _ _
  let cs₁ := List.range' H₂.length bs.length
  let cs₂ := List.range' (H₂.length + bs.length) vs.length
  let Lb := (List.range' H₂.length (bs ++ vs).length).reverse
  have hLb : Lb = cs₂.reverse ++ cs₁.reverse := by
    simp only [Lb, cs₁, cs₂, List.length_append, ← List.range'_append_1, List.reverse_append]
  obtain ⟨hB₁, hB₂⟩ := Heap.Binds.of_append (List.length_range' ..) (by
    have h' := Heap.binds_bind H₂ hlen
    rwa [List.length_append, ← List.range'_append_1] at h')
  have hEVb : H₂'.BindsAt ((((δs i).extendGrades (fun l => (Mode.oneOne.grade * r) *
        Parameter.grades decl.varyingParams l) decl.varyingParams).extendGrades (gs i)
        (con.params hqp.inst)).extendGrades (fun l => gs₀.toList.getD l Grade.zero)
        (con.nestResultParams hqp.inst decl.names))
      (cs₂.reverse ++ (cs₁.reverse ++ (zs.reverse ++ E)))
      (vs.reverse ++ (bs.reverse ++ (zs.reverse ++ V))) :=
    (((((hEV.of_counted hδc).mono (hH'.trans hH₂)).mono hH₂').extendGrades (cs := zs) (bs := zs)
      (List.length_replicate ..) (List.length_replicate ..)
      (fun l _ _ _ _ h' =>
        (h' (Parameter.grades_varyingParams_erased decl _ l)).elim)).extendGrades
      (cs := cs₁) ((List.length_range' ..).trans hlen₁) hlen₁
      (fun _ _ _ hc hb _ => hB₁.cell hc hb)).extendGrades
      (cs := cs₂) ((List.length_range' ..).trans hlen₂) hlen₂
      (fun _ _ _ hc hb _ => hB₂.cell hc hb)
  rw [← List.append_assoc, ← hLb] at hEVb
  have hcast := Scope.length_extend_extend (Γ.extend decl.varyingParams.length)
    (con.params hqp.inst).length (con.nestResultParams hqp.inst decl.names).length
  have hLl : Lb.length = (con.params hqp.inst).length +
      (con.nestResultParams hqp.inst decl.names).length := by
    simp only [Lb, List.length_reverse, List.length_range', List.length_append, hlen₁, hlen₂]
  obtain ⟨v, H₃, tr₂, hev, hH₃, hrun⟩ := hbr ϖ₀ _ H₂' _ _ hEqbr hEVb (hσr.mono hd hH₂')
    (fun x => TargetRen.lift (fun y => (TargetRen.drop Γ decl.varyingParams.length y).bind g)
      ((con.params hqp.inst).length + (con.nestResultParams hqp.inst decl.names).length)
      (Fin.cast hcast x))
    (Lb ++ E') (fun x hx => by
      refine TargetRen.getElem?_lift (u := fun y =>
          (δs i).extendGrades (fun l => (Mode.oneOne.grade * r) *
            Parameter.grades decl.varyingParams l) decl.varyingParams y ∉ Mode.oneOne.erased)
        (fun y hy => TargetRen.getElem?_drop_bind (u := fun z => δ z ∉ Mode.oneOne.erased)
          hgE zs.reverse (by simp [zs]) (u' := fun z => (δs i).extendGrades
            (fun l => (Mode.oneOne.grade * r) * Parameter.grades decl.varyingParams l)
            decl.varyingParams z ∉ Mode.oneOne.erased)
          (fun z hz => Nat.le_of_not_lt fun h' => hz (by
            rw [GradeVector.extendGrades_lt _ _ _ z h']
            exact Parameter.grades_varyingParams_erased decl _ _))
          (fun z hz => hδc z (by rwa [GradeVector.extendGrades_addNat] at hz)) y hy)
        Lb hLl (u' := fun y => (((δs i).extendGrades (fun l => (Mode.oneOne.grade * r) *
          Parameter.grades decl.varyingParams l) decl.varyingParams).extendGrades (gs i)
          (con.params hqp.inst)).extendGrades (fun l => gs₀.toList.getD l Grade.zero)
          (con.nestResultParams hqp.inst decl.names) (Fin.cast hcast.symm y) ∉
            Mode.oneOne.erased) (fun y hy => ?_)
        (Fin.cast hcast x) hx
      have e : Fin.cast hcast.symm (y.addNat ((con.params hqp.inst).length +
            (con.nestResultParams hqp.inst decl.names).length)) =
          (((y.addNat (con.params hqp.inst).length).cast
            (Scope.length_extend _ (con.params hqp.inst).length).symm).addNat
            (con.nestResultParams hqp.inst decl.names).length).cast
            (Scope.length_extend _ (con.nestResultParams hqp.inst decl.names).length).symm :=
        Fin.ext (by simp only [Fin.val_cast, Fin.val_addNat]; omega)
      rwa [e, GradeVector.extendGrades_addNat, GradeVector.extendGrades_addNat] at hy)
  have hev' : Eval P ϖ₀ H₂' (Lb ++ E') ((((Scope.length_extend_extend
      (Γ.extend decl.varyingParams.length) (con.params hqp.inst).length
      (con.nestResultParams hqp.inst decl.names).length) ▸
      u.erase sig Mode.oneOne.erased (((hΓ.extend _).extend _).extend _)).rename
      ((TargetRen.drop Γ decl.varyingParams.length).lift ((con.params hqp.inst).length +
        (con.nestResultParams hqp.inst decl.names).length))).rename
      (g.lift ((con.params hqp.inst).length +
        (con.nestResultParams hqp.inst decl.names).length))) v H₃ tr₂ := by
    rw [Target.rename_rename, TargetRen.lift_comp, Target.rename_cast]
    exact hev
  have hks : List.ofFn
      (fun j : Fin (con.nestResultParams hqp.inst decl.names).length =>
        if gs₀[j] ∈ Mode.oneOne.erased then RecursiveResult.erased
        else (ws[(j : Nat)]?).getD .erased) =
      List.zipWith (fun e w => if e ∈ Mode.oneOne.erased then RecursiveResult.erased else w)
        gs₀.toList ((Telescope.nestPositions ((con.fields hqp.inst).nest
          decl.names) 0).map fun l => RecursiveResult.ofField
            ((con.fields hqp.inst).recursionAt decl.names l)
            (con.nestedShapes sig ⟨κ.quality, r, ς⟩ .oneOne Grade.run decl.names qs ps χ'
              hqp.inst)[l]?.join l) := by
    rw [← Constructor.recursiveResults_eq_map]
    exact List.ofFn_ite_getElem? (· ∈ Mode.oneOne.erased) _ (Option.getD · .erased) gs₀ ws
      (Constructor.length_recursiveResults _ _ _ _ _ _ _ _)
  have hπs' : List.ofFn πs₀' = gs₀.toList.map Grade.run := by
    apply List.ext_getElem <;> simp [πs₀']
  rw [← hπs'] at hevs
  have hfs : ∀ (l : Nat) (p' : Parameter), (con.params hqp.inst)[l]? = some p' →
      ((((sig.caseFieldParams T.name qs ps).getD []).drop i).headD [])[l]? = some p' :=
    fun l p' hp' => by
      rw [hd.caseFieldParams ⟨hdecl, hT, rfl⟩ hqp, Option.getD_some,
        List.headD_drop (by rw [List.getElem?_map, hi]; rfl), hp']
  have field_uses_allowed : ∀ l : Fin (con.params hqp.inst).length,
      ∃ π₀, πv[(l : Nat)]? = some π₀ ∧ r.run * π₀ ≤ πs₀ l + r.run * recursionsAt
      (List.ofFn fun j : Fin (con.nestResultParams hqp.inst decl.names).length =>
        if gs₀[j] ∈ Mode.oneOne.erased then RecursiveResult.erased
        else (ws[(j : Nat)]?).getD .erased)
      (List.ofFn πs₀') l := by
    intro l
    obtain ⟨p', hp'⟩ : ∃ p', (con.params hqp.inst)[(l : Nat)]? = some p' :=
      ⟨_, List.getElem?_eq_getElem l.2⟩
    obtain ⟨π₀, hπ₀, hle⟩ := hπv l p' hp'
    refine ⟨π₀, hπ₀, ?_⟩
    have hgl := hg i j T' con l p' hi hp'
    rw [hgs] at hgl
    have he := Grade.fieldMultiplicity_results r p'.usage con hqp.inst
      gs₀.toList (πs i) hfac l
    have hr := Telescope.recursionsAt_results Mode.oneOne.erased
      (fun e => (Mode.erased_values.1 e).1) _ _
      ((con.fields hqp.inst).nest decl.names) 0 gs₀.toList (πs i) hfac' l
    rw [Nat.zero_add] at hr
    rw [hks, hπs', hr]
    simp only [πs₀, ws, hfs l p' hp', Option.map_some, he]
    exact Grade.run_mul_le_fieldMultiplicity π₀ r p'.usage _ _ hle hgl
  have field_coefficients_allowed : ∀ l : Fin (con.params hqp.inst).length, ∃ π₀ ϱ₀,
      πv[(l : Nat)]? = some π₀ ∧ ϱv[(l : Nat)]? = some ϱ₀ ∧
      r.fieldCoefficient
          ((((sig.caseFieldParams T.name qs ps).getD []).drop i).headD [])[(l : Nat)]?
        ≤ ϱ₀ * (r.run * π₀) := by
    intro l
    obtain ⟨p', hp'⟩ : ∃ p', (con.params hqp.inst)[(l : Nat)]? = some p' :=
      ⟨_, List.getElem?_eq_getElem l.2⟩
    obtain ⟨π₀, ϱ₀, hπ₀, hϱ₀, hle⟩ := hκv l p' hp'
    refine ⟨π₀, ϱ₀, hπ₀, hϱ₀, ?_⟩
    rw [hfs l p' hp']
    exact hle
  have recursion_requirement_allowed :
      ∀ (j' : Fin (con.nestResultParams hqp.inst decl.names).length) (l : Nat),
      (if gs₀[j'] ∈ Mode.oneOne.erased then RecursiveResult.erased
        else (ws[(j' : Nat)]?).getD .erased) = .field l →
        ∃ π₀ ϱ₀, πv[l]? = some π₀ ∧ ϱv[l]? = some ϱ₀ ∧ ϱ ≤ ϱ₀ * (r.run * π₀) := by
    intro j' l hl
    have hl₀ := hl
    split at hl
    · cases hl
    · rename_i hg'
      obtain ⟨w', hw', rfl⟩ : ∃ w', ws[(j' : Nat)]? = some w' ∧ w' = .field l := by
        cases hw : ws[(j' : Nat)]? with
        | none => rw [hw] at hl; cases hl
        | some w' => rw [hw] at hl; exact ⟨w', rfl, hl⟩
      rw [Constructor.getElem?_recursiveResults] at hw'
      obtain ⟨l', hl', he'⟩ := Option.map_eq_some_iff.1 hw'
      obtain ⟨rfl, hrec'⟩ := RecursiveResult.ofField_eq_field.1 he'
      obtain ⟨D', hD'⟩ := Option.isSome_iff_exists.1 hrec'
      obtain ⟨π₀, ϱ₀, hπ₀, hϱ₀, hle⟩ := hϱv l D' hD'
      refine ⟨π₀, ϱ₀, hπ₀, hϱ₀, ?_⟩
      have hlt : l < (con.params hqp.inst).length := by
        rw [← Telescope.length_recursion decl.names (con.fields hqp.inst)]
        have : ((con.fields hqp.inst).recursion decl.names)[l]?.isSome := by
          unfold Telescope.recursionAt at hD'
          cases hx : ((con.fields hqp.inst).recursion decl.names)[l]? with
          | none => rw [hx] at hD'; cases hD'
          | some _ => rfl
        obtain ⟨_, hx⟩ := Option.isSome_iff_exists.1 this
        exact (List.getElem?_eq_some_iff.1 hx).1
      obtain ⟨π₁, hπ₁, hle₁⟩ := field_uses_allowed ⟨l, hlt⟩
      cases hπ₀.symm.trans hπ₁
      have hne := recursionsAt_ne_zero (l := l) (k := .field l) (π := πs₀' j') rfl
        ((by decide : ∀ g : Grade, g ∉ Mode.oneOne.erased → g.run * .one ≠ .zero) _ hg')
        (ks := List.ofFn
          fun j : Fin (con.nestResultParams hqp.inst decl.names).length =>
          if gs₀[j] ∈ Mode.oneOne.erased then RecursiveResult.erased
          else (ws[(j : Nat)]?).getD .erased)
        (πs := List.ofFn πs₀') (j := j')
        (by rw [List.getElem?_eq_getElem (by simp), List.getElem_ofFn]; exact congrArg some hl₀)
        (by rw [List.getElem?_eq_getElem (by simp), List.getElem_ofFn])
      by_cases hz : r.run * π₀ = .zero
      · rw [hϱ0 ((by decide : ∀ ρ π₀ π x : Multiplicity, ρ * π₀ ≤ π + ρ * x → x ≠ .zero →
          ρ * π₀ = .zero → ρ = .zero) _ _ _ _ hle₁ hne hz)]
        exact (by decide : ∀ x : Multiplicity, .omega ≤ x) _
      · exact hle hz
  refine ⟨v, H₃, tr₁ ++ tr₂, .iota hc₀ (by rw [TargetBranches.get_rename, hget]; rfl)
    hlen₁ field_uses_allowed field_coefficients_allowed
    recursion_requirement_allowed (hks ▸ hevs) hev', hH₂.trans (hH₂'.trans hH₃),
    fun C'' hC'' => ?_⟩
  rw [hC'] at hC''
  cases hC''
  have hsplit : ((as.subst σ).uniform decl.varying).withVarying (a.varying decl.varying) = a := by
    rw [← hu, InstanceArgs.withVarying_split]
  have hb : decl.instanceRel sig ι hqp.inst (fun i => (ls.getFin hl i).closedValue) T'.name
      (.inst T'.name qs ls ps (((as.subst σ).uniform decl.varying).withVarying
        (a.varying decl.varying)))
      (.inst T'.name qs ls ps (((as.subst σ).uniform decl.varying).withVarying
        (a.varying decl.varying))) := by
    rw [hsplit]
    exact hA
  have hmot := hprem.motive hv hadm hσ hj hC' (a.varying decl.varying) hb
    (by rw [hsplit]; exact hca)
  cases hq : κ.quality
  case prop =>
    exact .of_computesToProp ((hprem.motive hv hadm hσ hj hC' (a.varying decl.varying) hb
      (by rw [hsplit]; exact hwv)).2 hq)
  rw [Term.subst_append_rename_weakenN] at hrun
  erw [Term.atCtor_subst_append] at hrun
  rw [hba] at hrun
  have hrun₁ := (RunsAs.redStar_iff hd
    (.step (Red.iota_subst (D' := T'.name) (qs'' := qs') (ls'' := ls') (ps'' := ps') (as := as')
      ⟨hdecl, hT', rfl⟩ hi σ hqp hl a ts hu' hrsa hq) (.refl _))).2 hrun
  have hrw := hrec j T' C' hj hC' σ hσ _ _ hb _ _ (by rw [hsplit]; exact hwv)
  rw [hsplit] at hrw
  exact hrun₁.conv hd (hrw.conv hmot.1.symm).2 hmot.1.2

end

end Sic.Core
