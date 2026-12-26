module

public import Sic.Core.Soundness.Recursors.Premises
public import Sic.Core.Soundness.Recursors.Results
import Sic.Core.Meaning.Exactness
import Sic.Core.Meaning.Judgments
import Sic.Core.Meaning.Uniqueness
import Sic.Core.Results.Existence
import Sic.Core.Results.Extension
import Sic.Core.Soundness.Closed
import Sic.Core.Soundness.Constructors
import Sic.Core.Soundness.Levels
import Sic.Core.Soundness.Rules
import Sic.Core.Soundness.StructuralEquality
import Sic.Core.Soundness.Substitution
import Sic.Core.Syntax.Signature

/-!
# Soundness of the Rules of the Recursors

This module states that the rules `(rec)`, `(rec_≡)`, `(ι)` and `(η_c)` of annex 15 of RFC 36 keep
the meaning of annex 21, as `Sic/Core/Soundness/Rules.lean` states it of the other rules, from the
meaning of the data types.

ADE prove the validity of the rules of their eliminators in
`Definition/LogicalRelation/Substitution/Introductions/`, one module for each type.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

section

variable {sig : Signature} {ι : Interpretation}

/-! ## Recursors

A recursor whose motives are in a universe, on two equal closed terms of an instance of a data type
of a meaningful declaration, computes, by the reduction of their terms, then by `(ι_⟶)`, to the
branches of the constructor that both compute to, at the terms of their fields, which the equality
of the instance relates.
The branches at equal substitutions of the fields are equal terms of the motive at the constructor,
which the motive makes equal to the motive at the term.
A recursor whose motives are propositions takes no step: the branches at the constructor are proofs
of the motive at the constructor, then of the motive at the term, a proposition, and the recursors
are equal proofs of it.
On a proposition, whose proofs need not compute, the truth of the instance gives a constructor with
terms of its fields, whose branch is a proof of the motive, then a proposition, at the constructor.
The motive is then true at the term, and the recursors are equal proofs of it. -/

theorem Red.iota_subst {decl : TypeDeclaration} {D : Name}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope}
    {con : Constructor decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasDataType D decl T) {i j : Nat} (hi : decl.cases[i]? = some (j, T, con))
    {Γ : Scope} (σ : Subst 0 [] Γ) {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hI : decl.AsMany qs ls ps)
    (a : InstanceArgs 0 [] decl.scope) (ts : Args 0 [] (con.params hI.inst)) {us : Branches 0 Γ}
    {u : Term 0 (((Γ.extend decl.varyingParams.length).extend (con.params hI.inst).length).extend
      (con.nestResultParams hI.inst decl.names).length)}
    (hu : us.get i = some ⟨_, _, _, u⟩) {r ς χ : Grade} {κ : Universe 0} {D' : Name}
    {qs'' : List Quality} {ls'' : List (Level 0)} {ps'' : List Grade} {Δ : Scope}
    {as : InstanceArgs 0 [] Δ} {Cs : Motives 0 Γ}
    {rs : Args 0 [] (con.nestResultParams hI.inst decl.names)}
    (hrs : Constructor.ResultTerms sig ⟨κ.quality, r, ς⟩ con hI.inst decl.names hI.levelSubst a
      (Lifting.ofMotives decl.names qs ls ps (hI.varyingTelescope a) a
        κ.level χ (Cs.subst σ))
      (Term.recursorAt r ς χ qs ls ps a κ (Cs.subst σ) (us.subst σ)) ts rs)
    (hκ : κ.quality = .type) :
    Red (sig.interpret ι)
      (.recursor r ς χ D' qs ls ps a (.ctor D qs'' ls'' ps'' as con.name ts.terms) κ (Cs.subst σ)
        (us.subst σ))
      (u.subst (Subst.append (Subst.append (Subst.append σ (a.varying decl.varying).toSubst)
        ts.toSubst) rs.toSubst)) :=
  .iota (List.mem_map_of_mem (f := Entry.interpret ι) h.1) hi h.2.2 rfl hI
    (Branches.get_subst σ hu)
    (Terms.ResultTerms.ofTypeDeclarations
      (fun _ hdecl => List.mem_map_of_mem (f := Entry.interpret ι) hdecl) hrs)
    (by
      rw [InstanceArgs.varyingTerms_varyingParams]
      exact Term.instantiateTerms₃_subst_append σ u _ ts rs) hκ

/-- The motive of a recursor substituted under its variables, at closed arguments that vary and at
a closed term, is the motive substituted by the substitution followed by them. -/
theorem Term.motiveAt_subst_closed {Γ : Scope} {ps : List Parameter} (σ : Subst 0 [] Γ)
    (C : Term 0 ((Γ.extend ps.length).extend 1)) (bs : Args 0 [] ps) (t : Term 0 []) :
    (C.subst (Subst.liftN 1 (Subst.liftN ps.length σ))).motiveAt bs t =
      (C.subst (Subst.lift (Subst.append σ bs.toSubst))).subst₀ (Subst₀.single t) := by
  have hC : ((C.subst (Subst.liftN 1 (Subst.liftN ps.length σ))).subst
      (Subst.lift bs.toSubst) : Term 0 ((Scope.extend [] 0).extend 1)) =
      C.subst (Subst.lift (Subst.append σ bs.toSubst)) :=
    Term.subst_subst_of (Subst.lift_subst_of
      (fun x => (Subst.append_eq_liftN σ bs.toSubst x).symm)) C
  have ht : (t.rename (Ren.weakenN ps.length)).subst bs.toSubst = t :=
    Term.subst_rename_of (θ' := fun x => by cases x) (fun x => by cases x) t |>.trans
      (Term.subst_empty _ t)
  rw [Term.motiveAt, Term.instantiate_eq_subst]
  erw [Term.subst_subst₀_of (Subst₀.Swaps.single (t.rename (Ren.weakenN ps.length)) bs.toSubst)]
  rw [ht]
  exact congrArg _ hC

/-- `Red.iota_subst` for a constructor whose fields have no recursive result. -/
theorem Red.iota_subst₀ {decl : TypeDeclaration} {D : Name}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope}
    {con : Constructor decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasDataType D decl T) {i j : Nat} (hi : decl.cases[i]? = some (j, T, con))
    {Γ : Scope} (σ : Subst 0 [] Γ) {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hI : decl.AsMany qs ls ps)
    (a : InstanceArgs 0 [] decl.scope) (ts : Args 0 [] (con.params hI.inst)) {us : Branches 0 Γ}
    {u : Term 0 ((Γ.extend decl.varyingParams.length).extend (con.params hI.inst).length)}
    (hu : us.get i = some ⟨decl.varyingParams.length, (con.params hI.inst).length, 0, u⟩)
    (h0 : ∀ ν ∈ (con.fields hI.inst).nest decl.names, ν = .plain)
    {r ς χ : Grade} {κ : Universe 0} {D' : Name} {qs'' : List Quality} {ls'' : List (Level 0)}
    {ps'' : List Grade} {Δ : Scope} {as : InstanceArgs 0 [] Δ} {Cs : Motives 0 Γ}
    (hκ : κ.quality = .type) :
    Red (sig.interpret ι)
      (.recursor r ς χ D' qs ls ps a (.ctor D qs'' ls'' ps'' as con.name ts.terms) κ (Cs.subst σ)
        (us.subst σ))
      (u.subst (Subst.append (Subst.append σ (a.varying decl.varying).toSubst) ts.toSubst)) :=
  Red.iota_plain (List.mem_map_of_mem (f := Entry.interpret ι) h.1) hi h.2.2 rfl hI h0 ts rfl
    (Branches.get_subst σ hu)
    (by
      rw [InstanceArgs.varyingTerms_varyingParams]
      exact Term.instantiateTerms₂_subst_append σ u _ ts) hκ

/-- The motive of a recursor at the arguments that vary of its instance and at a term, substituted
by a closed substitution, is the motive substituted by the substitution followed by these
arguments substituted, at the term substituted. -/
theorem Term.motiveAt_varying_subst {Γ Δ : Scope} {n : Nat} (σ : Subst 0 [] Γ)
    (C : Term 0 ((Γ.extend (List.replicate n (⟨.zero, .zero⟩ : Parameter)).length).extend 1))
    (as : InstanceArgs 0 Γ (Δ.extend n)) (t : Term 0 Γ) :
    (C.motiveAt (as.varying n) t).subst σ =
      (C.subst (Subst.lift (Subst.append σ ((as.subst σ).varying n).toSubst))).subst₀
        (Subst₀.single (t.subst σ)) := by
  rw [Term.motiveAt_subst, ← InstanceArgs.varying_subst]
  exact Term.motiveAt_subst_closed σ C _ _

theorem Motives.subst_rename_weakenN_append {Γ : Scope} (σ : Subst 0 [] Γ) {ps : List Parameter}
    (bs : Args 0 [] ps) (Cs : Motives 0 Γ) :
    (Cs.rename (Ren.weakenN ps.length)).subst (Subst.append σ bs.toSubst) = Cs.subst σ :=
  Motives.subst_rename_of (α := Ren.weakenN _) (θ' := σ)
    (fun y => Subst.append_weakenN σ bs.toSubst y) _

/-- The lifting of the scope of the branches of a recursor, substituted by a closed substitution
followed by the arguments that vary of closed arguments whose uniform arguments are those of the
recursor substituted, is the lifting of the block at these closed arguments. -/
theorem TypeDeclaration.motivesLifting_substitutes_append {Γ : Scope} (σ : Subst 0 [] Γ)
    (decl : TypeDeclaration) {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hI : decl.AsMany qs ls ps) (as : InstanceArgs 0 Γ decl.scope) (l : Level 0) (χ : Grade)
    (Cs : Motives 0 Γ) {a : InstanceArgs 0 [] decl.scope}
    (hu : a.uniform decl.varying = (as.subst σ).uniform decl.varying) :
    Lifting.Substitutes (Subst.append σ (a.varying decl.varying).toSubst)
      (Subst.append σ (a.varying decl.varying).toSubst)
      (decl.motivesLifting hI as l χ Cs)
      (Lifting.ofMotives decl.names qs ls ps (hI.varyingTelescope a) a l χ (Cs.subst σ)) := by
  have h := Lifting.ofMotives_substitutes (Subst.append σ (a.varying decl.varying).toSubst)
    decl.names qs ls ps (hI.varyingTelescope (as.boundVarying decl.varying))
    (as.boundVarying decl.varying) l χ (Cs.rename (Ren.weakenN _))
  rw [TypeDeclaration.varyingTelescope_subst, InstanceArgs.boundVarying_subst_append, ← hu,
    InstanceArgs.withVarying_split, Motives.subst_rename_weakenN_append] at h
  exact h

/-- The arguments of the instance of the branches of a recursor, substituted by a closed
substitution followed by the arguments that vary of closed arguments whose uniform arguments are
those of the recursor substituted, are these closed arguments. -/
theorem InstanceArgs.boundVarying_subst_append_of {Γ : Scope} (σ : Subst 0 [] Γ)
    {decl : TypeDeclaration} (as : InstanceArgs 0 Γ decl.scope) {a : InstanceArgs 0 [] decl.scope}
    (hu : a.uniform decl.varying = (as.subst σ).uniform decl.varying) :
    (as.boundVarying decl.varying).subst (Subst.append σ (a.varying decl.varying).toSubst) = a := by
  rw [InstanceArgs.boundVarying_subst_append, ← hu, InstanceArgs.withVarying_split]

/-- The liftings that give the types of a block two motives of the same level and ownership give
them the same results. -/
theorem Lifting.ofMotives_sameBlockResults {Δ : Scope} {names : List Name} {qs : List Quality}
    {ls₁ ls₂ : List (Level 0)} {ps : List Grade} {n : Nat}
    {Θ₁ Θ₂ : Telescope 0 [] (List.replicate n ⟨.zero, .zero⟩)}
    {as₁ as₂ : InstanceArgs 0 [] (Δ.extend n)} {l : Level 0} {χ : Grade} {Cs₁ Cs₂ : Motives 0 []} :
    (Lifting.ofMotives names qs ls₁ ps Θ₁ as₁ l χ Cs₁).SameBlockResults
      (Lifting.ofMotives names qs ls₂ ps Θ₂ as₂ l χ Cs₂) := by
  intro D b₁ b₂ h₁ h₂
  obtain ⟨-, _, -, rfl⟩ := Lifting.ofMotives_block_inv h₁
  obtain ⟨-, _, -, rfl⟩ := Lifting.ofMotives_block_inv h₂
  exact .refl _

theorem Lifting.ofMotives_block_of {Γ Δ : Scope} {names : List Name} {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} {n : Nat}
    {Θ : Telescope 0 Γ (List.replicate n ⟨.zero, .zero⟩)} {as : InstanceArgs 0 Γ (Δ.extend n)}
    {l : Level 0} {χ : Grade} {Cs : Motives 0 Γ} {D : Name} (hD : D ∈ names)
    {C : Term 0 ((Γ.extend (List.replicate n (⟨.zero, .zero⟩ : Parameter)).length).extend 1)}
    (hC : Cs.get (names.idxOf D) = some ⟨_, C⟩) :
    ∃ b, (Lifting.ofMotives names qs ls ps Θ as l χ Cs).block D = some b := by
  unfold Lifting.ofMotives
  simp only [hD, ↓reduceIte, hC]
  exact ⟨_, dite_eq_left trivial⟩


theorem Term.atCtor_subst_append {Γ Δ : Scope} (σ : Subst 0 [] Γ) (C : Term 0 (.var :: Γ))
    (D : Name) (qs : List Quality) (ls : List (Level 0)) (ps : List Grade) (as : InstanceArgs 0 Γ Δ)
    (c : Name) {fs : List Parameter} (ts : Args 0 [] fs) :
    (C.atCtor D qs ls ps as c fs).subst (Subst.append σ ts.toSubst) =
      (C.subst (Subst.lift σ)).subst₀
        (Subst₀.single (.ctor D qs ls ps (as.subst σ) c ts.terms)) := by
  rw [← Term.subst_append, Term.atCtor_subst, ← Term.instantiate_eq_subst, Term.atCtor_instantiate]

/-- The instances of a motive at equal terms are equal in its sort. -/
theorem ValidEqTermΓ.motive_sort {Γ : Scope} {ctx : Context 0 Γ} {A : Term 0 Γ}
    {C C' : Term 0 (.var :: Γ)} {κ : Universe 0}
    (hC : ValidEqTermΓ sig ι (ctx.var A) C C' (.sort κ)) {σ₁ σ₂ : Subst 0 [] Γ}
    {a₁ a₂ : Term 0 []} (hσ : EqSubst sig ι ctx σ₁ σ₂)
    (ha : ValidEqTerm₀ sig ι a₁ a₂ (A.subst σ₁)) :
    ValidEqTerm₀ sig ι ((C.subst (Subst.lift σ₁)).subst₀ (Subst₀.single a₁))
      ((C'.subst (Subst.lift σ₂)).subst₀ (Subst₀.single a₂)) (.sort κ) := by
  rw [Term.subst_lift_single, Term.subst_lift_single]
  exact hC.2 _ _ ((EqSubst.var_iff ctx A (Subst.append (n := 1) σ₁ (Subst.closedSingle a₁))
    (Subst.append (n := 1) σ₂ (Subst.closedSingle a₂))).2 ⟨hσ, ha⟩)

theorem ValidTermΓ.motive {Γ : Scope} {ctx : Context 0 Γ} {A : Term 0 Γ} {C : Term 0 (.var :: Γ)}
    {κ : Universe 0} (hC : ValidTermΓ sig ι (ctx.var A) C (.sort κ)) {σ₁ σ₂ : Subst 0 [] Γ}
    {a₁ a₂ : Term 0 []} (hσ : EqSubst sig ι ctx σ₁ σ₂)
    (ha : ValidEqTerm₀ sig ι a₁ a₂ (A.subst σ₁)) :
    ValidEqType₀ sig ι ((C.subst (Subst.lift σ₁)).subst₀ (Subst₀.single a₁))
      ((C.subst (Subst.lift σ₂)).subst₀ (Subst₀.single a₂)) :=
  (hC.motive_sort hσ ha).sortType

theorem ValidTermΓ.motive_prop {Γ : Scope} {ctx : Context 0 Γ} {A : Term 0 Γ}
    {C : Term 0 (.var :: Γ)} {κ : Universe 0} (hC : ValidTermΓ sig ι (ctx.var A) C (.sort κ))
    (hκ : κ.quality = .prop) {σ : Subst 0 [] Γ} {a : Term 0 []} (hσ : EqSubst sig ι ctx σ σ)
    (ha : ValidEqTerm₀ sig ι a a (A.subst σ)) :
    ComputesToProp sig ι ((C.subst (Subst.lift σ)).subst₀ (Subst₀.single a)) := by
  rw [Term.subst_lift_single]
  exact (hC.2 _ _ ((EqSubst.var_iff ctx A (Subst.append (n := 1) σ (Subst.closedSingle a))
    (Subst.append (n := 1) σ (Subst.closedSingle a))).2 ⟨hσ, ha⟩)).computesToProp hκ

theorem Terms.RecRel.mono {Q Q' : Name → TermRel} :
    (rs : List (Option Name)) → {ts₁ ts₂ : Terms 0 []} →
      (∀ D, some D ∈ rs → ∀ t₁ t₂, Q D t₁ t₂ → Q' D t₁ t₂) → Terms.RecRel Q rs ts₁ ts₂ →
        Terms.RecRel Q' rs ts₁ ts₂
  | some D :: rs, .cons _ _, .cons _ _, h, hqs => by
    simp only [Terms.RecRel] at hqs ⊢
    exact ⟨h D (List.mem_cons_self ..) _ _ hqs.1,
      Terms.RecRel.mono rs (fun D hD => h D (List.mem_cons_of_mem _ hD)) hqs.2⟩
  | none :: rs, .cons _ _, .cons _ _, h, hs =>
    Terms.RecRel.mono rs (fun D hD => h D (List.mem_cons_of_mem _ hD)) hs
  | [], _, _, _, _ | some _ :: _, .nil, _, _, _ | none :: _, .nil, _, _, _
  | some _ :: _, .cons _ _, .nil, _, _ | none :: _, .cons _ _, .nil, _, _ => trivial

/-- The recursors of the block, at two equal closed arguments `a₁` and `a₂` of the parameters whose
uniform arguments are those of the recursors substituted, on a constructor applied to equal terms of
its fields whose recursive results are equal, step to equal branches of the motive at the
constructor, at the arguments that vary of `a₁`. -/
theorem ValidEqTerm₀.recursorBranch (hlifts : LiftingPremises sig ι) {Γ : Scope}
    {ctx : Context 0 Γ} {decl : TypeDeclaration} (hdecl : .typeDeclaration decl ∈ sig)
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} (hT : T ∈ decl.dataTypes)
    {con : Constructor decl.sorts decl.grades decl.levels decl.scope} (hcon : con ∈ T.constructors)
    {qs : List Quality} {ls₁ ls₂ : List (Level 0)} {ps : List Grade}
    (hI₁ : decl.AsMany qs ls₁ ps) (hI₂ : decl.AsMany qs ls₂ ps)
    (hls : Level.ListEquiv ls₁ ls₂)
    {as₁ as₂ : InstanceArgs 0 Γ decl.scope} {r ς χ : Grade}
    {Cs₁ Cs₂ : Motives 0 Γ} {us₁ us₂ : Branches 0 Γ} {κ : Universe 0}
    (hCs₂ : ∀ j T', decl.dataTypes[j]? = some T' →
      ∃ C', Cs₂.get j = some ⟨decl.varyingParams.length, C'⟩)
    (hus₁ : ∀ c : decl.DataCase,
      ∃ u, us₁.get c.i = some ⟨decl.varyingParams.length, (c.con.params hI₁.inst).length,
        (c.con.nestResultParams hI₁.inst decl.names).length, u⟩)
    (hus₂ : ∀ c : decl.DataCase,
      ∃ u, us₂.get c.i = some ⟨decl.varyingParams.length, (c.con.params hI₁.inst).length,
        (c.con.nestResultParams hI₁.inst decl.names).length, u⟩)
    {Rs₁ Rs₂ : (con : Constructor decl.sorts decl.grades decl.levels decl.scope) →
      Telescope 0 ((Γ.extend decl.varyingParams.length).extend (con.params hI₁.inst).length)
        (con.nestResultParams hI₁.inst decl.names)}
    (hRs₁ : ∀ c : decl.DataCase,
      ∃ πs, Constructor.ResultTypes sig ⟨κ.quality, r, ς⟩ c.con hI₁.inst decl.names
        hI₁.levelSubst (as₁.boundVarying decl.varying)
        (decl.motivesLifting hI₁ as₁ κ.level χ Cs₁) (Rs₁ c.con) πs)
    (hRs₂ : ∀ c : decl.DataCase,
      ∃ πs, Constructor.ResultTypes sig ⟨κ.quality, r, ς⟩ c.con hI₁.inst decl.names
        hI₂.levelSubst (as₂.boundVarying decl.varying)
        (decl.motivesLifting hI₂ as₂ κ.level χ Cs₂) (Rs₂ c.con) πs)
    (hut : ∀ (c : decl.DataCase) C' u₁ u₂,
      Cs₁.get c.j = some ⟨decl.varyingParams.length, C'⟩ →
      us₁.get c.i = some ⟨decl.varyingParams.length, (c.con.params hI₁.inst).length,
        (c.con.nestResultParams hI₁.inst decl.names).length, u₁⟩ →
      us₂.get c.i = some ⟨decl.varyingParams.length, (c.con.params hI₁.inst).length,
        (c.con.nestResultParams hI₁.inst decl.names).length, u₂⟩ →
      ValidEqTermΓ sig ι
        (hI₁.branchContext ctx as₁ c.con (Rs₁ c.con))
        u₁ u₂
        (hI₁.branchType C' as₁ c))
    {σ₁ σ₂ : Subst 0 [] Γ} (hσ : EqSubst sig ι ctx σ₁ σ₂) {a₁ a₂ : InstanceArgs 0 [] decl.scope}
    (ha : EqSubst sig ι hI₁.params a₁.toSubst
      a₂.toSubst)
    (hu₁ : a₁.uniform decl.varying = (as₁.subst σ₁).uniform decl.varying)
    (hu₂ : a₂.uniform decl.varying = (as₂.subst σ₂).uniform decl.varying)
    {C' : Term 0 ((Γ.extend decl.varyingParams.length).extend 1)}
    (hC' : Cs₁.get (decl.names.idxOf T.name) = some ⟨decl.varyingParams.length, C'⟩)
    (ts₁ ts₂ : Args 0 [] (con.params hI₁.inst))
    (hts : EqSubst sig ι (Context.empty.append (con.fieldsAt hI₁.inst hI₁.levelSubst a₁))
      ts₁.toSubst ts₂.toSubst)
    {E : IndexRel (Term 0 [])}
    (hE : ∀ D A₁ A₂ A₁' A₂', E D A₁ A₂ → Term.LevelEquiv A₁ A₁' → Term.LevelEquiv A₂ A₂' →
      E D A₁' A₂')
    {n : Nat} {s : Quality} {L : Name → NestLeaf}
    (hL : ∀ D, ResultLeaf sig ι ⟨κ.quality, r, ς⟩
      (Lifting.ofMotives decl.names qs ls₁ ps (hI₁.varyingTelescope a₁)
        a₁ κ.level χ (Cs₁.subst σ₁))
      (Lifting.ofMotives decl.names qs ls₂ ps (hI₂.varyingTelescope a₂)
        a₂ κ.level χ (Cs₂.subst σ₂))
      (.ofBlock (Term.recursorAt r ς χ qs ls₁ ps a₁ κ (Cs₁.subst σ₁) (us₁.subst σ₁)))
      (.ofBlock (Term.recursorAt r ς χ qs ls₂ ps a₂ κ (Cs₂.subst σ₂) (us₂.subst σ₂))) E D (L D))
    (hLc : ∀ D, LeafCongr sig ι (L D))
    (hN : Terms.NestedRel sig ι n s L ((con.fields hI₁.inst).nest decl.names)
      (con.fieldsAt hI₁.inst hI₁.levelSubst a₁) ts₁.terms ts₂.terms)
    (hP : Terms.Positions sig ι E .field ((con.fields hI₁.inst).nest decl.names)
      ((con.fieldsAt hI₁.inst hI₁.levelSubst a₁).typesAt ts₁)
      ((con.fieldsAt hI₁.inst hI₂.levelSubst a₂).typesAt ts₂)) :
    EqSubst sig ι (Context.empty.append (con.fieldsAt hI₁.inst hI₁.levelSubst a₁)) ts₁.toSubst
      ts₁.toSubst ∧
    ∃ v₁ v₂, ValidEqTerm₀ sig ι v₁ v₂
        ((C'.subst (Subst.lift (Subst.append σ₁ (a₁.varying decl.varying).toSubst))).subst₀
          (Subst₀.single (.ctor T.name qs ls₁ ps a₁ con.name ts₁.terms))) ∧
      (κ.quality = .type → ∀ {qs'' : List Quality} {ls'' : List (Level 0)} {ps'' : List Grade}
        {Δ'' : Scope} {as'' : InstanceArgs 0 [] Δ''},
        Red (sig.interpret ι) (.recursor r ς χ T.name qs ls₁ ps a₁
          (.ctor T.name qs'' ls'' ps'' as'' con.name ts₁.terms) κ (Cs₁.subst σ₁)
          (us₁.subst σ₁)) v₁) ∧
      (κ.quality = .type → ∀ {qs'' : List Quality} {ls'' : List (Level 0)} {ps'' : List Grade}
        {Δ'' : Scope} {as'' : InstanceArgs 0 [] Δ''},
        Red (sig.interpret ι) (.recursor r ς χ T.name qs ls₂ ps a₂
          (.ctor T.name qs'' ls'' ps'' as'' con.name ts₂.terms) κ (Cs₂.subst σ₂)
          (us₂.subst σ₂)) v₂) := by
  have hd := hlifts.distinct
  have hnd : decl.names.Nodup := hd.nodup hdecl
  obtain ⟨i, j, hi, hj⟩ := TypeDeclaration.exists_cases hT hcon
  rw [TypeDeclaration.idxOf_dataTypes hnd hj] at hC'
  obtain ⟨u₁, hu₁'⟩ := hus₁ ⟨i, j, T, con, hi⟩
  obtain ⟨u₂, hu₂'⟩ := hus₂ ⟨i, j, T, con, hi⟩
  have hρ₁ := TypeDeclaration.motivesLifting_substitutes_append σ₁ decl hI₁ as₁
    κ.level χ Cs₁ hu₁
  have hρ₂ := TypeDeclaration.motivesLifting_substitutes_append σ₂ decl hI₂ as₂
    κ.level χ Cs₂ hu₂
  have hba₁ := InstanceArgs.boundVarying_subst_append_of σ₁ as₁ hu₁
  have hba₂ := InstanceArgs.boundVarying_subst_append_of σ₂ as₂ hu₂
  obtain ⟨πs₁, hR₁⟩ := hRs₁ ⟨i, j, T, con, hi⟩
  obtain ⟨rs₁, hrs₁⟩ := Constructor.ResultTypes.exists_resultTerms hd hlifts.order (fun _ => rfl)
    (fun _ => rfl) (hR₁.subst hρ₁)
    (hd.notLifting_of_nest hdecl hT con _) (Lifting.ofMotives_varying _ _ _ _ _ _ _ _ _)
    (Term.recursorAt r ς χ qs ls₁ ps a₁ κ (Cs₁.subst σ₁) (us₁.subst σ₁)) ts₁
  obtain ⟨πs₂, hR₂⟩ := hRs₂ ⟨i, j, T, con, hi⟩
  obtain ⟨rs₂, hrs₂⟩ := Constructor.ResultTypes.exists_resultTerms hd hlifts.order (fun _ => rfl)
    (fun _ => rfl) (hR₂.subst hρ₂)
    (hd.notLifting_of_nest hdecl hT con _) (Lifting.ofMotives_varying _ _ _ _ _ _ _ _ _)
    (Term.recursorAt r ς χ qs ls₂ ps a₂ κ (Cs₂.subst σ₂) (us₂.subst σ₂)) ts₂
  have hrs₁' := hrs₁
  rw [hba₁] at hrs₁'
  have hrs₂' := hrs₂
  rw [hba₂] at hrs₂'
  have hb := hut ⟨i, j, T, con, hi⟩ C' u₁ u₂ hC' hu₁' hu₂'
  dsimp only [TypeDeclaration.AsMany.branchContext, TypeDeclaration.AsMany.branchType] at hb
  have hvar := EqSubst.append_varyingTelescope hI₁.inst hI₁.levelSubst as₁ hσ ha
    (hu₁ ▸ InstanceArgs.LevelEquiv.refl _)
  have hfs := (EqSubst.append_append_iff _ _ _ _ _ _).2 ⟨hvar, by
    rw [Constructor.fieldsAt_subst, hba₁]
    exact hts⟩
  have hθ := hfs.left (ValidCtx₀.append_left hb.1.1)
  have hblock : ∀ D b, (Lifting.ofMotives decl.names qs ls₁ ps
      (hI₁.varyingTelescope a₁) a₁ κ.level χ (Cs₁.subst σ₁)).block D =
        some b →
      ∃ b', (Lifting.ofMotives decl.names qs ls₂ ps
        (hI₂.varyingTelescope a₂) a₂ κ.level χ
          (Cs₂.subst σ₂)).block D = some b' := fun D b hb => by
    obtain ⟨hD, -⟩ := Lifting.ofMotives_block_inv hb
    obtain ⟨T', hT', rfl⟩ := TypeDeclaration.mem_names_of_dataTypes hT hD
    obtain ⟨j', hj'⟩ := List.mem_iff_getElem?.1 hT'
    obtain ⟨C₂, hC₂⟩ := hCs₂ j' T' hj'
    rw [← TypeDeclaration.idxOf_dataTypes hnd hj'] at hC₂
    exact Lifting.ofMotives_block_of hD (Motives.get_subst σ₂ hC₂)
  have hres := EqSubst.constructorResultTerms hlifts hE Lifting.ofMotives_sameBlockResults
    hblock hL hLc (hls.getFin hI₁.levels hI₂.levels) hR₁ hρ₁ hb.1.1 hθ
    (by rw [hba₁]; exact hN) (by rw [hba₁, hba₂]; exact hP) hrs₁ hrs₂
  have hb' := hb.2 _ _ ((EqSubst.append_append_iff _ (Rs₁ con) _ _ _ _).2 ⟨hfs, hres⟩)
  rw [Term.subst_append_rename_weakenN] at hb'
  erw [Term.atCtor_subst_append] at hb'
  rw [hba₁] at hb'
  have hsig : sig.HasDataType T.name decl T := ⟨hdecl, hT, rfl⟩
  have hθ' := ((EqSubst.append_append_iff _ _ _ _ _ _).1 hθ).2
  rw [Constructor.fieldsAt_subst, hba₁] at hθ'
  exact ⟨hθ', _, _, hb', fun hq => Red.iota_subst hsig hi σ₁ hI₁ a₁ ts₁ hu₁' hrs₁' hq,
    fun hq => Red.iota_subst hsig hi σ₂ hI₂ a₂ ts₂ hu₂' hrs₂' hq⟩

/-- The motive of a type of the block, at the arguments that vary of an instance of the support of
the relation between the instances, at the uniform arguments of the recursor substituted, is a type
at two equal terms of this instance, equal at both, and a proposition when the motives are. -/
theorem ValidRecursorPremises.motive {Γ : Scope} {ctx : Context 0 Γ} {decl : TypeDeclaration}
    (hv : ValidTypeDeclaration sig ι decl) {qs : List Quality} {ls : List (Level 0)}
    {ps : List Grade} {hI : decl.AsMany qs ls ps} (hadm : decl.constraint hI.inst)
    {as : InstanceArgs 0 Γ decl.scope} {Cs : Motives 0 Γ} {us : Branches 0 Γ} {κ : Universe 0}
    (hprem : ValidRecursorPremises sig ι ctx decl qs ls ps hI as Cs us κ) {σ : Subst 0 [] Γ}
    (hσ : EqSubst sig ι ctx σ σ) {j : Nat}
    {T' : DataType decl.sorts decl.grades decl.levels decl.scope}
    (hj : decl.dataTypes[j]? = some T')
      {C' : Term 0 ((Γ.extend decl.varyingParams.length).extend 1)}
    (hC' : Cs.get j = some ⟨decl.varyingParams.length, C'⟩) (bs : Args 0 [] decl.varyingParams)
    (hb : decl.instanceRel sig ι hI.inst (fun i => (hI.levelSubst i).closedValue) T'.name
      (.inst T'.name qs ls ps (((as.subst σ).uniform decl.varying).withVarying bs))
        (.inst T'.name qs ls ps (((as.subst σ).uniform decl.varying).withVarying bs)))
    {a b : Term 0 []}
      (hab : ValidEqTerm₀ sig ι a b
        (.inst T'.name qs ls ps (((as.subst σ).uniform decl.varying).withVarying bs))) :
    ValidEqTerm₀ sig ι ((C'.subst (Subst.lift (Subst.append σ bs.toSubst))).subst₀
        (Subst₀.single a))
      ((C'.subst (Subst.lift (Subst.append σ bs.toSubst))).subst₀ (Subst₀.single b)) (.sort κ) ∧
    (κ.quality = .prop → ComputesToProp sig ι
      ((C'.subst (Subst.lift (Subst.append σ bs.toSubst))).subst₀ (Subst₀.single a))) := by
  obtain ⟨_, _, _, _, e₁, e₂, -, -, ha⟩ :=
      decl.instanceRel_inv hI (hv.params hI.inst hadm _) hb
  cases e₁
  cases e₂
  have hvar := EqSubst.append_varyingTelescope hI.inst hI.levelSubst as hσ ha
    (by rw [InstanceArgs.uniform_withVarying]; exact InstanceArgs.LevelEquiv.refl _)
  rw [InstanceArgs.varying_withVarying] at hvar
  have hCv := hprem.motives_valid j T' C' hj hC'
  have hi := InstanceArgs.boundVarying_subst_append_of σ as
    (a := ((as.subst σ).uniform decl.varying).withVarying bs) (InstanceArgs.uniform_withVarying _ _)
  rw [InstanceArgs.varying_withVarying] at hi
  have hab' : ValidEqTerm₀ sig ι a b ((Term.inst T'.name qs ls ps
      (as.boundVarying decl.varying)).subst (Subst.append σ bs.toSubst)) := by
    rw [Term.subst, hi]
    exact hab
  exact ⟨hCv.motive_sort hvar hab', fun hq => hCv.motive_prop hq hvar (hab'.trans hab'.symm)⟩

/-- The fields of a constructor at two equal arguments of the parameters, at equal terms, are at
positions of these arguments, at the levels of the first instance and at any levels of the same
values for the second one. -/
theorem ValidTypeDeclaration.positions (hd : sig.Distinct) {decl : TypeDeclaration}
    (hdecl : .typeDeclaration decl ∈ sig) (hv : ValidTypeDeclaration sig ι decl)
    {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hI : decl.AsMany qs ls ps)
    (hadm : decl.constraint hI.inst) {ls' : List (Level 0)} (hI' : decl.AsMany qs ls' ps)
    (hρ' : (fun i => (hI.levelSubst i).closedValue) = (fun i => (hI'.levelSubst i).closedValue))
    {T' : DataType decl.sorts decl.grades decl.levels decl.scope} (hT' : T' ∈ decl.dataTypes)
    {con : Constructor decl.sorts decl.grades decl.levels decl.scope} (hcon : con ∈ T'.constructors)
    {a₁ a₂ : InstanceArgs 0 [] decl.scope}
    (ha : EqSubst sig ι hI.params a₁.toSubst
      a₂.toSubst) (ts₁ ts₂ : Args 0 [] (con.params hI.inst))
    (hts : EqSubst sig ι (Context.empty.append (con.fieldsAt hI.inst hI.levelSubst a₁))
      ts₁.toSubst ts₂.toSubst) :
    Terms.Positions sig ι
      (((decl.params hI.inst).atLevels fun i => (hI.levelSubst i).closedValue).positionRel
        sig ι (fun D => (decl.blockInstance hI.inst D (.identity decl.scope)).atLevels
          fun i => (hI.levelSubst i).closedValue) decl.varying a₁.toSubst a₂.toSubst) .field
      ((con.fields hI.inst).nest decl.names)
      ((con.fieldsAt hI.inst hI.levelSubst a₁).typesAt ts₁)
      ((con.fieldsAt hI.inst hI'.levelSubst a₂).typesAt ts₂) := by
  have hF := hv.fieldsAtClosedLevels hI hadm ha T' hT' con hcon
  have hts' := EqSubst.levelEquiv (Context.LevelEquiv.append .empty
    (Constructor.fields_atLevels_subst con hI a₁).symm) hts
  have h₂ := Constructor.fields_atLevels_subst con hI' a₂
  rw [← hρ'] at h₂
  have hP₀ := ValidEqFields₀.positions _ (fun _ => rfl) (fun i D hr A₁ A₂ hA => by
    have hD := Telescope.nestAt_all decl.names (con.fields hI.inst) i
    rw [Telescope.nestAt, hr] at hD
    cases hD with
    | direct hD => exact ⟨_, decl.instanceRel_isTypeOfSort hdecl hI hD hA.1⟩) hF hts'
  exact hP₀.levelEquiv hd
    (fun _ _ _ _ _ h h₁ h₂ => by exact Context.positionRel_levelEquiv h h₁ h₂)
    ((Constructor.fields_atLevels_subst con hI a₁).typesAt (Args.LevelEquiv.refl _))
    (h₂.typesAt (Args.LevelEquiv.refl _))

/-- The closed case of `(rec_≡)` at two instances of the support of the relation between the
instances, each at the uniform arguments of its recursor and at closed arguments that vary, with the
motive at the arguments that vary of the first one and at its term. -/
theorem ValidEqTerm₀.recursor_varying {sigT : Signature} {Γ : Scope} {ctx : Context 0 Γ}
    (hent : sig.ValidEntries ι sigT) (hlifts : LiftingPremises sig ι)
    {decl : TypeDeclaration} {D : Name}
    {T₀ : DataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sigT.HasDataType D decl T₀) {qs : List Quality} {ls₁ ls₂ : List (Level 0)}
    {ps : List Grade} (hI₁ : decl.AsMany qs ls₁ ps)
    (hI₂ : decl.AsMany qs ls₂ ps)
    (hls : Level.ListEquiv ls₁ ls₂) (hadm : decl.constraint hI₁.inst)
    {as₁ as₂ : InstanceArgs 0 Γ decl.scope} {r ς χ : Grade} {Cs₁ Cs₂ : Motives 0 Γ}
    {us₁ us₂ : Branches 0 Γ} {κ : Universe 0} (hctx : ValidCtx₀ sig ι ctx)
    (has : ValidEqInstanceArgsΓ sig ι ctx as₁ as₂
      hI₁.params)
    (hprem₁ : ValidRecursorPremises sig ι ctx decl qs ls₁ ps hI₁ as₁ Cs₁ us₁ κ)
    (hCs₂ : ∀ j T', decl.dataTypes[j]? = some T' →
      ∃ C', Cs₂.get j = some ⟨decl.varyingParams.length, C'⟩)
    (hus₂ : ∀ c : decl.DataCase,
      ∃ u, us₂.get c.i = some ⟨decl.varyingParams.length, (c.con.params hI₁.inst).length,
        (c.con.nestResultParams hI₁.inst decl.names).length, u⟩)
    {Rs₁ Rs₂ : (con : Constructor decl.sorts decl.grades decl.levels decl.scope) →
      Telescope 0 ((Γ.extend decl.varyingParams.length).extend (con.params hI₁.inst).length)
        (con.nestResultParams hI₁.inst decl.names)}
    (hRs₁ : ∀ c : decl.DataCase,
      ∃ πs, Constructor.ResultTypes sig ⟨κ.quality, r, ς⟩ c.con hI₁.inst decl.names
        hI₁.levelSubst (as₁.boundVarying decl.varying)
        (decl.motivesLifting hI₁ as₁ κ.level χ Cs₁) (Rs₁ c.con) πs)
    (hRs₂ : ∀ c : decl.DataCase,
      ∃ πs, Constructor.ResultTypes sig ⟨κ.quality, r, ς⟩ c.con hI₁.inst decl.names
        hI₂.levelSubst (as₂.boundVarying decl.varying)
        (decl.motivesLifting hI₂ as₂ κ.level χ Cs₂) (Rs₂ c.con) πs)
    (hut : ∀ (c : decl.DataCase) C' u₁ u₂,
      Cs₁.get c.j = some ⟨decl.varyingParams.length, C'⟩ →
      us₁.get c.i = some ⟨decl.varyingParams.length, (c.con.params hI₁.inst).length,
        (c.con.nestResultParams hI₁.inst decl.names).length, u₁⟩ →
      us₂.get c.i = some ⟨decl.varyingParams.length, (c.con.params hI₁.inst).length,
        (c.con.nestResultParams hI₁.inst decl.names).length, u₂⟩ →
      ValidEqTermΓ sig ι
        (hI₁.branchContext ctx as₁ c.con (Rs₁ c.con))
        u₁ u₂
        (hI₁.branchType C' as₁ c))
    (hκ : (decl.sort hI₁.inst).quality = .prop → decl.cases ≠ [] →
      κ.quality = .prop)
    {σ₁ σ₂ : Subst 0 [] Γ} (hσ : EqSubst sig ι ctx σ₁ σ₂) {h' : Nat}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope}
    {C₁ : Term 0 ((Γ.extend decl.varyingParams.length).extend 1)}
    (hh : decl.dataTypes[h']? = some T) (hC : Cs₁.get h' = some ⟨decl.varyingParams.length, C₁⟩)
    {bs₁ bs₂ : Args 0 [] decl.varyingParams}
    (hA₀ : decl.instanceRel sig ι hI₁.inst (fun i => (hI₁.levelSubst i).closedValue) T.name
      (.inst T.name qs ls₁ ps (((as₁.subst σ₁).uniform decl.varying).withVarying bs₁))
      (.inst T.name qs ls₁ ps (((as₂.subst σ₂).uniform decl.varying).withVarying bs₂)))
    {t₁ t₂ : Term 0 []}
    (ht' : ValidEqTerm₀ sig ι t₁ t₂
      (.inst T.name qs ls₁ ps (((as₁.subst σ₁).uniform decl.varying).withVarying bs₁))) :
    ValidEqTerm₀ sig ι
      (.recursor r ς χ T.name qs ls₁ ps (((as₁.subst σ₁).uniform decl.varying).withVarying bs₁) t₁ κ
        (Cs₁.subst σ₁) (us₁.subst σ₁))
      (.recursor r ς χ T.name qs ls₂ ps (((as₂.subst σ₂).uniform decl.varying).withVarying bs₂) t₂ κ
        (Cs₂.subst σ₂) (us₂.subst σ₂))
      ((C₁.subst (Subst.lift (Subst.append σ₁ bs₁.toSubst))).subst₀ (Subst₀.single t₁)) := by
  obtain ⟨hsig, hv⟩ := hent.hasDataType h
  obtain ⟨hdecl, -, -⟩ := id hsig
  have hT : T ∈ decl.dataTypes := List.mem_of_getElem? hh
  have hd := hctx.distinct
  have hnd : decl.names.Nodup := hd.nodup hdecl
  have hidx : ∀ j T', decl.dataTypes[j]? = some T' → decl.names.idxOf T'.name = j :=
    fun _ _ hj => TypeDeclaration.idxOf_dataTypes hnd hj
  have hσ₁ := hσ.left hctx
  have hA := has.2 σ₁ σ₂ hσ
  have hE := decl.instanceRel_indexData (sig := sig) (ι := ι) hI₁ (hv.params hI₁.inst hadm _)
  have hρ := hls.closedValues hI₁.levels hI₂.levels
  have hI : ∀ D' (a : InstanceArgs 0 [] decl.scope), Computesι sig ι (.inst D' qs ls₁ ps a)
      (.inst D' qs ls₁ ps a) := fun _ _ => (Whnf.inst ..).computes
  -- The equality of the arguments of two related instances at the levels of the declaration.
  have hEinv : ∀ {D'} {a₁ a₂ : InstanceArgs 0 [] decl.scope},
      decl.instanceRel sig ι hI₁.inst (fun i => (hI₁.levelSubst i).closedValue) D'
        (.inst D' qs ls₁ ps a₁) (.inst D' qs ls₁ ps a₂) →
      EqSubst sig ι hI₁.params a₁.toSubst
        a₂.toSubst := fun he => by
    obtain ⟨_, _, _, _, e₁, e₂, -, -, h⟩ :=
      decl.instanceRel_inv hI₁ (hv.params hI₁.inst hadm _) he
    cases e₁
    cases e₂
    exact h
  -- The motive of a type of the block at the arguments that vary of an instance of the support, at
  -- two equal terms of this instance.
  have hmot : ∀ {T'} (hT' : T' ∈ decl.dataTypes) {C'}
      (hC' : Cs₁.get (decl.names.idxOf T'.name) = some ⟨decl.varyingParams.length, C'⟩)
      (bs : Args 0 [] decl.varyingParams),
      decl.instanceRel sig ι hI₁.inst (fun i => (hI₁.levelSubst i).closedValue) T'.name
        (.inst T'.name qs ls₁ ps (((as₁.subst σ₁).uniform decl.varying).withVarying bs))
        (.inst T'.name qs ls₁ ps (((as₁.subst σ₁).uniform decl.varying).withVarying bs)) →
      ∀ {a b : Term 0 []}, ValidEqTerm₀ sig ι a b
        (.inst T'.name qs ls₁ ps (((as₁.subst σ₁).uniform decl.varying).withVarying bs)) →
      ValidEqType₀ sig ι ((C'.subst (Subst.lift (Subst.append σ₁ bs.toSubst))).subst₀
          (Subst₀.single a))
        ((C'.subst (Subst.lift (Subst.append σ₁ bs.toSubst))).subst₀ (Subst₀.single b)) ∧
      (κ.quality = .prop → ComputesToProp sig ι
        ((C'.subst (Subst.lift (Subst.append σ₁ bs.toSubst))).subst₀ (Subst₀.single a))) :=
      fun {T'} hT' {C'} hC' bs hb {a b} hab => by
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hT'
    rw [hidx j T' hj] at hC'
    exact (hprem₁.motive hv hadm hσ₁ hj hC' bs hb hab).imp ValidEqTerm₀.sortType id
  -- The recursors at two terms that compute to two canonical terms whose recursors are equal.
  have hlift : ∀ {T'} (hT' : T' ∈ decl.dataTypes) {C'}
      (hC' : Cs₁.get (decl.names.idxOf T'.name) = some ⟨decl.varyingParams.length, C'⟩)
      (bs : Args 0 [] decl.varyingParams) (b₂ : InstanceArgs 0 [] decl.scope),
      decl.instanceRel sig ι hI₁.inst (fun i => (hI₁.levelSubst i).closedValue) T'.name
        (.inst T'.name qs ls₁ ps (((as₁.subst σ₁).uniform decl.varying).withVarying bs))
        (.inst T'.name qs ls₁ ps (((as₁.subst σ₁).uniform decl.varying).withVarying bs)) →
      ∀ {a a' v w : Term 0 []}, RedStar (sig.interpret ι) a v → RedStar (sig.interpret ι) a' w →
      ValidEqTerm₀ sig ι a a
        (.inst T'.name qs ls₁ ps (((as₁.subst σ₁).uniform decl.varying).withVarying bs)) →
      ValidEqTerm₀ sig ι
        (.recursor r ς χ T'.name qs ls₁ ps (((as₁.subst σ₁).uniform decl.varying).withVarying bs)
          v κ (Cs₁.subst σ₁) (us₁.subst σ₁))
        (.recursor r ς χ T'.name qs ls₂ ps b₂ w κ (Cs₂.subst σ₂) (us₂.subst σ₂))
        ((C'.subst (Subst.lift (Subst.append σ₁ bs.toSubst))).subst₀ (Subst₀.single v)) →
      ValidEqTerm₀ sig ι
        (.recursor r ς χ T'.name qs ls₁ ps (((as₁.subst σ₁).uniform decl.varying).withVarying bs)
          a κ (Cs₁.subst σ₁) (us₁.subst σ₁))
        (.recursor r ς χ T'.name qs ls₂ ps b₂ a' κ (Cs₂.subst σ₂) (us₂.subst σ₂))
        ((C'.subst (Subst.lift (Subst.append σ₁ bs.toSubst))).subst₀ (Subst₀.single a)) :=
      fun {T'} hT' {C'} hC' bs b₂ hb {a a' v w} hvA haw haE hP => by
    have hva := (ValidEqTerm₀.redStar_iff hd hvA).1 haE
    have hP' := hP.conv (hmot hT' hC' bs hb hva).1
    cases hq : κ.quality
    · exact (ValidEqTerm₀.redStar_iff hd (RedStar.recursor hvA hq)).2
        ((ValidEqTerm₀.redStar_iff hd (RedStar.recursor haw hq)).2 hP'.symm).symm
    · exact hP'.prop_any hd ((hmot hT' hC' bs hb haE).2 hq)
  have htσ := ht'.trans ht'.symm
  have hCT : Cs₁.get (decl.names.idxOf T.name) = some ⟨decl.varyingParams.length, C₁⟩ :=
    (hidx h' T hh).symm ▸ hC
  cases hs : (decl.sort hI₁.inst).quality
  · have hm := hv.blockMono hd hdecl hI₁ hadm
    obtain ⟨hS, -, hbisim⟩ := hv.fieldsRelAt_premises hd hdecl hI₁ hadm
      (leaf := fun X : BlockFamily => X.leaf sig ι)
      (fun P => TermRel.computed sig ι fun v w => P (v, w))
      (fun X D _ _ h => BlockFamily.leaf_levelEquiv X D h)
      (fun X hX D B hB => funext fun t => funext fun u =>
        propext (BlockFamily.leaf_iff hE.keepsSupport hX hB t u))
    -- The equality of the block at an instance of the support is that of its terms.
    have hU : ∀ {T'}, T' ∈ decl.dataTypes → ∀ {B}, decl.instanceRel sig ι hI₁.inst
        (fun i => (hI₁.levelSubst i).closedValue) T'.name B B →
        ∃ R, UnivRel sig ι hI₁.sort.level.closedValue
          (fun m _ => levelRel sig ι m) B R ∧
          R = DataType.blockRel decl.dataTypes
            (decl.instanceRel sig ι hI₁.inst fun i => (hI₁.levelSubst i).closedValue)
            (fun X => decl.fieldsRelAt sig ι hI₁ (X.leaf sig ι)) T'.name B :=
        fun {T'} hT' {B} hB => by
      obtain ⟨ls', as', hls', rfl⟩ := hE.support _ _ hB
      exact ⟨_, hv.univRel_at hd hdecl hI₁ hadm hs hT' hls'.symm hB, rfl⟩
    have hval : ∀ D' B, decl.instanceRel sig ι hI₁.inst (fun i => (hI₁.levelSubst i).closedValue)
        D' B B → ∀ t u, TermRel.computed sig ι (fun v w => Family.lfp
          (decl.instanceRel sig ι hI₁.inst fun i => (hI₁.levelSubst i).closedValue)
          (DataType.blockStep decl.dataTypes
            fun X => decl.fieldsRelAt sig ι hI₁ (BlockFamily.leaf sig ι X)) D' B (v, w)) t u →
        ValidEqTerm₀ sig ι t u B := fun D' B hB t u htu => by
      obtain ⟨v, w, hv', hw', hl⟩ := htu
      obtain ⟨T', hT', rfl, -⟩ := DataType.blockRel_inv hE.isPer hm hbisim hB hl
      obtain ⟨R, hR, rfl⟩ := hU hT' hB
      obtain ⟨ls', as', -, rfl⟩ := hE.support _ _ hB
      exact FieldRel.validEqTerm hd (FieldRel.univ rfl hR) (Whnf.inst ..).computes
        ⟨v, w, hv', hw', hl⟩
    let X : BlockFamily := fun D' A p => Family.lfp
        (decl.instanceRel sig ι hI₁.inst fun i => (hI₁.levelSubst i).closedValue)
        (DataType.blockStep decl.dataTypes
          fun X => decl.fieldsRelAt sig ι hI₁ (BlockFamily.leaf sig ι X)) D' A p ∧
      ∀ C', Cs₁.get (decl.names.idxOf D') = some ⟨decl.varyingParams.length, C'⟩ →
      ∀ bs₁ bs₂ : Args 0 [] decl.varyingParams,
      decl.instanceRel sig ι hI₁.inst (fun i => (hI₁.levelSubst i).closedValue) D' A
        (.inst D' qs ls₁ ps (((as₁.subst σ₁).uniform decl.varying).withVarying bs₁)) →
      decl.instanceRel sig ι hI₁.inst (fun i => (hI₁.levelSubst i).closedValue) D' A
        (.inst D' qs ls₁ ps (((as₂.subst σ₂).uniform decl.varying).withVarying bs₂)) →
      ValidEqTerm₀ sig ι
        (.recursor r ς χ D' qs ls₁ ps (((as₁.subst σ₁).uniform decl.varying).withVarying bs₁) p.1 κ
          (Cs₁.subst σ₁) (us₁.subst σ₁))
        (.recursor r ς χ D' qs ls₂ ps (((as₂.subst σ₂).uniform decl.varying).withVarying bs₂) p.2 κ
          (Cs₂.subst σ₂) (us₂.subst σ₂))
        ((C'.subst (Subst.lift (Subst.append σ₁ bs₁.toSubst))).subst₀ (Subst₀.single p.1))
    have hX : X.Respects
        (decl.instanceRel sig ι hI₁.inst fun i => (hI₁.levelSubst i).closedValue) :=
      fun D' A A' hA p => ⟨fun ⟨h₁, h₂⟩ => ⟨(Family.lfp_respects D' A A' hA p).1 h₁,
          fun C' hC' bs₁ bs₂ e₁ e₂ => h₂ C' hC' bs₁ bs₂ ((hE.isPer D').trans hA e₁)
            ((hE.isPer D').trans hA e₂)⟩,
        fun ⟨h₁, h₂⟩ => ⟨(Family.lfp_respects D' A A' hA p).2 h₁,
          fun C' hC' bs₁ bs₂ e₁ e₂ => h₂ C' hC' bs₁ bs₂ ((hE.isPer D').trans ((hE.isPer D').symm hA)
            e₁) ((hE.isPer D').trans ((hE.isPer D').symm hA) e₂)⟩⟩
    have hXtype : ∀ D' A v w, X D' A (v, w) → ∃ k, A.IsTypeOfSort sig .type k :=
      fun D' A v w h => by
        have hA := Family.lfp_support hE.isPer h.1
        obtain ⟨T', hT', rfl, -⟩ := DataType.blockRel_inv hE.isPer hm hbisim hA h.1
        obtain ⟨R, hR, -⟩ := hU hT' hA
        exact ⟨_, hR.isTypeOfSort⟩
    have hclosed : ∀ D' A, decl.instanceRel sig ι hI₁.inst
        (fun i => (hI₁.levelSubst i).closedValue) D' A A → ∀ p,
        DataType.blockStep decl.dataTypes
          (fun X => decl.fieldsRelAt sig ι hI₁ (BlockFamily.leaf sig ι X)) X D' A p →
        X D' A p := by
      intro D' A hA ⟨v, w⟩ hp
      have hpl := hm X _ hX Family.lfp_respects (fun _ _ _ _ h => h.1) D' A hA _ hp
      refine ⟨Family.lfp_closed hm D' A hA _ hpl, fun C' hC' bs₁ bs₂ e₁ e₂ => ?_⟩
      have hÂ := (hE.isPer D').trans ((hE.isPer D').symm e₁) e₂
      have hÂ₁ := (hE.isPer D').left hÂ
      obtain ⟨T', hT', rfl, con, hcon, fs₁, fs₂, ⟨qs₁', ls₁', ps₁', Δ₁', as₁'', rfl⟩,
        ⟨qs₂', ls₂', ps₂', Δ₂', as₂'', rfl⟩, hfs⟩ :=
          (DataType.BlockBisim.step hbisim X hX D' A _ e₁ _).1 hp
      have hTel := hS X hX T' hT' con hcon ls₁ hI₁ _ hÂ₁
      obtain ⟨ts₁, ts₂, rfl, rfl⟩ := TelRel.exists_args hd hTel _ _ hfs
      have hN := TelRel.nestedRel hd hTel ((con.fields hI₁.inst).nest decl.names) (fun _ => rfl)
        _ _ hfs
      have hts := (hv.fieldsRelAt_eqSubst_univ hd hdecl hI₁ hadm hs hT' hcon hÂ₁ ts₁ ts₂).1
        (hv.fieldsMono hd hdecl hI₁ hadm X _ hX Family.lfp_respects (fun _ _ _ _ h => h.1)
          T' hT' con hcon _ hÂ₁ _ _ hfs)
      have ha := hEinv hÂ
      have hP := hv.positions hd hdecl hI₁ hadm hI₂ hρ hT' hcon ha ts₁ ts₂ hts
      have hL : ∀ D'', ResultLeaf sig ι ⟨κ.quality, r, ς⟩
          (Lifting.ofMotives decl.names qs ls₁ ps (decl.varyingTelescope hI₁.inst hI₁.levelSubst
            (((as₁.subst σ₁).uniform decl.varying).withVarying bs₁))
            (((as₁.subst σ₁).uniform decl.varying).withVarying bs₁) κ.level χ (Cs₁.subst σ₁))
          (Lifting.ofMotives decl.names qs ls₂ ps (decl.varyingTelescope hI₁.inst hI₂.levelSubst
            (((as₂.subst σ₂).uniform decl.varying).withVarying bs₂))
            (((as₂.subst σ₂).uniform decl.varying).withVarying bs₂) κ.level χ (Cs₂.subst σ₂))
          (.ofBlock (Term.recursorAt r ς χ qs ls₁ ps
            (((as₁.subst σ₁).uniform decl.varying).withVarying bs₁) κ (Cs₁.subst σ₁)
            (us₁.subst σ₁)))
          (.ofBlock (Term.recursorAt r ς χ qs ls₂ ps
            (((as₂.subst σ₂).uniform decl.varying).withVarying bs₂) κ (Cs₂.subst σ₂)
            (us₂.subst σ₂)))
          (((decl.params hI₁.inst).atLevels fun i => (hI₁.levelSubst i).closedValue).positionRel
            sig ι (fun D => (decl.blockInstance hI₁.inst D (.identity decl.scope)).atLevels
              fun i => (hI₁.levelSubst i).closedValue) decl.varying
            (((as₁.subst σ₁).uniform decl.varying).withVarying bs₁).toSubst
            (((as₂.subst σ₂).uniform decl.varying).withVarying bs₂).toSubst)
          D'' (X.leaf sig ι D'') := by
        intro D'' B₁ B₂ hB a a' hx
        obtain ⟨ls₁'', ls₂'', b₁, b₂, rfl, rfl, f₁, f₂⟩ :=
          TypeDeclaration.positionRel_inv hI₁ (hv.params hI₁.inst hadm _) hB
        rw [InstanceArgs.uniform_withVarying] at f₁ f₂
        obtain ⟨v, w, hvA, haw, hXvw⟩ := hx _ (Term.LevelEquiv.refl _)
        have hB₁ := Family.lfp_support hE.isPer hXvw.1
        obtain ⟨T'', hT'', rfl, -⟩ := DataType.blockRel_inv hE.isPer hm hbisim hB₁ hXvw.1
        refine ResultSoundAt.ofMotives_direct (fun C hC Δ _ q l p as hA₁ e₂ he₂ _ => ?_)
        obtain ⟨hΔ, -, -, -, -, has₁⟩ := Term.inst.inj hA₁
        obtain rfl := Scope.extend_inj decl.varying hΔ
        cases has₁
        obtain ⟨Δ', _, q', l', p', as', hA₂, rfl⟩ := he₂.inv_direct
        obtain ⟨hΔ', -, -, -, -, has₂⟩ := Term.inst.inj hA₂
        obtain rfl := Scope.extend_inj decl.varying hΔ'
        cases has₂
        obtain ⟨C'', hC'', rfl⟩ := Motives.get_subst_inv σ₁ hC
        dsimp only [BlockResults.ofBlock]
        rw [Term.recursorAt_motiveAt, Term.recursorAt_motiveAt, InstanceArgs.uniform_withVarying,
          InstanceArgs.uniform_withVarying, Term.motiveAt_subst_closed]
        have hÂ'' := (hE.isPer _).right f₁
        have hvw := hval _ _ hÂ'' a a'
          ⟨v, w, hvA, haw, (Family.lfp_respects _ _ _ f₁ _).1 hXvw.1⟩
        exact hlift hT'' hC'' _ _ hÂ'' hvA.1 haw.1 (hvw.trans hvw.symm)
          (hXvw.2 C'' hC'' _ _ f₁ f₂)
      obtain ⟨i, j, hi, hj⟩ := TypeDeclaration.exists_cases hT' hcon
      obtain ⟨hts₁, v₁, v₂, hb, hr₁, hr₂⟩ := ValidEqTerm₀.recursorBranch hlifts hdecl hT' hcon
        hI₁ hI₂ hls hCs₂ hprem₁.branches hus₂ hRs₁ hRs₂ hut hσ ha
        (InstanceArgs.uniform_withVarying _ _) (InstanceArgs.uniform_withVarying _ _) hC' ts₁ ts₂
        hts (fun _ _ _ _ _ h h₁ h₂ => by exact Context.positionRel_levelEquiv h h₁ h₂) hL
        (fun D'' => LeafCongr.blockFamily hd hXtype D'') hN hP
      rw [InstanceArgs.varying_withVarying] at hb
      have hca : ValidEqTerm₀ sig ι
          (.ctor T'.name qs ls₁ ps (((as₁.subst σ₁).uniform decl.varying).withVarying bs₁) con.name
            ts₁.terms) (.ctor T'.name qs₁' ls₁' ps₁' as₁'' con.name ts₁.terms)
          (.inst T'.name qs ls₁ ps (((as₁.subst σ₁).uniform decl.varying).withVarying bs₁)) :=
        hval _ _ hÂ₁ _ _ ⟨_, _, (Whnf.ctor ..).computes, (Whnf.ctor ..).computes,
          Family.lfp_closed hm _ _ hÂ₁ _ ⟨T', hT', rfl, con, hcon, ts₁.terms, ts₁.terms,
            ⟨_, _, _, _, _, rfl⟩, ⟨_, _, _, _, _, rfl⟩,
            (hv.fieldsRelAt_eqSubst_univ hd hdecl hI₁ hadm hs hT' hcon hÂ₁ ts₁ ts₁).2 hts₁⟩⟩
      have hb' := hb.conv (hmot hT' hC' bs₁ hÂ₁ hca).1
      cases hq : κ.quality
      · exact (ValidEqTerm₀.red_iff hd (hr₁ hq)).2
          ((ValidEqTerm₀.red_iff hd (hr₂ hq)).2 hb'.symm).symm
      · exact hb'.prop_any hd ((hmot hT' hC' bs₁ hÂ₁ (hca.symm.trans hca)).2 hq)
    obtain ⟨R, hR, hReq⟩ := hU hT ((hE.isPer _).left hA₀)
    have hU' := levelRel_univ_iff.2 hR
    have hnp := Computesι.not_computesToProp hd (hI _ _) hU'
    obtain ⟨v', w₁, w₂, R', hv', hw₁, hw₂, hR', hrel⟩ := ht'.2.1 hnp
    cases Computesι.det hd (hI _ _) hv'
    have hrel' := (HasEq.unique hd hR' (.univ _ hU') w₁ w₂).1 hrel
    subst hReq
    have hXw := Family.lfp_least hX hclosed hrel'
    have e₁ := (hE.isPer _).left hA₀
    exact hlift hT hCT _ _ ((hE.isPer _).right e₁) hw₁.1 hw₂.1 htσ (hXw.2 C₁ hCT _ _ e₁ hA₀)
  · have hm := hv.blockTruthMono hd hdecl hI₁ hadm
    obtain ⟨hS, -, hbisim⟩ := hv.fieldsRelAt_premises hd hdecl hI₁ hadm
      (leaf := fun B : BlockTruths => B.leaf) (fun P _ _ => P ())
      (fun B D _ _ h => BlockTruths.leaf_levelEquiv B D h)
      (fun B hB D C hC => funext fun t => funext fun u =>
        propext (BlockTruths.leaf_iff hE.keepsSupport hB hC t u))
    -- An instance of the support is a proposition, whose truth makes any two terms equal.
    have hPr : ∀ {T'}, T' ∈ decl.dataTypes → ∀ {B}, decl.instanceRel sig ι hI₁.inst
        (fun i => (hI₁.levelSubst i).closedValue) T'.name B B →
        PropRel sig ι hI₁.sort.level.closedValue
          (fun m _ => levelRel sig ι m) B (DataType.blockTruth decl.dataTypes
            (decl.instanceRel sig ι hI₁.inst fun i => (hI₁.levelSubst i).closedValue)
            (fun B => decl.fieldsRelAt sig ι hI₁ B.leaf) T'.name B) :=
        fun {T'} hT' {B} hB => by
      obtain ⟨ls', as', hls', rfl⟩ := hE.support _ _ hB
      exact hv.propRel_at hd hdecl hI₁ hadm hs hT' hls'.symm hB
    have hprop : ∀ {T'}, T' ∈ decl.dataTypes → ∀ {B}, decl.instanceRel sig ι hI₁.inst
        (fun i => (hI₁.levelSubst i).closedValue) T'.name B B → ComputesToProp sig ι B :=
        fun {T'} hT' {B} hB => by
      obtain ⟨ls', as', -, rfl⟩ := hE.support _ _ hB
      exact ⟨_, (Whnf.inst ..).computes, _, _, levelRel_prop_iff.2 (hPr hT' hB)⟩
    have hvalP : ∀ D' B, Family.lfp
        (decl.instanceRel sig ι hI₁.inst fun i => (hI₁.levelSubst i).closedValue)
        (DataType.blockTruthStep decl.dataTypes
          fun B => decl.fieldsRelAt sig ι hI₁ B.leaf) D' B () →
        ∀ t u, ValidEqTerm₀ sig ι t u B := fun D' B hl t u => by
      have hB := Family.lfp_support hE.isPer hl
      obtain ⟨T', hT', rfl, -⟩ := DataType.blockTruth_inv hE.isPer hm hbisim hB hl
      obtain ⟨ls', as', -, rfl⟩ := hE.support _ _ hB
      exact (FieldRel.prop (hPr hT' hB) : FieldRel sig ι _ (fun m _ => levelRel sig ι m) .prop _
        (fun _ _ => DataType.blockTruth decl.dataTypes _ _ T'.name _)).validEqTerm hd
        (Whnf.inst ..).computes hl
    let Y : BlockTruths := fun D' A _ => Family.lfp
        (decl.instanceRel sig ι hI₁.inst fun i => (hI₁.levelSubst i).closedValue)
        (DataType.blockTruthStep decl.dataTypes
          fun B => decl.fieldsRelAt sig ι hI₁ B.leaf) D' A () ∧
      ∀ C', Cs₁.get (decl.names.idxOf D') = some ⟨decl.varyingParams.length, C'⟩ →
      ∀ bs : Args 0 [] decl.varyingParams,
      decl.instanceRel sig ι hI₁.inst (fun i => (hI₁.levelSubst i).closedValue) D' A
        (.inst D' qs ls₁ ps (((as₁.subst σ₁).uniform decl.varying).withVarying bs)) → ∀ a,
      ValidEqTerm₀ sig ι
        (.recursor r ς χ D' qs ls₁ ps (((as₁.subst σ₁).uniform decl.varying).withVarying bs) a κ
          (Cs₁.subst σ₁) (us₁.subst σ₁))
        (.recursor r ς χ D' qs ls₁ ps (((as₁.subst σ₁).uniform decl.varying).withVarying bs) a κ
          (Cs₁.subst σ₁) (us₁.subst σ₁))
        ((C'.subst (Subst.lift (Subst.append σ₁ bs.toSubst))).subst₀ (Subst₀.single a))
    have hY : Y.Respects
        (decl.instanceRel sig ι hI₁.inst fun i => (hI₁.levelSubst i).closedValue) :=
      fun D' A A' hA p => ⟨fun ⟨h₁, h₂⟩ => ⟨(Family.lfp_respects D' A A' hA p).1 h₁,
          fun C' hC' bs e => h₂ C' hC' bs ((hE.isPer D').trans hA e)⟩,
        fun ⟨h₁, h₂⟩ => ⟨(Family.lfp_respects D' A A' hA p).2 h₁,
          fun C' hC' bs e => h₂ C' hC' bs ((hE.isPer D').trans ((hE.isPer D').symm hA) e)⟩⟩
    -- The truth of the instance of the recursor, and a case of the block with it.
    have hrel : DataType.blockTruth decl.dataTypes
        (decl.instanceRel sig ι hI₁.inst fun i => (hI₁.levelSubst i).closedValue)
        (fun B => decl.fieldsRelAt sig ι hI₁ B.leaf) T.name
        (.inst T.name qs ls₁ ps (((as₁.subst σ₁).uniform decl.varying).withVarying bs₁)) := by
      have hP₀ := hPr hT ((hE.isPer _).left hA₀)
      obtain ⟨v', R', hv', hR', hrel⟩ := ht'.2.2 (hprop hT ((hE.isPer _).left hA₀))
      cases Computesι.det hd (hI _ _) hv'
      exact (HasEq.unique hd hR' (.prop _ _ (levelRel_prop_iff.2 hP₀) fun _ _ => .rfl) _ _).1 hrel
    obtain ⟨T₁, hT₁, -, con₁, hcon₁, -⟩ :=
      DataType.blockTruth_inv hE.isPer hm hbisim ((hE.isPer _).left hA₀) hrel
    obtain ⟨i₁, j₁, hi₁, -⟩ := TypeDeclaration.exists_cases hT₁ hcon₁
    have hq : κ.quality = .prop := hκ hs (List.ne_nil_of_mem (List.mem_of_getElem? hi₁))
    have hut₁ : ∀ (c : decl.DataCase) C' u₁ u₁',
        Cs₁.get c.j = some ⟨decl.varyingParams.length, C'⟩ →
        us₁.get c.i = some ⟨decl.varyingParams.length, (c.con.params hI₁.inst).length,
          (c.con.nestResultParams hI₁.inst decl.names).length, u₁⟩ →
        us₁.get c.i = some ⟨decl.varyingParams.length, (c.con.params hI₁.inst).length,
          (c.con.nestResultParams hI₁.inst decl.names).length, u₁'⟩ →
        ValidEqTermΓ sig ι
          (hI₁.branchContext ctx as₁ c.con (Rs₁ c.con))
          u₁ u₁'
          (hI₁.branchType C' as₁ c) :=
        fun c C' u₁ u₁' hC' hu hu' => by
      rw [hu] at hu'
      cases hu'
      obtain ⟨u₂, hu₂⟩ := hus₂ c
      have h := hut c C' u₁ u₂ hC' hu hu₂
      exact h.trans h.symm
    have hclosed : ∀ D' A, decl.instanceRel sig ι hI₁.inst
        (fun i => (hI₁.levelSubst i).closedValue) D' A A → ∀ p,
        DataType.blockTruthStep decl.dataTypes
          (fun B => decl.fieldsRelAt sig ι hI₁ B.leaf) Y D' A p → Y D' A p := by
      intro D' A hA p hp
      have hpl := hm Y _ hY Family.lfp_respects (fun _ _ _ _ h => h.1) D' A hA p hp
      have hlA := Family.lfp_closed hm D' A hA p hpl
      refine ⟨hlA, fun C' hC' bs e a => ?_⟩
      have hÂ := (hE.isPer D').right e
      obtain ⟨T', hT', rfl, con, hcon, fs, hfs⟩ :=
        (DataType.BlockBisim.truthStep hbisim Y hY D' A _ e p).1 hp
      have hTel := hS Y hY T' hT' con hcon ls₁ hI₁ _ hÂ
      obtain ⟨ts, -, rfl, -⟩ := TelRel.exists_args hd hTel _ _ hfs
      have hN := TelRel.nestedRel hd hTel ((con.fields hI₁.inst).nest decl.names) (fun _ => rfl)
        _ _ hfs
      have hts := (hv.fieldsRelAt_eqSubst_prop hd hdecl hI₁ hadm hs hT' hcon hÂ ts ts).1
        (hv.truthFieldsMono hd hdecl hI₁ hadm Y _ hY Family.lfp_respects
          (fun _ _ _ _ h => h.1) T' hT' con hcon _ hÂ _ _ hfs)
      have ha := hEinv hÂ
      have hP := hv.positions hd hdecl hI₁ hadm hI₁ rfl hT' hcon ha ts ts hts
      have hL : ∀ D'', ResultLeaf sig ι ⟨κ.quality, r, ς⟩
          (Lifting.ofMotives decl.names qs ls₁ ps (decl.varyingTelescope hI₁.inst hI₁.levelSubst
            (((as₁.subst σ₁).uniform decl.varying).withVarying bs))
            (((as₁.subst σ₁).uniform decl.varying).withVarying bs) κ.level χ (Cs₁.subst σ₁))
          (Lifting.ofMotives decl.names qs ls₁ ps (decl.varyingTelescope hI₁.inst hI₁.levelSubst
            (((as₁.subst σ₁).uniform decl.varying).withVarying bs))
            (((as₁.subst σ₁).uniform decl.varying).withVarying bs) κ.level χ (Cs₁.subst σ₁))
          (.ofBlock (Term.recursorAt r ς χ qs ls₁ ps
            (((as₁.subst σ₁).uniform decl.varying).withVarying bs) κ (Cs₁.subst σ₁)
            (us₁.subst σ₁)))
          (.ofBlock (Term.recursorAt r ς χ qs ls₁ ps
            (((as₁.subst σ₁).uniform decl.varying).withVarying bs) κ (Cs₁.subst σ₁)
            (us₁.subst σ₁)))
          (((decl.params hI₁.inst).atLevels fun i => (hI₁.levelSubst i).closedValue).positionRel
            sig ι (fun D => (decl.blockInstance hI₁.inst D (.identity decl.scope)).atLevels
              fun i => (hI₁.levelSubst i).closedValue) decl.varying
            (((as₁.subst σ₁).uniform decl.varying).withVarying bs).toSubst
            (((as₁.subst σ₁).uniform decl.varying).withVarying bs).toSubst)
          D'' (Y.leaf D'') := by
        intro D'' B₁ B₂ hB a₁ a₂ hx
        obtain ⟨ls₁'', ls₂'', b₁, b₂, rfl, rfl, f₁, -⟩ :=
          TypeDeclaration.positionRel_inv hI₁ (hv.params hI₁.inst hadm _) hB
        rw [InstanceArgs.uniform_withVarying] at f₁
        have hYB := hx _ (Term.LevelEquiv.refl _)
        have hB₁ := Family.lfp_support hE.isPer hYB.1
        obtain ⟨T'', hT'', rfl, -⟩ := DataType.blockTruth_inv hE.isPer hm hbisim hB₁ hYB.1
        refine ResultSoundAt.ofMotives_direct (fun C hC Δ _ q l p as hA₁ e₂ he₂ _ => ?_)
        obtain ⟨hΔ, -, -, -, -, has₁⟩ := Term.inst.inj hA₁
        obtain rfl := Scope.extend_inj decl.varying hΔ
        cases has₁
        obtain ⟨Δ', _, q', l', p', as', -, rfl⟩ := he₂.inv_direct
        obtain ⟨C'', hC'', rfl⟩ := Motives.get_subst_inv σ₁ hC
        dsimp only [BlockResults.ofBlock]
        rw [Term.recursorAt_motiveAt, Term.recursorAt_motiveAt, InstanceArgs.uniform_withVarying,
          Term.motiveAt_subst_closed]
        have hÂ'' := (hE.isPer _).right f₁
        have haE := hvalP _ _ ((Family.lfp_respects _ _ _ f₁ _).1 hYB.1) a₁ a₁
        exact (hYB.2 C'' hC'' _ f₁ a₁).prop_any hd ((hmot hT'' hC'' _ hÂ'' haE).2 hq)
      obtain ⟨-, _, _, hb, -, -⟩ := ValidEqTerm₀.recursorBranch hlifts hdecl hT' hcon
        hI₁ hI₁ (.refl _) hprem₁.motives hprem₁.branches hprem₁.branches hRs₁ hRs₁ hut₁ hσ₁ ha
        (InstanceArgs.uniform_withVarying _ _) (InstanceArgs.uniform_withVarying _ _) hC' ts ts
        hts (fun _ _ _ _ _ h h₁ h₂ => by exact Context.positionRel_levelEquiv h h₁ h₂) hL
        (fun D'' => ⟨fun _ _ _ _ _ _ _ _ => Iff.rfl,
          fun _ _ h => BlockTruths.leaf_levelEquiv Y D'' h⟩) hN hP
      rw [InstanceArgs.varying_withVarying] at hb
      have hca : ValidEqTerm₀ sig ι
          (.ctor T'.name qs ls₁ ps (((as₁.subst σ₁).uniform decl.varying).withVarying bs) con.name
            ts.terms) a
          (.inst T'.name qs ls₁ ps (((as₁.subst σ₁).uniform decl.varying).withVarying bs)) :=
        hvalP _ _ ((Family.lfp_respects _ _ _ e _).1 hlA) _ _
      exact (hb.conv (hmot hT' hC' bs hÂ hca).1).prop_any hd
        ((hmot hT' hC' bs hÂ (hca.symm.trans hca)).2 hq)
    have hYt := Family.lfp_least hY hclosed hrel
    have e₁ := (hE.isPer _).left hA₀
    exact (hYt.2 C₁ hCT _ e₁ t₁).prop_any hd
      ((hmot hT hCT _ ((hE.isPer _).right e₁) htσ).2 hq)

/-- The closed case of `(rec_≡)`, with the motive at the arguments that vary of the instance of the
first recursor and at its term. -/
theorem ValidEqTerm₀.recursor_block {sigT : Signature} {Γ : Scope} {ctx : Context 0 Γ}
    (hent : sig.ValidEntries ι sigT) (hlifts : LiftingPremises sig ι)
    {decl : TypeDeclaration} {D : Name}
    {T₀ : DataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sigT.HasDataType D decl T₀) {qs : List Quality} {ls₁ ls₂ : List (Level 0)}
    {ps : List Grade} (hI₁ : decl.AsMany qs ls₁ ps)
    (hI₂ : decl.AsMany qs ls₂ ps)
    (hls : Level.ListEquiv ls₁ ls₂) (hadm : decl.constraint hI₁.inst)
    {as₁ as₂ : InstanceArgs 0 Γ decl.scope} {r ς χ : Grade} {Cs₁ Cs₂ : Motives 0 Γ}
    {us₁ us₂ : Branches 0 Γ} {κ : Universe 0} (hctx : ValidCtx₀ sig ι ctx)
    (has : ValidEqInstanceArgsΓ sig ι ctx as₁ as₂
      hI₁.params)
    (hprem₁ : ValidRecursorPremises sig ι ctx decl qs ls₁ ps hI₁ as₁ Cs₁ us₁ κ)
    (hCs₂ : ∀ j T', decl.dataTypes[j]? = some T' →
      ∃ C', Cs₂.get j = some ⟨decl.varyingParams.length, C'⟩)
    (hus₂ : ∀ c : decl.DataCase,
      ∃ u, us₂.get c.i = some ⟨decl.varyingParams.length, (c.con.params hI₁.inst).length,
        (c.con.nestResultParams hI₁.inst decl.names).length, u⟩)
    {Rs₁ Rs₂ : (con : Constructor decl.sorts decl.grades decl.levels decl.scope) →
      Telescope 0 ((Γ.extend decl.varyingParams.length).extend (con.params hI₁.inst).length)
        (con.nestResultParams hI₁.inst decl.names)}
    (hRs₁ : ∀ c : decl.DataCase,
      ∃ πs, Constructor.ResultTypes sig ⟨κ.quality, r, ς⟩ c.con hI₁.inst decl.names
        hI₁.levelSubst (as₁.boundVarying decl.varying)
        (decl.motivesLifting hI₁ as₁ κ.level χ Cs₁) (Rs₁ c.con) πs)
    (hRs₂ : ∀ c : decl.DataCase,
      ∃ πs, Constructor.ResultTypes sig ⟨κ.quality, r, ς⟩ c.con hI₁.inst decl.names
        hI₂.levelSubst (as₂.boundVarying decl.varying)
        (decl.motivesLifting hI₂ as₂ κ.level χ Cs₂) (Rs₂ c.con) πs)
    (hut : ∀ (c : decl.DataCase) C' u₁ u₂,
      Cs₁.get c.j = some ⟨decl.varyingParams.length, C'⟩ →
      us₁.get c.i = some ⟨decl.varyingParams.length, (c.con.params hI₁.inst).length,
        (c.con.nestResultParams hI₁.inst decl.names).length, u₁⟩ →
      us₂.get c.i = some ⟨decl.varyingParams.length, (c.con.params hI₁.inst).length,
        (c.con.nestResultParams hI₁.inst decl.names).length, u₂⟩ →
      ValidEqTermΓ sig ι
        (hI₁.branchContext ctx as₁ c.con (Rs₁ c.con))
        u₁ u₂
        (hI₁.branchType C' as₁ c))
    (hκ : (decl.sort hI₁.inst).quality = .prop → decl.cases ≠ [] →
      κ.quality = .prop)
    {σ₁ σ₂ : Subst 0 [] Γ} (hσ : EqSubst sig ι ctx σ₁ σ₂) {h' : Nat}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope}
    {C₁ : Term 0 ((Γ.extend decl.varyingParams.length).extend 1)}
    (hh : decl.dataTypes[h']? = some T) (hC : Cs₁.get h' = some ⟨decl.varyingParams.length, C₁⟩)
    {t₁ t₂ : Term 0 []}
    (ht' : ValidEqTerm₀ sig ι t₁ t₂ (.inst T.name qs ls₁ ps (as₁.subst σ₁))) :
    ValidEqTerm₀ sig ι
      (.recursor r ς χ T.name qs ls₁ ps (as₁.subst σ₁) t₁ κ (Cs₁.subst σ₁) (us₁.subst σ₁))
      (.recursor r ς χ T.name qs ls₂ ps (as₂.subst σ₂) t₂ κ (Cs₂.subst σ₂) (us₂.subst σ₂))
      ((C₁.subst (Subst.lift (Subst.append σ₁
        ((as₁.subst σ₁).varying decl.varying).toSubst))).subst₀ (Subst₀.single t₁)) := by
  obtain ⟨hsig, hv⟩ := hent.hasDataType h
  have hE := decl.instanceRel_indexData (sig := sig) (ι := ι) hI₁ (hv.params hI₁.inst hadm _)
  have hA₀ := decl.instanceRel_inst (sig := sig) (ι := ι) hI₁ T.name (has.2 σ₁ σ₂ hσ)
  have hsplit₁ := InstanceArgs.withVarying_split decl.varying (as₁.subst σ₁)
  have hsplit₂ := InstanceArgs.withVarying_split decl.varying (as₂.subst σ₂)
  have h := ValidEqTerm₀.recursor_varying hent hlifts h hI₁ hI₂ hls hadm hctx has hprem₁ hCs₂
    hus₂ hRs₁ hRs₂ hut hκ hσ hh hC (bs₁ := (as₁.subst σ₁).varying decl.varying)
    (bs₂ := (as₂.subst σ₂).varying decl.varying) (by rw [hsplit₁, hsplit₂]; exact hA₀)
    (by rw [hsplit₁]; exact ht')
  rwa [hsplit₁, hsplit₂] at h

/-- The equality of the terms of the types of a data block whose instance has the sort of a type,
`L`, relates equal terms at each instance of the support of the relation between the instances, and
gives the equalities of the fields of each constructor at equal terms. -/
theorem ValidTypeDeclaration.nestedRel (hd : sig.Distinct) {decl : TypeDeclaration}
    (hdecl : .typeDeclaration decl ∈ sig) (hv : ValidTypeDeclaration sig ι decl)
    {qs : List Quality} {ls : List (Level 0)} {ps : List Grade} (hI : decl.AsMany qs ls ps)
    (hadm : decl.constraint hI.inst) (hs : (decl.sort hI.inst).quality = .type) :
    ∃ L : Name → NestLeaf, (∀ D, LeafCongr sig ι (L D)) ∧
      (∀ D B, decl.instanceRel sig ι hI.inst (fun i => (hI.levelSubst i).closedValue) D B B →
        ∀ t u, L D B t u → (∃ T ∈ decl.dataTypes, T.name = D) ∧ ValidEqTerm₀ sig ι t u B) ∧
      ∀ T ∈ decl.dataTypes, ∀ con ∈ T.constructors, ∀ a : InstanceArgs 0 [] decl.scope,
        decl.instanceRel sig ι hI.inst (fun i => (hI.levelSubst i).closedValue) T.name
          (.inst T.name qs ls ps a) (.inst T.name qs ls ps a) →
        ∀ ts us : Args 0 [] (con.params hI.inst),
          EqSubst sig ι (Context.empty.append (con.fieldsAt hI.inst hI.levelSubst a)) ts.toSubst
            us.toSubst →
          Terms.NestedRel sig ι hI.sort.level.closedValue (decl.sort hI.inst).quality L
            ((con.fields hI.inst).nest decl.names) (con.fieldsAt hI.inst hI.levelSubst a) ts.terms
            us.terms := by
  have hE := decl.instanceRel_indexData (sig := sig) (ι := ι) hI (hv.params hI.inst hadm _)
  have hm := hv.blockMono hd hdecl hI hadm
  obtain ⟨hS, -, hbisim⟩ := hv.fieldsRelAt_premises hd hdecl hI hadm
    (leaf := fun X : BlockFamily => X.leaf sig ι)
    (fun P => TermRel.computed sig ι fun v w => P (v, w))
    (fun X D _ _ h => BlockFamily.leaf_levelEquiv X D h)
    (fun X hX D B hB => funext fun t => funext fun u =>
      propext (BlockFamily.leaf_iff hE.keepsSupport hX hB t u))
  have hU : ∀ {T'}, T' ∈ decl.dataTypes → ∀ {B}, decl.instanceRel sig ι hI.inst
      (fun i => (hI.levelSubst i).closedValue) T'.name B B →
      UnivRel sig ι hI.sort.level.closedValue
        (fun m _ => levelRel sig ι m) B (DataType.blockRel decl.dataTypes
          (decl.instanceRel sig ι hI.inst fun i => (hI.levelSubst i).closedValue)
          (fun X => decl.fieldsRelAt sig ι hI (X.leaf sig ι)) T'.name B) :=
      fun {T'} hT' {B} hB => by
    obtain ⟨ls', as', hls', rfl⟩ := hE.support _ _ hB
    exact hv.univRel_at hd hdecl hI hadm hs hT' hls'.symm hB
  refine ⟨BlockFamily.leaf sig ι (Family.lfp
      (decl.instanceRel sig ι hI.inst fun i => (hI.levelSubst i).closedValue)
      (DataType.blockStep decl.dataTypes
        fun X => decl.fieldsRelAt sig ι hI (BlockFamily.leaf sig ι X))),
    fun D => LeafCongr.blockFamily hd (fun D' A v w h => ?_) D, fun D B hB t u h => ?_,
    fun T hT con hcon a hA ts us hts => TelRel.nestedRel hd
      (hS _ Family.lfp_respects T hT con hcon ls hI a hA) _ (fun _ => rfl) _ _
      ((hv.fieldsRelAt_eqSubst_univ hd hdecl hI hadm hs hT hcon hA ts us).2 hts)⟩
  · have hA' := Family.lfp_support hE.isPer h
    obtain ⟨T', hT', rfl, -⟩ := DataType.blockRel_inv hE.isPer hm hbisim hA' h
    exact ⟨_, (hU hT' hA').isTypeOfSort⟩
  · obtain ⟨v, w, hv', hw', hI'⟩ := h B (.refl B)
    obtain ⟨T', hT', rfl, -⟩ := DataType.blockRel_inv hE.isPer hm hbisim hB hI'
    have hR := hU hT' hB
    obtain ⟨ls', as', -, rfl⟩ := hE.support _ _ hB
    exact ⟨⟨T', hT', rfl⟩, FieldRel.validEqTerm hd (FieldRel.univ rfl hR) (Whnf.inst ..).computes
      ⟨v, w, hv', hw', hI'⟩⟩

/-- A relation `x` that relates equal terms of the type `D` of a data block, at each instance of the
support of the relation between the instances, gives equal recursive results at a position, when the
recursors on equal terms of two instances that this relation relates are equal terms of their
motives. -/
theorem ResultLeaf.recursor (hd : sig.Distinct) {Γ : Scope} {decl : TypeDeclaration}
    (hdecl : .typeDeclaration decl ∈ sig) (hv : ValidTypeDeclaration sig ι decl)
    {qs : List Quality} {ls : List (Level 0)} {ps : List Grade} {hI : decl.AsMany qs ls ps}
    (hadm : decl.constraint hI.inst) {as : InstanceArgs 0 Γ decl.scope} {r ς χ : Grade}
    {κ : Universe 0} {Cs : Motives 0 Γ} {us : Branches 0 Γ} {σ : Subst 0 [] Γ}
    (hrec : ∀ j T' C', decl.dataTypes[j]? = some T' →
      Cs.get j = some ⟨decl.varyingParams.length, C'⟩ → ∀ bs₁ bs₂ : Args 0 [] decl.varyingParams,
      decl.instanceRel sig ι hI.inst (fun i => (hI.levelSubst i).closedValue) T'.name
        (.inst T'.name qs ls ps (((as.subst σ).uniform decl.varying).withVarying bs₁))
        (.inst T'.name qs ls ps (((as.subst σ).uniform decl.varying).withVarying bs₂)) →
      ∀ t₁ t₂, ValidEqTerm₀ sig ι t₁ t₂
        (.inst T'.name qs ls ps (((as.subst σ).uniform decl.varying).withVarying bs₁)) →
      ValidEqTerm₀ sig ι
        (.recursor r ς χ T'.name qs ls ps (((as.subst σ).uniform decl.varying).withVarying bs₁)
          t₁ κ (Cs.subst σ) (us.subst σ))
        (.recursor r ς χ T'.name qs ls ps (((as.subst σ).uniform decl.varying).withVarying bs₂)
          t₂ κ (Cs.subst σ) (us.subst σ))
        ((C'.subst (Subst.lift (Subst.append σ bs₁.toSubst))).subst₀ (Subst₀.single t₁)))
    {a a' : InstanceArgs 0 [] decl.scope}
    (hu : a.uniform decl.varying = (as.subst σ).uniform decl.varying)
    (hu' : a'.uniform decl.varying = (as.subst σ).uniform decl.varying) {D : Name} {x : NestLeaf}
    (hx : ∀ B, decl.instanceRel sig ι hI.inst (fun i => (hI.levelSubst i).closedValue) D B B →
      ∀ t u, x B t u → (∃ T ∈ decl.dataTypes, T.name = D) ∧ ValidEqTerm₀ sig ι t u B) :
    ResultLeaf sig ι ⟨κ.quality, r, ς⟩
      (Lifting.ofMotives decl.names qs ls ps (hI.varyingTelescope a) a κ.level χ (Cs.subst σ))
      (Lifting.ofMotives decl.names qs ls ps (hI.varyingTelescope a) a κ.level χ (Cs.subst σ))
      (.ofBlock (Term.recursorAt r ς χ qs ls ps a κ (Cs.subst σ) (us.subst σ)))
      (.ofBlock (Term.recursorAt r ς χ qs ls ps a κ (Cs.subst σ) (us.subst σ)))
      (((decl.params hI.inst).atLevels fun i => (hI.levelSubst i).closedValue).positionRel
        sig ι (fun D => (decl.blockInstance hI.inst D (.identity decl.scope)).atLevels
          fun i => (hI.levelSubst i).closedValue) decl.varying a'.toSubst a'.toSubst) D x := by
  have hE := decl.instanceRel_indexData (sig := sig) (ι := ι) hI (hv.params hI.inst hadm _)
  intro B₁ B₂ hB a₁ a₂ ha
  obtain ⟨ls₁'', ls₂'', b₁, b₂, rfl, rfl, f₁, f₂⟩ :=
    TypeDeclaration.positionRel_inv hI (hv.params hI.inst hadm _) hB
  rw [hu'] at f₁ f₂
  obtain ⟨⟨T'', hT'', rfl⟩, hvw⟩ := hx _ ((hE.isPer _).left f₁) _ _ ha
  refine ResultSoundAt.ofMotives_direct (fun C hC Δ _ q l p as₀ hA₁ e₂ he₂ _ => ?_)
  obtain ⟨hΔ, -, -, -, -, has₁⟩ := Term.inst.inj hA₁
  obtain rfl := Scope.extend_inj decl.varying hΔ
  cases has₁
  obtain ⟨Δ', _, q', l', p', as'', hA₂, rfl⟩ := he₂.inv_direct
  obtain ⟨hΔ', -, -, -, -, has₂⟩ := Term.inst.inj hA₂
  obtain rfl := Scope.extend_inj decl.varying hΔ'
  cases has₂
  obtain ⟨C'', hC'', rfl⟩ := Motives.get_subst_inv σ hC
  dsimp only [BlockResults.ofBlock]
  rw [Term.recursorAt_motiveAt, Term.recursorAt_motiveAt, hu, Term.motiveAt_subst_closed]
  obtain ⟨j'', hj''⟩ := List.mem_iff_getElem?.1 hT''
  rw [TypeDeclaration.idxOf_dataTypes (hd.nodup hdecl) hj''] at hC''
  exact hrec j'' T'' C'' hj'' hC'' _ _ ((hE.isPer _).trans ((hE.isPer _).symm f₁) f₂) a₁ a₂
    (hvw.conv (ValidEqType₀.of_instanceRel hd ⟨hdecl, hT'', rfl⟩ hv hI hadm f₁))

/-- A constructor of the block equal to itself at an instance of the support of the relation between
the instances, whose uniform arguments are those of a recursor substituted, has terms of its fields
at their telescope, is equal to the constructor at the arguments of the instance, gives a
substitution of the scope of the branches, and has recursive results at their telescope, when the
recursors on equal terms of two instances of the support that this relation relates are equal terms
of their motives. -/
theorem EqSubst.recursorResults (hlifts : LiftingPremises sig ι) {Γ : Scope}
    {ctx : Context 0 Γ} {decl : TypeDeclaration} (hdecl : .typeDeclaration decl ∈ sig)
    (hv : ValidTypeDeclaration sig ι decl) {qs : List Quality} {ls : List (Level 0)}
    {ps : List Grade} {hI : decl.AsMany qs ls ps} (hadm : decl.constraint hI.inst)
    (hs : (decl.sort hI.inst).quality = .type) {as : InstanceArgs 0 Γ decl.scope}
    {r ς χ : Grade} {κ : Universe 0} {Cs : Motives 0 Γ} {us : Branches 0 Γ} {σ : Subst 0 [] Γ}
    (hσ : EqSubst sig ι ctx σ σ)
    (hrec : ∀ j T' C', decl.dataTypes[j]? = some T' →
      Cs.get j = some ⟨decl.varyingParams.length, C'⟩ → ∀ bs₁ bs₂ : Args 0 [] decl.varyingParams,
      decl.instanceRel sig ι hI.inst (fun i => (hI.levelSubst i).closedValue) T'.name
        (.inst T'.name qs ls ps (((as.subst σ).uniform decl.varying).withVarying bs₁))
        (.inst T'.name qs ls ps (((as.subst σ).uniform decl.varying).withVarying bs₂)) →
      ∀ t₁ t₂, ValidEqTerm₀ sig ι t₁ t₂
        (.inst T'.name qs ls ps (((as.subst σ).uniform decl.varying).withVarying bs₁)) →
      ValidEqTerm₀ sig ι
        (.recursor r ς χ T'.name qs ls ps (((as.subst σ).uniform decl.varying).withVarying bs₁)
          t₁ κ (Cs.subst σ) (us.subst σ))
        (.recursor r ς χ T'.name qs ls ps (((as.subst σ).uniform decl.varying).withVarying bs₂)
          t₂ κ (Cs.subst σ) (us.subst σ))
        ((C'.subst (Subst.lift (Subst.append σ bs₁.toSubst))).subst₀ (Subst₀.single t₁)))
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} (hT : T ∈ decl.dataTypes)
    {con : Constructor decl.sorts decl.grades decl.levels decl.scope} (hcon : con ∈ T.constructors)
    {a : InstanceArgs 0 [] decl.scope}
    (hu : a.uniform decl.varying = (as.subst σ).uniform decl.varying)
    (hA : decl.instanceRel sig ι hI.inst (fun i => (hI.levelSubst i).closedValue) T.name
      (.inst T.name qs ls ps a) (.inst T.name qs ls ps a))
    {fs : Terms 0 []} {qs' : List Quality} {ls' : List (Level 0)}
    {ps' : List Grade} {Δ' : Scope} {as' : InstanceArgs 0 [] Δ'}
    (hw : ValidTerm₀ sig ι (.ctor T.name qs' ls' ps' as' con.name fs) (.inst T.name qs ls ps a))
    {R : Telescope 0 ((Γ.extend decl.varyingParams.length).extend (con.params hI.inst).length)
      (con.nestResultParams hI.inst decl.names)} {πs : List Grade}
    (hR : Constructor.ResultTypes sig ⟨κ.quality, r, ς⟩ con hI.inst decl.names hI.levelSubst
      (as.boundVarying decl.varying) (decl.motivesLifting hI as κ.level χ Cs) R
      πs)
    (hctx : ValidCtx₀ sig ι
      (((ctx.append (hI.varyingTelescope as)).append
        (con.fieldsAt hI.inst hI.levelSubst (as.boundVarying decl.varying))).append R)) :
    ∃ ts : Args 0 [] (con.params hI.inst), ts.terms = fs ∧
      EqSubst sig ι (Context.empty.append (con.fieldsAt hI.inst hI.levelSubst a)) ts.toSubst
        ts.toSubst ∧
      ValidEqTerm₀ sig ι (.ctor T.name qs ls ps a con.name fs)
        (.ctor T.name qs' ls' ps' as' con.name fs) (.inst T.name qs ls ps a) ∧
      EqSubst sig ι ((ctx.append (hI.varyingTelescope as)).append
          (con.fieldsAt hI.inst hI.levelSubst (as.boundVarying decl.varying)))
        (Subst.append (Subst.append σ (a.varying decl.varying).toSubst) ts.toSubst)
        (Subst.append (Subst.append σ (a.varying decl.varying).toSubst) ts.toSubst) ∧
      ∀ rs : Args 0 [] (con.nestResultParams hI.inst decl.names),
        Constructor.ResultTerms sig ⟨κ.quality, r, ς⟩ con hI.inst decl.names hI.levelSubst
          ((as.boundVarying decl.varying).subst (Subst.append σ (a.varying decl.varying).toSubst))
          (Lifting.ofMotives decl.names qs ls ps (hI.varyingTelescope a)
            a κ.level χ (Cs.subst σ))
          (Term.recursorAt r ς χ qs ls ps a κ (Cs.subst σ) (us.subst σ)) ts rs →
        EqSubst sig ι (Context.empty.append
            (R.subst (Subst.append (Subst.append σ (a.varying decl.varying).toSubst) ts.toSubst)))
          rs.toSubst rs.toSubst := by
  have hd := hlifts.distinct
  have hnd : decl.names.Nodup := hd.nodup hdecl
  have hE := decl.instanceRel_indexData (sig := sig) (ι := ι) hI (hv.params hI.inst hadm _)
  have hm := hv.blockMono hd hdecl hI hadm
  obtain ⟨hS, -, hbisim⟩ := hv.fieldsRelAt_premises hd hdecl hI hadm
    (leaf := fun X : BlockFamily => X.leaf sig ι)
    (fun P => TermRel.computed sig ι fun v w => P (v, w))
    (fun X D _ _ h => BlockFamily.leaf_levelEquiv X D h)
    (fun X hX D B hB => funext fun t => funext fun u =>
      propext (BlockFamily.leaf_iff hE.keepsSupport hX hB t u))
  -- The meaning of the block at an instance of the support.
  have hU : ∀ {T'}, T' ∈ decl.dataTypes → ∀ {B}, decl.instanceRel sig ι hI.inst
      (fun i => (hI.levelSubst i).closedValue) T'.name B B →
      UnivRel sig ι hI.sort.level.closedValue
        (fun m _ => levelRel sig ι m) B (DataType.blockRel decl.dataTypes
          (decl.instanceRel sig ι hI.inst fun i => (hI.levelSubst i).closedValue)
          (fun X => decl.fieldsRelAt sig ι hI (X.leaf sig ι)) T'.name B) :=
      fun {T'} hT' {B} hB => by
    obtain ⟨ls', as', hls', rfl⟩ := hE.support _ _ hB
    exact hv.univRel_at hd hdecl hI hadm hs hT' hls'.symm hB
  -- The fields of the constructor, from its equality at the instance.
  have hinst : Computesι sig ι (.inst T.name qs ls ps a) (.inst T.name qs ls ps a) :=
    (Whnf.inst ..).computes
  have hU' := levelRel_univ_iff.2 (hU hT hA)
  obtain ⟨v', w₁, w₂, R', hv', hw₁, hw₂, hR', hrel⟩ :=
    hw.2.1 (Computesι.not_computesToProp hd hinst hU')
  cases Computesι.det hd hinst hv'
  cases Computesι.det hd hw₁ (Whnf.ctor ..).computes
  cases Computesι.det hd hw₂ (Whnf.ctor ..).computes
  have hrel' := (HasEq.unique hd hR' (.univ _ hU') _ _).1 hrel
  obtain ⟨T'', hT'', hn'', con'', hcon'', fs₁, fs₂, hv₁, hv₂, hfs⟩ :=
    DataType.blockRel_inv hE.isPer hm hbisim hA hrel'
  cases List.eq_of_nodup_map (TypeDeclaration.dataTypes_nodup hnd) hT'' hT hn''
  obtain ⟨-, hcn, rfl⟩ := hv₁.inj ⟨_, _, _, _, _, rfl⟩
  obtain ⟨-, -, rfl⟩ := hv₂.inj ⟨_, _, _, _, _, rfl⟩
  cases List.eq_of_nodup_map (hd.constructors_nodup ⟨hdecl, hT, rfl⟩) hcon'' hcon hcn
  have hTel := hS _ (Family.lfp_respects (F := DataType.blockStep decl.dataTypes
    fun X => decl.fieldsRelAt sig ι hI (BlockFamily.leaf sig ι X))) T hT con hcon ls hI a hA
  obtain ⟨ts, ts₂, rfl, hts₂⟩ := TelRel.exists_args hd hTel _ _ hfs
  obtain rfl := (Args.terms_inj hts₂).symm
  have hts := (hv.fieldsRelAt_eqSubst_univ hd hdecl hI hadm hs hT hcon hA ts ts).1 hfs
  obtain ⟨L, hLc, hLv, hN⟩ := hv.nestedRel hd hdecl hI hadm hs
  have hca : ValidEqTerm₀ sig ι (.ctor T.name qs ls ps a con.name ts.terms)
      (.ctor T.name qs' ls' ps' as' con.name ts.terms) (.inst T.name qs ls ps a) :=
    FieldRel.validEqTerm hd (FieldRel.univ rfl (hU hT hA)) hinst
      ⟨_, _, (Whnf.ctor ..).computes, (Whnf.ctor ..).computes,
      Family.lfp_closed hm _ _ hA _ ⟨T, hT, rfl, con, hcon, ts.terms, ts.terms,
        ⟨_, _, _, _, _, rfl⟩, ⟨_, _, _, _, _, rfl⟩, hfs⟩⟩
  obtain ⟨_, _, _, _, e₁, e₂, -, -, ha⟩ :=
    decl.instanceRel_inv hI (hv.params hI.inst hadm _) hA
  cases e₁
  cases e₂
  have hP := hv.positions hd hdecl hI hadm hI rfl hT hcon ha ts ts hts
  -- The substitution of the scope of the branches.
  have hρ := TypeDeclaration.motivesLifting_substitutes_append σ decl hI as
    κ.level χ Cs hu
  have hba := InstanceArgs.boundVarying_subst_append_of σ as hu
  have hvar := EqSubst.append_varyingTelescope hI.inst hI.levelSubst as hσ ha
    (hu ▸ InstanceArgs.LevelEquiv.refl _)
  have hθ := (EqSubst.append_append_iff _ _ _ _ _ _).2 ⟨hvar, by
    rw [Constructor.fieldsAt_subst, hba]
    exact hts⟩
  exact ⟨ts, rfl, hts, hca, hθ, fun rs hrs => EqSubst.constructorResultTerms hlifts
    (fun _ _ _ _ _ h h₁ h₂ => by exact Context.positionRel_levelEquiv h h₁ h₂)
    Lifting.ofMotives_sameBlockResults (fun _ b hb => ⟨b, hb⟩)
    (fun D => ResultLeaf.recursor hd hdecl hv hadm hrec hu hu (hLv D)) hLc
    (fun _ => Level.equivalence.refl _) hR hρ hctx hθ
    (by rw [hba]; exact hN T hT con hcon a hA ts ts hts) (by rw [hba]; exact hP) hrs hrs⟩

/-- `(rec_≡)` keeps the meaning, and `(rec)` with it.

ADE: [`natrec-congᵛ`][ADE], in `Definition/LogicalRelation/Substitution/Introductions/Nat.agda`.

ADE: [`prodrec-congᵛ`][ADE], in
`Definition/LogicalRelation/Substitution/Introductions/Sigma/Weak.agda`.

ADE: [`unitrec-congᵛ`][ADE], in `Definition/LogicalRelation/Substitution/Introductions/Unit.agda`.

ADE: [`emptyrec-congᵛ`][ADE], in
`Definition/LogicalRelation/Substitution/Introductions/Emptyrec.agda`. -/
theorem ValidEqTermΓ.recursor {sigT : Signature} {Γ : Scope} {ctx : Context 0 Γ}
    (hent : sig.ValidEntries ι sigT) (hlifts : LiftingPremises sig ι)
    {decl : TypeDeclaration} {D : Name}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sigT.HasDataType D decl T) {qs : List Quality} {ls₁ ls₂ : List (Level 0)}
    {ps : List Grade} (hI₁ : decl.AsMany qs ls₁ ps)
    (hI₂ : decl.AsMany qs ls₂ ps)
    (hls : Level.ListEquiv ls₁ ls₂) (hadm : decl.constraint hI₁.inst)
    {as₁ as₂ : InstanceArgs 0 Γ decl.scope} {r ς χ : Grade} {t₁ t₂ : Term 0 Γ}
    {Cs₁ Cs₂ : Motives 0 Γ} {us₁ us₂ : Branches 0 Γ} {κ : Universe 0} {h' : Nat}
    {C₁ : Term 0 ((Γ.extend decl.varyingParams.length).extend 1)}
    (has : ValidEqInstanceArgsΓ sig ι ctx as₁ as₂
      hI₁.params)
    (ht : ValidEqTermΓ sig ι ctx t₁ t₂ (.inst D qs ls₁ ps as₁)) (hh : decl.dataTypes[h']? = some T)
    (hC : Cs₁.get h' = some ⟨decl.varyingParams.length, C₁⟩)
    (hprem₁ : ValidRecursorPremises sig ι ctx decl qs ls₁ ps hI₁ as₁ Cs₁ us₁ κ)
    (hCs₂ : ∀ j T', decl.dataTypes[j]? = some T' →
      ∃ C', Cs₂.get j = some ⟨decl.varyingParams.length, C'⟩)
    (hus₂ : ∀ c : decl.DataCase,
      ∃ u, us₂.get c.i = some ⟨decl.varyingParams.length, (c.con.params hI₁.inst).length,
        (c.con.nestResultParams hI₁.inst decl.names).length, u⟩)
    {Rs₁ Rs₂ : (con : Constructor decl.sorts decl.grades decl.levels decl.scope) →
      Telescope 0 ((Γ.extend decl.varyingParams.length).extend (con.params hI₁.inst).length)
        (con.nestResultParams hI₁.inst decl.names)}
    (hRs₁ : ∀ c : decl.DataCase,
      ∃ πs, Constructor.ResultTypes sig ⟨κ.quality, r, ς⟩ c.con hI₁.inst decl.names
        hI₁.levelSubst (as₁.boundVarying decl.varying)
        (decl.motivesLifting hI₁ as₁ κ.level χ Cs₁) (Rs₁ c.con) πs)
    (hRs₂ : ∀ c : decl.DataCase,
      ∃ πs, Constructor.ResultTypes sig ⟨κ.quality, r, ς⟩ c.con hI₁.inst decl.names
        hI₂.levelSubst (as₂.boundVarying decl.varying)
        (decl.motivesLifting hI₂ as₂ κ.level χ Cs₂) (Rs₂ c.con) πs)
    (hut : ∀ (c : decl.DataCase) C' u₁ u₂,
      Cs₁.get c.j = some ⟨decl.varyingParams.length, C'⟩ →
      us₁.get c.i = some ⟨decl.varyingParams.length, (c.con.params hI₁.inst).length,
        (c.con.nestResultParams hI₁.inst decl.names).length, u₁⟩ →
      us₂.get c.i = some ⟨decl.varyingParams.length, (c.con.params hI₁.inst).length,
        (c.con.nestResultParams hI₁.inst decl.names).length, u₂⟩ →
      ValidEqTermΓ sig ι
        (hI₁.branchContext ctx as₁ c.con (Rs₁ c.con))
        u₁ u₂
        (hI₁.branchType C' as₁ c))
    (hκ : (decl.sort hI₁.inst).quality = .prop → decl.cases ≠ [] →
      κ.quality = .prop) :
    ValidEqTermΓ sig ι ctx (.recursor r ς χ D qs ls₁ ps as₁ t₁ κ Cs₁ us₁)
      (.recursor r ς χ D qs ls₂ ps as₂ t₂ κ Cs₂ us₂)
      (C₁.motiveAt (as₁.varying decl.varying) t₁) := by
  obtain ⟨hsig, hv⟩ := hent.hasDataType h
  obtain ⟨-, -, hD⟩ := id hsig
  subst hD
  have hctx := ht.1.1
  have ht₁ := ht.trans ht.symm
  refine ⟨⟨hctx, fun σ₁ σ₂ hσ => ?_⟩, fun σ₁ σ₂ hσ => ?_⟩
  · have hE := decl.instanceRel_indexData (sig := sig) (ι := ι) hI₁
      (hv.params hI₁.inst hadm _)
    have e := (hE.isPer T.name).trans
      (decl.instanceRel_inst (sig := sig) (ι := ι) hI₁ T.name (has.2 σ₁ σ₂ hσ))
      ((hE.isPer T.name).symm (decl.instanceRel_inst (sig := sig) (ι := ι) hI₁ T.name
        (has.2 σ₂ σ₂ (hσ.right hctx))))
    obtain ⟨_, _, _, _, e₁, e₂, -, -, ha⟩ :=
      decl.instanceRel_inv hI₁ (hv.params hI₁.inst hadm _) e
    cases e₁
    cases e₂
    have hvar := EqSubst.append_varyingTelescope hI₁.inst hI₁.levelSubst as₁ hσ ha
      (InstanceArgs.LevelEquiv.refl _)
    have hi := InstanceArgs.boundVarying_subst_append_of σ₁ as₁ (a := as₁.subst σ₁) rfl
    have htt : ValidEqTerm₀ sig ι (t₁.subst σ₁) (t₁.subst σ₂)
        ((hI₁.typeAt T.name as₁).subst
          (Subst.append σ₁ ((as₁.subst σ₁).varying decl.varying).toSubst)) := by
      rw [Term.subst, hi]
      exact ht₁.2 σ₁ σ₂ hσ
    rw [Term.motiveAt_varying_subst, Term.motiveAt_varying_subst]
    exact (hprem₁.motives_valid h' T C₁ hh hC).motive hvar htt
  rw [Term.motiveAt_varying_subst]
  exact ValidEqTerm₀.recursor_block hent hlifts h hI₁ hI₂ hls hadm hctx has hprem₁ hCs₂ hus₂
    hRs₁ hRs₂ hut hκ hσ hh hC (ht.2 σ₁ σ₂ hσ)

/-- `(ι)` keeps the meaning.

ADE: [`natrec-zeroᵛ`][ADE], in `Definition/LogicalRelation/Substitution/Introductions/Nat.agda`.

ADE: [`natrec-sucᵛ`][ADE], in `Definition/LogicalRelation/Substitution/Introductions/Nat.agda`.

ADE: [`prodrec-βᵛ`][ADE], in
`Definition/LogicalRelation/Substitution/Introductions/Sigma/Weak.agda`.

ADE: [`unitrec-βᵛ`][ADE], in `Definition/LogicalRelation/Substitution/Introductions/Unit.agda`. -/
theorem ValidEqTermΓ.iota {sigT : Signature} {Γ : Scope} {ctx : Context 0 Γ}
    (hent : sig.ValidEntries ι sigT) (hlifts : LiftingPremises sig ι)
    {decl : TypeDeclaration} {D : Name}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope}
    {con : Constructor decl.sorts decl.grades decl.levels decl.scope}
    (h : sigT.HasDataType D decl T) (hc : con ∈ T.constructors) {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} (hI : decl.AsMany qs ls ps)
    (hadm : decl.constraint hI.inst)
    {as : InstanceArgs 0 Γ decl.scope}
    (has : ValidInstanceArgsΓ sig ι ctx as
      hI.params)
    {ts : Args 0 Γ (con.params hI.inst)}
    (hts : ValidArgsΓ sig ι ctx ts (con.fieldsAt hI.inst hI.levelSubst as))
    {i j : Nat} (hi : decl.cases[i]? = some (j, T, con)) {r ς χ : Grade} {Cs : Motives 0 Γ}
    {us : Branches 0 Γ} {κ : Universe 0}
    {C : Term 0 ((Γ.extend decl.varyingParams.length).extend 1)}
    (hC : Cs.get j = some ⟨decl.varyingParams.length, C⟩)
    (hprem : ValidRecursorPremises sig ι ctx decl qs ls ps hI as Cs us κ)
    {Rs : (con : Constructor decl.sorts decl.grades decl.levels decl.scope) →
      Telescope 0 ((Γ.extend decl.varyingParams.length).extend (con.params hI.inst).length)
        (con.nestResultParams hI.inst decl.names)}
    (hRs : ∀ c : decl.DataCase,
      ∃ πs, Constructor.ResultTypes sig ⟨κ.quality, r, ς⟩ c.con hI.inst decl.names
        hI.levelSubst (as.boundVarying decl.varying)
        (decl.motivesLifting hI as κ.level χ Cs) (Rs c.con) πs)
    (hut : ∀ (c : decl.DataCase) C' u,
      Cs.get c.j = some ⟨decl.varyingParams.length, C'⟩ →
      us.get c.i = some ⟨decl.varyingParams.length, (c.con.params hI.inst).length,
        (c.con.nestResultParams hI.inst decl.names).length, u⟩ →
      ValidTermΓ sig ι
        (hI.branchContext ctx as c.con (Rs c.con))
        u
        (hI.branchType C' as c))
    (hκ : (decl.sort hI.inst).quality = .prop → decl.cases ≠ [] →
      κ.quality = .prop)
    {u : Term 0 (((Γ.extend decl.varyingParams.length).extend (con.params hI.inst).length).extend
      (con.nestResultParams hI.inst decl.names).length)}
    (hu : us.get i = some ⟨_, _, _, u⟩)
    {rs : Args 0 Γ (con.nestResultParams hI.inst decl.names)}
    (hrs : Constructor.ResultTerms sig ⟨κ.quality, r, ς⟩ con hI.inst decl.names
      hI.levelSubst as
      (Lifting.ofMotives decl.names qs ls ps (hI.varyingTelescope as)
        as κ.level χ Cs)
      (Term.recursorAt r ς χ qs ls ps as κ Cs us) ts rs) :
    ValidEqTermΓ sig ι ctx
      (.recursor r ς χ D qs ls ps as (.ctor D qs ls ps as con.name ts.terms) κ Cs us)
      (((u.instantiate ((rs.rename (Ren.weakenN _)).rename (Ren.weakenN _))).instantiate
        (ts.rename (Ren.weakenN _))).instantiate (as.varying decl.varying))
      (C.motiveAt (as.varying decl.varying) (.ctor D qs ls ps as con.name ts.terms)) := by
  obtain ⟨hsig, -⟩ := hent.hasDataType h
  have hD := h.2.2
  subst hD
  have hd := has.1.distinct
  have hct := ValidEqTermΓ.ctor hent h hc hI hI hadm has (fun _ => Level.equivalence.refl _) hts
  have hj := TypeDeclaration.dataTypes_getElem?_of_cases (List.mem_of_getElem? hi)
  have hrec := ValidEqTermΓ.recursor hent hlifts h hI hI (Level.ListEquiv.refl _) hadm has hct
    hj hC hprem hprem.motives hprem.branches hRs hRs
    (fun c C' u₁ u₂ hC hu₁ hu₂ => by
      cases Branches.get_inj hu₁ hu₂
      exact hut c C' u₁ hC hu₁) hκ
  refine ⟨hrec.1, fun σ₁ σ₂ hσ => ?_⟩
  have hr := hrec.2 σ₁ σ₂ hσ
  rw [Term.instantiate₃_subst_closed]
  cases hq : κ.quality
  · have hrs' := Constructor.ResultTerms.subst_recursorAt σ₂ hrs
    rw [TypeDeclaration.varyingTelescope_subst] at hrs'
    have hred := Red.iota_subst (ι := ι) hsig hi σ₂ hI (as.subst σ₂) (ts.subst σ₂) hu hrs' hq
      (D' := T.name) (as := as.subst σ₂) (ls'' := ls) (qs'' := qs) (ps'' := ps)
    rw [Args.terms_subst, InstanceArgs.varying_subst] at hred
    exact ((ValidEqTerm₀.red_iff hd hred).1 hr.symm).symm
  · have hσ₁ := hσ.left has.1
    have hvar := EqSubst.append_varyingTelescope hI.inst hI.levelSubst as hσ₁
      (has.2 σ₁ σ₁ hσ₁) (InstanceArgs.LevelEquiv.refl _)
    have hi' := InstanceArgs.boundVarying_subst_append_of σ₁ as (a := as.subst σ₁) rfl
    have hct' : ValidEqTerm₀ sig ι ((Term.ctor T.name qs ls ps as con.name ts.terms).subst σ₁)
        ((Term.ctor T.name qs ls ps as con.name ts.terms).subst σ₁)
        ((hI.typeAt T.name as).subst
          (Subst.append σ₁ ((as.subst σ₁).varying decl.varying).toSubst)) := by
      rw [Term.subst, hi']
      exact hct.2 σ₁ σ₁ hσ₁
    have hCp := (hprem.motives_valid j T C hj hC).motive_prop hq hvar hct'
    rw [Term.motiveAt_varying_subst] at hr ⊢
    exact hr.prop_any hd hCp

/-- `(η_c)` keeps the meaning.

ADE: [`unitrec-β-ηᵛ`][ADE], in `Definition/LogicalRelation/Substitution/Introductions/Unit.agda`. -/
theorem ValidEqTermΓ.etaCtor {sigT : Signature} {Γ : Scope} {ctx : Context 0 Γ}
    (hent : sig.ValidEntries ι sigT) {decl : TypeDeclaration} {D : Name}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope}
    {con : Constructor decl.sorts decl.grades decl.levels decl.scope}
    (h : sigT.HasDataType D decl T) (hc : T.constructors = [con]) {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} (hI : decl.AsMany qs ls ps)
    (hadm : decl.constraint hI.inst)
    (hr : ∀ ν ∈ (con.fields hI.inst).nest decl.names, ν = .plain)
    {as : InstanceArgs 0 Γ decl.scope} {r ς χ : Grade} {t : Term 0 Γ} {Cs : Motives 0 Γ}
    {us : Branches 0 Γ} {κ : Universe 0} {i j : Nat}
    {C e : Term 0 ((Γ.extend decl.varyingParams.length).extend 1)}
    (has : ValidInstanceArgsΓ sig ι ctx as
      hI.params)
    (ht : ValidTermΓ sig ι ctx t (.inst D qs ls ps as))
    (he : ValidTermΓ sig ι (hI.motiveContext ctx as D) e C)
    (hCv : ValidTermΓ sig ι (hI.motiveContext ctx as D) C (.sort κ))
    (hi : decl.cases[i]? = some (j, T, con))
    (hu : us.get i = some ⟨decl.varyingParams.length, (con.params hI.inst).length, 0,
      e.atCtor T.name qs ls ps (as.boundVarying decl.varying) con.name (con.params hI.inst)⟩)
    (hκ : (decl.sort hI.inst).quality = .prop → decl.cases ≠ [] →
      κ.quality = .prop) :
    ValidEqTermΓ sig ι ctx (e.motiveAt (as.varying decl.varying) t)
      (.recursor r ς χ D qs ls ps as t κ Cs us) (C.motiveAt (as.varying decl.varying) t) := by
  obtain ⟨hsig, hv⟩ := hent.hasDataType h
  obtain ⟨hdecl, hT, hD⟩ := id hsig
  subst hD
  have hctx := ht.1.1
  have hd := hctx.distinct
  have hcon : con ∈ T.constructors := hc ▸ List.mem_singleton_self con
  -- The substitutions of the scope of the motive at the arguments that vary of the instance.
  have hvar : ∀ {σ₁ σ₂ : Subst 0 [] Γ}, EqSubst sig ι ctx σ₁ σ₂ →
      EqSubst sig ι (ctx.append (hI.varyingTelescope as))
        (Subst.append σ₁ ((as.subst σ₁).varying decl.varying).toSubst)
        (Subst.append σ₂ ((as.subst σ₂).varying decl.varying).toSubst) := fun hσ =>
    EqSubst.append_varyingTelescope hI.inst hI.levelSubst as hσ (has.2 _ _ hσ)
      (InstanceArgs.LevelEquiv.refl _)
  have hinst : ∀ σ : Subst 0 [] Γ,
      (hI.typeAt T.name as).subst
        (Subst.append σ ((as.subst σ).varying decl.varying).toSubst) =
      .inst T.name qs ls ps (as.subst σ) := fun σ => by
    rw [Term.subst, InstanceArgs.boundVarying_subst_append_of σ as (a := as.subst σ) rfl]
  refine ⟨⟨hctx, fun σ₁ σ₂ hσ => ?_⟩, fun σ₁ σ₂ hσ => ?_⟩
  · rw [Term.motiveAt_varying_subst, Term.motiveAt_varying_subst]
    exact hCv.motive (hvar hσ) ((hinst σ₁).symm ▸ ht.2 σ₁ σ₂ hσ)
  have ht' := ht.2 σ₁ σ₂ hσ
  have hσ₁ := hσ.left hctx
  rw [Term.motiveAt_varying_subst, Term.motiveAt_varying_subst]
  cases hq : κ.quality
  · have hs : (decl.sort hI.inst).quality = .type := by
      cases hs : (decl.sort hI.inst).quality
      · rfl
      · exact nomatch hq.symm.trans (hκ hs (List.ne_nil_of_mem (List.mem_of_getElem? hi)))
    have hE := decl.instanceRel_indexData (sig := sig) (ι := ι) hI (hv.params hI.inst hadm _)
    have hm := hv.blockMono hd hdecl hI hadm
    obtain ⟨hS, -, hbisim⟩ := hv.fieldsRelAt_premises hd hdecl hI hadm
      (leaf := fun X : BlockFamily => X.leaf sig ι)
      (fun P => TermRel.computed sig ι fun v w => P (v, w))
      (fun X D _ _ h => BlockFamily.leaf_levelEquiv X D h)
      (fun X hX D B hB => funext fun t => funext fun u =>
        propext (BlockFamily.leaf_iff hE.keepsSupport hX hB t u))
    have hA₀ := (hE.isPer T.name).left
      (decl.instanceRel_inst (sig := sig) (ι := ι) hI T.name (has.2 σ₁ σ₁ hσ₁))
    have hcomp : Computesι sig ι (.inst T.name qs ls ps (as.subst σ₁))
        (.inst T.name qs ls ps (as.subst σ₁)) := (Whnf.inst ..).computes
    have hU := hv.univRel_at hd hdecl hI hadm hs hT (Level.ListEquiv.refl _) hA₀
    have hU' := levelRel_univ_iff.2 hU
    have hnp := Computesι.not_computesToProp hd hcomp hU'
    obtain ⟨v', w₁, w₂, R', hv', hw₁, hw₂, hR', hrel⟩ := ht'.2.1 hnp
    cases Computesι.det hd hcomp hv'
    have hrel' := (HasEq.unique hd hR' (.univ _ hU') w₁ w₂).1 hrel
    obtain ⟨T', hT', hn, con', hcon', fs₁, fs₂, ⟨qs₁, ls₁, ps₁, Δ₁, as₁, rfl⟩,
      ⟨qs₂, ls₂, ps₂, Δ₂, as₂, rfl⟩, hS₁₂⟩ := DataType.blockRel_inv hE.isPer hm hbisim hA₀ hrel'
    cases List.eq_of_nodup_map (TypeDeclaration.dataTypes_nodup (hd.nodup hdecl)) hT' hT hn
    rw [hc, List.mem_singleton] at hcon'
    subst hcon'
    obtain ⟨ts₁, ts₂, rfl, rfl⟩ := TelRel.exists_args hd
      (hS _ Family.lfp_respects T hT con' hcon ls hI _ hA₀) _ _ hS₁₂
    have hct : ValidEqTerm₀ sig ι (t.subst σ₁)
        (.ctor T.name qs ls ps (as.subst σ₂) con'.name ts₂.terms)
        (.inst T.name qs ls ps (as.subst σ₁)) :=
      FieldRel.validEqTerm hd (FieldRel.univ rfl hU) hcomp ⟨_, _, hw₁, (Whnf.ctor ..).computes,
        Family.lfp_closed hm _ _ hA₀ _ ⟨T, hT, rfl, con', hcon, ts₁.terms, ts₂.terms,
          ⟨_, _, _, _, _, rfl⟩, ⟨_, _, _, _, _, rfl⟩, hS₁₂⟩⟩
    have hb := he.2 _ _ ((EqSubst.var_iff _ _
      (Subst.append (n := 1) (Subst.append σ₁ ((as.subst σ₁).varying decl.varying).toSubst)
        (Subst.closedSingle (t.subst σ₁)))
      (Subst.append (n := 1) (Subst.append σ₂ ((as.subst σ₂).varying decl.varying).toSubst)
        (Subst.closedSingle _))).2 ⟨hvar hσ, (hinst σ₁).symm ▸ hct⟩)
    have hbr : ValidEqTerm₀ sig ι
        ((e.subst (Subst.lift
          (Subst.append σ₁ ((as.subst σ₁).varying decl.varying).toSubst))).subst₀
          (Subst₀.single (t.subst σ₁)))
        ((e.atCtor T.name qs ls ps (as.boundVarying decl.varying) con'.name
          (con'.params hI.inst)).subst (Subst.append
            (Subst.append σ₂ ((as.subst σ₂).varying decl.varying).toSubst) ts₂.toSubst))
        ((C.subst (Subst.lift
          (Subst.append σ₁ ((as.subst σ₁).varying decl.varying).toSubst))).subst₀
          (Subst₀.single (t.subst σ₁))) := by
      erw [Term.atCtor_subst_append]
      rw [InstanceArgs.boundVarying_subst_append_of σ₂ as (a := as.subst σ₂) rfl]
      erw [Term.subst_lift_single, Term.subst_lift_single, Term.subst_lift_single]
      exact hb
    exact ((ValidEqTerm₀.redStar_iff hd (RedStar.recursor hw₂.1 hq)).2
      ((ValidEqTerm₀.red_iff hd (Red.iota_subst₀ hsig hi σ₂ hI (as.subst σ₂) ts₂ hu hr hq)).2
        hbr.symm)).symm
  · have ht₁ := ht.2 σ₁ σ₁ hσ₁
    have ht₁' : ValidEqTerm₀ sig ι (t.subst σ₁) (t.subst σ₁)
        ((hI.typeAt T.name as).subst
          (Subst.append σ₁ ((as.subst σ₁).varying decl.varying).toSubst)) := by
      rw [hinst]
      exact ht₁
    have hCp := hCv.motive_prop hq (hvar hσ₁) ht₁'
    have hb := he.2 _ _ ((EqSubst.var_iff _ _
      (Subst.append (n := 1) (Subst.append σ₁ ((as.subst σ₁).varying decl.varying).toSubst)
        (Subst.closedSingle (t.subst σ₁)))
      (Subst.append (n := 1) (Subst.append σ₁ ((as.subst σ₁).varying decl.varying).toSubst)
        (Subst.closedSingle (t.subst σ₁)))).2 ⟨hvar hσ₁, ht₁'⟩)
    erw [Term.subst_lift_single] at hCp
    erw [Term.subst_lift_single, Term.subst_lift_single]
    obtain ⟨w, R'', hw, hR'', hrel''⟩ := hb.2.2 hCp
    exact ⟨hb.1, fun hn => absurd hCp hn,
      fun _ => ⟨w, R'', hw, hR'', hR''.prop_any hd (hCp.isProp hd hw) hrel''⟩⟩

end

end Sic.Core
