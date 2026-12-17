module

public import Sic.Core.Lifting.Extension
public import Sic.Core.Soundness.Corecursors
public import Sic.Core.Soundness.Nesting
public import Sic.Core.Soundness.Recursors.Premises
import Sic.Core.Meaning.Judgments
import Sic.Core.Results.Extension
import Sic.Core.Results.Substitution
import Sic.Core.Resumption.Extension
import Sic.Core.Resumption.Substitution
import Sic.Core.Soundness.Coinduction
import Sic.Core.Soundness.Corecursors.Nested
import Sic.Core.Soundness.Recursors
import Sic.Core.Soundness.Resumption
import Sic.Core.Soundness.Rules
import Sic.Core.Soundness.Substitution
import Sic.Core.Soundness.Transport
import Sic.Core.Substitution.Nesting
import Sic.Core.Typing.Induction
import Sic.Core.Typing.Lifting
import Sic.Core.Typing.Presuppositions
import Sic.Core.Typing.Signature

/-!
# Soundness of the Judgments

This module states that every judgment of annex 15 of RFC 36 is meaningful, as annex 21 defines it,
at every value of its level variables, in a signature whose constant declarations the interpretation
gives terms of their types, `(hyp_ι)`.

The proof is by the induction on the derivations, `Derivations.induction`, with the fields of
`SoundnessIn` as its motives.
Each case takes the values `η` of the level variables, instantiates the levels of its premises by
them, which commutes with the substitutions and the entries of the contexts and of the signature,
and concludes by the rule of the same name in `Sic/Core/Soundness/Rules.lean`,
`Sic/Core/Soundness/Recursors.lean`, `Sic/Core/Soundness/Corecursors.lean`,
`Sic/Core/Soundness/Transport.lean` or `Sic/Core/Soundness/Coinduction.lean`.
A premise that is not a subterm of the derivation, such as the well-formed signature that
`presuppositions` gives, has no hypothesis of the induction, so the meaningful signature and context
of a case come from the meaning of one of its premises.
The type declarations, their fields and their destructors have an induction of their own, after that
of the judgments in a context, since a nested field reads the soundness of the typing on derivations
that are no subterms of its own, those of the types that it goes through.

ADE prove the fundamental theorem for their judgments with a context of definitions and without
levels, whose definitions have bodies, so that they need no interpretation.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

/-- The interpretation `ι` gives each constant declaration of the signature a term of its type, in
the signature.
RFC: `\mathsf{hyp}_\iota` -/
def ValidInterpretation (ι : Interpretation) (sig : Signature) : Prop :=
  ∀ c, .constantDeclaration c ∈ sig → ValidConstantDeclaration sig ι c

/-! ## Judgments in a Signature That Gives Their Entries Their Meaning

The judgments in a context are proved meaningful by the induction on the derivations, whose cases
take their premises at levels without variables. -/

/-- Every judgment typed in the signature `Σ_T` is meaningful in a signature `Σ` that gives the
entries of `Σ_T` their meaning.
Its counterpart in ADE is for the judgments in a context.

ADE: [`fundamental`][ADE], in `Definition/LogicalRelation/Fundamental.agda`. -/
structure SoundnessIn : Prop where
  /-- A well-formed constant definition. -/
  wfConstantDefinition : ∀ {ι : Interpretation} {sigM sig : Signature} {d : ConstantDefinition},
    sigM.Distinct → sigM.LiftsInOrder → sigM.ValidEntries ι sig → WfConstantDefinition sig d →
      ValidConstantDefinition sigM ι d
  /-- A well-formed context. -/
  wfCtx : ∀ {ι : Interpretation} {sigM sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ},
    sigM.Distinct → sigM.LiftsInOrder → sigM.ValidEntries ι sig → WfCtx sig ctx →
      ValidCtx sigM ι ctx
  /-- A type. -/
  wfType : ∀ {ι : Interpretation} {sigM sig : Signature} {k : Nat} {Γ : Scope}
    {ctx : Context k Γ} {A : Term k Γ},
      sigM.Distinct → sigM.LiftsInOrder → sigM.ValidEntries ι sig →
      WfType sig ctx A → ValidType sigM ι ctx A
  /-- An equality of types. -/
  eqType : ∀ {ι : Interpretation} {sigM sig : Signature} {k : Nat} {Γ : Scope}
    {ctx : Context k Γ} {A B : Term k Γ},
      sigM.Distinct → sigM.LiftsInOrder → sigM.ValidEntries ι sig →
      EqType sig ctx A B → ValidEqType sigM ι ctx A B
  /-- A typing. -/
  hasType : ∀ {ι : Interpretation} {sigM sig : Signature} {k : Nat} {Γ : Scope}
    {ctx : Context k Γ} {t A : Term k Γ},
      sigM.Distinct → sigM.LiftsInOrder → sigM.ValidEntries ι sig →
      HasType sig ctx t A → ValidTerm sigM ι ctx t A
  /-- An equality of terms. -/
  eqTerm : ∀ {ι : Interpretation} {sigM sig : Signature} {k : Nat} {Γ : Scope}
    {ctx : Context k Γ} {t u A : Term k Γ},
      sigM.Distinct → sigM.LiftsInOrder → sigM.ValidEntries ι sig →
      EqTerm sig ctx t u A → ValidEqTerm sigM ι ctx t u A
  /-- Arguments of a telescope. -/
  hasArgs : ∀ {ι : Interpretation} {sigM sig : Signature} {k : Nat} {Γ : Scope}
    {ps : List Parameter} {ctx : Context k Γ} {ts : Args k Γ ps} {Θ : Telescope k Γ ps},
      sigM.Distinct → sigM.LiftsInOrder → sigM.ValidEntries ι sig → HasArgs sig ctx ts Θ →
        ValidArgs sigM ι ctx ts Θ
  /-- Equal arguments of a telescope. -/
  eqArgs : ∀ {ι : Interpretation} {sigM sig : Signature} {k : Nat} {Γ : Scope}
    {ps : List Parameter} {ctx : Context k Γ} {ts us : Args k Γ ps} {Θ : Telescope k Γ ps},
      sigM.Distinct → sigM.LiftsInOrder → sigM.ValidEntries ι sig → EqArgs sig ctx ts us Θ →
        ValidEqArgs sigM ι ctx ts us Θ
  /-- Arguments of an instance. -/
  hasInstanceArgs : ∀ {ι : Interpretation} {sigM sig : Signature} {k : Nat} {Γ Δ : Scope}
    {ctx : Context k Γ} {as : InstanceArgs k Γ Δ} {params : Context k Δ},
      sigM.Distinct → sigM.LiftsInOrder → sigM.ValidEntries ι sig →
        HasInstanceArgs sig ctx as params → ValidInstanceArgs sigM ι ctx as params
  /-- Equal arguments of instances. -/
  eqInstanceArgs : ∀ {ι : Interpretation} {sigM sig : Signature} {k : Nat} {Γ Δ : Scope}
    {ctx : Context k Γ} {as₁ as₂ : InstanceArgs k Γ Δ} {params : Context k Δ},
      sigM.Distinct → sigM.LiftsInOrder → sigM.ValidEntries ι sig →
        EqInstanceArgs sig ctx as₁ as₂ params → ValidEqInstanceArgs sigM ι ctx as₁ as₂ params
  /-- A telescope in a sort. -/
  wfTelescope : ∀ {ι : Interpretation} {sigM sig : Signature} {k : Nat} {Γ : Scope}
    {ps : List Parameter} {ctx : Context k Γ} {Θ : Telescope k Γ ps} {κ : Universe k},
      sigM.Distinct → sigM.LiftsInOrder → sigM.ValidEntries ι sig → WfTelescope sig ctx Θ κ →
        ValidTelescope sigM ι ctx Θ κ
  /-- An equality of telescopes in a sort. -/
  eqTelescope : ∀ {ι : Interpretation} {sigM sig : Signature} {k : Nat} {Γ : Scope}
    {ps : List Parameter} {ctx : Context k Γ} {Θ₁ Θ₂ : Telescope k Γ ps} {κ : Universe k},
      sigM.Distinct → sigM.LiftsInOrder → sigM.ValidEntries ι sig → EqTelescope sig ctx Θ₁ Θ₂ κ →
        ValidEqTelescope sigM ι ctx Θ₁ Θ₂ κ

theorem Destructors.Pos.obsSubstOf_corecAt_atLevels {k k' : Nat} {Γ Δ : Scope} (η : Fin k → Nat)
    {d : Name} {p q ς : Grade} {ps₁ : List Parameter} {ns : List Name} {ds : Destructors k' Δ ns}
    {Ξ : Scope} {Θ : Telescope k' Ξ ps₁} {B : Term k' (Ξ.extend ps₁.length)}
    {ψ : ResultOwnership Grade ps₁.length} (hpos : ds.Pos d p q ς Ξ Θ B ψ) (r : Grade) (D : Name)
    (qs : List Quality) (ls : List (Level k)) (ps : List Grade) (as : InstanceArgs k Γ Δ)
    (Ss : States k Γ) (gs : DestructorBranches k Γ) (ps' : List Parameter) :
    ∀ {a} (x : Var Ξ a),
      (hpos.obsSubstOf D qs ls ps (as.rename (Ren.weakenN ps'.length))
        (Term.corecAt r D qs ls ps as Ss gs ps') x).substLevels
        (fun i => (.ofNat (η i) : Level 0)) =
      hpos.obsSubstOf D qs (ls.map (Level.atLevels η)) ps
        ((as.atLevels η).rename (Ren.weakenN ps'.length))
        (Term.corecAt r D qs (ls.map (Level.atLevels η)) ps (as.atLevels η)
          (Ss.substLevels fun i => .ofNat (η i)) (gs.substLevels fun i => .ofNat (η i)) ps') x :=
  hpos.obsSubst_substLevels _ (fun d' ps'' => by
    rw [Term.observation_substLevels, Term.corecAt_substLevels, InstanceArgs.substLevels_rename,
      Level.subst_ofNat, InstanceArgs.atLevels])
    (fun x => by
      rw [InstanceArgs.toSubst_substLevels, InstanceArgs.substLevels_rename, InstanceArgs.atLevels])

theorem CorecBranchesEqValid.atLevels {sig : Signature} {ι : Interpretation} {k : Nat}
    {Γ : Scope} {ctx : Context k Γ} {decl : TypeDeclaration} {qs : List Quality}
    {ls : List (Level k)} {ps : List Grade} (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (hl : ls.length = decl.levels) {as : InstanceArgs k Γ decl.scope}
    {r : Grade} {Ss : States k Γ} {gs₁ gs₂ : DestructorBranches k Γ}
    (hgs : ∀ i j T' d (ps'' : List Parameter)
      (S' : Telescope k (Γ.extend decl.varyingParams.length) ps''),
      decl.codataCases[i]? = some (j, T', d) →
      Ss.get j = some ⟨decl.varyingParams.length, ps'', S'⟩ →
      ∀ (p q ς : Grade) (ps₁ : List Parameter) (Ξ : Scope) (Θ : Telescope decl.levels Ξ ps₁)
        (B : Term decl.levels (Ξ.extend ps₁.length)) (ψ : ResultOwnership Grade ps₁.length),
      (T'.body hqp.inst).Pos d p q ς Ξ Θ B ψ →
      ∃ g₁ g₂, gs₁.get i = some ⟨decl.varyingParams.length, ps''.length, ps₁.length, g₁⟩ ∧
        gs₂.get i = some ⟨decl.varyingParams.length, ps''.length, ps₁.length, g₂⟩)
    (hgt : ∀ i j T' d (ps'' : List Parameter)
      (S' : Telescope k (Γ.extend decl.varyingParams.length) ps'') (p q ς : Grade)
      (ps₁ : List Parameter) (Ξ : Scope) (Θ : Telescope decl.levels Ξ ps₁)
      (B : Term decl.levels (Ξ.extend ps₁.length)) (ψ : ResultOwnership Grade ps₁.length)
      (g₁ g₂ : Term k (((Γ.extend decl.varyingParams.length).extend ps''.length).extend
        ps₁.length)),
      decl.codataCases[i]? = some (j, T', d) →
      Ss.get j = some ⟨decl.varyingParams.length, ps'', S'⟩ →
      (hd : (T'.body hqp.inst).Pos d p q ς Ξ Θ B ψ) →
      gs₁.get i = some ⟨decl.varyingParams.length, ps''.length, ps₁.length, g₁⟩ →
      gs₂.get i = some ⟨decl.varyingParams.length, ps''.length, ps₁.length, g₂⟩ →
      ValidEqTerm sig ι (((ctx.append (decl.varyingTelescope hqp.inst (ls.getFin hl) as)).append
          S').append ((Θ.substLevels (ls.getFin hl)).subst
        (hd.obsSubstOf T'.name qs ls ps
          ((as.boundVarying decl.varying).rename (Ren.weakenN ps''.length))
          (Term.corecAt r T'.name qs ls ps (as.boundVarying decl.varying)
            (Ss.rename (Ren.weakenN _)) (gs₁.rename (Ren.weakenN _)) ps''))))
        g₁ g₂
        (Term.branchResult decl.names B
          ((decl.sort hqp.inst).substLevels (ls.getFin hl)) r
          (ψ.constant.getD .unrestrictedUnrestricted)
          (((Ss.rename (Ren.weakenN _)).rename (Ren.weakenN ps''.length)).rename
            (Ren.weakenN ps₁.length))
          ((B.substLevels (ls.getFin hl)).subst (Subst.liftN _
            (hd.obsSubstOf T'.name qs ls ps
              ((as.boundVarying decl.varying).rename (Ren.weakenN ps''.length))
              (Term.corecAt r T'.name qs ls ps (as.boundVarying decl.varying)
                (Ss.rename (Ren.weakenN _)) (gs₁.rename (Ren.weakenN _)) ps''))))))
    (η : Fin k → Nat) :
    CorecBranchesEqValid sig ι (ctx.atLevels η) decl qs
      (ls.map (Level.atLevels η)) ps hqp (Level.length_atLevels η hl)
      (as.atLevels η) r (Ss.substLevels fun i => .ofNat (η i))
      (gs₁.substLevels fun i => .ofNat (η i)) (gs₂.substLevels fun i => .ofNat (η i)) := by
  refine ⟨fun i j T' d ps'' S' hi hSj p q ς ps₁ Ξ Θ B ψ hpos => ?_,
    fun i j T' d ps'' S' p q ς ps₁ Ξ Θ B ψ g₁ g₂ hi hSj hpos hg₁ hg₂ => ?_⟩
  · obtain ⟨S₀, hS₀, rfl⟩ := States.get_substLevels _ hSj
    obtain ⟨g₁, g₂, hg₁, hg₂⟩ := hgs i j T' d ps'' S₀ hi hS₀ p q ς ps₁ Ξ Θ B ψ hpos
    exact ⟨_, _, DestructorBranches.get_substLevels_of _ hg₁,
      DestructorBranches.get_substLevels_of _ hg₂⟩
  · obtain ⟨S₀, hS₀, rfl⟩ := States.get_substLevels _ hSj
    obtain ⟨g₁₀, hg₁₀, rfl⟩ := DestructorBranches.get_substLevels _ hg₁
    obtain ⟨g₂₀, hg₂₀, rfl⟩ := DestructorBranches.get_substLevels _ hg₂
    let L : Fin k → Level 0 := fun i => .ofNat (η i)
    have hb := hgt i j T' d ps'' S₀ p q ς ps₁ Ξ Θ B ψ g₁₀ g₂₀ hi hS₀ hpos hg₁₀ hg₂₀ η
    have ho {a : Scope.Entry} (x : Var Ξ a) :
        (hpos.obsSubstOf T'.name qs ls ps
          ((as.boundVarying decl.varying).rename (Ren.weakenN ps''.length))
          (Term.corecAt r T'.name qs ls ps (as.boundVarying decl.varying)
            (Ss.rename (Ren.weakenN _)) (gs₁.rename (Ren.weakenN _)) ps'') x).substLevels L =
        hpos.obsSubstOf T'.name qs (ls.map (Level.subst L)) ps
          (((as.boundVarying decl.varying).substLevels L).rename (Ren.weakenN ps''.length))
          (Term.corecAt r T'.name qs (ls.map (Level.subst L)) ps
            ((as.boundVarying decl.varying).substLevels L)
            ((Ss.substLevels L).rename (Ren.weakenN _))
            ((gs₁.substLevels L).rename (Ren.weakenN _)) ps'') x := by
      rw [hpos.obsSubstOf_substLevels, Term.corecAt_substLevels, InstanceArgs.substLevels_rename,
        States.substLevels_rename, DestructorBranches.substLevels_rename]
    simp only [Context.atLevels, Term.atLevels] at hb
    rw [Context.substLevels_append, Context.substLevels_append L _ S₀,
      Context.substLevels_append_varyingTelescope (hI := ⟨hqp, hl⟩),
      Telescope.substLevels_subst_of ho,
      Telescope.substLevels_substLevels_getFin, Term.branchResult_substLevels,
      Universe.substLevels_substLevels_getFin,
      Term.substLevels_subst_of (Subst.liftN_substLevels_of _ ho),
      Term.substLevels_substLevels_getFin, InstanceArgs.boundVarying_substLevels] at hb
    simp only [States.substLevels_rename] at hb
    exact hb

theorem ValidRecursorPremises.atLevels {sig : Signature} {ι : Interpretation} {k : Nat}
    {Γ : Scope} {ctx : Context k Γ} {decl : TypeDeclaration} {qs : List Quality}
    {ls : List (Level k)} {ps : List Grade} {hqp : Instance.AsMany decl.sorts decl.grades qs ps}
    {hl : ls.length = decl.levels} {as : InstanceArgs k Γ decl.scope} {Cs : Motives k Γ}
    {us : Branches k Γ} {κ : Universe k} (η : Fin k → Nat)
    (hCs : ∀ j T', decl.dataTypes[j]? = some T' →
      ∃ C', Cs.get j = some ⟨decl.varyingParams.length, C'⟩)
    (hCt : ∀ j T' C', decl.dataTypes[j]? = some T' →
      Cs.get j = some ⟨decl.varyingParams.length, C'⟩ →
      ValidTermΓ sig ι (((ctx.append (decl.varyingTelescope hqp.inst (ls.getFin hl) as)).var
        (.inst T'.name qs ls ps (as.boundVarying decl.varying))).atLevels η) (C'.atLevels η)
        ((Term.sort κ).atLevels η))
    (hus : ∀ i j T' con, decl.cases[i]? = some (j, T', con) →
      ∃ u, us.get i = some ⟨decl.varyingParams.length, (con.params hqp.inst).length,
        (con.nestResultParams hqp.inst decl.names).length, u⟩) :
    ValidRecursorPremises sig ι (ctx.atLevels η) decl qs (ls.map (Level.atLevels η)) ps hqp
      (Level.length_atLevels η hl) (as.atLevels η) (Cs.atLevels η) (us.atLevels η)
      (κ.atLevels η) where
  motives j T' hj := let ⟨_, hC'⟩ := hCs j T' hj; ⟨_, Motives.get_substLevels_of _ hC'⟩
  motives_valid j T' C' hj hC' := by
    obtain ⟨C₀, hC₀, rfl⟩ := Motives.get_substLevels _ hC'
    have hCv := hCt j T' C₀ hj hC₀
    simp only [Context.atLevels, Context.substLevels, Term.atLevels, Term.substLevels] at hCv
    rw [Context.substLevels_append_varyingTelescope (hI := ⟨hqp, hl⟩),
        InstanceArgs.boundVarying_substLevels] at hCv
    exact hCv
  branches i j T' con hi := let ⟨_, hu⟩ := hus i j T' con hi; ⟨_, Branches.get_substLevels_of _ hu⟩

theorem Constructor.ResultTypes.substLevels_motivesLifting {sig sig' : Signature}
    {v : Lifting.Variables} {decl : TypeDeclaration} {k k'' : Nat} {Γ : Scope}
    {qs : List Quality} {ls : List (Level k)} {ps : List Grade}
    {hqp : Instance.AsMany decl.sorts decl.grades qs ps} {hl : ls.length = decl.levels}
    {as : InstanceArgs k Γ decl.scope} {κ : Universe k} {χ : Grade} {Cs : Motives k Γ}
    {con : Constructor decl.sorts decl.grades decl.levels decl.scope}
    {R : Telescope k ((Γ.extend decl.varyingParams.length).extend (con.params hqp.inst).length)
      (con.nestResultParams hqp.inst decl.names)} {πs : List Grade}
    (hs : ∀ decl, Entry.typeDeclaration decl ∈ sig → Entry.typeDeclaration decl ∈ sig')
    (ls' : Fin k → Level k'')
    (h : Constructor.ResultTypes sig v con hqp.inst decl.names (ls.getFin hl)
      (as.boundVarying decl.varying)
      (decl.motivesLifting ⟨hqp, hl⟩ as κ.level χ Cs) R πs) :
    Constructor.ResultTypes sig' v con hqp.inst decl.names
      ((ls.map (Level.subst ls')).getFin ((List.length_map _).trans hl))
      ((as.substLevels ls').boundVarying decl.varying)
      (decl.motivesLifting (ls := ls.map (Level.subst ls')) ⟨hqp, (List.length_map _).trans hl⟩
        (as.substLevels ls') (κ.substLevels ls').level χ (Cs.substLevels ls'))
      (R.substLevels ls') πs := by
  have h' := Terms.ResultTypes.ofTypeDeclarations hs (h.substLevels ls')
  rw [TypeDeclaration.motivesLifting_substLevels, ← Level.getFin_map_subst ls' ls hl] at h'
  rw [← InstanceArgs.boundVarying_substLevels]
  exact h'

theorem Constructor.ResultTypes.forall_substLevels_ofTypeDeclarations {sig sig' : Signature}
    {v : Lifting.Variables} {decl : TypeDeclaration} {k k'' : Nat} {Γ : Scope}
    {qs : List Quality} {ls : List (Level k)} {ps : List Grade}
    {hqp : Instance.AsMany decl.sorts decl.grades qs ps} {hl : ls.length = decl.levels}
    {as : InstanceArgs k Γ decl.scope} {κ : Universe k} {χ : Grade} {Cs : Motives k Γ}
    {Rs : (con : Constructor decl.sorts decl.grades decl.levels decl.scope) →
      Telescope k ((Γ.extend decl.varyingParams.length).extend (con.params hqp.inst).length)
        (con.nestResultParams hqp.inst decl.names)}
    (hs : ∀ decl, Entry.typeDeclaration decl ∈ sig → Entry.typeDeclaration decl ∈ sig')
    (ls' : Fin k → Level k'')
    (h : ∀ (i : Nat) j T' con, decl.cases[i]? = some (j, T', con) →
      ∃ πs, Constructor.ResultTypes sig v con hqp.inst decl.names (ls.getFin hl)
        (as.boundVarying decl.varying)
        (decl.motivesLifting ⟨hqp, hl⟩ as κ.level χ Cs) (Rs con) πs) :
    ∀ (i : Nat) j T' con, decl.cases[i]? = some (j, T', con) →
      ∃ πs, Constructor.ResultTypes sig' v con hqp.inst decl.names
        ((ls.map (Level.subst ls')).getFin ((List.length_map _).trans hl))
        ((as.substLevels ls').boundVarying decl.varying)
        (decl.motivesLifting (ls := ls.map (Level.subst ls')) ⟨hqp, (List.length_map _).trans hl⟩
          (as.substLevels ls') (κ.substLevels ls').level χ (Cs.substLevels ls'))
        ((Rs con).substLevels ls') πs :=
  fun i j T' con hi => (h i j T' con hi).imp fun _ h => h.substLevels_motivesLifting hs ls'

theorem CorecBranchesValid.atLevels {sig : Signature} {ι : Interpretation} {k : Nat}
    {Γ : Scope} {ctx : Context k Γ} {decl : TypeDeclaration} {qs : List Quality}
    {ls : List (Level k)} {ps : List Grade} (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (hl : ls.length = decl.levels) {as : InstanceArgs k Γ decl.scope}
    {r : Grade} {Ss : States k Γ} {gs : DestructorBranches k Γ}
    (hgs : ∀ i j T' d (ps'' : List Parameter)
      (S' : Telescope k (Γ.extend decl.varyingParams.length) ps''),
      decl.codataCases[i]? = some (j, T', d) →
      Ss.get j = some ⟨decl.varyingParams.length, ps'', S'⟩ →
      ∀ (p q ς : Grade) (ps₁ : List Parameter) (Ξ : Scope) (Θ : Telescope decl.levels Ξ ps₁)
        (B : Term decl.levels (Ξ.extend ps₁.length)) (ψ : ResultOwnership Grade ps₁.length),
      (T'.body hqp.inst).Pos d p q ς Ξ Θ B ψ →
      ∃ g, gs.get i = some ⟨decl.varyingParams.length, ps''.length, ps₁.length, g⟩)
    (hgt : ∀ i j T' d (ps'' : List Parameter)
      (S' : Telescope k (Γ.extend decl.varyingParams.length) ps'') (p q ς : Grade)
      (ps₁ : List Parameter) (Ξ : Scope) (Θ : Telescope decl.levels Ξ ps₁)
      (B : Term decl.levels (Ξ.extend ps₁.length)) (ψ : ResultOwnership Grade ps₁.length)
      (g : Term k (((Γ.extend decl.varyingParams.length).extend ps''.length).extend ps₁.length)),
      decl.codataCases[i]? = some (j, T', d) →
      Ss.get j = some ⟨decl.varyingParams.length, ps'', S'⟩ →
      (hd : (T'.body hqp.inst).Pos d p q ς Ξ Θ B ψ) →
      gs.get i = some ⟨decl.varyingParams.length, ps''.length, ps₁.length, g⟩ →
      ValidTerm sig ι (((ctx.append (decl.varyingTelescope hqp.inst (ls.getFin hl) as)).append
          S').append ((Θ.substLevels (ls.getFin hl)).subst
        (hd.obsSubstOf T'.name qs ls ps
          ((as.boundVarying decl.varying).rename (Ren.weakenN ps''.length))
          (Term.corecAt r T'.name qs ls ps (as.boundVarying decl.varying)
            (Ss.rename (Ren.weakenN _)) (gs.rename (Ren.weakenN _)) ps'')))) g
        (Term.branchResult decl.names B
          ((decl.sort hqp.inst).substLevels (ls.getFin hl)) r
          (ψ.constant.getD .unrestrictedUnrestricted)
          (((Ss.rename (Ren.weakenN _)).rename (Ren.weakenN ps''.length)).rename
            (Ren.weakenN ps₁.length))
          ((B.substLevels (ls.getFin hl)).subst (Subst.liftN _
            (hd.obsSubstOf T'.name qs ls ps
              ((as.boundVarying decl.varying).rename (Ren.weakenN ps''.length))
              (Term.corecAt r T'.name qs ls ps (as.boundVarying decl.varying)
                (Ss.rename (Ren.weakenN _)) (gs.rename (Ren.weakenN _)) ps''))))))
    (η : Fin k → Nat) :
    CorecBranchesValid sig ι (ctx.atLevels η) decl qs
      (ls.map (Level.atLevels η)) ps hqp (Level.length_atLevels η hl)
      (as.atLevels η) r (Ss.substLevels fun i => .ofNat (η i))
      (gs.substLevels fun i => .ofNat (η i)) :=
  CorecBranchesEqValid.atLevels hqp hl
    (fun i j T' d ps'' S' hi hSj p q ς ps₁ Ξ Θ B ψ hpos =>
      have ⟨g, hg⟩ := hgs i j T' d ps'' S' hi hSj p q ς ps₁ Ξ Θ B ψ hpos
      ⟨g, g, hg, hg⟩)
    (fun i j T' d ps'' S' p q ς ps₁ Ξ Θ B ψ g₁ g₂ hi hSj hpos hg₁ hg₂ => by
      cases DestructorBranches.get_inj hg₁ hg₂
      exact hgt i j T' d ps'' S' p q ς ps₁ Ξ Θ B ψ g₁ hi hSj hpos hg₁) η

/-- The result of each destructor of a block of a well-formed signature has a resumption at its
nesting, in a signature that gives the meaning of its entries, at any closed substitution of its
variables, as the meaning of the corecursor asks. -/
theorem Signature.HasCodataType.resumedIn {sig sigT : Signature} {ι : Interpretation}
    (hsig : WfSig sigT) (hι : sig.ValidEntries ι sigT) {D : Name} {decl : TypeDeclaration}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sigT.HasCodataType D decl T) {qs : List Quality} {ps : List Grade}
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hadm : decl.constraint hqp.inst)
    (r : Grade) {ls : List (Level 0)} (hl : ls.length = decl.levels) :
    decl.Resumes (sig.interpret ι) ⟨hqp, hl⟩ r :=
  fun {_ _} hj {_ _ _ _ _ _ _ _ ψ} hpos φ Ss gs t =>
  have ⟨w, hw⟩ := (Signature.HasCodataType.resumable (names := decl.names) (r := r) (qs := qs)
    (ls := ls) (ps := ps) (κ := (decl.sort hqp.inst).substLevels (ls.getFin hl))
    (χ := ψ.constant.getD .unrestrictedUnrestricted) hsig ⟨h.1, List.mem_of_getElem? hj, rfl⟩
    hqp hadm hpos (ls.getFin hl) φ).exists Ss gs t
  ⟨w, hw.ofTypeDeclarations fun _ he => List.mem_map_of_mem (f := Entry.interpret ι) (hι _ he).1⟩

/-- Its counterpart in ADE is for the judgments in a context.

ADE: [`fundamental`][ADE], in `Definition/LogicalRelation/Fundamental.agda`. -/
theorem soundnessIn : SoundnessIn := by
  suffices H : Derivations.Conclusion
      (wfConstantDefinition := fun sig d _ => ∀ {ι sigM}, sigM.Distinct → sigM.LiftsInOrder →
        sigM.ValidEntries ι sig → ValidConstantDefinition sigM ι d)
      (wfCtx := fun sig {k Γ} ctx _ => ∀ {ι sigM}, sigM.Distinct → sigM.LiftsInOrder →
        sigM.ValidEntries ι sig → ValidCtx sigM ι ctx)
      (wfType := fun sig {k Γ} ctx A _ => ∀ {ι sigM}, sigM.Distinct → sigM.LiftsInOrder →
        sigM.ValidEntries ι sig → ValidType sigM ι ctx A)
      (eqType := fun sig {k Γ} ctx A B _ => ∀ {ι sigM}, sigM.Distinct → sigM.LiftsInOrder →
        sigM.ValidEntries ι sig → ValidEqType sigM ι ctx A B)
      (hasType := fun sig {k Γ} ctx t A _ => ∀ {ι sigM}, sigM.Distinct → sigM.LiftsInOrder →
        sigM.ValidEntries ι sig → ValidTerm sigM ι ctx t A)
      (eqTerm := fun sig {k Γ} ctx t u A _ => ∀ {ι sigM}, sigM.Distinct → sigM.LiftsInOrder →
        sigM.ValidEntries ι sig → ValidEqTerm sigM ι ctx t u A)
      (hasArgs := fun sig {k Γ ps} ctx ts Θ _ => ∀ {ι sigM}, sigM.Distinct → sigM.LiftsInOrder →
        sigM.ValidEntries ι sig → ValidArgs sigM ι ctx ts Θ)
      (eqArgs := fun sig {k Γ ps} ctx ts us Θ _ => ∀ {ι sigM}, sigM.Distinct → sigM.LiftsInOrder →
        sigM.ValidEntries ι sig → ValidEqArgs sigM ι ctx ts us Θ)
      (hasInstanceArgs := fun sig {k Γ Δ} ctx as params _ => ∀ {ι sigM}, sigM.Distinct →
        sigM.LiftsInOrder → sigM.ValidEntries ι sig → ValidInstanceArgs sigM ι ctx as params)
      (eqInstanceArgs := fun sig {k Γ Δ} ctx as₁ as₂ params _ => ∀ {ι sigM}, sigM.Distinct →
        sigM.LiftsInOrder → sigM.ValidEntries ι sig → ValidEqInstanceArgs sigM ι ctx as₁ as₂ params)
      (wfTelescope := fun sig {k Γ ps} ctx Θ κ _ => ∀ {ι sigM}, sigM.Distinct → sigM.LiftsInOrder →
        sigM.ValidEntries ι sig → ValidTelescope sigM ι ctx Θ κ)
      (wfTelescopeSorts := fun sig {k Γ ps} ctx Θ κs _ _ => ∀ {ι sigM}, sigM.Distinct →
        sigM.LiftsInOrder → sigM.ValidEntries ι sig → ∀ η : Fin k → Nat,
          ValidEqTelescopeSortsΓ sigM ι (ctx.substLevels fun i => Level.ofNat (η i))
            (Θ.substLevels fun i => Level.ofNat (η i)) (Θ.substLevels fun i => Level.ofNat (η i))
            (κs.map (Universe.substLevels fun i => Level.ofNat (η i))))
      (eqTelescope := fun sig {k Γ ps} ctx Θ₁ Θ₂ κ _ => ∀ {ι sigM}, sigM.Distinct →
        sigM.LiftsInOrder → sigM.ValidEntries ι sig → ValidEqTelescope sigM ι ctx Θ₁ Θ₂ κ) from
    ⟨fun hdis hord hι h => H.wfConstantDefinition h hdis hord hι,
      fun hdis hord hι h => H.wfCtx h hdis hord hι, fun hdis hord hι h => H.wfType h hdis hord hι,
      fun hdis hord hι h => H.eqType h hdis hord hι, fun hdis hord hι h => H.hasType h hdis hord hι,
      fun hdis hord hι h => H.eqTerm h hdis hord hι, fun hdis hord hι h => H.hasArgs h hdis hord hι,
      fun hdis hord hι h => H.eqArgs h hdis hord hι,
      fun hdis hord hι h => H.hasInstanceArgs h hdis hord hι,
      fun hdis hord hι h => H.eqInstanceArgs h hdis hord hι,
      fun hdis hord hι h => H.wfTelescope h hdis hord hι,
      fun hdis hord hι h => H.eqTelescope h hdis hord hι⟩
  apply Derivations.induction
  case wfConstantDefinition_intro =>
    exact fun hA ht hA_ih ht_ih => fun hdis hord hι =>
      ValidConstantDefinition.intro fun inst => ht_ih inst hdis hord hι
  case wfCtx_empty =>
    intro sig k h h_ih ι sigM hdis hord hι
    exact fun _ => by
      show ValidCtx₀ sigM ι .empty
      rw [ValidCtx₀]
      exact hdis
  case wfCtx_var =>
    exact fun h h_ih => fun hdis hord hι => fun η =>
      (validCtx₀_var _ _).2 (h_ih hdis hord hι η)
  case wfCtx_secondOrder =>
    refine fun h h_ih => fun hdis hord hι => ?_
    exact fun η => by
      have hA := h_ih hdis hord hι η
      simp only [Context.atLevels, Context.substLevels_append] at hA
      exact (validCtx₀_secondOrder _ _ _ _).2 hA
  case wfType_univType =>
    exact fun h h_ih => fun hdis hord hι => fun η =>
      ValidEqTermΓ.univType (h_ih hdis hord hι η)
  case wfType_propType =>
    exact fun h h_ih => fun hdis hord hι => fun η =>
      ValidEqTermΓ.propType (h_ih hdis hord hι η)
  case eqType_refl => exact fun h h_ih => fun hdis hord hι => h_ih hdis hord hι
  case eqType_symm => exact fun h h_ih => fun hdis hord hι => fun η => (h_ih hdis hord hι η).symm
  case eqType_trans =>
    exact fun h₁ h₂ h₁_ih h₂_ih => fun hdis hord hι => fun η =>
      (h₁_ih hdis hord hι η).trans (h₂_ih hdis hord hι η)
  case eqType_univType =>
    exact fun h h_ih => fun hdis hord hι => fun η =>
      ValidEqTermΓ.univType (h_ih hdis hord hι η)
  case eqType_propType =>
    exact fun h h_ih => fun hdis hord hι => fun η =>
      ValidEqTermΓ.propType (h_ih hdis hord hι η)
  case hasType_var =>
    exact fun hctx hx hctx_ih => fun hdis hord hι => fun η =>
      ValidTermΓ.var (hctx_ih hdis hord hι η) (hx.substLevels _)
  case hasType_secondOrder =>
    refine fun hX hts hts_ih => fun hdis hord hι => ?_
    exact fun η => by
      have hts' := hts_ih hdis hord hι η
      simp only [Term.atLevels, Term.substLevels_instantiate]
      exact ValidEqTermΓ.secondOrder hts'.1 (hX.substLevels _) hts'
  case hasType_const =>
    intro sig k Γ ctx f j k' g m p A κ qs ls ps hctx h hqp hl hctx_ih ι sigM hdis hord hι
    exact fun η => by
      have hl' := Level.length_atLevels (ls := ls) η hl
      have hc := ValidTermΓ.const (hctx_ih hdis hord hι η) hι h hqp hl'
      rw [List.getFin_map] at hc
      simp only [Term.atLevels, Signature.instanceType_substLevels]
      exact hc
  case hasType_univ =>
    refine fun hctx hctx_ih => fun hdis hord hι => ?_
    exact fun η =>
      ValidEqTermΓ.sort (q := .type) (hctx_ih hdis hord hι η) (Level.equivalence.refl _)
  case hasType_prop =>
    refine fun hctx hctx_ih => fun hdis hord hι => ?_
    exact fun η =>
      ValidEqTermΓ.sort (q := .prop) (hctx_ih hdis hord hι η) (Level.equivalence.refl _)
  case hasType_inst =>
    intro sig k Γ ctx decl D qs ls ps as h hI hadm has has_ih ι sigM hdis hord hι
    have hqp := hI.toAsMany
    have hl := hI.levels
    exact fun η => by
      have hl' := Level.length_atLevels (ls := ls) η hl
      have has' := (has_ih hdis hord hι).atLevels hl η
      have hc := ValidEqTermΓ.inst hι h hqp hl' hl' hadm has'
        fun _ => Level.equivalence.refl _
      rw [List.getFin_map] at hc
      simp only [Term.atLevels, Term.substLevels, TypeDeclaration.AsMany.sort,
        TypeDeclaration.sortAt, Universe.substLevels_substLevels]
      exact hc
  case hasType_equality =>
    refine fun hA ht hu hA_ih ht_ih hu_ih => fun hdis hord hι => ?_
    exact fun η =>
      ValidEqTermΓ.equality (hA_ih hdis hord hι η) (ht_ih hdis hord hι η)
        (hu_ih hdis hord hι η) (Level.equivalence.refl _)
  case hasType_reflProof =>
    refine fun hA ht hA_ih ht_ih => fun hdis hord hι => ?_
    exact fun η =>
      ValidTermΓ.reflProof (hA_ih hdis hord hι η) (ht_ih hdis hord hι η)
  case hasType_transp =>
    intro sig k Γ ctx s l κ A t₁ t₂ t u C hA ht₁ ht₂ hC ht hu hA_ih ht₁_ih ht₂_ih hC_ih ht_ih hu_ih
      ι sigM hdis hord hι
    exact fun η => by
      have hu' := hu_ih hdis hord hι η
      simp only [Term.atLevels] at hu' ⊢
      rw [Term.substLevels_subst₀_single] at hu'
      rw [Term.substLevels_subst₀_single]
      exact ValidEqTermΓ.transp (hA_ih hdis hord hι η) (ht₁_ih hdis hord hι η)
        (ht₂_ih hdis hord hι η) (hC_ih hdis hord hι η) (ht_ih hdis hord hι η) hu'
  case hasType_propExt =>
    refine fun hA hB ht hu hA_ih hB_ih ht_ih hu_ih => fun hdis hord hι => ?_
    exact fun η => by
      have ht' := ht_ih hdis hord hι η
      have hu' := hu_ih hdis hord hι η
      simp only [Term.atLevels, Term.substLevels_rename] at ht' hu'
      exact ValidTermΓ.propExt (hA_ih hdis hord hι η) (hB_ih hdis hord hι η) ht' hu'
  case hasType_coind =>
    intro sig k Γ ctx decl D T qs ls ps as l' t₁ t₂ t As gs h' A κs κΘs h hI hadm hpre has hh
      hA hAl hAt ht₁ ht₂ ht hΘt hgl hgs hgsB hBt hBt₂ hgt hgtB hgr hgrB has_ih hAt_ih ht₁_ih
      ht₂_ih ht_ih hΘt_ih hBt_ih hBt₂_ih hgt_ih hgtB_ih hgr_ih hgrB_ih ι sigM hdis hord hι
    have hqp := hI.toAsMany
    have hl := hI.levels
    exact fun η => by
      let L : Fin k → Level 0 := fun i => .ofNat (η i)
      have hl' := Level.length_atLevels (ls := ls) η hl
      have has' := (has_ih hdis hord hι).atLevels hl η
      have hsort := congrArg Universe.level
        (Universe.substLevels_substLevels_getFin L (decl.sort hqp.inst) ls hl)
      -- The arguments over the parameters that vary and the context extended by these parameters,
      -- at the levels `L`.
      have hB := InstanceArgs.boundVarying_substLevels L decl.varying as
      have hV := Context.substLevels_append_varyingTelescope L ctx ⟨hqp, hl⟩ as
      -- The telescopes, the results and the observations of a destructor at the levels `L`.
      have eΘ := fun {ps₁ : List Parameter} {Ξ : Scope} {Θ : Telescope decl.levels Ξ ps₁}
          {B : Term decl.levels (Ξ.extend ps₁.length)} {ψ : ResultOwnership Grade ps₁.length}
          {T' : CodataType decl.sorts decl.grades decl.levels decl.scope} {d : Name}
          {p q ς : Grade} (hd : (T'.body hqp.inst).Pos d p q ς Ξ Θ B ψ) x =>
        hd.coindTelescope_substLevels_getFin ls hl T'.name qs ps (as.boundVarying decl.varying) x L
      have eB := fun {ps₁ : List Parameter} {Ξ : Scope} {Θ : Telescope decl.levels Ξ ps₁}
          {B : Term decl.levels (Ξ.extend ps₁.length)} {ψ : ResultOwnership Grade ps₁.length}
          {T' : CodataType decl.sorts decl.grades decl.levels decl.scope} {d : Name}
          {p q ς : Grade} (hd : (T'.body hqp.inst).Pos d p q ς Ξ Θ B ψ) x =>
        hd.coindResult_substLevels_getFin ls hl T'.name qs ps (as.boundVarying decl.varying) x L
      have eo : ∀ (D' d : Name) (ps₁ : List Parameter)
          (x : Var ((Γ.extend decl.varyingParams.length).extend 2) .var),
          ((Term.var₀ x : Term k ((Γ.extend decl.varyingParams.length).extend 2)).observation D'
            qs ls ps ((as.boundVarying decl.varying).rename (Ren.weakenN 2)) d ps₁).substLevels L =
          (Term.var₀ x : Term 0 ((Γ.extend decl.varyingParams.length).extend 2)).observation D' qs
            (ls.map (Level.subst L)) ps
            (((as.boundVarying decl.varying).substLevels L).rename (Ren.weakenN 2)) d ps₁ :=
        fun D' d ps₁ x => by
          rw [Term.observation_substLevels, InstanceArgs.substLevels_rename]
          rfl
      have ectx : ∀ (T' : CodataType decl.sorts decl.grades decl.levels decl.scope),
          (((ctx.append (decl.varyingTelescope hqp.inst (ls.getFin hl) as)).var
            (.inst T'.name qs ls ps (as.boundVarying decl.varying))).var
            ((Term.inst T'.name qs ls ps (as.boundVarying decl.varying)).rename
              Ren.weaken)).substLevels L =
          (((ctx.append (decl.varyingTelescope hqp.inst (ls.getFin hl) as)).substLevels L).var
            (.inst T'.name qs (ls.map (Level.subst L)) ps
              ((as.boundVarying decl.varying).substLevels L))).var
            ((Term.inst T'.name qs (ls.map (Level.subst L)) ps
              ((as.boundVarying decl.varying).substLevels L)).rename Ren.weaken) := fun T' => by
        simp only [Context.substLevels, Term.substLevels_rename]
        rfl
      have ectx3 : ∀ (T' : CodataType decl.sorts decl.grades decl.levels decl.scope)
          (A₀ : Term k ((Γ.extend decl.varyingParams.length).extend 2)),
          ((((ctx.append (decl.varyingTelescope hqp.inst (ls.getFin hl) as)).var
            (.inst T'.name qs ls ps (as.boundVarying decl.varying))).var
            ((Term.inst T'.name qs ls ps (as.boundVarying decl.varying)).rename
              Ren.weaken)).var A₀).substLevels L =
          ((((ctx.append (decl.varyingTelescope hqp.inst (ls.getFin hl) as)).substLevels L).var
            (.inst T'.name qs (ls.map (Level.subst L)) ps
              ((as.boundVarying decl.varying).substLevels L))).var
            ((Term.inst T'.name qs (ls.map (Level.subst L)) ps
              ((as.boundVarying decl.varying).substLevels L)).rename Ren.weaken)).var
            (A₀.substLevels L) := fun T' A₀ =>
        congrArg (fun c => Context.var c (A₀.substLevels L)) (ectx T')
      have cast : ∀ {Ψ : Scope} {c c' : Context 0 Ψ} {t t' B B' : Term 0 Ψ},
          ValidTermΓ sigM ι c t B → c = c' → t = t' → B = B' → ValidTermΓ sigM ι c' t' B' :=
        fun h e₀ e₁ e₂ => e₀ ▸ e₁ ▸ e₂ ▸ h
      simp only [Term.atLevels]
      rw [Term.substLevels, show hI.sort.level.subst L = _ from hsort]
      refine ValidTermΓ.coind (l' := l'.atLevels η) (κs := fun i => (κs i).atLevels η)
        (κΘs := fun i => (κΘs i).map (Universe.substLevels L)) hι h hqp hl' hadm ?_ has'
        hh (Terms.get_substLevels_of L hA) ((Terms.length_substLevels L As).trans hAl) ?_
        (ht₁_ih hdis hord hι η) (ht₂_ih hdis hord hι η) ?_ ?_
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      all_goals try rw [← hB]
      all_goals try erw [← hV]
      · rintro ⟨i, j, T', d, p, q, ς, ps₁, Ξ, Θ, B, ψ, hd, hi, hne⟩
        exact hpre ⟨i, j, T', d, p, q, ς, ps₁, Ξ, Θ, B, ψ, hd, hi, fun e =>
          hne ((eΘ hd _).symm.trans ((congrArg _ e).trans (eΘ hd _)))⟩
      · intro j T' A' hj hA'
        obtain ⟨A₀, hA₀, rfl⟩ := Terms.get_substLevels L hA'
        have ih := hAt_ih j T' A₀ hj hA₀ hdis hord hι η
        simp only [Context.atLevels, Term.atLevels, Context.substLevels,
          Term.substLevels_rename] at ih
        exact ih
      · have ih := ht_ih hdis hord hι η
        simp only [Term.atLevels] at ih
        rw [Term.relationAt_substLevels, ← InstanceArgs.varying_substLevels] at ih
        exact ih
      · intro i j T' d p q ς ps₁ Ξ Θ B ψ hi hd hne
        have ih := hΘt_ih i j T' d p q ς ps₁ Ξ Θ B ψ hi hd
          (fun e => hne ((eΘ hd _).symm.trans ((congrArg _ e).trans (eΘ hd _)))) hdis hord hι η
        exact (ectx T') ▸ (eΘ hd _) ▸ ih
      · intro i j T' d p q ς ps₁ Ξ Θ B ψ A' cb' hi hA' hd hcb' he
        obtain ⟨A₀, hA₀, rfl⟩ := Terms.get_substLevels L hA'
        obtain ⟨cb, hcb, rfl⟩ := hd.coindBranch_of_substLevels ls hl T'.name qs ps
          (as.boundVarying decl.varying) L (ectx3 T' A₀) hcb'
        obtain ⟨g, hg⟩ := hgs i j T' d p q ς ps₁ Ξ Θ B ψ A₀ cb hi hA₀ hd hcb
          ((hd.coindResult_rename_substLevels_iff ls hl T'.name qs ps (as.boundVarying decl.varying)
            L cb).1 he)
        exact ⟨_, DestructorBranches.get_substLevels_of L hg⟩
      · intro i j T' d p q ς ps₁ Ξ Θ B ψ A' cb' hi hA' hd hcb' hne
        obtain ⟨A₀, hA₀, rfl⟩ := Terms.get_substLevels L hA'
        obtain ⟨cb, hcb, rfl⟩ := hd.coindBranch_of_substLevels ls hl T'.name qs ps
          (as.boundVarying decl.varying) L (ectx3 T' A₀) hcb'
        obtain ⟨g, hg⟩ := hgsB i j T' d p q ς ps₁ Ξ Θ B ψ A₀ cb hi hA₀ hd hcb fun e =>
          hne ((hd.coindResult_rename_substLevels_iff ls hl T'.name qs ps
            (as.boundVarying decl.varying) L cb).2 e)
        exact ⟨_, DestructorBranches.get_substLevels_of L hg⟩
      · intro i j T' d p q ς ps₁ Ξ Θ B ψ A' cb' hi hA' hd hcb' hn
        obtain ⟨A₀, hA₀, rfl⟩ := Terms.get_substLevels L hA'
        obtain ⟨cb, hcb, rfl⟩ := hd.coindBranch_of_substLevels ls hl T'.name qs ps
          (as.boundVarying decl.varying) L (ectx3 T' A₀) hcb'
        have ih := hBt_ih i j T' d p q ς ps₁ Ξ Θ B ψ A₀ cb hi hA₀ hd hcb hn hdis hord hι η
        exact cast ih rfl
          ((Term.substLevels_rename _ _ _).trans (congrArg (Term.rename _) (eB hd _)))
          rfl
      · intro i j T' d p q ς ps₁ Ξ Θ B ψ A' cb' hi hA' hd hcb' hn hne
        obtain ⟨A₀, hA₀, rfl⟩ := Terms.get_substLevels L hA'
        obtain ⟨cb, hcb, rfl⟩ := hd.coindBranch_of_substLevels ls hl T'.name qs ps
          (as.boundVarying decl.varying) L (ectx3 T' A₀) hcb'
        have ih := hBt₂_ih i j T' d p q ς ps₁ Ξ Θ B ψ A₀ cb hi hA₀ hd hcb hn (fun e =>
          hne ((hd.coindResult_rename_substLevels_iff ls hl T'.name qs ps
            (as.boundVarying decl.varying) L cb).2 e)) hdis hord hι η
        exact cast ih rfl
          ((Term.substLevels_rename _ _ _).trans (congrArg (Term.rename _) (eB hd _)))
          rfl
      · intro i j T' d p q ς ps₁ Ξ Θ B ψ A' cb' g hi hA' hd hcb' hn heq hg
        obtain ⟨A₀, hA₀, rfl⟩ := Terms.get_substLevels L hA'
        obtain ⟨cb, hcb, rfl⟩ := hd.coindBranch_of_substLevels ls hl T'.name qs ps
          (as.boundVarying decl.varying) L (ectx3 T' A₀) hcb'
        obtain ⟨g₀, hg₀, rfl⟩ := DestructorBranches.get_substLevels L hg
        have ih := hgt_ih i j T' d p q ς ps₁ Ξ Θ B ψ A₀ cb g₀ hi hA₀ hd hcb hn
          ((hd.coindResult_rename_substLevels_iff ls hl T'.name qs ps (as.boundVarying decl.varying)
            L cb).1 heq) hg₀ hdis hord hι η
        exact cast ih rfl (Term.substLevels_rename _ _ _)
          ((cb.obsEq_substLevels L _ _ _ _).trans (congr (congr (congrArg
            (CoindBranch.obsEq _ _) (eB hd _)) (eo _ _ _ _)) (eo _ _ _ _)))
      · intro i j T' d p q ς ps₁ Ξ Θ B ψ A' cb' g hi hA' hd hcb' hn hne hg
        obtain ⟨A₀, hA₀, rfl⟩ := Terms.get_substLevels L hA'
        obtain ⟨cb, hcb, rfl⟩ := hd.coindBranch_of_substLevels ls hl T'.name qs ps
          (as.boundVarying decl.varying) L (ectx3 T' A₀) hcb'
        obtain ⟨g₀, hg₀, rfl⟩ := DestructorBranches.get_substLevels L hg
        have ih := hgtB_ih i j T' d p q ς ps₁ Ξ Θ B ψ A₀ cb g₀ hi hA₀ hd hcb hn (fun e =>
          hne ((hd.coindResult_rename_substLevels_iff ls hl T'.name qs ps
            (as.boundVarying decl.varying) L cb).2 e)) hg₀ hdis hord hι η
        exact cast ih (congrArg (Context.var _) ((cb.resultEq_substLevels L _ _ _).trans
            (congr (congrArg (CoindBranch.resultEq _ _) (eB hd _)) (eB hd _))))
          (Term.substLevels_rename _ _ _)
          ((cb.castEq_substLevels L _ _ _ _ _).trans (congr (congr (congr (congrArg
            (CoindBranch.castEq _ _) (eB hd _)) (eB hd _)) (eo _ _ _ _)) (eo _ _ _ _)))
      · intro i j T' d p q ς ps₁ Ξ Θ B ψ A' D' j' A'' cb' qsR lsR psR asR g hi hA' hd hcb' hn hj'
          hA'' hR he hg
        obtain ⟨A₀, hA₀, rfl⟩ := Terms.get_substLevels L hA'
        obtain ⟨A₀', hA₀', rfl⟩ := Terms.get_substLevels L hA''
        obtain ⟨cb, hcb, rfl⟩ := hd.coindBranch_of_substLevels ls hl T'.name qs ps
          (as.boundVarying decl.varying) L (ectx3 T' A₀) hcb'
        obtain ⟨g₀, hg₀, rfl⟩ := DestructorBranches.get_substLevels L hg
        obtain ⟨lsR₀, asR₀, hR₀, rfl, rfl⟩ := Term.eq_inst_of_substLevels ((eB hd .zero).trans hR)
        have ih := hgr_ih i j T' d p q ς ps₁ Ξ Θ B ψ A₀ D' j' A₀' cb qsR lsR₀ psR asR₀ g₀ hi hA₀ hd
          hcb hn hj' hA₀' hR₀ ((hd.coindResult_rename_substLevels_iff ls hl T'.name qs ps
            (as.boundVarying decl.varying) L cb).1 he) hg₀ hdis hord hι η
        exact cast ih rfl (Term.substLevels_rename _ _ _) (by
          simp only [Term.atLevels]
          erw [CoindBranch.relAt_substLevels, InstanceArgs.varying_substLevels, eo, eo]
          rfl)
      · intro i j T' d p q ς ps₁ Ξ Θ B ψ A' D' j' A'' cb' qsR lsR psR asR g hi hA' hd hcb' hn hj'
          hA'' hR hne hg
        obtain ⟨A₀, hA₀, rfl⟩ := Terms.get_substLevels L hA'
        obtain ⟨A₀', hA₀', rfl⟩ := Terms.get_substLevels L hA''
        obtain ⟨cb, hcb, rfl⟩ := hd.coindBranch_of_substLevels ls hl T'.name qs ps
          (as.boundVarying decl.varying) L (ectx3 T' A₀) hcb'
        obtain ⟨g₀, hg₀, rfl⟩ := DestructorBranches.get_substLevels L hg
        obtain ⟨lsR₀, asR₀, hR₀, rfl, rfl⟩ := Term.eq_inst_of_substLevels ((eB hd .zero).trans hR)
        have ih := hgrB_ih i j T' d p q ς ps₁ Ξ Θ B ψ A₀ D' j' A₀' cb qsR lsR₀ psR asR₀ g₀ hi hA₀
          hd hcb hn hj' hA₀' hR₀ (fun e => hne ((hd.coindResult_rename_substLevels_iff ls hl
            T'.name qs ps (as.boundVarying decl.varying) L cb).2 e)) hg₀ hdis hord hι η
        exact cast ih (by
            simp only [Context.atLevels]
            erw [show ∀ (c : Context k _) (X : Term k _),
                (c.var X).substLevels L = (c.substLevels L).var (X.substLevels L) from
                  fun _ _ => rfl, CoindBranch.resultEq_substLevels,
              Universe.substLevels_substLevels_getFin, eB hd, eB hd]
            rfl)
          (Term.substLevels_rename _ _ _) (by
            simp only [Term.atLevels]
            erw [CoindBranch.castRel_substLevels, Universe.substLevels_substLevels_getFin,
              InstanceArgs.varying_substLevels, eB hd, eB hd, eo, eo]
            rfl)
  case hasType_ctor =>
    intro sig k Γ ctx decl D T con qs ls ps as h hc hI hadm has ts hts has_ih hts_ih ι sigM
      hdis hord hι
    have hqp := hI.toAsMany
    have hl := hI.levels
    exact fun η => by
      have hl' := Level.length_atLevels (ls := ls) η hl
      have has' := (has_ih hdis hord hι).atLevels hl η
      have hts' := hts_ih hdis hord hι η
      simp only [Telescope.atLevels, Constructor.fieldsAt_substLevels] at hts'
      have hc' := ValidEqTermΓ.ctor hι h hc hqp hl' hl' hadm has'
        (fun _ => Level.equivalence.refl _) (by rw [List.getFin_map]; exact hts')
      simp only [Term.atLevels, Term.substLevels, ← Args.terms_substLevels]
      exact hc'
  case hasType_recursor =>
    intro sig k Γ ctx decl D T qs ls ps as r ς χ t Cs us κ h' C h hI hadm has ht hh hC hCl hCs
      hCt hul hus Rs hRs hut hκ has_ih ht_ih hCt_ih hut_ih ι sigM hdis hord hι
    have hqp := hI.toAsMany
    have hl := hI.levels
    exact fun η => by
      let L : Fin k → Level 0 := fun i => .ofNat (η i)
      have hl' := Level.length_atLevels (ls := ls) η hl
      have has' := (has_ih hdis hord hι).atLevels hl η
      have ht' := ht_ih hdis hord hι η
      rw [Term.atLevels_inst] at ht'
      simp only [Term.atLevels]
      rw [Term.motiveAt_substLevels, ← InstanceArgs.varying_substLevels]
      simp only [Term.substLevels]
      exact ValidEqTermΓ.recursor hι hord h hqp hl' hl' (Level.ListEquiv.refl _) hadm has'
        ht' hh
        (Motives.get_substLevels_of _ hC)
        (ValidRecursorPremises.atLevels η hCs
          (fun j T' C' hj hC' => hCt_ih j T' C' hj hC' hdis hord hι η) hus)
        (fun j T' hj => let ⟨_, hC'⟩ := hCs j T' hj; ⟨_, Motives.get_substLevels_of _ hC'⟩)
        (fun i j T' con hi =>
          let ⟨_, hu⟩ := hus i j T' con hi; ⟨_, Branches.get_substLevels_of _ hu⟩)
        (Constructor.ResultTypes.forall_substLevels_ofTypeDeclarations
          (fun _ he => (hι _ he).1) _ hRs)
        (Constructor.ResultTypes.forall_substLevels_ofTypeDeclarations
          (fun _ he => (hι _ he).1) _ hRs)
        (fun i j T' con C' u₁ u₂ hi hC' hu₁ hu₂ => by
          obtain ⟨C₀, hC₀, rfl⟩ := Motives.get_substLevels _ hC'
          obtain ⟨u₀, hu₀, rfl⟩ := Branches.get_substLevels _ hu₁
          obtain ⟨u₀', hu₀', rfl⟩ := Branches.get_substLevels _ hu₂
          cases Branches.get_inj hu₀ hu₀'
          have hb := hut_ih i j T' con C₀ u₀ hi hC₀ hu₀ hdis hord hι η
          simp only [Context.atLevels, Term.atLevels] at hb
          rw [Context.substLevels_append, Context.substLevels_append,
            Context.substLevels_append_varyingTelescope (hI := ⟨hqp, hl⟩),
            Constructor.fieldsAt_substLevels,
            Term.substLevels_rename, Term.atCtor_substLevels L C₀,
            InstanceArgs.boundVarying_substLevels, ← Level.getFin_map_subst L ls hl] at hb
          exact hb)
        hκ
  case hasType_obs =>
    intro sig k Γ ctx decl D T qs ls ps as t d p q ς ps' Ξ Θ B ψ bs h hI hadm hd has ht hbs
      has_ih ht_ih hbs_ih ι sigM hdis hord hι
    have hqp := hI.toAsMany
    have hl := hI.levels
    exact fun η => by
      have hl' := Level.length_atLevels (ls := ls) η hl
      have has' := (has_ih hdis hord hι).atLevels hl η
      have ht' := ht_ih hdis hord hι η
      rw [Term.atLevels_inst] at ht'
      have hbs' := hbs_ih hdis hord hι η
      have hcl := fun {a} (x : Var Ξ a) =>
        hd.obsSubstOf_substLevels (fun i => (.ofNat (η i) : Level 0)) D qs ls ps as t x
      simp only [Telescope.atLevels, Telescope.substLevels_subst_of hcl,
        Telescope.substLevels_substLevels] at hbs'
      have hc := ValidEqTermΓ.obs hι h hqp hl' hl' hadm hd has'
        (fun _ => Level.equivalence.refl _) ht' (by rw [List.getFin_map]; exact hbs')
      rw [List.getFin_map] at hc
      simp only [Term.atLevels, Term.substLevels_instantiate,
        Term.substLevels_subst_of (Subst.liftN_substLevels_of _ hcl), Term.substLevels_substLevels,
        Term.substLevels, ← Args.terms_substLevels]
      exact hc
  case hasType_corec =>
    intro sig k Γ ctx decl D T qs ls ps as r Ss gs h' ps' S ss h hI hadm hpre hlev has hh hS
      hss hSl hSs hSt hgl hgs hgt has_ih hss_ih hSt_ih hgt_ih ι sigM hdis hord hι
    have hqp := hI.toAsMany
    have hl := hI.levels
    exact fun η => by
      have hl' := Level.length_atLevels (ls := ls) η hl
      have has' := (has_ih hdis hord hι).atLevels hl η
      have hss' := hss_ih hdis hord hι η
      simp only [Telescope.atLevels] at hss'
      rw [Telescope.substLevels_subst₀_toSubst₀, ← InstanceArgs.varying_substLevels] at hss'
      simp only [Term.atLevels, Term.substLevels, ← Args.terms_substLevels]
      have hsig := presuppositions.hasInstanceArgs has
      exact ValidTermΓ.corec hι h hqp hl' hadm hpre (h.hasNested_type hsig hqp hadm)
        (h.resumedIn hsig hι hqp hadm r hl') has' hh
        (States.get_substLevels_of _ hS) hss'
        (fun j T' hj =>
          have ⟨ps'', S', hS'⟩ := hSs j T' hj
          ⟨ps'', _, States.get_substLevels_of _ hS'⟩)
        (CorecBranchesValid.atLevels hqp hl hgs
          (fun i j T' d ps'' S' p q ς ps₁ Ξ Θ B ψ g hi hSj hpos hg =>
            hgt_ih i j T' d ps'' S' p q ς ps₁ Ξ Θ B ψ g hi hSj hpos hg hdis hord hι) η)
  case hasType_conv =>
    exact fun ht h ht_ih h_ih => fun hdis hord hι => fun η =>
      (ht_ih hdis hord hι η).conv (h_ih hdis hord hι η)
  case eqTerm_refl => exact fun h h_ih => fun hdis hord hι => h_ih hdis hord hι
  case eqTerm_symm => exact fun h h_ih => fun hdis hord hι => fun η => (h_ih hdis hord hι η).symm
  case eqTerm_trans =>
    exact fun h₁ h₂ h₁_ih h₂_ih => fun hdis hord hι => fun η =>
      (h₁_ih hdis hord hι η).trans (h₂_ih hdis hord hι η)
  case eqTerm_conv =>
    exact fun h hA h_ih hA_ih => fun hdis hord hι => fun η =>
      (h_ih hdis hord hι η).conv (hA_ih hdis hord hι η)
  case eqTerm_irr =>
    refine fun ht hu hA ht_ih hu_ih hA_ih => fun hdis hord hι => ?_
    exact fun η =>
      ValidEqTermΓ.irr (ht_ih hdis hord hι η) (hu_ih hdis hord hι η) (hA_ih hdis hord hι η)
  case eqTerm_secondOrder =>
    refine fun hX hts hts_ih => fun hdis hord hι => ?_
    exact fun η => by
      have hts' := hts_ih hdis hord hι η
      simp only [Term.atLevels, Term.substLevels_instantiate]
      exact ValidEqTermΓ.secondOrder hts'.1 (hX.substLevels _) hts'
  case eqTerm_delta =>
    intro sig k Γ ctx d qs ls ps hctx h hqp hl hctx_ih ι sigM hdis hord hι
    exact fun η => by
      have hl' := Level.length_atLevels (ls := ls) η hl
      have hc := ValidEqTermΓ.delta (hctx_ih hdis hord hι η) hι h hqp hl'
      rw [List.getFin_map] at hc
      simp only [Term.atLevels, Signature.instanceType_substLevels]
      exact hc
  case eqTerm_const =>
    intro sig k Γ ctx f j k' g m p A κ qs ls₁ ls₂ ps hctx h hqp hl₁ hl₂ hls hctx_ih ι sigM hdis hord
      hι
    exact fun η => by
      have hl₁' := Level.length_atLevels (ls := ls₁) η hl₁
      have hl₂' := Level.length_atLevels (ls := ls₂) η hl₂
      have hc := ValidEqTermΓ.const (hctx_ih hdis hord hι η) hι h hqp hl₁' hl₂' (by
          rw [List.getFin_map, List.getFin_map]
          exact fun i => Level.subst_equal _ (hls i))
      rw [List.getFin_map] at hc
      simp only [Term.atLevels, Signature.instanceType_substLevels]
      exact hc
  case eqTerm_univ =>
    exact fun hctx hl hctx_ih => fun hdis hord hι => fun η =>
      ValidEqTermΓ.sort (hctx_ih hdis hord hι η) (Level.subst_equal _ hl)
  case eqTerm_prop =>
    exact fun hctx hl hctx_ih => fun hdis hord hι => fun η =>
      ValidEqTermΓ.sort (hctx_ih hdis hord hι η) (Level.subst_equal _ hl)
  case eqTerm_inst =>
    intro sig k Γ ctx decl D qs ls₁ ls₂ ps as₁ as₂ h hI₁ hI₂ hadm has hls has_ih ι sigM hdis
      hord hι
    have hqp := hI₁.toAsMany
    have hl₁ := hI₁.levels
    have hl₂ := hI₂.levels
    exact fun η => by
      have hl₁' := Level.length_atLevels (ls := ls₁) η hl₁
      have hl₂' := Level.length_atLevels (ls := ls₂) η hl₂
      have has' := (has_ih hdis hord hι).atLevels hl₁ η
      have hc := ValidEqTermΓ.inst hι h hqp hl₁' hl₂' hadm has' (by
          rw [List.getFin_map, List.getFin_map]
          exact fun i => Level.subst_equal _ (hls i))
      rw [List.getFin_map] at hc
      simp only [Term.atLevels, Term.substLevels, TypeDeclaration.AsMany.sort,
        TypeDeclaration.sortAt, Universe.substLevels_substLevels]
      exact hc
  case eqTerm_equality =>
    refine fun hA ht hu hl hA_ih ht_ih hu_ih => fun hdis hord hι => ?_
    exact fun η =>
      ValidEqTermΓ.equality (hA_ih hdis hord hι η) (ht_ih hdis hord hι η)
        (hu_ih hdis hord hι η) (Level.subst_equal _ hl)
  case eqTerm_transp =>
    intro sig k Γ ctx s l κ A A' t₁ t₁' t₂ t₂' t t' u u' C C' hA ht₁ ht₂ hC ht hu hA_ih ht₁_ih
      ht₂_ih hC_ih ht_ih hu_ih ι sigM hdis hord hι
    exact fun η => by
      have hu' := hu_ih hdis hord hι η
      simp only [Term.atLevels] at hu' ⊢
      rw [Term.substLevels_subst₀_single] at hu'
      rw [Term.substLevels_subst₀_single]
      exact ValidEqTermΓ.transp (hA_ih hdis hord hι η) (ht₁_ih hdis hord hι η)
        (ht₂_ih hdis hord hι η) (hC_ih hdis hord hι η) (ht_ih hdis hord hι η) hu'
  case eqTerm_transpSame =>
    intro sig k Γ ctx s l κ A t₁ t₂ t u C hA ht₁ ht₂ hC ht hu hCC hA_ih ht₁_ih ht₂_ih hC_ih ht_ih
      hu_ih hCC_ih ι sigM hdis hord hι
    exact fun η => by
      have hu' := hu_ih hdis hord hι η
      have hCC' := hCC_ih hdis hord hι η
      simp only [Term.atLevels] at hu' hCC' ⊢
      rw [Term.substLevels_subst₀_single] at hu' hCC'
      rw [Term.substLevels_subst₀_single] at hCC' ⊢
      exact ValidEqTermΓ.transpSame hu' hCC'
  case eqTerm_ctor =>
    intro sig k Γ ctx decl D T con qs ls₁ ls₂ ps as₁ as₂ h hc hI₁ hI₂ hadm has hls ts us hts
      has_ih hts_ih ι sigM hdis hord hι
    have hqp := hI₁.toAsMany
    have hl₁ := hI₁.levels
    have hl₂ := hI₂.levels
    exact fun η => by
      have hl₁' := Level.length_atLevels (ls := ls₁) η hl₁
      have hl₂' := Level.length_atLevels (ls := ls₂) η hl₂
      have has' := (has_ih hdis hord hι).atLevels hl₁ η
      have hts' := hts_ih hdis hord hι η
      simp only [Telescope.atLevels, Constructor.fieldsAt_substLevels] at hts'
      have hc' := ValidEqTermΓ.ctor hι h hc hqp hl₁' hl₂' hadm has'
        (by
          rw [List.getFin_map, List.getFin_map]
          exact fun i => Level.subst_equal _ (hls i))
        (by rw [List.getFin_map]; exact hts')
      simp only [Term.atLevels, Term.substLevels, ← Args.terms_substLevels]
      exact hc'
  case eqTerm_recursor =>
    intro sig k Γ ctx decl D T qs ls₁ ls₂ ps as₁ as₂ r ς χ t₁ t₂ Cs₁ Cs₂ us₁ us₂ κ h' C₁ h hI₁ hI₂
      hadm has hls ht hh hC hCl₁ hCl₂ hCs₁ hCs₂ hCt hul₁ hul₂ hus₁ hus₂ hes Rs₁ Rs₂ hRs₁ hRs₂
      hut hκ has_ih ht_ih hCt_ih hut_ih ι sigM hdis hord hι
    have hqp := hI₁.toAsMany
    have hl₁ := hI₁.levels
    have hl₂ := hI₂.levels
    exact fun η => by
      let L : Fin k → Level 0 := fun i => .ofNat (η i)
      have hl₁' := Level.length_atLevels (ls := ls₁) η hl₁
      have hl₂' := Level.length_atLevels (ls := ls₂) η hl₂
      have has' := (has_ih hdis hord hι).atLevels hl₁ η
      have ht' := ht_ih hdis hord hι η
      rw [Term.atLevels_inst] at ht'
      simp only [Term.atLevels]
      rw [Term.motiveAt_substLevels, ← InstanceArgs.varying_substLevels]
      simp only [Term.substLevels]
      exact ValidEqTermΓ.recursor hι hord h hqp hl₁' hl₂'
        (Level.ListEquiv.of_getFin hl₁' hl₂' (by
          rw [List.getFin_map, List.getFin_map]
          exact fun i => Level.subst_equal _ (hls i)))
        hadm has' ht' hh
        (Motives.get_substLevels_of _ hC)
        (ValidRecursorPremises.atLevels η hCs₁ (fun j T' C' hj hC' =>
          let ⟨_, hC₂⟩ := hCs₂ j T' hj
          have hCv := hCt_ih j T' C' _ hj hC' hC₂ hdis hord hι η
          hCv.trans hCv.symm) hus₁)
        (fun j T' hj => let ⟨_, hC'⟩ := hCs₂ j T' hj; ⟨_, Motives.get_substLevels_of _ hC'⟩)
        (fun i j T' con hi =>
          let ⟨_, hu⟩ := hus₂ i j T' con hi; ⟨_, Branches.get_substLevels_of _ hu⟩)
        (Constructor.ResultTypes.forall_substLevels_ofTypeDeclarations
          (fun _ he => (hι _ he).1) _ hRs₁)
        (Constructor.ResultTypes.forall_substLevels_ofTypeDeclarations
          (fun _ he => (hι _ he).1) _ hRs₂)
        (fun i j T' con C' u₁ u₂ hi hC' hu₁ hu₂ => by
          obtain ⟨C₀, hC₀, rfl⟩ := Motives.get_substLevels _ hC'
          obtain ⟨u₀, hu₀, rfl⟩ := Branches.get_substLevels _ hu₁
          obtain ⟨u₀', hu₀', rfl⟩ := Branches.get_substLevels _ hu₂
          have hb := hut_ih i j T' con C₀ u₀ u₀' hi hC₀ hu₀ hu₀' hdis hord hι η
          simp only [Context.atLevels, Term.atLevels] at hb
          rw [Context.substLevels_append, Context.substLevels_append,
            Context.substLevels_append_varyingTelescope (hI := ⟨hqp, hl₁⟩),
            Constructor.fieldsAt_substLevels,
            Term.substLevels_rename, Term.atCtor_substLevels L C₀,
            InstanceArgs.boundVarying_substLevels, ← Level.getFin_map_subst L ls₁ hl₁] at hb
          exact hb)
        hκ
  case eqTerm_obs =>
    intro sig k Γ ctx decl D T qs ls₁ ls₂ ps as₁ as₂ t₁ t₂ d p q ς ps' Ξ Θ B ψ bs₁ bs₂ h hI₁ hI₂
      hadm hd has hls ht hbs has_ih ht_ih hbs_ih ι sigM hdis hord hι
    have hqp := hI₁.toAsMany
    have hl₁ := hI₁.levels
    have hl₂ := hI₂.levels
    exact fun η => by
      have hl₁' := Level.length_atLevels (ls := ls₁) η hl₁
      have hl₂' := Level.length_atLevels (ls := ls₂) η hl₂
      have has' := (has_ih hdis hord hι).atLevels hl₁ η
      have ht' := ht_ih hdis hord hι η
      rw [Term.atLevels_inst] at ht'
      have hbs' := hbs_ih hdis hord hι η
      have hcl := fun {a} (x : Var Ξ a) =>
        hd.obsSubstOf_substLevels (fun i => (.ofNat (η i) : Level 0)) D qs ls₁ ps as₁ t₁ x
      simp only [Telescope.atLevels, Telescope.substLevels_subst_of hcl,
        Telescope.substLevels_substLevels] at hbs'
      have hc := ValidEqTermΓ.obs hι h hqp hl₁' hl₂' hadm hd has'
        (by
          rw [List.getFin_map, List.getFin_map]
          exact fun i => Level.subst_equal _ (hls i))
        ht' (by rw [List.getFin_map]; exact hbs')
      rw [List.getFin_map] at hc
      simp only [Term.atLevels, Term.substLevels_instantiate,
        Term.substLevels_subst_of (Subst.liftN_substLevels_of _ hcl), Term.substLevels_substLevels,
        Term.substLevels, ← Args.terms_substLevels]
      exact hc
  case eqTerm_corec =>
    intro sig k Γ ctx decl D T qs ls₁ ls₂ ps as₁ as₂ r Ss₁ Ss₂ gs₁ gs₂ h' ps' S₁ S₂ ss₁ ss₂ h hI₁
      hI₂ hadm hpre hlev has hls hh hS₁ hS₂ hss hSl₁ hSl₂ hSs hSk hSt hSe hgl₁ hgl₂ hgs hgt has_ih
      hss_ih hSt_ih hSe_ih hgt_ih ι sigM hdis hord hι
    have hqp := hI₁.toAsMany
    have hl₁ := hI₁.levels
    have hl₂ := hI₂.levels
    exact fun η => by
      have hl₁' := Level.length_atLevels (ls := ls₁) η hl₁
      have hl₂' := Level.length_atLevels (ls := ls₂) η hl₂
      have has' := (has_ih hdis hord hι).atLevels hl₁ η
      have hss' := hss_ih hdis hord hι η
      simp only [Telescope.atLevels] at hss'
      rw [Telescope.substLevels_subst₀_toSubst₀, ← InstanceArgs.varying_substLevels] at hss'
      simp only [Term.atLevels, Term.substLevels, ← Args.terms_substLevels]
      have hsig := presuppositions.eqInstanceArgs has
      exact ValidEqTermΓ.corec hι h hqp hl₁' hl₂' hadm hpre (h.hasNested_type hsig hqp hadm)
        (h.resumedIn hsig hι hqp hadm r hl₁') has'
        (by
          rw [List.getFin_map, List.getFin_map]
          exact fun i => Level.subst_equal _ (hls i))
        hh (States.get_substLevels_of _ hS₁) hss'
        (fun j T' hj =>
          have ⟨ps'', S₁', S₂', hS₁', hS₂'⟩ := hSs j T' hj
          ⟨ps'', _, _, States.get_substLevels_of _ hS₁', States.get_substLevels_of _ hS₂'⟩)
        (CorecBranchesEqValid.atLevels hqp hl₁ hgs
          (fun i j T' d ps'' S' p q ς ps₁ Ξ Θ B ψ g₁ g₂ hi hSj hpos hg₁ hg₂ =>
            hgt_ih i j T' d ps'' S' p q ς ps₁ Ξ Θ B ψ g₁ g₂ hi hSj hpos hg₁ hg₂ hdis hord hι) η)
  case eqTerm_iota =>
    intro sig k Γ ctx decl D T con qs ls ps as r ς χ Cs us κ i j C h hc hI hadm u has ts hts
      hi hC hu rs hrs hCl hCs hCt hul hus Rs hRs hut hκ has_ih hts_ih hCt_ih hut_ih ι sigM hdis hord
      hι
    have hqp := hI.toAsMany
    have hl := hI.levels
    exact fun η => by
      let L : Fin k → Level 0 := fun i => .ofNat (η i)
      have hl' := Level.length_atLevels (ls := ls) η hl
      have has' := (has_ih hdis hord hι).atLevels hl η
      have hts' := hts_ih hdis hord hι η
      simp only [Telescope.atLevels, Constructor.fieldsAt_substLevels] at hts'
      have hrs' := Constructor.ResultTerms.substLevels_recursorAt L hrs
      rw [TypeDeclaration.varyingTelescope_substLevels, ← Level.getFin_map_subst L ls hl] at hrs'
      simp only [Term.atLevels]
      rw [Term.motiveAt_substLevels, Term.substLevels_instantiate, Term.substLevels_instantiate,
        Term.substLevels_instantiate, Args.substLevels_rename, Args.substLevels_rename,
        Args.substLevels_rename, ← InstanceArgs.varying_substLevels]
      simp only [Term.substLevels, ← Args.terms_substLevels]
      exact ValidEqTermΓ.iota hι hord h hc hqp hl' hadm has'
        (by rw [List.getFin_map]; exact hts') hi (Motives.get_substLevels_of _ hC)
        (ValidRecursorPremises.atLevels η hCs
          (fun j T' C' hj hC' => hCt_ih j T' C' hj hC' hdis hord hι η) hus)
        (Constructor.ResultTypes.forall_substLevels_ofTypeDeclarations
          (fun _ he => (hι _ he).1) _ hRs)
        (fun i j T' con C' u hi hC' hu => by
          obtain ⟨C₀, hC₀, rfl⟩ := Motives.get_substLevels _ hC'
          obtain ⟨u₀, hu₀, rfl⟩ := Branches.get_substLevels _ hu
          have hb := hut_ih i j T' con C₀ u₀ hi hC₀ hu₀ hdis hord hι η
          simp only [Context.atLevels, Term.atLevels] at hb
          rw [Context.substLevels_append, Context.substLevels_append,
            Context.substLevels_append_varyingTelescope (hI := ⟨hqp, hl⟩),
            Constructor.fieldsAt_substLevels,
            Term.substLevels_rename, Term.atCtor_substLevels L C₀,
            InstanceArgs.boundVarying_substLevels, ← Level.getFin_map_subst L ls hl] at hb
          exact hb)
        hκ (Branches.get_substLevels_of _ hu)
        (Terms.ResultTerms.ofTypeDeclarations (fun _ he => (hι _ he).1) hrs')
  case eqTerm_etaCtor =>
    intro sig k Γ ctx decl D T con qs ls ps as r ς χ t Cs us κ i j C e h hc hI hadm hr has ht
      he hi hC hu hCl hCs hCt hul hus Rs hRs hut hκ has_ih ht_ih he_ih hCt_ih hut_ih ι sigM hdis
      hord hι
    have hqp := hI.toAsMany
    have hl := hI.levels
    exact fun η => by
      let L : Fin k → Level 0 := fun i => .ofNat (η i)
      have hl' := Level.length_atLevels (ls := ls) η hl
      have has' := (has_ih hdis hord hι).atLevels hl η
      have hj := TypeDeclaration.dataTypes_getElem?_of_cases (List.mem_of_getElem? hi)
      have ht' := ht_ih hdis hord hι η
      have he' := he_ih hdis hord hι η
      have hCv := hCt_ih _ T C hj hC hdis hord hι η
      simp only [Context.atLevels, Context.substLevels, Term.atLevels,
        Term.substLevels] at ht' he' hCv
      rw [Context.substLevels_append_varyingTelescope (hI := ⟨hqp, hl⟩),
          InstanceArgs.boundVarying_substLevels]
        at he' hCv
      rw [h.2.2] at hCv
      have hu' := Branches.get_substLevels_of L hu
      erw [Term.atCtor_substLevels] at hu'
      rw [InstanceArgs.boundVarying_substLevels] at hu'
      simp only [Term.atLevels]
      rw [Term.motiveAt_substLevels, Term.motiveAt_substLevels, ← InstanceArgs.varying_substLevels]
      simp only [Term.substLevels]
      exact ValidEqTermΓ.etaCtor hι h hc hqp hl' hadm hr has' ht' he'
        hCv hi hu' hκ
  case eqTerm_beta =>
    intro sig k Γ ctx decl D T qs ls ps as r Ss gs h' i ps' S ss d p q ς ps₀ Ξ₀ Θ₀ B₀ ψ₀ g bs w h
      hI hadm hpre hlev has hh hS hss hi hd hg hbs hSl hSs hSt hgl hgs hgt hw has_ih hss_ih
      hbs_ih hSt_ih hgt_ih ι sigM hdis hord hι
    have hqp := hI.toAsMany
    have hl := hI.levels
    exact fun η => by
      have hl' := Level.length_atLevels (ls := ls) η hl
      have has' := (has_ih hdis hord hι).atLevels hl η
      have hss' := hss_ih hdis hord hι η
      simp only [Telescope.atLevels] at hss'
      rw [Telescope.substLevels_subst₀_toSubst₀, ← InstanceArgs.varying_substLevels] at hss'
      have hbs' := hbs_ih hdis hord hι η
      have hcl : ∀ {a} (x : Var Ξ₀ a),
          (hd.obsSubstOf D qs ls ps as (Term.corec r D qs ls ps as ss.terms Ss gs) x).substLevels
              (fun i => (.ofNat (η i) : Level 0)) =
            hd.obsSubstOf D qs (ls.map (Level.atLevels η)) ps (as.atLevels η)
              (Term.corec r D qs (ls.map (Level.atLevels η)) ps (as.atLevels η)
                (ss.substLevels fun i => .ofNat (η i)).terms (Ss.substLevels fun i => .ofNat (η i))
                (gs.substLevels fun i => .ofNat (η i))) x :=
        fun x => hd.obsSubst_substLevels _ (fun d' ps' => by
          rw [Term.observation_substLevels]
          simp only [Term.substLevels, ← Args.terms_substLevels, Level.subst_ofNat,
            InstanceArgs.atLevels])
          (InstanceArgs.toSubst_substLevels _ as) x
      simp only [Telescope.atLevels, Telescope.substLevels_subst_of hcl,
        Telescope.substLevels_substLevels] at hbs'
      have hw' := (hw.substLevels fun i => (.ofNat (η i) : Level 0)).ofTypeDeclarations
        fun _ he => List.mem_map_of_mem (f := Entry.interpret ι) (hι _ he).1
      simp only [TypeDeclaration.AsMany.sort, TypeDeclaration.sortAt,
        Universe.substLevels_substLevels, Term.substLevels_instantiate,
        Term.substLevels_subst_of (Subst.liftN_substLevels_of _ hcl), Term.substLevels_substLevels,
        Args.substLevels_rename] at hw'
      simp only [Term.atLevels, Term.substLevels_instantiate,
        Term.substLevels_subst_of (Subst.liftN_substLevels_of _ hcl), Term.substLevels_substLevels]
      simp only [Term.substLevels, ← Args.terms_substLevels]
      have hsig := presuppositions.hasInstanceArgs has
      have hc := ValidEqTermΓ.beta hι h hqp hl' hadm hpre (h.hasNested_type hsig hqp hadm)
        (h.resumedIn hsig hι hqp hadm r hl') has'
        hh (States.get_substLevels_of _ hS) hss' hi hd
            (DestructorBranches.get_substLevels_of _ hg)
        (by rw [List.getFin_map]; exact hbs')
        (fun j T' hj =>
          have ⟨ps'', S', hS'⟩ := hSs j T' hj
          ⟨ps'', _, States.get_substLevels_of _ hS'⟩)
        (CorecBranchesValid.atLevels hqp hl hgs
          (fun i j T' d ps'' S' p q ς ps₁ Ξ Θ B ψ g hi hSj hd hg =>
            hgt_ih i j T' d ps'' S' p q ς ps₁ Ξ Θ B ψ g hi hSj hd hg hdis hord hι) η)
        (by
          rw [List.getFin_map]
          rw [← InstanceArgs.varying_substLevels] at hw'
          exact hw')
      rw [List.getFin_map] at hc
      exact hc
  case eqTerm_etaObs =>
    intro sig k Γ ctx decl D T qs ls ps as t u h hI hadm hr has ht hu hobs has_ih ht_ih hu_ih
      hobs_ih ι sigM hdis hord hι
    have hqp := hI.toAsMany
    have hl := hI.levels
    exact fun η => by
      have hl' := Level.length_atLevels (ls := ls) η hl
      have has' := (has_ih hdis hord hι).atLevels hl η
      have ht' := ht_ih hdis hord hι η
      have hu' := hu_ih hdis hord hι η
      simp only [Term.atLevels, Term.substLevels] at ht' hu'
      refine ValidEqTermΓ.etaObs hι h hqp hl' hadm has' ht' hu'
        fun d p q ς ps' Ξ Θ B ψ hpos => ?_
      have hb := hobs_ih d p q ς ps' Ξ Θ B ψ hpos hdis hord hι η
      have hcl := fun {a} (x : Var Ξ a) =>
        hpos.obsSubstOf_substLevels (fun i => (.ofNat (η i) : Level 0)) D qs ls ps as t x
      simp only [Context.atLevels, Context.substLevels_append,
        Telescope.substLevels_subst_of hcl, Telescope.substLevels_substLevels, Term.atLevels,
        Term.observation_substLevels, Term.substLevels_subst_of (Subst.liftN_substLevels_of _ hcl),
        Term.substLevels_substLevels] at hb
      rw [List.getFin_map]
      exact hb
  case hasArgs_nil =>
    exact fun hctx hctx_ih => fun hdis hord hι => fun η =>
      ValidEqArgsΓ.nil (hctx_ih hdis hord hι η)
  case hasArgs_cons =>
    intro sig k Γ ps ctx q p t A ts Θ ht hts ht_ih hts_ih ι sigM hdis hord hι
    exact fun η => by
      have hts' := hts_ih hdis hord hι η
      simp only [Telescope.atLevels] at hts'
      rw [Telescope.substLevels_subst₀_single] at hts'
      exact ValidEqArgsΓ.cons (ht_ih hdis hord hι η) hts'
  case eqArgs_nil =>
    exact fun hctx hctx_ih => fun hdis hord hι => fun η =>
      ValidEqArgsΓ.nil (hctx_ih hdis hord hι η)
  case eqArgs_cons =>
    intro sig k Γ ps ctx q p t u A ts us Θ ht hts ht_ih hts_ih ι sigM hdis hord hι
    exact fun η => by
      have hts' := hts_ih hdis hord hι η
      simp only [Telescope.atLevels] at hts'
      rw [Telescope.substLevels_subst₀_single] at hts'
      exact ValidEqArgsΓ.cons (ht_ih hdis hord hι η) hts'
  case hasInstanceArgs_nil =>
    exact fun hctx hctx_ih => fun hdis hord hι => fun η =>
      ValidEqInstanceArgsΓ.nil (hctx_ih hdis hord hι η)
  case hasInstanceArgs_var =>
    intro sig k Γ Δ ctx as params a A has ha has_ih ha_ih ι sigM hdis hord hι
    exact fun η => by
      have ha' := ha_ih hdis hord hι η
      simp only [Term.atLevels, Term.substLevels_subst_of (InstanceArgs.toSubst_substLevels _ as)]
        at ha'
      exact ValidEqInstanceArgsΓ.var (has_ih hdis hord hι η) ha'
  case hasInstanceArgs_secondOrder =>
    intro sig k Γ Δ ps ψ ctx as params Θ A B has hB has_ih hB_ih ι sigM hdis hord hι
    exact fun η => by
      have hB' := hB_ih hdis hord hι η
      simp only [Context.atLevels, Term.atLevels, Context.substLevels_append,
        Telescope.substLevels_subst_of (InstanceArgs.toSubst_substLevels _ as),
        Term.substLevels_subst_of
          (Subst.liftN_substLevels_of _ (InstanceArgs.toSubst_substLevels _ as))] at hB'
      exact ValidEqInstanceArgsΓ.secondOrder (has_ih hdis hord hι η) hB'
  case eqInstanceArgs_nil =>
    exact fun hctx hctx_ih => fun hdis hord hι => fun η =>
      ValidEqInstanceArgsΓ.nil (hctx_ih hdis hord hι η)
  case eqInstanceArgs_var =>
    intro sig k Γ Δ ctx as₁ as₂ params a₁ a₂ A has ha has_ih ha_ih ι sigM hdis hord hι
    exact fun η => by
      have ha' := ha_ih hdis hord hι η
      simp only [Term.atLevels, Term.substLevels_subst_of (InstanceArgs.toSubst_substLevels _ as₁)]
        at ha'
      exact ValidEqInstanceArgsΓ.var (has_ih hdis hord hι η) ha'
  case eqInstanceArgs_secondOrder =>
    intro sig k Γ Δ ps ψ ctx as₁ as₂ params Θ A B₁ B₂ has hB has_ih hB_ih ι sigM hdis hord hι
    exact fun η => by
      have hB' := hB_ih hdis hord hι η
      simp only [Context.atLevels, Term.atLevels, Context.substLevels_append,
        Telescope.substLevels_subst_of (InstanceArgs.toSubst_substLevels _ as₁),
        Term.substLevels_subst_of
          (Subst.liftN_substLevels_of _ (InstanceArgs.toSubst_substLevels _ as₁))] at hB'
      exact ValidEqInstanceArgsΓ.secondOrder (has_ih hdis hord hι η) hB'
  case wfTelescope_nil =>
    exact fun hctx hctx_ih => fun hdis hord hι => fun η =>
      ValidEqTelescopeΓ.nil (hctx_ih hdis hord hι η)
  case wfTelescope_cons =>
    refine fun hA hκ hΘ hp hA_ih hΘ_ih => fun hdis hord hι => ?_
    exact fun η =>
      ValidEqTelescopeΓ.cons (hA_ih hdis hord hι η) (Universe.substLevels_bounded _ hκ)
        (hΘ_ih hdis hord hι η)
  case wfTelescopeSorts_nil =>
    exact fun hctx hctx_ih => fun hdis hord hι η =>
      ValidEqTelescopeSortsΓ.nil (hctx_ih hdis hord hι η)
  case wfTelescopeSorts_cons =>
    exact fun hA hl hΘ hp hA_ih hΘ_ih => fun hdis hord hι η =>
      ValidEqTelescopeSortsΓ.cons (hA_ih hdis hord hι η) hp (hΘ_ih hdis hord hι η)
  case eqTelescope_nil =>
    exact fun hctx hctx_ih => fun hdis hord hι => fun η =>
      ValidEqTelescopeΓ.nil (hctx_ih hdis hord hι η)
  case eqTelescope_cons =>
    refine fun hA hκ hΘ hp hA_ih hΘ_ih => fun hdis hord hι => ?_
    exact fun η =>
      ValidEqTelescopeΓ.cons (hA_ih hdis hord hι η) (Universe.substLevels_bounded _ hκ)
        (hΘ_ih hdis hord hι η)
  all_goals intros; trivial
theorem soundnessIn.typingSound {ι : Interpretation} {sigM : Signature} (hd : sigM.Distinct)
    (hord : sigM.LiftsInOrder) : TypingSound sigM ι where
  hasType hι h := soundnessIn.hasType hd hord hι h
  wfTelescope hι h := soundnessIn.wfTelescope hd hord hι h
  hasArgs hι h := soundnessIn.hasArgs hd hord hι h
  hasInstanceArgs hι h := soundnessIn.hasInstanceArgs hd hord hι h

/-! ## Type Declarations in a Signature That Gives Their Entries Their Meaning

A type declaration, with its fields and its destructors, is proved meaningful by an induction of its
own, which reads the soundness of the judgments in a context. -/

/-- Every type declaration typed in the signature `Σ_T` is meaningful in a signature `Σ` that gives
the entries of `Σ_T` their meaning. -/
structure DeclarationSoundnessIn : Prop where
  /-- The fields of a constructor in a sort. -/
  wfFields : ∀ {ι : Interpretation} {sigM sig : Signature} {decl : TypeDeclaration}
    {I : Instance decl.sorts decl.grades} {Γ : Scope} {ν : Nesting Nat Γ}
    {as : InstanceArgs decl.levels Γ decl.scope} {ctx : Context decl.levels Γ}
    {ps : List Parameter} {Θ : Telescope decl.levels Γ ps} {κ : Universe decl.levels},
      sigM.Distinct → sigM.LiftsInOrder → sigM.ValidEntries ι sig →
        (∀ e ∈ sig, ∀ D ∈ decl.names, D ∉ e.names) → .typeDeclaration decl ∈ sigM →
          κ = decl.sort I → ValidInstanceArgs sigM ι ctx as (decl.params I) →
          WfFields sig decl I @ν as ctx Θ κ →
          ValidFields sigM ι ctx (decl.params I) decl.names
            (fun D => decl.blockInstance I D (.identity decl.scope)) as decl.varying
            (Θ.nestAt decl.names) Θ κ
  /-- The destructors of a codata type in a sort. -/
  wfDestructors : ∀ {ι : Interpretation} {sigM sig : Signature} {decl : TypeDeclaration}
    {I : Instance decl.sorts decl.grades} {Γ : Scope} {ns : List Name} {ν : Nesting Nat Γ}
    {as : InstanceArgs decl.levels Γ decl.scope} {ctx : Context decl.levels Γ}
    {ds : Destructors decl.levels Γ ns} {κ : Universe decl.levels},
      sigM.Distinct → sigM.LiftsInOrder → sigM.ValidEntries ι sig →
        (∀ e ∈ sig, ∀ D ∈ decl.names, D ∉ e.names) → .typeDeclaration decl ∈ sigM →
          κ = decl.sort I → ValidInstanceArgs sigM ι ctx as (decl.params I) →
          WfDestructors sig decl I @ν as ctx ds κ →
          ValidDestructors sigM ι ctx (decl.params I)
            (fun D => decl.blockInstance I D (.identity decl.scope)) decl.names as decl.varying
            (ds.nestAt decl.names) (ds.nestedAt @ν) ds κ
  /-- A well-formed type declaration of `Σ`. -/
  wfTypeDeclaration : ∀ {ι : Interpretation} {sigM sig : Signature} {decl : TypeDeclaration},
    sigM.Distinct → sigM.LiftsInOrder → sigM.ValidEntries ι sig → .typeDeclaration decl ∈ sigM →
      WfTypeDeclaration sig decl → ValidTypeDeclaration sigM ι decl

theorem declarationSoundnessIn : DeclarationSoundnessIn := by
  suffices H : Derivations.Conclusion
      (wfFields := fun sig decl I {Γ} ν as ctx {ps} Θ κ _ => ∀ {ι sigM}, sigM.Distinct →
        sigM.LiftsInOrder → sigM.ValidEntries ι sig → (∀ e ∈ sig, ∀ D ∈ decl.names, D ∉ e.names) →
        .typeDeclaration decl ∈ sigM → κ = decl.sort I →
        ValidInstanceArgs sigM ι ctx as (decl.params I) →
        ValidFields sigM ι ctx (decl.params I) decl.names
          (fun D => decl.blockInstance I D (.identity decl.scope)) as decl.varying
          (Θ.nestAt decl.names) Θ κ)
      (wfDestructors := fun sig decl I {Γ ns} ν as ctx ds κ _ => ∀ {ι sigM}, sigM.Distinct →
        sigM.LiftsInOrder → sigM.ValidEntries ι sig →
          (∀ e ∈ sig, ∀ D ∈ decl.names, D ∉ e.names) → .typeDeclaration decl ∈ sigM →
          κ = decl.sort I → ValidInstanceArgs sigM ι ctx as (decl.params I) →
          ValidDestructors sigM ι ctx (decl.params I)
            (fun D => decl.blockInstance I D (.identity decl.scope)) decl.names as decl.varying
            (ds.nestAt decl.names) (ds.nestedAt @ν) ds κ)
      (wfTypeDeclaration := fun sig decl _ => ∀ {ι sigM}, sigM.Distinct → sigM.LiftsInOrder →
        sigM.ValidEntries ι sig → .typeDeclaration decl ∈ sigM → ValidTypeDeclaration sigM ι decl)
      from
    ⟨fun hdis hord hι fresh hmem hκ has h => H.wfFields h hdis hord hι fresh hmem hκ has,
      fun hdis hord hι fresh hmem hκ has h => H.wfDestructors h hdis hord hι fresh hmem hκ has,
      fun hdis hord hι hmem h => H.wfTypeDeclaration h hdis hord hι hmem⟩
  apply Derivations.induction
  case wfFields_nil =>
    exact fun hctx hctx_ih => fun hdis hord hι fresh _ _ _ => fun η =>
      ValidFieldsΓ.nil (soundnessIn.wfCtx hdis hord hι hctx η)
  case wfFields_cons =>
    intro sig decl I Γ ν as ctx ps q p A Θ κ₁ κ hn hA hκ hν hΘ hp hA_ih hΘ_ih ι sigM hdis hord hι
      fresh hmem hκI has
    have hA' := soundnessIn.hasType hdis hord hι hA
    have has' : ValidInstanceArgs sigM ι (ctx.var A) (as.rename Ren.weaken) (decl.params I) :=
      fun η => by
        rw [InstanceArgs.atLevels, InstanceArgs.substLevels_rename]
        exact ValidInstanceArgsΓ.var (has η) (hA' η)
    exact fun η => by
      have hΘ' := hΘ_ih hdis hord hι fresh hmem hκI has' η
      rw [InstanceArgs.atLevels, InstanceArgs.substLevels_rename] at hΘ'
      exact ValidFieldsΓ.cons (hA' η) (Universe.substLevels_bounded _ hκ) hn hp hΘ'
  case wfFields_positioned =>
    intro sig decl I Γ ν as ctx ps q p A Θ κ₁ κ hn hν hA hκ hΘ hp hA_ih hΘ_ih ι sigM hdis hord hι
      fresh hmem hκI has
    have hA' := soundnessIn.hasType hdis hord hι hA
    exact fun η => by
      have hΘ' := hΘ_ih hdis hord hι fresh hmem hκI has η
      show ValidFieldsΓ sigM ι _ _ _ _ _ _ _
        (.cons _ _ (A.atLevels η) ((Θ.rename Ren.weaken).substLevels fun i => .ofNat (η i))) _
      rw [Telescope.substLevels_rename]
      refine ValidFieldsΓ.positioned (hA' η) (Universe.substLevels_bounded _ hκ) hn hp ?_
      have hr : (fun i => (Telescope.cons q p A (Θ.rename Ren.weaken)).nestAt decl.names (i + 1)) =
          Θ.nestAt decl.names := by
        funext i
        simp only [Telescope.nestAt, Telescope.nest, Telescope.nest_rename,
          List.getElem?_cons_succ]
      rw [hr]
      exact hΘ'
  case wfFields_recursive =>
    intro sig decl I Γ ν as ctx ps q p D Θ κ bs hD hbs hΘ hp hbs_ih hΘ_ih ι sigM hdis hord hι fresh
      hmem hκI has
    have hbs' := soundnessIn.hasArgs hdis hord hι hbs
    exact fun η => by
      have hΘ' := hΘ_ih hdis hord hι fresh hmem hκI has η
      show ValidFieldsΓ sigM ι _ _ _ _ _ _ _
        (.cons _ _ ((decl.blockInstance I D ((as.uniform decl.varying).withVarying bs)).atLevels η)
          ((Θ.rename Ren.weaken).substLevels fun i => .ofNat (η i))) _
      rw [Telescope.substLevels_rename]
      refine ValidFieldsΓ.recursive (D := D)
        ((Term.blockNest_eq_direct _).2 (by simp [TypeDeclaration.blockInstance, Term.blockName,
          hD])) (fun σ₁ σ₂ hσ => decl.positionRel_withVarying I D as bs η ((has η).2 σ₁ σ₂ hσ)
            ((hbs' η).2 σ₁ σ₂ hσ)) ?_
      have hr : (fun i => (Telescope.cons q p
          (decl.blockInstance I D ((as.uniform decl.varying).withVarying bs))
          (Θ.rename Ren.weaken)).nestAt decl.names (i + 1)) = Θ.nestAt decl.names := by
        funext i
        simp only [Telescope.nestAt, Telescope.nest, Telescope.nest_rename,
          List.getElem?_cons_succ]
      rw [hr]
      exact hΘ'
  case wfFields_nested =>
    intro sig decl I Γ ν as ctx ps q p A₀ Θ κ₁ κ νs hn hA₀ hκ hq hpos hpre hΘ hp hA₀_ih hΘ_ih ι sigM
      hdis hord hι fresh hmem hκI has
    exact fun η => by
      have hΘ' := hΘ_ih hdis hord hι fresh hmem hκI has η
      show ValidFieldsΓ sigM ι _ _ _ _ _ _ _
        (.cons _ _ ((A₀.subst (decl.blockFamilies I as)).atLevels η)
          ((Θ.rename Ren.weaken).substLevels fun i => .ofNat (η i))) _
      rw [Telescope.substLevels_rename]
      refine ValidFieldsΓ.nested (νs := νs)
        (by simp [Telescope.nestAt, Telescope.nest, hn]) (fun σ₁ σ₂ hσ => ?_) ?_
      · have h := Term.validBlockNest (soundnessIn.typingSound hdis hord) hdis hι hpre fresh I as
          hA₀ hκ hq hmem hκI (fun z => (hpos z).mono fun _ _ => Signature.PositiveIn.mapsIn) η hσ
          ((has η).2 σ₁ σ₂ hσ)
        rw [hn] at h
        refine ⟨h.1, fun _ => h.2.1, h.2.2.1, fun hu => ?_,
          fun hi => ⟨_, Universe.substLevels_bounded _ hκ, h.2.2.2.2 hi⟩⟩
        have hs : (κ₁.atLevels η).quality = .type := Quality.eq_type_of_not_erased hp hu
        obtain ⟨⟨k₁, h₁⟩, ⟨k₂, h₂⟩⟩ := h.2.2.2.1 nofun
        rw [hs] at h₁ h₂
        exact ⟨h₁.computesToType hdis, h₂.computesToType hdis⟩
      · have hr : (fun i => (Telescope.cons q p (A₀.subst (decl.blockFamilies I as))
            (Θ.rename Ren.weaken)).nestAt decl.names (i + 1)) = Θ.nestAt decl.names := by
          funext i
          simp only [Telescope.nestAt, Telescope.nest, Telescope.nest_rename,
            List.getElem?_cons_succ]
        rw [hr]
        exact hΘ'
  case wfDestructors_nil =>
    exact fun hctx hctx_ih => fun hdis hord hι _ _ _ _ => fun η =>
      ValidDestructorsΓ.nil (soundnessIn.wfCtx hdis hord hι hctx η)
  case wfDestructors_cons =>
    intro sig decl I Γ ν as d ns ps ctx p q ς Θ B ψ ds κ₁ κ hn hν hΘ hB hκ hp hds hΘ_ih hB_ih hds_ih
      ι sigM hdis hord hι fresh hmem hκI has
    have has' : ValidInstanceArgs sigM ι (ctx.secondOrder Θ B ψ) (as.rename Ren.weaken)
        (decl.params I) := fun η => by
      have hB' := soundnessIn.hasType hdis hord hι hB η
      simp only [Context.atLevels, Context.substLevels_append] at hB'
      rw [InstanceArgs.atLevels, InstanceArgs.substLevels_rename]
      exact ValidInstanceArgsΓ.secondOrder (has η) hB'
    exact fun η => by
      have hB' := soundnessIn.hasType hdis hord hι hB η
      simp only [Context.atLevels, Context.substLevels_append] at hB'
      have hds' := hds_ih hdis hord hι fresh hmem hκI has' η
      rw [InstanceArgs.atLevels, InstanceArgs.substLevels_rename] at hds'
      exact ValidDestructorsΓ.cons
        (by simp [Destructors.nestAt, Destructors.nest, hn])
        (by simp [Destructors.nestedAt, Destructors.nested, hν, Nest.isPlain])
        (soundnessIn.wfTelescope hdis hord hι hΘ η) hB' (Universe.substLevels_bounded _ hκ) hds'
  case wfDestructors_nested =>
    intro sig decl I Γ ν as d ns ps ctx p q ς Θ B ψ ds κ₁ κ hn hν hΘ hB hκ hp hds hΘ_ih hB_ih hds_ih
      ι sigM hdis hord hι fresh hmem hκI has
    exact fun η => by
      have hB' := soundnessIn.hasType hdis hord hι hB η
      simp only [Context.atLevels, Context.substLevels_append] at hB'
      have hds' := hds_ih hdis hord hι fresh hmem hκI has η
      show ValidDestructorsΓ sigM ι _ _ _ _ _ _ _ _
        (.cons p q ς (Θ.substLevels fun i => .ofNat (η i))
        (B.substLevels fun i => .ofNat (η i)) _ ψ
        ((ds.rename Ren.weaken).substLevels fun i => .ofNat (η i))) _
      rw [Destructors.substLevels_rename]
      refine ValidDestructorsΓ.nested
        (by simp [Destructors.nestAt, Destructors.nest, hn])
        (by simp [Destructors.nestedAt, Destructors.nested, Nest.isPlain_eq_false hν])
        (soundnessIn.wfTelescope hdis hord hι hΘ η) hB' (Universe.substLevels_bounded _ hκ) ?_
      have hr : (fun i => (Destructors.cons (d := d) p q ς Θ B κ₁ ψ
          (ds.rename Ren.weaken)).nestAt decl.names (i + 1)) = ds.nestAt decl.names := by
        funext i
        simp only [Destructors.nestAt, Destructors.nest, Destructors.nest_rename,
          List.getElem?_cons_succ]
      have hr' : (fun i => (Destructors.cons (d := d) p q ς Θ B κ₁ ψ
          (ds.rename Ren.weaken)).nestedAt @ν (i + 1)) = ds.nestedAt @ν := by
        funext i
        simp only [Destructors.nestedAt, Destructors.nested,
          Destructors.nested_rename Ren.weaken (ν := @ν)
            (ν' := Nesting.lift (e := .secondOrder ps ψ) @ν)
            (fun _ _ => rfl),
          List.getElem?_cons_succ]
      rw [hr, hr']
      exact hds'
  case wfDestructors_recursive =>
    intro sig decl I Γ ν as d ns ps ctx p q ς Θ ψ D ds κ bs hD hΘ hbs hp hds hΘ_ih hbs_ih hds_ih ι
      sigM hdis hord hι fresh hmem hκI has
    have hbs' := soundnessIn.hasArgs hdis hord hι hbs
    exact fun η => by
      have hds' := hds_ih hdis hord hι fresh hmem hκI has η
      show ValidDestructorsΓ sigM ι _ _ _ _ _ _ _ _
        (.cons p q ς (Θ.substLevels fun i => .ofNat (η i))
        ((decl.blockInstance I D (((as.rename (Ren.weakenN ps.length)).uniform
          decl.varying).withVarying bs)).atLevels η) _ ψ
        ((ds.rename Ren.weaken).substLevels fun i => .ofNat (η i))) _
      rw [Destructors.substLevels_rename]
      refine ValidDestructorsΓ.recursive (D := D)
        ((Destructors.nestAt_eq_direct _ 0).2 (by simp [Destructors.recursionAt,
          Destructors.recursion, TypeDeclaration.blockInstance, Term.blockName, hD]))
        (soundnessIn.wfTelescope hdis hord hι hΘ η)
        (fun σ₁ σ₂ hσ τ₁ τ₂ hτ => ?_) ?_
      · -- The arguments weakened past the telescope read only the substitutions of the context.
        have e : ∀ (σ : Subst 0 [] Γ) (τ : Subst 0 [] (Scope.extend [] ps.length)),
            ((as.rename (Ren.weakenN ps.length)).atLevels η).subst (Subst.append σ τ) =
              (as.atLevels η).subst σ := fun σ τ => by
          rw [InstanceArgs.atLevels, InstanceArgs.substLevels_rename]
          exact InstanceArgs.subst_rename_of (fun x => Subst.append_weakenN σ τ x) _
        have hστ := (EqSubst.append_append_iff _ _ σ₁ σ₂ τ₁ τ₂).2 ⟨hσ, hτ⟩
        have hb := hbs' η
        rw [Context.atLevels, Context.substLevels_append] at hb
        have h := decl.positionRel_withVarying I D (as.rename (Ren.weakenN ps.length)) bs η
          (σ₁ := Subst.append σ₁ τ₁) (σ₂ := Subst.append σ₂ τ₂)
          (by rw [e, e]; exact (has η).2 σ₁ σ₂ hσ) (hb.2 _ _ hστ)
        rwa [e, e] at h
      have hr : (fun i => (Destructors.cons (d := d) p q ς Θ
          (decl.blockInstance I D (((as.rename (Ren.weakenN ps.length)).uniform
            decl.varying).withVarying bs)) κ ψ
          (ds.rename Ren.weaken)).nestAt decl.names (i + 1)) = ds.nestAt decl.names := by
        funext i
        simp only [Destructors.nestAt, Destructors.nest, Destructors.nest_rename,
          List.getElem?_cons_succ]
      have hr' : (fun i => (Destructors.cons (d := d) p q ς Θ
          (decl.blockInstance I D (((as.rename (Ren.weakenN ps.length)).uniform
            decl.varying).withVarying bs)) κ ψ
          (ds.rename Ren.weaken)).nestedAt @ν (i + 1)) = ds.nestedAt @ν := by
        funext i
        simp only [Destructors.nestedAt, Destructors.nested,
          Destructors.nested_rename Ren.weaken (ν := @ν)
            (ν' := Nesting.lift (e := .secondOrder ps ψ) @ν)
            (fun _ _ => rfl),
          List.getElem?_cons_succ]
      rw [hr, hr']
      exact hds'
  case wfDestructors_nestedBlock =>
    intro sig decl I Γ ν as d ns ps ctx p q ς Θ A₀ ψ ds κ₁ κ νs hn hΘ hA₀ hκ hq hpos hpre hp hds
      hΘ_ih hA₀_ih hds_ih ι sigM hdis hord hι fresh hmem hκI has
    exact fun η => by
      have hds' := hds_ih hdis hord hι fresh hmem hκI has η
      show ValidDestructorsΓ sigM ι _ _ _ _ _ _ _ _
        (.cons p q ς (Θ.substLevels fun i => .ofNat (η i))
        ((A₀.subst (decl.blockFamilies I (as.rename (Ren.weakenN ps.length)))).atLevels η) _ ψ
        ((ds.rename Ren.weaken).substLevels fun i => .ofNat (η i))) _
      rw [Destructors.substLevels_rename]
      refine ValidDestructorsΓ.nestedBlock (νs := νs)
        (by simp [Destructors.nestAt, Destructors.nest, hn])
        (soundnessIn.wfTelescope hdis hord hι hΘ η) (Universe.substLevels_bounded _ hκ)
        (fun σ₁ σ₂ hσ τ₁ τ₂ hτ => ?_) ?_
      · -- The arguments weakened past the telescope read only the substitutions of the context.
        have e : ∀ (σ : Subst 0 [] Γ) (τ : Subst 0 [] (Scope.extend [] ps.length)),
            ((as.rename (Ren.weakenN ps.length)).atLevels η).subst (Subst.append σ τ) =
              (as.atLevels η).subst σ := fun σ τ => by
          rw [InstanceArgs.atLevels, InstanceArgs.substLevels_rename]
          exact InstanceArgs.subst_rename_of (fun x => Subst.append_weakenN σ τ x) _
        have hστ := (EqSubst.append_append_iff _ _ σ₁ σ₂ τ₁ τ₂).2 ⟨hσ, hτ⟩
        have h := Term.validBlockNest (soundnessIn.typingSound hdis hord) hdis hι hpre fresh I
          (as.rename (Ren.weakenN ps.length)) hA₀ hκ hq hmem hκI
          (fun z => hpos z) η
          (σ₁ := Subst.append σ₁ τ₁) (σ₂ := Subst.append σ₂ τ₂)
          (by rw [Context.atLevels, Context.substLevels_append]; exact hστ)
          (by rw [e, e]; exact (has η).2 σ₁ σ₂ hσ)
        rw [hn, e, e] at h
        exact ⟨h.1, fun _ => h.2.1, h.2.2.1, h.2.2.2.2⟩
      have hr : (fun i => (Destructors.cons (d := d) p q ς Θ
          (A₀.subst (decl.blockFamilies I (as.rename (Ren.weakenN ps.length)))) κ₁ ψ
          (ds.rename Ren.weaken)).nestAt decl.names (i + 1)) = ds.nestAt decl.names := by
        funext i
        simp only [Destructors.nestAt, Destructors.nest, Destructors.nest_rename,
          List.getElem?_cons_succ]
      have hr' : (fun i => (Destructors.cons (d := d) p q ς Θ
          (A₀.subst (decl.blockFamilies I (as.rename (Ren.weakenN ps.length)))) κ₁ ψ
          (ds.rename Ren.weaken)).nestedAt @ν (i + 1)) = ds.nestedAt @ν := by
        funext i
        simp only [Destructors.nestedAt, Destructors.nested,
          Destructors.nested_rename Ren.weaken (ν := @ν)
            (ν' := Nesting.lift (e := .secondOrder ps ψ) @ν)
            (fun _ _ => rfl),
          List.getElem?_cons_succ]
      rw [hr, hr']
      exact hds'
  case wfTypeDeclaration_data =>
    refine fun hb hadm hΔ hΘ hp hc fresh _ hΔ_ih hΘ_ih => fun hdis hord hι hmem => ?_
    unfold ValidTypeDeclaration
    rw [hb]
    refine fun I hI => ⟨soundnessIn.wfCtx hdis hord hι (hΔ I hI), fun T hT c hc =>
      hΘ_ih I hI T (by simp only [TypeDeclaration.dataTypes, hb]; exact hT) c hc hdis hord hι fresh
        hmem rfl fun η => ⟨soundnessIn.wfCtx hdis hord hι (hΔ I hI) η, fun σ₁ σ₂ hσ => ?_⟩⟩
    have hid : ∀ {Δ : Scope} (σ : Subst 0 [] Δ),
        @Eq (Subst 0 [] Δ) ((InstanceArgs.identity Δ).subst σ).toSubst σ := fun σ =>
      Subst.ext (InstanceArgs.identity_subst σ)
    rw [InstanceArgs.atLevels, InstanceArgs.identity_substLevels, hid, hid]
    exact hσ
  case wfTypeDeclaration_codata =>
    refine fun hb hadm hΔ hd hp hc fresh _ hΔ_ih hd_ih => fun hdis hord hι hmem => ?_
    unfold ValidTypeDeclaration
    rw [hb]
    refine fun I hI => ⟨soundnessIn.wfCtx hdis hord hι (hΔ I hI), fun T hT =>
      hd_ih I hI T (by simp only [TypeDeclaration.codataTypes, hb]; exact hT) hdis hord hι fresh
        hmem rfl fun η => ⟨soundnessIn.wfCtx hdis hord hι (hΔ I hI) η, fun σ₁ σ₂ hσ => ?_⟩⟩
    have hid : ∀ {Δ : Scope} (σ : Subst 0 [] Δ),
        @Eq (Subst 0 [] Δ) ((InstanceArgs.identity Δ).subst σ).toSubst σ := fun σ =>
      Subst.ext (InstanceArgs.identity_subst σ)
    rw [InstanceArgs.atLevels, InstanceArgs.identity_substLevels, hid, hid]
    exact hσ
  all_goals intros; trivial
/-! ## Soundness

A well-formed signature gives its own entries their meaning, so that the judgments typed in it are
meaningful in it. -/

/-- ADE: [`defn-valid`][ADE], in `Definition/LogicalRelation/Fundamental.agda`. -/
theorem WfSig.validEntries {ι : Interpretation} {sigM : Signature}
    (hι : ValidInterpretation ι sigM) (hd : sigM.Distinct) (hord : sigM.LiftsInOrder) :
    (sig : Signature) → WfSig sig → sig <:+ sigM → sigM.ValidEntries ι sig
  | [], _, _ => fun _ he => nomatch he
  | e :: sig, h, hs => by
    have hrest := WfSig.validEntries hι hd hord sig (Presuppositions.tail presuppositions h)
      ((List.suffix_cons e sig).trans hs)
    have hmem : e ∈ sigM := hs.subset List.mem_cons_self
    intro e' he'
    rcases List.mem_cons.1 he' with rfl | he'
    · refine ⟨hmem, ?_⟩
      cases h with
      | constantDefinition hdef _ =>
        have ⟨hA, _⟩ := hdef
        exact ⟨soundnessIn.wfConstantDefinition hd hord hrest hdef,
          fun inst ρ => (soundnessIn.hasType hd hord hrest (hA inst) ρ).empty⟩
      | constantDeclaration hdecl _ =>
        have ⟨hA⟩ := hdecl
        exact ⟨hι _ hmem, fun inst ρ => (soundnessIn.hasType hd hord hrest (hA inst) ρ).empty⟩
      | typeDeclaration hdecl _ _ =>
        exact ⟨declarationSoundnessIn.wfTypeDeclaration hd hord hrest hmem hdecl, trivial⟩
      | lifting hdecl _ _ =>
        exact ⟨declarationSoundnessIn.wfTypeDeclaration hd hord hrest hmem hdecl, trivial⟩
    · exact hrest e' he'

/-- A well-formed signature holds its entries, gives them their meaning and checks the type of each
constant in the sort that its entry records. -/
theorem WfSig.validEntries_self {ι : Interpretation} {sig : Signature}
    (hι : ValidInterpretation ι sig) (h : WfSig sig) : sig.ValidEntries ι sig :=
  WfSig.validEntries hι h.distinct h.liftsInOrder sig h (List.suffix_refl _)

/-- Every judgment is meaningful, in a signature whose constant declarations the interpretation
gives terms of their types.
Its counterpart in ADE is for the judgments in a context.

ADE: [`fundamental`][ADE], in `Definition/LogicalRelation/Fundamental.agda`. -/
structure Soundness : Prop where
  /-- A well-formed signature is meaningful.
  RFC: `\mathsf{sound}.\Sigma`

  ADE: [`defn-valid`][ADE], in `Definition/LogicalRelation/Fundamental.agda`. -/
  wfSig : ∀ {ι : Interpretation} {sig : Signature}, ValidInterpretation ι sig →
    WfSig sig → ValidSig ι sig
  /-- A constant definition of a well-formed signature is meaningful in it.
  RFC: `\mathsf{sound}.\mathsf{def}` -/
  wfConstantDefinition : ∀ {ι : Interpretation} {sig : Signature} {d : ConstantDefinition},
    ValidInterpretation ι sig → WfSig sig → .constantDefinition d ∈ sig →
      ValidConstantDefinition sig ι d
  /-- A constant declaration of a well-formed signature is meaningful in it.
  RFC: `\mathsf{sound}.\mathsf{decl}` -/
  wfConstantDeclaration : ∀ {ι : Interpretation} {sig : Signature} {c : ConstantDeclaration},
    ValidInterpretation ι sig → WfSig sig → .constantDeclaration c ∈ sig →
      ValidConstantDeclaration sig ι c
  /-- A well-formed context is meaningful.
  RFC: `\mathsf{sound}.\Gamma`

  ADE: [`valid`][ADE], in `Definition/LogicalRelation/Fundamental.agda`. -/
  wfCtx : ∀ {ι : Interpretation} {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ},
    ValidInterpretation ι sig → WfCtx sig ctx → ValidCtx sig ι ctx
  /-- A type is meaningful.
  RFC: `\mathsf{sound}.A`

  ADE: [`fundamental-⊩ᵛ`][ADE], in `Definition/LogicalRelation/Fundamental.agda`. -/
  wfType : ∀ {ι : Interpretation} {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ}
    {A : Term k Γ}, ValidInterpretation ι sig → WfType sig ctx A → ValidType sig ι ctx A
  /-- An equality of types is meaningful.
  RFC: `\mathsf{sound}.A_\equiv`

  ADE: [`fundamental-⊩ᵛ≡`][ADE], in `Definition/LogicalRelation/Fundamental.agda`. -/
  eqType : ∀ {ι : Interpretation} {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ}
    {A B : Term k Γ}, ValidInterpretation ι sig → EqType sig ctx A B → ValidEqType sig ι ctx A B
  /-- A typing is meaningful.
  RFC: `\mathsf{sound}.t`

  ADE: [`fundamental-⊩ᵛ∷`][ADE], in `Definition/LogicalRelation/Fundamental.agda`. -/
  hasType : ∀ {ι : Interpretation} {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ}
    {t A : Term k Γ}, ValidInterpretation ι sig → HasType sig ctx t A → ValidTerm sig ι ctx t A
  /-- An equality of terms is meaningful.
  RFC: `\mathsf{sound}.t_\equiv`

  ADE: [`fundamental-⊩ᵛ≡∷`][ADE], in `Definition/LogicalRelation/Fundamental.agda`. -/
  eqTerm : ∀ {ι : Interpretation} {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ}
    {t u A : Term k Γ}, ValidInterpretation ι sig → EqTerm sig ctx t u A →
      ValidEqTerm sig ι ctx t u A
  /-- Arguments of a telescope are meaningful.
  RFC: `\mathsf{sound}.\bar t` -/
  hasArgs : ∀ {ι : Interpretation} {sig : Signature} {k : Nat} {Γ : Scope} {ps : List Parameter}
    {ctx : Context k Γ} {ts : Args k Γ ps} {Θ : Telescope k Γ ps}, ValidInterpretation ι sig →
      HasArgs sig ctx ts Θ → ValidArgs sig ι ctx ts Θ
  /-- Equal arguments of a telescope are meaningful.
  RFC: `\mathsf{sound}.\bar t_\equiv` -/
  eqArgs : ∀ {ι : Interpretation} {sig : Signature} {k : Nat} {Γ : Scope} {ps : List Parameter}
    {ctx : Context k Γ} {ts us : Args k Γ ps} {Θ : Telescope k Γ ps}, ValidInterpretation ι sig →
      EqArgs sig ctx ts us Θ → ValidEqArgs sig ι ctx ts us Θ
  /-- Arguments of an instance are meaningful.
  RFC: `\mathsf{sound}.\bar a` -/
  hasInstanceArgs : ∀ {ι : Interpretation} {sig : Signature} {k : Nat} {Γ Δ : Scope}
    {ctx : Context k Γ} {as : InstanceArgs k Γ Δ} {params : Context k Δ},
      ValidInterpretation ι sig → HasInstanceArgs sig ctx as params →
        ValidInstanceArgs sig ι ctx as params
  /-- Equal arguments of instances are meaningful.
  RFC: `\mathsf{sound}.\bar a_\equiv` -/
  eqInstanceArgs : ∀ {ι : Interpretation} {sig : Signature} {k : Nat} {Γ Δ : Scope}
    {ctx : Context k Γ} {as₁ as₂ : InstanceArgs k Γ Δ} {params : Context k Δ},
      ValidInterpretation ι sig → EqInstanceArgs sig ctx as₁ as₂ params →
        ValidEqInstanceArgs sig ι ctx as₁ as₂ params
  /-- A telescope in a sort is meaningful.
  RFC: `\mathsf{sound}.\Theta` -/
  wfTelescope : ∀ {ι : Interpretation} {sig : Signature} {k : Nat} {Γ : Scope}
    {ps : List Parameter} {ctx : Context k Γ} {Θ : Telescope k Γ ps} {κ : Universe k},
      ValidInterpretation ι sig → WfTelescope sig ctx Θ κ → ValidTelescope sig ι ctx Θ κ
  /-- An equality of telescopes in a sort is meaningful.
  RFC: `\mathsf{sound}.\Theta_\equiv` -/
  eqTelescope : ∀ {ι : Interpretation} {sig : Signature} {k : Nat} {Γ : Scope}
    {ps : List Parameter} {ctx : Context k Γ} {Θ₁ Θ₂ : Telescope k Γ ps} {κ : Universe k},
      ValidInterpretation ι sig → EqTelescope sig ctx Θ₁ Θ₂ κ →
        ValidEqTelescope sig ι ctx Θ₁ Θ₂ κ
  /-- The fields of a constructor of a block of a well-formed signature, typed in the signature
  before the block at the sort of the block at its instance and at arguments `ā` of the parameters
  typed in that signature, are meaningful in the signature.
  RFC: `\mathsf{sound}.\mathsf{fields}` -/
  wfFields : ∀ {ι : Interpretation} {sig sig₀ : Signature} {decl : TypeDeclaration}
    {I : Instance decl.sorts decl.grades} {Γ : Scope} {ν : Nesting Nat Γ}
    {as : InstanceArgs decl.levels Γ decl.scope} {ctx : Context decl.levels Γ}
    {ps : List Parameter} {Θ : Telescope decl.levels Γ ps} {κ : Universe decl.levels},
      ValidInterpretation ι sig → WfSig sig → (.typeDeclaration decl :: sig₀) <:+ sig →
        κ = decl.sort I → HasInstanceArgs sig₀ ctx as (decl.params I) →
          WfFields sig₀ decl I @ν as ctx Θ κ →
          ValidFields sig ι ctx (decl.params I) decl.names
            (fun D => decl.blockInstance I D (.identity decl.scope)) as decl.varying
            (Θ.nestAt decl.names) Θ κ
  /-- The destructors of a codata type of a block of a well-formed signature, typed in the signature
  before the block at the sort of the block at its instance and at arguments `ā` of the parameters
  typed in that signature, are meaningful in the signature.
  RFC: `\mathsf{sound}.\bar d` -/
  wfDestructors : ∀ {ι : Interpretation} {sig sig₀ : Signature} {decl : TypeDeclaration}
    {I : Instance decl.sorts decl.grades} {Γ : Scope} {ns : List Name} {ν : Nesting Nat Γ}
    {as : InstanceArgs decl.levels Γ decl.scope} {ctx : Context decl.levels Γ}
    {ds : Destructors decl.levels Γ ns} {κ : Universe decl.levels},
      ValidInterpretation ι sig → WfSig sig → (.typeDeclaration decl :: sig₀) <:+ sig →
        κ = decl.sort I → HasInstanceArgs sig₀ ctx as (decl.params I) →
          WfDestructors sig₀ decl I @ν as ctx ds κ →
          ValidDestructors sig ι ctx (decl.params I)
            (fun D => decl.blockInstance I D (.identity decl.scope)) decl.names as decl.varying
            (ds.nestAt decl.names) (ds.nestedAt @ν) ds κ
  /-- A type declaration of a well-formed signature is meaningful in it.
  RFC: `\mathsf{sound}.\mathsf{data}`
  RFC: `\mathsf{sound}.\mathsf{codata}` -/
  wfTypeDeclaration : ∀ {ι : Interpretation} {sig : Signature} {decl : TypeDeclaration},
    ValidInterpretation ι sig → WfSig sig → .typeDeclaration decl ∈ sig →
      ValidTypeDeclaration sig ι decl

theorem soundness_wfConstantDefinition {ι : Interpretation} {sig : Signature}
    {d : ConstantDefinition} (hι : ValidInterpretation ι sig) (h : WfSig sig)
    (hmem : .constantDefinition d ∈ sig) : ValidConstantDefinition sig ι d :=
  (h.validEntries_self hι _ hmem).2.1

theorem soundness_wfTypeDeclaration {ι : Interpretation} {sig : Signature}
    {decl : TypeDeclaration} (hι : ValidInterpretation ι sig) (h : WfSig sig)
    (hmem : .typeDeclaration decl ∈ sig) : ValidTypeDeclaration sig ι decl :=
  (h.validEntries_self hι _ hmem).2.1

/-- The signature before the block is well formed, and the signature gives its entries their
meaning, none of them declaring a name of the block. -/
theorem soundness_wfFields {ι : Interpretation} {sig sig₀ : Signature} {decl : TypeDeclaration}
    {I : Instance decl.sorts decl.grades} {Γ : Scope} {ν : Nesting Nat Γ}
    {as : InstanceArgs decl.levels Γ decl.scope} {ctx : Context decl.levels Γ}
    {ps : List Parameter} {Θ : Telescope decl.levels Γ ps} {κ : Universe decl.levels}
    (hι : ValidInterpretation ι sig) (h : WfSig sig)
    (hs : (.typeDeclaration decl :: sig₀) <:+ sig) (hκ : κ = decl.sort I)
    (has : HasInstanceArgs sig₀ ctx as (decl.params I)) (hf : WfFields sig₀ decl I @ν as ctx Θ κ) :
    ValidFields sig ι ctx (decl.params I) decl.names
      (fun D => decl.blockInstance I D (.identity decl.scope)) as decl.varying
      (Θ.nestAt decl.names) Θ κ :=
  have h₀ := h.of_suffix hs
  have hent := WfSig.validEntries hι h.distinct h.liftsInOrder sig₀
    (Presuppositions.tail presuppositions h₀) ((List.suffix_cons _ _).trans hs)
  declarationSoundnessIn.wfFields h.distinct h.liftsInOrder hent
    (WfSig.fresh (e := .typeDeclaration decl) h₀) (hs.subset List.mem_cons_self) hκ
    (soundnessIn.hasInstanceArgs h.distinct h.liftsInOrder hent has) hf

/-- The signature before the block is well formed, and the signature gives its entries their
meaning, none of them declaring a name of the block. -/
theorem soundness_wfDestructors {ι : Interpretation} {sig sig₀ : Signature}
    {decl : TypeDeclaration} {I : Instance decl.sorts decl.grades} {Γ : Scope} {ns : List Name}
    {ν : Nesting Nat Γ} {as : InstanceArgs decl.levels Γ decl.scope} {ctx : Context decl.levels Γ}
    {ds : Destructors decl.levels Γ ns} {κ : Universe decl.levels}
    (hι : ValidInterpretation ι sig) (h : WfSig sig) (hs : (.typeDeclaration decl :: sig₀) <:+ sig)
    (hκ : κ = decl.sort I) (has : HasInstanceArgs sig₀ ctx as (decl.params I))
    (hd : WfDestructors sig₀ decl I @ν as ctx ds κ) :
    ValidDestructors sig ι ctx (decl.params I)
      (fun D => decl.blockInstance I D (.identity decl.scope)) decl.names as decl.varying
      (ds.nestAt decl.names) (ds.nestedAt @ν) ds κ :=
  have h₀ := h.of_suffix hs
  have hent := WfSig.validEntries hι h.distinct h.liftsInOrder sig₀
    (Presuppositions.tail presuppositions h₀) ((List.suffix_cons _ _).trans hs)
  declarationSoundnessIn.wfDestructors h.distinct h.liftsInOrder hent
    (WfSig.fresh (e := .typeDeclaration decl) h₀) (hs.subset List.mem_cons_self) hκ
    (soundnessIn.hasInstanceArgs h.distinct h.liftsInOrder hent has) hd

/-- A well-formed signature is meaningful, since each of its entries is meaningful in it. -/
theorem soundness_wfSig {ι : Interpretation} {sig : Signature} (hι : ValidInterpretation ι sig)
    (h : WfSig sig) : ValidSig ι sig :=
  ⟨h.distinct, fun e he => match e, he with
    | .constantDefinition _, he => soundness_wfConstantDefinition hι h he
    | .constantDeclaration _, he => hι _ he
    | .typeDeclaration _, he => soundness_wfTypeDeclaration hι h he⟩

/-- Its counterpart in ADE is for the judgments in a context.

ADE: [`fundamental`][ADE], in `Definition/LogicalRelation/Fundamental.agda`. -/
theorem soundness : Soundness where
  wfSig := soundness_wfSig
  wfConstantDefinition := soundness_wfConstantDefinition
  wfFields := soundness_wfFields
  wfConstantDeclaration hι _ hmem := hι _ hmem
  wfCtx hι h :=
    have hw := presuppositions.wfCtx h
    soundnessIn.wfCtx hw.distinct hw.liftsInOrder (hw.validEntries_self hι) h
  wfType hι h :=
    have hw := presuppositions.wfType h
    soundnessIn.wfType hw.distinct hw.liftsInOrder (hw.validEntries_self hι) h
  eqType hι h :=
    have hw := presuppositions.eqType h
    soundnessIn.eqType hw.distinct hw.liftsInOrder (hw.validEntries_self hι) h
  hasType hι h :=
    have hw := presuppositions.hasType h
    soundnessIn.hasType hw.distinct hw.liftsInOrder (hw.validEntries_self hι) h
  eqTerm hι h :=
    have hw := presuppositions.eqTerm h
    soundnessIn.eqTerm hw.distinct hw.liftsInOrder (hw.validEntries_self hι) h
  hasArgs hι h :=
    have hw := presuppositions.hasArgs h
    soundnessIn.hasArgs hw.distinct hw.liftsInOrder (hw.validEntries_self hι) h
  eqArgs hι h :=
    have hw := presuppositions.eqArgs h
    soundnessIn.eqArgs hw.distinct hw.liftsInOrder (hw.validEntries_self hι) h
  hasInstanceArgs hι h :=
    have hw := presuppositions.hasInstanceArgs h
    soundnessIn.hasInstanceArgs hw.distinct hw.liftsInOrder (hw.validEntries_self hι) h
  eqInstanceArgs hι h :=
    have hw := presuppositions.eqInstanceArgs h
    soundnessIn.eqInstanceArgs hw.distinct hw.liftsInOrder (hw.validEntries_self hι) h
  wfTelescope hι h :=
    have hw := presuppositions.wfTelescope h
    soundnessIn.wfTelescope hw.distinct hw.liftsInOrder (hw.validEntries_self hι) h
  eqTelescope hι h :=
    have hw := presuppositions.eqTelescope h
    soundnessIn.eqTelescope hw.distinct hw.liftsInOrder (hw.validEntries_self hι) h
  wfDestructors := soundness_wfDestructors
  wfTypeDeclaration := soundness_wfTypeDeclaration

end Sic.Core
