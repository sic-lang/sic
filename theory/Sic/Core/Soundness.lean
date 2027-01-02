module

public import Sic.Core.Soundness.Corecursors
public import Sic.Core.Soundness.Corecursors.NestedMaps.Resumed
public import Sic.Core.Soundness.Nesting
public import Sic.Core.Soundness.Recursors.Nested.Premises
public import Sic.Core.Soundness.Recursors.Premises
import Sic.Core.Meaning.Judgments
import Sic.Core.Prelude.Substitution
import Sic.Core.Results.Extension
import Sic.Core.Resumption.Extension
import Sic.Core.Resumption.Substitution
import Sic.Core.Soundness.Coinduction
import Sic.Core.Soundness.Corecursors.Nested
import Sic.Core.Soundness.Packing
import Sic.Core.Soundness.Projections.Rules
import Sic.Core.Soundness.Recursors
import Sic.Core.Soundness.Resumption
import Sic.Core.Soundness.Rules
import Sic.Core.Soundness.Substitution
import Sic.Core.Soundness.Transport
import Sic.Core.Soundness.Transport.Constructors
import Sic.Core.Soundness.Transport.Destructors
import Sic.Core.Typing.Induction
import Sic.Core.Typing.Inversion
import Sic.Core.Typing.Lifting
import Sic.Core.Typing.Placement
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
`Sic/Core/Soundness/Transport.lean`, `Sic/Core/Soundness/Transport/Constructors.lean`,
`Sic/Core/Soundness/Transport/Destructors.lean`, `Sic/Core/Soundness/Projections/Rules.lean` or
`Sic/Core/Soundness/Coinduction.lean`.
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

/-- Every judgment typed in the signature `Σ_T` is meaningful in a well-formed signature `Σ` that
gives the entries of `Σ_T` their meaning.
Its counterpart in ADE is for the judgments in a context.

ADE: [`fundamental`][ADE], in `Definition/LogicalRelation/Fundamental.agda`. -/
structure SoundnessIn : Prop where
  /-- A well-formed constant definition. -/
  wfConstantDefinition : ∀ {ι : Interpretation} {sigM sig : Signature} {d : ConstantDefinition},
    WfSig sigM → sigM.ValidEntries ι sig → WfConstantDefinition sig d →
      ValidConstantDefinition sigM ι d
  /-- A well-formed context. -/
  wfCtx : ∀ {ι : Interpretation} {sigM sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ},
    WfSig sigM → sigM.ValidEntries ι sig → WfCtx sig ctx →
      ValidCtx sigM ι ctx
  /-- A type. -/
  wfType : ∀ {ι : Interpretation} {sigM sig : Signature} {k : Nat} {Γ : Scope}
    {ctx : Context k Γ} {A : Term k Γ},
      WfSig sigM → sigM.ValidEntries ι sig →
      WfType sig ctx A → ValidType sigM ι ctx A
  /-- An equality of types. -/
  eqType : ∀ {ι : Interpretation} {sigM sig : Signature} {k : Nat} {Γ : Scope}
    {ctx : Context k Γ} {A B : Term k Γ},
      WfSig sigM → sigM.ValidEntries ι sig →
      EqType sig ctx A B → ValidEqType sigM ι ctx A B
  /-- A typing. -/
  hasType : ∀ {ι : Interpretation} {sigM sig : Signature} {k : Nat} {Γ : Scope}
    {ctx : Context k Γ} {t A : Term k Γ},
      WfSig sigM → sigM.ValidEntries ι sig →
      HasType sig ctx t A → ValidTerm sigM ι ctx t A
  /-- An equality of terms. -/
  eqTerm : ∀ {ι : Interpretation} {sigM sig : Signature} {k : Nat} {Γ : Scope}
    {ctx : Context k Γ} {t u A : Term k Γ},
      WfSig sigM → sigM.ValidEntries ι sig →
      EqTerm sig ctx t u A → ValidEqTerm sigM ι ctx t u A
  /-- Arguments of a telescope. -/
  hasArgs : ∀ {ι : Interpretation} {sigM sig : Signature} {k : Nat} {Γ : Scope}
    {ps : List Parameter} {ctx : Context k Γ} {ts : Args k Γ ps} {Θ : Telescope k Γ ps},
      WfSig sigM → sigM.ValidEntries ι sig → HasArgs sig ctx ts Θ →
        ValidArgs sigM ι ctx ts Θ
  /-- Equal arguments of a telescope. -/
  eqArgs : ∀ {ι : Interpretation} {sigM sig : Signature} {k : Nat} {Γ : Scope}
    {ps : List Parameter} {ctx : Context k Γ} {ts us : Args k Γ ps} {Θ : Telescope k Γ ps},
      WfSig sigM → sigM.ValidEntries ι sig → EqArgs sig ctx ts us Θ →
        ValidEqArgs sigM ι ctx ts us Θ
  /-- Arguments of an instance. -/
  hasInstanceArgs : ∀ {ι : Interpretation} {sigM sig : Signature} {k : Nat} {Γ Δ : Scope}
    {ctx : Context k Γ} {as : InstanceArgs k Γ Δ} {params : Context k Δ},
      WfSig sigM → sigM.ValidEntries ι sig →
        HasInstanceArgs sig ctx as params → ValidInstanceArgs sigM ι ctx as params
  /-- Equal arguments of instances. -/
  eqInstanceArgs : ∀ {ι : Interpretation} {sigM sig : Signature} {k : Nat} {Γ Δ : Scope}
    {ctx : Context k Γ} {as₁ as₂ : InstanceArgs k Γ Δ} {params : Context k Δ},
      WfSig sigM → sigM.ValidEntries ι sig →
        EqInstanceArgs sig ctx as₁ as₂ params → ValidEqInstanceArgs sigM ι ctx as₁ as₂ params
  /-- A telescope in a sort. -/
  wfTelescope : ∀ {ι : Interpretation} {sigM sig : Signature} {k : Nat} {Γ : Scope}
    {ps : List Parameter} {ctx : Context k Γ} {Θ : Telescope k Γ ps} {κ : Universe k},
      WfSig sigM → sigM.ValidEntries ι sig → WfTelescope sig ctx Θ κ →
        ValidTelescope sigM ι ctx Θ κ
  /-- A telescope whose entries live in given sorts, below a level. -/
  wfTelescopeSorts : ∀ {ι : Interpretation} {sigM sig : Signature} {k : Nat} {Γ : Scope}
    {ps : List Parameter} {ctx : Context k Γ} {Θ : Telescope k Γ ps} {κs : List (Universe k)}
    {l : Level k},
      WfSig sigM → sigM.ValidEntries ι sig → WfTelescopeSorts sig ctx Θ κs l →
        ValidTelescopeSorts sigM ι ctx Θ κs l
  /-- An equality of telescopes in a sort. -/
  eqTelescope : ∀ {ι : Interpretation} {sigM sig : Signature} {k : Nat} {Γ : Scope}
    {ps : List Parameter} {ctx : Context k Γ} {Θ₁ Θ₂ : Telescope k Γ ps} {κ : Universe k},
      WfSig sigM → sigM.ValidEntries ι sig → EqTelescope sig ctx Θ₁ Θ₂ κ →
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
    {ls : List (Level k)} {ps : List Grade} (hI : decl.AsMany qs ls ps)
    {as : InstanceArgs k Γ decl.scope}
    {r : Grade} {Ss : States k Γ} {gs₁ gs₂ : DestructorBranches k Γ}
    (hgs : ∀ (c : decl.CodataCase hI.inst) (ps'' : List Parameter)
      (S' : Telescope k (Γ.extend decl.varyingParams.length) ps''),
      Ss.get c.j = some ⟨decl.varyingParams.length, ps'', S'⟩ →
      ∃ g₁ g₂, gs₁.get c.i = some ⟨decl.varyingParams.length, ps''.length, c.ps₁.length, g₁⟩ ∧
        gs₂.get c.i = some ⟨decl.varyingParams.length, ps''.length, c.ps₁.length, g₂⟩)
    (hgt : ∀ (c : decl.CodataCase hI.inst) (ps'' : List Parameter)
      (S' : Telescope k (Γ.extend decl.varyingParams.length) ps'')
      (g₁ g₂ : Term k (((Γ.extend decl.varyingParams.length).extend ps''.length).extend
        c.ps₁.length)),
      Ss.get c.j = some ⟨decl.varyingParams.length, ps'', S'⟩ →
      gs₁.get c.i = some ⟨decl.varyingParams.length, ps''.length, c.ps₁.length, g₁⟩ →
      gs₂.get c.i = some ⟨decl.varyingParams.length, ps''.length, c.ps₁.length, g₂⟩ →
      ValidEqTerm sig ι (hI.corecContext ctx c r as Ss gs₁ S')
        g₁ g₂
        (hI.corecType c r as Ss gs₁ ps''))
    (η : Fin k → Nat) :
    CorecBranchesEqValid sig ι (ctx.atLevels η) decl qs
      (ls.map (Level.atLevels η)) ps (hI.atLevels η)
      (as.atLevels η) r (Ss.substLevels fun i => .ofNat (η i))
      (gs₁.substLevels fun i => .ofNat (η i)) (gs₂.substLevels fun i => .ofNat (η i)) := by
  refine ⟨fun c ps'' S' hSj => ?_, fun c ps'' S' g₁ g₂ hSj hg₁ hg₂ => ?_⟩
  · obtain ⟨S₀, hS₀, rfl⟩ := States.get_substLevels _ hSj
    obtain ⟨g₁, g₂, hg₁, hg₂⟩ := hgs c ps'' S₀ hS₀
    exact ⟨_, _, DestructorBranches.get_substLevels_of _ hg₁,
      DestructorBranches.get_substLevels_of _ hg₂⟩
  · obtain ⟨S₀, hS₀, rfl⟩ := States.get_substLevels _ hSj
    obtain ⟨g₁₀, hg₁₀, rfl⟩ := DestructorBranches.get_substLevels _ hg₁
    obtain ⟨g₂₀, hg₂₀, rfl⟩ := DestructorBranches.get_substLevels _ hg₂
    have hb := hgt c ps'' S₀ g₁₀ g₂₀ hS₀ hg₁₀ hg₂₀ η
    simp only [Context.atLevels, Term.atLevels] at hb
    rw [hI.corecContext_substLevels, hI.corecType_substLevels] at hb
    exact hb

theorem ValidRecursorPremises.atLevels {sig : Signature} {ι : Interpretation} {k : Nat}
    {Γ : Scope} {ctx : Context k Γ} {decl : TypeDeclaration} {qs : List Quality}
    {ls : List (Level k)} {ps : List Grade} {hI : decl.AsMany qs ls ps}
    {as : InstanceArgs k Γ decl.scope} {Cs : Motives k Γ}
    {us : Branches k Γ} {κ : Universe k} (η : Fin k → Nat)
    (hCs : ∀ j T', decl.dataTypes[j]? = some T' →
      ∃ C', Cs.get j = some ⟨decl.varyingParams.length, C'⟩)
    (hCt : ∀ j T' C', decl.dataTypes[j]? = some T' →
      Cs.get j = some ⟨decl.varyingParams.length, C'⟩ →
      ValidTermΓ sig ι ((hI.motiveContext ctx as T'.name).atLevels η) (C'.atLevels η)
        ((Term.sort κ).atLevels η))
    (hus : ∀ c : decl.DataCase,
      ∃ u, us.get c.i = some ⟨decl.varyingParams.length, (c.con.params hI.inst).length,
        (c.con.nestResultParams hI.inst decl.names).length, u⟩) :
    ValidRecursorPremises sig ι (ctx.atLevels η) decl qs (ls.map (Level.atLevels η)) ps
      (hI.atLevels η) (as.atLevels η) (Cs.atLevels η) (us.atLevels η)
      (κ.atLevels η) where
  motives j T' hj := let ⟨_, hC'⟩ := hCs j T' hj; ⟨_, Motives.get_substLevels_of _ hC'⟩
  motives_valid j T' C' hj hC' := by
    obtain ⟨C₀, hC₀, rfl⟩ := Motives.get_substLevels _ hC'
    have hCv := hCt j T' C₀ hj hC₀
    simp only [Context.atLevels, Term.atLevels, Term.substLevels] at hCv
    rw [hI.motiveContext_substLevels] at hCv
    exact hCv
  branches c := let ⟨_, hu⟩ := hus c; ⟨_, Branches.get_substLevels_of _ hu⟩

theorem CorecBranchesValid.atLevels {sig : Signature} {ι : Interpretation} {k : Nat}
    {Γ : Scope} {ctx : Context k Γ} {decl : TypeDeclaration} {qs : List Quality}
    {ls : List (Level k)} {ps : List Grade} (hI : decl.AsMany qs ls ps)
    {as : InstanceArgs k Γ decl.scope}
    {r : Grade} {Ss : States k Γ} {gs : DestructorBranches k Γ}
    (hgs : ∀ (c : decl.CodataCase hI.inst) (ps'' : List Parameter)
      (S' : Telescope k (Γ.extend decl.varyingParams.length) ps''),
      Ss.get c.j = some ⟨decl.varyingParams.length, ps'', S'⟩ →
      ∃ g, gs.get c.i = some ⟨decl.varyingParams.length, ps''.length, c.ps₁.length, g⟩)
    (hgt : ∀ (c : decl.CodataCase hI.inst) (ps'' : List Parameter)
      (S' : Telescope k (Γ.extend decl.varyingParams.length) ps'')
      (g : Term k (((Γ.extend decl.varyingParams.length).extend ps''.length).extend
        c.ps₁.length)),
      Ss.get c.j = some ⟨decl.varyingParams.length, ps'', S'⟩ →
      gs.get c.i = some ⟨decl.varyingParams.length, ps''.length, c.ps₁.length, g⟩ →
      ValidTerm sig ι (hI.corecContext ctx c r as Ss gs S') g
        (hI.corecType c r as Ss gs ps''))
    (η : Fin k → Nat) :
    CorecBranchesValid sig ι (ctx.atLevels η) decl qs
      (ls.map (Level.atLevels η)) ps (hI.atLevels η)
      (as.atLevels η) r (Ss.substLevels fun i => .ofNat (η i))
      (gs.substLevels fun i => .ofNat (η i)) :=
  CorecBranchesEqValid.atLevels hI
    (fun c ps'' S' hSj =>
      have ⟨g, hg⟩ := hgs c ps'' S' hSj
      ⟨g, g, hg, hg⟩)
    (fun c ps'' S' g₁ g₂ hSj hg₁ hg₂ => by
      cases DestructorBranches.get_inj hg₁ hg₂
      exact hgt c ps'' S' g₁ hSj hg₁) η

/-- The result of each destructor of a block of a well-formed signature has a resumption at its
nesting, in a signature that has its entries, at any closed substitution of its variables, as the
meaning of the corecursor asks. -/
theorem Signature.HasCodataType.resumedIn {sig sigT : Signature} {ι : Interpretation}
    (hsig : WfSig sigT) (hsub : ∀ e ∈ sigT, e ∈ sig) {D : Name} {decl : TypeDeclaration}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sigT.HasCodataType D decl T) {qs : List Quality} {ps : List Grade}
    {ls : List (Level 0)} (hI : decl.AsMany qs ls ps) (hadm : decl.constraint hI.inst)
    (r : Grade) :
    decl.Resumes (sig.interpret ι) hI r :=
  fun {_ _} hj {_ _ _ _ _ _ _ _ ψ} hpos φ Ss gs t =>
  have ⟨w, hw⟩ := (Signature.HasCodataType.resumable (names := decl.names) (r := r) (qs := qs)
    (ls := ls) (ps := ps) (κ := hI.sort) (χ := ψ.constant.getD .unrestrictedUnrestricted) hsig
    ⟨h.1, List.mem_of_getElem? hj, rfl⟩ hI.toAsMany hadm hpos hI.levelSubst φ).exists Ss gs t
  ⟨w, hw.ofTypeDeclarations fun _ he => List.mem_map_of_mem (f := Entry.interpret ι) (hsub _ he)⟩

/-- Each map of a codata type of a well-formed signature has its second pass, since the result of
each destructor of the type is resumable. -/
theorem WfSig.secondPasses {sig : Signature} (hwf : WfSig sig) (ι : Interpretation) :
    (sig.interpret ι).SecondPasses := by
  intro decl hdecl qs ls ps hI hadm j T' hj d p q ς ps₁ Ξ Θ B ψ hpos φ Ss gs t
  obtain ⟨e, he, hdecl⟩ := List.mem_map.1 hdecl
  cases e with
  | typeDeclaration =>
    cases hdecl
    have ⟨w, hw⟩ := (Signature.HasCodataType.resumable (names := decl.names) (r := Grade.one)
      (qs := qs) (ls := ls) (ps := ps) (κ := hI.sort)
      (χ := ψ.constant.getD .unrestrictedUnrestricted) hwf
      ⟨he, List.mem_of_getElem? hj, rfl⟩ hI.toAsMany hadm hpos hI.levelSubst φ).exists Ss gs t
    exact ⟨w, hw.ofTypeDeclarations fun _ he => List.mem_map_of_mem (f := Entry.interpret ι) he⟩
  | _ => cases hdecl

/-- A well-formed signature gives what the soundness of the recursive results reads. -/
theorem WfSig.liftingPremises {sig : Signature} (hwf : WfSig sig) (ι : Interpretation) :
    LiftingPremises sig ι where
  distinct := hwf.distinct
  order := hwf.liftsInOrder
  second := hwf.secondPasses ι
  resumes h _ _ _ hI hadm r := h.resumedIn hwf (fun _ he => he) hI hadm r

/-- Its counterpart in ADE is for the judgments in a context.

ADE: [`fundamental`][ADE], in `Definition/LogicalRelation/Fundamental.agda`. -/
theorem soundnessIn : SoundnessIn := by
  suffices H : Derivations.Conclusion
      (wfConstantDefinition := fun sig d _ => ∀ {ι sigM}, WfSig sigM →
        sigM.ValidEntries ι sig → ValidConstantDefinition sigM ι d)
      (wfCtx := fun sig {k Γ} ctx _ => ∀ {ι sigM}, WfSig sigM →
        sigM.ValidEntries ι sig → ValidCtx sigM ι ctx)
      (wfType := fun sig {k Γ} ctx A _ => ∀ {ι sigM}, WfSig sigM →
        sigM.ValidEntries ι sig → ValidType sigM ι ctx A)
      (eqType := fun sig {k Γ} ctx A B _ => ∀ {ι sigM}, WfSig sigM →
        sigM.ValidEntries ι sig → ValidEqType sigM ι ctx A B)
      (hasType := fun sig {k Γ} ctx t A _ => ∀ {ι sigM}, WfSig sigM →
        sigM.ValidEntries ι sig → ValidTerm sigM ι ctx t A)
      (eqTerm := fun sig {k Γ} ctx t u A _ => ∀ {ι sigM}, WfSig sigM →
        sigM.ValidEntries ι sig → ValidEqTerm sigM ι ctx t u A)
      (hasArgs := fun sig {k Γ ps} ctx ts Θ _ => ∀ {ι sigM}, WfSig sigM →
        sigM.ValidEntries ι sig → ValidArgs sigM ι ctx ts Θ)
      (eqArgs := fun sig {k Γ ps} ctx ts us Θ _ => ∀ {ι sigM}, WfSig sigM →
        sigM.ValidEntries ι sig → ValidEqArgs sigM ι ctx ts us Θ)
      (hasInstanceArgs := fun sig {k Γ Δ} ctx as params _ => ∀ {ι sigM}, WfSig sigM →
        sigM.ValidEntries ι sig → ValidInstanceArgs sigM ι ctx as params)
      (eqInstanceArgs := fun sig {k Γ Δ} ctx as₁ as₂ params _ => ∀ {ι sigM}, WfSig sigM →
        sigM.ValidEntries ι sig → ValidEqInstanceArgs sigM ι ctx as₁ as₂ params)
      (wfTelescope := fun sig {k Γ ps} ctx Θ κ _ => ∀ {ι sigM}, WfSig sigM →
        sigM.ValidEntries ι sig → ValidTelescope sigM ι ctx Θ κ)
      (wfTelescopeSorts := fun sig {k Γ ps} ctx Θ κs l _ => ∀ {ι sigM}, WfSig sigM →
        sigM.ValidEntries ι sig → ValidTelescopeSorts sigM ι ctx Θ κs l)
      (eqTelescope := fun sig {k Γ ps} ctx Θ₁ Θ₂ κ _ => ∀ {ι sigM}, WfSig sigM →
        sigM.ValidEntries ι sig → ValidEqTelescope sigM ι ctx Θ₁ Θ₂ κ) from
    ⟨fun hwf hι h => H.wfConstantDefinition h hwf hι,
      fun hwf hι h => H.wfCtx h hwf hι, fun hwf hι h => H.wfType h hwf hι,
      fun hwf hι h => H.eqType h hwf hι, fun hwf hι h => H.hasType h hwf hι,
      fun hwf hι h => H.eqTerm h hwf hι, fun hwf hι h => H.hasArgs h hwf hι,
      fun hwf hι h => H.eqArgs h hwf hι,
      fun hwf hι h => H.hasInstanceArgs h hwf hι,
      fun hwf hι h => H.eqInstanceArgs h hwf hι,
      fun hwf hι h => H.wfTelescope h hwf hι,
      fun hwf hι h => H.wfTelescopeSorts h hwf hι,
      fun hwf hι h => H.eqTelescope h hwf hι⟩
  apply Derivations.induction
  case wfConstantDefinition_intro =>
    exact fun hA ht hA_ih ht_ih => fun hwf hι =>
      ValidConstantDefinition.intro fun inst => ht_ih inst hwf hι
  case wfCtx_empty =>
    intro sig k h h_ih ι sigM hwf hι
    exact fun _ => by
      show ValidCtx₀ sigM ι .empty
      rw [ValidCtx₀]
      exact hwf.distinct
  case wfCtx_var =>
    exact fun h h_ih => fun hwf hι => fun η =>
      (validCtx₀_var _ _).2 (h_ih hwf hι η)
  case wfCtx_secondOrder =>
    refine fun h h_ih => fun hwf hι => ?_
    exact fun η => by
      have hA := h_ih hwf hι η
      simp only [Context.atLevels, Context.substLevels_append] at hA
      exact (validCtx₀_secondOrder _ _ _ _).2 hA
  case wfType_univType =>
    exact fun h h_ih => fun hwf hι => fun η =>
      ValidEqTermΓ.univType (h_ih hwf hι η)
  case wfType_propType =>
    exact fun h h_ih => fun hwf hι => fun η =>
      ValidEqTermΓ.propType (h_ih hwf hι η)
  case eqType_refl => exact fun h h_ih => fun hwf hι => h_ih hwf hι
  case eqType_symm => exact fun h h_ih => fun hwf hι => fun η => (h_ih hwf hι η).symm
  case eqType_trans =>
    exact fun h₁ h₂ h₁_ih h₂_ih => fun hwf hι => fun η =>
      (h₁_ih hwf hι η).trans (h₂_ih hwf hι η)
  case eqType_univType =>
    exact fun h h_ih => fun hwf hι => fun η =>
      ValidEqTermΓ.univType (h_ih hwf hι η)
  case eqType_propType =>
    exact fun h h_ih => fun hwf hι => fun η =>
      ValidEqTermΓ.propType (h_ih hwf hι η)
  case hasType_var =>
    exact fun hctx hx hctx_ih => fun hwf hι => fun η =>
      ValidTermΓ.var (hctx_ih hwf hι η) (hx.substLevels _)
  case hasType_secondOrder =>
    refine fun hX hts hts_ih => fun hwf hι => ?_
    exact fun η => by
      have hts' := hts_ih hwf hι η
      simp only [Term.atLevels, Term.substLevels_instantiate]
      exact ValidEqTermΓ.secondOrder hts'.1 (hX.substLevels _) hts'
  case hasType_const =>
    intro sig k Γ ctx f j k' g m p A κ qs ls ps hctx h hqp hl hctx_ih ι sigM hwf hι
    exact fun η => by
      have hl' := Level.length_atLevels (ls := ls) η hl
      have hc := ValidTermΓ.const (hctx_ih hwf hι η) hι h hqp hl'
      rw [List.getFin_map] at hc
      simp only [Term.atLevels, Signature.instanceType_substLevels]
      exact hc
  case hasType_univ =>
    refine fun hctx hctx_ih => fun hwf hι => ?_
    exact fun η =>
      ValidEqTermΓ.sort (q := .type) (hctx_ih hwf hι η) (Level.equivalence.refl _)
  case hasType_prop =>
    refine fun hctx hctx_ih => fun hwf hι => ?_
    exact fun η =>
      ValidEqTermΓ.sort (q := .prop) (hctx_ih hwf hι η) (Level.equivalence.refl _)
  case hasType_inst =>
    intro sig k Γ ctx decl D qs ls ps as h hI hadm has has_ih ι sigM hwf hι
    exact fun η => by
      have hI' := hI.atLevels η
      have has' := (has_ih hwf hι).atLevels hI η
      have hc := ValidEqTermΓ.inst hι h hI' hI' hadm has'
        fun _ => Level.equivalence.refl _
      simp only [TypeDeclaration.AsMany.sort, TypeDeclaration.sortAt, hI.levelSubst_atLevels] at hc
      simp only [Term.atLevels, Term.substLevels, TypeDeclaration.AsMany.sort,
        TypeDeclaration.sortAt, Universe.substLevels_substLevels]
      exact hc
  case hasType_equality =>
    refine fun hA ht hu hA_ih ht_ih hu_ih => fun hwf hι => ?_
    exact fun η =>
      ValidEqTermΓ.equality (hA_ih hwf hι η) (ht_ih hwf hι η)
        (hu_ih hwf hι η) (Level.equivalence.refl _)
  case hasType_reflProof =>
    refine fun hA ht hA_ih ht_ih => fun hwf hι => ?_
    exact fun η =>
      ValidTermΓ.reflProof (hA_ih hwf hι η) (ht_ih hwf hι η)
  case hasType_transp =>
    intro sig k Γ ctx s l κ A t₁ t₂ t u C hA ht₁ ht₂ hC ht hu hA_ih ht₁_ih ht₂_ih hC_ih ht_ih hu_ih
      ι sigM hwf hι
    exact fun η => by
      have hu' := hu_ih hwf hι η
      simp only [Term.atLevels] at hu' ⊢
      rw [Term.substLevels_subst₀_single] at hu'
      rw [Term.substLevels_subst₀_single]
      exact ValidEqTermΓ.transp hwf.positions (hA_ih hwf hι η) (ht₁_ih hwf hι η)
        (ht₂_ih hwf hι η) (hC_ih hwf hι η) (ht_ih hwf hι η) hu'
  case hasType_propExt =>
    refine fun hA hB ht hu hA_ih hB_ih ht_ih hu_ih => fun hwf hι => ?_
    exact fun η => by
      have ht' := ht_ih hwf hι η
      have hu' := hu_ih hwf hι η
      simp only [Term.atLevels, Term.substLevels_rename] at ht' hu'
      exact ValidTermΓ.propExt (hA_ih hwf hι η) (hB_ih hwf hι η) ht' hu'
  case hasType_projField =>
    intro sig k Γ ctx decl D T con qs ls₁ ls₂ ps as₁ as₂ l t i κ h hc hI₁ hI₂ hadm has₁ has₂ hl₁ hl₂
      ht hκ hκi A₁ A₂ hA₁ hA₂ ts hts has₁_ih has₂_ih ht_ih hts_ih ι sigM hwf hι
    exact fun η => by
      let L : Fin k → Level 0 := fun i => .ofNat (η i)
      have hΘ {ls : List (Level k)} (hI : decl.AsMany qs ls ps) (as : InstanceArgs k Γ decl.scope) :
          (con.fieldsAt hI.inst hI.levelSubst as).substLevels L =
            con.fieldsAt hI.inst (hI.substLevels L).levelSubst (as.substLevels L) := by
        rw [Constructor.fieldsAt_substLevels, ← Level.getFin_map_subst L ls hI.levels]
      have hs {ls : List (Level k)} (hI : decl.AsMany qs ls ps) :
          (con.sortsAt hI.inst hI.levelSubst).map (Universe.substLevels L) =
            con.sortsAt hI.inst (hI.substLevels L).levelSubst := by
        rw [Constructor.sortsAt_substLevels, ← Level.getFin_map_subst L ls hI.levels]
      have hts' := hts_ih hwf hι η
      simp only [Telescope.atLevels] at hts'
      rw [← Telescope.before_substLevels, hΘ hI₁] at hts'
      show ValidTermΓ sigM ι (ctx.substLevels L) (Term.substLevels L _) (Term.substLevels L _)
      simp only [Term.substLevels, Term.substLevels_instantiate,
        Args.castFields_substLevels, ← Telescope.before_substLevels, hΘ, List.map_take, hs]
      have hκ' : (con.sortsAt hI₁.inst (hI₁.substLevels L).levelSubst)[i]? =
          some (κ.substLevels L) := by
        rw [← hs hI₁, List.getElem?_map, hκi]; rfl
      have hA₁' : (con.fieldsAt hI₁.inst (hI₁.substLevels L).levelSubst (as₁.substLevels L)).entry
          i = some (A₁.substLevels L) := by
        rw [← hΘ hI₁, Telescope.entry_substLevels, hA₁]; rfl
      have hA₂' : (con.fieldsAt hI₂.inst (hI₂.substLevels L).levelSubst (as₂.substLevels L)).entry
          i = some (A₂.substLevels L) := by
        rw [← hΘ hI₂, Telescope.entry_substLevels, hA₂]; rfl
      exact ValidTermΓ.projField hι hwf.positions h hc (hI₁.substLevels L) (hI₂.substLevels L) hadm
        ((has₁_ih hwf hι).atLevels hI₁ η) ((has₂_ih hwf hι).atLevels hI₂ η)
        (hI₁.sort_substLevels L ▸ hl₁.substLevels L) (hI₂.sort_substLevels L ▸ hl₂.substLevels L)
        (ht_ih hwf hι η) hκ' hA₁' hA₂' hts' _
  case hasType_projArgument =>
    intro sig k Γ ctx decl D T qs ls₁ ls₂ ps as₁ as₂ l t u u' d p q ς ps' Ξ Θ B ψ i κ h hI₁ hI₂ hadm
      has₁ has₂ hl₁ hl₂ hd ht hu hu' hκ hκi A₁ A₂ hA₁ hA₂ ts hts has₁_ih has₂_ih ht_ih hu_ih hts_ih
      ι sigM hwf hι
    exact fun η => by
      let L : Fin k → Level 0 := fun i => .ofNat (η i)
      have hts' := hts_ih hwf hι η
      simp only [Telescope.atLevels] at hts'
      rw [← Telescope.before_substLevels, hd.argumentsAt_substLevels] at hts'
      simp only [Term.atLevels, Term.substLevels, Term.substLevels_instantiate,
        Args.castArguments_substLevels, ← Telescope.before_substLevels, List.map_take,
        hd.argumentSortsAt_substLevels]
      rw [hd.argumentsAt_substLevels, hd.argumentsAt_substLevels]
      have hκ' : (hd.argumentSortsAt (hI₁.substLevels L))[i]? = some (κ.substLevels L) := by
        rw [← hd.argumentSortsAt_substLevels L hI₁, List.getElem?_map, hκi]; rfl
      have hA₁' : (hd.argumentsAt D (hI₁.substLevels L) (as₁.substLevels L)
          (u.substLevels L)).entry i = some (A₁.substLevels L) := by
        rw [← hd.argumentsAt_substLevels L D hI₁, Telescope.entry_substLevels, hA₁]; rfl
      have hA₂' : (hd.argumentsAt D (hI₂.substLevels L) (as₂.substLevels L)
          (u'.substLevels L)).entry i = some (A₂.substLevels L) := by
        rw [← hd.argumentsAt_substLevels L D hI₂, Telescope.entry_substLevels, hA₂]; rfl
      exact ValidTermΓ.projArgument hι hwf.positions h (hI₁.substLevels L) (hI₂.substLevels L)
        hadm hd
        ((has₁_ih hwf hι).atLevels hI₁ η) ((has₂_ih hwf hι).atLevels hI₂ η)
        (hI₁.sort_substLevels L ▸ hl₁.substLevels L) (hI₂.sort_substLevels L ▸ hl₂.substLevels L)
        (ht_ih hwf hι η) (hu_ih hwf hι η) (congrArg (Term.substLevels L) hu')
        hκ' hA₁' hA₂' hts' _
  case hasType_projResult =>
    intro sig k Γ ctx decl D T qs ls₁ ls₂ ps as₁ as₂ l t u u' d p q ς ps' Ξ Θ B ψ h hI₁ hI₂ hadm
      has₁ has₂ hl₁ hl₂ hd ht hu hu' hκ hκB ts hts has₁_ih has₂_ih ht_ih hu_ih hts_ih ι sigM hwf hι
    exact fun η => by
      let L : Fin k → Level 0 := fun i => .ofNat (η i)
      have hts' := hts_ih hwf hι η
      simp only [Telescope.atLevels] at hts'
      rw [hd.argumentsAt_substLevels] at hts'
      have hlB : ((hd.sortAt hI₁).level.succ).subst L =
          (hd.sortAt (hI₁.substLevels L)).level.succ :=
        congrArg (fun κ => κ.level.succ) (hd.sortAt_substLevels L hI₁)
      simp only [Term.atLevels, Term.substLevels, Term.substLevels_instantiate,
        Args.castArguments_substLevels, hd.argumentSortsAt_substLevels, hd.sortAt_substLevels]
      rw [hlB, hd.argumentsAt_substLevels, hd.argumentsAt_substLevels, hd.resultAt_substLevels,
        hd.resultAt_substLevels]
      exact ValidTermΓ.projResult hι hwf.positions h (hI₁.substLevels L) (hI₂.substLevels L) hadm hd
        ((has₁_ih hwf hι).atLevels hI₁ η) ((has₂_ih hwf hι).atLevels hI₂ η)
        (hI₁.sort_substLevels L ▸ hl₁.substLevels L) (hI₂.sort_substLevels L ▸ hl₂.substLevels L)
        (ht_ih hwf hι η) (hu_ih hwf hι η) (congrArg (Term.substLevels L) hu') hts' _
  case hasType_coind =>
    intro sig k Γ ctx decl D T qs ls ps as l' t₁ t₂ t As gs h' A κs h hI hadm hpre has hh
      hA hAl hAt ht₁ ht₂ ht hΘt hgl hgs hgsB hBt hBt₂ hgt hgtB hgr hgrB has_ih hAt_ih ht₁_ih
      ht₂_ih ht_ih hΘt_ih hBt_ih hBt₂_ih hgt_ih hgtB_ih hgr_ih hgrB_ih ι sigM hwf hι
    exact fun η => by
      let L : Fin k → Level 0 := fun i => .ofNat (η i)
      have hI' := hI.atLevels η
      have has' := (has_ih hwf hι).atLevels hI η
      have hsort := congrArg Universe.level
        (Universe.substLevels_substLevels_getFin L (decl.sort hI.inst) ls hI.levels)
      -- The notations of the rule at a case, at the levels `L`.
      have eΘ := fun c => hI.coindTelescope_substLevels L c as
      have eB := fun c => hI.coindResult_substLevels L c as
      have eo := fun c => hI.coindObservation_substLevels L c as
      have cast : ∀ {Ψ : Scope} {c c' : Context 0 Ψ} {t t' B B' : Term 0 Ψ},
          ValidTermΓ sigM ι c t B → c = c' → t = t' → B = B' → ValidTermΓ sigM ι c' t' B' :=
        fun h e₀ e₁ e₂ => e₀ ▸ e₁ ▸ e₂ ▸ h
      simp only [Term.atLevels]
      rw [Term.substLevels, show hI.sort.level.subst L = _ from hsort]
      refine ValidTermΓ.coind (l' := l'.atLevels η) (κs := fun i => (κs i).atLevels η)
        hι hwf.positions h hI' hadm ?_ has' hh (Terms.get_substLevels_of L hA)
        ((Terms.length_substLevels L As).trans hAl) ?_
        (ht₁_ih hwf hι η) (ht₂_ih hwf hι η) ?_ ?_
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rintro ⟨c, hne⟩
        exact hpre ⟨c, fun e => hne ((eΘ c _).symm.trans ((congrArg _ e).trans (eΘ c _)))⟩
      · intro j T' A' hj hA'
        obtain ⟨A₀, hA₀, rfl⟩ := Terms.get_substLevels L hA'
        have ih := hAt_ih j T' A₀ hj hA₀ hwf hι η
        simp only [Context.atLevels, Term.atLevels, hI.coindContext_substLevels] at ih
        exact ih
      · have ih := ht_ih hwf hι η
        simp only [Term.atLevels] at ih
        rw [Term.relationAt_substLevels, ← InstanceArgs.varying_substLevels] at ih
        exact ih
      · intro c hne
        have ih := hΘt_ih c
          (fun e => hne ((eΘ c _).symm.trans ((congrArg _ e).trans (eΘ c _)))) hwf hι η
        rw [show (Universe.atLevels η : Universe k → Universe 0) = Universe.substLevels L from rfl]
          at ih
        simp only [Context.atLevels, Telescope.atLevels, Level.atLevels, Telescope.packLevel_subst,
          hI.coindContext_substLevels, hI.coindSorts_substLevels] at ih
        exact (eΘ c _) ▸ ih
      all_goals intro b'; induction b' using CoindBranchAt.substLevels_cases with | h b => ?_
      · intro he
        obtain ⟨g, hg⟩ := hgs b ((hI.coindResult_rename_substLevels_iff L b.c as b.cb).1 he)
        exact ⟨_, DestructorBranches.get_substLevels_of L hg⟩
      · intro hne
        obtain ⟨g, hg⟩ := hgsB b fun e =>
          hne ((hI.coindResult_rename_substLevels_iff L b.c as b.cb).2 e)
        exact ⟨_, DestructorBranches.get_substLevels_of L hg⟩
      · intro hn
        exact cast (hBt_ih b hn hwf hι η) rfl
          ((Term.substLevels_rename _ _ _).trans (congrArg (Term.rename _) (eB b.c _))) rfl
      · intro hn hne
        exact cast (hBt₂_ih b hn (fun e =>
            hne ((hI.coindResult_rename_substLevels_iff L b.c as b.cb).2 e)) hwf hι η) rfl
          ((Term.substLevels_rename _ _ _).trans (congrArg (Term.rename _) (eB b.c _))) rfl
      · intro g hn heq hg
        obtain ⟨g₀, hg₀, rfl⟩ := DestructorBranches.get_substLevels L hg
        have ih := hgt_ih b g₀ hn ((hI.coindResult_rename_substLevels_iff L b.c as b.cb).1 heq)
          hg₀ hwf hι η
        exact cast ih rfl (Term.substLevels_rename _ _ _)
          ((b.cb.obsEq_substLevels L _ _ _ _).trans (congr (congr (congrArg
            (CoindBranch.obsEq _ _) (eB b.c _)) (eo b.c _)) (eo b.c _)))
      · intro g hn hne hg
        obtain ⟨g₀, hg₀, rfl⟩ := DestructorBranches.get_substLevels L hg
        have ih := hgtB_ih b g₀ hn (fun e =>
          hne ((hI.coindResult_rename_substLevels_iff L b.c as b.cb).2 e)) hg₀ hwf hι η
        exact cast ih (congrArg (Context.var _) ((b.cb.resultEq_substLevels L _ _ _).trans
            (congr (congrArg (CoindBranch.resultEq _ _) (eB b.c _)) (eB b.c _))))
          (Term.substLevels_rename _ _ _)
          ((b.cb.castEq_substLevels L _ _ _ _ _).trans (congr (congr (congr (congrArg
            (CoindBranch.castEq _ _) (eB b.c _)) (eB b.c _)) (eo b.c _)) (eo b.c _)))
      · intro D' j' A'' qsR lsR psR asR g hn hj' hA'' hR he hg
        obtain ⟨A₀', hA₀', rfl⟩ := Terms.get_substLevels L hA''
        obtain ⟨g₀, hg₀, rfl⟩ := DestructorBranches.get_substLevels L hg
        obtain ⟨lsR₀, asR₀, hR₀, rfl, rfl⟩ := Term.eq_inst_of_substLevels ((eB b.c .zero).trans hR)
        have ih := hgr_ih b D' j' A₀' qsR lsR₀ psR asR₀ g₀ hn hj' hA₀' hR₀
          ((hI.coindResult_rename_substLevels_iff L b.c as b.cb).1 he) hg₀ hwf hι η
        exact cast ih rfl (Term.substLevels_rename _ _ _) (by
          simp only [Term.atLevels]
          erw [CoindBranch.relAt_substLevels, InstanceArgs.varying_substLevels, eo, eo]
          rfl)
      · intro D' j' A'' qsR lsR psR asR g hn hj' hA'' hR hne hg
        obtain ⟨A₀', hA₀', rfl⟩ := Terms.get_substLevels L hA''
        obtain ⟨g₀, hg₀, rfl⟩ := DestructorBranches.get_substLevels L hg
        obtain ⟨lsR₀, asR₀, hR₀, rfl, rfl⟩ := Term.eq_inst_of_substLevels ((eB b.c .zero).trans hR)
        have ih := hgrB_ih b D' j' A₀' qsR lsR₀ psR asR₀ g₀ hn hj' hA₀' hR₀ (fun e =>
          hne ((hI.coindResult_rename_substLevels_iff L b.c as b.cb).2 e)) hg₀ hwf hι η
        exact cast ih (by
            simp only [Context.atLevels]
            erw [show ∀ (c : Context k _) (X : Term k _),
                (c.var X).substLevels L = (c.substLevels L).var (X.substLevels L) from
                  fun _ _ => rfl, CoindBranch.resultEq_substLevels,
              Universe.substLevels_substLevels_getFin, eB, eB]
            rfl)
          (Term.substLevels_rename _ _ _) (by
            simp only [Term.atLevels]
            erw [CoindBranch.castRel_substLevels, Universe.substLevels_substLevels_getFin,
              InstanceArgs.varying_substLevels, eB, eB, eo, eo]
            rfl)
  case hasType_ctor =>
    intro sig k Γ ctx decl D T con qs ls ps as h hc hI hadm has ts hts has_ih hts_ih ι sigM
      hwf hι
    exact fun η => by
      have hI' := hI.atLevels η
      have has' := (has_ih hwf hι).atLevels hI η
      have hts' := hts_ih hwf hι η
      simp only [Telescope.atLevels, Constructor.fieldsAt_substLevels] at hts'
      have hc' := ValidEqTermΓ.ctor hι h hc hI' hI' hadm has'
        (fun _ => Level.equivalence.refl _) (by rw [hI.levelSubst_atLevels]; exact hts')
      simp only [Term.atLevels, Term.substLevels, ← Args.terms_substLevels]
      exact hc'
  case hasType_recursor =>
    intro sig k Γ ctx decl D T qs ls ps as r ς χ t Cs us κ h' C h hI hadm has ht hh hC hCl hCs
      hCt hul hus Rs hRs hut hκ has_ih ht_ih hCt_ih hut_ih ι sigM hwf hι
    exact fun η => by
      let L : Fin k → Level 0 := fun i => .ofNat (η i)
      have hI' := hI.atLevels η
      have has' := (has_ih hwf hι).atLevels hI η
      have ht' := ht_ih hwf hι η
      rw [Term.atLevels_inst] at ht'
      simp only [Term.atLevels]
      rw [Term.motiveAt_substLevels, ← InstanceArgs.varying_substLevels]
      simp only [Term.substLevels]
      exact ValidEqTermΓ.recursor (Rs₁ := fun con => (Rs con).substLevels L)
        (Rs₂ := fun con => (Rs con).substLevels L) hι (hwf.liftingPremises ι) h hI' hI'
        (Level.ListEquiv.refl _) hadm
        has' ht' hh
        (Motives.get_substLevels_of _ hC)
        (ValidRecursorPremises.atLevels η hCs
          (fun j T' C' hj hC' => hCt_ih j T' C' hj hC' hwf hι η) hus)
        (fun j T' hj => let ⟨_, hC'⟩ := hCs j T' hj; ⟨_, Motives.get_substLevels_of _ hC'⟩)
        (fun c =>
          let ⟨_, hu⟩ := hus c; ⟨_, Branches.get_substLevels_of _ hu⟩)
        (Constructor.ResultTypes.forall_substLevels_ofTypeDeclarations
          (fun _ he => (hι _ he).1) _ hRs)
        (Constructor.ResultTypes.forall_substLevels_ofTypeDeclarations
          (fun _ he => (hι _ he).1) _ hRs)
        (fun c C' u₁ u₂ hC' hu₁ hu₂ => by
          obtain ⟨C₀, hC₀, rfl⟩ := Motives.get_substLevels _ hC'
          obtain ⟨u₀, hu₀, rfl⟩ := Branches.get_substLevels _ hu₁
          obtain ⟨u₀', hu₀', rfl⟩ := Branches.get_substLevels _ hu₂
          cases Branches.get_inj hu₀ hu₀'
          have hb := hut_ih c C₀ u₀ hC₀ hu₀ hwf hι η
          simp only [Context.atLevels, Term.atLevels] at hb
          rw [hI.branchContext_substLevels, hI.branchType_substLevels] at hb
          exact hb)
        hκ
  case hasType_obs =>
    intro sig k Γ ctx decl D T qs ls ps as t d p q ς ps' Ξ Θ B ψ bs h hI hadm hd has ht hbs
      has_ih ht_ih hbs_ih ι sigM hwf hι
    exact fun η => by
      have hI' := hI.atLevels η
      have has' := (has_ih hwf hι).atLevels hI η
      have ht' := ht_ih hwf hι η
      rw [Term.atLevels_inst] at ht'
      have hbs' := hbs_ih hwf hι η
      have hcl := fun {a} (x : Var Ξ a) =>
        hd.obsSubstOf_substLevels (fun i => (.ofNat (η i) : Level 0)) D qs ls ps as t x
      simp only [Telescope.atLevels, Telescope.substLevels_subst_of hcl,
        Telescope.substLevels_substLevels] at hbs'
      have hc := ValidEqTermΓ.obs hι h hI' hI' hadm hd has'
        (fun _ => Level.equivalence.refl _) ht' (by rw [hI.levelSubst_atLevels]; exact hbs')
      simp only [hI.levelSubst_atLevels] at hc
      simp only [Term.atLevels, Term.substLevels_instantiate,
        Term.substLevels_subst_of (Subst.liftN_substLevels_of _ hcl), Term.substLevels_substLevels,
        Term.substLevels, ← Args.terms_substLevels]
      exact hc
  case hasType_corec =>
    intro sig k Γ ctx decl D T qs ls ps as r Ss gs h' ps' S ss h hI hadm hpre hlev has hh hS
      hss hSl hSs hSt hgl hgs hgt has_ih hss_ih hSt_ih hgt_ih ι sigM hwf hι
    exact fun η => by
      have hI' := hI.atLevels η
      have has' := (has_ih hwf hι).atLevels hI η
      have hss' := hss_ih hwf hι η
      simp only [Telescope.atLevels] at hss'
      rw [Telescope.substLevels_subst₀_toSubst₀, ← InstanceArgs.varying_substLevels] at hss'
      simp only [Term.atLevels, Term.substLevels, ← Args.terms_substLevels]
      have hsig := presuppositions.hasInstanceArgs has
      exact ValidTermΓ.corec hι h hI' hadm hpre (h.hasNested_type hsig hI.toAsMany hadm)
        (hwf.secondPasses ι) (h.resumedIn hsig (fun _ he => (hι _ he).1) hI' hadm r) has' hh
        (States.get_substLevels_of _ hS) hss'
        (fun j T' hj =>
          have ⟨ps'', S', hS'⟩ := hSs j T' hj
          ⟨ps'', _, States.get_substLevels_of _ hS'⟩)
        (CorecBranchesValid.atLevels hI hgs
          (fun c ps'' S' g hSj hg =>
            hgt_ih c ps'' S' g hSj hg hwf hι) η)
  case hasType_conv =>
    exact fun ht h ht_ih h_ih => fun hwf hι => fun η =>
      (ht_ih hwf hι η).conv (h_ih hwf hι η)
  case eqTerm_refl => exact fun h h_ih => fun hwf hι => h_ih hwf hι
  case eqTerm_symm => exact fun h h_ih => fun hwf hι => fun η => (h_ih hwf hι η).symm
  case eqTerm_trans =>
    exact fun h₁ h₂ h₁_ih h₂_ih => fun hwf hι => fun η =>
      (h₁_ih hwf hι η).trans (h₂_ih hwf hι η)
  case eqTerm_conv =>
    exact fun h hA h_ih hA_ih => fun hwf hι => fun η =>
      (h_ih hwf hι η).conv (hA_ih hwf hι η)
  case eqTerm_irr =>
    refine fun ht hu hA ht_ih hu_ih hA_ih => fun hwf hι => ?_
    exact fun η =>
      ValidEqTermΓ.irr (ht_ih hwf hι η) (hu_ih hwf hι η) (hA_ih hwf hι η)
  case eqTerm_secondOrder =>
    refine fun hX hts hts_ih => fun hwf hι => ?_
    exact fun η => by
      have hts' := hts_ih hwf hι η
      simp only [Term.atLevels, Term.substLevels_instantiate]
      exact ValidEqTermΓ.secondOrder hts'.1 (hX.substLevels _) hts'
  case eqTerm_delta =>
    intro sig k Γ ctx d qs ls ps hctx h hqp hl hctx_ih ι sigM hwf hι
    exact fun η => by
      have hl' := Level.length_atLevels (ls := ls) η hl
      have hc := ValidEqTermΓ.delta (hctx_ih hwf hι η) hι h hqp hl'
      rw [List.getFin_map] at hc
      simp only [Term.atLevels, Signature.instanceType_substLevels]
      exact hc
  case eqTerm_const =>
    intro sig k Γ ctx f j k' g m p A κ qs ls₁ ls₂ ps hctx h hqp hl₁ hl₂ hls hctx_ih ι sigM hwf
      hι
    exact fun η => by
      have hl₁' := Level.length_atLevels (ls := ls₁) η hl₁
      have hl₂' := Level.length_atLevels (ls := ls₂) η hl₂
      have hc := ValidEqTermΓ.const (hctx_ih hwf hι η) hι h hqp hl₁' hl₂' (by
          rw [List.getFin_map, List.getFin_map]
          exact fun i => Level.subst_equal _ (hls i))
      rw [List.getFin_map] at hc
      simp only [Term.atLevels, Signature.instanceType_substLevels]
      exact hc
  case eqTerm_univ =>
    exact fun hctx hl hctx_ih => fun hwf hι => fun η =>
      ValidEqTermΓ.sort (hctx_ih hwf hι η) (Level.subst_equal _ hl)
  case eqTerm_prop =>
    exact fun hctx hl hctx_ih => fun hwf hι => fun η =>
      ValidEqTermΓ.sort (hctx_ih hwf hι η) (Level.subst_equal _ hl)
  case eqTerm_inst =>
    intro sig k Γ ctx decl D qs ls₁ ls₂ ps as₁ as₂ h hI₁ hI₂ hadm has hls has_ih ι sigM hwf hι
    exact fun η => by
      have hI₁' := hI₁.atLevels η
      have hI₂' := hI₂.atLevels η
      have has' := (has_ih hwf hι).atLevels hI₁ η
      have hc := ValidEqTermΓ.inst hι h hI₁' hI₂' hadm has' (by
          rw [hI₁.levelSubst_atLevels, hI₂.levelSubst_atLevels]
          exact fun i => Level.subst_equal _ (hls i))
      simp only [TypeDeclaration.AsMany.sort, TypeDeclaration.sortAt, hI₁.levelSubst_atLevels] at hc
      simp only [Term.atLevels, Term.substLevels, TypeDeclaration.AsMany.sort,
        TypeDeclaration.sortAt, Universe.substLevels_substLevels]
      exact hc
  case eqTerm_equality =>
    refine fun hA ht hu hl hA_ih ht_ih hu_ih => fun hwf hι => ?_
    exact fun η =>
      ValidEqTermΓ.equality (hA_ih hwf hι η) (ht_ih hwf hι η)
        (hu_ih hwf hι η) (Level.subst_equal _ hl)
  case eqTerm_transp =>
    intro sig k Γ ctx s l κ A A' t₁ t₁' t₂ t₂' t t' u u' C C' hA ht₁ ht₂ hC ht hu hA_ih ht₁_ih
      ht₂_ih hC_ih ht_ih hu_ih ι sigM hwf hι
    exact fun η => by
      have hu' := hu_ih hwf hι η
      simp only [Term.atLevels] at hu' ⊢
      rw [Term.substLevels_subst₀_single] at hu'
      rw [Term.substLevels_subst₀_single]
      exact ValidEqTermΓ.transp hwf.positions (hA_ih hwf hι η) (ht₁_ih hwf hι η)
        (ht₂_ih hwf hι η) (hC_ih hwf hι η) (ht_ih hwf hι η) hu'
  case eqTerm_transpSame =>
    intro sig k Γ ctx s l κ A t₁ t₂ t u C hA ht₁ ht₂ hC ht hu hCC hA_ih ht₁_ih ht₂_ih hC_ih ht_ih
      hu_ih hCC_ih ι sigM hwf hι
    exact fun η => by
      have hu' := hu_ih hwf hι η
      have hCC' := hCC_ih hwf hι η
      simp only [Term.atLevels] at hu' hCC' ⊢
      rw [Term.substLevels_subst₀_single] at hu' hCC'
      rw [Term.substLevels_subst₀_single] at hCC' ⊢
      exact ValidEqTermΓ.transpSame hwf.positions hu' hCC'
  case eqTerm_transpU =>
    intro sig k Γ ctx s l l' A t₁ t₂ t u C hA ht₁ ht₂ hC ht hu hA_ih ht₁_ih ht₂_ih hC_ih ht_ih hu_ih
      ι sigM hwf hι
    exact fun η => by
      have hu' := hu_ih hwf hι η
      simp only [Term.atLevels] at hu' ⊢
      rw [Term.substLevels_subst₀_single] at hu'
      rw [Term.cast_substLevels, Term.substLevels_subst₀_single, Term.substLevels_subst₀_single]
      exact ValidEqTermΓ.transpU hwf.positions (hA_ih hwf hι η) (ht₁_ih hwf hι η) (ht₂_ih hwf hι η)
        (hC_ih hwf hι η) (ht_ih hwf hι η) hu' _
  case eqTerm_castCtor =>
    intro sig k Γ ctx decl D T con qs ls₁ ls₂ ps as₁ as₂ l t h hc hI₁ hI₂ hadm has₁ has₂ hl₁ hl₂ ht
      hκ ts hts has₁_ih has₂_ih ht_ih hts_ih ι sigM hwf hι
    exact fun η => by
      let L : Fin k → Level 0 := fun i => .ofNat (η i)
      have hΘ {ls : List (Level k)} (hI : decl.AsMany qs ls ps) (as : InstanceArgs k Γ decl.scope) :
          (con.fieldsAt hI.inst hI.levelSubst as).substLevels L =
            con.fieldsAt hI.inst (hI.substLevels L).levelSubst (as.substLevels L) := by
        rw [Constructor.fieldsAt_substLevels, ← Level.getFin_map_subst L ls hI.levels]
      have hs : (con.sortsAt hI₁.inst hI₁.levelSubst).map (Universe.substLevels L) =
          con.sortsAt hI₁.inst (hI₁.substLevels L).levelSubst := by
        rw [Constructor.sortsAt_substLevels, ← Level.getFin_map_subst L ls₁ hI₁.levels]
      have hts' := hts_ih hwf hι η
      simp only [Telescope.atLevels] at hts'
      rw [hΘ hI₁] at hts'
      simp only [Term.atLevels]
      rw [Term.cast_substLevels, Term.ctor_substLevels, Term.ctor_substLevels,
        Args.castFields_substLevels, hΘ hI₁, hΘ hI₂, hs]
      exact ValidEqTermΓ.castCtor hι hwf.positions h hc (hI₁.substLevels L) (hI₂.substLevels L) hadm
        ((has₁_ih hwf hι).atLevels hI₁ η) ((has₂_ih hwf hι).atLevels hI₂ η)
        (hI₁.sort_substLevels L ▸ hl₁.substLevels L) (hI₂.sort_substLevels L ▸ hl₂.substLevels L)
        (ht_ih hwf hι η) hts'
  case eqTerm_castObs =>
    intro sig k Γ ctx decl D T qs ls₁ ls₂ ps as₁ as₂ l t u u' d p q ς ps' Ξ Θ B ψ h hI₁ hI₂ hadm
      has₁ has₂ hl₁ hl₂ hd ht hu hu' hκ hκB ts ts' hts hts' has₁_ih has₂_ih ht_ih hu_ih hts_ih ι
      sigM hwf hι
    exact fun η => by
      let L : Fin k → Level 0 := fun i => .ofNat (η i)
      subst hts'
      have hts' := hts_ih hwf hι η
      simp only [Telescope.atLevels] at hts'
      rw [hd.argumentsAt_substLevels] at hts'
      simp only [Term.atLevels]
      rw [Term.cast_substLevels]
      simp only [Term.substLevels, Terms.substLevels, ← Args.terms_substLevels,
        Term.substLevels_instantiate, Args.castArguments_substLevels,
        hd.argumentSortsAt_substLevels, hd.sortAt_substLevels]
      rw [hd.argumentsAt_substLevels, hd.argumentsAt_substLevels, hd.resultAt_substLevels,
        hd.resultAt_substLevels]
      exact ValidEqTermΓ.castObs hι hwf.positions h (hI₁.substLevels L) (hI₂.substLevels L) hadm hd
        ((has₁_ih hwf hι).atLevels hI₁ η) ((has₂_ih hwf hι).atLevels hI₂ η)
        (hI₁.sort_substLevels L ▸ hl₁.substLevels L) (hI₂.sort_substLevels L ▸ hl₂.substLevels L)
        (ht_ih hwf hι η) (hu_ih hwf hι η) (congrArg (Term.substLevels L) hu') hts' rfl
  case eqTerm_ctor =>
    intro sig k Γ ctx decl D T con qs ls₁ ls₂ ps as₁ as₂ h hc hI₁ hI₂ hadm has hls ts us hts
      has_ih hts_ih ι sigM hwf hι
    exact fun η => by
      have hI₁' := hI₁.atLevels η
      have hI₂' := hI₂.atLevels η
      have has' := (has_ih hwf hι).atLevels hI₁ η
      have hts' := hts_ih hwf hι η
      simp only [Telescope.atLevels, Constructor.fieldsAt_substLevels] at hts'
      have hc' := ValidEqTermΓ.ctor hι h hc hI₁' hI₂' hadm has'
        (by
          rw [hI₁.levelSubst_atLevels, hI₂.levelSubst_atLevels]
          exact fun i => Level.subst_equal _ (hls i))
        (by rw [hI₁.levelSubst_atLevels]; exact hts')
      simp only [Term.atLevels, Term.substLevels, ← Args.terms_substLevels]
      exact hc'
  case eqTerm_recursor =>
    intro sig k Γ ctx decl D T qs ls₁ ls₂ ps as₁ as₂ r ς χ t₁ t₂ Cs₁ Cs₂ us₁ us₂ κ h' C₁ h hI₁ hI₂
      hadm has hls ht hh hC hCl₁ hCl₂ hCs₁ hCs₂ hCt hul₁ hul₂ hus₁ hus₂ hes Rs₁ Rs₂ hRs₁ hRs₂
      hut hκ has_ih ht_ih hCt_ih hut_ih ι sigM hwf hι
    exact fun η => by
      let L : Fin k → Level 0 := fun i => .ofNat (η i)
      have hI₁' := hI₁.atLevels η
      have hI₂' := hI₂.atLevels η
      have has' := (has_ih hwf hι).atLevels hI₁ η
      have ht' := ht_ih hwf hι η
      rw [Term.atLevels_inst] at ht'
      simp only [Term.atLevels]
      rw [Term.motiveAt_substLevels, ← InstanceArgs.varying_substLevels]
      simp only [Term.substLevels]
      exact ValidEqTermΓ.recursor (Rs₁ := fun con => (Rs₁ con).substLevels L)
        (Rs₂ := fun con => (Rs₂ con).substLevels L) hι (hwf.liftingPremises ι) h hI₁' hI₂'
        (Level.ListEquiv.of_getFin hI₁'.levels hI₂'.levels (by
          rw [List.getFin_map, List.getFin_map]
          exact fun i => Level.subst_equal _ (hls i)))
        hadm has' ht' hh
        (Motives.get_substLevels_of _ hC)
        (ValidRecursorPremises.atLevels η hCs₁ (fun j T' C' hj hC' =>
          let ⟨_, hC₂⟩ := hCs₂ j T' hj
          have hCv := hCt_ih j T' C' _ hj hC' hC₂ hwf hι η
          hCv.trans hCv.symm) hus₁)
        (fun j T' hj => let ⟨_, hC'⟩ := hCs₂ j T' hj; ⟨_, Motives.get_substLevels_of _ hC'⟩)
        (fun c =>
          let ⟨_, hu⟩ := hus₂ c; ⟨_, Branches.get_substLevels_of _ hu⟩)
        (Constructor.ResultTypes.forall_substLevels_ofTypeDeclarations (hI := hI₁)
          (fun _ he => (hι _ he).1) _ hRs₁)
        (Constructor.ResultTypes.forall_substLevels_ofTypeDeclarations (hI := hI₂)
          (fun _ he => (hι _ he).1) _ hRs₂)
        (fun c C' u₁ u₂ hC' hu₁ hu₂ => by
          obtain ⟨C₀, hC₀, rfl⟩ := Motives.get_substLevels _ hC'
          obtain ⟨u₀, hu₀, rfl⟩ := Branches.get_substLevels _ hu₁
          obtain ⟨u₀', hu₀', rfl⟩ := Branches.get_substLevels _ hu₂
          have hb := hut_ih c C₀ u₀ u₀' hC₀ hu₀ hu₀' hwf hι η
          simp only [Context.atLevels, Term.atLevels] at hb
          rw [hI₁.branchContext_substLevels, hI₁.branchType_substLevels] at hb
          exact hb)
        hκ
  case eqTerm_obs =>
    intro sig k Γ ctx decl D T qs ls₁ ls₂ ps as₁ as₂ t₁ t₂ d p q ς ps' Ξ Θ B ψ bs₁ bs₂ h hI₁ hI₂
      hadm hd has hls ht hbs has_ih ht_ih hbs_ih ι sigM hwf hι
    exact fun η => by
      have hI₁' := hI₁.atLevels η
      have hI₂' := hI₂.atLevels η
      have has' := (has_ih hwf hι).atLevels hI₁ η
      have ht' := ht_ih hwf hι η
      rw [Term.atLevels_inst] at ht'
      have hbs' := hbs_ih hwf hι η
      have hcl := fun {a} (x : Var Ξ a) =>
        hd.obsSubstOf_substLevels (fun i => (.ofNat (η i) : Level 0)) D qs ls₁ ps as₁ t₁ x
      simp only [Telescope.atLevels, Telescope.substLevels_subst_of hcl,
        Telescope.substLevels_substLevels] at hbs'
      have hc := ValidEqTermΓ.obs hι h hI₁' hI₂' hadm hd has'
        (by
          rw [hI₁.levelSubst_atLevels, hI₂.levelSubst_atLevels]
          exact fun i => Level.subst_equal _ (hls i))
        ht' (by rw [hI₁.levelSubst_atLevels]; exact hbs')
      simp only [hI₁.levelSubst_atLevels] at hc
      simp only [Term.atLevels, Term.substLevels_instantiate,
        Term.substLevels_subst_of (Subst.liftN_substLevels_of _ hcl), Term.substLevels_substLevels,
        Term.substLevels, ← Args.terms_substLevels]
      exact hc
  case eqTerm_corec =>
    intro sig k Γ ctx decl D T qs ls₁ ls₂ ps as₁ as₂ r Ss₁ Ss₂ gs₁ gs₂ h' ps' S₁ S₂ ss₁ ss₂ h hI₁
      hI₂ hadm hpre hlev has hls hh hS₁ hS₂ hss hSl₁ hSl₂ hSs hSk hSt hSe hgl₁ hgl₂ hgs hgt has_ih
      hss_ih hSt_ih hSe_ih hgt_ih ι sigM hwf hι
    exact fun η => by
      have hI₁' := hI₁.atLevels η
      have hI₂' := hI₂.atLevels η
      have has' := (has_ih hwf hι).atLevels hI₁ η
      have hss' := hss_ih hwf hι η
      simp only [Telescope.atLevels] at hss'
      rw [Telescope.substLevels_subst₀_toSubst₀, ← InstanceArgs.varying_substLevels] at hss'
      simp only [Term.atLevels, Term.substLevels, ← Args.terms_substLevels]
      have hsig := presuppositions.eqInstanceArgs has
      exact ValidEqTermΓ.corec hι h hI₁' hI₂' hadm hpre (h.hasNested_type hsig hI₁.toAsMany hadm)
        (hwf.secondPasses ι) (h.resumedIn hsig (fun _ he => (hι _ he).1) hI₁' hadm r) has'
        (by
          rw [hI₁.levelSubst_atLevels, hI₂.levelSubst_atLevels]
          exact fun i => Level.subst_equal _ (hls i))
        hh (States.get_substLevels_of _ hS₁) hss'
        (fun j T' hj =>
          have ⟨ps'', S₁', S₂', hS₁', hS₂'⟩ := hSs j T' hj
          ⟨ps'', _, _, States.get_substLevels_of _ hS₁', States.get_substLevels_of _ hS₂'⟩)
        (CorecBranchesEqValid.atLevels hI₁ hgs
          (fun c ps'' S' g₁ g₂ hSj hg₁ hg₂ =>
            hgt_ih c ps'' S' g₁ g₂ hSj hg₁ hg₂ hwf hι) η)
  case eqTerm_iota =>
    intro sig k Γ ctx decl D T con qs ls ps as r ς χ Cs us κ i j C h hc hI hadm u has ts hts
      hi hC hu rs hrs hCl hCs hCt hul hus Rs hRs hut hκ has_ih hts_ih hCt_ih hut_ih ι sigM hwf
      hι
    exact fun η => by
      let L : Fin k → Level 0 := fun i => .ofNat (η i)
      have hI' := hI.atLevels η
      have has' := (has_ih hwf hι).atLevels hI η
      have hts' := hts_ih hwf hι η
      simp only [Telescope.atLevels, Constructor.fieldsAt_substLevels] at hts'
      have hrs' := Constructor.ResultTerms.substLevels_recursorAt L hrs
      rw [TypeDeclaration.varyingTelescope_substLevels,
        ← Level.getFin_map_subst L ls hI.levels] at hrs'
      simp only [Term.atLevels]
      rw [Term.motiveAt_substLevels, Term.substLevels_instantiate, Term.substLevels_instantiate,
        Term.substLevels_instantiate, Args.substLevels_rename, Args.substLevels_rename,
        Args.substLevels_rename, ← InstanceArgs.varying_substLevels]
      simp only [Term.substLevels, ← Args.terms_substLevels]
      exact ValidEqTermΓ.iota (Rs := fun con => (Rs con).substLevels L) hι (hwf.liftingPremises ι)
        h hc hI' hadm has'
        (by rw [hI.levelSubst_atLevels]; exact hts') hi (Motives.get_substLevels_of _ hC)
        (ValidRecursorPremises.atLevels η hCs
          (fun j T' C' hj hC' => hCt_ih j T' C' hj hC' hwf hι η) hus)
        (Constructor.ResultTypes.forall_substLevels_ofTypeDeclarations
          (fun _ he => (hι _ he).1) _ hRs)
        (fun c C' u hC' hu => by
          obtain ⟨C₀, hC₀, rfl⟩ := Motives.get_substLevels _ hC'
          obtain ⟨u₀, hu₀, rfl⟩ := Branches.get_substLevels _ hu
          have hb := hut_ih c C₀ u₀ hC₀ hu₀ hwf hι η
          simp only [Context.atLevels, Term.atLevels] at hb
          rw [hI.branchContext_substLevels, hI.branchType_substLevels] at hb
          exact hb)
        hκ (Branches.get_substLevels_of _ hu)
        (Terms.ResultTerms.ofTypeDeclarations (fun _ he => (hι _ he).1) hrs')
  case eqTerm_etaCtor =>
    intro sig k Γ ctx decl D T con qs ls ps as r ς χ t Cs us κ i j C e h hc hI hadm hr has ht
      he hi hC hu hCl hCs hCt hul hus Rs hRs hut hκ has_ih ht_ih he_ih hCt_ih hut_ih ι sigM hwf hι
    exact fun η => by
      let L : Fin k → Level 0 := fun i => .ofNat (η i)
      have hI' := hI.atLevels η
      have has' := (has_ih hwf hι).atLevels hI η
      have hj := TypeDeclaration.dataTypes_getElem?_of_cases (List.mem_of_getElem? hi)
      have ht' := ht_ih hwf hι η
      have he' := he_ih hwf hι η
      have hCv := hCt_ih _ T C hj hC hwf hι η
      simp only [Context.atLevels, Context.substLevels, Term.atLevels,
        Term.substLevels] at ht' he' hCv
      rw [Context.substLevels_append_varyingTelescope (hI := hI),
          InstanceArgs.boundVarying_substLevels]
        at he' hCv
      rw [h.2.2] at hCv
      have hu' := Branches.get_substLevels_of L hu
      erw [Term.atCtor_substLevels] at hu'
      rw [InstanceArgs.boundVarying_substLevels] at hu'
      simp only [Term.atLevels]
      rw [Term.motiveAt_substLevels, Term.motiveAt_substLevels, ← InstanceArgs.varying_substLevels]
      simp only [Term.substLevels]
      exact ValidEqTermΓ.etaCtor hι h hc hI' hadm hr has' ht' he'
        hCv hi hu' hκ
  case eqTerm_beta =>
    intro sig k Γ ctx decl D T qs ls ps as r Ss gs h' i ps' S ss d p q ς ps₀ Ξ₀ Θ₀ B₀ ψ₀ g bs w h
      hI hadm hpre hlev has hh hS hss hi hd hg hbs hSl hSs hSt hgl hgs hgt hw has_ih hss_ih
      hbs_ih hSt_ih hgt_ih ι sigM hwf hι
    exact fun η => by
      have hI' := hI.atLevels η
      have has' := (has_ih hwf hι).atLevels hI η
      have hss' := hss_ih hwf hι η
      simp only [Telescope.atLevels] at hss'
      rw [Telescope.substLevels_subst₀_toSubst₀, ← InstanceArgs.varying_substLevels] at hss'
      have hbs' := hbs_ih hwf hι η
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
      have hc := ValidEqTermΓ.beta hι h hI' hadm hpre (h.hasNested_type hsig hI.toAsMany hadm)
        (hwf.secondPasses ι) (h.resumedIn hsig (fun _ he => (hι _ he).1) hI' hadm r) has'
        hh (States.get_substLevels_of _ hS) hss' hi hd
            (DestructorBranches.get_substLevels_of _ hg)
        (by rw [hI.levelSubst_atLevels]; exact hbs')
        (fun j T' hj =>
          have ⟨ps'', S', hS'⟩ := hSs j T' hj
          ⟨ps'', _, States.get_substLevels_of _ hS'⟩)
        (CorecBranchesValid.atLevels hI hgs
          (fun c ps'' S' g hSj hg =>
            hgt_ih c ps'' S' g hSj hg hwf hι) η)
        (by
          rw [TypeDeclaration.AsMany.sort, TypeDeclaration.sortAt, hI.levelSubst_atLevels]
          rw [← InstanceArgs.varying_substLevels] at hw'
          exact hw')
      simp only [hI.levelSubst_atLevels] at hc
      exact hc
  case eqTerm_etaObs =>
    intro sig k Γ ctx decl D T qs ls ps as t u h hI hadm hr has ht hu hobs has_ih ht_ih hu_ih
      hobs_ih ι sigM hwf hι
    exact fun η => by
      have hI' := hI.atLevels η
      have has' := (has_ih hwf hι).atLevels hI η
      have ht' := ht_ih hwf hι η
      have hu' := hu_ih hwf hι η
      simp only [Term.atLevels, Term.substLevels] at ht' hu'
      refine ValidEqTermΓ.etaObs hι h hI' hadm has' ht' hu'
        fun d p q ς ps' Ξ Θ B ψ hpos => ?_
      have hb := hobs_ih d p q ς ps' Ξ Θ B ψ hpos hwf hι η
      have hcl := fun {a} (x : Var Ξ a) =>
        hpos.obsSubstOf_substLevels (fun i => (.ofNat (η i) : Level 0)) D qs ls ps as t x
      simp only [Context.atLevels, Context.substLevels_append,
        Telescope.substLevels_subst_of hcl, Telescope.substLevels_substLevels, Term.atLevels,
        Term.observation_substLevels, Term.substLevels_subst_of (Subst.liftN_substLevels_of _ hcl),
        Term.substLevels_substLevels] at hb
      rw [hI.levelSubst_atLevels]
      exact hb
  case hasArgs_nil =>
    exact fun hctx hctx_ih => fun hwf hι => fun η =>
      ValidEqArgsΓ.nil (hctx_ih hwf hι η)
  case hasArgs_cons =>
    intro sig k Γ ps ctx q p t A ts Θ ht hts ht_ih hts_ih ι sigM hwf hι
    exact fun η => by
      have hts' := hts_ih hwf hι η
      simp only [Telescope.atLevels] at hts'
      rw [Telescope.substLevels_subst₀_single] at hts'
      exact ValidEqArgsΓ.cons (ht_ih hwf hι η) hts'
  case eqArgs_nil =>
    exact fun hctx hctx_ih => fun hwf hι => fun η =>
      ValidEqArgsΓ.nil (hctx_ih hwf hι η)
  case eqArgs_cons =>
    intro sig k Γ ps ctx q p t u A ts us Θ ht hts ht_ih hts_ih ι sigM hwf hι
    exact fun η => by
      have hts' := hts_ih hwf hι η
      simp only [Telescope.atLevels] at hts'
      rw [Telescope.substLevels_subst₀_single] at hts'
      exact ValidEqArgsΓ.cons (ht_ih hwf hι η) hts'
  case hasInstanceArgs_nil =>
    exact fun hctx hctx_ih => fun hwf hι => fun η =>
      ValidEqInstanceArgsΓ.nil (hctx_ih hwf hι η)
  case hasInstanceArgs_var =>
    intro sig k Γ Δ ctx as params a A has ha has_ih ha_ih ι sigM hwf hι
    exact fun η => by
      have ha' := ha_ih hwf hι η
      simp only [Term.atLevels, Term.substLevels_subst_of (InstanceArgs.toSubst_substLevels _ as)]
        at ha'
      exact ValidEqInstanceArgsΓ.var (has_ih hwf hι η) ha'
  case hasInstanceArgs_secondOrder =>
    intro sig k Γ Δ ps ψ ctx as params Θ A B has hB has_ih hB_ih ι sigM hwf hι
    exact fun η => by
      have hB' := hB_ih hwf hι η
      simp only [Context.atLevels, Term.atLevels, Context.substLevels_append,
        Telescope.substLevels_subst_of (InstanceArgs.toSubst_substLevels _ as),
        Term.substLevels_subst_of
          (Subst.liftN_substLevels_of _ (InstanceArgs.toSubst_substLevels _ as))] at hB'
      exact ValidEqInstanceArgsΓ.secondOrder (has_ih hwf hι η) hB'
  case eqInstanceArgs_nil =>
    exact fun hctx hctx_ih => fun hwf hι => fun η =>
      ValidEqInstanceArgsΓ.nil (hctx_ih hwf hι η)
  case eqInstanceArgs_var =>
    intro sig k Γ Δ ctx as₁ as₂ params a₁ a₂ A has ha has_ih ha_ih ι sigM hwf hι
    exact fun η => by
      have ha' := ha_ih hwf hι η
      simp only [Term.atLevels, Term.substLevels_subst_of (InstanceArgs.toSubst_substLevels _ as₁)]
        at ha'
      exact ValidEqInstanceArgsΓ.var (has_ih hwf hι η) ha'
  case eqInstanceArgs_secondOrder =>
    intro sig k Γ Δ ps ψ ctx as₁ as₂ params Θ A B₁ B₂ has hB has_ih hB_ih ι sigM hwf hι
    exact fun η => by
      have hB' := hB_ih hwf hι η
      simp only [Context.atLevels, Term.atLevels, Context.substLevels_append,
        Telescope.substLevels_subst_of (InstanceArgs.toSubst_substLevels _ as₁),
        Term.substLevels_subst_of
          (Subst.liftN_substLevels_of _ (InstanceArgs.toSubst_substLevels _ as₁))] at hB'
      exact ValidEqInstanceArgsΓ.secondOrder (has_ih hwf hι η) hB'
  case wfTelescope_nil =>
    exact fun hctx hctx_ih => fun hwf hι => fun η =>
      ValidEqTelescopeΓ.nil (hctx_ih hwf hι η)
  case wfTelescope_cons =>
    refine fun hA hκ hΘ hp hA_ih hΘ_ih => fun hwf hι => ?_
    exact fun η =>
      ValidEqTelescopeΓ.cons (hA_ih hwf hι η) (Universe.substLevels_bounded _ hκ) hp
        (hΘ_ih hwf hι η)
  case wfTelescopeSorts_nil =>
    exact fun hctx hctx_ih => fun hwf hι η =>
      ValidEqTelescopeSortsΓ.nil (hctx_ih hwf hι η)
  case wfTelescopeSorts_cons =>
    exact fun hA hl hΘ hp hA_ih hΘ_ih => fun hwf hι η =>
      ValidEqTelescopeSortsΓ.cons (hA_ih hwf hι η)
        (Universe.substLevels_bounded _ (κ₂ := ⟨.type, _⟩) ⟨nofun, hl⟩) hp (hΘ_ih hwf hι η)
  case eqTelescope_nil =>
    exact fun hctx hctx_ih => fun hwf hι => fun η =>
      ValidEqTelescopeΓ.nil (hctx_ih hwf hι η)
  case eqTelescope_cons =>
    refine fun hA hκ hΘ hp hA_ih hΘ_ih => fun hwf hι => ?_
    exact fun η =>
      ValidEqTelescopeΓ.cons (hA_ih hwf hι η) (Universe.substLevels_bounded _ hκ) hp
        (hΘ_ih hwf hι η)
  all_goals intros; trivial

theorem soundnessIn.typingSound {ι : Interpretation} {sigM : Signature} (hwf : WfSig sigM) :
    TypingSound sigM ι where
  hasType hι h := soundnessIn.hasType hwf hι h
  wfTelescopeSorts hι h := soundnessIn.wfTelescopeSorts hwf hι h
  hasArgs hι h := soundnessIn.hasArgs hwf hι h
  hasInstanceArgs hι h := soundnessIn.hasInstanceArgs hwf hι h

/-! ## Type Declarations in a Signature That Gives Their Entries Their Meaning

A type declaration, with its fields and its destructors, is proved meaningful by an induction of its
own, which reads the soundness of the judgments in a context. -/

/-- Every type declaration typed in the signature `Σ_T` is meaningful in a well-formed signature `Σ`
that gives the entries of `Σ_T` their meaning. -/
structure DeclarationSoundnessIn : Prop where
  /-- The fields of a constructor in a sort. -/
  wfFields : ∀ {ι : Interpretation} {sigM sig : Signature} {decl : TypeDeclaration}
    {I : Instance decl.sorts decl.grades} {Γ : Scope} {ν : Nesting Nat Γ}
    {as : InstanceArgs decl.levels Γ decl.scope} {ctx : Context decl.levels Γ}
    {ps : List Parameter} {Θ : Telescope decl.levels Γ ps} {κs : List (Universe decl.levels)}
    {κ : Universe decl.levels},
      WfSig sigM → sigM.ValidEntries ι sig →
        (∀ e ∈ sig, ∀ D ∈ decl.names, D ∉ e.names) → .typeDeclaration decl ∈ sigM →
          κ = decl.sort I → ValidInstanceArgs sigM ι ctx as (decl.params I) →
          WfFields sig decl I @ν as ctx Θ κs κ →
          ValidFields sigM ι ctx (decl.params I)
            (fun D => decl.blockInstance I D (.identity decl.scope)) as decl.varying
            (Θ.nestAt decl.names) Θ κs κ
  /-- The destructors of a codata type in a sort. -/
  wfDestructors : ∀ {ι : Interpretation} {sigM sig : Signature} {decl : TypeDeclaration}
    {I : Instance decl.sorts decl.grades} {Γ : Scope} {ns : List Name} {ν : Nesting Nat Γ}
    {as : InstanceArgs decl.levels Γ decl.scope} {ctx : Context decl.levels Γ}
    {ds : Destructors decl.levels Γ ns} {κ : Universe decl.levels},
      WfSig sigM → sigM.ValidEntries ι sig →
        (∀ e ∈ sig, ∀ D ∈ decl.names, D ∉ e.names) → .typeDeclaration decl ∈ sigM →
          κ = decl.sort I → ValidInstanceArgs sigM ι ctx as (decl.params I) →
          WfDestructors sig decl I @ν as ctx ds κ →
          ValidDestructors sigM ι ctx (decl.params I)
            (fun D => decl.blockInstance I D (.identity decl.scope)) as decl.varying
            (ds.nestAt decl.names) (ds.nestedAt @ν) ds κ
  /-- A well-formed type declaration of `Σ`. -/
  wfTypeDeclaration : ∀ {ι : Interpretation} {sigM sig : Signature} {decl : TypeDeclaration},
    WfSig sigM → sigM.ValidEntries ι sig → .typeDeclaration decl ∈ sigM →
      WfTypeDeclaration sig decl → ValidTypeDeclaration sigM ι decl

theorem declarationSoundnessIn : DeclarationSoundnessIn := by
  suffices H : Derivations.Conclusion
      (wfFields := fun sig decl I {Γ} ν as ctx {ps} Θ κs κ _ => ∀ {ι sigM}, WfSig sigM →
        sigM.ValidEntries ι sig → (∀ e ∈ sig, ∀ D ∈ decl.names, D ∉ e.names) →
        .typeDeclaration decl ∈ sigM → κ = decl.sort I →
        ValidInstanceArgs sigM ι ctx as (decl.params I) →
        ValidFields sigM ι ctx (decl.params I)
          (fun D => decl.blockInstance I D (.identity decl.scope)) as decl.varying
          (Θ.nestAt decl.names) Θ κs κ)
      (wfDestructors := fun sig decl I {Γ ns} ν as ctx ds κ _ => ∀ {ι sigM}, WfSig sigM →
          sigM.ValidEntries ι sig → (∀ e ∈ sig, ∀ D ∈ decl.names, D ∉ e.names) →
          .typeDeclaration decl ∈ sigM → κ = decl.sort I →
          ValidInstanceArgs sigM ι ctx as (decl.params I) →
          ValidDestructors sigM ι ctx (decl.params I)
            (fun D => decl.blockInstance I D (.identity decl.scope)) as decl.varying
            (ds.nestAt decl.names) (ds.nestedAt @ν) ds κ)
      (wfTypeDeclaration := fun sig decl _ => ∀ {ι sigM}, WfSig sigM →
        sigM.ValidEntries ι sig → .typeDeclaration decl ∈ sigM → ValidTypeDeclaration sigM ι decl)
      from
    ⟨fun hwf hι fresh hmem hκ has h => H.wfFields h hwf hι fresh hmem hκ has,
      fun hwf hι fresh hmem hκ has h => H.wfDestructors h hwf hι fresh hmem hκ has,
      fun hwf hι hmem h => H.wfTypeDeclaration h hwf hι hmem⟩
  apply Derivations.induction
  case wfFields_nil =>
    exact fun hctx hctx_ih => fun hwf hι fresh _ _ _ => fun η =>
      ValidFieldsΓ.nil (soundnessIn.wfCtx hwf hι hctx η)
  case wfFields_cons =>
    intro sig decl I Γ ν as ctx ps q p A Θ κ₁ κ κs hn hA hκ hν hΘ hp hA_ih hΘ_ih ι sigM hwf hι
      fresh hmem hκI has
    have hA' := soundnessIn.hasType hwf hι hA
    have has' : ValidInstanceArgs sigM ι (ctx.var A) (as.rename Ren.weaken) (decl.params I) :=
      fun η => by
        rw [InstanceArgs.atLevels, InstanceArgs.substLevels_rename]
        exact ValidInstanceArgsΓ.var (has η) (hA' η)
    exact fun η => by
      have hΘ' := hΘ_ih hwf hι fresh hmem hκI has' η
      rw [InstanceArgs.atLevels, InstanceArgs.substLevels_rename] at hΘ'
      exact ValidFieldsΓ.cons (hA' η) (Universe.substLevels_bounded _ hκ) hn hp hΘ'
  case wfFields_positioned =>
    intro sig decl I Γ ν as ctx ps q p A Θ κ₁ κ κs hn hν hA hκ hΘ hp hA_ih hΘ_ih ι sigM hwf hι
      fresh hmem hκI has
    have hA' := soundnessIn.hasType hwf hι hA
    exact fun η => by
      have hΘ' := hΘ_ih hwf hι fresh hmem hκI has η
      show ValidFieldsΓ sigM ι _ _ _ _ _ _
        (.cons _ _ (A.atLevels η) ((Θ.rename Ren.weaken).substLevels fun i => .ofNat (η i)))
        (_ :: _) _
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
    intro sig decl I Γ ν as ctx ps q p D Θ κ κs bs hD hbs hΘ hp hbs_ih hΘ_ih ι sigM hwf hι fresh
      hmem hκI has
    have hbs' := soundnessIn.hasArgs hwf hι hbs
    exact fun η => by
      have hΘ' := hΘ_ih hwf hι fresh hmem hκI has η
      show ValidFieldsΓ sigM ι _ _ _ _ _ _
        (.cons _ _ ((decl.blockInstance I D ((as.uniform decl.varying).withVarying bs)).atLevels η)
          ((Θ.rename Ren.weaken).substLevels fun i => .ofNat (η i))) (_ :: _) _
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
    intro sig decl I Γ ν as ctx ps q p A₀ Θ κ₁ κ κs νs hn hA₀ hκ hq hpos hpre hΘ hp hA₀_ih hΘ_ih ι
      sigM hwf hι fresh hmem hκI has
    exact fun η => by
      have hΘ' := hΘ_ih hwf hι fresh hmem hκI has η
      show ValidFieldsΓ sigM ι _ _ _ _ _ _
        (.cons _ _ ((A₀.subst (decl.blockFamilies I as)).atLevels η)
          ((Θ.rename Ren.weaken).substLevels fun i => .ofNat (η i))) (_ :: _) _
      rw [Telescope.substLevels_rename]
      refine ValidFieldsΓ.nested (νs := νs)
        (by simp [Telescope.nestAt, Telescope.nest, hn]) (Universe.substLevels_bounded _ hκ)
        (fun σ₁ σ₂ hσ => ?_) ?_
      · -- An instance is read at the use `field`, which its head may need, and any other type
        -- at the use `below`.
        obtain ⟨use, hread, hfield⟩ : ∃ use : NestUse,
            (∀ {α J : Type} (R : Reading sigM ι α J), R.ReadsFieldType use I as ctx κ A₀ η) ∧
            ∀ {E : IndexRel (Term 0 [])} {κ : Universe 0} {τ₁ τ₂ : Nest Name} {A₁ A₂ : Term 0 []},
              NestPos sigM ι E use κ τ₁ τ₂ A₁ A₂ → NestPos sigM ι E .field κ τ₁ τ₂ A₁ A₂ := by
          rcases Term.NestedPositive.inst_or_positive sig decl A₀ with
            ⟨D, qs₀, ls₀, ps₀, Δ, as₀, rfl⟩ | hP
          · obtain ⟨declF, -, -, hD, -, -⟩ := hA₀.inst_inv
            have hDn : D ∉ decl.names := fun hDd => by
              rcases hD.2 with ⟨T, hT, rfl⟩ | ⟨T, hT, rfl⟩
              · exact fresh _ hD.1 _ hDd (TypeDeclaration.name_mem_names hT)
              · exact fresh _ hD.1 _ hDd (TypeDeclaration.codata_name_mem_names hT)
            have hdT := (presuppositions.wfCtx (contextPresuppositions.hasType hA₀)).distinct
            exact ⟨.field, fun R => R.readsFieldType_head (soundnessIn.typingSound hwf) hwf.distinct
              hι hpre fresh I as hA₀ (fun z => (hpos z).inst_args hdT hDn) η, id⟩
          · exact ⟨.below, fun R => R.readsFieldType (soundnessIn.typingSound hwf) hwf.distinct
            .below hι hpre fresh I as hA₀ (fun z => hP _ (hpos z)) η, NestPos.ofBelow⟩
        have h := Term.validBlockNest (soundnessIn.typingSound hwf) hwf.distinct hι hpre fresh I as
          hA₀ hκ hq hmem hκI (fun z => (hpos z).toPositive) η use hread hσ ((has η).2 σ₁ σ₂ hσ)
        rw [hn] at h
        exact ⟨h.1, fun _ => h.2.1, hfield h.2.2,
          Quality.eq_type_of_not_erased hp⟩
      · have hr : (fun i => (Telescope.cons q p (A₀.subst (decl.blockFamilies I as))
            (Θ.rename Ren.weaken)).nestAt decl.names (i + 1)) = Θ.nestAt decl.names := by
          funext i
          simp only [Telescope.nestAt, Telescope.nest, Telescope.nest_rename,
            List.getElem?_cons_succ]
        rw [hr]
        exact hΘ'
  case wfDestructors_nil =>
    exact fun hctx hctx_ih => fun hwf hι _ _ _ _ => fun η =>
      ValidDestructorsΓ.nil (soundnessIn.wfCtx hwf hι hctx η)
  case wfDestructors_cons =>
    intro sig decl I Γ ν as d ns ps ctx p q ς Θ κs B ψ ds κ₁ κ hn hν hΘ hB hκ hp hds hΘ_ih hB_ih
      hds_ih ι sigM hwf hι fresh hmem hκI has
    have has' : ValidInstanceArgs sigM ι (ctx.secondOrder Θ B ψ) (as.rename Ren.weaken)
        (decl.params I) := fun η => by
      have hB' := soundnessIn.hasType hwf hι hB η
      simp only [Context.atLevels, Context.substLevels_append] at hB'
      rw [InstanceArgs.atLevels, InstanceArgs.substLevels_rename]
      exact ValidInstanceArgsΓ.secondOrder (has η) hB'
    exact fun η => by
      have hB' := soundnessIn.hasType hwf hι hB η
      simp only [Context.atLevels, Context.substLevels_append] at hB'
      have hds' := hds_ih hwf hι fresh hmem hκI has' η
      rw [InstanceArgs.atLevels, InstanceArgs.substLevels_rename] at hds'
      exact ValidDestructorsΓ.cons
        (by simp [Destructors.nestAt, Destructors.nest, hn])
        (by simp [Destructors.nestedAt, Destructors.nested, hν, Nest.isPlain])
        (soundnessIn.wfTelescopeSorts hwf hι hΘ η) hB' (Universe.substLevels_bounded _ hκ)
        hds'
  case wfDestructors_nested =>
    intro sig decl I Γ ν as d ns ps ctx p q ς Θ κs B ψ ds κ₁ κ hn hν hΘ hB hκ hp hds hΘ_ih hB_ih
      hds_ih ι sigM hwf hι fresh hmem hκI has
    exact fun η => by
      have hB' := soundnessIn.hasType hwf hι hB η
      simp only [Context.atLevels, Context.substLevels_append] at hB'
      have hds' := hds_ih hwf hι fresh hmem hκI has η
      show ValidDestructorsΓ sigM ι _ _ _ _ _ _ _
        (.cons p q ς (Θ.substLevels fun i => .ofNat (η i)) _
        (B.substLevels fun i => .ofNat (η i)) _ ψ
        ((ds.rename Ren.weaken).substLevels fun i => .ofNat (η i))) _
      rw [Destructors.substLevels_rename]
      refine ValidDestructorsΓ.nested
        (by simp [Destructors.nestAt, Destructors.nest, hn])
        (by simp [Destructors.nestedAt, Destructors.nested, Nest.isPlain_eq_false hν])
        (soundnessIn.wfTelescopeSorts hwf hι hΘ η) hB' (Universe.substLevels_bounded _ hκ) ?_
      have hr : (fun i => (Destructors.cons (d := d) p q ς Θ κs B κ₁ ψ
          (ds.rename Ren.weaken)).nestAt decl.names (i + 1)) = ds.nestAt decl.names := by
        funext i
        simp only [Destructors.nestAt, Destructors.nest, Destructors.nest_rename,
          List.getElem?_cons_succ]
      have hr' : (fun i => (Destructors.cons (d := d) p q ς Θ κs B κ₁ ψ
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
    intro sig decl I Γ ν as d ns ps ctx p q ς Θ κs ψ D ds κ bs hD hΘ hbs hp hds hΘ_ih hbs_ih hds_ih
      ι sigM hwf hι fresh hmem hκI has
    have hbs' := soundnessIn.hasArgs hwf hι hbs
    exact fun η => by
      have hds' := hds_ih hwf hι fresh hmem hκI has η
      show ValidDestructorsΓ sigM ι _ _ _ _ _ _ _
        (.cons p q ς (Θ.substLevels fun i => .ofNat (η i)) _
        ((decl.blockInstance I D (((as.rename (Ren.weakenN ps.length)).uniform
          decl.varying).withVarying bs)).atLevels η) _ ψ
        ((ds.rename Ren.weaken).substLevels fun i => .ofNat (η i))) _
      rw [Destructors.substLevels_rename]
      refine ValidDestructorsΓ.recursive (D := D)
        ((Destructors.nestAt_eq_direct _ 0).2 (by simp [Destructors.recursionAt,
          Destructors.recursion, TypeDeclaration.blockInstance, Term.blockName, hD]))
        (soundnessIn.wfTelescopeSorts hwf hι hΘ η)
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
      have hr : (fun i => (Destructors.cons (d := d) p q ς Θ κs
          (decl.blockInstance I D (((as.rename (Ren.weakenN ps.length)).uniform
            decl.varying).withVarying bs)) κ ψ
          (ds.rename Ren.weaken)).nestAt decl.names (i + 1)) = ds.nestAt decl.names := by
        funext i
        simp only [Destructors.nestAt, Destructors.nest, Destructors.nest_rename,
          List.getElem?_cons_succ]
      have hr' : (fun i => (Destructors.cons (d := d) p q ς Θ κs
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
    intro sig decl I Γ ν as d ns ps ctx p q ς Θ κs A₀ ψ ds κ₁ κ νs hn hΘ hA₀ hκ hq hpos hpre hp hds
      hΘ_ih hA₀_ih hds_ih ι sigM hwf hι fresh hmem hκI has
    exact fun η => by
      have hds' := hds_ih hwf hι fresh hmem hκI has η
      show ValidDestructorsΓ sigM ι _ _ _ _ _ _ _
        (.cons p q ς (Θ.substLevels fun i => .ofNat (η i)) _
        ((A₀.subst (decl.blockFamilies I (as.rename (Ren.weakenN ps.length)))).atLevels η) _ ψ
        ((ds.rename Ren.weaken).substLevels fun i => .ofNat (η i))) _
      rw [Destructors.substLevels_rename]
      refine ValidDestructorsΓ.nestedBlock (νs := νs)
        (by simp [Destructors.nestAt, Destructors.nest, hn])
        (soundnessIn.wfTelescopeSorts hwf hι hΘ η) (Universe.substLevels_bounded _ hκ)
        (fun σ₁ σ₂ hσ τ₁ τ₂ hτ => ?_) ?_
      · -- The arguments weakened past the telescope read only the substitutions of the context.
        have e : ∀ (σ : Subst 0 [] Γ) (τ : Subst 0 [] (Scope.extend [] ps.length)),
            ((as.rename (Ren.weakenN ps.length)).atLevels η).subst (Subst.append σ τ) =
              (as.atLevels η).subst σ := fun σ τ => by
          rw [InstanceArgs.atLevels, InstanceArgs.substLevels_rename]
          exact InstanceArgs.subst_rename_of (fun x => Subst.append_weakenN σ τ x) _
        have hστ := (EqSubst.append_append_iff _ _ σ₁ σ₂ τ₁ τ₂).2 ⟨hσ, hτ⟩
        have h := Term.validBlockNest (soundnessIn.typingSound hwf) hwf.distinct hι hpre fresh I
          (as.rename (Ren.weakenN ps.length)) hA₀ hκ hq hmem hκI
          (fun z => hpos z) η .map
          (fun R => R.readsFieldType (soundnessIn.typingSound hwf) hwf.distinct .map hι hpre fresh I
            (as.rename (Ren.weakenN ps.length)) hA₀ (fun z => hpos z) η)
          (σ₁ := Subst.append σ₁ τ₁) (σ₂ := Subst.append σ₂ τ₂)
          (by rw [Context.atLevels, Context.substLevels_append]; exact hστ)
          (by rw [e, e]; exact (has η).2 σ₁ σ₂ hσ)
        rw [hn, e, e] at h
        exact ⟨h.1, fun _ => h.2.1, h.2.2⟩
      have hr : (fun i => (Destructors.cons (d := d) p q ς Θ κs
          (A₀.subst (decl.blockFamilies I (as.rename (Ren.weakenN ps.length)))) κ₁ ψ
          (ds.rename Ren.weaken)).nestAt decl.names (i + 1)) = ds.nestAt decl.names := by
        funext i
        simp only [Destructors.nestAt, Destructors.nest, Destructors.nest_rename,
          List.getElem?_cons_succ]
      have hr' : (fun i => (Destructors.cons (d := d) p q ς Θ κs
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
    refine fun hb hadm hΔ hΘ hp hc fresh _ hΔ_ih hΘ_ih => fun hwf hι hmem => ?_
    unfold ValidTypeDeclaration
    rw [hb]
    refine fun I hI => ⟨soundnessIn.wfCtx hwf hι (hΔ I hI), fun T hT c hc =>
      hΘ_ih I hI T (by simp only [TypeDeclaration.dataTypes, hb]; exact hT) c hc hwf hι fresh
        hmem rfl fun η => ⟨soundnessIn.wfCtx hwf hι (hΔ I hI) η, fun σ₁ σ₂ hσ => ?_⟩⟩
    have hid : ∀ {Δ : Scope} (σ : Subst 0 [] Δ),
        @Eq (Subst 0 [] Δ) ((InstanceArgs.identity Δ).subst σ).toSubst σ := fun σ =>
      Subst.ext (InstanceArgs.identity_subst σ)
    rw [InstanceArgs.atLevels, InstanceArgs.identity_substLevels, hid, hid]
    exact hσ
  case wfTypeDeclaration_codata =>
    refine fun hb hadm hΔ hd hp hc fresh _ _ _ hΔ_ih hd_ih => fun hwf hι hmem => ?_
    unfold ValidTypeDeclaration
    rw [hb]
    refine fun I hI => ⟨soundnessIn.wfCtx hwf hι (hΔ I hI), fun T hT =>
      hd_ih I hI T (by simp only [TypeDeclaration.codataTypes, hb]; exact hT) hwf hι fresh
        hmem rfl fun η => ⟨soundnessIn.wfCtx hwf hι (hΔ I hI) η, fun σ₁ σ₂ hσ => ?_⟩⟩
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
    (hι : ValidInterpretation ι sigM) (hwf : WfSig sigM) :
    (sig : Signature) → WfSig sig → sig <:+ sigM → sigM.ValidEntries ι sig
  | [], _, _ => fun _ he => nomatch he
  | e :: sig, h, hs => by
    have hrest := WfSig.validEntries hι hwf sig (Presuppositions.tail presuppositions h)
      ((List.suffix_cons e sig).trans hs)
    have hmem : e ∈ sigM := hs.subset List.mem_cons_self
    intro e' he'
    rcases List.mem_cons.1 he' with rfl | he'
    · refine ⟨hmem, ?_⟩
      cases h with
      | constantDefinition hdef _ _ =>
        have ⟨hA, _⟩ := hdef
        exact ⟨soundnessIn.wfConstantDefinition hwf hrest hdef,
          fun inst ρ => (soundnessIn.hasType hwf hrest (hA inst) ρ).empty⟩
      | constantDeclaration hdecl _ _ =>
        have ⟨hA⟩ := hdecl
        exact ⟨hι _ hmem, fun inst ρ => (soundnessIn.hasType hwf hrest (hA inst) ρ).empty⟩
      | typeDeclaration hdecl _ _ =>
        exact ⟨declarationSoundnessIn.wfTypeDeclaration hwf hrest hmem hdecl, trivial⟩
      | lifting hdecl _ _ _ =>
        exact ⟨declarationSoundnessIn.wfTypeDeclaration hwf hrest hmem hdecl, trivial⟩
    · exact hrest e' he'

/-- A well-formed signature holds its entries, gives them their meaning and checks the type of each
constant in the sort that its entry records. -/
theorem WfSig.validEntries_self {ι : Interpretation} {sig : Signature}
    (hι : ValidInterpretation ι sig) (h : WfSig sig) : sig.ValidEntries ι sig :=
  WfSig.validEntries hι h sig h (List.suffix_refl _)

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
  /-- A telescope whose entries live in given sorts, below a level, is meaningful.
  RFC: `\mathsf{sound}.\Theta_{\bar\kappa}` -/
  wfTelescopeSorts : ∀ {ι : Interpretation} {sig : Signature} {k : Nat} {Γ : Scope}
    {ps : List Parameter} {ctx : Context k Γ} {Θ : Telescope k Γ ps} {κs : List (Universe k)}
    {l : Level k},
      ValidInterpretation ι sig → WfTelescopeSorts sig ctx Θ κs l →
        ValidTelescopeSorts sig ι ctx Θ κs l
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
    {ps : List Parameter} {Θ : Telescope decl.levels Γ ps} {κs : List (Universe decl.levels)}
    {κ : Universe decl.levels},
      ValidInterpretation ι sig → WfSig sig → (.typeDeclaration decl :: sig₀) <:+ sig →
        κ = decl.sort I → HasInstanceArgs sig₀ ctx as (decl.params I) →
          WfFields sig₀ decl I @ν as ctx Θ κs κ →
          ValidFields sig ι ctx (decl.params I)
            (fun D => decl.blockInstance I D (.identity decl.scope)) as decl.varying
            (Θ.nestAt decl.names) Θ κs κ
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
            (fun D => decl.blockInstance I D (.identity decl.scope)) as decl.varying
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
    {ps : List Parameter} {Θ : Telescope decl.levels Γ ps} {κs : List (Universe decl.levels)}
    {κ : Universe decl.levels} (hι : ValidInterpretation ι sig) (h : WfSig sig)
    (hs : (.typeDeclaration decl :: sig₀) <:+ sig) (hκ : κ = decl.sort I)
    (has : HasInstanceArgs sig₀ ctx as (decl.params I))
    (hf : WfFields sig₀ decl I @ν as ctx Θ κs κ) :
    ValidFields sig ι ctx (decl.params I)
      (fun D => decl.blockInstance I D (.identity decl.scope)) as decl.varying
      (Θ.nestAt decl.names) Θ κs κ :=
  have h₀ := h.of_suffix hs
  have hent := WfSig.validEntries hι h sig₀
    (Presuppositions.tail presuppositions h₀) ((List.suffix_cons _ _).trans hs)
  declarationSoundnessIn.wfFields h hent
    (WfSig.fresh (e := .typeDeclaration decl) h₀) (hs.subset List.mem_cons_self) hκ
    (soundnessIn.hasInstanceArgs h hent has) hf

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
      (fun D => decl.blockInstance I D (.identity decl.scope)) as decl.varying
      (ds.nestAt decl.names) (ds.nestedAt @ν) ds κ :=
  have h₀ := h.of_suffix hs
  have hent := WfSig.validEntries hι h sig₀
    (Presuppositions.tail presuppositions h₀) ((List.suffix_cons _ _).trans hs)
  declarationSoundnessIn.wfDestructors h hent
    (WfSig.fresh (e := .typeDeclaration decl) h₀) (hs.subset List.mem_cons_self) hκ
    (soundnessIn.hasInstanceArgs h hent has) hd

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
    soundnessIn.wfCtx hw (hw.validEntries_self hι) h
  wfType hι h :=
    have hw := presuppositions.wfType h
    soundnessIn.wfType hw (hw.validEntries_self hι) h
  eqType hι h :=
    have hw := presuppositions.eqType h
    soundnessIn.eqType hw (hw.validEntries_self hι) h
  hasType hι h :=
    have hw := presuppositions.hasType h
    soundnessIn.hasType hw (hw.validEntries_self hι) h
  eqTerm hι h :=
    have hw := presuppositions.eqTerm h
    soundnessIn.eqTerm hw (hw.validEntries_self hι) h
  hasArgs hι h :=
    have hw := presuppositions.hasArgs h
    soundnessIn.hasArgs hw (hw.validEntries_self hι) h
  eqArgs hι h :=
    have hw := presuppositions.eqArgs h
    soundnessIn.eqArgs hw (hw.validEntries_self hι) h
  hasInstanceArgs hι h :=
    have hw := presuppositions.hasInstanceArgs h
    soundnessIn.hasInstanceArgs hw (hw.validEntries_self hι) h
  eqInstanceArgs hι h :=
    have hw := presuppositions.eqInstanceArgs h
    soundnessIn.eqInstanceArgs hw (hw.validEntries_self hι) h
  wfTelescope hι h :=
    have hw := presuppositions.wfTelescope h
    soundnessIn.wfTelescope hw (hw.validEntries_self hι) h
  wfTelescopeSorts hι h :=
    have hw := presuppositions.wfTelescopeSorts h
    soundnessIn.wfTelescopeSorts hw (hw.validEntries_self hι) h
  eqTelescope hι h :=
    have hw := presuppositions.eqTelescope h
    soundnessIn.eqTelescope hw (hw.validEntries_self hι) h
  wfDestructors := soundness_wfDestructors
  wfTypeDeclaration := soundness_wfTypeDeclaration

end Sic.Core
