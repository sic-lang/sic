module

public import Sic.Core.Soundness.Corecursors
public import Sic.Core.Soundness.Corecursors.NestedMaps.Resumed
import Sic.Core.Meaning.Judgments
import Sic.Core.Resumption.Positions
import Sic.Core.Resumption.Substitution
import Sic.Core.Soundness.Closed
import Sic.Core.Soundness.Corecursors.CodataMaps
import Sic.Core.Soundness.Levels
import Sic.Core.Soundness.Nesting.Positions
import Sic.Core.Soundness.Rules
import Sic.Core.Soundness.StructuralEquality
import Sic.Core.Soundness.Substitution
import Sic.Core.Substitution.Nesting
import Sic.Core.Syntax.Signature

/-!
# Soundness of the Corecursors with Nested Destructors

This module states that the rules `(corec)`, `(corec_≡)` and `(β)` of annex 15 of RFC 36 keep the
meaning of annex 21, as `Sic/Core/Soundness/Corecursors.lean` proves it of the other rules of the
corecursors, when a destructor is nested: its branch gives, below declared types that have a map,
the types of the positions of the states, and its observation resumes them, `Term.Resumed`.
The resumptions of two equal terms, at types that hold related types at their positions, are related
by the equality of the first type at its nesting, by the general step of
`Sic/Core/Soundness/Corecursors/NestedMaps.lean`: each one is a resumption at this type,
`NestPos.res_corec`, and at a position, both are those of a recursive destructor.

ADE have no declared types, and no corecursor.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading
open Sic.Math (IsPer)

section

variable {sig : Signature} {ι : Interpretation}

/-! ## Resumption of Equal Terms

The resumptions of two equal terms by two corecursors are related by the equality of the result at
its nesting, `NestRel.related`, once each one is a resumption at the type of the first side,
`NestPos.resumed`, whose positions hold types related to those of the first side. -/

/-- The nesting at the positions of a corecursor of the result `B` of a destructor. -/
theorem Term.blockNest_bind_corec {k : Nat} {Γ : Scope} (names : List Name) (B : Term k Γ) :
    (B.blockNest names).bind (fun D => .direct (Position.corec D)) =
      (B.blockNest names).map .corec :=
  let f : Name → Nest Position := fun D => .direct (.corec D)
  (Term.nest_bind f (m := Nest.marks names id) (m' := Nest.marks names Position.corec)
    (ν := Nesting.plain) (ν' := Nesting.plain) (Nest.marksBind_marks _ fun _ => rfl)
    (fun _ _ => rfl) B).trans (Term.blockNest_map names Position.corec B).symm

/-- What a corecursor of the block whose names are `names`, with the states `Ss` and the branches
`gs`, does at a position of its result: the resumption of the term, at an instance that `E` relates
to the type of the position. -/
def ResumeAction.corec (sig : Signature) (ι : Interpretation) (E : IndexRel (Term 0 []))
    (names : List Name) (r : Grade) (qs : List Quality) (ls : List (Level 0)) (ps : List Grade)
    (κ : Universe 0) (Ss : States 0 []) (gs : DestructorBranches 0 []) : ResumeAction Name :=
  fun D A x y => ∃ (A' x' : Term 0 []) (χ : Grade), E D A A' ∧ Term.Alike sig ι x' x ∧
    Term.Alike sig ι y (Term.observed names (some D) r qs ls ps A' Ss gs κ χ x')

theorem ResumeAction.corec_closed {E : IndexRel (Term 0 [])}
    (hE : ∀ D A A' B B', E D A A' → Term.LevelEquiv A B → Term.LevelEquiv A' B' → E D B B')
    {names : List Name} {r : Grade} {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    {κ : Universe 0} {Ss : States 0 []} {gs : DestructorBranches 0 []} :
    (ResumeAction.corec sig ι E names r qs ls ps κ Ss gs).Closed sig ι := by
  rintro D A A' x x' y y' hA hx hy ⟨B, x₀, χ, hB, hx₀, hy₀⟩
  exact ⟨B, x₀, χ, hE _ _ _ _ _ hB hA (.refl _), fun z => (hx₀ z).trans (hx z),
    fun z => (hy z).symm.trans (hy₀ z)⟩

/-- A term that a corecursor resumes at the second one of two types that hold related types at
their positions is resumed by it at the first one, whose positions are not propositions. -/
theorem NestPos.res_corec (hd : sig.Distinct) (hpre : sig.HasPrelude)
    (hU : (sig.interpret ι).SecondPasses) {E E' : IndexRel (Term 0 [])}
    (hE : ∀ D A A' B B', E D A A' → Term.LevelEquiv A B → Term.LevelEquiv A' B' → E D B B')
    (hprop : ∀ D A A' n, E' D A A' → ¬A.IsTypeOfSort sig .prop n) {names : List Name} {r : Grade}
    {qs : List Quality} {ls : List (Level 0)} {ps : List Grade} {κ : Universe 0} {χ : Grade}
    {Ss : States 0 []} {gs : DestructorBranches 0 []} {ν ν' : Nest Name}
    (hν : ν.bind (fun D => .direct (Position.corec D)) = ν.map .corec) {use : NestUse}
    {κ' : Universe 0} {A A' t w : Term 0 []} (h : NestPos sig ι E use κ' ν ν' A A')
    (hA : Term.Placed sig ι .direct (fun D A => ∃ A', E' D A A') ν A)
    (hw : Term.Resumed (sig.interpret ι) names r qs ls ps κ χ Ss gs (ν.map .corec) A' t w) :
    Res sig ι True false .direct (.corec sig ι E names r qs ls ps κ Ss gs) ν A t w := by
  refine h.resumed hd hpre hU hE (E₁ := fun D A => ∃ A', E' D A A')
    (g := fun D => .direct (.corec D)) (S := fun _ => Term.LevelEquiv) (A' := A')
    ⟨nofun, fun _ _ _ _ _ h₁ h₂ h => (h₁.symm.trans h).trans h₂, ResumeAction.corec_closed hE,
      ?_, ?_⟩
    hA ?_
    (hν ▸ hw)
  · rintro D A₁ A₂ A₃ χ x y - hA hr hw
    cases hw with
    | block =>
      refine ⟨A₃, x, χ, hE _ _ _ _ _ hA (.refl _) ?_, fun _ => .rfl, fun _ => .rfl⟩
      have h := hr.2 nofun fun x => Var.eta x
      rwa [Term.subst_id_of (fun _ => rfl), Term.subst_id_of (fun _ => rfl)] at h
  · rintro D A₁ ⟨_, hA⟩ ⟨n, hn⟩
    exact (hprop _ _ _ _ hA hn).elim
  · refine Term.ReadsAs.refl (fun _ _ => .refl _) ν ?_
    have h := hw.instancesAt
    rwa [Nest.source_corec] at h

/-- The positions of a type that a corecursor resumes, related to themselves, are placed, and those
of its nesting are the names at which it does. -/
theorem NestPos.placed_corec (hd : sig.Distinct) {E : IndexRel (Term 0 [])}
    (hE : ∀ D A A' B B', E D A A' → Term.LevelEquiv A B → Term.LevelEquiv A' B' → E D B B')
    {names : List Name} {r : Grade} {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    {κ : Universe 0} {χ : Grade} {Ss : States 0 []} {gs : DestructorBranches 0 []}
    {ν ν' : Nest Name} (hν : ν.bind (fun D => .direct (Position.corec D)) = ν.map .corec)
    {use : NestUse} {κ' : Universe 0} {A t w : Term 0 []} (h : NestPos sig ι E use κ' ν ν' A A)
    (hw : Term.Resumed (sig.interpret ι) names r qs ls ps κ χ Ss gs (ν.map .corec) A t w) :
    ν.bind (fun D => .direct D) = ν ∧
      Term.Placed sig ι .direct (fun D A => ∃ A', E D A A') ν A := by
  have hs : ν.bind (fun D => .direct D) = ν := by
    have h := Nest.source_bind (fun D => .direct (Position.corec D)) ν
    rw [hν, Nest.source_corec] at h
    exact h.symm
  refine ⟨hs, h.placed hd hE (fun D => .direct (.corec D)) ?_ (hν ▸ hw.mapped)⟩
  have hin := hw.instancesAt
  rw [Nest.source_corec] at hin
  exact hs.symm ▸ hin

/-- Terms that compute as the resumptions of two equal terms, by the corecursors with the states
`Ss₁` and `Ss₂`, at two types that hold related types at their positions, are related by the
equality of the first type at its nesting, whose positions hold `R`, when `R` relates the
resumptions of equal terms at the type of each position.
The positions of the first type are related to themselves, since the first corecursor resumes at an
instance equal to that of the position. -/
theorem NestRel.resumed (hd : sig.Distinct) (hpre : sig.HasPrelude)
    (hU : (sig.interpret ι).SecondPasses) {E₁ E₂ : IndexRel (Term 0 [])}
    (hE₁ : ∀ D A A' B B', E₁ D A A' → Term.LevelEquiv A B → Term.LevelEquiv A' B' → E₁ D B B')
    (hE₂ : ∀ D A A' B B', E₂ D A A' → Term.LevelEquiv A B → Term.LevelEquiv A' B' → E₂ D B B')
    (hprop : ∀ D A A' n, E₁ D A A' → ¬A.IsTypeOfSort sig .prop n) {names : List Name} {r : Grade}
    {qs : List Quality} {ls₁ ls₂ : List (Level 0)} {ps : List Grade} {κ : Universe 0}
    {χ₁ χ₂ : Grade} {Ss₁ Ss₂ : States 0 []} {gs₁ gs₂ : DestructorBranches 0 []}
    {R : Name → NestLeaf}
    (hR : ∀ (χ₁ χ₂ : Grade) (D : Name) (A A₁ A₂ x₁ x₂ y₁ y₂ : Term 0 []), E₁ D A A₁ → E₂ D A A₂ →
      ValidEqTerm₀ sig ι x₁ x₂ (Term.positionAt names κ r Grade.one Ss₁ D A) →
      Term.Alike sig ι y₁ (Term.observed names (some D) r qs ls₁ ps A₁ Ss₁ gs₁ κ χ₁ x₁) →
      Term.Alike sig ι y₂ (Term.observed names (some D) r qs ls₂ ps A₂ Ss₂ gs₂ κ χ₂ x₂) →
      R D A y₁ y₂)
    {ν ν₁ ν₂ : Nest Name} (hν : ν.bind (fun D => .direct (Position.corec D)) = ν.map .corec)
    {use₁ use₂ : NestUse} {κ₁ κ₂ : Universe 0} {A A' t₁ t₂ w₁ w₂ y₁ y₂ : Term 0 []}
    (h₁ : NestPos sig ι E₁ use₁ κ₁ ν ν₁ A A) (h₂ : NestPos sig ι E₂ use₂ κ₂ ν ν₂ A A')
    (hw₁ : Term.Resumed (sig.interpret ι) names r qs ls₁ ps κ χ₁ Ss₁ gs₁ (ν.map .corec) A t₁ w₁)
    (hw₂ : Term.Resumed (sig.interpret ι) names r qs ls₂ ps κ χ₂ Ss₂ gs₂ (ν.map .corec) A' t₂ w₂)
    (ht : ValidEqTerm₀ sig ι t₁ t₂ (A.positionsIn names κ r Grade.one Ss₁ ν))
    (hy₁ : Term.Alike sig ι y₁ w₁) (hy₂ : Term.Alike sig ι y₂ w₂) {n : Nat} {s : Quality}
    {F : TermRel} (hF : NestRel sig ι n (fun m _ => levelRel sig ι m) s (ν.map R) A F) :
    F y₁ y₂ := by
  obtain ⟨hs, hpl⟩ := h₁.placed_corec hd hE₁ hν hw₁
  refine (hF.related (names := names) (κ := κ) (r := r) (Ss := Ss₁) hd (q := .direct)
    (q₂ := .direct) (σ := fun _ => .plain) (R := R) ?_ rfl ?_
    ((h₁.res_corec hd hpre hU hE₁ hprop hν hpl hw₁).congr hd (ResumeAction.corec_closed hE₁)
      (.refl _) (fun _ => .rfl) fun z => (hy₁ z).symm)
    ((h₂.res_corec hd hpre hU hE₂ hprop hν hpl hw₂).congr hd (ResumeAction.corec_closed hE₂)
      (.refl _) (fun _ => .rfl) fun z => (hy₂ z).symm)).1
  · rintro D A x₁ x₂ y₁ y₂ hx ⟨A₁, x₁', χ₁, hA₁, hx₁, hy₁⟩ ⟨A₂, x₂', χ₂, hA₂, hx₂, hy₂⟩
    refine ⟨hR χ₁ χ₂ D A A₁ A₂ x₁' x₂' y₁ y₂ hA₁ hA₂ ?_ hy₁ hy₂, fun n hn =>
      (hprop _ _ _ _ hA₁ hn).elim⟩
    have hx := (NestEq.plain_iff hd).1 hx
    simp only [Term.positionsIn] at hx
    exact ((hx.resumed_right hd (.inr hx₂)).symm.resumed_right hd (.inr hx₁)).symm
  · rw [Nest.bind_plain, NestEq.plain_iff hd]
    exact hs.symm ▸ ht

/-- The relation of an instance of a codata type that computes to a proposition relates any terms
when it relates two. -/
theorem NestRel.inst_prop (hd : sig.Distinct) {n : Nat} {below : LevelRel.Below n} {s : Quality}
    {νs : List (Nest NestLeaf)} {A : Term 0 []} {F : TermRel}
    (h : NestRel sig ι n below s (.inst νs) A F) (hp : ComputesToProp sig ι A)
    {x y x' y' : Term 0 []} (hF : F x y) : F x' y' := by
  cases h with
  | codata h hI hA _ _ hκ =>
    subst hA
    obtain ⟨v, hv, m, b, hb⟩ := hp
    cases Computesι.det hd hv (Whnf.inst ..).computes
    exact absurd (((levelRel_prop_iff.1 hb).isTypeOfSort.unique hd
      (.inst h.1 (h.2.2 ▸ TypeDeclaration.codata_name_mem_names h.2.1) hI rfl)).1.trans hκ)
      nofun
  | data h hI hA _ _ hκ =>
    subst hA
    obtain ⟨v, hv, m, b, hb⟩ := hp
    cases Computesι.det hd hv (Whnf.inst ..).computes
    exact absurd (((levelRel_prop_iff.1 hb).isTypeOfSort.unique hd
      (.inst h.1 (h.2.2 ▸ TypeDeclaration.name_mem_names h.2.1) hI rfl)).1.trans hκ)
      nofun
  | codataProp | dataProp => exact hF

/-- The corecursors of the block from related states, at related instances whose arguments that
do not vary are those of `as₁` at `σ₁`, are equal at their instance: the closed part of `(corec_≡)`,
which the relation of run time also reads, at every state that an observation resumes into. -/
theorem ValidEqTerm₀.corecStates (hd : sig.Distinct) {decl : TypeDeclaration}
    (hdecl : .typeDeclaration decl ∈ sig) (hv : ValidTypeDeclaration sig ι decl)
    {qs : List Quality} {ls₁ : List (Level 0)} {ps : List Grade}
    (hI : decl.AsMany qs ls₁ ps)
    (hadm : decl.constraint hI.inst) (hpre' : decl.HasPositions hI.inst → sig.HasPrelude)
    (hnq : decl.HasNested hI.inst → (decl.sort hI.inst).quality = .type)
    {r : Grade}
    (hU : (sig.interpret ι).SecondPasses)
    (hres : decl.Resumes (sig.interpret ι) hI r)
    {Γ : Scope} {ctx : Context 0 Γ} {as₁ : InstanceArgs 0 Γ decl.scope}
    {Ss₁ Ss₂ : States 0 Γ} {gs₁ gs₂ : DestructorBranches 0 Γ}
    (hSs : ∀ j T', decl.codataTypes[j]? = some T' →
      ∃ (ps'' : List Parameter) (S₁' S₂' : Telescope 0 (Γ.extend decl.varyingParams.length) ps''),
        Ss₁.get j = some ⟨decl.varyingParams.length, ps'', S₁'⟩ ∧
        Ss₂.get j = some ⟨decl.varyingParams.length, ps'', S₂'⟩)
    (hg : CorecBranchesEqValid sig ι ctx decl qs ls₁ ps hI as₁ r Ss₁ gs₁ gs₂)
    {σ₁ σ₂ : Subst 0 [] Γ} (hσ : EqSubst sig ι ctx σ₁ σ₂) {j₀ : Nat}
    {T₀ : CodataType decl.sorts decl.grades decl.levels decl.scope} {ps₀ : List Parameter}
    {S₀ : Telescope 0 (Γ.extend decl.varyingParams.length) ps₀}
    {a₀ a₀' : InstanceArgs 0 [] decl.scope} {ts₀ ts₀' : Args 0 [] ps₀}
    (hj₀ : decl.codataTypes[j₀]? = some T₀)
    (hS₀ : Ss₁.get j₀ = some ⟨decl.varyingParams.length, ps₀, S₀⟩)
    (ha₀ : EqSubst sig ι hI.params
      a₀.toSubst a₀'.toSubst)
    (hu₀ : InstanceArgs.LevelEquiv (a₀.uniform decl.varying)
      ((as₁.subst σ₁).uniform decl.varying))
    (hts₀ : EqSubst sig ι (Context.empty.append
      (S₀.subst (Subst.append σ₁ (a₀.varying decl.varying).toSubst))) ts₀.toSubst ts₀'.toSubst) :
    ValidEqTerm₀ sig ι (.corec r T₀.name qs ls₁ ps a₀ ts₀.terms (Ss₁.subst σ₁) (gs₁.subst σ₁))
      (.corec r T₀.name qs ls₁ ps a₀' ts₀'.terms (Ss₂.subst σ₂) (gs₂.subst σ₂))
      (.inst T₀.name qs ls₁ ps a₀) := by
  have hnd := hd.nodup hdecl
  have hn := TypeDeclaration.codataTypes_nodup hnd
  let L := hI.levelSubst
  let ρ : Fin decl.levels → Nat := fun i => (L i).closedValue
  have hEa := decl.eqArgs_isPer hI (hv.params hI.inst hadm ρ)
  have hEi := decl.instanceRel_indexData (sig := sig) (ι := ι) hI (hv.params hI.inst hadm ρ)
  -- The arguments of the states are equal at the types of an instance `a°` equal to that of the
  -- first corecursor, at which a position holds the state.
  let corecPairs : Name → InstanceArgs 0 [] decl.scope → TermRel := fun D' a v w =>
    ∃ (j : Nat) (T' : CodataType decl.sorts decl.grades decl.levels decl.scope)
      (ps'' : List Parameter) (S' : Telescope 0 (Γ.extend decl.varyingParams.length) ps'')
      (a₀ a₂ : InstanceArgs 0 [] decl.scope) (ts₁ ts₂ : Args 0 [] ps''),
      decl.codataTypes[j]? = some T' ∧ T'.name = D' ∧
      Ss₁.get j = some ⟨decl.varyingParams.length, ps'', S'⟩ ∧
      EqSubst sig ι hI.params a.toSubst a₀.toSubst ∧ EqSubst sig ι hI.params a.toSubst a₂.toSubst ∧
      InstanceArgs.LevelEquiv (a.uniform decl.varying) ((as₁.subst σ₁).uniform decl.varying) ∧
      EqSubst sig ι (Context.empty.append
        (S'.subst (Subst.append σ₁ (a₀.varying decl.varying).toSubst))) ts₁.toSubst ts₂.toSubst ∧
      v = .corec r D' qs ls₁ ps a ts₁.terms (Ss₁.subst σ₁) (gs₁.subst σ₁) ∧
      w = .corec r D' qs ls₁ ps a₂ ts₂.terms (Ss₂.subst σ₂) (gs₂.subst σ₂)
  refine ValidEqTerm₀.corec hd hdecl hv hI hadm corecPairs ?_ (List.mem_of_getElem? hj₀)
    ⟨j₀, T₀, ps₀, S₀, a₀, a₀', ts₀, ts₀', hj₀, rfl, hS₀, hEa.left ha₀, ha₀, hu₀, hts₀, rfl, rfl⟩
  rintro T' hT' a v w ⟨j, T'', ps'', S', a₀, a₂, ts₁, ts₂, hj, hn', hSj, h₀a, ha, hu, hts,
    rfl, rfl⟩
  cases List.eq_of_nodup_map hn (List.mem_of_getElem? hj) hT' hn'
  let Pos : InstanceArgs 0 [] decl.scope → IndexRel (Term 0 []) := fun b =>
    ((decl.params hI.inst).atLevels ρ).positionRel sig ι
      (fun D => (decl.blockInstance hI.inst D (.identity decl.scope)).atLevels ρ)
      decl.varying a.toSubst b.toSubst
  -- Equal positions resume, at instances of the block related to that of the position, to
  -- corecursors that the candidate relates, or to equal terms already built.
  have hleaf : sig.HasPrelude → ∀ (χ χ₁ χ₂ : Grade) (D'' : Name)
      (A A₁ A₂ x₁ x₂ y₁ y₂ : Term 0 []), D'' ∈ decl.names → Pos a D'' A A₁ → Pos a₂ D'' A A₂ →
      ValidEqTerm₀ sig ι x₁ x₂ (Term.positionAt decl.names hI.sort r χ (Ss₁.subst σ₁) D'' A) →
      ((decl.sort hI.inst).quality = .type → Term.Alike sig ι y₁
        (Term.observed decl.names (some D'') r qs ls₁ ps A₁ (Ss₁.subst σ₁) (gs₁.subst σ₁) hI.sort
          χ₁ x₁)) →
      ((decl.sort hI.inst).quality = .type → Term.Alike sig ι y₂
        (Term.observed decl.names (some D'') r qs ls₁ ps A₂ (Ss₂.subst σ₂) (gs₂.subst σ₂) hI.sort
          χ₂ x₂)) →
      (∃ v' w', ((decl.sort hI.inst).quality = .type →
          Computesι sig ι y₁ v' ∧ Computesι sig ι y₂ w') ∧
        ((∃ a', decl.instanceRel sig ι hI.inst ρ D'' (.inst D'' qs ls₁ ps a') A ∧
            corecPairs D'' a' v' w') ∨
          (decl.sort hI.inst).quality = .prop ∧ ValidEqTerm₀ sig ι v' w' A)) ∨
        ValidEqTerm₀ sig ι y₁ y₂ A := by
    intro hpr χ χ₁ χ₂ D'' A A₁ A₂ x₁ x₂ y₁ y₂ hD hE₁ hE₂ hx hy₁ hy₂
    obtain ⟨T₃, hT₃, rfl⟩ := TypeDeclaration.mem_names_of_codataTypes hT' hD
    obtain ⟨j₃, hj₃⟩ := List.mem_iff_getElem?.1 hT₃
    obtain ⟨ps₃, S₃, S₃', hS₃, hS₃'⟩ := hSs j₃ T₃ hj₃
    have hst₁ : (Ss₁.subst σ₁).stateOf decl.names T₃.name =
        some ⟨decl.varyingParams.length, ps₃, S₃.subst (Subst.liftN _ σ₁), Ss₁.sorts j₃⟩ := by
      rw [States.stateOf_subst, States.stateOf_of_get hnd hj₃ hS₃]
      rfl
    have hst₂ : (Ss₂.subst σ₂).stateOf decl.names T₃.name =
        some ⟨decl.varyingParams.length, ps₃, S₃'.subst (Subst.liftN _ σ₂), Ss₂.sorts j₃⟩ := by
      rw [States.stateOf_subst, States.stateOf_of_get hnd hj₃ hS₃']
      rfl
    obtain ⟨lsa, _, a', a'₁, rfl, rfl, hlsa, _, ha₁, _, hu₁⟩ :=
      decl.positionRel_inv_args hI (hv.params hI.inst hadm _) hE₁
    obtain ⟨_, _, _, a'₂, e, rfl, _, _, ha₂, _, _⟩ :=
      decl.positionRel_inv_args hI (hv.params hI.inst hadm _) hE₂
    cases e
    simp only [Term.positionAt, hst₁, Term.varyingTerms, InstanceArgs.varyingTerms_varyingParams,
      Telescope.instantiateTerms_terms] at hx
    simp only [Term.observed, hst₁, InstanceArgs.varyingTerms_varyingParams,
      Telescope.instantiateTerms_terms] at hy₁
    simp only [Term.observed, hst₂, InstanceArgs.varyingTerms_varyingParams,
      Telescope.instantiateTerms_terms] at hy₂
    rcases ValidEqTerm₀.positions_inv hpr hx with
      ⟨z₁, z₂, ⟨_, _, _, _, _, hz₁⟩, ⟨_, _, _, _, _, hz₂⟩, hz⟩ |
      ⟨t₁, t₂, ⟨_, _, _, _, _, ht₁⟩, ⟨_, _, _, _, _, ht₂⟩, ht⟩
    · obtain ⟨us₁, us₂, hp₁, hp₂, hus⟩ := ValidEqTerm₀.pack_inv hpr _ _ _ hz
      rw [Telescope.subst_liftN_subst₀_closed] at hus
      exact .inl ⟨_, _, fun hs =>
        ⟨(hy₁ hs _).2 ⟨RedStar.resume_next hpr hz₁.1 us₁ hp₁ hs, .corec _ _ _ _ _ _ _ _ _⟩,
          (hy₂ hs _).2 ⟨RedStar.resume_next hpr hz₂.1 us₂ hp₂ hs, .corec _ _ _ _ _ _ _ _ _⟩⟩,
        .inl ⟨a'₁, hEi.levelEquiv _ _ _ _ (decl.instanceRel_inst hI T₃.name (hEa.symm ha₁))
            (.inst _ _ _ hlsa (InstanceArgs.LevelEquiv.refl _)), j₃, T₃, ps₃, S₃, a', a'₂, us₁, us₂,
          hj₃, rfl, hS₃, hEa.symm ha₁, hEa.trans (hEa.symm ha₁) ha₂, hu₁.trans hu, hus, rfl, rfl⟩⟩
    · cases hs : (decl.sort hI.inst).quality
      · have e₁ := fun z => (hy₁ hs z).trans
          (Computesι.redStar_iff hd (RedStar.resume_done hpr ht₁.1 hs))
        have e₂ := fun z => (hy₂ hs z).trans
          (Computesι.redStar_iff hd (RedStar.resume_done hpr ht₂.1 hs))
        exact .inr ((ht.congr_computes hd (.inr fun z => (e₁ z).symm)).symm.congr_computes hd
          (.inr fun z => (e₂ z).symm)).symm
      · exact .inl ⟨t₁, t₂, nofun, .inr ⟨rfl, ht⟩⟩
  refine ⟨a₂, r, r, ts₁.terms, ts₂.terms, Ss₁.subst σ₁, Ss₂.subst σ₂, gs₁.subst σ₁,
    gs₂.subst σ₂, ha, rfl, rfl,
    fun d p q ς ps₁ Ξ Θ B ψ hpos bs₁ bs₂ hbs hcp hrq hri hnp hnp₁ => ?_⟩
  have h₀' : sig.HasCodataType T'.name decl T' := ⟨hdecl, List.mem_of_getElem? hj, rfl⟩
  have hmem := TypeDeclaration.mem_codataCases_of hj hpos.mem
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hmem
  let c : decl.CodataCase hI.inst := ⟨i, j, T', d, p, q, ς, ps₁, Ξ, Θ, B, ψ, hi, hpos⟩
  obtain ⟨g₁, g₂, hg₁, hg₂⟩ := hg.1 c ps'' S' hSj
  have hθ : Subst.LevelEquiv _ _ :=
    hpos.obsSubstOf_corec_withVarying (ls := ls₁) r hu ts₁.terms (Ss₁.subst σ₁) (gs₁.subst σ₁)
  have hbs' := EqSubst.levelEquiv (Context.LevelEquiv.append .empty
    (Telescope.LevelEquiv.subst hθ (Telescope.LevelEquiv.refl _))) hbs
  rw [← InstanceArgs.boundVarying_subst_append,
    ← States.subst_rename_weakenN_append σ₁ (a.varying decl.varying),
    ← DestructorBranches.subst_rename_weakenN_append σ₁ (a.varying decl.varying)] at hbs'
  -- The branch gives the equality of the arguments of the states at the first corecursor.
  have hbv := hg.2 c ps'' S' g₁ g₂ hSj hg₁ hg₂
  have hctx := ValidCtx₀.append_left hbv.1.1
  have hσa := EqSubst.append_varyingTelescope hI.inst L as₁
    (hσ.left (ValidCtx₀.append_left (ValidCtx₀.append_left hctx))) h₀a hu
  replace hts := (EqSubst.telescope_iff hctx hσa _ _).2 hts
  have hb := ValidEqTerm₀.corecBranch hpos
    hbv
    (EqSubst.append_varyingTelescope hI.inst L as₁ hσ ha hu) hts hbs'
  rw [InstanceArgs.boundVarying_subst_append, States.subst_rename_weakenN_append,
    DestructorBranches.subst_rename_weakenN_append] at hb
  have hTba : Term.LevelEquiv
      ((B.substLevels L).subst (Subst.append (hpos.obsSubstOf T'.name qs ls₁ ps
        (((as₁.subst σ₁).uniform decl.varying).withVarying (a.varying decl.varying))
        (.corec r T'.name qs ls₁ ps
          (((as₁.subst σ₁).uniform decl.varying).withVarying (a.varying decl.varying))
          ts₁.terms (Ss₁.subst σ₁) (gs₁.subst σ₁))) bs₁.toSubst))
      ((B.substLevels L).subst (Subst.append (hpos.obsSubstOf T'.name qs ls₁ ps a
        (.corec r T'.name qs ls₁ ps a ts₁.terms (Ss₁.subst σ₁) (gs₁.subst σ₁)))
        bs₁.toSubst)) :=
    Term.LevelEquiv.subst (Subst.LevelEquiv.append hθ.symm (Subst.LevelEquiv.refl _))
      (Term.LevelEquiv.refl _)
  -- The observations of the corecursors step to the resumptions of their branches.
  obtain ⟨w₁, hw₁⟩ := hres hj hpos (Subst.append (hpos.obsSubstOf T'.name qs ls₁ ps a
      (.corec r T'.name qs ls₁ ps a ts₁.terms (Ss₁.subst σ₁) (gs₁.subst σ₁))) bs₁.toSubst)
    (Ss₁.subst σ₁) (gs₁.subst σ₁) (g₁.subst (Subst.append (Subst.append (Subst.append σ₁
      (a.varying decl.varying).toSubst) ts₁.toSubst) bs₁.toSubst))
  obtain ⟨w₂, hw₂⟩ := hres hj hpos (Subst.append (hpos.obsSubstOf T'.name qs ls₁ ps a₂
      (.corec r T'.name qs ls₁ ps a₂ ts₂.terms (Ss₂.subst σ₂) (gs₂.subst σ₂))) bs₂.toSubst)
    (Ss₂.subst σ₂) (gs₂.subst σ₂) (g₂.subst (Subst.append (Subst.append (Subst.append σ₂
      (a₂.varying decl.varying).toSubst) ts₂.toSubst) bs₂.toSubst))
  have hred₁ := fun hκ => Red.beta_corec (ι := ι) hd h₀' hI hi hpos hκ hg₁ σ₁ ts₁ bs₁
    (D' := T'.name) (qs' := qs) (ls' := ls₁) (ps'' := ps) (as' := a) (hw := hw₁)
  have hred₂ := fun hκ => Red.beta_corec (ι := ι) hd h₀' hI hi hpos hκ hg₂ σ₂ ts₂ bs₂
    (D' := T'.name) (qs' := qs) (ls' := ls₁) (ps'' := ps) (as' := a₂) (hw := hw₂)
  have hpr : B.blockNest decl.names ≠ .plain → sig.HasPrelude := fun hN =>
    hpre' ⟨j, T', hpos.index, hj, by rw [hpos.nestAt_index]; exact hN⟩
  cases hbn : B.blockNest decl.names with
  | plain =>
    rw [hbn] at hw₁ hw₂
    cases hw₁
    cases hw₂
    simp only [Term.branchResult, hbn, Term.positionsIn] at hb
    replace hb := hb.levelEquiv (Term.LevelEquiv.refl _) (Term.LevelEquiv.refl _) hTba
    cases hq : hpos.sort.quality
    · exact .inl (((ValidEqTerm₀.red_iff hd (hred₂ hq)).2
        ((ValidEqTerm₀.red_iff hd (hred₁ hq)).2 hb).symm).symm)
    · exact .inl (hb.prop_any hd (hcp (Term.blockName_eq_none_of_plain hbn) hq))
  | direct D'' =>
    have hbn' := (Term.blockNest_eq_direct B).1 hbn
    have hq := hrq D'' hbn'
    rw [hbn] at hw₁ hw₂
    cases hw₁
    cases hw₂
    simp only [Term.branchResult, hbn, Term.positionsIn] at hb
    have hTb := Term.LevelEquiv.positionsIn decl.names r (ψ.constant.getD .unrestrictedUnrestricted)
      hI.sort.quality (Level.equivalence.refl hI.sort.level) (States.LevelEquiv.refl (Ss₁.subst σ₁))
      (.direct D'') hTba
    simp only [Term.positionsIn] at hTb
    have hP := hri D'' hbn' _ _ hbs
    rcases hleaf (hpr (hbn ▸ nofun)) _ _ _ D'' _ _ _ _ _ _ _ (Term.blockName_mem hbn')
        ⟨(hEi.isPer D'').left hP.1, hP.2.1, hP.2.1⟩ hP
        (hb.levelEquiv (Term.LevelEquiv.refl _) (Term.LevelEquiv.refl _) hTb)
        (fun hs _ => Computesι.red_iff hd (hred₁ (hq.trans hs)))
        (fun hs _ => Computesι.red_iff hd (hred₂ (hq.trans hs))) with h | h
    · exact .inr (.inl ⟨D'', hbn', h⟩)
    · exact .inl h
  | inst νs =>
    have hbn' : B.blockName decl.names = none := by
      cases hb' : B.blockName decl.names with
      | none => rfl
      | some _ => exact nomatch hbn.symm.trans ((Term.blockNest_eq_direct B).2 hb')
    have hpr' := hpr (hbn ▸ nofun)
    have hq' := hnq ⟨j, T', hpos.index, νs, hj, (hpos.nestAt_index _).trans hbn⟩
    refine .inr (.inr ⟨νs, rfl, fun R _ hleaf' F hF => ?_⟩)
    rw [hbn] at hw₁ hw₂
    replace hb := hb.levelEquiv (Term.LevelEquiv.refl _) (Term.LevelEquiv.refl _)
      (Term.LevelEquiv.branchResult _ _ _ _ _ _ hTba)
    simp only [Term.branchResult, hbn] at hb
    rw [Term.positionsIn_inst _ _ _ _ .one] at hb
    -- The positions are instances of the block, which is a universe of types.
    have hprop : ∀ D A A' k, D ∈ decl.names ∧ Pos a D A A' → ¬A.IsTypeOfSort sig .prop k :=
      fun _ _ _ k h =>
        decl.positionRel_not_prop hd hdecl hI (hv.params hI.inst hadm _) hq' h.1 h.2 k
    have hres' : ∀ {y₁ y₂ : Term 0 []}, _ → _ → F y₁ y₂ := fun hy₁ hy₂ =>
      NestRel.resumed hd hpr' hU
        (E₁ := fun D A A' => D ∈ decl.names ∧ Pos a D A A')
        (E₂ := fun D A A' => D ∈ decl.names ∧ Pos a₂ D A A')
        (fun _ _ _ _ _ h h₁ h₂ => ⟨h.1, Context.positionRel_levelEquiv h.2 h₁ h₂⟩)
        (fun _ _ _ _ _ h h₁ h₂ => ⟨h.1, Context.positionRel_levelEquiv h.2 h₁ h₂⟩) hprop
        (fun χ₁ χ₂ D A A₁ A₂ x₁ x₂ y₁ y₂ h₁ h₂ hx hy₁ hy₂ =>
          hleaf' D A A₂ y₁ y₂ h₁.1 h₂.2 (hleaf hpr' _ χ₁ χ₂ D A A₁ A₂ x₁ x₂ y₁ y₂ h₁.1 h₁.2 h₂.2 hx
            (fun _ => hy₁) fun _ => hy₂))
        (hbn ▸ Term.blockNest_bind_corec decl.names B)
        ((hnp₁ νs hbn).restrict (hbn ▸ Term.blockNest_all decl.names B)
          (hbn ▸ Term.blockNest_all decl.names B))
        ((hnp νs hbn _ _ hbs).restrict (hbn ▸ Term.blockNest_all decl.names B)
          (hbn ▸ Term.blockNest_all decl.names B)) hw₁ hw₂ hb hy₁ hy₂ hF
    cases hq : hpos.sort.quality
    · exact hres' (fun _ => Computesι.red_iff hd (hred₁ hq))
        (fun _ => Computesι.red_iff hd (hred₂ hq))
    · exact NestRel.inst_prop hd hF (hcp hbn' hq)
        (hres' (fun _ => Iff.rfl) fun _ => Iff.rfl)

/-- `(corec_≡)` keeps the meaning.

ADE: [`prod-congᵛ`][ADE], in `Definition/LogicalRelation/Substitution/Introductions/Sigma.agda`. -/
theorem ValidEqTermΓ.corec {sigT : Signature} {Γ : Scope} {ctx : Context 0 Γ}
    (hent : sig.ValidEntries ι sigT) {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sigT.HasCodataType D decl T) {qs : List Quality} {ls₁ ls₂ : List (Level 0)}
    {ps : List Grade} (hI₁ : decl.AsMany qs ls₁ ps)
    (hI₂ : decl.AsMany qs ls₂ ps)
    (hadm : decl.constraint hI₁.inst)
    (hpre : decl.HasPositions hI₁.inst → sigT.HasPrelude)
    (hnq : decl.HasNested hI₁.inst → (decl.sort hI₁.inst).quality = .type)
    {r : Grade}
    (hU : (sig.interpret ι).SecondPasses)
    (hres : decl.Resumes (sig.interpret ι) hI₁ r)
    {as₁ as₂ : InstanceArgs 0 Γ decl.scope}
    (has : ValidEqInstanceArgsΓ sig ι ctx as₁ as₂
      hI₁.params)
    (hls : ∀ i, hI₁.levelSubst i ≈ hI₂.levelSubst i)
    {Ss₁ Ss₂ : States 0 Γ} {gs₁ gs₂ : DestructorBranches 0 Γ} {h' : Nat}
    {ps' : List Parameter} {S₁ : Telescope 0 (Γ.extend decl.varyingParams.length) ps'}
    {ss₁ ss₂ : Args 0 Γ ps'} (hh : decl.codataTypes[h']? = some T)
    (hS₁ : Ss₁.get h' = some ⟨decl.varyingParams.length, ps', S₁⟩)
    (hss : ValidEqArgsΓ sig ι ctx ss₁ ss₂ (S₁.subst₀ (as₁.varying decl.varying).toSubst₀))
    (hSs : ∀ j T', decl.codataTypes[j]? = some T' →
      ∃ (ps'' : List Parameter) (S₁' S₂' : Telescope 0 (Γ.extend decl.varyingParams.length) ps''),
        Ss₁.get j = some ⟨decl.varyingParams.length, ps'', S₁'⟩ ∧
        Ss₂.get j = some ⟨decl.varyingParams.length, ps'', S₂'⟩)
    (hg : CorecBranchesEqValid sig ι ctx decl qs ls₁ ps hI₁ as₁ r Ss₁ gs₁ gs₂) :
    ValidEqTermΓ sig ι ctx (.corec r D qs ls₁ ps as₁ ss₁.terms Ss₁ gs₁)
      (.corec r D qs ls₂ ps as₂ ss₂.terms Ss₂ gs₂) (.inst D qs ls₁ ps as₁) := by
  obtain ⟨h₀, hv⟩ := hent.hasCodataType h
  have hctx := has.1
  have hd := hctx.distinct
  have hD : T.name = D := h.2.2
  subst hD
  have hpre' : decl.HasPositions hI₁.inst → sig.HasPrelude :=
    fun he e he' => (hent e (hpre he e he')).1
  have hcl : ∀ σ₁ σ₂, EqSubst sig ι ctx σ₁ σ₂ →
      ValidEqTerm₀ sig ι
        (.corec r T.name qs ls₁ ps (as₁.subst σ₁) (ss₁.subst σ₁).terms (Ss₁.subst σ₁)
          (gs₁.subst σ₁))
        (.corec r T.name qs ls₁ ps (as₂.subst σ₂) (ss₂.subst σ₂).terms (Ss₂.subst σ₂)
          (gs₂.subst σ₂))
        (.inst T.name qs ls₁ ps (as₁.subst σ₁)) := fun σ₁ σ₂ hσ => by
    have hss₀ : EqSubst sig ι (Context.empty.append (S₁.subst (Subst.append σ₁
        ((as₁.subst σ₁).varying decl.varying).toSubst))) (ss₁.subst σ₁).toSubst
        (ss₂.subst σ₂).toSubst := by
      have h := hss.2 σ₁ σ₂ hσ
      rwa [Telescope.subst_subst₀_toSubst₀, ← InstanceArgs.varying_subst,
        Telescope.subst_liftN_subst₀_closed] at h
    exact ValidEqTerm₀.corecStates hd h₀.1 hv hI₁ hadm hpre' hnq hU hres hSs hg hσ hh hS₁
      (has.2 σ₁ σ₂ hσ) (InstanceArgs.LevelEquiv.refl _) hss₀
  refine ⟨⟨hctx, fun σ₁ σ₂ hσ => ?_⟩, fun σ₁ σ₂ hσ => ?_⟩
  · have hI := (ValidEqTerm₀.instCodata hd h₀ hv hI₁ hadm (has.2 σ₁ σ₂ hσ)).trans
      (ValidEqTerm₀.instCodata hd h₀ hv hI₁ hadm (has.2 σ₂ σ₂ (hσ.right hctx))).symm
    show ValidEqType₀ sig ι (.inst T.name qs ls₁ ps (as₁.subst σ₁))
      (.inst T.name qs ls₁ ps (as₁.subst σ₂))
    revert hI
    rw [TypeDeclaration.AsMany.sort, TypeDeclaration.sortAt, Universe.substLevels]
    cases (decl.sort hI₁.inst).quality
    · exact ValidEqTerm₀.univType
    · exact ValidEqTerm₀.propType
  · rw [Term.corec_subst, Term.corec_subst]
    exact (hcl σ₁ σ₂ hσ).levelEquiv (Term.LevelEquiv.refl _)
      (.corec r T.name qs ps (Level.ListEquiv.of_getFin hI₁.levels hI₂.levels hls)
        (InstanceArgs.LevelEquiv.refl _) (Terms.LevelEquiv.refl _) (States.LevelEquiv.refl _)
        (DestructorBranches.LevelEquiv.refl _))
      (Term.LevelEquiv.refl _)

/-- `(corec)` keeps the meaning. -/
theorem ValidTermΓ.corec {sigT : Signature} {Γ : Scope} {ctx : Context 0 Γ}
    (hent : sig.ValidEntries ι sigT) {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sigT.HasCodataType D decl T) {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hI : decl.AsMany qs ls ps)
    (hadm : decl.constraint hI.inst)
    (hpre : decl.HasPositions hI.inst → sigT.HasPrelude)
    (hnq : decl.HasNested hI.inst → (decl.sort hI.inst).quality = .type)
    {r : Grade}
    (hU : (sig.interpret ι).SecondPasses)
    (hres : decl.Resumes (sig.interpret ι) hI r)
    {as : InstanceArgs 0 Γ decl.scope}
    (has : ValidInstanceArgsΓ sig ι ctx as
      hI.params)
    {Ss : States 0 Γ} {gs : DestructorBranches 0 Γ} {h' : Nat} {ps' : List Parameter}
    {S : Telescope 0 (Γ.extend decl.varyingParams.length) ps'} {ss : Args 0 Γ ps'}
    (hh : decl.codataTypes[h']? = some T)
    (hS : Ss.get h' = some ⟨decl.varyingParams.length, ps', S⟩)
    (hss : ValidArgsΓ sig ι ctx ss (S.subst₀ (as.varying decl.varying).toSubst₀))
    (hSs : ∀ j T', decl.codataTypes[j]? = some T' →
      ∃ (ps'' : List Parameter) (S' : Telescope 0 (Γ.extend decl.varyingParams.length) ps''),
        Ss.get j = some ⟨decl.varyingParams.length, ps'', S'⟩)
    (hg : CorecBranchesValid sig ι ctx decl qs ls ps hI as r Ss gs) :
    ValidTermΓ sig ι ctx (.corec r D qs ls ps as ss.terms Ss gs) (.inst D qs ls ps as) :=
  ValidEqTermΓ.corec hent h hI hI hadm hpre hnq hU hres has (fun _ => Level.equivalence.refl _)
    hh hS
    hss (fun j T' hj => have ⟨ps'', S', hS'⟩ := hSs j T' hj; ⟨ps'', S', S', hS', hS'⟩) hg

/-- `(β)` keeps the meaning.

ADE: [`β-redᵛ`][ADE], in `Definition/LogicalRelation/Substitution/Introductions/Pi.agda`.

ADE: [`Σ-β₁ᵛ`][ADE], in `Definition/LogicalRelation/Substitution/Introductions/Sigma/Strong.agda`.

ADE: [`Σ-β₂ᵛ`][ADE], in
`Definition/LogicalRelation/Substitution/Introductions/Sigma/Strong.agda`. -/
theorem ValidEqTermΓ.beta {sigT : Signature} {Γ : Scope} {ctx : Context 0 Γ}
    (hent : sig.ValidEntries ι sigT) {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sigT.HasCodataType D decl T) {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hI : decl.AsMany qs ls ps)
    (hadm : decl.constraint hI.inst)
    (hpre : decl.HasPositions hI.inst → sigT.HasPrelude)
    (hnq : decl.HasNested hI.inst → (decl.sort hI.inst).quality = .type)
    {r : Grade}
    (hU : (sig.interpret ι).SecondPasses)
    (hres : decl.Resumes (sig.interpret ι) hI r)
    {as : InstanceArgs 0 Γ decl.scope}
    (has : ValidInstanceArgsΓ sig ι ctx as
      hI.params)
    {Ss : States 0 Γ} {gs : DestructorBranches 0 Γ} {h' i : Nat} {ps' : List Parameter}
    {S : Telescope 0 (Γ.extend decl.varyingParams.length) ps'} {ss : Args 0 Γ ps'} {d : Name}
    {p q ς : Grade} {ps₀ : List Parameter} {Ξ₀ : Scope} {Θ₀ : Telescope decl.levels Ξ₀ ps₀}
    {B₀ : Term decl.levels (Ξ₀.extend ps₀.length)} {ψ₀ : ResultOwnership Grade ps₀.length}
    {g : Term 0 (((Γ.extend decl.varyingParams.length).extend ps'.length).extend ps₀.length)}
    {bs : Args 0 Γ ps₀} (hh : decl.codataTypes[h']? = some T)
    (hS : Ss.get h' = some ⟨decl.varyingParams.length, ps', S⟩)
    (hss : ValidArgsΓ sig ι ctx ss (S.subst₀ (as.varying decl.varying).toSubst₀))
    (hi : decl.codataCases[i]? = some (h', T, d))
    (hpos : (T.body hI.inst).Pos d p q ς Ξ₀ Θ₀ B₀ ψ₀)
    (hgi : gs.get i = some ⟨decl.varyingParams.length, ps'.length, ps₀.length, g⟩)
    (hbs : ValidArgsΓ sig ι ctx bs ((Θ₀.substLevels hI.levelSubst).subst
      (hpos.obsSubstOf D qs ls ps as (Term.corec r D qs ls ps as ss.terms Ss gs))))
    (hSs : ∀ j T', decl.codataTypes[j]? = some T' →
      ∃ (ps'' : List Parameter) (S' : Telescope 0 (Γ.extend decl.varyingParams.length) ps''),
        Ss.get j = some ⟨decl.varyingParams.length, ps'', S'⟩)
    (hg : CorecBranchesValid sig ι ctx decl qs ls ps hI as r Ss gs) {w : Term 0 Γ}
    (hw : Term.Resumed (sig.interpret ι) decl.names r qs ls ps
      hI.sort
      (ψ₀.constant.getD .unrestrictedUnrestricted) Ss gs ((B₀.blockNest decl.names).map .corec)
      (((B₀.substLevels hI.levelSubst).subst
        (Subst.liftN _ (hpos.obsSubstOf D qs ls ps as
          (Term.corec r D qs ls ps as ss.terms Ss gs)))).instantiate bs)
      (((g.instantiate ((bs.rename (Ren.weakenN _)).rename (Ren.weakenN ps'.length))).instantiate
        (ss.rename (Ren.weakenN _))).instantiate (as.varying decl.varying)) w) :
    ValidEqTermΓ sig ι ctx (.obs D qs ls ps as (.corec r D qs ls ps as ss.terms Ss gs) d bs.terms) w
      (((B₀.substLevels hI.levelSubst).subst
        (Subst.liftN _ (hpos.obsSubstOf D qs ls ps as
          (Term.corec r D qs ls ps as ss.terms Ss gs)))).instantiate bs) := by
  have hc := ValidTermΓ.corec hent h hI hadm hpre hnq hU hres has hh hS hss hSs hg
  have hobs := ValidEqTermΓ.obs hent h hI hI hadm hpos has (fun _ => Level.equivalence.refl _)
    hc hbs
  obtain ⟨h₀, hv⟩ := hent.hasCodataType h
  have hctx := has.1
  have hd := hctx.distinct
  have hD : T.name = D := h.2.2
  subst hD
  refine ⟨hobs.1, fun σ₁ σ₂ hσ => ?_⟩
  cases hq : hpos.sort.quality
  case prop =>
    have hσ₁ := hσ.left hctx
    have scope_subst {a} (x : Var Ξ₀ a) := hpos.obsSubstOf_subst σ₁ T.name qs ls ps as
      (.corec r T.name qs ls ps as ss.terms Ss gs) x
    have hbs' := hbs.2 σ₁ σ₁ hσ₁
    rw [Telescope.subst_subst_of scope_subst] at hbs'
    have hp : ComputesToProp sig ι ((((B₀.substLevels hI.levelSubst).subst
        (Subst.liftN _ (hpos.obsSubstOf T.name qs ls ps as
          (Term.corec r T.name qs ls ps as ss.terms Ss gs)))).instantiate bs).subst σ₁) := by
      rw [Term.instantiate_subst, Term.subst_subst_of (Subst.liftN_subst_of _ scope_subst)]
      exact (ValidEqTerm₀.obs hd h₀ hv hI hadm hpos (has.2 σ₁ σ₁ hσ₁) (hc.2 σ₁ σ₁ hσ₁)
        hbs').2.2 hq
    exact (hobs.2 σ₁ σ₂ hσ).prop_any hd hp
  have scope_subst₂ : ∀ {a} (x : Var Ξ₀ a),
      (hpos.obsSubstOf T.name qs ls ps as (.corec r T.name qs ls ps as ss.terms Ss gs) x).subst
        (Subst.liftN a.params.length σ₂) =
      hpos.obsSubstOf T.name qs ls ps (as.subst σ₂) (.corec r T.name qs ls ps (as.subst σ₂)
        (ss.subst σ₂).terms (Ss.subst σ₂) (gs.subst σ₂)) x := fun x => by
    rw [hpos.obsSubstOf_subst]
    simp only [Term.subst, ← Args.terms_subst]
  have hw₂ := hw.subst σ₂
  rw [Term.instantiate₃_subst_closed, Term.instantiate_subst,
    Term.subst_subst_of (Subst.liftN_subst_of _ scope_subst₂), Term.instantiate_eq_subst,
    Term.subst_append, ← InstanceArgs.varying_subst] at hw₂
  have hred := Red.beta_corec (ι := ι) hd h₀ hI hi hpos hq hgi σ₂ (ss.subst σ₂) (bs.subst σ₂)
    (D' := T.name) (qs' := qs) (ls' := ls) (ps'' := ps) (as' := as.subst σ₂) (hw := hw₂)
  have h₁ := hobs.2 σ₁ σ₂ hσ
  simp only [Term.subst, ← Args.terms_subst] at h₁
  have h₂ := ((ValidEqTerm₀.red_iff hd hred).1 h₁.symm).symm
  simp only [Term.subst, ← Args.terms_subst]
  exact h₂

end

end Sic.Core
