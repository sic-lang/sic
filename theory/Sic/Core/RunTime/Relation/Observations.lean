module

public import Sic.Core.RunTime.Relation
public import Sic.Core.Soundness.DeclaredTypes
import Sic.Core.Erasure.Renaming
import Sic.Core.Meaning.Judgments
import Sic.Core.Meaning.Uniqueness
import Sic.Core.RunTime.Monotonicity
import Sic.Core.RunTime.Relation.Computation
import Sic.Core.RunTime.Relation.DeclaredTypes
import Sic.Core.RunTime.Relation.Levels
import Sic.Core.RunTime.Subsumption
import Sic.Core.Soundness.Closed
import Sic.Core.Soundness.Corecursors
import Sic.Core.Soundness.Levels
import Sic.Core.Soundness.Rules
import Sic.Core.Soundness.Substitution
import Sic.Core.Syntax.Signature

/-!
# Run Time of the Observations

This module states the relation of run time of the destructors of a codata type, and that the
observations are valid at run time, `(d)`.
The relation is what a corecursor and the recursive result of a nested field both need, apart from
what their values are, so that neither module of them imports the other.

The formation gives the destructors of a proposition grades without use at run time, so that no
observation of a proof runs.

ADE have no codata types.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {sig : Signature} {ι : Interpretation} {P : Program}

/-! ## Agreement at the Positions

An instance of a codata type of a universe is related at run time by `(®)` to the addresses that the
relation of its type relates.
The relation of run time that a nesting of the names of a block gives a type, at relations of its
positions that agree with `(®)` on the instances that a relation `E` between the instances of the
block relates, is `(®)` at the type on the terms that the equality relates to themselves, when the
relation of the type at relations that agree on `E` is the relation of a type at the other side,
all these relations being the same at instances equal up to the values of their levels.
The relations of run time of the block of a codata type of a universe agree so with `(®)`. -/

theorem RunsAs.iff_of_runUnivRel (hd : sig.Distinct) {n : Nat} {A : Term 0 []} {R : RunRel}
    (hA : Computesι sig ι A A) (hR : RunUnivRel sig ι P n (fun m _ => levelRel sig ι m) A R)
    (H : Heap) (t : Term 0 []) (a : Nat) :
    RunsAs sig ι P H t a A ↔ R.computed sig ι H t a := by
  refine ⟨fun ⟨v, hv, h⟩ => ?_, fun h => ⟨A, hA, .inr ⟨R, .univ _ (levelRel_run_iff.2 hR), h⟩⟩⟩
  cases Computesι.det hd hA hv
  rcases h with ⟨_, _, hk⟩ | ⟨R', hR', htR⟩
  · exact (RunUnivRel.not_prop hd hR (levelRel_prop_iff.1 hk)).elim
  · exact (RunRel.computed_congr (HasRun.unique hd hR' (.univ _ (levelRel_run_iff.2 hR))) H t
      a).1 htR

theorem RunNestRel.runsAs_of_agree (hd : sig.Distinct) {n : Nat} {names : List Name}
    {E : IndexRel (Term 0 [])} {Q : Name → RunNestLeaf} {νs : List (Nest Name)}
    (hνs : Nest.All (· ∈ names) (.inst νs)) (hE : ∀ D B₁ B₂, E D B₁ B₂ → E D B₁ B₁)
    (hQ : ∀ D B₁ B₂, E D B₁ B₂ → ∀ H t a, Q D B₁ H t a ↔
      (D ∈ names → RunsAs sig ι P H t a B₂) ∧ (D ∉ names → Q D B₂ H t a))
    (hQI : ∀ D, Term.LevelInvariant (Q D)) {A₁ A₂ : Term 0 []}
    (h₁ : ∀ Q₁ Q₂ : Name → RunNestLeaf, (∀ D, Term.LevelInvariant (Q₁ D)) →
      (∀ D, Term.LevelInvariant (Q₂ D)) →
      (∀ D B₁ B₂, E D B₁ B₂ → ∀ H t a, Q₁ D B₁ H t a ↔ Q₂ D B₂ H t a) → ∃ R,
        RunNestRel sig ι P n (fun m _ => levelRel sig ι m) (Nest.map Q₁ (.inst νs)) A₁ R ∧
        RunNestRel sig ι P n (fun m _ => levelRel sig ι m) (Nest.map Q₂ (.inst νs)) A₂ R)
    (hA : ∃ κ₁ : Universe 0, κ₁.quality ≤ .type ∧ κ₁.level.closedValue ≤ n ∧
      ValidEqTerm₀ sig ι A₁ A₁ (.sort κ₁))
    {R : RunRel}
    (hR : RunNestRel sig ι P n (fun m _ => levelRel sig ι m) (Nest.map Q (.inst νs)) A₁ R)
    (H : Heap) (t : Term 0 []) (a : Nat) :
    (ValidEqTerm₀ sig ι t t A₁ → R H t a → RunsAs sig ι P H t a A₁) ∧
      (RunsAs sig ι P H t a A₁ → R H t a) := by
  let V : Name → RunNestLeaf := fun D B H t a =>
    (D ∈ names → RunsAs sig ι P H t a B) ∧ (D ∉ names → Q D B H t a)
  have hVV : ∀ D B₁ B₂, E D B₁ B₂ → ∀ H t a, V D B₁ H t a ↔ V D B₂ H t a :=
    fun D B₁ B₂ hB H t a => (hQ D B₁ B₁ (hE D B₁ B₂ hB) H t a).symm.trans (hQ D B₁ B₂ hB H t a)
  have hVI : ∀ D, Term.LevelInvariant (V D) := RunNestLeaf.levelInvariant_runsAsOr hd hQI
  obtain ⟨R₁, h₁₁, h₁₂⟩ := h₁ Q V hQI hVI hQ
  obtain ⟨R₂, h₂₁, h₂₂⟩ := h₁ V V hVI hVI hVV
  have hV : Nest.All (fun Y => ∀ A H t a, Y A H t a ↔ RunsAs sig ι P H t a A)
      (Nest.map V (.inst νs)) :=
    Nest.All.map_rel₃ (r := fun (Y : RunNestLeaf) (_ _ : RunNestLeaf) =>
        ∀ A H t a, Y A H t a ↔ RunsAs sig ι P H t a A) (f := V) (g := V) (h := V)
      (fun D hD A H t a => ⟨fun h => h.1 hD, fun h => ⟨fun _ => h, fun h' => absurd hD h'⟩⟩) hνs
  have heq : R H t a ↔ R₂ H t a :=
    (levelRel_runNest_unique hd hR h₁₁ H t a).trans (levelRel_runNest_unique hd h₁₂ h₂₂ H t a)
  exact ⟨fun ht hr => h₂₁.runsAs hV (fun _ => hA) ht (heq.1 hr),
    fun hr => heq.2 (h₂₁.of_runsAs hd hV (fun _ => hA) hr)⟩

theorem ValidTypeDeclaration.gfpRunLeaf_agree (hd : sig.Distinct) {decl : TypeDeclaration}
    (hdecl : .typeDeclaration decl ∈ sig) (hv : ValidTypeDeclaration sig ι decl)
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} (hT : T ∈ decl.codataTypes)
    {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hI : decl.AsMany qs ls ps)
    (hadm : decl.constraint hI.inst) (hs : (decl.sort hI.inst).quality = .type) (D : Name)
    (B₁ B₂ : Term 0 [])
    (hB : decl.instanceRel sig ι hI.inst (fun i => (hI.levelSubst i).closedValue) D B₁ B₂)
    (H : Heap) (t : Term 0 []) (a : Nat) :
    RunBlockFamily.leaf sig ι
        (Family.gfp (decl.instanceRel sig ι hI.inst fun i => (hI.levelSubst i).closedValue)
          (CodataType.runBlockStep decl.codataTypes
            fun X => decl.runDesRelAt sig ι hI P (X.leaf sig ι))) D B₁ H t a ↔
      (D ∈ decl.names → RunsAs sig ι P H t a B₂) ∧
      (D ∉ decl.names → RunBlockFamily.leaf sig ι
        (Family.gfp (decl.instanceRel sig ι hI.inst fun i => (hI.levelSubst i).closedValue)
          (CodataType.runBlockStep decl.codataTypes
            fun X => decl.runDesRelAt sig ι hI P (X.leaf sig ι))) D B₂ H t a) := by
  have hE := decl.instanceRel_indexData (sig := sig) (ι := ι) hI (hv.params hI.inst hadm _)
  rw [RunBlockFamily.leaf_iff hE.keepsSupport Family.gfp_respects ((hE.isPer D).left hB),
    RunBlockFamily.leaf_iff hE.keepsSupport Family.gfp_respects ((hE.isPer D).right hB)]
  have hc := RunRel.computed_congr (sig := sig) (ι := ι)
    (fun H v a => Family.gfp_respects (F := CodataType.runBlockStep decl.codataTypes
      fun X => decl.runDesRelAt sig ι hI P (X.leaf sig ι)) D B₁ B₂ hB (H, v, a)) H t a
  by_cases hD : D ∈ decl.names
  · obtain ⟨T', hT', rfl⟩ := TypeDeclaration.mem_names_of_codataTypes hT hD
    obtain ⟨-, ls₂, -, b₂, -, rfl, -, hls₂, -⟩ :=
      decl.instanceRel_inv hI (hv.params hI.inst hadm _) hB
    rw [RunsAs.iff_of_runUnivRel hd (Whnf.inst ..).computes
      (hv.codataRunUnivRel_at hd hdecl hI hadm hs P hT' hls₂
        ((hE.isPer _).right hB))]
    exact hc.trans ⟨fun h => ⟨fun _ => h, fun h' => absurd hD h'⟩, fun h => h.1 hD⟩
  · exact hc.trans ⟨fun h => ⟨fun h' => absurd h' hD, fun _ => h⟩, fun h => h.2 hD⟩

/-! ## Relation of the Destructors

The relation of run time of the destructors of a codata type holds of observations and of the
address of a value when the observations are equal at equal arguments, destructor by destructor, and
when the observation of the value by each destructor whose grade is used at run time, at arguments
related to addresses, evaluates to an address to which the observation is related at the result of
the destructor.
A result with a position is related by the relation that its nesting gives it, whose positions
hold the relation `Q`.
Such a result computes to types of sorts of the quality `type` when the destructor has a sort of
this quality, since the meaning of the destructors gives the result the sort of the destructor when
the instances at the positions are types of the sort of the block. -/

theorem RunDesRel.of_obs (hd : sig.Distinct) {κ : Universe 0} {k' : Nat} {names : List Name}
    {E Pos : IndexRel (Term 0 [])} {Q : Name → RunNestLeaf} (L : Fin k' → Level 0)
    (hPos : ∀ D ∈ names, ∀ B₁ B₂, Pos D B₁ B₂ → ValidEqTerm₀ sig ι B₁ B₂ (.sort κ)) :
    {Γ : Scope} → {ns : List Name} → (ds : Destructors k' Γ ns) → {rs : Nat → Nest Name} →
      {nested : Nat → Bool} → {θ θ' : Subst 0 [] Γ} →
      ValidEqDestructors₀ sig ι κ names E Pos rs nested (ds.substLevels L) θ θ' →
      {D : Name} → {S : RunObsRel} →
      RunDesRel sig ι P κ.level.closedValue (fun m _ => levelRel sig ι m) D
        (fun i => (rs i).map Q) (ds.substLevels L) θ S →
      {H : Heap} → {o : Observations} → {a : Nat} →
      (∀ (d : Name) (p q ς : Grade) (ps : List Parameter) (Ξ : Scope) (Θ : Telescope k' Ξ ps)
        (B : Term k' (Ξ.extend ps.length)) (ψ : ResultOwnership Grade ps.length)
        (hpos : ds.Pos d p q ς Ξ Θ B ψ) (ts us : Args 0 [] ps),
        EqSubst sig ι (Context.empty.append ((Θ.substLevels L).subst (hpos.obsSubst o θ)))
          ts.toSubst us.toSubst → (∀ D', rs hpos.index ≠ .direct D') →
        (hpos.sort.quality = .prop → ComputesToProp sig ι
          ((B.substLevels L).subst (Subst.append (hpos.obsSubst o θ) ts.toSubst))) →
        ValidEqTerm₀ sig ι ((o d ps).subst ts.toSubst) ((o d ps).subst us.toSubst)
          ((B.substLevels L).subst (Subst.append (hpos.obsSubst o θ) ts.toSubst))) →
      (∀ (d : Name) (p q ς : Grade) (ps : List Parameter) (Ξ : Scope) (Θ : Telescope k' Ξ ps)
        (B : Term k' (Ξ.extend ps.length)) (ψ : ResultOwnership Grade ps.length)
        (hpos : ds.Pos d p q ς Ξ Θ B ψ) (i : Nat), p ∉ Mode.oneOne.erased →
        sig.destructorCase D d = some i → ∀ H', H.Extends H' → ∀ (ts : Args 0 [] ps)
        (bs : List Nat),
        EqSubst sig ι (Context.empty.append ((Θ.substLevels L).subst (hpos.obsSubst o θ)))
          ts.toSubst ts.toSubst →
        RunsAsArgs sig ι P H' (Parameter.grades ps) ts bs
          ((Θ.substLevels L).subst (hpos.obsSubst o θ)) →
        (∀ D', rs hpos.index = .direct D' →
          Pos D' ((B.substLevels L).subst (Subst.append (hpos.obsSubst o θ) ts.toSubst))
            ((B.substLevels L).subst (Subst.append (hpos.obsSubst o θ') ts.toSubst))) →
        (∀ νs, rs hpos.index = .inst νs → NestPos sig ι false Pos .map (.inst νs) (.inst νs)
          ((B.substLevels L).subst (Subst.append (hpos.obsSubst o θ) ts.toSubst))
          ((B.substLevels L).subst (Subst.append (hpos.obsSubst o θ') ts.toSubst))) →
        (∀ νs, rs hpos.index = .inst νs → hpos.sort.quality = .type →
          ((B.substLevels L).subst (Subst.append (hpos.obsSubst o θ) ts.toSubst)).ComputesToType
            sig ι) →
        ∀ R : RunRel, (∀ νs, rs hpos.index = .inst νs →
          RunNestRel sig ι P κ.level.closedValue (fun m _ => levelRel sig ι m)
            (Nest.map Q (.inst νs))
            ((B.substLevels L).subst (Subst.append (hpos.obsSubst o θ) ts.toSubst)) R) →
        ∀ ϖ', ∃ w H'' tr, EvalObs P ϖ' H' a i (ψ.map Grade.run) ς.run (ps.map (·.usage.run))
          (ps.map (·.requirement.run)) bs w H'' tr ∧
          (rs hpos.index = .plain → RunsAs sig ι P H'' ((o d ps).subst ts.toSubst) w
            ((B.substLevels L).subst (Subst.append (hpos.obsSubst o θ) ts.toSubst))) ∧
          (∀ νs, rs hpos.index = .inst νs → R H'' ((o d ps).subst ts.toSubst) w) ∧
          ∀ D', rs hpos.index = .direct D' →
            Q D' ((B.substLevels L).subst (Subst.append (hpos.obsSubst o θ) ts.toSubst)) H''
              ((o d ps).subst ts.toSubst) w) →
      S H o a
  | _, _, .nil, _, _, _, _, _, _, _, h, _, _, _, _, _ => by
    cases h
    trivial
  | _, _, .cons (d := d) (ps := ps) p q ς Θ B _ ψ ds, rs, _, θ, θ', hm, D, S, h,
      H, o, a, hv, hr => by
    have ihm := levelRel_isPer_lt (ι := ι) hd κ.level.closedValue
    rw [Destructors.substLevels] at hm
    replace hm := hm.cons_inv
    obtain ⟨hΘm, hm⟩ := hm
    have hv' := fun d' p' q' ς' ps' Ξ' Θ' B' ψ' (hpos : ds.Pos d' p' q' ς' Ξ' Θ' B' ψ') =>
      hv d' p' q' ς' ps' Ξ' Θ' B' ψ' (.there hpos)
    have hrec : ∀ (d' : Name) (p' q' ς' : Grade) (ps' : List Parameter) (Ξ' : Scope)
        (Θ' : Telescope k' Ξ' ps') (B' : Term k' (Ξ'.extend ps'.length))
        (ψ' : ResultOwnership Grade ps'.length) (hpos : ds.Pos d' p' q' ς' Ξ' Θ' B' ψ') (i : Nat),
        p' ∉ Mode.oneOne.erased → sig.destructorCase D d' = some i → ∀ H', H.Extends H' →
        ∀ (ts : Args 0 [] ps') (bs : List Nat),
        EqSubst sig ι (Context.empty.append ((Θ'.substLevels L).subst
          (hpos.obsSubst o (Subst.snoc (e := .secondOrder ps ψ) θ (o d ps))))) ts.toSubst
          ts.toSubst →
        RunsAsArgs sig ι P H' (Parameter.grades ps') ts bs ((Θ'.substLevels L).subst
          (hpos.obsSubst o (Subst.snoc (e := .secondOrder ps ψ) θ (o d ps)))) →
        (∀ D', rs (hpos.index + 1) = .direct D' →
          Pos D' ((B'.substLevels L).subst (Subst.append
              (hpos.obsSubst o (Subst.snoc (e := .secondOrder ps ψ) θ (o d ps))) ts.toSubst))
            ((B'.substLevels L).subst (Subst.append
              (hpos.obsSubst o (Subst.snoc (e := .secondOrder ps ψ) θ' (o d ps))) ts.toSubst))) →
        (∀ νs, rs (hpos.index + 1) = .inst νs → NestPos sig ι false Pos .map (.inst νs) (.inst νs)
          ((B'.substLevels L).subst (Subst.append
            (hpos.obsSubst o (Subst.snoc (e := .secondOrder ps ψ) θ (o d ps))) ts.toSubst))
          ((B'.substLevels L).subst (Subst.append
            (hpos.obsSubst o (Subst.snoc (e := .secondOrder ps ψ) θ' (o d ps))) ts.toSubst))) →
        (∀ νs, rs (hpos.index + 1) = .inst νs → hpos.sort.quality = .type →
          ((B'.substLevels L).subst (Subst.append
            (hpos.obsSubst o (Subst.snoc (e := .secondOrder ps ψ) θ (o d ps))) ts.toSubst)
            ).ComputesToType sig ι) →
        ∀ R : RunRel, (∀ νs, rs (hpos.index + 1) = .inst νs →
          RunNestRel sig ι P κ.level.closedValue (fun m _ => levelRel sig ι m)
            (Nest.map Q (.inst νs))
            ((B'.substLevels L).subst (Subst.append
              (hpos.obsSubst o (Subst.snoc (e := .secondOrder ps ψ) θ (o d ps))) ts.toSubst)) R) →
        ∀ ϖ', ∃ w H'' tr, EvalObs P ϖ' H' a i (ψ'.map Grade.run) ς'.run (ps'.map (·.usage.run))
          (ps'.map (·.requirement.run)) bs w H'' tr ∧
          (rs (hpos.index + 1) = .plain →
            RunsAs sig ι P H'' ((o d' ps').subst ts.toSubst) w
              ((B'.substLevels L).subst (Subst.append
                (hpos.obsSubst o (Subst.snoc (e := .secondOrder ps ψ) θ (o d ps))) ts.toSubst))) ∧
          (∀ νs, rs (hpos.index + 1) = .inst νs → R H'' ((o d' ps').subst ts.toSubst) w) ∧
          ∀ D', rs (hpos.index + 1) = .direct D' →
            Q D' ((B'.substLevels L).subst (Subst.append
              (hpos.obsSubst o (Subst.snoc (e := .secondOrder ps ψ) θ (o d ps))) ts.toSubst)) H''
              ((o d' ps').subst ts.toSubst) w :=
      fun d' p' q' ς' ps' Ξ' Θ' B' ψ' hpos i hp hi H' hH' ts bs hτ hbs he hn hc R hR ϖ' => by
        obtain ⟨w, H'', tr, hev, h₁, h₂, h₃⟩ :=
          hr d' p' q' ς' ps' Ξ' Θ' B' ψ' (.there hpos) i hp hi H' hH' ts bs hτ hbs he hn hc R hR
            ϖ'
        exact ⟨w, H'', tr, hev, h₁, h₂, h₃⟩
    have hgr : ∀ l (p' : Parameter), ps[l]? = some p' → Parameter.grades ps l ∉ Mode.oneOne.erased →
        p'.usage ∉ Mode.oneOne.erased := fun _ _ hl h => Parameter.grades_of_getElem? hl ▸ h
    split at hm
    · rename_i hr0
      obtain ⟨-, hds⟩ := hm
      have hnd : ∀ D', rs 0 ≠ .direct D' := fun D' h => nomatch hr0.symm.trans h
      cases h with
      | recursive _ hrs | nested _ hrs => simp [hr0, Nest.map] at hrs
      | @cons _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SΘ RΘ i hi hΘ hRΘ F R hB hF hR G hG _ =>
        have hSp := TelRel.isPer hd ihm (fun _ => .plain) hΘ
        have hT := TelRel.eqSubst_iff_plain hd hΘ
        have hA : AbstractionRel SΘ F (o d ps) (o d ps) := fun ts us hts => by
          have htt := hSp.left hts
          obtain ⟨v, hv''⟩ := hB ts htt
          exact (hF ts htt v hv'').of_validEqTerm hv'' (hv d p q ς ps _ Θ B ψ .here ts us
            ((hT ts us).1 hts) hnd fun hq => ⟨v, hv'', (hF ts htt v hv'').isProp hq⟩)
        have hcond : ∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append ((Θ.substLevels L).subst θ))
            τ₁ τ₂ → ValidEqTerm₀ sig ι ((o d ps).subst τ₁) ((o d ps).subst τ₂)
              ((B.substLevels L).subst (Subst.append θ τ₁)) := fun τ₁ τ₂ hτ => by
          obtain ⟨ts, rfl⟩ := Subst.exists_args ps @τ₁
          obtain ⟨us, rfl⟩ := Subst.exists_args ps @τ₂
          have hts := (hT ts us).2 hτ
          have htt := hSp.left hts
          obtain ⟨v, hv''⟩ := hB ts htt
          exact (hF ts htt v hv'').validEqTerm hd hv'' (hA ts us hts)
        refine ⟨hA, fun hp H' hH' ts bs hts ϖ' => ?_, RunDesRel.of_obs hd L hPos ds
          (hds _ _ hcond) (hG _ hA) hv' hrec⟩
        have htt := RunTelRel.fieldsRel hd ihm hRΘ (fun _ => rfl) _ _ hΘ (fun _ => rfl) H'
          ts.terms bs hts
        have hτ := (hT ts ts).1 htt
        have hbs := RunsAsArgs.of_runTelRel_plain hRΘ _ hgr ts hτ bs hts
        obtain ⟨w, H'', tr, hev, hw, -⟩ :=
          hr d p q ς ps _ Θ B ψ .here i hp hi H' hH' ts bs hτ hbs
            (fun D' hD' => nomatch hr0.symm.trans hD')
            (fun νs' hνs' => nomatch hr0.symm.trans hνs')
            (fun νs' hνs' => nomatch hr0.symm.trans hνs') (fun _ _ _ => True)
            (fun νs' hνs' => nomatch hr0.symm.trans hνs') ϖ'
        obtain ⟨v, hv''⟩ := hB ts htt
        exact ⟨w, H'', tr, hev, RunFieldRel.of_runsAs hd (hR ts htt v hv'') hv'' (hw hr0)⟩
    · rename_i D' hr0
      obtain ⟨-, hBD, hds⟩ := hm
      cases h with
      | cons _ _ _ _ _ _ _ _ _ _ _ hrs | nested _ hrs => simp [hr0, Nest.map] at hrs
      | recursive hi hrs hRΘ R hR G hG =>
        simp only [hr0, Nest.map, Nest.direct.injEq] at hrs
        subst hrs
        obtain ⟨SΘ, hΘ₁, -⟩ := hΘm.telRel hd
        have hT := TelRel.eqSubst_iff_plain hd hΘ₁
        refine ⟨fun hp H' hH' ts bs hts ϖ' => ?_, RunDesRel.of_obs hd L hPos ds
          (hds (o d ps) (o d ps)) (hG _) hv' hrec⟩
        have htt := RunTelRel.fieldsRel hd ihm hRΘ (fun _ => rfl) _ _ hΘ₁ (fun _ => rfl) H'
          ts.terms bs hts
        have hτ := (hT ts ts).1 htt
        have hbs := RunsAsArgs.of_runTelRel_plain hRΘ _ hgr ts hτ bs hts
        obtain ⟨w, H'', tr, hev, -, -, hw⟩ :=
          hr d p q ς ps _ Θ B ψ .here _ hp hi H' hH' ts bs hτ hbs
            (fun D'' hD'' => by
              cases hr0.symm.trans hD''
              exact hBD _ _ hτ)
            (fun νs' hνs' => nomatch hr0.symm.trans hνs')
            (fun νs' hνs' => nomatch hr0.symm.trans hνs') (fun _ _ _ => True)
            (fun νs' hνs' => nomatch hr0.symm.trans hνs') ϖ'
        exact ⟨w, H'', tr, hev, (hR ts H' bs hts H'' _ w).2 (hw D' hr0)⟩
    · rename_i νs hr0
      obtain ⟨hκ₁, hBn, hds⟩ := hm
      cases h with
      | cons _ _ _ _ _ _ _ _ _ _ _ hrs | recursive _ hrs => simp [hr0, Nest.map] at hrs
      | nested hi hrs hRΘ R hR G hG =>
        obtain ⟨SΘ, hΘ₁, -⟩ := hΘm.telRel hd
        have hT := TelRel.eqSubst_iff_plain hd hΘ₁
        refine ⟨fun hp H' hH' ts bs hts ϖ' => ?_, RunDesRel.of_obs hd L hPos ds
          (hds (o d ps) (o d ps)) (hG _) hv' hrec⟩
        have htt := RunTelRel.fieldsRel hd ihm hRΘ (fun _ => rfl) _ _ hΘ₁ (fun _ => rfl) H'
          ts.terms bs hts
        have hτ := (hT ts ts).1 htt
        have hbs := RunsAsArgs.of_runTelRel_plain hRΘ _ hgr ts hτ bs hts
        -- The result type is of the sort of the destructor, as the meaning of the destructors
        -- gives it when the positions are types of the sort of the block.
        obtain ⟨w₀, hw₀, k, hk⟩ := ((hBn _ _ hτ).2.2.2 hPos).1.isTypeOfSort
        have hR0 := hR ts H' bs hts
        simp only [hr0] at hR0
        obtain ⟨w, H'', tr, hev, -, hw, -⟩ :=
          hr d p q ς ps _ Θ B ψ .here _ hp hi H' hH' ts bs hτ hbs
            (fun D'' hD'' => nomatch hr0.symm.trans hD'')
            (fun νs' hνs' => by
              cases hr0.symm.trans hνs'
              exact (hBn _ _ hτ).2.2.1)
            (fun νs' _ hq v hv => ⟨k, Computesι.det hd hw₀ hv ▸ (hq ▸ hk :)⟩) _
            (fun νs' hνs' => by
              cases hr0.symm.trans hνs'
              exact hR0) ϖ'
        exact ⟨w, H'', tr, hev, hw νs hr0⟩

/-- Reads the telescopes and the results that the clauses of the relation carry, where
`RunDesRel.of_obs` reads the meaning of the destructors, as `DesRel.of_positions` does for the
equality. -/
theorem RunDesRel.of_positions (hd : sig.Distinct) {n : Nat} {k' : Nat} (L : Fin k' → Level 0) :
    {Γ : Scope} → {ns : List Name} → (ds : Destructors k' Γ ns) →
      {rs : Nat → Nest RunNestLeaf} →
      (∀ i, rs i = .plain ∨ ∃ Y, rs i = .direct Y) → {D : Name} → {θ : Subst 0 [] Γ} →
      {S : RunObsRel} →
      RunDesRel sig ι P n (fun m _ => levelRel sig ι m) D rs (ds.substLevels L) θ S →
      {H : Heap} → {o : Observations} → {a : Nat} →
      (∀ (d : Name) (p q ς : Grade) (ps : List Parameter) (Ξ : Scope) (Θ : Telescope k' Ξ ps)
        (B : Term k' (Ξ.extend ps.length)) (ψ : ResultOwnership Grade ps.length)
        (hpos : ds.Pos d p q ς Ξ Θ B ψ), rs hpos.index = .plain → ∀ SΘ : FieldsRel,
        TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain)
          ((Θ.substLevels L).subst (hpos.obsSubst o θ)) SΘ →
        ∀ (ts us : Args 0 [] ps), SΘ ts.terms us.terms → ∀ (v : Term 0 []) (F : TermRel),
        Computesι sig ι
          ((B.substLevels L).subst (Subst.append (hpos.obsSubst o θ) ts.toSubst)) v →
        FieldRel sig ι n (fun m _ => levelRel sig ι m) hpos.sort.quality v F →
        F ((o d ps).subst ts.toSubst) ((o d ps).subst us.toSubst)) →
      (∀ (d : Name) (p q ς : Grade) (ps : List Parameter) (Ξ : Scope) (Θ : Telescope k' Ξ ps)
        (B : Term k' (Ξ.extend ps.length)) (ψ : ResultOwnership Grade ps.length)
        (hpos : ds.Pos d p q ς Ξ Θ B ψ), rs hpos.index = .plain →
        ∀ (i : Nat) (SΘ : FieldsRel) (RΘ : RunFieldsRel),
        p ∉ Mode.oneOne.erased → sig.destructorCase D d = some i →
        TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain)
          ((Θ.substLevels L).subst (hpos.obsSubst o θ)) SΘ →
        RunTelRel sig ι P n (fun m _ => levelRel sig ι m) (fun _ => .plain)
          ((Θ.substLevels L).subst (hpos.obsSubst o θ)) RΘ →
        ∀ H', H.Extends H' → ∀ (ts : Args 0 [] ps) (bs : List Nat), RΘ H' ts.terms bs →
        (∃ v F R, Computesι sig ι
          ((B.substLevels L).subst (Subst.append (hpos.obsSubst o θ) ts.toSubst)) v ∧
          FieldRel sig ι n (fun m _ => levelRel sig ι m) hpos.sort.quality v F ∧
          RunFieldRel sig ι P n (fun m _ => levelRel sig ι m) v R) →
        ∀ ϖ', ∃ w H'' tr, EvalObs P ϖ' H' a i (ψ.map Grade.run) ς.run (ps.map (·.usage.run))
          (ps.map (·.requirement.run)) bs w H'' tr ∧
          RunsAs sig ι P H'' ((o d ps).subst ts.toSubst) w
            ((B.substLevels L).subst (Subst.append (hpos.obsSubst o θ) ts.toSubst))) →
      (∀ (d : Name) (p q ς : Grade) (ps : List Parameter) (Ξ : Scope) (Θ : Telescope k' Ξ ps)
        (B : Term k' (Ξ.extend ps.length)) (ψ : ResultOwnership Grade ps.length)
        (hpos : ds.Pos d p q ς Ξ Θ B ψ) (Y : RunNestLeaf), rs hpos.index = .direct Y →
        ∀ (i : Nat) (RΘ : RunFieldsRel),
        p ∉ Mode.oneOne.erased → sig.destructorCase D d = some i →
        RunTelRel sig ι P n (fun m _ => levelRel sig ι m) (fun _ => .plain)
          ((Θ.substLevels L).subst (hpos.obsSubst o θ)) RΘ →
        ∀ H', H.Extends H' → ∀ (ts : Args 0 [] ps) (bs : List Nat), RΘ H' ts.terms bs →
        ∀ ϖ', ∃ w H'' tr, EvalObs P ϖ' H' a i (ψ.map Grade.run) ς.run (ps.map (·.usage.run))
          (ps.map (·.requirement.run)) bs w H'' tr ∧
          Y ((B.substLevels L).subst (Subst.append (hpos.obsSubst o θ) ts.toSubst)) H''
            ((o d ps).subst ts.toSubst) w) →
      S H o a
  | _, _, .nil, _, _, _, _, _, h, _, _, _, _, _, _ => by
    cases h
    trivial
  | _, _, .cons (d := d) (ps := ps) p q ς Θ B _ ψ ds, rs, hN, D, θ, _, h, H, o, a, hv, hr,
      hy => by
    have ihm := levelRel_isPer_lt (ι := ι) hd n
    cases h with
    | nested _ hrs => rcases hN 0 with h0 | ⟨_, h0⟩ <;> rw [h0] at hrs <;> cases hrs
    | recursive hi hrs hRΘ R hR G hG =>
      refine ⟨fun hp H' hH' ts bs hts ϖ' => ?_,
        RunDesRel.of_positions hd L ds (fun i => hN (i + 1)) (hG _)
          (fun d' p' q' ς' ps' Ξ' Θ' B' ψ' hpos => hv d' p' q' ς' ps' Ξ' Θ' B' ψ' (.there hpos))
          (fun d' p' q' ς' ps' Ξ' Θ' B' ψ' hpos => hr d' p' q' ς' ps' Ξ' Θ' B' ψ' (.there hpos))
          (fun d' p' q' ς' ps' Ξ' Θ' B' ψ' hpos => hy d' p' q' ς' ps' Ξ' Θ' B' ψ' (.there hpos))⟩
      obtain ⟨w, H'', tr, hev, hw⟩ := hy d p q ς ps _ Θ B ψ .here _ hrs _ _ hp hi hRΘ H' hH' ts bs
        hts ϖ'
      exact ⟨w, H'', tr, hev, (hR ts H' bs hts H'' _ w).2 hw⟩
    | @cons _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SΘ RΘ i hi hΘ hRΘ F R hB hF hR G hG _ hrs0 _ =>
      have hSp := TelRel.isPer hd ihm (fun _ => .plain) hΘ
      have hA : AbstractionRel SΘ F (o d ps) (o d ps) := fun ts us hts => by
        have htt := hSp.left hts
        obtain ⟨v, hv'⟩ := hB ts htt
        exact hv d p q ς ps _ Θ B ψ .here hrs0 SΘ hΘ ts us hts v _ hv' (hF ts htt v hv')
      refine ⟨hA, fun hp H' hH' ts bs hts ϖ' => ?_,
        RunDesRel.of_positions hd L ds (fun i => hN (i + 1)) (hG _ hA)
          (fun d' p' q' ς' ps' Ξ' Θ' B' ψ' hpos => hv d' p' q' ς' ps' Ξ' Θ' B' ψ' (.there hpos))
          (fun d' p' q' ς' ps' Ξ' Θ' B' ψ' hpos => hr d' p' q' ς' ps' Ξ' Θ' B' ψ' (.there hpos))
          (fun d' p' q' ς' ps' Ξ' Θ' B' ψ' hpos => hy d' p' q' ς' ps' Ξ' Θ' B' ψ' (.there hpos))⟩
      have htt := RunTelRel.fieldsRel hd ihm hRΘ (fun _ => rfl) _ _ hΘ (fun _ => rfl) H'
        ts.terms bs hts
      obtain ⟨v, hv'⟩ := hB ts htt
      obtain ⟨w, H'', tr, hev, hw⟩ := hr d p q ς ps _ Θ B ψ .here hrs0 i SΘ RΘ hp hi hΘ hRΘ H'
        hH' ts bs hts ⟨v, _, _, hv', hF ts htt v hv', hR ts htt v hv'⟩ ϖ'
      exact ⟨w, H'', tr, hev, RunFieldRel.of_runsAs hd (hR ts htt v hv') hv' hw⟩

/-- An abstraction whose instances are valid at the types of the results is related to itself. -/
theorem AbstractionRel.of_valid (hd : sig.Distinct) {n : Nat} {s : Quality} {ps : List Parameter}
    {Θ : Telescope 0 [] ps} {SΘ : FieldsRel} {F : Terms 0 [] → TermRel}
    {A : Args 0 [] ps → Term 0 []} {f : Term 0 (Scope.extend [] ps.length)}
    (hΘ : TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain) Θ SΘ)
    (hF : ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms → ∃ v, Computesι sig ι (A ts) v ∧
      FieldRel sig ι n (fun m _ => levelRel sig ι m) s v (F ts.terms))
    (h : ∀ ts us : Args 0 [] ps, EqSubst sig ι (Context.empty.append Θ) ts.toSubst us.toSubst →
      ValidEqTerm₀ sig ι (f.subst ts.toSubst) (f.subst us.toSubst) (A ts)) :
    AbstractionRel SΘ F f f := fun ts us hts => by
  obtain ⟨v, hv, hF⟩ := hF ts
    ((TelRel.isPer hd (levelRel_isPer_lt hd _) (fun _ => .plain) hΘ).left hts)
  exact hF.of_validEqTerm hv (h ts us ((TelRel.eqSubst_iff_plain hd hΘ ts us).1 hts))

/-- A relation of the destructors relates observations and an address when each observation is valid
at a result without position and evaluates, at a destructor that run time uses, to an address that
each relation of the result at its nesting relates to it. -/
theorem RunDesRel.of_positions' (hd : sig.Distinct) {n : Nat} {D : Name} {o : Observations}
    {H : Heap} {a : Nat} :
    {Γ : Scope} → {ns : List Name} → (ds : Destructors 0 Γ ns) → {rs : Nat → Nest RunNestLeaf} →
      {θ : Subst 0 [] Γ} → {S : RunObsRel} →
      RunDesRel sig ι P n (fun m _ => levelRel sig ι m) D rs ds θ S →
      (∀ (d : Name) (p q ς : Grade) (ps : List Parameter) (Ξ : Scope) (Θ : Telescope 0 Ξ ps)
        (B : Term 0 (Ξ.extend ps.length)) (ψ : ResultOwnership Grade ps.length)
        (hpos : ds.Pos d p q ς Ξ Θ B ψ), rs hpos.index = .plain → ∀ ts us : Args 0 [] ps,
        EqSubst sig ι (Context.empty.append (Θ.subst (hpos.obsSubst o θ))) ts.toSubst us.toSubst →
        ValidEqTerm₀ sig ι ((o d ps).subst ts.toSubst) ((o d ps).subst us.toSubst)
          (B.subst (Subst.append (hpos.obsSubst o θ) ts.toSubst))) →
      (∀ (d : Name) (p q ς : Grade) (ps : List Parameter) (Ξ : Scope) (Θ : Telescope 0 Ξ ps)
        (B : Term 0 (Ξ.extend ps.length)) (ψ : ResultOwnership Grade ps.length)
        (hpos : ds.Pos d p q ς Ξ Θ B ψ) (i : Nat) (RΘ : RunFieldsRel), p ∉ Mode.oneOne.erased →
        sig.destructorCase D d = some i →
        RunTelRel sig ι P n (fun m _ => levelRel sig ι m) (fun _ => .plain)
          (Θ.subst (hpos.obsSubst o θ)) RΘ →
        ∀ H', H.Extends H' → ∀ (ts : Args 0 [] ps) (bs : List Nat), RΘ H' ts.terms bs →
        ∀ R, RunNestRel sig ι P n (fun m _ => levelRel sig ι m) (rs hpos.index)
          (B.subst (Subst.append (hpos.obsSubst o θ) ts.toSubst)) R →
        ∀ ϖ', ∃ w H'' tr, EvalObs P ϖ' H' a i (ψ.map Grade.run) ς.run (ps.map (·.usage.run))
          (ps.map (·.requirement.run)) bs w H'' tr ∧ R H'' ((o d ps).subst ts.toSubst) w) →
      S H o a
  | _, _, .nil, _, _, _, h, _, _ => by
    cases h
    trivial
  | _, _, .cons (d := d) (ps := ps) p q ς Θ B _ ψ ds, rs, θ, _, h, hv, hr => by
    have ihm := levelRel_isPer_lt (ι := ι) hd n
    have hds := fun {G : RunObsRel} (h : RunDesRel sig ι P n (fun m _ => levelRel sig ι m) D
          (fun i => rs (i + 1)) ds (Subst.snoc (e := .secondOrder ps ψ) θ (o d ps)) G) =>
      RunDesRel.of_positions' (H := H) (a := a) hd ds h
        (fun d' p' q' ς' ps' Ξ' Θ' B' ψ' hpos => hv d' p' q' ς' ps' Ξ' Θ' B' ψ' (.there hpos))
        (fun d' p' q' ς' ps' Ξ' Θ' B' ψ' hpos => hr d' p' q' ς' ps' Ξ' Θ' B' ψ' (.there hpos))
    cases h with
    | nested hi hrs hRΘ R hR G hG =>
      refine ⟨fun hp H' hH' ts bs hts ϖ' => ?_, hds (hG _)⟩
      exact hr d p q ς ps _ Θ B ψ .here _ _ hp hi hRΘ H' hH' ts bs hts _ (hR ts H' bs hts) ϖ'
    | recursive hi hrs hRΘ R hR G hG =>
      refine ⟨fun hp H' hH' ts bs hts ϖ' => ?_, hds (hG _)⟩
      obtain ⟨w, H'', tr, hev, hw⟩ := hr d p q ς ps _ Θ B ψ .here _ _ hp hi hRΘ H' hH' ts bs hts _
        (show RunNestRel sig ι P n _ (rs 0) _ _ from hrs ▸ RunNestRel.direct) ϖ'
      exact ⟨w, H'', tr, hev, (hR ts H' bs hts H'' _ w).2 hw⟩
    | cons hi hΘ hRΘ F R hB hF hR G hG _ hrs0 _ =>
      have hA := AbstractionRel.of_valid hd (f := o d ps) (F := F) hΘ
        (fun ts hts => (hB ts hts).imp fun v hv => ⟨hv, hF ts hts v hv⟩) (fun ts us hts =>
          hv d p q ς ps _ Θ B ψ .here hrs0 ts us hts)
      refine ⟨hA, fun hp H' hH' ts bs hts ϖ' => ?_, hds (hG _ hA)⟩
      have htt := RunTelRel.fieldsRel hd ihm hRΘ (fun _ => rfl) _ _ hΘ (fun _ => rfl) H'
        ts.terms bs hts
      obtain ⟨v, hv'⟩ := hB ts htt
      exact hr d p q ς ps _ Θ B ψ .here _ _ hp hi hRΘ H' hH' ts bs hts _
        (show RunNestRel sig ι P n _ (rs 0) _ _ from
          hrs0 ▸ RunNestRel.plain hv' (hR ts htt v hv')) ϖ'

/-- As `RunDesRel.of_positions`, for destructors whose scope has nestings. -/
theorem RunNestDesRel.of_positions (hd : sig.Distinct) {n : Nat} {D : Name}
    {mark : Name → Option RunNestLeaf} {o : Observations} {H : Heap} {a : Nat} :
    {Γ : Scope} → {ns : List Name} → (ds : Destructors 0 Γ ns) → {ν : Nesting RunNestLeaf Γ} →
      {θ : Subst 0 [] Γ} → {S : RunObsRel} →
      RunNestDesRel sig ι P n (fun m _ => levelRel sig ι m) D mark @ν ds θ S →
      (∀ (d : Name) (p q ς : Grade) (ps : List Parameter) (Ξ : Scope) (Θ : Telescope 0 Ξ ps)
        (B : Term 0 (Ξ.extend ps.length)) (ψ : ResultOwnership Grade ps.length)
        (hpos : ds.Pos d p q ς Ξ Θ B ψ),
        B.nest mark (Nesting.liftN ps.length (hpos.nesting @ν)) = .plain → ∀ ts us : Args 0 [] ps,
        EqSubst sig ι (Context.empty.append (Θ.subst (hpos.obsSubst o θ))) ts.toSubst us.toSubst →
        ValidEqTerm₀ sig ι ((o d ps).subst ts.toSubst) ((o d ps).subst us.toSubst)
          (B.subst (Subst.append (hpos.obsSubst o θ) ts.toSubst))) →
      (∀ (d : Name) (p q ς : Grade) (ps : List Parameter) (Ξ : Scope) (Θ : Telescope 0 Ξ ps)
        (B : Term 0 (Ξ.extend ps.length)) (ψ : ResultOwnership Grade ps.length)
        (hpos : ds.Pos d p q ς Ξ Θ B ψ) (i : Nat) (RΘ : RunFieldsRel), p ∉ Mode.oneOne.erased →
        sig.destructorCase D d = some i →
        RunTelRel sig ι P n (fun m _ => levelRel sig ι m) (fun _ => .plain)
          (Θ.subst (hpos.obsSubst o θ)) RΘ →
        ∀ H', H.Extends H' → ∀ (ts : Args 0 [] ps) (bs : List Nat), RΘ H' ts.terms bs →
        ∀ R, RunNestRel sig ι P n (fun m _ => levelRel sig ι m)
          (B.nest mark (Nesting.liftN ps.length (hpos.nesting @ν)))
          (B.subst (Subst.append (hpos.obsSubst o θ) ts.toSubst)) R →
        ∀ ϖ', ∃ w H'' tr, EvalObs P ϖ' H' a i (ψ.map Grade.run) ς.run (ps.map (·.usage.run))
          (ps.map (·.requirement.run)) bs w H'' tr ∧ R H'' ((o d ps).subst ts.toSubst) w) →
      S H o a
  | _, _, .nil, _, _, _, h, _, _ => by
    cases h
    trivial
  | _, _, .cons (d := d) (ps := ps) p q ς Θ B _ ψ ds, ν, θ, _, h, hv, hr => by
    have ihm := levelRel_isPer_lt (ι := ι) hd n
    have hds := fun {G : RunObsRel} (h : RunNestDesRel sig ι P n (fun m _ => levelRel sig ι m) D
        mark (Nesting.lift @ν) ds (Subst.snoc (e := .secondOrder ps ψ) θ (o d ps)) G) =>
      RunNestDesRel.of_positions (H := H) (a := a) hd ds h
        (fun d' p' q' ς' ps' Ξ' Θ' B' ψ' hpos => hv d' p' q' ς' ps' Ξ' Θ' B' ψ' (.there hpos))
        (fun d' p' q' ς' ps' Ξ' Θ' B' ψ' hpos => hr d' p' q' ς' ps' Ξ' Θ' B' ψ' (.there hpos))
    have htt := fun {SΘ : FieldsRel} {RΘ : RunFieldsRel} (hΘ : TelRel sig ι n
        (fun m _ => levelRel sig ι m) .type (fun _ => .plain) (Θ.subst θ) SΘ)
        (hRΘ : RunTelRel sig ι P n (fun m _ => levelRel sig ι m) (fun _ => .plain) (Θ.subst θ) RΘ)
        (H' : Heap) (ts : Args 0 [] ps) (bs : List Nat) (hts : RΘ H' ts.terms bs) =>
      RunTelRel.fieldsRel hd ihm hRΘ (fun _ => rfl) _ _ hΘ (fun _ => rfl) H' ts.terms bs hts
    cases h with
    | nested hi hν hΘ hRΘ R hR G hG =>
      refine ⟨fun hp H' hH' ts bs hts ϖ' => ?_, hds (hG _)⟩
      exact hr d p q ς ps _ Θ B ψ .here _ _ hp hi hRΘ H' hH' ts bs hts _
        (hR ts (htt hΘ hRΘ H' ts bs hts)) ϖ'
    | cons hi hν hΘ hRΘ F R hF hR G hG _ _ =>
      have hA := AbstractionRel.of_valid hd (f := o d ps) (F := F) hΘ
        (fun ts hts => by
          cases hF ts hts with
          | plain hA hF => exact ⟨_, hA, hF⟩) (fun ts us hts =>
          hv d p q ς ps _ Θ B ψ .here hν ts us hts)
      refine ⟨hA, fun hp H' hH' ts bs hts ϖ' => ?_, hds (hG _ hA)⟩
      exact hr d p q ς ps _ Θ B ψ .here _ _ hp hi hRΘ H' hH' ts bs hts _
        (show RunNestRel sig ι P n _ (B.nest mark (Nesting.liftN ps.length ν)) _ _ from
          hν ▸ hR ts (htt hΘ hRΘ H' ts bs hts)) ϖ'

/-! ## Observations

The erasure of an observation evaluates its term, then its arguments, then observes the closure at
the address of the term by the destructor of its case.
A term of an instance of a codata type that is a type is related to the address of its value by
`(®_ν)`, some relations consistent with its clauses: the term computes to a corecursor whose
observations are related to the address, destructor by destructor, so that, at the position of the
observed destructor, whose grade is used at run time, arguments related to addresses by the relation
of its telescope give an observation that evaluates to an address related to the observation of the
corecursor at its result.
The observations of the term and those of the corecursor it computes to are equal, as the soundness
of the observations relates them, so that the telescope and the result of the destructor are equal
types at both, with the same relations of run time. -/

theorem Destructors.Pos.run (hd : sig.Distinct) {κ : Universe 0} {d : Name} {p q ς : Grade}
    {ps : List Parameter} {names : List Name} {E Pos : IndexRel (Term 0 [])}
    {Q : Name → RunNestLeaf} (hE : ∀ D B₁ B₂, E D B₁ B₂ → E D B₁ B₁)
    (hPE : ∀ D B₁ B₂, Pos D B₁ B₂ → E D B₁ B₂)
    (hQ : ∀ D B₁ B₂, E D B₁ B₂ → ∀ H t a, Q D B₁ H t a ↔
      (D ∈ names → RunsAs sig ι P H t a B₂) ∧ (D ∉ names → Q D B₂ H t a))
    (hQI : ∀ D, Term.LevelInvariant (Q D))
    (hI : ∀ D ∈ names, ∀ B₁ B₂, E D B₁ B₂ → ValidEqTerm₀ sig ι B₁ B₂ (.sort κ))
    (hκ : κ.quality = .type) :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors 0 Γ ns} → {Ξ : Scope} →
      {Θ : Telescope 0 Ξ ps} → {B : Term 0 (Ξ.extend ps.length)} →
      {ψ : ResultOwnership Grade ps.length} → (hpos : Destructors.Pos d p q ς ds Ξ Θ B ψ) →
      {rs : Nat → Nest Name} → {nested : Nat → Bool} → {θ : Subst 0 [] Γ} →
      ValidEqDestructors₀ sig ι κ names E Pos rs nested ds θ θ →
      (∀ i, Nest.All (· ∈ names) (rs i)) → {D : Name} → {S : RunObsRel} →
      RunDesRel sig ι P κ.level.closedValue (fun m _ => levelRel sig ι m) D
        (fun i => (rs i).map Q) ds θ S →
      {H : Heap} → {o : Observations} → {a : Nat} → S H o a → p ∉ Mode.oneOne.erased →
      (∀ ts : Args 0 [] ps,
        EqSubst sig ι (Context.empty.append (Θ.subst (hpos.obsSubst o θ))) ts.toSubst
          ts.toSubst →
        ValidEqTerm₀ sig ι ((o d ps).subst ts.toSubst) ((o d ps).subst ts.toSubst)
          (B.subst (Subst.append (hpos.obsSubst o θ) ts.toSubst))) →
      ∃ i RΘ, sig.destructorCase D d = some i ∧
        RunTelRel sig ι P κ.level.closedValue (fun m _ => levelRel sig ι m) (fun _ => .plain)
          (Θ.subst (hpos.obsSubst o θ)) RΘ ∧
        ∀ H', H.Extends H' → ∀ (ts : Args 0 [] ps) (bs : List Nat), RΘ H' ts.terms bs →
          ∀ ϖ', ∃ w H'' tr, EvalObs P ϖ' H' a i (ψ.map Grade.run) ς.run (ps.map (·.usage.run))
            (ps.map (·.requirement.run)) bs w H'' tr ∧
            RunsAs sig ι P H'' ((o d ps).subst ts.toSubst) w
              (B.subst (Subst.append (hpos.obsSubst o θ) ts.toSubst))
  | _, _, _, _, _, _, _, .here, rs, _, θ, hv, hrs, _, _, hS, _, _, _, ho, hp, hval => by
    have hI' : ∀ D ∈ names, ∀ B₁ B₂, Pos D B₁ B₂ → ValidEqTerm₀ sig ι B₁ B₂ (.sort κ) :=
      fun D hD B₁ B₂ h => hI D hD B₁ B₂ (hPE D B₁ B₂ h)
    replace hv := hv.cons_inv
    obtain ⟨hΘm, hv⟩ := hv
    split at hv
    · rename_i hr
      cases hS with
      | recursive _ hrs' | nested _ hrs' => simp [hr, Nest.map] at hrs'
      | cons hi hΘ hRΘ _ _ hB _ hRv _ _ _ =>
        obtain ⟨-, hrun, -⟩ := ho
        refine ⟨_, _, hi, hRΘ, fun H' hH' ts bs hts ϖ' => ?_⟩
        obtain ⟨w, H'', tr, hev, hw⟩ := hrun hp H' hH' ts bs hts ϖ'
        have htt := RunTelRel.fieldsRel hd (levelRel_isPer_lt hd _) hRΘ (fun _ => rfl)
          _ _ hΘ (fun _ => rfl) H' ts.terms bs hts
        obtain ⟨v, hv'⟩ := hB ts htt
        exact ⟨w, H'', tr, hev, (hRv ts htt v hv').runsAs hv' hw⟩
    · rename_i D' hr
      have hD' : D' ∈ names := by
        have h := hrs 0
        rw [hr] at h
        cases h with | direct h => exact h
      obtain ⟨rfl, hBP, -⟩ := hv
      cases hS with
      | cons _ _ _ _ _ _ _ _ _ _ _ hrs' | nested _ hrs' => simp [hr, Nest.map] at hrs'
      | recursive hi hrs' hRΘ _ hR _ _ =>
        simp only [hr, Nest.map, Nest.direct.injEq] at hrs'
        subst hrs'
        obtain ⟨hrun, -⟩ := ho
        obtain ⟨SΘ, hΘ₁, -⟩ := hΘm.telRel hd
        refine ⟨_, _, hi, hRΘ, fun H' hH' ts bs hts ϖ' => ?_⟩
        obtain ⟨w, H'', tr, hev, hw⟩ := hrun hp H' hH' ts bs hts ϖ'
        have htt := RunTelRel.fieldsRel hd (levelRel_isPer_lt hd _) hRΘ (fun _ => rfl) _ _ hΘ₁
          (fun _ => rfl) H' ts.terms bs hts
        have hP := hBP _ _ ((TelRel.eqSubst_iff_plain hd hΘ₁ ts ts).1 htt)
        exact ⟨w, H'', tr, hev, ((hQ _ _ _ (hE _ _ _ (hPE _ _ _ hP)) H'' _ w).1
          ((hR ts H' bs hts H'' _ w).1 hw)).1 hD'⟩
    · rename_i νs hr
      have hνs : Nest.All (· ∈ names) (.inst νs) := hr ▸ hrs 0
      obtain ⟨hκ₁, hBn, -⟩ := hv
      cases hS with
      | cons _ _ _ _ _ _ _ _ _ _ _ hrs' | recursive _ hrs' => simp [hr, Nest.map] at hrs'
      | nested hi _ hRΘ _ hR _ _ =>
        obtain ⟨hrun, -⟩ := ho
        obtain ⟨SΘ, hΘ₁, -⟩ := hΘm.telRel hd
        refine ⟨_, _, hi, hRΘ, fun H' hH' ts bs hts ϖ' => ?_⟩
        obtain ⟨w, H'', tr, hev, hw⟩ := hrun hp H' hH' ts bs hts ϖ'
        have htt := RunTelRel.fieldsRel hd (levelRel_isPer_lt hd _) hRΘ (fun _ => rfl) _ _ hΘ₁
          (fun _ => rfl) H' ts.terms bs hts
        have hτ := (TelRel.eqSubst_iff_plain hd hΘ₁ ts ts).1 htt
        have hA := ((hBn _ _ hτ).2.2.2 hI').1
        have hR0 := hR ts H' bs hts
        simp only [hr] at hR0
        exact ⟨w, H'', tr, hev, (RunNestRel.runsAs_of_agree hd hνs hE hQ hQI ((hBn _ _ hτ).2.1 hκ P)
          ⟨_, hκ ▸ hκ₁.1, hκ₁.2 Fin.elim0, hA⟩ hR0 H'' _ w).1 (hval ts hτ) hw⟩
  | _, _, _, _, _, _, _, .there (ps' := ps') (ψ' := ψ') h, rs, _, θ, hv, hrs, _, _, hS, _, o, _,
      ho, hp, hval => by
    replace hv := hv.cons_inv
    obtain ⟨-, hv⟩ := hv
    have hrs' : ∀ i, Nest.All (· ∈ names) (rs (i + 1)) := fun i => hrs (i + 1)
    split at hv
    · rename_i hr
      obtain ⟨-, hds⟩ := hv
      cases hS with
      | recursive _ hrs'' | nested _ hrs'' => simp [hr, Nest.map] at hrs''
      | cons _ hΘ _ _ _ hB hF _ _ hG _ =>
        obtain ⟨hA, -, hGo⟩ := ho
        have hSp := TelRel.isPer hd (levelRel_isPer_lt hd _) (fun _ => .plain) hΘ
        refine h.run hd hE hPE hQ hQI hI hκ (hds _ _ fun τ₁ τ₂ hτ => ?_) hrs' (hG _ hA) hGo hp hval
        obtain ⟨ts, rfl⟩ := Subst.exists_args ps' @τ₁
        obtain ⟨us, rfl⟩ := Subst.exists_args ps' @τ₂
        have hts := (TelRel.eqSubst_iff_plain hd hΘ ts us).2 hτ
        have htt := hSp.left hts
        obtain ⟨v, hv'⟩ := hB ts htt
        exact (hF ts htt v hv').validEqTerm hd hv' (hA ts us hts)
    · rename_i D' hr
      obtain ⟨-, -, hds⟩ := hv
      cases hS with
      | cons _ _ _ _ _ _ _ _ _ _ _ hrs'' | nested _ hrs'' => simp [hr, Nest.map] at hrs''
      | recursive _ _ _ _ _ _ hG =>
        obtain ⟨-, hGo⟩ := ho
        exact h.run hd hE hPE hQ hQI hI hκ (hds _ _) hrs' (hG _) hGo hp hval
    · rename_i νs hr
      obtain ⟨-, -, hds⟩ := hv
      cases hS with
      | cons _ _ _ _ _ _ _ _ _ _ _ hrs'' | recursive _ hrs'' => simp [hr, Nest.map] at hrs''
      | nested _ _ _ _ _ _ hG =>
        obtain ⟨-, hGo⟩ := ho
        exact h.run hd hE hPE hQ hQI hI hκ (hds _ _) hrs' (hG _) hGo hp hval

theorem Destructors.Pos.validEqTelescope {κ : Universe 0} {d : Name} {p q ς : Grade}
    {ps : List Parameter} {names : List Name} {E Pos : IndexRel (Term 0 [])} :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors 0 Γ ns} → {Ξ : Scope} →
      {Θ : Telescope 0 Ξ ps} → {B : Term 0 (Ξ.extend ps.length)} →
      {ψ : ResultOwnership Grade ps.length} → (hpos : Destructors.Pos d p q ς ds Ξ Θ B ψ) →
      {rs : Nat → Nest Name} → {nested : Nat → Bool} → {θ₁ θ₂ : Subst 0 [] Γ} →
      ValidEqDestructors₀ sig ι κ names E Pos rs nested ds θ₁ θ₂ → {f₁ f₂ : Observations} →
      (∀ (d' : Name) (p' q' ς' : Grade) (ps' : List Parameter) (Ξ' : Scope)
        (Θ' : Telescope 0 Ξ' ps') (B' : Term 0 (Ξ'.extend ps'.length))
        (ψ' : ResultOwnership Grade ps'.length) (hpos' : ds.Pos d' p' q' ς' Ξ' Θ' B' ψ')
        (ts us : Args 0 [] ps'),
        EqSubst sig ι (Context.empty.append (Θ'.subst (hpos'.obsSubst f₁ θ₁))) ts.toSubst
          us.toSubst →
        ValidEqTerm₀ sig ι ((f₁ d' ps').subst ts.toSubst) ((f₂ d' ps').subst us.toSubst)
          (B'.subst (Subst.append (hpos'.obsSubst f₁ θ₁) ts.toSubst))) →
      ValidEqTelescope₀ sig ι ⟨.type, κ.level⟩ (Θ.subst (hpos.obsSubst f₁ θ₁))
        (Θ.subst (hpos.obsSubst f₂ θ₂))
  | _, _, _, _, _, _, _, .here, _, _, _, _, hv, _, _, _ => hv.cons_inv.1
  | _, _, _, _, _, _, _, .there (ps' := ps') h, _, _, _, _, hv, _, _, hobs => by
    replace hv := hv.cons_inv
    obtain ⟨-, hv⟩ := hv
    have hobs' := fun d'' p' q' ς' ps'' Ξ' Θ' B' ψ'
      (hpos' : Destructors.Pos d'' p' q' ς' _ Ξ' Θ' B' ψ')
      => hobs d'' p' q' ς' ps'' Ξ' Θ' B' ψ' (.there hpos')
    split at hv
    · obtain ⟨-, hds⟩ := hv
      refine h.validEqTelescope (hds _ _ fun τ₁ τ₂ hτ => ?_) hobs'
      obtain ⟨ts, rfl⟩ := Subst.exists_args ps' @τ₁
      obtain ⟨us, rfl⟩ := Subst.exists_args ps' @τ₂
      exact hobs _ _ _ _ _ _ _ _ _ .here ts us hτ
    · obtain ⟨-, -, hds⟩ := hv
      exact h.validEqTelescope (hds _ _) hobs'
    · obtain ⟨-, -, hds⟩ := hv
      exact h.validEqTelescope (hds _ _) hobs'

/-- The rule `(d)` at run time, for closed terms. -/
theorem RunsAs.obs (hd : sig.Distinct) {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) (hv : ValidTypeDeclaration sig ι decl) {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} (hI : decl.AsMany qs ls ps)
    (hadm : decl.constraint hI.inst) {as : InstanceArgs 0 [] decl.scope}
    (has : EqSubst sig ι hI.params
      as.toSubst as.toSubst)
    {d : Name} {p q ς : Grade} {ps' : List Parameter} {Ξ : Scope}
    {Θ : Telescope decl.levels Ξ ps'} {B : Term decl.levels (Ξ.extend ps'.length)}
    {ψ : ResultOwnership Grade ps'.length}
    (hpos : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ) (hpr : p ∉ Mode.oneOne.erased)
    (hprop : (decl.sort hI.inst).quality = .prop → p.mode ≠ .oneOne)
    (hpropd : hpos.sort.quality = .prop → p.mode ≠ .oneOne) {H : Heap} {t : Term 0 []} {a : Nat}
    (htv : ValidTerm₀ sig ι t (.inst D qs ls ps as))
    (ht : RunsAs sig ι P H t a (.inst D qs ls ps as)) {H' : Heap} (hH' : H.Extends H')
    (ϖ₀ : Multiplicity) {ts : Args 0 [] ps'} {bs : List Nat}
    (hts : EqSubst sig ι (Context.empty.append ((Θ.substLevels hI.levelSubst).subst
      (hpos.obsSubstOf D qs ls ps as t))) ts.toSubst ts.toSubst)
    (hbs : RunsAsArgs sig ι P H' (Parameter.grades ps') ts bs
      ((Θ.substLevels hI.levelSubst).subst
        (hpos.obsSubstOf D qs ls ps as t))) :
    ∃ i w H'' tr, sig.destructorCase D d = some i ∧
      EvalObs P ϖ₀ H' a i (ψ.map Grade.run) ς.run (ps'.map (·.usage.run))
        (ps'.map (·.requirement.run)) bs w H'' tr ∧ H'.Extends H'' ∧
      RunsAs sig ι P H'' (.obs D qs ls ps as t d ts.terms) w
        ((B.substLevels hI.levelSubst).subst
          (Subst.append (hpos.obsSubstOf D qs ls ps as t) ts.toSubst)) := by
  obtain ⟨hdecl, hT, hD⟩ := id h
  let L := hI.levelSubst
  let ρ : Fin decl.levels → Nat := fun i => (L i).closedValue
  let Lρ : Fin decl.levels → Level 0 := fun i => .ofNat (ρ i)
  let I : Instance decl.sorts decl.grades := hI.inst
  have hDs := hv.destructorsAtClosedLevels hI hadm has
  have hinst : Computesι sig ι (.inst D qs ls ps as) (.inst D qs ls ps as) :=
    (Whnf.inst ..).computes
  have hs : (decl.sort I).quality = .type := by
    cases hs : (decl.sort I).quality with
    | type => rfl
    | prop =>
      exact absurd ((by decide : ∀ p : Grade, p ∉ Mode.oneOne.erased → p.mode = .oneOne) p hpr)
        (hprop hs)
  have hsd : hpos.sort.quality = .type := by
    cases hsd : hpos.sort.quality with
    | type => rfl
    | prop =>
      exact absurd ((by decide : ∀ p : Grade, p ∉ Mode.oneOne.erased → p.mode = .oneOne) p hpr)
        (hpropd hsd)
  obtain ⟨v, hcv, hrun⟩ := ht
  cases Computesι.det hd hinst hcv
  rcases hrun with ⟨k, b, hk⟩ | ⟨R, hR, htR⟩
  · cases levelRel_prop_iff.1 hk with
    | data hc _ hv' => exact (hd.inst_data_codata hc h hv'.symm).elim
    | codata h' _ hv' hs' =>
      obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.codataInst_unique h h' hv'
      exact nomatch hs.symm.trans hs'
  have hn := TypeDeclaration.codataTypes_nodup (hd.nodup hdecl)
  have hE := decl.instanceRel_indexData (sig := sig) (ι := ι) hI (hv.params I hadm _)
  have hA : ∀ D', decl.instanceRel sig ι I ρ D' (.inst D' qs ls ps as) (.inst D' qs ls ps as) :=
    fun D' => (hE.isPer D').left (decl.instanceRel_inst hI D' has)
  obtain ⟨hS, -, -, hm⟩ := hv.codataRunPremises hd hdecl hI hadm hs P
  have hU : ∀ T' ∈ decl.codataTypes, RunUnivRel sig ι P (decl.sortAt I L).level.closedValue
      (fun m _ => levelRel sig ι m) (.inst T'.name qs ls ps as)
      (CodataType.runBlockRel decl.codataTypes (decl.instanceRel sig ι I ρ)
        (fun X => decl.runDesRelAt sig ι hI P (X.leaf sig ι)) T'.name
        (.inst T'.name qs ls ps as)) := fun T' hT' =>
    hv.codataRunUnivRel_at hd hdecl hI hadm hs P hT' (Level.ListEquiv.refl _) (hA T'.name)
  subst hD
  obtain ⟨v', hv', hYD⟩ := htR
  have hYD' := (HasRun.unique hd hR (.univ _ (levelRel_run_iff.2 (hU T hT))) H v' a).1 hYD
  obtain ⟨o', hco', hSo⟩ := CodataType.runBlockRel_unfold hm hn hT (hA T.name) hYD'
  let Y : RunBlockFamily := Family.gfp (decl.instanceRel sig ι I ρ)
    (CodataType.runBlockStep decl.codataTypes fun X => decl.runDesRelAt sig ι hI
      P (X.leaf sig ι))
  have hSρ : RunDesRel sig ι P ((decl.sort I).atLevels ρ).level.closedValue
      (fun m _ => levelRel sig ι m) T.name
      (fun i => ((T.body I).nestAt decl.names i).map (Y.leaf sig ι))
      ((T.body I).atLevels ρ) as.toSubst
      (decl.runDesRelAt sig ι hI P (Y.leaf sig ι) T (.inst T.name qs ls ps as)) := by
    rw [decl.sort_atLevels_closedValue hI]
    exact RunDesRel.atLevels_of_substLevels hd
      (fun _ => Nest.map_rel₃ (fun D' _ _ hB => RunBlockFamily.leaf_levelEquiv _ D' hB) _)
      (hS Y Family.gfp_respects T hT ls hI as (hA T.name))
  obtain ⟨R', Se, o₁, o₂, hDes, ho, hf₁, -, hRr, hRE, hRI, hcor⟩ :=
    ValidEqTerm₀.relatedObs hd h hv hI hadm has htv
  obtain ⟨w₁, w₂, hw₁, hc₁, hw₂, hc₂⟩ := hcor hs
  cases Computesι.det hd hv' hw₁
  cases Computesι.det hd hv' hw₂
  have hoo : ∀ {o o'' : Observations}, v'.CorecObservations T.name o →
      v'.CorecObservations T.name o'' → o = o'' := fun {o o''} h₁ h₂ => by
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩ := h₁
    obtain ⟨_, _, _, _, _, _, _, _, _, he, rfl⟩ := h₂
    cases he
    rfl
  cases hoo hc₁ hco'
  cases hoo hc₂ hco'
  have hf₂ : ObsEquiv sig ι ((decl.sort I).atLevels ρ).quality ((T.body I).atLevels ρ) o' o' :=
    .inr fun _ _ _ _ => .rfl
  have hEp : ∀ D' B₁ B₂, decl.instanceRel sig ι I ρ D' B₁ B₂ →
      decl.instanceRel sig ι I ρ D' B₁ B₁ := fun D' _ _ hB => (hE.isPer D').left hB
  have hIs := hv.codataInstanceRel_sort hd hdecl hT hI hadm
  have hsound := fun {d' p' q' ς' ps'' Ξ'} {Θ' : Telescope 0 Ξ' ps''}
      {B' : Term 0 (Ξ'.extend ps''.length)} {ψ' : ResultOwnership Grade ps''.length}
      (hpos' : ((T.body I).atLevels ρ).Pos d' p' q' ς' Ξ' Θ' B' ψ') {f : Observations}
      (hf : ObsEquiv sig ι ((decl.sort I).atLevels ρ).quality ((T.body I).atLevels ρ) f o') =>
    hpos'.sound hd hEp (fun _ _ _ hB => hB.1) hRr hRE hRI hIs (hDs T hT)
      (Destructors.nestAt_all decl.names _) hDes ho hf hf₂
  obtain ⟨i, RΘ, hi, hRΘ, hobsR⟩ := (hpos.substLevels Lρ).run hd hEp (fun _ _ _ hB => hB.1)
    (hv.gfpRunLeaf_agree hd hdecl hT hI hadm hs)
    (fun D _ _ h => RunBlockFamily.leaf_levelEquiv _ D h) hIs hs (hDs T hT)
    (Destructors.nestAt_all decl.names _) hSρ hSo hpr
    fun ts hτ => (hsound (hpos.substLevels Lρ) hf₂).2 ts ts hτ
  have htel := (hpos.substLevels Lρ).validEqTelescope (hDs T hT)
    fun _ _ _ _ _ _ _ _ _ hpos' => (hsound hpos' hf₁).2
  obtain ⟨⟨κ₁, -, hBeq⟩, hres⟩ := hsound (hpos.substLevels Lρ) hf₁
  have hcE : Subst.LevelEquiv
      ((hpos.substLevels Lρ).obsSubstOf T.name qs ls ps as t)
      (hpos.obsSubstOf T.name qs ls ps as t) := by
    rw [Destructors.Pos.obsSubstOf_def, Destructors.Pos.obsSubstOf_def]
    intro _ x
    dsimp only
    rw [Destructors.Pos.obsSubst_posSubstLevels]
    exact Term.LevelEquiv.refl _
  have htsρ := (EqSubst.substLevels_iff_atLevels L Θ hcE.symm).1 hts
  have hbsρ := RunsAsArgs.levelEquiv hd (Θ.closedValues_levelEquiv L hcE.symm) hbs
  obtain ⟨S', h₁, h₂⟩ := htel.runTelRel hd P rfl
  have hS' := RunTelRel.of_runsAsArgs_plain hd h₁ _
    (fun _ _ hl hp => (Parameter.grades_of_getElem? hl).symm ▸ hp) ts htsρ bs hbsρ
  have hRΘts : RΘ H' ts.terms bs := (RunTelRel.congr hd (levelRel_isPer_lt hd _)
    (levelRel_run_unique_lt hd _) h₂ _ _ hRΘ
    (fun _ => .plain) H' ts.terms bs).1 hS'
  obtain ⟨w, H'', tr, hev, hw⟩ := hobsR H' hH' ts bs hRΘts ϖ₀
  refine ⟨i, w, H'', tr, hi, hev, hev.extends, ?_⟩
  have hcomp : ∀ w', Computesι sig ι ((o' d ps').subst ts.toSubst) w' ↔
      Computesι sig ι (.obs T.name qs ls ps as t d ts.terms) w' := by
    rcases hf₁ with hp' | hf
    · exact nomatch (hs : ((decl.sort I).atLevels ρ).quality = .type).symm.trans hp'
    · intro w'
      rw [← Term.observation_subst_args]
      exact (hf (hpos.substLevels Lρ)
        ((congrArg Universe.quality (hpos.sort_substLevels Lρ)).trans hsd) ts.toSubst w').symm
  have hw₁ := (RunsAs.congr_computes hcomp).1 hw
  have hBT : ValidEqType₀ sig ι
      ((B.substLevels Lρ).subst (Subst.append
        ((hpos.substLevels Lρ).obsSubstOf T.name qs ls ps as t) ts.toSubst))
      ((B.substLevels Lρ).subst (Subst.append
        ((hpos.substLevels Lρ).obsSubst o' as.toSubst) ts.toSubst)) := by
    have hB₁ := hBeq ts ts htsρ
    obtain ⟨s₁, l₁⟩ := κ₁
    cases s₁
    · exact ValidEqTerm₀.univType hB₁
    · exact ValidEqTerm₀.propType hB₁
  have hres' := hres ts ts htsρ
  rw [Term.observation_subst_args] at hres'
  have hw₂ := RunsAs.conv hd (ValidEqTerm₀.conv hres'.left hBT).2 hBT.symm.2 hw₁
  exact hw₂.levelEquiv hd
    (B.closedValues_levelEquiv L (Subst.LevelEquiv.append hcE.symm (Subst.LevelEquiv.refl _))).symm

/-- The rule `(d)` at run time. -/
theorem RunValidRen.obs (hd : sig.Distinct) {Γ : Scope} {hΓ : Γ.FirstOrder} {ctx : Context 0 Γ}
    {γ δ : GradeVector Γ.length} {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) (hv : ValidTypeDeclaration sig ι decl) {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} (hI : decl.AsMany qs ls ps)
    (hadm : decl.constraint hI.inst) {as : InstanceArgs 0 Γ decl.scope}
    (has : ValidInstanceArgsΓ sig ι ctx as
      hI.params)
    {d : Name} {p q ς : Grade} {ps' : List Parameter} {Ξ : Scope}
    {Θ : Telescope decl.levels Ξ ps'} {B : Term decl.levels (Ξ.extend ps'.length)}
    {ψ : ResultOwnership Grade ps'.length}
    (hpos : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ) (hpr : p ∉ Mode.oneOne.erased)
    (hprop : (decl.sort hI.inst).quality = .prop → p.mode ≠ .oneOne)
    (hpropd : hpos.sort.quality = .prop → p.mode ≠ .oneOne) {t : Term 0 Γ}
    (ht : ValidTermΓ sig ι ctx t (.inst D qs ls ps as))
    (htr : RunValidRen sig ι P hΓ ctx γ t (.inst D qs ls ps as)) {bs : Args 0 Γ ps'}
    (hbs : ValidArgsΓ sig ι ctx bs ((Θ.substLevels hI.levelSubst).subst
      (hpos.obsSubstOf D qs ls ps as t)))
    (hbr : RunValidArgsRen sig ι P hΓ ctx δ bs ((Θ.substLevels hI.levelSubst).subst
      (hpos.obsSubstOf D qs ls ps as t))) :
    RunValidRen sig ι P hΓ ctx (γ +ᶜ δ) (.obs D qs ls ps as t d bs.terms)
      (((B.substLevels hI.levelSubst).subst
        (Subst.liftN _ (hpos.obsSubstOf D qs ls ps as t))).instantiate
          bs) := by
  intro ϖ₀ σ H E V hσ hEV hE _ g E' hg
  have hS := Mode.erasesUncounted .oneOne
  have hEγ : RunsAsSubst sig ι P H ctx γ σ V := RunsAsSubst.of_counted ctx (fun x h h' =>
    h (hS.add _ _ h')) hE
  have hEδ : RunsAsSubst sig ι P H ctx δ σ V := RunsAsSubst.of_counted ctx (fun x h h' =>
    h (hS.add _ _ (by rw [Grade.modality.semiring.add_comm]; exact h'))) hE
  have hc {a : Scope.Entry} (x : Var Ξ a) := hpos.obsSubstOf_subst σ D qs ls ps as t x
  have hΘ : ((Θ.substLevels hI.levelSubst).subst
      (hpos.obsSubstOf D qs ls ps as t)).subst σ =
      (Θ.substLevels hI.levelSubst).subst
        (hpos.obsSubstOf D qs ls ps (as.subst σ) (t.subst σ)) :=
    Telescope.subst_subst_of hc _
  have hA : (((B.substLevels hI.levelSubst).subst
      (Subst.liftN _ (hpos.obsSubstOf D qs ls ps as t))).instantiate
        bs).subst σ =
      (B.substLevels hI.levelSubst).subst (Subst.append
        (hpos.obsSubstOf D qs ls ps (as.subst σ) (t.subst σ))
        (bs.subst σ).toSubst) := by
    rw [Term.instantiate_subst, Term.subst_subst_of (Subst.liftN_subst_of _ hc),
      Term.instantiate_eq_subst, Term.subst_append]
  have hγ : ∀ x, γ x ∉ Mode.oneOne.erased → (γ +ᶜ δ) x ∉ Mode.oneOne.erased :=
    fun x hx h' => hx (hS.add _ _ h')
  have hδ : ∀ x, δ x ∉ Mode.oneOne.erased → (γ +ᶜ δ) x ∉ Mode.oneOne.erased :=
    fun x hx h' => hx (hS.add _ _ (by rw [Grade.modality.semiring.add_comm]; exact h'))
  obtain ⟨a, H₁, tr₁, hev, hH₁, hta⟩ := htr ϖ₀ σ H E V hσ (hEV.of_counted hγ) hEγ g E'
    fun x hx => hg x (hγ x hx)
  obtain ⟨bs', H₂, tr₂, hevs, hH₂, hruns⟩ :=
    hbr ϖ₀ σ H₁ E V hσ ((hEV.of_counted hδ).mono hH₁) (hEδ.mono hd hH₁ ctx) g E'
      fun x hx => hg x (hδ x hx)
  rw [hΘ] at hruns
  have hbsσ := hbs.2 σ σ hσ
  rw [hΘ] at hbsσ
  obtain ⟨i, w, H₃, tr₃, hi, hevo, hH₃, hrun⟩ := RunsAs.obs hd h hv hI hadm (has.2 σ σ hσ) hpos
    hpr hprop hpropd (ht.2 σ σ hσ) hta hH₂ ϖ₀ hbsσ hruns
  have he : (Term.obs D qs ls ps as t d bs.terms).erase sig Mode.oneOne.erased hΓ =
      .obs (t.erase sig Mode.oneOne.erased hΓ) i (ψ.map Grade.run) ς.run
        (bs.terms.erase sig Mode.oneOne.erased hΓ ps') := by
    rw [Term.erase, hi, hd.argumentParams h hI.toAsMany hpos]
    rfl
  refine ⟨w, H₃, tr₁ ++ (tr₂ ++ tr₃), by
    rw [he]
    exact .obs hev hevs (by
      rw [Targets.multiplicities_rename, Targets.requirements_rename, Args.multiplicities_erase,
        Args.requirements_erase]
      exact hevo),
    hH₁.trans (hH₂.trans hH₃), ?_⟩
  rw [hA]
  simp only [Term.subst, ← Args.terms_subst]
  exact hrun

end Sic.Core
