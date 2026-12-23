module

public import Sic.Core.RunTime.Relation
public import Sic.Core.Soundness.Corecursors.CodataMaps
import Sic.Core.Meaning.Levels.Results
import Sic.Core.Meaning.RunTime.Nesting
import Sic.Core.Meaning.Uniqueness.Per
import Sic.Core.Resumption.Positivity
import Sic.Core.Resumption.Substitution
import Sic.Core.RunTime.Relation.Computation
import Sic.Core.RunTime.Relation.DeclaredTypes
import Sic.Core.Soundness.Recursors.Nested
import Sic.Core.Soundness.Substitution
import Sic.Core.Substitution.Nesting
import Sic.Core.Syntax.Signature

/-!
# Run Time of the Maps of the Codata Types

This module relates at run time the observations of a value that wraps the address of a term of an
instance of a codata type that has a map.
An observation of the value observes the term, then resumes the positions of the result: at a
destructor whose result holds no type of the block, by the resumption of this result, and at a
recursive destructor, by wrapping the result in turn.

The types of the observations are read at any observations that compute as those of the term at the
destructors whose result has no position, since no destructor depends on one whose result has a
position.

ADE have no codata types, so that this module has no counterpart in them.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {sig : Signature} {ι : Interpretation} {P : Program}

/-! ## Observations of a Term

The relation of run time of the destructors of a codata type that is recursive to itself alone gives
the observation of a value by each destructor, whose result a recursive destructor relates by the
relation of the block. -/

/-- The relation of run time `S` of the destructors of the codata type `D`, recursive to `D` alone,
which relates the observations `o` to the address `a`, gives the observation of the value at `a` by
a destructor whose grade is used at run time, at arguments related to addresses, at the telescope
and the result read at the observations `f` that compute as `o`, when what the recursive
destructors hold relates terms at run time. -/
theorem RunDesRel.obs_at (hd : sig.Distinct) {n : Nat} {names : List Name} {D d : Name}
    {p q ς : Grade} {ps : List Parameter} {Y : Name → RunNestLeaf}
    (hY : ∀ B H t a, Y D B H t a → RunsAs sig ι P H t a B) :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors 0 Γ ns} → {Ξ : Scope} →
      {Θ : Telescope 0 Ξ ps} → {B : Term 0 (Ξ.extend ps.length)} →
      {ψ : ResultOwnership Grade ps.length} → (hpos : ds.Pos d p q ς Ξ Θ B ψ) →
      ds.Direct names D → {rs : Nat → Nest RunNestLeaf} →
      (∀ i, rs i = (ds.nestAt names i).map Y) → {θ : Subst 0 [] Γ} →
      {S : RunObsRel} → RunDesRel sig ι P n (fun m _ => levelRel sig ι m) D rs ds @θ S →
      {H : Heap} → {o f : Observations} → {a : Nat} → S H o a → ObsEquiv sig ι .type ds f o →
      p ∉ Mode.oneOne.erased → ∀ H', H.Extends H' → ∀ (ts : Args 0 [] ps) (bs : List Nat),
      EqSubst sig ι (Context.empty.append (Θ.subst (hpos.obsSubst f θ))) ts.toSubst ts.toSubst →
      RunsAsArgs sig ι P H' (Parameter.grades ps) ts bs (Θ.subst (hpos.obsSubst f θ)) →
      ∀ ϖ, ∃ i w H'' tr, sig.destructorCase D d = some i ∧
        EvalObs P ϖ H' a i (ψ.map Grade.run) ς.run (ps.map (·.usage.run))
          (ps.map (·.requirement.run)) bs w H'' tr ∧
        RunsAs sig ι P H'' ((o d ps).subst ts.toSubst) w
          (B.subst (Subst.append (hpos.obsSubst f θ) ts.toSubst))
  | _, _, _, _, _, B, _, .here, hdir, _, hN, _, _, h, H, o, f, a, hS, _, hp, H', hH', ts, bs, hts,
      hbs, ϖ => by
    have h₀ : _ = (B.blockNest names).map Y := hN 0
    cases h with
    | cons hi hΘ hRΘ F R hB _ hR _ _ _ _ _ =>
      obtain ⟨-, hrun, -⟩ := hS
      have hRts := RunTelRel.of_runsAsArgs_plain hd hRΘ _
        (fun _ _ hl h => by rwa [Parameter.grades_of_getElem? hl]) ts hts bs hbs
      obtain ⟨w, H'', tr, hev, hw⟩ := hrun hp H' hH' ts bs hRts ϖ
      have htt := RunTelRel.fieldsRel hd (levelRel_isPer_lt hd _) hRΘ (fun _ => rfl) _ _ hΘ
        (fun _ => rfl) H' ts.terms bs hRts
      obtain ⟨v, hv⟩ := hB ts htt
      exact ⟨_, w, H'', tr, hi, hev, (hR ts htt v hv).runsAs hv hw⟩
    | recursive hi hrs hRΘ R hR =>
      obtain ⟨hrun, -⟩ := hS
      have hRts := RunTelRel.of_runsAsArgs_plain hd hRΘ _
        (fun _ _ hl h => by rwa [Parameter.grades_of_getElem? hl]) ts hts bs hbs
      obtain ⟨w, H'', tr, hev, hw⟩ := hrun hp H' hH' ts bs hRts ϖ
      rw [hrs] at h₀
      rcases hdir.cons_inv.1 with hB | hB <;> rw [hB] at h₀ <;> cases h₀
      exact ⟨_, w, H'', tr, hi, hev, hY _ _ _ _ ((hR ts H' bs hRts _ _ _).1 hw)⟩
    | nested _ hrs =>
      rw [hrs] at h₀
      rcases hdir.cons_inv.1 with hB | hB <;> rw [hB] at h₀ <;> cases h₀
  | _, _, _, _, _, _, _, .there hpos, hdir, _, hN, _, _, h, H, o, f, a, hS, hf, hp, H', hH', ts,
      bs, hts, hbs, ϖ => by
    cases h with
    | cons _ hΘ _ F _ hB hF _ _ hG hresp _ _ =>
      obtain ⟨hA, -, hGo⟩ := hS
      have hSp := TelRel.isPer hd (levelRel_isPer_lt hd _) (fun _ => .plain) hΘ
      have hFv : ∀ ts : Args 0 [] _, _ → ∃ v, FieldRel sig ι n (fun m _ => levelRel sig ι m)
          _ v (F ts.terms) := fun ts hts =>
        have ⟨v, hv⟩ := hB ts hts
        ⟨v, hF ts hts v hv⟩
      have hq : ∀ s : Quality, s = .prop ∨ s = .type := fun s => by cases s <;> simp
      have hfo := hf.head (fun h => nomatch h) (hq _)
      have hff := (AbstractionRel.congr_computes hSp hFv (hfo.imp_right fun h =>
        ⟨fun τ w => (h τ w).symm, fun τ w => (h τ w).symm⟩)).1 hA
      have hof := (AbstractionRel.congr_computes hSp hFv (hfo.imp_right fun h =>
        ⟨fun _ _ => .rfl, fun τ w => (h τ w).symm⟩)).1 hA
      exact RunDesRel.obs_at hd hY hpos hdir.cons_inv.2 (fun i => hN (i + 1)) (hG _ hff)
        ((hresp _ _ hof H o a).1 hGo) hf.tail hp H' hH' ts bs hts hbs ϖ
    | recursive _ _ _ _ _ _ hG | nested _ _ _ _ _ _ hG =>
      exact RunDesRel.obs_at hd hY hpos hdir.cons_inv.2 (fun i => hN (i + 1)) (hG _) hS.2 hf.tail hp
        H' hH' ts bs hts hbs ϖ

/-- The rule `(d)` at run time, for a closed term of an instance of a codata type of a universe
recursive to itself alone, none of whose destructors depends on one whose result has a position: the
relation of run time of the instance gives the observation of the value of the term by a destructor
whose grade is used at run time and whose result is in a universe, without the validity of the
arguments of the instance.
The telescope and the result of the destructor are read at any observations `v` that compute as
those of the term at the destructors whose result has no position. -/
theorem RunsAs.obs_direct (hd : sig.Distinct) {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hI : decl.AsMany qs ls ps) (hs : (decl.sort hI.inst).quality = .type)
    (hdir : (T.body hI.inst).Direct decl.names D) {α : Type} {Λ : Nesting α decl.scope}
    (hind : (T.body hI.inst).Independent @Λ) {as : InstanceArgs 0 [] decl.scope} {H : Heap}
    {t : Term 0 []} {a : Nat} (ht : RunsAs sig ι P H t a (.inst D qs ls ps as)) {Δ : Scope}
    {ls' : List (Level 0)} {as' : InstanceArgs 0 [] Δ} {v : Observations}
    (hv : ∀ {d : Name} {p q ς : Grade} {ps' : List Parameter} {Ξ : Scope}
      {Θ : Telescope decl.levels Ξ ps'} {B : Term decl.levels (Ξ.extend ps'.length)}
      {ψ : ResultOwnership Grade ps'.length} (hpos : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ),
      B.nest (fun _ => none) (Nesting.liftN ps'.length (hpos.nesting @Λ)) = .plain →
      hpos.sort.quality = .type → ∀ (us : Args 0 [] ps') w,
        Computesι sig ι ((v d ps').subst us.toSubst) w ↔
          Computesι sig ι ((t.observation D qs ls' ps as' d ps').subst us.toSubst) w)
    {d : Name} {p q ς : Grade} {ps' : List Parameter} {Ξ : Scope}
    {Θ : Telescope decl.levels Ξ ps'} {B : Term decl.levels (Ξ.extend ps'.length)}
    {ψ : ResultOwnership Grade ps'.length} (hpos : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ)
    (hp : p ∉ Mode.oneOne.erased) (hsd : hpos.sort.quality = .type) {H' : Heap}
    (hH' : H.Extends H') (ts : Args 0 [] ps') (bs : List Nat)
    (hts : EqSubst sig ι (Context.empty.append ((Θ.substLevels hI.levelSubst).subst
      (hpos.obsSubst v as.toSubst))) ts.toSubst ts.toSubst)
    (hbs : RunsAsArgs sig ι P H' (Parameter.grades ps') ts bs
      ((Θ.substLevels hI.levelSubst).subst (hpos.obsSubst v as.toSubst))) (ϖ : Multiplicity) :
    ∃ i w H'' tr, sig.destructorCase D d = some i ∧
      EvalObs P ϖ H' a i (ψ.map Grade.run) ς.run (ps'.map (·.usage.run))
        (ps'.map (·.requirement.run)) bs w H'' tr ∧
      RunsAs sig ι P H'' ((t.observation D qs ls' ps as' d ps').subst ts.toSubst) w
        ((B.substLevels hI.levelSubst).subst
          (Subst.append (hpos.obsSubst v as.toSubst) ts.toSubst)) := by
  obtain ⟨hdecl, hT, hD⟩ := id h
  subst hD
  obtain ⟨u, hcv, hrun⟩ := ht
  cases Computesι.det hd (Whnf.inst ..).computes hcv
  have hnp : ∀ {m b}, ¬PropRel sig ι m (fun m _ => levelRel sig ι m)
      (.inst T.name qs ls ps as) b := fun hk => by
    cases hk with
    | data hc _ hv' => exact (hd.inst_data_codata hc h hv'.symm).elim
    | codata h' _ hv' hs' =>
      obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.codataInst_unique h h' hv'
      exact nomatch hs.symm.trans hs'
  rcases hrun with ⟨_, _, hk⟩ | ⟨R, hR, htR⟩
  · exact (hnp (levelRel_prop_iff.1 hk)).elim
  cases hR with
  | prop _ _ hk _ => exact (hnp (levelRel_prop_iff.1 hk)).elim
  | univ _ hn =>
    cases levelRel_run_iff.1 hn with
    | data hc _ hv' => exact (hd.inst_data_codata hc h hv'.symm).elim
    | codata h' _ hv' _ hl E hE hv₀ S hS hr hb hm =>
      obtain ⟨rfl, rfl, hTT, rfl, rfl, rfl, has⟩ := hd.codataInst_unique h h' hv'
      cases hTT
      cases has
      obtain ⟨u', hu', hY⟩ := htR
      obtain ⟨o, hco, hSo⟩ := CodataType.runBlockRel_unfold hm
        (TypeDeclaration.codataTypes_nodup (hd.nodup hdecl)) hT hv₀ hY
      let X : RunBlockFamily := Family.gfp E (CodataType.runBlockStep decl.codataTypes S)
      have hX : X.Respects E := Family.gfp_respects
      -- The observations read the block on the support alone, which gives the type of a recursive
      -- result.
      have hleaf : ∀ B H t a, RunBlockFamily.leaf sig ι (X.restrict E) T.name B H t a →
          RunsAs sig ι P H t a B := fun B H t a hB => by
        obtain ⟨w, hw, hEB, hg⟩ := hB B (Term.LevelEquiv.refl _)
        obtain ⟨ls₁, as₁, hls, rfl⟩ := hE.support _ B hEB
        have hI₁ := hI.levelEquiv hls.symm
        exact ⟨_, (Whnf.inst ..).computes, .inr ⟨_, .univ _ (levelRel_run_iff.2 (.codata h hI₁ rfl
          hs ((Level.equal_closed_iff.1 (hI₁.sort_levelEquiv hI rfl hls).2).trans hl) E
          (hE.ofListEquiv hls.symm) hEB S hS hr hb hm)), w, hw, hg⟩⟩
      have hg := ObsEquiv.of_computes (s := .type) hd h hI.toAsMany hI.levelSubst (ls := ls')
        (as := as') hu' hco
      obtain ⟨f, hfo, hft⟩ := hind.exists_agree (hd.destructors_nodup h) hI.levelSubst
        (s := .type) fun hp hB _ => hv hp hB
      obtain ⟨eΘ, eB⟩ := hft hpos as.toSubst
      rw [← eΘ, ← Destructors.Pos.obsSubst_posSubstLevels_eq (ls' := hI.levelSubst) hpos] at hts hbs
      obtain ⟨i, w, H'', tr, hi, hev, hw⟩ :=
        RunDesRel.obs_at hd hleaf (hpos.substLevels hI.levelSubst) (hdir.substLevels _)
          (fun i => by rw [Destructors.nestAt, Destructors.nestAt, Destructors.nest_substLevels])
          (hS _ (hX.restrict hE.isPer) T hT ls hI as hv₀) ((hr X hX T hT _ hv₀ _ _ _).1 hSo)
          (hfo _ hg) hp H' hH' ts bs hts hbs ϖ
      rw [Destructors.Pos.obsSubst_posSubstLevels_eq, ← Term.subst_append, eB,
        Term.subst_append] at hw
      refine ⟨i, w, H'', tr, hi, hev, (RunsAs.congr_computes fun w' => ?_).2 hw⟩
      exact (hg.resolve_left nofun) (hpos.substLevels hI.levelSubst)
        ((congrArg Universe.quality (hpos.sort_substLevels _)).trans hsd) _ w'

/-! ## Observations of a Value by the Recursive Destructors

The relation of run time of the destructors at a nesting reads the types of a value at its own
observations, whereas the resumptions of the observations of a state have the types that those of
the state give.
Both give each destructor the same type but at the arguments that the observations carry, so that
the relation holds first of observations that carry the arguments of the state, then of those of the
value, which take their place at the recursive destructors. -/

variable (sig ι P) in
/-- The observations of the value at the address `a` of the heap `H` by each recursive destructor of
the type `D` whose grade is used at run time, at arguments related to addresses, evaluate to values
that `L` relates to the observations `o`, at the telescope and the result read at the observations
`f`. -/
def Destructors.RunRecursive (names : List Name) (D : Name) (L : RunNestLeaf) {Γ : Scope}
    {ns : List Name} (ds : Destructors 0 Γ ns) (θ : Subst 0 [] Γ) (f o : Observations) (H : Heap)
    (a : Nat) : Prop :=
  ∀ {d : Name} {p q ς : Grade} {ps : List Parameter} {Ξ : Scope} {Θ : Telescope 0 Ξ ps}
    {B : Term 0 (Ξ.extend ps.length)} {ψ : ResultOwnership Grade ps.length}
    (hpos : ds.Pos d p q ς Ξ Θ B ψ), B.blockNest names = .direct D →
    ∀ {i : Nat}, p ∉ Mode.oneOne.erased → sig.destructorCase D d = some i →
    ∀ H', H.Extends H' → ∀ (ts : Args 0 [] ps) (bs : List Nat),
    EqSubst sig ι (Context.empty.append (Θ.subst (hpos.obsSubst f θ))) ts.toSubst ts.toSubst →
    RunsAsArgs sig ι P H' (Parameter.grades ps) ts bs (Θ.subst (hpos.obsSubst f θ)) →
    (∃ k, (B.subst (Subst.append (hpos.obsSubst f θ) ts.toSubst)).IsTypeOfSort sig
      hpos.sort.quality k) →
    ∀ ϖ, ∃ w H'' tr, EvalObs P ϖ H' a i (ψ.map Grade.run) ς.run (ps.map (·.usage.run))
        (ps.map (·.requirement.run)) bs w H'' tr ∧
      L (B.subst (Subst.append (hpos.obsSubst f θ) ts.toSubst)) H'' ((o d ps).subst ts.toSubst) w

/-- An address whose observations by the recursive destructors evaluate to values that the positions
relate to the observations `o` observes the first destructor, when it is recursive, by the relation
of run time of its result at the nesting where the positions hold these relations. -/
theorem Destructors.RunRecursive.head (hd : sig.Distinct) {names : List Name} {D d : Name}
    {L : Name → RunNestLeaf} {Γ : Scope} {ns : List Name} {ps : List Parameter} {p q ς : Grade}
    {κ : Universe 0} {Θ : Telescope 0 Γ ps} {B : Term 0 (Γ.extend ps.length)}
    {ψ : ResultOwnership Grade ps.length} {ds : Destructors 0 (.secondOrder ps ψ :: Γ) ns}
    {θ : Subst 0 [] Γ} {f o : Observations} {H : Heap} {a n i : Nat} {ν : Nesting RunNestLeaf Γ}
    {SΘ : FieldsRel} {RΘ : RunFieldsRel} {R : Terms 0 [] → RunRel}
    (h : (Destructors.cons (d := d) p q ς Θ B κ ψ ds).RunRecursive sig ι P names D (L D) @θ f o H a)
    (hB : B.blockNest names = .direct D) (hi : sig.destructorCase D d = some i)
    (hΘ : TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain) (Θ.subst θ) SΘ)
    (hRΘ : RunTelRel sig ι P n (fun m _ => levelRel sig ι m) (fun _ => .plain) (Θ.subst θ) RΘ)
    (hR : ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms →
      RunNestRel sig ι P n (fun m _ => levelRel sig ι m)
        (B.nest (Nest.marks names L) (Nesting.liftN ps.length @ν))
        (B.subst (Subst.append θ ts.toSubst)) (R ts.terms))
    (hκB : ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms →
      ∃ k, (B.subst (Subst.append θ ts.toSubst)).IsTypeOfSort sig κ.quality k)
    (hp : p ∉ Mode.oneOne.erased) : RunAbstractionRel P i ψ ς RΘ R (o d ps) H a := by
  intro H' hH' ts bs hts ϖ
  have htt := RunTelRel.fieldsRel hd (levelRel_isPer_lt hd n) hRΘ (fun _ => rfl) _ _ hΘ
    (fun _ => rfl) H' ts.terms bs hts
  have hτ := (TelRel.eqSubst_iff_plain hd hΘ ts ts).1 htt
  obtain ⟨w, H'', tr, hev, hw⟩ := h .here hB hp hi H' hH' ts bs hτ
    (RunsAsArgs.of_runTelRel_plain hRΘ _
      (fun _ _ hl h => Parameter.grades_of_getElem? hl ▸ h) ts hτ bs hts) (hκB ts htt) ϖ
  exact ⟨w, H'', tr, hev, ((hR ts htt).direct_inv
    (Term.nest_marks_of_blockNest_direct names L (Nesting.liftN ps.length @ν) hB).1 _ _ _).2 hw⟩

/-- The relation of run time of the destructors at a nesting relates the observations `o` to an
address when it relates observations equal to them but at the recursive destructors, which observe
the value at the types that `o` gives. -/
theorem RunNestDesRel.replace (hd : sig.Distinct) {names : List Name} {D : Name}
    {L : Name → RunNestLeaf} {n : Nat} {H : Heap} {a : Nat} {o õ : Observations} :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors 0 Γ ns} → {ν : Nesting RunNestLeaf Γ} →
      {θ : Subst 0 [] Γ} → {S : RunObsRel} →
      RunNestDesRel sig ι P n (fun m _ => levelRel sig ι m) D (Nest.marks names L) @ν ds @θ S →
      ds.Direct names D → S H õ a →
      (∀ {d : Name} {p q ς : Grade} {ps : List Parameter} {Ξ : Scope} {Θ : Telescope 0 Ξ ps}
        {B : Term 0 (Ξ.extend ps.length)} {ψ : ResultOwnership Grade ps.length}
        (_ : ds.Pos d p q ς Ξ Θ B ψ), B.blockNest names = .plain → o d ps = õ d ps) →
      ds.RunRecursive sig ι P names D (L D) @θ o o H a → S H o a
  | _, _, _, _, _, _, .nil, _, _, _, _ => trivial
  | _, _, _, ν, _, _, .cons (d := d) (ps := ps) (B := B) _ hν _ _ F R _ _ G hG _ _, hdir,
      ⟨hA, hR, hS⟩, he, hr => by
    have hB := Term.blockNest_eq_plain_of_marks hν
    have e := he .here hB
    refine ⟨e ▸ hA, e ▸ hR, ?_⟩
    rw [e]
    exact RunNestDesRel.replace hd (hG _ hA) hdir.cons_inv.2 hS (fun hpos => he (.there hpos))
      fun hpos => by
        have := hr (.there hpos)
        simp only [Destructors.Pos.obsSubst, e] at this
        exact this
  | _, _, _, ν, θ, _, .nested (d := d) (ps := ps) (B := B) hi _ hΘ hRΘ R hR G hG hκB, hdir,
      ⟨hA, hS⟩, he, hr => by
    refine ⟨?_, RunNestDesRel.replace hd (hG (o d ps)) hdir.cons_inv.2 hS
      (fun hpos => he (.there hpos)) fun hpos => hr (.there hpos)⟩
    rcases hdir.cons_inv.1 with hB | hB
    · exact he .here hB ▸ hA
    · exact hr.head hd hB hi hΘ hRΘ hR hκB

section Resumed

variable {names : List Name} {r : Grade} {qs : List Quality} {ls : List (Level 0)}
  {ps : List Grade} {κ : Universe 0} {Ss : States 0 []} {gs : DestructorBranches 0 []} {m : Nat}
  {E₀ : List Nat} {Ps : TargetCorecBranches m} {leaf : Nat → Resumption}

/-- The resumed nesting that agrees with an instance of a codata type that has a map gives each
destructor of the type its index, its grade and the resumed nesting of its result, which agrees with
its nesting when it holds no type of the block, at the uniform arguments of the instance and any
arguments of the parameters that vary, and resumes the type of the block when it is recursive. -/
theorem ResumedNest.Agrees.inst_inv (hd : sig.Distinct) {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) {qs₀ : List Quality} {ls₀ : List (Level 0)}
    {ps₀ : List Grade} (hI : decl.AsMany qs₀ ls₀ ps₀) {as : InstanceArgs 0 [] decl.scope}
    {νs : List (Nest Name)}
    {ϰ : ResumedNest} (ha : ResumedNest.Agrees sig names [] ϰ (.inst νs) (.inst D qs₀ ls₀ ps₀ as)) :
    ∃ dsr : ResumedNestCases, ϰ = .codata dsr (decl.names.idxOf D) ∧
      ∀ c : decl.CodataCase hI.inst, c.T' = T → ∃ ϰd, dsr.get c.i = some (c.j, c.p, ϰd) ∧
        (c.B.blockNest decl.names = .plain →
          ∀ (bs : Args 0 [] decl.varyingParams) (t : Term 0 [])
            (θ : Subst 0 [] (Scope.extend [] c.ps₁.length)),
          ResumedNest.Agrees sig names [] ϰd
            (c.B.nest (fun _ => none)
              (Nesting.liftN c.ps₁.length (c.hd.nesting (Nesting.ofArgs νs))))
            (((c.B.substLevels hI.levelSubst).subst
              (Subst.liftN _ (c.hd.obsSubstOf D qs₀ ls₀ ps₀
                ((as.uniform decl.varying).withVarying bs) t))).subst θ)) ∧
        ∀ D' : Name, c.B.blockNest decl.names = .direct D' →
          ϰd = .self 0 (decl.names.idxOf D') := by
  generalize hA : Term.inst D qs₀ ls₀ ps₀ as = A at ha
  cases ha with
  | codata h' _ ϰ S hE _ hclosed hplain hagree hself hnested _ =>
    injection hA with _ _ hD hqs hls hps has
    subst hD hqs hls hps
    obtain ⟨rfl, hT⟩ := hd.hasCodataType_unique h h'
    cases eq_of_heq hT
    cases eq_of_heq has
    refine ⟨_, rfl, fun c hT => ?_⟩
    have hn : c.T'.name = D := hT ▸ h.2.2
    have hT : S c.T'.name := hn ▸ hE
    cases hB : c.B.blockNest decl.names with
    | plain =>
      -- No map is around the instance, so that the shift keeps the resumed nesting of the result.
      have hs : (ϰ c).shift = ϰ c := (hagree c hT hB (as.varying decl.varying)
        (.sort ⟨.type, .zero⟩) fun {_} _ => .sort ⟨.type, .zero⟩).closedAt
      exact ⟨ϰ c, hs ▸ hplain c hT hB, fun _ => hn ▸ hagree c hT hB, nofun⟩
    | direct D' => exact ⟨_, hself c D' hT hB, (fun h => nomatch h), fun _ h => by cases h; rfl⟩
    | inst μs => exact ⟨_, hnested c μs hT hB, (fun h => nomatch h), nofun⟩
  | data h' => exact (hd.inst_data_codata h' h hA.symm).elim

/-- The resumption of a codata type that agrees with an instance of it holds, at the index in the
signature of a destructor whose grade is used at run time, the erasure of the resumed nesting of its
result, which agrees with its nesting when it holds no type of the block, and resumes the type of
the block when it is recursive. -/
theorem ResumedNest.Agrees.get_erase (hd : sig.Distinct) {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) {qs₀ : List Quality} {ls₀ : List (Level 0)}
    {ps₀ : List Grade} (hI : decl.AsMany qs₀ ls₀ ps₀) {as : InstanceArgs 0 [] decl.scope}
    {νs : List (Nest Name)} {dsr : ResumedNestCases}
    (ha : ResumedNest.Agrees sig names [] (.codata dsr (decl.names.idxOf D)) (.inst νs)
      (.inst D qs₀ ls₀ ps₀ as))
    {d : Name} {p q ς : Grade} {ps' : List Parameter} {Ξ : Scope}
    {Θ : Telescope decl.levels Ξ ps'} {B : Term decl.levels (Ξ.extend ps'.length)}
    {ψ : ResultOwnership Grade ps'.length} (hpos : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ)
    {i : Nat} (hi : sig.destructorCase D d = some i) (hp : p ∉ Mode.oneOne.erased) :
    ∃ ϰd : ResumedNest,
      (dsr.erase leaf).get i = some (decl.names.idxOf D, p.run, ϰd.erase leaf) ∧
      (B.blockNest decl.names = .plain →
        ∀ (bs : Args 0 [] decl.varyingParams) (t : Term 0 [])
          (θ : Subst 0 [] (Scope.extend [] ps'.length)),
        ResumedNest.Agrees sig names [] ϰd
          (B.nest (fun _ => none) (Nesting.liftN ps'.length (hpos.nesting (Nesting.ofArgs νs))))
          (((B.substLevels hI.levelSubst).subst
            (Subst.liftN _ (hpos.obsSubstOf D qs₀ ls₀ ps₀
              ((as.uniform decl.varying).withVarying bs) t))).subst θ)) ∧
      ∀ D' : Name, B.blockNest decl.names = .direct D' → ϰd = .self 0 (decl.names.idxOf D') := by
  obtain ⟨hdecl, hT, rfl⟩ := id h
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hT
  obtain ⟨i₁, hi₁⟩ := List.mem_iff_getElem?.1 (TypeDeclaration.mem_codataCases_of hj hpos.mem)
  obtain rfl : i₁ = i :=
    Option.some.inj ((hd.destructorCase_of_codataCases hdecl hi₁).symm.trans hi)
  obtain ⟨_, he, hdsr⟩ := ha.inst_inv hd h hI
  cases he
  obtain ⟨ϰd, hgd, hagd⟩ := hdsr ⟨i₁, j, _, d, _, _, _, _, _, _, _, _, hi₁, hpos⟩ rfl
  refine ⟨ϰd, ?_, hagd⟩
  rw [ResumedNestCases.get_erase, hgd, TypeDeclaration.idxOf_codataTypes (hd.nodup hdecl) hj]
  simp [(by decide : ∀ p : Grade, p ∉ Mode.oneOne.erased → p.run ≠ .zero) p hp]

/-- The observation of the value of a term at the types of the positions of an instance of a codata
type is, by each destructor whose grade is used at run time, a value of the observation of the term
at the types of the positions of the result, at observations `f` that compute as those of the term
at the destructors whose result has no position. -/
theorem RunsAs.obs_mapped (hd : sig.Distinct) {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) {qs₀ : List Quality} {lb : List (Level 0)} {ps₀ : List Grade}
    (hI : decl.AsMany qs₀ lb ps₀) (hκ : (decl.sort hI.inst).quality = .type)
    (hdir : (T.body hI.inst).Direct decl.names D) {νs : List (Nest Name)}
    (hpo : ∀ (e : Scope.Entry) (x : Var decl.scope e), Nesting.ofArgs νs x ≠ .plain →
      Destructors.Positive (fun _ _ => True) x (T.body hI.inst))
    (hind : (T.body hI.inst).Independent (Nesting.ofArgs νs))
    {b₁ : InstanceArgs 0 [] decl.scope} (hin : b₁.InstancesAt νs) {x : Term 0 []}
    {H : Heap} {b : Nat} (hx : RunsAs sig ι P H x b
      (.inst D qs₀ lb ps₀ (InstanceArgs.positionsIn names κ r Ss νs b₁)))
    {Δ : Scope} {l₁ : List (Level 0)} {c₁ : InstanceArgs 0 [] Δ} {f : Observations}
    (hf : ∀ {d : Name} {p q ς : Grade} {ps' : List Parameter} {Ξ : Scope}
      {Θ : Telescope decl.levels Ξ ps'} {B : Term decl.levels (Ξ.extend ps'.length)}
      {ψ : ResultOwnership Grade ps'.length} (hpos : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ),
      B.nest (fun _ => none) (Nesting.liftN ps'.length (hpos.nesting (Nesting.ofArgs νs))) =
        .plain → hpos.sort.quality = .type → ∀ (us : Args 0 [] ps') w,
        Computesι sig ι ((f d ps').subst us.toSubst) w ↔
          Computesι sig ι ((x.observation D qs₀ l₁ ps₀ c₁ d ps').subst us.toSubst) w)
    {d : Name} {p q ς : Grade} {ps' : List Parameter} {Ξ : Scope}
    {Θ : Telescope decl.levels Ξ ps'} {B : Term decl.levels (Ξ.extend ps'.length)}
    {ψ : ResultOwnership Grade ps'.length} (hpos : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ)
    (hp : p ∉ Mode.oneOne.erased) (hsd : hpos.sort.quality = .type) {H' : Heap}
    (hH' : H.Extends H') (ts : Args 0 [] ps') (bs : List Nat)
    (hts : EqSubst sig ι (Context.empty.append ((Θ.substLevels hI.levelSubst).subst
      (hpos.obsSubst f b₁.toSubst))) ts.toSubst ts.toSubst)
    (hbs : RunsAsArgs sig ι P H' (Parameter.grades ps') ts bs
      ((Θ.substLevels hI.levelSubst).subst (hpos.obsSubst f b₁.toSubst))) (ϖ : Multiplicity) :
    ∃ i w H'' tr, sig.destructorCase D d = some i ∧
      EvalObs P ϖ H' b i (ψ.map Grade.run) ς.run (ps'.map (·.usage.run))
        (ps'.map (·.requirement.run)) bs w H'' tr ∧
      RunsAs sig ι P H'' ((x.observation D qs₀ l₁ ps₀ c₁ d ps').subst ts.toSubst) w
        (((B.substLevels hI.levelSubst).subst
          (Subst.append (hpos.obsSubst f b₁.toSubst) ts.toSubst)).positionsIn names κ r Grade.one Ss
          (B.nest (fun _ => none)
            (Nesting.liftN ps'.length (hpos.nesting (Nesting.ofArgs νs))))) := by
  rw [← hpos.telescope_positionsIn (names := names) (κ := κ) (r := r) hpo _ _ Ss hin] at hts hbs
  rw [hpos.result_positionsIn hpo _ _ Ss hin]
  exact hx.obs_direct hd h hI hκ hdir hind hf hpos hp hsd hH' ts bs hts hbs ϖ

variable (sig ι P names r qs ls ps κ Ss gs m E₀ Ps leaf) in
/-- The observation of a value, which `Ev` gives, resumes at the type `A`, of the nesting `ν`, the
value of a term `x` at the types of the positions, which a heap that extends `H` holds, and the term
`o` computes as the resumption of `x`. -/
def RunResumedObservation (ν : Nest Name) (A o : Term 0 []) (H : Heap)
    (Ev : Nat → Heap → List Nat → Prop) : Prop :=
  ∃ (ϰ : ResumedNest) (A' x y : Term 0 []) (w : Nat) (H₂ : Heap) (tr : List Nat),
    Term.LevelEquiv A A' ∧ ResumedNest.Agrees sig names [] ϰ ν A' ∧
    Term.Resumed (sig.interpret ι) names r qs ls ps κ Grade.one Ss gs (ν.map .corec) A' x y ∧
    ValidTerm₀ sig ι x (A.positionsIn names κ r Grade.one Ss ν) ∧ H.Extends H₂ ∧
    RunsAs sig ι P H₂ x w (A.positionsIn names κ r Grade.one Ss ν) ∧
    (∀ z, Computesι sig ι o z ↔ Computesι sig ι y z) ∧
    ∀ v H₃, EvalResume H₂ m E₀ Ps (ϰ.erase leaf)
      (⟨some .one, fun _ => none⟩ : ResultOwnership Multiplicity 0) w v H₃ → Ev v H₃ tr

/-- At an instance of a codata type that has a map, the observation, by a destructor whose result
holds no type of the block and whose grade is used at run time, of the value that wraps the address
`b` of a state `x` of the map resumes the observation of `x`, as the premise of
`RunNestDesRel.resumed` asks. -/
theorem RunResumedObservation.codata (hd : sig.Distinct) {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) {qs₀ : List Quality} {lb : List (Level 0)} {ps₀ : List Grade}
    (hI : decl.AsMany qs₀ lb ps₀) (hκ : (decl.sort hI.inst).quality = .type)
    (hdir : (T.body hI.inst).Direct decl.names D) {νs : List (Nest Name)}
    (hpo : ∀ (e : Scope.Entry) (x : Var decl.scope e), Nesting.ofArgs νs x ≠ .plain →
      Destructors.Positive (fun _ _ => True) x (T.body hI.inst))
    (hind : (T.body hI.inst).Independent (Nesting.ofArgs νs))
    {b₁ : InstanceArgs 0 [] decl.scope} (hin : b₁.InstancesAt νs) {x : Term 0 []}
    {ls₁ : List (Level 0)} {hI₁ : decl.AsMany qs₀ ls₁ ps₀} (hls₁ : Level.ListEquiv lb ls₁)
    {s₁ a₁ : InstanceArgs 0 [] decl.scope} {Ss' : States 0 []} {gs' : DestructorBranches 0 []}
    (hm : CodataType.IsMap sig ι names r qs ls ps κ D T hI₁ (Nest.mapList .corec νs) s₁ Ss gs Ss'
      gs')
    (hb₁ : InstanceArgs.LevelEquiv b₁
      ((s₁.uniform decl.varying).withVarying (a₁.varying decl.varying)))
    (hleafs : ∀ j, (leaf j).IsLeaf) {dsr : ResumedNestCases}
    (hag : ResumedNest.Agrees sig names [] (.codata dsr (decl.names.idxOf D)) (.inst νs)
      (.inst D qs₀ ls₁ ps₀ s₁))
    (hxv : ValidTerm₀ sig ι x
      (.inst D qs₀ lb ps₀ (InstanceArgs.positionsIn names κ r Ss νs b₁)))
    {H : Heap} {a b : Nat}
    (hHa : H[a]? = some (.resumed m E₀ Ps (dsr.erase leaf) (decl.names.idxOf D) b))
    (hx : RunsAs sig ι P H x b
      (.inst D qs₀ lb ps₀ (InstanceArgs.positionsIn names κ r Ss νs b₁)))
    {d : Name} {p q ς : Grade} {ps' : List Parameter} {Ξ : Scope}
    {Θ : Telescope decl.levels Ξ ps'} {B : Term decl.levels (Ξ.extend ps'.length)}
    {ψ : ResultOwnership Grade ps'.length} (hpos : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ)
    (hB : B.blockNest decl.names = .plain) {i : Nat} (hi : sig.destructorCase D d = some i)
    (hp : p ∉ Mode.oneOne.erased) (hsd : hpos.sort.quality = .type) {H' : Heap}
    (hH' : H.Extends H') (ts : Args 0 [] ps') (bs : List Nat)
    (hts : EqSubst sig ι (Context.empty.append ((Θ.substLevels hI.levelSubst).subst
      (hpos.obsSubst (x.observation D qs₀ ls₁ ps₀
        ((s₁.uniform decl.varying).withVarying (a₁.varying decl.varying))) b₁.toSubst)))
      ts.toSubst ts.toSubst)
    (hbs : RunsAsArgs sig ι P H' (Parameter.grades ps') ts bs
      ((Θ.substLevels hI.levelSubst).subst (hpos.obsSubst (x.observation D qs₀ ls₁ ps₀
        ((s₁.uniform decl.varying).withVarying (a₁.varying decl.varying))) b₁.toSubst)))
    (ϖ : Multiplicity) :
    RunResumedObservation sig ι P names r qs ls ps κ Ss gs m E₀ Ps leaf
      (B.nest (fun _ => none) (Nesting.liftN ps'.length (hpos.nesting (Nesting.ofArgs νs))))
      ((B.substLevels hI.levelSubst).subst (Subst.append (hpos.obsSubst (x.observation D qs₀ ls₁ ps₀
        ((s₁.uniform decl.varying).withVarying (a₁.varying decl.varying))) b₁.toSubst) ts.toSubst))
      (((Term.corec Grade.one D qs₀ ls₁ ps₀ a₁ (.cons x .nil) Ss' gs').observation D qs₀ ls₁ ps₀
        a₁ d ps').subst ts.toSubst) H'
      (EvalObs P ϖ H' a i (ψ.map Grade.run) ς.run (ps'.map (·.usage.run))
        (ps'.map (·.requirement.run)) bs) := by
  let c₁' := ((InstanceArgs.positionsIn names κ r Ss νs s₁).uniform decl.varying).withVarying
    (a₁.varying decl.varying)
  have hf := fun {d p q ς ps' Ξ Θ B ψ} (hpos : (T.body hI.inst).Pos d p q ς (ps := ps') Ξ Θ B ψ)
      (hq : hpos.sort.quality = .type) us w =>
    hxv.observation_iff hd h hI ls₁ ls₁
      ((s₁.uniform decl.varying).withVarying (a₁.varying decl.varying)) c₁' hpos hκ hq us w
  -- The resumption of the observation of the state, as which that of the map computes.
  obtain ⟨g, hr, hw⟩ := hm.plain hpos a₁ x hB
  have hr' := hr.subst ts.toSubst
  rw [States.subst_rename_weakenN_closed, DestructorBranches.subst_rename_weakenN_closed,
    Term.subst_append] at hr'
  have hv := (ValidEqTerm₀.obs_mapped hd h hI hdir hpo hind hin hxv (l₁ := ls₁) (l₂ := ls₁)
    (c₁ := c₁') (c₂ := c₁') (fun hp _ _ hq us w => hf hp hq us w) hpos
    (fun h => nomatch hB.symm.trans h) hts).1
  obtain ⟨i', w₁, H₂, tr, hi', hev, hxr⟩ := hx.obs_mapped hd h hI hκ hdir hpo hind hin
    (l₁ := ls₁) (c₁ := c₁') (fun hp _ hq us w => hf hp hq us w) hpos hp hsd hH' ts bs hts hbs ϖ
  obtain rfl : i' = i := Option.some.inj (hi'.symm.trans hi)
  obtain ⟨ϰd, hk, hagd, -⟩ := hag.get_erase (leaf := leaf) hd h hI₁ hpos hi hp
  replace hagd := hagd hB (a₁.varying decl.varying) x ts.toSubst
  rw [Term.subst_append] at hagd
  exact ⟨ϰd, _, _, _, w₁, H₂, tr, Destructors.Pos.result_atLevels hI hls₁ hb₁ hpos ts, hagd, hr',
    hv, hev.extends, hxr, hw hsd ts, fun v H₃ hres => .resumed (hH'.getElem? hHa) hk hev
      (by rwa [ResumedNest.unfold_erase hleafs _ hagd.closedAt])⟩

/-- At an instance of a codata type that has a map, the observation, by a recursive destructor whose
grade is used at run time, of the value that wraps the address `b` of a state `x` of the map wraps
the address of the observation of `x`, a value of this observation at the types of the positions of
the result. -/
theorem RunsAs.obs_wrapped (hd : sig.Distinct) {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) {qs₀ : List Quality} {lb : List (Level 0)} {ps₀ : List Grade}
    (hI : decl.AsMany qs₀ lb ps₀) (hκ : (decl.sort hI.inst).quality = .type)
    (hdir : (T.body hI.inst).Direct decl.names D) {νs : List (Nest Name)}
    (hpo : ∀ (e : Scope.Entry) (x : Var decl.scope e), Nesting.ofArgs νs x ≠ .plain →
      Destructors.Positive (fun _ _ => True) x (T.body hI.inst))
    (hind : (T.body hI.inst).Independent (Nesting.ofArgs νs))
    {b₁ : InstanceArgs 0 [] decl.scope} (hin : b₁.InstancesAt νs) {x : Term 0 []}
    {ls₁ : List (Level 0)} (hI₁ : decl.AsMany qs₀ ls₁ ps₀)
    {s₁ : InstanceArgs 0 [] decl.scope} {dsr : ResumedNestCases}
    (hag : ResumedNest.Agrees sig names [] (.codata dsr (decl.names.idxOf D)) (.inst νs)
      (.inst D qs₀ ls₁ ps₀ s₁))
    {H : Heap} {a b : Nat}
    (hHa : H[a]? = some (.resumed m E₀ Ps (dsr.erase leaf) (decl.names.idxOf D) b))
    (hx : RunsAs sig ι P H x b
      (.inst D qs₀ lb ps₀ (InstanceArgs.positionsIn names κ r Ss νs b₁)))
    {Δ : Scope} {l₁ : List (Level 0)} {c₁ : InstanceArgs 0 [] Δ} {f : Observations}
    (hf : ∀ {d : Name} {p q ς : Grade} {ps' : List Parameter} {Ξ : Scope}
      {Θ : Telescope decl.levels Ξ ps'} {B : Term decl.levels (Ξ.extend ps'.length)}
      {ψ : ResultOwnership Grade ps'.length} (hpos : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ),
      B.nest (fun _ => none) (Nesting.liftN ps'.length (hpos.nesting (Nesting.ofArgs νs))) =
        .plain → hpos.sort.quality = .type → ∀ (us : Args 0 [] ps') w,
        Computesι sig ι ((f d ps').subst us.toSubst) w ↔
          Computesι sig ι ((x.observation D qs₀ l₁ ps₀ c₁ d ps').subst us.toSubst) w)
    {d : Name} {p q ς : Grade} {ps' : List Parameter} {Ξ : Scope}
    {Θ : Telescope decl.levels Ξ ps'} {B : Term decl.levels (Ξ.extend ps'.length)}
    {ψ : ResultOwnership Grade ps'.length} (hpos : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ)
    (hB : B.blockNest decl.names = .direct D) {i : Nat} (hi : sig.destructorCase D d = some i)
    (hp : p ∉ Mode.oneOne.erased) (hsd : hpos.sort.quality = .type) {H' : Heap}
    (hH' : H.Extends H') (ts : Args 0 [] ps') (bs : List Nat)
    (hts : EqSubst sig ι (Context.empty.append ((Θ.substLevels hI.levelSubst).subst
      (hpos.obsSubst f b₁.toSubst))) ts.toSubst ts.toSubst)
    (hbs : RunsAsArgs sig ι P H' (Parameter.grades ps') ts bs
      ((Θ.substLevels hI.levelSubst).subst (hpos.obsSubst f b₁.toSubst))) (ϖ : Multiplicity) :
    ∃ w H₂ tr, H'.Extends H₂ ∧
      EvalObs P ϖ H' a i (ψ.map Grade.run) ς.run (ps'.map (·.usage.run))
        (ps'.map (·.requirement.run)) bs H₂.length
        (H₂ ++ [.resumed m E₀ Ps (dsr.erase leaf) (decl.names.idxOf D) w]) tr ∧
      RunsAs sig ι P H₂ ((x.observation D qs₀ l₁ ps₀ c₁ d ps').subst ts.toSubst) w
        (((B.substLevels hI.levelSubst).subst
          (Subst.append (hpos.obsSubst f b₁.toSubst) ts.toSubst)).positionsIn names κ r Grade.one Ss
          (B.nest (fun _ => none)
            (Nesting.liftN ps'.length (hpos.nesting (Nesting.ofArgs νs))))) := by
  obtain ⟨i', w₁, H₂, tr, hi', hev, hxr⟩ := hx.obs_mapped hd h hI hκ hdir hpo hind hin hf hpos hp
    hsd hH' ts bs hts hbs ϖ
  obtain rfl : i' = i := Option.some.inj (hi'.symm.trans hi)
  obtain ⟨ϰd, hk, -, hself⟩ := hag.get_erase (leaf := leaf) hd h hI₁ hpos hi hp
  cases hself _ hB
  exact ⟨w₁, H₂, tr, hev.extends, .resumed (hH'.getElem? hHa) hk hev .codata, hxr⟩

end Resumed

end Sic.Core
