module

public import Sic.Core.RunTime.Relation
public import Sic.Core.Soundness.Corecursors
import Sic.Core.Meaning.Levels.Results
import Sic.Core.Meaning.Uniqueness.Per
import Sic.Core.Resumption.Substitution
import Sic.Core.RunTime.Monotonicity
import Sic.Core.RunTime.Relation.Computation
import Sic.Core.RunTime.Relation.DeclaredTypes
import Sic.Core.RunTime.Relation.Levels
import Sic.Core.Soundness.Closed
import Sic.Core.Soundness.Corecursors.Nested
import Sic.Core.Soundness.Levels
import Sic.Core.Soundness.Recursors.Nested
import Sic.Core.Soundness.Substitution
import Sic.Core.Substitution.Nesting
import Sic.Core.Syntax.Signature
import Sic.Core.Typing.Signature

/-!
# Run Time of the Maps

This module relates at run time the value that the erasure of a corecursor allocates for a result
whose type is an instance of a codata type that has a map.
The value wraps the address of the term of the branch, and an observation of the value resumes the
positions of the observation of this term.

The term of the branch is an instance of a codata type none of whose destructors is recursive or
nested.
Its relation of run time gives its observations at the observations of the term itself, which the
types of the resumptions read.
The relation reads them there because it is the same at equal abstractions for the destructors
after a destructor.

ADE have no codata types, so that this module has no counterpart in them.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {sig : Signature} {ι : Interpretation} {P : Program}

/-! ## Observations at the Observations of a Term

The relation of run time of destructors none of whose results has a position gives the observation
of a value by each destructor at the telescope and the result read at observations that compute as
those of the value. -/

/-- The relation of run time `S` of destructors none of whose results has a position, which relates
the observations `o` to the address `a`, gives the observation of the value at `a` by a destructor
whose grade is used at run time, at arguments related to addresses, at the telescope and the result
read at the observations `f` that compute as `o`. -/
theorem RunDesRel.obs_at (hd : sig.Distinct) {n : Nat} {D d : Name} {p q ς : Grade}
    {ps : List Parameter} :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors 0 Γ ns} → {Ξ : Scope} →
      {Θ : Telescope 0 Ξ ps} → {B : Term 0 (Ξ.extend ps.length)} →
      {ψ : ResultOwnership Grade ps.length} → (hpos : ds.Pos d p q ς Ξ Θ B ψ) →
      {rs : Nat → Nest RunNestLeaf} → (∀ i, rs i = .plain) → {θ : Subst 0 [] Γ} →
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
  | _, _, _, _, _, _, _, .here, _, hN, _, _, h, H, o, f, a, hS, _, hp, H', hH', ts, bs, hts,
      hbs, ϖ => by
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
    | recursive _ hrs | nested _ hrs => exact nomatch (hN 0).symm.trans hrs
  | _, _, _, _, _, _, _, .there hpos, _, hN, _, _, h, H, o, f, a, hS, hf, hp, H', hH', ts, bs,
      hts, hbs, ϖ => by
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
      exact RunDesRel.obs_at hd hpos (fun i => hN (i + 1)) (hG _ hff)
        ((hresp _ _ hof H o a).1 hGo) hf.tail hp H' hH' ts bs hts hbs ϖ
    | recursive _ hrs | nested _ hrs => exact nomatch (hN 0).symm.trans hrs

/-- The rule `(d)` at run time, for a closed term of an instance of a codata type of a universe
none of whose destructors is recursive or nested, at the observations of the term at any
annotations: the relation of run time of the instance gives the observation of the value of the term
by a destructor whose grade is used at run time and whose result is in a universe, without the
validity of the arguments of the instance. -/
theorem RunsAs.obs_plain (hd : sig.Distinct) {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl : ls.length = decl.levels)
    (hs : (decl.sortAt hqp.inst (ls.getFin hl)).quality = .type)
    (hrec : (T.body hqp.inst).Plain decl.names) {as : InstanceArgs 0 [] decl.scope}
    {d : Name} {p q ς : Grade} {ps' : List Parameter} {Ξ : Scope} {Θ : Telescope 0 Ξ ps'}
    {B : Term 0 (Ξ.extend ps'.length)} {ψ : ResultOwnership Grade ps'.length}
    (hpos : ((T.body hqp.inst).substLevels (ls.getFin hl)).Pos d p q ς Ξ Θ B ψ)
    (hp : p ∉ Mode.oneOne.erased) (hsd : hpos.sort.quality = .type) {H : Heap}
    {t : Term 0 []} {a : Nat} (ht : RunsAs sig ι P H t a (.inst D qs ls ps as)) {Δ : Scope}
    (ls' : List (Level 0)) (as' : InstanceArgs 0 [] Δ) {Δ' : Scope} (ls'' : List (Level 0))
    (as'' : InstanceArgs 0 [] Δ') {H' : Heap} (hH' : H.Extends H')
    (ts : Args 0 [] ps') (bs : List Nat)
    (hts : EqSubst sig ι (Context.empty.append
      (Θ.subst (hpos.obsSubst (t.observation D qs ls' ps as') as.toSubst))) ts.toSubst ts.toSubst)
    (hbs : RunsAsArgs sig ι P H' (Parameter.grades ps') ts bs
      (Θ.subst (hpos.obsSubst (t.observation D qs ls' ps as') as.toSubst))) (ϖ : Multiplicity) :
    ∃ i w H'' tr, sig.destructorCase D d = some i ∧
      EvalObs P ϖ H' a i (ψ.map Grade.run) ς.run (ps'.map (·.usage.run))
        (ps'.map (·.requirement.run)) bs w H'' tr ∧
      RunsAs sig ι P H'' ((t.observation D qs ls'' ps as'' d ps').subst ts.toSubst) w
        (B.subst (Subst.append (hpos.obsSubst (t.observation D qs ls' ps as') as.toSubst)
          ts.toSubst)) := by
  obtain ⟨hdecl, hT, hD⟩ := id h
  subst hD
  obtain ⟨v, hcv, hrun⟩ := ht
  cases Computesι.det hd (Whnf.inst ..).computes hcv
  have hnp : ∀ {m b}, ¬PropRel sig ι m (fun m _ => levelRel sig ι m)
      (.inst T.name qs ls ps as) b := fun hk => by
    cases hk with
    | data hc _ _ hv' => exact (hd.inst_data_codata hc h hv'.symm).elim
    | codata h' _ _ hv' hs' =>
      obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.codataInst_unique h h' hv'
      exact nomatch hs.symm.trans hs'
  rcases hrun with ⟨_, _, hk⟩ | ⟨R, hR, htR⟩
  · exact (hnp (levelRel_prop_iff.1 hk)).elim
  cases hR with
  | prop _ _ hk _ => exact (hnp (levelRel_prop_iff.1 hk)).elim
  | univ _ hn =>
    cases levelRel_run_iff.1 hn with
    | data hc _ _ hv' => exact (hd.inst_data_codata hc h hv'.symm).elim
    | codata h' _ _ hv' _ _ _ _ hv₀ _ hS _ _ hm =>
      obtain ⟨rfl, rfl, hTT, rfl, rfl, rfl, has⟩ := hd.codataInst_unique h h' hv'
      cases hTT
      cases has
      obtain ⟨v', hv', hY⟩ := htR
      obtain ⟨o, hco, hSo⟩ := CodataType.runBlockRel_unfold hm
        (TypeDeclaration.codataTypes_nodup (hd.nodup hdecl)) hT hv₀ hY
      have hf := ObsEquiv.of_computes (s := .type) hd h hqp (ls.getFin hl) (ls := ls') (as := as')
        hv' hco
      obtain ⟨i, w, H'', tr, hi, hev, hw⟩ :=
        RunDesRel.obs_at hd hpos (fun i => by simp only [hrec.nestAt i]; rfl)
          (hS _ Family.gfp_respects T hT ls hl as hv₀) hSo hf hp H' hH' ts bs hts hbs ϖ
      have hf' := ObsEquiv.of_computes (s := .type) hd h hqp (ls.getFin hl) (ls := ls'')
        (as := as'') hv' hco
      refine ⟨i, w, H'', tr, hi, hev, (RunsAs.congr_computes fun w' => ?_).2 hw⟩
      rcases hf' with hf' | hf'
      · exact nomatch hf'
      · exact hf' hpos hsd _ w'


/-! ## Resumption of the Maps

The value that wraps the address of a term of an instance of a codata type that has a map resumes
the positions of each observation of the term: its relation of run time at its nesting holds when
the resumption of each position does. -/

section Resumed

variable {names : List Name} {r : Grade} {qs : List Quality} {ls : List (Level 0)}
  {ps : List Grade} {κ : Universe 0} {Ss : States 0 []} {gs : DestructorBranches 0 []} {m : Nat}
  {E₀ : List Nat} {Ps : TargetCorecBranches m} {leaf : Nat → Resumption}

/-- The resumed nesting that agrees with an instance of a codata type that has a map gives each
destructor of the type the resumed nesting of its result, which agrees with its nesting. -/
theorem ResumedNest.Agrees.inst_inv (hd : sig.Distinct) {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) {qs₀ : List Quality} {ls₀ : List (Level 0)}
    {ps₀ : List Grade} (hqp : Instance.AsMany decl.sorts decl.grades qs₀ ps₀)
    (hl : ls₀.length = decl.levels) {as : InstanceArgs 0 [] decl.scope} {νs : List (Nest Name)}
    {ϰ : ResumedNest} (ha : ResumedNest.Agrees sig names ϰ (.inst νs) (.inst D qs₀ ls₀ ps₀ as)) :
    ∃ dsr : ResumedNestCases, ϰ = .map dsr ∧ ∀ i j d, decl.codataCases[i]? = some (j, T, d) →
      ∀ {p q ς : Grade} {ps₁ : List Parameter} {Ξ : Scope} {Θ : Telescope decl.levels Ξ ps₁}
        {B : Term decl.levels (Ξ.extend ps₁.length)} {ψ : ResultOwnership Grade ps₁.length}
        (hpos : (T.body hqp.inst).Pos d p q ς Ξ Θ B ψ), ∃ ϰd, dsr.get i = some (p, ϰd) ∧
          ∀ (t : Term 0 []) (θ : Subst 0 [] (Scope.extend [] ps₁.length)),
            ResumedNest.Agrees sig names ϰd
              (B.nest (fun _ => none)
                (Nesting.liftN ps₁.length (hpos.nesting (Nesting.ofArgs νs))))
              (((B.substLevels (ls₀.getFin hl)).subst
                (Subst.liftN _ (hpos.obsSubstOf D qs₀ ls₀ ps₀ as t))).subst θ) := by
  generalize hA : Term.inst D qs₀ ls₀ ps₀ as = A at ha
  cases ha with
  | map h' _ _ hds hagree =>
    injection hA with _ _ hD hqs hls hps has
    subst hD hqs hls hps
    obtain ⟨rfl, hT⟩ := hd.hasCodataType_unique h h'
    cases eq_of_heq hT
    cases eq_of_heq has
    refine ⟨_, rfl, fun i j d hi p q ς ps₁ Ξ Θ B ψ hpos => ?_⟩
    obtain ⟨⟨p', ϰd⟩, hg, rfl⟩ := Option.map_eq_some_iff.1 (hds i j d hi hpos)
    exact ⟨ϰd, hg, hagree i j d hi hpos ϰd hg⟩
  | data h' => exact (hd.inst_data_codata h' h hA.symm).elim

/-- At an instance of a codata type that has a map, the resumption `w` of a term `t` of the type of
its positions, at the observations of `t` by the destructors before each destructor of the type:
when the result of the destructor has no position, the observations of `t` by it are equal at equal
arguments and compute as those of `w`; when its grade is used at run time, the observation by it of
the value at the address `a` that wraps the address `b` of `t` evaluates through the observation of
the value of `t`, which the resumption of the result of the destructor resumes.
The resumed nesting of the result holds no map of a data type when that of the instance holds none.
-/
theorem Term.Resumed.runObservation (hd : sig.Distinct)
    (hpropd : ∀ {E : Name} {decl' : TypeDeclaration}
      {T'' : CodataType decl'.sorts decl'.grades decl'.levels decl'.scope},
      sig.HasCodataType E decl' T'' → ∀ {I : Instance decl'.sorts decl'.grades},
      decl'.constraint I → ∀ {d : Name} {p q ς : Grade} {ps₁ : List Parameter} {Ξ : Scope}
      {Θ : Telescope decl'.levels Ξ ps₁} {B : Term decl'.levels (Ξ.extend ps₁.length)}
      {ψ : ResultOwnership Grade ps₁.length} (hpos : (T''.body I).Pos d p q ς Ξ Θ B ψ),
      hpos.sort.quality = .prop → p.mode ≠ .oneOne)
    {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) {qs₀ : List Quality} {ls₀ ls₁ : List (Level 0)}
    {ps₀ : List Grade} (hqp : Instance.AsMany decl.sorts decl.grades qs₀ ps₀)
    (hl : ls₀.length = decl.levels) (hadm : decl.constraint hqp.inst)
    (hκ : (decl.sortAt hqp.inst (ls₀.getFin hl)).quality = .type)
    (hrec : (T.body hqp.inst).Plain decl.names) {Lρ : Fin decl.levels → Level 0}
    (hL : ∀ i, Lρ i ≈ ls₀.getFin hl i) (hls₁ : Level.ListEquiv ls₀ ls₁)
    {as₀ as₁ : InstanceArgs 0 [] decl.scope} (has₁ : InstanceArgs.LevelEquiv as₀ as₁)
    {νs : List (Nest Name)} {χ : Grade} {dsr : ResumedNestCases} {t w : Term 0 []}
    (hag : ResumedNest.Agrees sig names (.map dsr) (.inst νs) (.inst D qs₀ ls₁ ps₀ as₁))
    (hnd : dsr.hasData = false)
    (hr : Term.Resumed (sig.interpret ι) names r qs ls ps κ χ Ss gs (.inst νs)
      (.inst D qs₀ ls₁ ps₀ as₁) t w)
    (ht : ValidTerm₀ sig ι t
      (.inst D qs₀ ls₀ ps₀ (InstanceArgs.positionsIn names κ r Ss νs as₀)))
    {d : Name} {p q ς : Grade} {ps' : List Parameter} {Ξ : Scope}
    {Θ : Telescope decl.levels Ξ ps'} {B : Term decl.levels (Ξ.extend ps'.length)}
    {ψ : ResultOwnership Grade ps'.length} (hpos : (T.body hqp.inst).Pos d p q ς Ξ Θ B ψ) :
    ((B.substLevels Lρ).nest (fun _ => none)
        (Nesting.liftN ps'.length ((hpos.substLevels Lρ).nesting (Nesting.ofArgs νs))) = .plain →
      (∀ ts us : Args 0 [] ps',
        EqSubst sig ι (Context.empty.append ((Θ.substLevels Lρ).subst
          ((hpos.substLevels Lρ).obsSubst (t.observation D qs₀ ls₁ ps₀ as₁) as₀.toSubst)))
          ts.toSubst us.toSubst →
        ValidEqTerm₀ sig ι ((t.observation D qs₀ ls₁ ps₀ as₁ d ps').subst ts.toSubst)
          ((t.observation D qs₀ ls₁ ps₀ as₁ d ps').subst us.toSubst)
          ((B.substLevels Lρ).subst (Subst.append ((hpos.substLevels Lρ).obsSubst
            (t.observation D qs₀ ls₁ ps₀ as₁) as₀.toSubst) ts.toSubst))) ∧
      ((hpos.substLevels Lρ).sort.quality = .prop ∨
        ∀ (τ : Subst 0 [] (Scope.extend [] ps'.length)) z,
          Computesι sig ι ((t.observation D qs₀ ls₁ ps₀ as₁ d ps').subst τ) z ↔
            Computesι sig ι ((w.observation D qs₀ ls₁ ps₀ as₁ d ps').subst τ) z)) ∧
    ∀ {H : Heap} {a b : Nat}, H[a]? = some (.resumed m E₀ Ps (dsr.erase leaf) b) →
      RunsAs sig ι P H t b
        (.inst D qs₀ ls₀ ps₀ (InstanceArgs.positionsIn names κ r Ss νs as₀)) →
      ∀ i, p ∉ Mode.oneOne.erased → sig.destructorCase D d = some i → ∀ H', H.Extends H' →
      ∀ (ts : Args 0 [] ps') (bs : List Nat),
      EqSubst sig ι (Context.empty.append ((Θ.substLevels Lρ).subst
        ((hpos.substLevels Lρ).obsSubst (t.observation D qs₀ ls₁ ps₀ as₁) as₀.toSubst)))
        ts.toSubst ts.toSubst →
      RunsAsArgs sig ι P H' (Parameter.grades ps') ts bs ((Θ.substLevels Lρ).subst
        ((hpos.substLevels Lρ).obsSubst (t.observation D qs₀ ls₁ ps₀ as₁) as₀.toSubst)) →
      ∀ ϖ, ∃ (ϰd : ResumedNest) (A' x y : Term 0 []) (w₁ : Nat) (H₂ : Heap) (tr : List Nat),
        Term.LevelEquiv ((B.substLevels Lρ).subst (Subst.append ((hpos.substLevels Lρ).obsSubst
          (t.observation D qs₀ ls₁ ps₀ as₁) as₀.toSubst) ts.toSubst)) A' ∧
        ResumedNest.Agrees sig names ϰd ((B.substLevels Lρ).nest (fun _ => none)
          (Nesting.liftN ps'.length ((hpos.substLevels Lρ).nesting (Nesting.ofArgs νs)))) A' ∧
        ϰd.hasData = false ∧
        Term.Resumed (sig.interpret ι) names r qs ls ps κ Grade.one Ss gs
          ((B.substLevels Lρ).nest (fun _ => none)
            (Nesting.liftN ps'.length ((hpos.substLevels Lρ).nesting (Nesting.ofArgs νs))))
          A' x y ∧
        ValidTerm₀ sig ι x (((B.substLevels Lρ).subst (Subst.append ((hpos.substLevels Lρ).obsSubst
          (t.observation D qs₀ ls₁ ps₀ as₁) as₀.toSubst) ts.toSubst)).positionsIn
            names κ r Grade.one Ss ((B.substLevels Lρ).nest (fun _ => none)
              (Nesting.liftN ps'.length ((hpos.substLevels Lρ).nesting (Nesting.ofArgs νs))))) ∧
        H'.Extends H₂ ∧ RunsAs sig ι P H₂ x w₁ (((B.substLevels Lρ).subst (Subst.append
          ((hpos.substLevels Lρ).obsSubst (t.observation D qs₀ ls₁ ps₀ as₁) as₀.toSubst)
            ts.toSubst)).positionsIn
            names κ r Grade.one Ss ((B.substLevels Lρ).nest (fun _ => none)
              (Nesting.liftN ps'.length ((hpos.substLevels Lρ).nesting (Nesting.ofArgs νs))))) ∧
        (∀ z, Computesι sig ι ((w.observation D qs₀ ls₁ ps₀ as₁ d ps').subst ts.toSubst) z ↔
          Computesι sig ι y z) ∧
        ∀ v H₃, EvalResume H₂ m E₀ Ps (ϰd.erase leaf)
            (⟨some .one, fun _ => none⟩ : ResultOwnership Multiplicity 0) w₁ v H₃ →
          EvalObs P ϖ H' a i (ψ.map Grade.run) ς.run (ps'.map (·.usage.run))
            (ps'.map (·.requirement.run)) bs v H₃ tr := by
  have eσ : ∀ (f : Observations) (θ : Subst 0 [] decl.scope),
      @Eq (Subst 0 [] Ξ) ((hpos.substLevels Lρ).obsSubst f θ) (hpos.obsSubst f θ) :=
    fun f θ => funext fun {_} => funext fun x => hpos.obsSubst_posSubstLevels Lρ f θ x
  simp only [eσ, hpos.nesting_substLevels, Term.nest_substLevels, hpos.sort_substLevels Lρ,
    Universe.substLevels]
  obtain ⟨hdecl, -, hD⟩ := id h
  subst hD
  have hl₁ : ls₁.length = decl.levels := hls₁.length_eq.symm.trans hl
  have hL₁ : ∀ i, Lρ i ≈ ls₁.getFin hl₁ i :=
    fun i => Level.equivalence.trans (hL i) (hls₁.getFin hl hl₁ i)
  obtain ⟨hl₁', gs', g, rfl, ⟨i₁, j₁, hi₁, hg₁⟩, hin₁, hpo, hr₁⟩ := hr.codata_branch hd h hqp hpos
  have hin : as₀.InstancesAt νs := has₁.symm.instancesAt hin₁
  obtain ⟨S', o₁, o₂, hDes, hSo, hobs⟩ := ValidEqTerm₀.relatedObs_plain hd h hqp hl hrec ht
  have eσ₀ : ∀ (f : Observations) (θ : Subst 0 [] decl.scope),
      @Eq (Subst 0 [] Ξ) ((hpos.substLevels (ls₀.getFin hl)).obsSubst f θ) (hpos.obsSubst f θ) :=
    fun f θ => funext fun {_} => funext fun x => hpos.obsSubst_posSubstLevels _ f θ x
  -- The arguments at the telescope of the destructor at the arguments of the positions.
  have htel : ∀ ts us : Args 0 [] ps', EqSubst sig ι (Context.empty.append
      ((Θ.substLevels Lρ).subst (hpos.obsSubst (t.observation T.name qs₀ ls₁ ps₀ as₁)
        as₀.toSubst))) ts.toSubst us.toSubst →
      EqSubst sig ι (Context.empty.append ((Θ.substLevels (ls₀.getFin hl)).subst
        ((hpos.substLevels (ls₀.getFin hl)).obsSubst (t.observation T.name qs₀ ls₁ ps₀ as₁)
          (InstanceArgs.positionsIn names κ r Ss νs as₀).toSubst))) ts.toSubst us.toSubst :=
    fun ts us hts => by
      rw [eσ₀, hpos.telescope_positionsIn hpo _ _ Ss hin]
      exact EqSubst.levelEquiv (Context.LevelEquiv.append .empty
        (Telescope.LevelEquiv.subst (Subst.LevelEquiv.refl _)
          (Telescope.substLevels_levelEquiv hL Θ))) hts
  -- The types of the positions of the result.
  have hin' : ((B.substLevels Lρ).subst (Subst.liftN ps'.length
      (hpos.obsSubst (t.observation T.name qs₀ ls₁ ps₀ as₁) as₀.toSubst))).InstancesAt
        (B.nest (fun _ => none) (Nesting.liftN ps'.length (hpos.nesting (Nesting.ofArgs νs)))) :=
    (Term.LevelEquiv.subst (Subst.LevelEquiv.liftN _ (Destructors.Pos.obsSubst_levelEquiv
      (fun _ _ => Term.LevelEquiv.refl _) hpos has₁.symm.toSubst))
      (Term.substLevels_levelEquiv (fun i => Level.equivalence.symm (hL₁ i)) B)).instancesAt
      hr₁.instancesAt
  have hpositions : ∀ ts : Args 0 [] ps', ((B.substLevels Lρ).subst (Subst.append
      (hpos.obsSubst (t.observation T.name qs₀ ls₁ ps₀ as₁) as₀.toSubst) ts.toSubst)).positionsIn
        names κ r Grade.one Ss
        (B.nest (fun _ => none) (Nesting.liftN ps'.length (hpos.nesting (Nesting.ofArgs νs)))) =
      (B.substLevels Lρ).subst (Subst.append (hpos.obsSubst (t.observation T.name qs₀ ls₁ ps₀ as₁)
        (InstanceArgs.positionsIn names κ r Ss νs as₀).toSubst) ts.toSubst) := fun ts => by
    rw [← Term.subst_append, ← Term.subst_append, hpos.subst_positionsIn hpo _ _ Ss hin,
      Term.positionsIn_subst names κ r Grade.one _ _ hin', States.subst_rename_weakenN_closed]
  have hBL : ∀ τ : Subst 0 [] (Ξ.extend ps'.length),
      Term.LevelEquiv ((B.substLevels (ls₀.getFin hl)).subst τ) ((B.substLevels Lρ).subst τ) :=
    fun τ =>
    Term.LevelEquiv.subst (Subst.LevelEquiv.refl _)
      (Term.substLevels_levelEquiv (fun i => Level.equivalence.symm (hL i)) B)
  have hxf : ∀ ts us : Args 0 [] ps', EqSubst sig ι (Context.empty.append
      ((Θ.substLevels Lρ).subst (hpos.obsSubst (t.observation T.name qs₀ ls₁ ps₀ as₁)
        as₀.toSubst))) ts.toSubst us.toSubst →
      ValidEqTerm₀ sig ι ((t.observation T.name qs₀ ls₁ ps₀ as₁ d ps').subst ts.toSubst)
        ((t.observation T.name qs₀ ls₁ ps₀ as₁ d ps').subst us.toSubst)
        (((B.substLevels Lρ).subst (Subst.append
          (hpos.obsSubst (t.observation T.name qs₀ ls₁ ps₀ as₁) as₀.toSubst)
            ts.toSubst)).positionsIn names κ r Grade.one Ss (B.nest (fun _ => none)
              (Nesting.liftN ps'.length (hpos.nesting (Nesting.ofArgs νs))))) :=
    fun ts us hts => by
      have hx₀ := DesRel.at_pos hd (hpos.substLevels (ls₀.getFin hl)) (fun _ => rfl) hDes hSo
        (hobs ls₁ as₁).1 (hobs ls₁ as₁).2 ts us (htel ts us hts)
      rw [eσ₀] at hx₀
      rw [hpositions]
      exact hx₀.levelEquiv (Term.LevelEquiv.refl _) (Term.LevelEquiv.refl _) (hBL _)
  -- The observations of the term at both annotations, and of the map, compute alike.
  have hne : (decl.sort hqp.inst).quality ≠ .prop := by
    rw [show (decl.sort hqp.inst).quality = .type from hκ]
    exact nofun
  have hfx : hpos.sort.quality = .type → ∀ τ z,
      Computesι sig ι ((t.observation T.name qs₀ ls₁ ps₀ as₁ d ps').subst τ) z ↔
        Computesι sig ι ((t.observation T.name qs₀ ls₁ ps₀
          (InstanceArgs.positionsIn names κ r Ss νs as₁) d ps').subst τ) z := fun hq τ z =>
    have hq₀ : (hpos.substLevels (ls₀.getFin hl)).sort.quality = .type :=
      (congrArg Universe.quality (hpos.sort_substLevels _)).trans hq
    (((hobs ls₁ as₁).1.resolve_left hne) (hpos.substLevels _) hq₀ τ z).trans
      (((hobs ls₁ _).1.resolve_left hne) (hpos.substLevels _) hq₀ τ z).symm
  have hB := hpos.resultSort (hd.destructors_nodup h)
  have hw : hpos.sort.quality = .type → ∀ (ts : Args 0 [] ps') z,
      Computesι sig ι ((Term.observation T.name qs₀ ls₁ ps₀ as₁
        (.corec Grade.one T.name qs₀ ls₁ ps₀ as₁ .nil (.cons 0 .nil [] .nil) gs') d ps').subst
          ts.toSubst) z ↔ Computesι sig ι (g.subst ts.toSubst) z := fun hq ts z => by
    rw [Term.observation_subst_args]
    exact Computesι.red_iff hd (Red.beta_stateless h hqp hl₁' hi₁ hpos hrec hB hq hg₁ ts
      ⟨_, Term.instantiateTerms_terms _ _⟩)
  refine ⟨fun hpl => ⟨fun ts us hts => ?_, ?_⟩, ?_⟩
  · have hx := hxf ts us hts
    rw [hpl] at hx
    simpa only [Term.positionsIn] using hx
  · cases hq : hpos.sort.quality with
    | prop => exact .inl rfl
    | type =>
      rw [hpl] at hr₁
      cases hr₁
      refine .inr fun τ z => ?_
      obtain ⟨ts, rfl⟩ := Subst.exists_args ps' @τ
      exact (hfx hq _ z).trans (hw hq ts z).symm
  intro H a b hHa hrun i hp hi H' hH' ts bs hts hbs ϖ
  have hsd : hpos.sort.quality = .type := by
    cases hs : hpos.sort.quality with
    | type => rfl
    | prop =>
      exact absurd ((by decide : ∀ p : Grade, p ∉ Mode.oneOne.erased → p.mode = .oneOne) p hp)
        (hpropd h hadm hpos hs)
  have hsd₀ : (hpos.substLevels (ls₀.getFin hl)).sort.quality = .type :=
    (congrArg Universe.quality (hpos.sort_substLevels _)).trans hsd
  have hbs₀ : RunsAsArgs sig ι P H' (Parameter.grades ps') ts bs
      ((Θ.substLevels (ls₀.getFin hl)).subst
        ((hpos.substLevels (ls₀.getFin hl)).obsSubst (t.observation T.name qs₀ ls₁ ps₀ as₁)
          (InstanceArgs.positionsIn names κ r Ss νs as₀).toSubst)) := by
    rw [eσ₀, hpos.telescope_positionsIn hpo _ _ Ss hin]
    exact RunsAsArgs.levelEquiv hd (Telescope.LevelEquiv.subst (Subst.LevelEquiv.refl _)
      (Telescope.substLevels_levelEquiv hL Θ)) hbs
  obtain ⟨i', w₁, H₂, tr, hi', hev, hx⟩ := RunsAs.obs_plain hd h hqp hl hκ hrec
    (hpos.substLevels (ls₀.getFin hl)) hp hsd₀ hrun ls₁ as₁ ls₁
    (InstanceArgs.positionsIn names κ r Ss νs as₁) hH' ts bs (htel ts ts hts) hbs₀ ϖ
  obtain rfl : i' = i := Option.some.inj (hi'.symm.trans hi)
  obtain rfl : i₁ = i' :=
    Option.some.inj ((hd.destructorCase_of_codataCases hdecl hi₁).symm.trans hi)
  obtain ⟨dsr', he, hdsr⟩ := hag.inst_inv hd h hqp hl₁
  cases he
  obtain ⟨ϰd, hgd, hagd⟩ := hdsr i₁ j₁ d hi₁ hpos
  have hk : (dsr.erase leaf).get i₁ = some (p.run, ϰd.erase leaf) := by
    rw [ResumedNestCases.get_erase, hgd]
    simp [(by decide : ∀ p : Grade, p ∉ Mode.oneOne.erased → p.run ≠ .zero) p hp]
  have hr₂ := hr₁.subst ts.toSubst
  rw [States.subst_rename_weakenN_closed, DestructorBranches.subst_rename_weakenN_closed,
    Term.subst_append] at hr₂
  have hag₂ := hagd t ts.toSubst
  rw [Term.subst_append] at hag₂
  rw [eσ₀] at hx
  replace hx := hx.levelEquiv hd (hBL _)
  rw [← hpositions] at hx
  refine ⟨ϰd, _, _, _, w₁, H₂, tr, ?_, hag₂, ResumedNestCases.hasData_get hnd hgd, hr₂,
    ((hxf ts ts hts).congr_computes hd (.inr (hfx hsd _))).symm.congr_computes hd
      (.inr (hfx hsd _)), hev.extends, hx, hw hsd ts,
    fun v H₃ hres => .resumed (hH'.getElem? hHa) hk hev hres⟩
  · exact Term.LevelEquiv.subst (Subst.LevelEquiv.append (Destructors.Pos.obsSubst_levelEquiv
      (fun _ _ => Term.LevelEquiv.refl _) hpos has₁.toSubst) (Subst.LevelEquiv.refl _))
      (Term.substLevels_levelEquiv hL₁ B)

variable (sig ι P names r qs ls ps κ Ss gs m E₀ Ps leaf) in
/-- The resumption `leaf` of a position that holds an instance `A` of the type `D` of the block,
which `Pos` relates to an instance, evaluates the value of a term `x` of the type of the position,
in a heap that extends `H₀`, into a value that `Q D A` relates, in each heap that extends the one
of the evaluation, to the terms that compute as the resumption of `x`. -/
def RunResumedLeaf (H₀ : Heap) (Pos : IndexRel (Term 0 [])) (Q : Name → RunNestLeaf) : Prop :=
  ∀ (χ : Grade) (D : Name) (A A₂ A' x : Term 0 []) (H : Heap) (b : Nat) {c : Nat}
    (ψ : ResultOwnership Multiplicity c), H₀.Extends H → Pos D A A₂ → Term.LevelEquiv A A' →
    ValidTerm₀ sig ι x (Term.positionAt names κ r χ Ss D A) →
    RunsAs sig ι P H x b (Term.positionAt names κ r χ Ss D A) →
    ψ.constant.getD .omega ≤ χ.run →
    ∃ v H', EvalResume H m E₀ Ps (leaf (names.idxOf D)) ψ b v H' ∧ H.Extends H' ∧
      ∀ H'', H'.Extends H'' → ∀ y, (∀ z, Computesι sig ι y z ↔
        Computesι sig ι (Term.observed names (some D) r qs ls ps A' Ss gs κ χ x) z) →
        Q D A H'' y v

mutual

/-- The resumption `w` of a term `t` of the type `A` at the types of the positions of its nesting
`ν`, which the resumed nesting `ϰ` agrees with and holds no map of a data type, evaluates the value
of `t` into a value that the relation of run time `R` of `A` at `ν` relates, in each heap that
extends the one of the evaluation, to the terms that compute as `w`, given that each position,
which `Pos` relates to an instance, does by the relation `Q` that `ν` gives it.
The positions of `A` are those that `Pos` relates to the positions of a type `A₂`.
An instance `A` computes only to types of sorts of the quality `type`, as the result of a destructor
or a field that run time uses does, since the value of a proof is none that the map can rebuild. -/
theorem RunNestRel.resumed (hd : sig.Distinct)
    (hpropd : ∀ {E : Name} {decl' : TypeDeclaration}
      {T'' : CodataType decl'.sorts decl'.grades decl'.levels decl'.scope},
      sig.HasCodataType E decl' T'' → ∀ {I : Instance decl'.sorts decl'.grades},
      decl'.constraint I → ∀ {d : Name} {p q ς : Grade} {ps₁ : List Parameter} {Ξ : Scope}
      {Θ : Telescope decl'.levels Ξ ps₁} {B : Term decl'.levels (Ξ.extend ps₁.length)}
      {ψ : ResultOwnership Grade ps₁.length} (hpos : (T''.body I).Pos d p q ς Ξ Θ B ψ),
      hpos.sort.quality = .prop → p.mode ≠ .oneOne)
    {Pos : IndexRel (Term 0 [])} {Q : Name → RunNestLeaf}
    {H₀ : Heap} (hleaf : RunResumedLeaf sig ι P names r qs ls ps κ Ss gs m E₀ Ps leaf H₀ Pos Q)
    {n : Nat} {τ : Nest RunNestLeaf} {A : Term 0 []} {R : RunRel} :
    RunNestRel sig ι P n (fun m _ => levelRel sig ι m) τ A R →
    ((∃ νs, τ = .inst νs) → A.ComputesToType sig ι) →
    ∀ {ν : Nest Name}, Nest.Rel (fun D Y => Y = Q D) ν τ → ∀ {A₂ : Term 0 []},
      NestPos sig ι Pos ν ν A A₂ →
    ∀ {χ : Grade} {ϰ : ResumedNest} {A' t w : Term 0 []}, Term.LevelEquiv A A' →
      ResumedNest.Agrees sig names ϰ ν A' → ϰ.hasData = false →
      Term.Resumed (sig.interpret ι) names r qs ls ps κ χ Ss gs ν A' t w →
      ValidTerm₀ sig ι t (A.positionsIn names κ r χ Ss ν) →
      ∀ {H : Heap} {b : Nat}, H₀.Extends H → RunsAs sig ι P H t b (A.positionsIn names κ r χ Ss ν) →
      ∀ {c : Nat} (ψ' : ResultOwnership Multiplicity c), ψ'.constant.getD .omega ≤ χ.run →
      ∃ v H', EvalResume H m E₀ Ps (ϰ.erase leaf) ψ' b v H' ∧ H.Extends H' ∧
        ∀ H'', H'.Extends H'' → ∀ y, (∀ z, Computesι sig ι y z ↔ Computesι sig ι w z) →
          R H'' y v
  | .plain hA hR, _, _, hν, _, _, _, _, _, _, _, _, hag, _, hr, _, H, b, _, hrun, _, _, _ => by
    cases hν
    cases hag
    cases hr
    simp only [Term.positionsIn] at hrun
    exact ⟨b, H, .none, List.prefix_refl _, fun H'' hH'' y hy =>
      hR.of_runsAs hd hA ((RunsAs.congr_computes hy).2 (hrun.mono hd hH''))⟩
  | .direct (Y := Y), _, _, hν, _, hP, χ, _, A', t, _, hAA, hag, _, hr, ht, H, b, hH, hrun, _, ψ',
      hψ => by
    cases hν with
    | direct hY =>
      subst hY
      cases hP with
      | direct hE =>
        cases hag
        cases hr
        simp only [Term.positionsIn] at ht hrun
        exact hleaf χ _ _ _ A' t H b ψ' hH hE hAA ht hrun hψ
  | .codata (decl := decl) (D := D) (T := T) (qs := qs₀) (ls := ls₀) (ps := ps₀) (as := as₀) h hqp
      hl hA hadm hκ _ hrec _ hS, _, _, hν, _, hP, _, _, _, t, _, hAA, hag, hnd, hr, ht, H, b, hH,
      hrun, _, _, _ => by
    subst hA
    cases hν with
    | inst hνs =>
      obtain ⟨ls₂, as₂, hl₂, -, -, hPd⟩ := hP.inst_inv hd h hqp hl
      obtain ⟨ls₁, as₁, rfl, hls₁, has₁⟩ := hAA.symm.inst_inv_right
      obtain ⟨dsr, rfl, -⟩ := hag.inst_inv hd h hqp (hls₁.length_eq.trans hl)
      obtain ⟨gs', rfl⟩ := hr.inst_corec hd h
      simp only [Term.positionsIn] at ht hrun
      refine ⟨_, _, .nested, List.prefix_append _ _, fun H'' hH'' y hy =>
        ⟨_, (hy _).2 (Whnf.corec ..).computes, _, ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩, ?_⟩⟩
      refine RunNestDesRel.resumed hd hpropd hleaf hS (Nesting.ofArgs_rel₃ hνs) hPd ?_
        (f := t.observation D qs₀ ls₁ ps₀ as₁) (hH.trans ((List.prefix_append _ _).trans hH''))
        ?_ ?_
      · intro d p q ς ps' Ξ Θ B ψ hpos
        refine Destructors.Pos.substLevels_rec
          (fun i => (.ofNat (ls₀.getFin hl i).closedValue : Level 0)) (T.body hqp.inst) ?_
          Ξ Θ B ψ hpos
        intro Ξ Θ B ψ hpos hp
        exact (congrArg Universe.quality (hpos.sort_substLevels _)).trans
          (Quality.eq_type_of_not_erased (hpropd h hadm hpos) hp)
      · intro d p q ς ps' Ξ Θ B ψ hpos
        refine Destructors.Pos.substLevels_rec
          (fun i => (.ofNat (ls₀.getFin hl i).closedValue : Level 0)) (T.body hqp.inst) ?_
          Ξ Θ B ψ hpos
        intro Ξ Θ B ψ hpos hpl
        exact (hr.runObservation hd hpropd h hqp hl hadm hκ hrec
          (fun _ => Level.ofNat_closedValue _) hls₁.symm has₁.symm hag hnd ht hpos (P := P) (m := m)
          (E₀ := E₀) (Ps := Ps) (leaf := leaf)).1 hpl
      · intro d p q ς ps' Ξ Θ B ψ hpos
        refine Destructors.Pos.substLevels_rec
          (fun i => (.ofNat (ls₀.getFin hl i).closedValue : Level 0)) (T.body hqp.inst) ?_
          Ξ Θ B ψ hpos
        intro Ξ Θ B ψ hpos i hp hi H' hH' ts bs hts hbs ϖ
        exact (hr.runObservation hd hpropd h hqp hl hadm hκ hrec
          (fun _ => Level.ofNat_closedValue _) hls₁.symm has₁.symm hag hnd ht hpos).2
          (hH''.getElem? (by simp))
          (hrun.mono hd ((List.prefix_append _ _).trans hH'')) i hp hi H' hH' ts bs hts hbs ϖ
  | .codataProp h hqp hl hA _ _ _ _, _, _, hν, _, _, _, _, _, _, _, hAA, hag, _, _, _, H, b, _, _,
      _,
      _, _ => by
    subst hA
    cases hν with
    | inst _ =>
      obtain ⟨ls₁, as₁, rfl, hls₁, -⟩ := hAA.symm.inst_inv_right
      obtain ⟨dsr, rfl, -⟩ := hag.inst_inv hd h hqp (hls₁.length_eq.trans hl)
      exact ⟨_, _, .nested, List.prefix_append _ _, fun _ _ _ _ => trivial⟩
  | .dataProp (decl := decl) h hqp hl hA _ hκ _, hτ, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _ => by
    -- A type of a sort of propositions is no type of a sort of types.
    obtain ⟨hdecl, hT, rfl⟩ := id h
    subst hA
    obtain ⟨k, hk⟩ := hτ ⟨_, rfl⟩ _ (Whnf.inst ..).computes
    exact nomatch hκ.symm.trans ((Term.IsTypeOfSort.inst hdecl (TypeDeclaration.name_mem_names hT)
      hqp hl rfl).unique hd hk).1
  | .data h _ _ hA .., _, _, hν, _, _, _, _, _, _, _, hAA, hag, hnd, _, _, _, _, _, _, _, _, _ =>
      by
    subst hA
    cases hν with
    | inst _ =>
      obtain ⟨_, _, rfl, -, -⟩ := hAA.symm.inst_inv_right
      generalize hA' : Term.inst _ _ _ _ _ = A at hag
      cases hag with
      | map h' => exact (hd.inst_data_codata h h' hA').elim
      -- A resumed nesting through the map of a data type is excluded by the hypothesis.
      | data => exact nomatch hnd
termination_by structural h => h

/-- The relation of run time `S` of the destructors `d̄` at the nestings `ν` of their scope, whose
positions hold the relation `Q`, relates observations `o` to the address `a` when, at the
observations `f` by the destructors before each destructor, the observations `f` by a destructor
whose result has no position are equal at equal arguments and compute as those `o`, and when the
observation of the value at `a` by each destructor whose grade is used at run time evaluates through
a value that resumes the observation of a term at the nesting of its result, as
`RunNestRel.resumed` asks, into the observation `o`.
A destructor whose grade is used at run time has a sort of the quality `type`. -/
theorem RunNestDesRel.resumed (hd : sig.Distinct)
    (hpropd : ∀ {E : Name} {decl' : TypeDeclaration}
      {T'' : CodataType decl'.sorts decl'.grades decl'.levels decl'.scope},
      sig.HasCodataType E decl' T'' → ∀ {I : Instance decl'.sorts decl'.grades},
      decl'.constraint I → ∀ {d : Name} {p q ς : Grade} {ps₁ : List Parameter} {Ξ : Scope}
      {Θ : Telescope decl'.levels Ξ ps₁} {B : Term decl'.levels (Ξ.extend ps₁.length)}
      {ψ : ResultOwnership Grade ps₁.length} (hpos : (T''.body I).Pos d p q ς Ξ Θ B ψ),
      hpos.sort.quality = .prop → p.mode ≠ .oneOne)
    {Pos : IndexRel (Term 0 [])} {Q : Name → RunNestLeaf}
    {H₀ : Heap} (hleaf : RunResumedLeaf sig ι P names r qs ls ps κ Ss gs m E₀ Ps leaf H₀ Pos Q)
    {n : Nat} :
    {Γ : Scope} → {nms : List Name} → {ds : Destructors 0 Γ nms} →
      {ν' : Nesting RunNestLeaf Γ} → {θ : Subst 0 [] Γ} → {D : Name} → {S : RunObsRel} →
      RunNestDesRel sig ι P n (fun m _ => levelRel sig ι m) D @ν' ds @θ S →
      ∀ {ν : Nesting Name Γ}, Nesting.Rel (fun D Y => Y = Q D) @ν @ν' → ∀ {θ₂ : Subst 0 [] Γ},
      NestDesPos sig ι Pos @ν @ν ds @θ @θ₂ →
      (∀ (d : Name) (p q ς : Grade) (ps' : List Parameter) (Ξ : Scope) (Θ : Telescope 0 Ξ ps')
        (B : Term 0 (Ξ.extend ps'.length)) (ψ : ResultOwnership Grade ps'.length)
        (hpos : ds.Pos d p q ς Ξ Θ B ψ), p ∉ Mode.oneOne.erased → hpos.sort.quality = .type) →
      ∀ {H : Heap} {a : Nat} {o f : Observations}, H₀.Extends H →
      (∀ (d : Name) (p q ς : Grade) (ps' : List Parameter) (Ξ : Scope) (Θ : Telescope 0 Ξ ps')
        (B : Term 0 (Ξ.extend ps'.length)) (ψ : ResultOwnership Grade ps'.length)
        (hpos : ds.Pos d p q ς Ξ Θ B ψ),
        B.nest (fun _ => none) (Nesting.liftN ps'.length (hpos.nesting @ν)) = .plain →
        (∀ ts us : Args 0 [] ps',
          EqSubst sig ι (Context.empty.append (Θ.subst (hpos.obsSubst f θ))) ts.toSubst
            us.toSubst →
          ValidEqTerm₀ sig ι ((f d ps').subst ts.toSubst) ((f d ps').subst us.toSubst)
            (B.subst (Subst.append (hpos.obsSubst f θ) ts.toSubst))) ∧
        (hpos.sort.quality = .prop ∨ ∀ (τ : Subst 0 [] (Scope.extend [] ps'.length)) z,
          Computesι sig ι ((f d ps').subst τ) z ↔ Computesι sig ι ((o d ps').subst τ) z)) →
      (∀ (d : Name) (p q ς : Grade) (ps' : List Parameter) (Ξ : Scope) (Θ : Telescope 0 Ξ ps')
        (B : Term 0 (Ξ.extend ps'.length)) (ψ : ResultOwnership Grade ps'.length)
        (hpos : ds.Pos d p q ς Ξ Θ B ψ) (i : Nat), p ∉ Mode.oneOne.erased →
        sig.destructorCase D d = some i → ∀ H', H.Extends H' →
        ∀ (ts : Args 0 [] ps') (bs : List Nat),
        EqSubst sig ι (Context.empty.append (Θ.subst (hpos.obsSubst f θ))) ts.toSubst
          ts.toSubst →
        RunsAsArgs sig ι P H' (Parameter.grades ps') ts bs (Θ.subst (hpos.obsSubst f θ)) →
        ∀ ϖ, ∃ (ϰd : ResumedNest) (A' x y : Term 0 []) (w₁ : Nat) (H₂ : Heap) (tr : List Nat),
          Term.LevelEquiv (B.subst (Subst.append (hpos.obsSubst f θ) ts.toSubst)) A' ∧
          ResumedNest.Agrees sig names ϰd
            (B.nest (fun _ => none) (Nesting.liftN ps'.length (hpos.nesting @ν))) A' ∧
          ϰd.hasData = false ∧
          Term.Resumed (sig.interpret ι) names r qs ls ps κ Grade.one Ss gs
            (B.nest (fun _ => none) (Nesting.liftN ps'.length (hpos.nesting @ν))) A' x y ∧
          ValidTerm₀ sig ι x ((B.subst (Subst.append (hpos.obsSubst f θ) ts.toSubst)).positionsIn
            names κ r Grade.one Ss
            (B.nest (fun _ => none) (Nesting.liftN ps'.length (hpos.nesting @ν)))) ∧
          H'.Extends H₂ ∧ RunsAs sig ι P H₂ x w₁
            ((B.subst (Subst.append (hpos.obsSubst f θ) ts.toSubst)).positionsIn
              names κ r Grade.one Ss
              (B.nest (fun _ => none) (Nesting.liftN ps'.length (hpos.nesting @ν)))) ∧
          (∀ z, Computesι sig ι ((o d ps').subst ts.toSubst) z ↔ Computesι sig ι y z) ∧
          ∀ v H₃, EvalResume H₂ m E₀ Ps (ϰd.erase leaf)
              (⟨some .one, fun _ => none⟩ : ResultOwnership Multiplicity 0) w₁ v H₃ →
            EvalObs P ϖ H' a i (ψ.map Grade.run) ς.run (ps'.map (·.usage.run))
              (ps'.map (·.requirement.run)) bs v H₃ tr) →
      S H o a
  | _, _, _, _, _, _, _, .nil, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _, _, _, _, θ, _, _,
      .cons (d := d) (ps := ps') (p := p) (q := q) (ς := ς) (Θ := Θ) (B := B) (ψ := ψ)
        (ds := ds) hi hν' hΘ hRΘ F R hF hR G hG hresp _, ν, hν, θ₂, hP, hq, H, a, o, f, hH, hv,
        hr =>
      by
    have ihm := levelRel_isPer_lt (ι := ι) hd n
    have hT := TelRel.eqSubst_iff_plain hd hΘ
    have hSp := TelRel.isPer hd ihm (fun _ => .plain) hΘ
    have hνB := Term.nest_rel₃ (Nesting.liftN_rel₃ ps'.length hν) B
    have hplain : B.nest (fun _ => none) (Nesting.liftN ps'.length ν) = .plain :=
      hνB.eq_plain.1.1 hν'
    have hvd := hv d p q ς ps' _ Θ B ψ .here hplain
    have hFv : ∀ ts : Args 0 [] ps', _ → ∃ v, FieldRel sig ι n (fun m _ => levelRel sig ι m) _ v
        (F ts.terms) := fun ts hts => by
      cases hF ts hts with
      | plain _ hF' => exact ⟨_, hF'⟩
    have hAf : AbstractionRel _ F (f d ps') (f d ps') := fun ts us hts => by
      cases hF ts (hSp.left hts) with
      | plain hB hF' => exact hF'.of_validEqTerm hB (hvd.1 ts us ((hT ts us).1 hts))
    have hAo : AbstractionRel _ F (o d ps') (o d ps') :=
      (AbstractionRel.congr_computes hSp hFv (hvd.2.imp_right fun h => ⟨h, h⟩)).1 hAf
    have hAfo : AbstractionRel _ F (o d ps') (f d ps') :=
      (AbstractionRel.congr_computes hSp hFv (hvd.2.imp_right fun h => ⟨h, fun _ _ => .rfl⟩)).1
        hAf
    have hPtail : NestDesPos sig ι Pos (Nesting.lift (e := .secondOrder ps' ψ) @ν)
        (Nesting.lift (e := .secondOrder ps' ψ) @ν) ds
        (Subst.snoc (e := .secondOrder ps' ψ) θ (f d ps'))
        (Subst.snoc (e := .secondOrder ps' ψ) θ₂ (f d ps')) := by
      cases hP with
      | nested _ hG' => exact hG' _ _
      | cons _ _ hG' =>
        refine hG' _ _ fun τ₁ τ₂ hτ => ?_
        obtain ⟨ts, rfl⟩ := Subst.exists_args ps' @τ₁
        obtain ⟨us, rfl⟩ := Subst.exists_args ps' @τ₂
        exact hvd.1 ts us hτ
    refine ⟨hAo, fun hp H' hH' ts bs hts ϖ' => ?_, (hresp _ _ hAfo H o a).2
      (RunNestDesRel.resumed hd hpropd hleaf (hG _ hAf) (Nesting.lift_rel₃ hν) hPtail
        (fun d' p' q' ς' ps'' Ξ' Θ' B' ψ' hpos => hq d' p' q' ς' ps'' Ξ' Θ' B' ψ' (.there hpos)) hH
        (fun d' p' q' ς' ps'' Ξ' Θ' B' ψ' hpos => hv d' p' q' ς' ps'' Ξ' Θ' B' ψ' (.there hpos))
        (fun d' p' q' ς' ps'' Ξ' Θ' B' ψ' hpos => hr d' p' q' ς' ps'' Ξ' Θ' B' ψ' (.there hpos)))⟩
    have htt := RunTelRel.fieldsRel hd ihm hRΘ (fun _ => rfl) _ _ hΘ (fun _ => rfl) H'
      ts.terms bs hts
    have hτ := (hT ts ts).1 htt
    have hgr : ∀ l (p' : Parameter), ps'[l]? = some p' →
        Parameter.grades ps' l ∉ Mode.oneOne.erased → p'.usage ∉ Mode.oneOne.erased :=
      fun _ _ hl h => Parameter.grades_of_getElem? hl ▸ h
    obtain ⟨ϰd, A', x, y, w₁, H₂, tr, hA', hag, hnd, hrs, hx, hH₂, hxr, hy, hev⟩ :=
      hr d p q ς ps' _ Θ B ψ .here _ hp hi H' hH' ts bs hτ
        (RunsAsArgs.of_runTelRel_plain hRΘ _ hgr ts hτ bs hts) ϖ'
    rw [hν'] at hνB
    obtain ⟨v, H₃, hres, -, hR'⟩ := RunNestRel.resumed hd hpropd hleaf (hR ts htt)
      (fun ⟨_, h⟩ => nomatch h) hνB (A₂ := B.subst (Subst.append θ ts.toSubst))
      (by rw [show B.nest (fun _ => none) (Nesting.liftN ps'.length ν) = .plain from hplain]
          exact .plain) hA' hag hnd hrs hx (hH.trans (hH'.trans hH₂)) hxr
      (⟨some .one, fun _ => none⟩ : ResultOwnership Multiplicity 0) (Multiplicity.le_refl' _)
    exact ⟨v, H₃, tr, hev v H₃ hres, hR' _ (List.prefix_refl _) _ hy⟩
  | _, _, _, _, θ, _, _,
      .nested (d := d) (ps := ps') (p := p) (q := q) (ς := ς) (Θ := Θ) (B := B) (ψ := ψ)
        (ds := ds) hi hν' hΘ hRΘ R hR G hG hκB, ν, hν, θ₂, hP, hq, H, a, o, f, hH, hv, hr =>
      by
    have ihm := levelRel_isPer_lt (ι := ι) hd n
    have hT := TelRel.eqSubst_iff_plain hd hΘ
    have hνB := Term.nest_rel₃ (Nesting.liftN_rel₃ ps'.length hν) B
    have hnp : B.nest (fun _ => none) (Nesting.liftN ps'.length ν) ≠ .plain :=
      fun h => hν' (hνB.eq_plain.1.2 h)
    have hPtail : NestDesPos sig ι Pos (Nesting.lift (e := .secondOrder ps' ψ) @ν)
        (Nesting.lift (e := .secondOrder ps' ψ) @ν) ds
        (Subst.snoc (e := .secondOrder ps' ψ) θ (f d ps'))
        (Subst.snoc (e := .secondOrder ps' ψ) θ₂ (f d ps')) := by
      cases hP with
      | cons hν₁ _ _ => exact absurd hν₁ hnp
      | nested _ hG' => exact hG' _ _
    refine ⟨fun hp H' hH' ts bs hts ϖ' => ?_, RunNestDesRel.resumed hd hpropd hleaf (hG (f d ps'))
      (Nesting.lift_rel₃ hν) hPtail
      (fun d' p' q' ς' ps'' Ξ' Θ' B' ψ' hpos => hq d' p' q' ς' ps'' Ξ' Θ' B' ψ' (.there hpos)) hH
      (fun d' p' q' ς' ps'' Ξ' Θ' B' ψ' hpos => hv d' p' q' ς' ps'' Ξ' Θ' B' ψ' (.there hpos))
      (fun d' p' q' ς' ps'' Ξ' Θ' B' ψ' hpos => hr d' p' q' ς' ps'' Ξ' Θ' B' ψ' (.there hpos))⟩
    have htt := RunTelRel.fieldsRel hd ihm hRΘ (fun _ => rfl) _ _ hΘ (fun _ => rfl) H'
      ts.terms bs hts
    have hτ := (hT ts ts).1 htt
    have hgr : ∀ l (p' : Parameter), ps'[l]? = some p' →
        Parameter.grades ps' l ∉ Mode.oneOne.erased → p'.usage ∉ Mode.oneOne.erased :=
      fun _ _ hl h => Parameter.grades_of_getElem? hl ▸ h
    have hPos : NestPos sig ι Pos (B.nest (fun _ => none) (Nesting.liftN ps'.length ν))
        (B.nest (fun _ => none) (Nesting.liftN ps'.length ν))
        (B.subst (Subst.append θ ts.toSubst)) (B.subst (Subst.append θ₂ ts.toSubst)) := by
      cases hP with
      | cons hν₁ _ _ => exact absurd hν₁ hnp
      | nested hB _ => exact hB _ _ hτ
    obtain ⟨ϰd, A', x, y, w₁, H₂, tr, hA', hag, hnd, hrs, hx, hH₂, hxr, hy, hev⟩ :=
      hr d p q ς ps' _ Θ B ψ .here _ hp hi H' hH' ts bs hτ
        (RunsAsArgs.of_runTelRel_plain hRΘ _ hgr ts hτ bs hts) ϖ'
    -- The result type is of the sort of the destructor, a sort of types since its grade is used.
    have hBty : (B.subst (Subst.append θ ts.toSubst)).ComputesToType sig ι := fun v hv => by
      obtain ⟨k, hk⟩ := hκB ts htt
      have e : _ = Quality.type := hq d p q ς ps' _ Θ B ψ .here hp
      refine ⟨k, Computesι.det hd hk.computes hv ▸ ?_⟩
      exact e ▸ hk
    obtain ⟨v, H₃, hres, -, hR'⟩ := RunNestRel.resumed hd hpropd hleaf (hR ts htt)
      (fun _ => hBty) hνB hPos hA'
      hag hnd hrs hx (hH.trans (hH'.trans hH₂)) hxr
      (⟨some .one, fun _ => none⟩ : ResultOwnership Multiplicity 0) (Multiplicity.le_refl' _)
    exact ⟨v, H₃, tr, hev v H₃ hres, hR' _ (List.prefix_refl _) _ hy⟩
termination_by structural _ _ _ _ _ _ _ h => h

end

end Resumed

end Sic.Core
