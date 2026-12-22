module

public import Sic.Core.Nesting.Relation
public import Sic.Core.Resumption.Positivity
public import Sic.Core.RunTime.Relation
import Sic.Core.Meaning.Equality.Nesting
import Sic.Core.Meaning.Levels.Results
import Sic.Core.Meaning.Uniqueness.Per
import Sic.Core.Resumption.Substitution
import Sic.Core.RunTime.Monotonicity
import Sic.Core.RunTime.Relation.Computation
import Sic.Core.RunTime.Relation.DeclaredTypes
import Sic.Core.RunTime.Relation.Levels
import Sic.Core.RunTime.Relation.Recursors.Erasure
import Sic.Core.Soundness.Closed
import Sic.Core.Soundness.Corecursors.DataMaps
import Sic.Core.Soundness.Corecursors.Nested
import Sic.Core.Soundness.Levels
import Sic.Core.Soundness.Recursors.Nested
import Sic.Core.Soundness.Substitution
import Sic.Core.Substitution.Nesting
import Sic.Core.Syntax.Signature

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

The result of a destructor, or a field of a constructor, whose nesting goes through the map of a
data type is resumed by rebuilding each constructor of its value from the resumptions of its fields.
The evaluation of this resumption follows from the terms of the source alone, by induction on their
relation of run time, since a recursive field at an instance outside the support of the relation of
the target still has one.
Its relation of run time then follows by the same induction, on the support of the target, where
the evaluation of each field with a position is the one that the relation of its type gives.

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
    (hI : decl.AsMany qs ls ps)
    (hs : hI.sort.quality = .type)
    (hrec : (T.body hI.inst).Plain decl.names) {as : InstanceArgs 0 [] decl.scope}
    {d : Name} {p q ς : Grade} {ps' : List Parameter} {Ξ : Scope} {Θ : Telescope 0 Ξ ps'}
    {B : Term 0 (Ξ.extend ps'.length)} {ψ : ResultOwnership Grade ps'.length}
    (hpos : ((T.body hI.inst).substLevels hI.levelSubst).Pos d p q ς Ξ Θ B ψ)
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
    | codata h' _ hv' _ _ _ _ hv₀ _ hS _ _ hm =>
      obtain ⟨rfl, rfl, hTT, rfl, rfl, rfl, has⟩ := hd.codataInst_unique h h' hv'
      cases hTT
      cases has
      obtain ⟨v', hv', hY⟩ := htR
      obtain ⟨o, hco, hSo⟩ := CodataType.runBlockRel_unfold hm
        (TypeDeclaration.codataTypes_nodup (hd.nodup hdecl)) hT hv₀ hY
      have hf := ObsEquiv.of_computes (s := .type) hd h hI.toAsMany hI.levelSubst (ls := ls')
        (as := as')
        hv' hco
      obtain ⟨i, w, H'', tr, hi, hev, hw⟩ :=
        RunDesRel.obs_at hd hpos (fun i => by simp only [hrec.nestAt i]; rfl)
          (hS _ Family.gfp_respects T hT ls hI as hv₀) hSo hf hp H' hH' ts bs hts hbs ϖ
      have hf' := ObsEquiv.of_computes (s := .type) hd h hI.toAsMany hI.levelSubst (ls := ls'')
        (as := as'') hv' hco
      refine ⟨i, w, H'', tr, hi, hev, (RunsAs.congr_computes fun w' => ?_).2 hw⟩
      rcases hf' with hf' | hf'
      · exact nomatch hf'
      · exact hf' hpos hsd _ w'


/-! ## Resumption of the Maps

The value that wraps the address of a term of an instance of a codata type that has a map resumes
the positions of each observation of the term, and the constructor of a term of an instance of a
data type that has a map is rebuilt from the resumptions of its fields: the relation of run time of
the term at its nesting holds of the result when the resumption of each position does. -/

section Resumed

variable {names : List Name} {r : Grade} {qs : List Quality} {ls : List (Level 0)}
  {ps : List Grade} {κ : Universe 0} {Ss : States 0 []} {gs : DestructorBranches 0 []} {m : Nat}
  {E₀ : List Nat} {Ps : TargetCorecBranches m} {leaf : Nat → Resumption}

/-- The resumed nesting that agrees with an instance of a codata type that has a map gives each
destructor of the type its index, its grade and the resumed nesting of its result, which agrees with
its nesting. -/
theorem ResumedNest.Agrees.inst_inv (hd : sig.Distinct) {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) {qs₀ : List Quality} {ls₀ : List (Level 0)}
    {ps₀ : List Grade} (hI : decl.AsMany qs₀ ls₀ ps₀) {as : InstanceArgs 0 [] decl.scope}
    {νs : List (Nest Name)}
    {ϰ : ResumedNest} (ha : ResumedNest.Agrees sig names ϰ (.inst νs) (.inst D qs₀ ls₀ ps₀ as)) :
    ∃ dsr : ResumedNestCases, ϰ = .codata dsr (decl.names.idxOf D) ∧
      ∀ c : decl.CodataCase hI.inst, c.T' = T → ∃ ϰd, dsr.get c.i = some (c.j, c.p, ϰd) ∧
        ∀ (t : Term 0 []) (θ : Subst 0 [] (Scope.extend [] c.ps₁.length)),
          ResumedNest.Agrees sig names ϰd
            (c.B.nest (fun _ => none)
              (Nesting.liftN c.ps₁.length (c.hd.nesting (Nesting.ofArgs νs))))
            (((c.B.substLevels hI.levelSubst).subst
              (Subst.liftN _ (c.hd.obsSubstOf D qs₀ ls₀ ps₀ as t))).subst θ) := by
  generalize hA : Term.inst D qs₀ ls₀ ps₀ as = A at ha
  cases ha with
  | codata h' _ hds hagree =>
    injection hA with _ _ hD hqs hls hps has
    subst hD hqs hls hps
    obtain ⟨rfl, hT⟩ := hd.hasCodataType_unique h h'
    cases eq_of_heq hT
    cases eq_of_heq has
    refine ⟨_, rfl, fun c hT => ?_⟩
    obtain ⟨ϰd, hg⟩ := hds c hT
    exact ⟨ϰd, hg, hagree c ϰd hT hg⟩
  | data h' => exact (hd.inst_data_codata h' h hA.symm).elim

/-- At an instance of a codata type that has a map, the resumption `w` of a term `t` of the type of
its positions, at the observations of `t` by the destructors before each destructor of the type:
when the result of the destructor has no position, the observations of `t` by it are equal at equal
arguments and compute as those of `w`; when its grade is used at run time, the observation by it of
the value at the address `a` that wraps the address `b` of `t` evaluates through the observation of
the value of `t`, which the resumption of the result of the destructor resumes. -/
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
    {ps₀ : List Grade} (hI : decl.AsMany qs₀ ls₀ ps₀) (hadm : decl.constraint hI.inst)
    (hκ : hI.sort.quality = .type)
    (hrec : (T.body hI.inst).Plain decl.names) {Lρ : Fin decl.levels → Level 0}
    (hL : ∀ i, Lρ i ≈ hI.levelSubst i) (hls₁ : Level.ListEquiv ls₀ ls₁)
    {as₀ as₁ : InstanceArgs 0 [] decl.scope} (has₁ : InstanceArgs.LevelEquiv as₀ as₁)
    {νs : List (Nest Name)} {χ : Grade} {dsr : ResumedNestCases} {t w : Term 0 []}
    (hleafs : ∀ j, (leaf j).IsLeaf)
    (hag : ResumedNest.Agrees sig names (.codata dsr (decl.names.idxOf D)) (.inst νs)
      (.inst D qs₀ ls₁ ps₀ as₁))
    (hr : Term.Resumed (sig.interpret ι) names r qs ls ps κ χ Ss gs (.inst νs)
      (.inst D qs₀ ls₁ ps₀ as₁) t w)
    (ht : ValidTerm₀ sig ι t
      (.inst D qs₀ ls₀ ps₀ (InstanceArgs.positionsIn names κ r Ss νs as₀)))
    {d : Name} {p q ς : Grade} {ps' : List Parameter} {Ξ : Scope}
    {Θ : Telescope decl.levels Ξ ps'} {B : Term decl.levels (Ξ.extend ps'.length)}
    {ψ : ResultOwnership Grade ps'.length} (hpos : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ) :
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
    ∀ {H : Heap} {a b : Nat},
      H[a]? = some (.resumed m E₀ Ps (dsr.erase leaf) (decl.names.idxOf D) b) →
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
  have hI' := hI.levelEquiv hls₁
  have hL₁ : ∀ i, Lρ i ≈ hI'.levelSubst i :=
    fun i => Level.equivalence.trans (hL i) (hls₁.getFin hI.levels hI'.levels i)
  obtain ⟨_, gs', g, rfl, ⟨i₁, j₁, hi₁, hg₁⟩, hin₁, hpo, hr₁⟩ :=
    hr.codata_branch hd h hI.toAsMany hpos
  have hin : as₀.InstancesAt νs := has₁.symm.instancesAt hin₁
  obtain ⟨S', o₁, o₂, hDes, hSo, hobs⟩ := ValidEqTerm₀.relatedObs_plain hd h hI hrec ht
  have eσ₀ : ∀ (f : Observations) (θ : Subst 0 [] decl.scope),
      @Eq (Subst 0 [] Ξ) ((hpos.substLevels hI.levelSubst).obsSubst f θ) (hpos.obsSubst f θ) :=
    fun f θ => funext fun {_} => funext fun x => hpos.obsSubst_posSubstLevels _ f θ x
  -- The arguments at the telescope of the destructor at the arguments of the positions.
  have htel : ∀ ts us : Args 0 [] ps', EqSubst sig ι (Context.empty.append
      ((Θ.substLevels Lρ).subst (hpos.obsSubst (t.observation T.name qs₀ ls₁ ps₀ as₁)
        as₀.toSubst))) ts.toSubst us.toSubst →
      EqSubst sig ι (Context.empty.append ((Θ.substLevels hI.levelSubst).subst
        ((hpos.substLevels hI.levelSubst).obsSubst (t.observation T.name qs₀ ls₁ ps₀ as₁)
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
      Term.LevelEquiv ((B.substLevels hI.levelSubst).subst τ) ((B.substLevels Lρ).subst τ) :=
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
      have hx₀ := DesRel.at_pos hd (hpos.substLevels hI.levelSubst) (fun _ => rfl) hDes hSo
        (hobs ls₁ as₁).1 (hobs ls₁ as₁).2 ts us (htel ts us hts)
      rw [eσ₀] at hx₀
      rw [hpositions]
      exact hx₀.levelEquiv (Term.LevelEquiv.refl _) (Term.LevelEquiv.refl _) (hBL _)
  -- The observations of the term at both annotations, and of the map, compute alike.
  have hne : (decl.sort hI.inst).quality ≠ .prop := by
    rw [show (decl.sort hI.inst).quality = .type from hκ]
    exact nofun
  have hfx : hpos.sort.quality = .type → ∀ τ z,
      Computesι sig ι ((t.observation T.name qs₀ ls₁ ps₀ as₁ d ps').subst τ) z ↔
        Computesι sig ι ((t.observation T.name qs₀ ls₁ ps₀
          (InstanceArgs.positionsIn names κ r Ss νs as₁) d ps').subst τ) z := fun hq τ z =>
    have hq₀ : (hpos.substLevels hI.levelSubst).sort.quality = .type :=
      (congrArg Universe.quality (hpos.sort_substLevels _)).trans hq
    (((hobs ls₁ as₁).1.resolve_left hne) (hpos.substLevels _) hq₀ τ z).trans
      (((hobs ls₁ _).1.resolve_left hne) (hpos.substLevels _) hq₀ τ z).symm
  have hB := hpos.resultSort (hd.destructors_nodup h)
  have hw : hpos.sort.quality = .type → ∀ (ts : Args 0 [] ps') z,
      Computesι sig ι ((Term.observation T.name qs₀ ls₁ ps₀ as₁
        (.corec Grade.one T.name qs₀ ls₁ ps₀ as₁ .nil (.cons 0 .nil [] .nil) gs') d ps').subst
          ts.toSubst) z ↔ Computesι sig ι (g.subst ts.toSubst) z := fun hq ts z => by
    rw [Term.observation_subst_args]
    exact Computesι.red_iff hd (Red.beta_stateless h hI' hi₁ hpos hrec hB hq hg₁ ts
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
  have hsd₀ : (hpos.substLevels hI.levelSubst).sort.quality = .type :=
    (congrArg Universe.quality (hpos.sort_substLevels _)).trans hsd
  have hbs₀ : RunsAsArgs sig ι P H' (Parameter.grades ps') ts bs
      ((Θ.substLevels hI.levelSubst).subst
        ((hpos.substLevels hI.levelSubst).obsSubst (t.observation T.name qs₀ ls₁ ps₀ as₁)
          (InstanceArgs.positionsIn names κ r Ss νs as₀).toSubst)) := by
    rw [eσ₀, hpos.telescope_positionsIn hpo _ _ Ss hin]
    exact RunsAsArgs.levelEquiv hd (Telescope.LevelEquiv.subst (Subst.LevelEquiv.refl _)
      (Telescope.substLevels_levelEquiv hL Θ)) hbs
  obtain ⟨i', w₁, H₂, tr, hi', hev, hx⟩ := RunsAs.obs_plain hd h hI hκ hrec
    (hpos.substLevels hI.levelSubst) hp hsd₀ hrun ls₁ as₁ ls₁
    (InstanceArgs.positionsIn names κ r Ss νs as₁) hH' ts bs (htel ts ts hts) hbs₀ ϖ
  obtain rfl : i' = i := Option.some.inj (hi'.symm.trans hi)
  obtain rfl : i₁ = i' :=
    Option.some.inj ((hd.destructorCase_of_codataCases hdecl hi₁).symm.trans hi)
  obtain ⟨dsr', he, hdsr⟩ := hag.inst_inv hd h hI'
  cases he
  obtain ⟨ϰd, hgd, hagd⟩ := hdsr ⟨i₁, j₁, _, d, _, _, _, _, _, _, _, _, hi₁, hpos⟩ rfl
  have hk : (dsr.erase leaf).get i₁ =
      some (decl.names.idxOf T.name, p.run, ϰd.erase leaf) := by
    rw [ResumedNestCases.get_erase, hgd, TypeDeclaration.idxOf_codataTypes (hd.nodup hdecl)
      (TypeDeclaration.codataTypes_getElem?_of_codataCases (List.mem_of_getElem? hi₁))]
    simp [(by decide : ∀ p : Grade, p ∉ Mode.oneOne.erased → p.run ≠ .zero) p hp]
  have hr₂ := hr₁.subst ts.toSubst
  rw [States.subst_rename_weakenN_closed, DestructorBranches.subst_rename_weakenN_closed,
    Term.subst_append] at hr₂
  have hag₂ := hagd t ts.toSubst
  rw [Term.subst_append] at hag₂
  rw [eσ₀] at hx
  replace hx := hx.levelEquiv hd (hBL _)
  rw [← hpositions] at hx
  refine ⟨ϰd, _, _, _, w₁, H₂, tr, ?_, hag₂, hr₂,
    ((hxf ts ts hts).congr_computes hd (.inr (hfx hsd _))).symm.congr_computes hd
      (.inr (hfx hsd _)), hev.extends, hx, hw hsd ts,
    fun v H₃ hres => .resumed (hH'.getElem? hHa) hk hev
      (by rwa [ResumedNest.unfold_erase hleafs _
        (fun j hj => by subst hj; cases hagd t ts.toSubst)])⟩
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

-- The cases of the data types make the elaboration of this block exceed the default depth.
set_option maxRecDepth 2000 in
mutual

/-- The resumption of a term `t` of the type `A` at the types of the positions of its nesting `ν`,
which the resumed nesting `ϰ` agrees with, evaluates the value of `t`, given that each position,
which `Pos` relates to an instance, does by `hleaf`, and that each position resumes a state.
The evaluation reads only the terms of the source, their equality and their relation of run time.
The positions of `A` are those that `Pos` relates to the positions of a type `A₂`.
An instance `A` computes, at the types of its positions, only to types of sorts of the quality
`type`. -/
theorem ResumedNest.Agrees.evalResume (hd : sig.Distinct) {Pos : IndexRel (Term 0 [])}
    {Q : Name → RunNestLeaf} {H₀ : Heap}
    (hleaf : RunResumedLeaf sig ι P names r qs ls ps κ Ss gs m E₀ Ps leaf H₀ Pos Q)
    (hleafs : ∀ j, (leaf j).IsLeaf) {ϰ : ResumedNest} {ν : Nest Name} {A' : Term 0 []} :
    ResumedNest.Agrees sig names ϰ ν A' → ∀ {A A₂ : Term 0 []}, Term.LevelEquiv A A' →
    NestPos sig ι Pos .map ν ν A A₂ → ∀ {χ : Grade} {t w : Term 0 []},
    Term.Resumed (sig.interpret ι) names r qs ls ps κ χ Ss gs ν A' t w →
    ((∃ νs, ν = .inst νs) → (A.positionsIn names κ r χ Ss ν).ComputesToType sig ι) →
    ValidTerm₀ sig ι t (A.positionsIn names κ r χ Ss ν) →
    ∀ {H : Heap} {b : Nat}, H₀.Extends H → RunsAs sig ι P H t b (A.positionsIn names κ r χ Ss ν) →
    ∀ {c : Nat} (ψ : ResultOwnership Multiplicity c), ψ.constant.getD .omega ≤ χ.run →
    ∃ v H', EvalResume H m E₀ Ps (ϰ.erase leaf) ψ b v H'
  | .plain, _, _, _, _, _, _, _, _, _, _, H, b, _, _, _, _, _ => ⟨b, H, .none⟩
  | .direct, _, _, hAA, hP, χ, t, _, _, _, ht, H, b, hH, hrun, _, ψ, hψ => by
    cases hP with
    | direct hE =>
      simp only [Term.positionsIn] at ht hrun
      obtain ⟨v, H', hev, -⟩ := hleaf χ _ _ _ _ t H b ψ hH hE hAA ht hrun hψ
      exact ⟨v, H', hev⟩
  | .codata .., _, _, _, _, _, _, _, _, _, _, H, _, _, _, _, _, _ => ⟨_, _, .codata⟩
  | .data (decl := decl) (T := T) (E := D) (qs := qs₀) (ls := ls₁) (ps := ps₀) (as := as₁)
      (νs := νs') (cs := cs) h hI hcs hagree, _, _, hAA, hP, χ, t, _, hr, hty, ht, H, b, hH,
      hrun, _, ψ, _ => by
    obtain ⟨hdecl, hT, rfl⟩ := id h
    obtain ⟨ls₀, as₀, rfl, hls₀, has₀⟩ := hAA.inst_inv_right
    have hI₀ := hI.levelEquiv hls₀.symm
    obtain ⟨ls₂, as₂, -, rfl, -, a₁, a₂, -, ha, hNTP⟩ := NestPos.data_inv hd h hI₀ hP
    obtain ⟨Cs, us, rfl, hia₁, hpos₁, hus, hut⟩ := hr.inst_data hd.interpret h.interpret hI
    simp only [Term.positionsIn] at ht hrun hty
    -- The source is an instance of a sort of types.
    obtain ⟨k, hk⟩ := hty ⟨_, rfl⟩ _ (Whnf.inst ..).computes
    have hκ : (decl.sort hI.inst).quality = .type :=
      (hk.unique hd (Term.IsTypeOfSort.inst hdecl (TypeDeclaration.name_mem_names hT) hI₀
        rfl)).1.symm
    -- The relation of run time of the source, a least fixed point.
    obtain ⟨v₀, hcv, hrun'⟩ := hrun
    cases Computesι.det hd (Whnf.inst ..).computes hcv
    have hnp : ∀ {n' b'}, ¬PropRel sig ι n' (fun m _ => levelRel sig ι m)
        (.inst T.name qs₀ ls₀ ps₀ (InstanceArgs.positionsIn names κ r Ss νs' as₀)) b' :=
      fun hk' => by
      cases hk' with
      | data h' _ hv' hs' =>
        obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.dataInst_unique h h' hv'
        exact nomatch hκ.symm.trans hs'
      | codata hc _ hv' => exact (hd.inst_data_codata h hc hv').elim
    rcases hrun' with ⟨_, _, hk'⟩ | ⟨R, hR, htR⟩
    · exact (hnp (levelRel_prop_iff.1 hk')).elim
    cases hR with
    | prop _ _ hk' _ => exact (hnp (levelRel_prop_iff.1 hk')).elim
    | univ ns hn => ?_
    cases levelRel_run_iff.1 hn with
    | codata hc _ hv' => exact (hd.inst_data_codata h hc hv').elim
    | data h' _ hv' _ _ Es hEs hv₀ Sr hSr _ hbr hmr hqr => ?_
    obtain ⟨rfl, rfl, -, rfl, rfl, rfl, ⟨⟩⟩ := hd.dataInst_unique h h' hv'
    obtain ⟨u, hu, hXu⟩ := htR
    -- The equality of the source, a least fixed point.
    obtain ⟨ne, Ee, Se, hEe, -, hSe, hbe, hme, v₁, v₂, hv₁, hv₂, hrel⟩ :=
      ValidEqTerm₀.data_blockRel h hI.toAsMany hκ ht
    cases Computesι.det hd hu hv₁
    cases Computesι.det hd hu hv₂
    have hu₁ : ∀ (e : Scope.Entry) (x : Var decl.scope e), Nesting.ofArgs νs' x ≠ .plain →
        x.level < decl.uniformScope.length := fun e x hx => (hpos₁ e x hx).1
    -- The instances of the block at the values of the levels of the instance.
    let ρ : Fin decl.levels → Nat := fun i => (hI₀.levelSubst i).closedValue
    let lsL : List (Level 0) := List.ofFn fun i => Level.ofNat (ρ i)
    have hlL : lsL.length = decl.levels := List.length_ofFn
    let L : Fin decl.levels → Level 0 := lsL.getFin hlL
    have hgL : L = fun i => Level.ofNat (ρ i) := List.getFin_ofFn _ hlL
    have hL₀ : Level.ListEquiv ls₀ lsL := Level.ListEquiv.of_getFin hI₀.levels hlL fun i => by
      show _ ≈ L i
      rw [hgL]
      exact Level.equivalence.symm (Level.ofNat_closedValue _)
    have hIL := hI₀.levelEquiv hL₀
    have hL₁ : ∀ i, L i ≈ hI.levelSubst i := fun i => by
      rw [hgL]
      exact Level.equivalence.trans (Level.ofNat_closedValue _) (hls₀.getFin hI₀.levels hI.levels i)
    let cB : Name → Args 0 [] decl.varyingParams → Term 0 [] := fun D' bs =>
      .inst D' qs₀ lsL ps₀
        (InstanceArgs.positionsIn names κ r Ss νs' ((as₀.uniform decl.varying).withVarying bs))
    -- The claim, by induction on the source.
    let C : RunBlockFamily := fun D' b x =>
      H₀.Extends x.1 → Family.lfp Ee (DataType.blockStep decl.dataTypes Se) D' b (x.2.1, x.2.1) →
      ∀ bs₁ bs₂ : Args 0 [] decl.varyingParams,
        EqSubst sig ι ((decl.params hI.inst).atLevels ρ)
          ((a₁.uniform decl.varying).withVarying bs₁).toSubst
          ((a₂.uniform decl.varying).withVarying bs₂).toSubst →
        Term.LevelEquiv b (cB D' bs₁) → ∀ H₁, x.1.Extends H₁ →
        ∀ {c : Nat} (ψ : ResultOwnership Multiplicity c), ∃ v H',
          EvalResume H₁ m E₀ Ps (.data (ResumedNestCtors.erase leaf cs) (decl.names.idxOf D')) ψ
            x.2.2 v H'
    have hC := Family.lfp_induct (F := DataType.runBlockStep sig hI.inst decl.dataTypes Sr) C
      hEs.isPer (fun X hX _ _ _ hA x => DataType.runBlockStep_congr (fun T hT hD c hc =>
        hbr X hX T hT c hc _ _ (hD ▸ hA)) x) ?_ hv₀ hXu
    · refine hC hH hrel (as₀.varying decl.varying) (as₂.varying decl.varying) ha ?_ H
        (List.prefix_refl _) ψ
      dsimp only [cB]
      rw [InstanceArgs.withVarying_split]
      exact .inst _ qs₀ ps₀ hL₀ (InstanceArgs.LevelEquiv.refl _)
    intro X hX IH D' b hb ⟨H', u', a'⟩ hstep hH' heq bs₁ bs₂ hEqb hbB H₁ hH₁ c ψ'
    obtain ⟨T', hT', rfl, con, hcon, i, ts, as, ⟨_, _, _, _, _, rfl⟩, hci, hcell, hSX⟩ := hstep
    -- The constructor of the equality of the source is the same.
    have hEb : Ee T'.name b b := Family.lfp_support hEe.isPer heq
    obtain ⟨T'', hT'', hn'', con', hcon', ts₁, ts₂, ⟨_, _, _, _, _, e₁⟩, ⟨_, _, _, _, _, e₂⟩,
      hSe'⟩ := Family.lfp_inv hEe.isPer hme hbe.step hEb heq
    obtain ⟨-, -, -, -, -, -, hcn, rfl⟩ := Term.ctor.inj e₁
    obtain ⟨-, -, -, -, -, -, -, rfl⟩ := Term.ctor.inj e₂
    obtain ⟨-, hTT⟩ := hd.hasDataType_unique ⟨hdecl, hT', rfl⟩ ⟨hdecl, hT'', hn''⟩
    cases eq_of_heq hTT
    cases List.eq_of_nodup_map (hd.constructors_nodup ⟨hdecl, hT', rfl⟩) hcon hcon' hcn
    -- The fields of the source at the instance of the block at the values of the levels.
    have hEsb : Es T'.name b (cB T'.name bs₁) := hEs.levelEquiv _ _ _ _ hb hbB
    have hTs := hSr X hX T' hT' con hcon lsL hIL _ ((hEs.isPer _).right hEsb)
    have hSX' := (hbr X hX T' hT' con hcon _ _ hEsb H' ts as).1 hSX
    have hU := hqr X hX T' hT' con hcon lsL hIL _ ((hEs.isPer _).right hEsb) H' ts as hSX'
    have hEeb : Ee T'.name b (cB T'.name bs₁) := hEe.levelEquiv _ _ _ _ hEb hbB
    have hTe := hSe (Family.lfp Ee (DataType.blockStep decl.dataTypes Se)) Family.lfp_respects T'
      hT' con hcon lsL hIL _ ((hEe.isPer _).right hEeb)
    have hSe'' := (hbe (Family.lfp Ee (DataType.blockStep decl.dataTypes Se)) Family.lfp_respects T'
      hT' con hcon _ _ hEeb ts ts).1 hSe'
    obtain ⟨ts, rfl⟩ := RunTelRel.exists_args hTs H' _ as hSX'
    obtain ⟨j, hcase⟩ := hd.cases_of_constructorCase ⟨hdecl, hT', rfl⟩ hcon hci
    have hj : decl.names.idxOf T'.name = j := TypeDeclaration.idxOf_dataTypes (hd.nodup hdecl)
      (TypeDeclaration.dataTypes_getElem?_of_cases (List.mem_of_getElem? hcase))
    obtain ⟨fs, hfs⟩ := hcs ⟨i, j, T', con, hcase⟩
    -- The resumptions of the fields.
    obtain ⟨_, ws, -, -, hW⟩ := Term.Resumed.data_red h.interpret hI hus hut hcase
      ((InstanceArgs.positionsIn names κ r Ss νs' as₁).uniform decl.varying |>.withVarying bs₁) ts
      (r' := Grade.one) (ς := Grade.one) (χ := Grade.one) (κ' := (decl.sort hI.inst).substLevels
        hI.levelSubst) hκ (D' := T'.name) (qs'' := qs₀) (ls'' := ls₁) (ps'' := ps₀) (as'' := as₁)
      (Cs := Cs)
    rw [InstanceArgs.varying_withVarying] at hW
    have hσ := InstanceArgs.positionsOf_toSubst (names := names) (κ := κ) (r := r) Ss νs' _
      (InstanceArgs.instancesAt_withVarying decl.varying νs' hu₁ (has₀.symm.instancesAt hia₁) bs₁)
    have hΘ₁ : Telescope.LevelEquiv (((con.fields hI.inst).substLevels L).subst
        ((as₀.uniform decl.varying).withVarying bs₁).toSubst)
        (con.fieldsAt hI.inst hI.levelSubst ((as₁.uniform decl.varying).withVarying bs₁)) :=
      Telescope.LevelEquiv.subst (InstanceArgs.LevelEquiv.toSubst
        (InstanceArgs.LevelEquiv.withVarying (has₀.split decl.varying).1 (Args.LevelEquiv.refl _)))
        (Telescope.substLevels_levelEquiv hL₁ _)
    -- The recursive fields, by the hypothesis of the induction.
    have hrec : ∀ {Ψ : Scope} (Λ : Nesting Name Ψ) (σ σ' θ₂ : Subst 0 [] Ψ),
        Subst.PositionsOf names κ r Grade.one Ss Λ σ σ' →
        ∀ (B : Term decl.levels Ψ) (D'' : Name), B.blockNest decl.names = .direct D'' →
        B.nest (fun _ => none) @Λ = Nest.ofArgs νs' →
        (∀ (e : Scope.Entry) (x : Var Ψ e), Λ x ≠ .plain → Term.Positive (fun _ _ => True) x B) →
        ∀ (t : Term 0 []) (H : Heap) (a : Nat), H₀.Extends H →
        RunBlockFamily.leaf sig ι X D'' ((B.substLevels L).subst σ') H t a →
        BlockFamily.leaf sig ι (Family.lfp Ee (DataType.blockStep decl.dataTypes Se)) D''
          ((B.substLevels L).subst σ') t t →
        decl.EqualInstances sig ι hI.toAsMany ρ as₀ as₂ a₁ a₂ D'' ((B.substLevels L).subst σ)
          ((B.substLevels L).subst θ₂) →
        ∀ H₁, H.Extends H₁ → ∃ a' H', EvalResume H₁ m E₀ Ps
          (.data (ResumedNestCtors.erase leaf cs) (decl.names.idxOf D''))
          (⟨some .one, fun _ => none⟩ : ResultOwnership Multiplicity 0) a a' H' := by
      intro Ψ Λ σ σ' θ₂ hσ' B D'' hnb hBμ hBpos t H₂ a₂' hH₂ hXt hEt hPB H₃ hH₃
      obtain ⟨bs₁', bs₂', hEqb', hB₁, -⟩ := hPB
      rw [TypeDeclaration.blockInstance_atLevels_toSubst] at hB₁
      have e₁ := Term.subst_positionsOf (names := names) (κ := κ) (r := r) L B hσ' hBpos
      rw [hBμ] at e₁
      obtain ⟨lsx, ax, hBx, hlsx, haxs⟩ := hB₁.inst_inv_right
      rw [hBx, Term.positionsIn_ofArgs_inst] at e₁
      obtain ⟨u₂, hu₂, hXu₂⟩ := hXt _ (Term.LevelEquiv.refl _)
      obtain ⟨w₁, w₂, hw₁, hw₂, hEu⟩ := hEt _ (Term.LevelEquiv.refl _)
      cases Computesι.det hd hu₂ hw₁
      cases Computesι.det hd hu₂ hw₂
      refine IH D'' _ _ hXu₂ hH₂ hEu bs₁' bs₂' hEqb' ?_ H₃ hH₃ _
      rw [e₁]
      exact .inst D'' qs₀ ps₀ hlsx (InstanceArgs.LevelEquiv.positionsIn names r κ.quality
        (Level.equivalence.refl _) (States.LevelEquiv.refl _) νs' haxs)
    obtain ⟨as', H'', hfs'⟩ := ResumedNestFields.Agrees.evalResume hd hleaf hleafs L
      (Pr := decl.EqualInstances sig ι hI.toAsMany ρ as₀ as₂ a₁ a₂) hrec
      (hagree ⟨i, j, T', con, hcase⟩ fs hfs bs₁ ts) decl.scope (con.fields hI.inst)
      (Nesting.ofArgs νs') _ _ (((as₂.uniform decl.varying).withVarying bs₂).toSubst) _ ts rfl rfl
      rfl hΘ₁ hσ (fun e x hx => (hpos₁ e x hx).2.2 T' hT' con hcon)
      (hgL ▸ hNTP T' hT' con hcon bs₁ bs₂ hEqb) hW _ hTe hSe'' _ hTs hSX' hH' hU H₁ hH₁
    refine ⟨_, _, .data (hH₁.getElem? hcell) ?_ hfs'⟩
    rw [ResumedNestCtors.get_erase, hfs, hj]
    rfl
termination_by structural h => h

/-- The resumptions `fs` of the fields `Θ` of a constructor of a data type, at the levels `L`,
evaluate the values at the addresses `as` of the terms `t̄` of the fields, which are equal and
related at run time to `as` at the substitution `σ'` that gives the types of the positions of `σ`,
where the recursive fields hold `Xe` and `Xs`, given that `hrec` evaluates the recursive fields. -/
theorem ResumedNestFields.Agrees.evalResume (hd : sig.Distinct) {Pos : IndexRel (Term 0 [])}
    {Q : Name → RunNestLeaf} {H₀ : Heap}
    (hleaf : RunResumedLeaf sig ι P names r qs ls ps κ Ss gs m E₀ Ps leaf H₀ Pos Q)
    (hleafs : ∀ j, (leaf j).IsLeaf) {ns ne : Nat} {Xs : Name → RunNestLeaf}
    {Xe : Name → NestLeaf} {Pr : Name → Term 0 [] → Term 0 [] → Prop} {nv : Nat} {μ : Nest Name}
    {k' : Nat} (L : Fin k' → Level 0) {marks : Name → Nat → Prop} {ks : ResumptionCtors}
    {dnames : List Name}
    (hrec : ∀ {Ψ : Scope} (Λ : Nesting Name Ψ) (σ σ' θ₂ : Subst 0 [] Ψ),
      Subst.PositionsOf names κ r Grade.one Ss Λ σ σ' →
      ∀ (B : Term k' Ψ) (D : Name), B.blockNest dnames = .direct D →
      B.nest (fun _ => none) @Λ = μ →
      (∀ (e : Scope.Entry) (x : Var Ψ e), Λ x ≠ .plain → Term.Positive marks x B) →
      ∀ (t : Term 0 []) (H : Heap) (a : Nat), H₀.Extends H →
      Xs D ((B.substLevels L).subst σ') H t a → Xe D ((B.substLevels L).subst σ') t t →
      Pr D ((B.substLevels L).subst σ) ((B.substLevels L).subst θ₂) →
      ∀ H₁, H.Extends H₁ → ∃ a' H', EvalResume H₁ m E₀ Ps (.data ks (dnames.idxOf D))
        (⟨some .one, fun _ => none⟩ : ResultOwnership Multiplicity 0) a a' H') :
    {fs : ResumedNestFields} → {pps : List Parameter} → {nb νb : List (Nest Name)} →
    {As : Terms 0 []} → ResumedNestFields.Agrees sig names dnames fs pps nb νb As →
    ∀ (Ψ : Scope) (Θ : Telescope k' Ψ pps) (Λ : Nesting Name Ψ) (σ σ' θ₂ : Subst 0 [] Ψ)
      (Θ₁ : Telescope 0 [] pps) (ts : Args 0 [] pps),
      nb = Θ.nest dnames → νb = Θ.nestIn (fun _ => none) @Λ → As = Θ₁.typesAt ts →
      Telescope.LevelEquiv ((Θ.substLevels L).subst σ) Θ₁ →
      Subst.PositionsOf names κ r Grade.one Ss Λ σ σ' →
      (∀ (e : Scope.Entry) (x : Var Ψ e), Λ x ≠ .plain → Telescope.Positive marks x Θ) →
      NestTelPos sig ι Pos .map Pr (Nest.marks dnames id) (Nest.marks dnames id) @Λ @Λ
        (Θ.substLevels L) @σ @θ₂ →
      ∀ {ys ws : Terms 0 []}, Terms.Resumed (sig.interpret ι) names r qs ls ps κ nv μ Ss gs nb νb
        As ts.terms ys ws →
      ∀ (Se : FieldsRel), TelRel sig ι ne (fun m _ => levelRel sig ι m) .type
        (fun i => (((Θ.nest dnames)[i]?).getD .plain).map Xe) ((Θ.substLevels L).subst σ') Se →
      Se ts.terms ts.terms →
      ∀ (Rs : RunFieldsRel), RunTelRel sig ι P ns (fun m _ => levelRel sig ι m)
        (fun i => (((Θ.nest dnames)[i]?).getD .plain).map Xs) ((Θ.substLevels L).subst σ') Rs →
      ∀ {H : Heap} {as : List Nat}, Rs H ts.terms as → H₀.Extends H →
      ((Θ.substLevels L).subst σ').UsedTypes sig ι ts.terms →
      ∀ H₁, H.Extends H₁ → ∃ as' H', EvalResumeFields H₁ m E₀ Ps ks (fs.erase leaf) as as' H'
  | _, _, _, _, _, .nil =>
    fun _ Θ _ _ _ _ _ ts _ _ _ _ _ _ _ _ _ _ _ _ _ _ hRs {_ as} has _ _ H₁ _ => by
    cases Θ
    cases ts
    simp only [Telescope.substLevels, Telescope.subst] at hRs
    cases hRs
    cases as with
    | nil => exact ⟨[], H₁, .nil⟩
    | cons => simp [RunFieldsRel.nil] at has
  | _, _, _, _, _, .field (p := p) (ϰ := ϰ) (ν := ν) (A := Af) ha h =>
    have ihn := fun {A A₂ : Term 0 []} (hAA : Term.LevelEquiv A Af) =>
      ResumedNest.Agrees.evalResume hd hleaf hleafs ha (A := A) (A₂ := A₂) hAA
    have ihr := ResumedNestFields.Agrees.evalResume hd hleaf hleafs L hrec h
    fun Ψ Θ Λ σ σ' θ₂ Θ₁ ts hnb hνb hAs hΘ₁ hσ hpos hP {ys ws} hW Se hSe hts Rs hRs {H as} has hH hU
      H₁ hH₁ => by
    cases Θ with
    | cons q _ B Θr => ?_
    cases Θ₁ with
    | cons _ _ A₁ Θ₁r => ?_
    cases ts with
    | cons t ts => ?_
    simp only [Telescope.nest, Telescope.nestIn, Telescope.typesAt, List.cons.injEq,
      Terms.cons.injEq] at hnb hνb hAs
    obtain ⟨hnb₀, rfl⟩ := hnb
    obtain ⟨hν₀, rfl⟩ := hνb
    obtain ⟨hAf, rfl⟩ := hAs
    subst hAf
    simp only [Telescope.substLevels, Telescope.subst] at hP hSe hRs hΘ₁ hU
    simp only [Telescope.nest] at hSe hRs
    cases hΘ₁ with
    | cons _ _ hA₁ hΘ₁ => ?_
    simp only [Args.terms] at hts has hW hU
    rw [← hnb₀] at hSe hRs
    cases hSe with
    | nested hrs => exact absurd rfl hrs
    | cons hA hF G hG _ _ => ?_
    cases hRs with
    | nested hrs => exact absurd rfl hrs
    | cons hA' hF' hR' G' hG' _ => ?_
    obtain ⟨ht, hts⟩ := hts
    cases as with
    | nil => simp [RunFieldsRel.cons] at has
    | cons a as => ?_
    obtain ⟨⟨hFt', hRt⟩, has⟩ := has
    obtain ⟨hUt, hU⟩ := hU
    have hposB : ∀ (e : Scope.Entry) (x : Var Ψ e), Λ x ≠ .plain → Term.Positive marks x B :=
      fun e x hx => (hpos e x hx).cons_inv.1
    have hposr : ∀ (e : Scope.Entry) (x : Var (.var :: Ψ) e),
        Nesting.lift (e := .var) @Λ x ≠ .plain → Telescope.Positive marks x Θr := fun e x hx => by
      cases x with
      | zero => exact absurd rfl hx
      | succ y => exact (hpos e y hx).cons_inv.2
    have hBs := Term.subst_positionsOf (names := names) (κ := κ) (r := r) L B hσ hposB
    have hval := hF.validEqTerm hd hA ht
    have hPP := NestTelPos.inv_unmarked ((Term.nest_substLevels _ L B).trans hnb₀.symm) hP
    simp only [Term.nest_substLevels] at hPP
    have hFp := FieldRel.isPer hd (levelRel_isPer_lt hd ne) hF
    -- The first field.
    have h₁ : ∃ a' H₁', EvalResume H₁ m E₀ Ps
        ((if p.usage.run = .zero then .none else ϰ.erase leaf).unfold (.data ks))
        (⟨some .one, fun _ => none⟩ : ResultOwnership Multiplicity 0) a a' H₁' := by
      by_cases hz : p.usage.run = .zero
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hz)]
        exact ⟨a, H₁, .none⟩
      rw [ite_eq_right_of_eq_false _ _ (eq_false hz)]
      have hp : p.usage ∉ Mode.oneOne.erased := fun h0 =>
        hz ((by decide : ∀ p : Grade, p ∈ Mode.oneOne.erased → p.run = .zero) _ h0)
      by_cases hν : ν = .plain
      · subst hν
        cases ha
        exact ⟨a, H₁, .none⟩
      rw [ResumedNest.unfold_erase hleafs (.data ks) (fun j hj => by subst hj; cases ha)]
      cases hW with
      | plain _ => exact absurd rfl hν
      | positioned _ hw _ => ?_
      rw [← hν₀] at hBs hPP
      rw [hBs] at hval hA hA'
      exact ihn hA₁ (hPP.1 hν) hw
        (fun _ => hBs ▸ hUt hp) hval (hH.trans hH₁)
        ((hR'.runsAs hA' (hRt hp)).mono hd hH₁) _ (Multiplicity.le_refl' _)
    obtain ⟨a', H₁', hev₁, -⟩ : ∃ a' H₁', EvalResume H₁ m E₀ Ps
        ((if p.usage.run = .zero then .none else ϰ.erase leaf).unfold (.data ks))
        (⟨some .one, fun _ => none⟩ : ResultOwnership Multiplicity 0) a a' H₁' ∧ True :=
      let ⟨a', H₁', h⟩ := h₁; ⟨a', H₁', h, trivial⟩
    -- The other fields.
    obtain ⟨w₀, ws', rfl, hW'⟩ : ∃ w₀ ws', ws = .cons w₀ ws' ∧
        Terms.Resumed (sig.interpret ι) names r qs ls ps κ nv μ Ss gs (Θr.nest dnames)
          (Θr.nestIn (fun _ => none) (Nesting.lift (e := .var) @Λ))
          ((Θ₁r.subst₀ (Subst₀.single t)).typesAt ts) ts.terms ys ws' := by
      cases hW with
      | plain hW' => exact ⟨_, _, rfl, hW'⟩
      | positioned _ _ hW' => exact ⟨_, _, rfl, hW'⟩
    have hS' := hG t (hFp.left ht)
    rw [Telescope.subst_lift_single_snoc] at hS'
    have hR'' := hG' t hFt'
    rw [Telescope.subst_lift_single_snoc] at hR'' hU
    obtain ⟨as', H', hfs⟩ := ihr _ Θr
      (Nesting.lift (e := .var) @Λ) (Subst.snoc (e := .var) σ t) (Subst.snoc (e := .var) σ' t)
      (Subst.snoc (e := .var) θ₂ t) _ ts rfl rfl rfl (hΘ₁.rest_snoc t) (hσ.snoc (e₀ := .var) t)
      hposr (hPP.2 t t fun hpl =>
        (Term.subst_positionsOf_plain (names := names) (κ := κ) (r := r) L hσ hposB
          (hν₀ ▸ hpl)) ▸ hval) hW' _ hS' hts _ hR'' has hH hU H₁' (hH₁.trans hev₁.extends)
    exact ⟨a' :: as', H', .cons hev₁ hfs⟩
  | _, _, _, _, _, .recursive (p := p) (D := D) h =>
    have ihr := ResumedNestFields.Agrees.evalResume hd hleaf hleafs L hrec h
    fun Ψ Θ Λ σ σ' θ₂ Θ₁ ts hnb hνb hAs hΘ₁ hσ hpos hP {ys ws} hW Se hSe hts Rs hRs {H as} has hH hU
      H₁ hH₁ => by
    cases Θ with
    | cons q _ B Θr => ?_
    cases Θ₁ with
    | cons _ _ A₁ Θ₁r => ?_
    cases ts with
    | cons t ts => ?_
    simp only [Telescope.nest, Telescope.nestIn, Telescope.typesAt, List.cons.injEq,
      Terms.cons.injEq] at hnb hνb hAs
    obtain ⟨hnb₀, rfl⟩ := hnb
    obtain ⟨hμ, rfl⟩ := hνb
    obtain ⟨hAf, rfl⟩ := hAs
    subst hAf
    simp only [Telescope.substLevels, Telescope.subst] at hP hSe hRs hU
    simp only [Telescope.nest] at hSe hRs
    simp only [Args.terms] at hts has hW hU
    rw [← hnb₀] at hSe hRs
    cases hSe with
    | cons _ _ _ _ _ hrs => exact nomatch hrs
    | nested _ hF G hG => ?_
    have hF' : NestRel sig ι ne (fun m _ => levelRel sig ι m) .type (.direct (Xe D))
        ((B.substLevels L).subst σ') _ := hF
    cases hF' with
    | direct => ?_
    cases hRs with
    | cons _ _ _ _ _ hrs => exact nomatch hrs
    | nested _ hR G' hG' _ => ?_
    have hR' : RunNestRel sig ι P ns (fun m _ => levelRel sig ι m) (.direct (Xs D))
        ((B.substLevels L).subst σ') _ := hR
    cases hR' with
    | direct => ?_
    obtain ⟨ht, hts⟩ := hts
    cases as with
    | nil => simp [RunFieldsRel.cons] at has
    | cons a as => ?_
    obtain ⟨hXt, has⟩ := has
    obtain ⟨-, hU⟩ := hU
    have hposB : ∀ (e : Scope.Entry) (x : Var Ψ e), Λ x ≠ .plain → Term.Positive marks x B :=
      fun e x hx => (hpos e x hx).cons_inv.1
    have hposr : ∀ (e : Scope.Entry) (x : Var (.var :: Ψ) e),
        Nesting.lift (e := .var) @Λ x ≠ .plain → Telescope.Positive marks x Θr := fun e x hx => by
      cases x with
      | zero => exact absurd rfl hx
      | succ y => exact (hpos e y hx).cons_inv.2
    have hPP := NestTelPos.inv_marked ((Term.nest_substLevels _ L B).trans hnb₀.symm) hP
    obtain ⟨_, ws', rfl, hW'⟩ : ∃ w₀ ws', ws = .cons w₀ ws' ∧
        ∃ ys', Terms.Resumed (sig.interpret ι) names r qs ls ps κ nv μ Ss gs (Θr.nest dnames)
          (Θr.nestIn (fun _ => none) (Nesting.lift (e := .var) @Λ))
          ((Θ₁r.subst₀ (Subst₀.single t)).typesAt ts) ts.terms ys' ws' ∧
          B.nest (fun _ => none) @Λ = μ := by
      cases hW with
      | recursive _ hW' => exact ⟨_, _, rfl, _, hW', hμ.symm⟩
    obtain ⟨ys', hW', hBμ⟩ := hW'
    -- The first field.
    have h₁ : ∃ a' H₁', EvalResume H₁ m E₀ Ps
        ((if p.usage.run = .zero then .none else
          ResumedNest.erase leaf (.self (dnames.idxOf D))).unfold (.data ks))
        (⟨some .one, fun _ => none⟩ : ResultOwnership Multiplicity 0) a a' H₁' := by
      by_cases hz : p.usage.run = .zero
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hz)]
        exact ⟨a, H₁, .none⟩
      rw [ite_eq_right_of_eq_false _ _ (eq_false hz)]
      have hp : p.usage ∉ Mode.oneOne.erased := fun h0 =>
        hz ((by decide : ∀ p : Grade, p ∈ Mode.oneOne.erased → p.run = .zero) _ h0)
      exact hrec Λ σ σ' θ₂ hσ B D hnb₀.symm hBμ hposB t H a hH (hXt hp) ht hPP.1 H₁ hH₁
    obtain ⟨a', H₁', hev₁⟩ := h₁
    -- The other fields.
    have hS' := hG t
    have hR'' := hG' t
    rw [Telescope.subst_lift_single_snoc] at hS' hR'' hU
    obtain ⟨as', H', hfs⟩ := ihr _ Θr
      (Nesting.lift (e := .var) @Λ) (Subst.snoc (e := .var) σ t) (Subst.snoc (e := .var) σ' t)
      (Subst.snoc (e := .var) θ₂ t) _ ts rfl rfl rfl
      (by cases hΘ₁ with | cons _ _ _ hΘ₁ => exact hΘ₁.rest_snoc t) (hσ.snoc (e₀ := .var) t)
      hposr (hPP.2 t t) hW' _ hS' hts _ hR'' has hH hU H₁' (hH₁.trans hev₁.extends)
    exact ⟨a' :: as', H', .cons hev₁ hfs⟩
termination_by structural _ _ _ _ _ h => h

end

-- The cases of the data types make the elaboration of this block exceed the default depth.
set_option maxRecDepth 2000 in
mutual

/-- The resumption `w` of a term `t` of the type `A` at the types of the positions of its nesting
`ν`, which the resumed nesting `ϰ` agrees with, evaluates the value of `t` into a value that the
relation of run time `R` of `A` at `ν` relates, in each heap that extends the one of the evaluation,
to the terms that compute as `w`, given that each position, which `Pos` relates to an instance,
does by the relation `Q` that `ν` gives it, and that each position resumes a state.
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
    (hleafs : ∀ j, (leaf j).IsLeaf)
    {n : Nat} {τ : Nest RunNestLeaf} {A : Term 0 []} {R : RunRel} :
    RunNestRel sig ι P n (fun m _ => levelRel sig ι m) τ A R →
    ((∃ νs, τ = .inst νs) → A.ComputesToType sig ι) →
    ∀ {ν : Nest Name}, Nest.Rel (fun D Y => Y = Q D) ν τ → ∀ {A₂ : Term 0 []},
      NestPos sig ι Pos .map ν ν A A₂ →
    ∀ {χ : Grade} {ϰ : ResumedNest} {A' t w : Term 0 []}, Term.LevelEquiv A A' →
      ResumedNest.Agrees sig names ϰ ν A' →
      Term.Resumed (sig.interpret ι) names r qs ls ps κ χ Ss gs ν A' t w →
      ValidTerm₀ sig ι t (A.positionsIn names κ r χ Ss ν) →
      ∀ {H : Heap} {b : Nat}, H₀.Extends H → RunsAs sig ι P H t b (A.positionsIn names κ r χ Ss ν) →
      ∀ {c : Nat} (ψ' : ResultOwnership Multiplicity c), ψ'.constant.getD .omega ≤ χ.run →
      ∃ v H', EvalResume H m E₀ Ps (ϰ.erase leaf) ψ' b v H' ∧ H.Extends H' ∧
        ∀ H'', H'.Extends H'' → ∀ y, (∀ z, Computesι sig ι y z ↔ Computesι sig ι w z) →
          R H'' y v
  | .plain hA hR, _, _, hν, _, _, _, _, _, _, _, _, hag, hr, _, H, b, _, hrun, _, _, _ => by
    cases hν
    cases hag
    cases hr
    simp only [Term.positionsIn] at hrun
    exact ⟨b, H, .none, List.prefix_refl _, fun H'' hH'' y hy =>
      hR.of_runsAs hd hA ((RunsAs.congr_computes hy).2 (hrun.mono hd hH''))⟩
  | .direct (Y := Y), _, _, hν, _, hP, χ, _, A', t, _, hAA, hag, hr, ht, H, b, hH, hrun, _, ψ',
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
  | .codata (decl := decl) (D := D) (T := T) (qs := qs₀) (ls := ls₀) (ps := ps₀) (as := as₀) h hI
      hA hadm hκ _ Eb hEb hA₀ Sb hSb _ hb hm _, _, _, hν, _, hP, _, _, _, t, _, hAA, hag, hr, ht, H,
      b, hH, hrun, _, _, _ => by
    subst hA
    cases hν with
    | inst hνs =>
      obtain ⟨ls₂, as₂, -, -, -, hrec, hPd⟩ := hP.inst_inv hd h hI nofun
      obtain ⟨hdecl, hT, rfl⟩ := id h
      obtain ⟨ls₁, as₁, rfl, hls₁, has₁⟩ := hAA.symm.inst_inv_right
      obtain ⟨dsr, rfl, -⟩ := hag.inst_inv hd h (hI.levelEquiv hls₁.symm)
      obtain ⟨gs', rfl⟩ := hr.inst_corec hd h
      simp only [Term.positionsIn] at ht hrun
      refine ⟨_, _, .codata, List.prefix_append _ _, fun H'' hH'' y hy =>
        ⟨_, (hy _).2 (Whnf.corec ..).computes, CodataType.runBlockRel_fold hEb.isPer hm hb hT hA₀
          ⟨_, ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩, ?_⟩⟩⟩
      refine RunNestDesRel.resumed hd hpropd hleaf hleafs
        (hSb (Family.gfp Eb (CodataType.runBlockStep decl.codataTypes Sb)) Family.gfp_respects T
          hT ls₀ hI as₀ hA₀)
        ((Destructors.Plain.substLevels _ hrec).nestInAt_marks _ _) (Nesting.ofArgs_rel₃ hνs)
        hPd ?_
        (f := t.observation T.name qs₀ ls₁ ps₀ as₁)
        (hH.trans ((List.prefix_append _ _).trans hH'')) ?_ ?_
      · intro d p q ς ps' Ξ Θ B ψ hpos
        refine Destructors.Pos.substLevels_rec hI.levelSubst (T.body hI.inst) ?_ Ξ Θ B ψ hpos
        intro Ξ Θ B ψ hpos hp
        exact (congrArg Universe.quality (hpos.sort_substLevels _)).trans
          (Quality.eq_type_of_not_erased (hpropd h hadm hpos) hp)
      · intro d p q ς ps' Ξ Θ B ψ hpos
        refine Destructors.Pos.substLevels_rec hI.levelSubst (T.body hI.inst) ?_ Ξ Θ B ψ hpos
        intro Ξ Θ B ψ hpos hpl
        exact (hr.runObservation hd hpropd h hI hadm hκ hrec
          (fun _ => Level.equivalence.refl _) hls₁.symm has₁.symm hleafs hag ht hpos (P := P)
          (m := m) (E₀ := E₀) (Ps := Ps) (leaf := leaf)).1 hpl
      · intro d p q ς ps' Ξ Θ B ψ hpos
        refine Destructors.Pos.substLevels_rec hI.levelSubst (T.body hI.inst) ?_ Ξ Θ B ψ hpos
        intro Ξ Θ B ψ hpos i hp hi H' hH' ts bs hts hbs ϖ
        exact (hr.runObservation hd hpropd h hI hadm hκ hrec
          (fun _ => Level.equivalence.refl _) hls₁.symm has₁.symm hleafs hag ht hpos).2
          (hH''.getElem? (by simp))
          (hrun.mono hd ((List.prefix_append _ _).trans hH'')) i hp hi H' hH' ts bs hts hbs ϖ
  | .codataProp h hI hA _ _ _, _, _, hν, _, _, _, _, _, _, _, hAA, hag, _, _, H, b, _, _, _,
      _, _ => by
    subst hA
    cases hν with
    | inst _ =>
      obtain ⟨ls₁, as₁, rfl, hls₁, -⟩ := hAA.symm.inst_inv_right
      obtain ⟨dsr, rfl, -⟩ := hag.inst_inv hd h (hI.levelEquiv hls₁.symm)
      exact ⟨_, _, .codata, List.prefix_append _ _, fun _ _ _ _ => trivial⟩
  | .dataProp (decl := decl) h hI hA _ hκ _, hτ, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _ => by
    -- A type of a sort of propositions is no type of a sort of types.
    obtain ⟨hdecl, hT, rfl⟩ := id h
    subst hA
    obtain ⟨k, hk⟩ := hτ ⟨_, rfl⟩ _ (Whnf.inst ..).computes
    exact nomatch hκ.symm.trans ((Term.IsTypeOfSort.inst hdecl (TypeDeclaration.name_mem_names hT)
      hI rfl).unique hd hk).1
  | .data (decl := decl) (D := D) (T := T) (qs := qs₀) (ls := ls₀) (ps := ps₀) (as := as₀)
      (νs := νs) h hI hA _ hκ _ Et hEt hA₀ St hSt _ hbt hmt _,
      hτ, _, hν, _, hP, χ, _, A', t, w, hAA, hag, hr, ht, H, b, hH, hrun, _, ψ', hψ =>
    have ihS := fun Y hY T' hT' con hcon ls' hI' as' hE' =>
      RunTelRel.resumed hd hpropd hleaf hleafs (hSt Y hY T' hT' con hcon ls' hI' as' hE')
    by
    subst hA
    cases hν with
    | @inst νs' _ _ hνs => ?_
    obtain ⟨hdecl, hT, rfl⟩ := id h
    -- The evaluation, which the source alone gives.
    have hty : (∃ νs, Nest.inst νs' = .inst νs) →
        ((Term.inst T.name qs₀ ls₀ ps₀ as₀).positionsIn names κ r χ Ss (.inst νs')).ComputesToType
          sig ι := fun _ v hv => by
      simp only [Term.positionsIn] at hv
      cases Computesι.det hd (Whnf.inst ..).computes hv
      exact ⟨_, hκ ▸ Term.IsTypeOfSort.inst hdecl (TypeDeclaration.name_mem_names hT) hI rfl⟩
    obtain ⟨vr, Hr, hevr⟩ :=
      ResumedNest.Agrees.evalResume hd hleaf hleafs hag hAA hP hr hty ht hH hrun ψ' hψ
    refine ⟨vr, Hr, hevr, hevr.extends, fun H'' hH'' y hy => ?_⟩
    -- The source.
    obtain ⟨ls₁, as₁, rfl, hls₁, has₁⟩ := hAA.symm.inst_inv_right
    generalize hA'e : Term.inst _ _ _ _ _ = A'' at hag
    cases hag with
    | codata h' => exact (hd.inst_data_codata h h' hA'e).elim
    | @data _ _ _ _ _ _ _ _ cs h' hI' hcs hagree => ?_
    injection hA'e with _ _ hD hqs hls hps has
    subst hD hqs hls hps
    obtain ⟨rfl, hT'⟩ := hd.hasDataType_unique h h'
    cases eq_of_heq hT'
    cases eq_of_heq has
    obtain ⟨ls₂, as₂, -, rfl, -, a₁, a₂, -, ha, hNTP⟩ := NestPos.data_inv hd h hI hP
    obtain ⟨Cs, us, rfl, hia₁, hpos₁, hus, hut⟩ := hr.inst_data hd.interpret h.interpret hI'
    simp only [Term.positionsIn] at ht hrun
    have hκ' : (decl.sort hI.inst).quality = .type := hκ
    have hκ₁ : (hI'.sort).quality = .type := hκ
    -- The relation of run time of the source, a least fixed point.
    obtain ⟨v₀, hcv, hrun'⟩ := hrun
    cases Computesι.det hd (Whnf.inst ..).computes hcv
    have hnp : ∀ {n' b'}, ¬PropRel sig ι n' (fun m _ => levelRel sig ι m)
        (.inst T.name qs₀ ls₀ ps₀ (InstanceArgs.positionsIn names κ r Ss νs' as₀)) b' :=
      fun hk' => by
      cases hk' with
      | data h' _ hv' hs' =>
        obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.dataInst_unique h h' hv'
        exact nomatch hκ'.symm.trans hs'
      | codata hc _ hv' => exact (hd.inst_data_codata h hc hv').elim
    rcases hrun' with ⟨_, _, hk'⟩ | ⟨R, hR, htR⟩
    · exact (hnp (levelRel_prop_iff.1 hk')).elim
    cases hR with
    | prop _ _ hk' _ => exact (hnp (levelRel_prop_iff.1 hk')).elim
    | univ ns hn => ?_
    cases levelRel_run_iff.1 hn with
    | codata hc _ hv' => exact (hd.inst_data_codata h hc hv').elim
    | data h' _ hv' _ _ Es hEs hv₀ Sr hSr _ hbr hmr _ => ?_
    obtain ⟨rfl, rfl, -, rfl, rfl, rfl, ⟨⟩⟩ := hd.dataInst_unique h h' hv'
    obtain ⟨u, hu, hXu⟩ := htR
    -- The equality of the source, a least fixed point.
    obtain ⟨ne, Ee, Se, hEe, -, hSe, hbe, hme, v₁, v₂, hv₁, hv₂, hrel⟩ :=
      ValidEqTerm₀.data_blockRel h hI.toAsMany hκ' ht
    cases Computesι.det hd hu hv₁
    cases Computesι.det hd hu hv₂
    have hu₁ : ∀ (e : Scope.Entry) (x : Var decl.scope e), Nesting.ofArgs νs' x ≠ .plain →
        x.level < decl.uniformScope.length := fun e x hx => (hpos₁ e x hx).1
    -- The instances of the block at the values of the levels of the instance.
    let ρ : Fin decl.levels → Nat := fun i => (hI.levelSubst i).closedValue
    let lsL : List (Level 0) := List.ofFn fun i => Level.ofNat (ρ i)
    have hlL : lsL.length = decl.levels := List.length_ofFn
    let L : Fin decl.levels → Level 0 := lsL.getFin hlL
    have hgL : L = fun i => Level.ofNat (ρ i) := List.getFin_ofFn _ hlL
    have hL₀ : Level.ListEquiv ls₀ lsL := Level.ListEquiv.of_getFin hI.levels hlL fun i => by
      show _ ≈ L i
      rw [hgL]
      exact Level.equivalence.symm (Level.ofNat_closedValue _)
    have hIL := hI.levelEquiv hL₀
    have hL₁ : ∀ i, L i ≈ hI'.levelSubst i := fun i => by
      rw [hgL]
      exact Level.equivalence.trans (Level.ofNat_closedValue _)
        (hls₁.symm.getFin hI.levels hI'.levels i)
    let P₁ := InstanceArgs.positionsIn names κ r Ss νs' as₁
    let κ₁ := hI'.sort
    let cB : Name → Args 0 [] decl.varyingParams → Term 0 [] := fun D' bs =>
      .inst D' qs₀ lsL ps₀
        (InstanceArgs.positionsIn names κ r Ss νs' ((as₀.uniform decl.varying).withVarying bs))
    let cC : Name → Args 0 [] decl.varyingParams → Term 0 [] := fun D' bs =>
      .inst D' qs₀ lsL ps₀ ((as₀.uniform decl.varying).withVarying bs)
    -- The family of the target that the recursive fields hold, everything outside its support.
    let Y : RunBlockFamily := fun D' c x =>
      Et D' c c → Family.lfp Et (DataType.runBlockStep sig hI.inst decl.dataTypes St) D' c x
    have hY : Y.Respects Et := fun D' c c' hc x =>
      ⟨fun h _ => (Family.lfp_respects D' c c' hc x).1 (h ((hEt.isPer D').left hc)),
        fun h _ => (Family.lfp_respects D' c c' hc x).2 (h ((hEt.isPer D').right hc))⟩
    -- The claim, by induction on the source.
    let C : RunBlockFamily := fun D' b x =>
      H₀.Extends x.1 → Family.lfp Ee (DataType.blockStep decl.dataTypes Se) D' b (x.2.1, x.2.1) →
      ∀ bs₁ bs₂ wv : Args 0 [] decl.varyingParams,
        EqSubst sig ι ((decl.params hI.inst).atLevels ρ)
          ((a₁.uniform decl.varying).withVarying bs₁).toSubst
          ((a₂.uniform decl.varying).withVarying bs₂).toSubst →
        Term.LevelEquiv b (cB D' bs₁) → Args.LevelEquiv bs₁ wv → ∀ H₁, x.1.Extends H₁ →
        ∀ {c : Nat} (ψ : ResultOwnership Multiplicity c) v H',
          EvalResume H₁ m E₀ Ps (.data (ResumedNestCtors.erase leaf cs) (decl.names.idxOf D')) ψ
            x.2.2 v H' →
          ∃ z, Computesι sig ι (.recursor Grade.one Grade.one Grade.one D' qs₀ ls₁ ps₀
              ((P₁.uniform decl.varying).withVarying wv) x.2.1 κ₁ Cs us) z ∧
            ∀ H'', H'.Extends H'' → ∀ c, Term.LevelEquiv c (cC D' bs₁) → Y D' c (H'', z, v)
    have hC := Family.lfp_induct (F := DataType.runBlockStep sig hI.inst decl.dataTypes Sr) C
      hEs.isPer (fun X hX _ _ _ hA x => DataType.runBlockStep_congr (fun T hT hD c hc =>
        hbr X hX T hT c hc _ _ (hD ▸ hA)) x) ?_ hv₀ hXu
    · have hbB : Term.LevelEquiv
          (.inst T.name qs₀ ls₀ ps₀ (InstanceArgs.positionsIn names κ r Ss νs' as₀))
          (cB T.name (as₀.varying decl.varying)) := by
        dsimp only [cB]
        rw [InstanceArgs.withVarying_split]
        exact .inst _ qs₀ ps₀ hL₀ (InstanceArgs.LevelEquiv.refl _)
      have hcC : Term.LevelEquiv (.inst T.name qs₀ ls₀ ps₀ as₀)
          (cC T.name (as₀.varying decl.varying)) := by
        dsimp only [cC]
        rw [InstanceArgs.withVarying_split]
        exact .inst _ qs₀ ps₀ hL₀ (InstanceArgs.LevelEquiv.refl _)
      have hwv : Args.LevelEquiv (as₀.varying decl.varying) (P₁.varying decl.varying) := by
        show Args.LevelEquiv _
          ((InstanceArgs.positionsIn names κ r Ss νs' as₁).varying decl.varying)
        rw [InstanceArgs.varying_positionsIn _ _ _ _ _ _ _ hu₁]
        exact (has₁.symm.split decl.varying).2
      obtain ⟨z, hz, hYz⟩ := hC hH hrel (as₀.varying decl.varying) (as₂.varying decl.varying)
        (P₁.varying decl.varying) ha hbB hwv H (List.prefix_refl _) ψ' vr Hr hevr
      rw [InstanceArgs.withVarying_split] at hz
      exact ⟨z, (hy z).2 ((Computesι.redStar_iff hd (RedStar.recursor hv₁.1 hκ₁)).2 hz),
        hYz H'' hH'' _ hcC hA₀⟩
    intro X hX IH D' b hb ⟨Hx, u', a'⟩ hstep hHx heq bs₁ bs₂ wv hEqb hbB hwv H₁ hH₁ c ψ v H₂ hev
    obtain ⟨T', hT', rfl, con, hcon, i, ts, as, ⟨qsx, lsx, psx, Δx, asx, rfl⟩, hci, hcell, hSX⟩ :=
      hstep
    -- The constructor of the equality of the source is the same.
    have hEb : Ee T'.name b b := Family.lfp_support hEe.isPer heq
    obtain ⟨T'', hT'', hn'', con', hcon', ts₁, ts₂, ⟨_, _, _, _, _, e₁⟩, ⟨_, _, _, _, _, e₂⟩,
      hSe'⟩ := Family.lfp_inv hEe.isPer hme hbe.step hEb heq
    obtain ⟨-, -, -, -, -, -, hcn, rfl⟩ := Term.ctor.inj e₁
    obtain ⟨-, -, -, -, -, -, -, rfl⟩ := Term.ctor.inj e₂
    obtain ⟨-, hTT⟩ := hd.hasDataType_unique ⟨hdecl, hT', rfl⟩ ⟨hdecl, hT'', hn''⟩
    cases eq_of_heq hTT
    cases List.eq_of_nodup_map (hd.constructors_nodup ⟨hdecl, hT', rfl⟩) hcon hcon' hcn
    -- The fields of the source at the instance of the block at the values of the levels.
    have hEsb : Es T'.name b (cB T'.name bs₁) := hEs.levelEquiv _ _ _ _ hb hbB
    have hTs := hSr X hX T' hT' con hcon lsL hIL _ ((hEs.isPer _).right hEsb)
    have hSX' := (hbr X hX T' hT' con hcon _ _ hEsb Hx ts as).1 hSX
    have hEeb : Ee T'.name b (cB T'.name bs₁) := hEe.levelEquiv _ _ _ _ hEb hbB
    have hTe := hSe (Family.lfp Ee (DataType.blockStep decl.dataTypes Se)) Family.lfp_respects T'
      hT' con hcon lsL hIL _ ((hEe.isPer _).right hEeb)
    have hSe'' := (hbe (Family.lfp Ee (DataType.blockStep decl.dataTypes Se)) Family.lfp_respects T'
      hT' con hcon _ _ hEeb ts ts).1 hSe'
    obtain ⟨ts, rfl⟩ := RunTelRel.exists_args hTs Hx _ as hSX'
    obtain ⟨j, hcase⟩ := hd.cases_of_constructorCase ⟨hdecl, hT', rfl⟩ hcon hci
    have hj : decl.names.idxOf T'.name = j := TypeDeclaration.idxOf_dataTypes (hd.nodup hdecl)
      (TypeDeclaration.dataTypes_getElem?_of_cases (List.mem_of_getElem? hcase))
    obtain ⟨fs, hfs⟩ := hcs ⟨i, j, T', con, hcase⟩
    -- The evaluation rebuilds the constructor from the evaluations of its fields.
    cases hev with
    | done ho => exact nomatch ho
    | dataErased h₀ => exact nomatch (hH₁.getElem? hcell).symm.trans h₀
    | data h₀ hi hs => ?_
    cases (hH₁.getElem? hcell).symm.trans h₀
    rw [ResumedNestCtors.get_erase, hfs, hj] at hi
    cases hi
    -- The resumptions of the fields.
    obtain ⟨rs₁, ws, hR₁, hred, hW⟩ := Term.Resumed.data_red h.interpret hI' hus hut hcase
      ((P₁.uniform decl.varying).withVarying wv) ts (r' := Grade.one) (ς := Grade.one)
      (χ := Grade.one) hκ₁ (D' := T'.name) (Cs := Cs)
    refine ⟨_, (Computesι.red_iff hd hred).2 (Whnf.ctor ..).computes, fun H'' hH'' c hcC hEc => ?_⟩
    have hEc' : Et T'.name c (cC T'.name bs₁) := hEt.levelEquiv _ _ _ _ hEc hcC
    have hEcc : Et T'.name (cC T'.name bs₁) (cC T'.name bs₁) := (hEt.isPer _).right hEc'
    refine Family.lfp_closed hmt T'.name c hEc _ (hmt Y _ hY Family.lfp_respects
      (fun _ _ hE' _ hy' => hy' hE') T'.name c hEc _ ?_)
    refine (DataType.runBlockStep_congr (fun T hT hD c' hc' =>
      hbt Y hY T hT c' hc' (cC T'.name bs₁) c (by rw [hD]; exact (hEt.isPer _).symm hEc')) _).1 ?_
    have hσ := InstanceArgs.positionsOf_toSubst (names := names) (κ := κ) (r := r) Ss νs' _
      (InstanceArgs.instancesAt_withVarying decl.varying νs' hu₁ (has₁.instancesAt hia₁) bs₁)
    have hΘ₁ : Telescope.LevelEquiv (((con.fields hI.inst).substLevels L).subst
        ((as₀.uniform decl.varying).withVarying bs₁).toSubst)
        (con.fieldsAt hI.inst hI'.levelSubst ((as₁.uniform decl.varying).withVarying
          (((P₁.uniform decl.varying).withVarying wv).varying decl.varying))) := by
      rw [InstanceArgs.varying_withVarying]
      exact Telescope.LevelEquiv.subst (InstanceArgs.LevelEquiv.toSubst
        (InstanceArgs.LevelEquiv.withVarying (has₁.symm.split decl.varying).1 hwv))
        (Telescope.substLevels_levelEquiv hL₁ _)
    have hΘr₁ : Telescope.LevelEquiv (((con.fields hI.inst).substLevels L).subst
        (InstanceArgs.positionsIn names κ r Ss νs'
          ((as₀.uniform decl.varying).withVarying bs₁)).toSubst)
        (con.fieldsAt hI.inst hI'.levelSubst ((P₁.uniform decl.varying).withVarying wv)) := by
      rw [InstanceArgs.positionsIn_withVarying names κ r Ss decl.varying νs' hu₁]
      exact Telescope.LevelEquiv.subst (InstanceArgs.LevelEquiv.toSubst
        (InstanceArgs.LevelEquiv.withVarying ((InstanceArgs.LevelEquiv.positionsIn names r
          κ.quality (Level.equivalence.refl _) (States.LevelEquiv.refl _) νs'
          has₁.symm).split decl.varying).1 hwv))
        (Telescope.substLevels_levelEquiv hL₁ _)
    -- The recursive fields: their recursive results are the maps at their instances.
    have hrec : ∀ {Ψ : Scope} (Λ : Nesting Name Ψ) (σ σ' θ₂ : Subst 0 [] Ψ),
        Subst.PositionsOf names κ r Grade.one Ss Λ σ σ' →
        ∀ (B : Term decl.levels Ψ) (D'' : Name), B.blockNest decl.names = .direct D'' →
        B.nest (fun _ => none) @Λ = Nest.ofArgs νs' →
        (∀ (e : Scope.Entry) (x : Var Ψ e), Λ x ≠ .plain → Term.Positive (fun _ _ => True) x B) →
        ∀ (t : Term 0 []) (H : Heap) (a : Nat), H₀.Extends H →
        RunBlockFamily.leaf sig ι X D'' ((B.substLevels L).subst σ') H t a →
        BlockFamily.leaf sig ι (Family.lfp Ee (DataType.blockStep decl.dataTypes Se)) D''
          ((B.substLevels L).subst σ') t t →
        decl.EqualInstances sig ι hI.toAsMany ρ as₀ as₂ a₁ a₂ D'' ((B.substLevels L).subst σ)
          ((B.substLevels L).subst θ₂) →
        ∀ {Ξ₁ : Scope} {qs₁ : List Quality} {ls₁' : List (Level 0)} {ps₁ : List Grade}
          (a₁r : InstanceArgs 0 [] (Ξ₁.extend decl.varying)),
          Term.LevelEquiv ((B.substLevels L).subst σ') (.inst D'' qs₁ ls₁' ps₁ a₁r) →
        ∀ H₁, H.Extends H₁ → ∀ a' H', EvalResume H₁ m E₀ Ps
          (.data (ResumedNestCtors.erase leaf cs) (decl.names.idxOf D''))
          (⟨some .one, fun _ => none⟩ : ResultOwnership Multiplicity 0) a a' H' →
        ∀ H'', H'.Extends H'' →
          RunBlockFamily.leaf sig ι Y D'' ((B.substLevels L).subst σ) H''
            ((Term.recursorAt Grade.one Grade.one Grade.one qs₀ ls₁ ps₀
              ((P₁.uniform decl.varying).withVarying wv) κ₁ Cs us D'').motiveAt
              (a₁r.varying decl.varying) t) a' := by
      intro Ψ Λ σ σ' θ₂ hσ' B D'' hnb hBμ hBpos t H₃ a₃ hH₃ hXt hEt' hPB Ξ₁ qs₁ ls₁' ps₁ a₁r
        hBr₁ H₄ hH₄ a'' H₅ hev' H₆ hH₆ A'' hA''
      obtain ⟨bs₁', bs₂', hEqb', hB₁, -⟩ := hPB
      rw [TypeDeclaration.blockInstance_atLevels_toSubst] at hB₁
      have e₁ := Term.subst_positionsOf (names := names) (κ := κ) (r := r) L B hσ' hBpos
      rw [hBμ] at e₁
      obtain ⟨lsx', ax, hBx, hlsx, haxs⟩ := hB₁.inst_inv_right
      rw [hBx, Term.positionsIn_ofArgs_inst] at e₁
      have hbB' : Term.LevelEquiv ((B.substLevels L).subst σ') (cB D'' bs₁') := by
        rw [e₁]
        exact .inst D'' qs₀ ps₀ hlsx (InstanceArgs.LevelEquiv.positionsIn names r κ.quality
          (Level.equivalence.refl _) (States.LevelEquiv.refl _) νs' haxs)
      rw [e₁] at hBr₁
      have hv₁' := Term.LevelEquiv.inst_varying (Δ := decl.uniformScope) (n := decl.varying) hBr₁
      rw [InstanceArgs.varying_positionsIn _ _ _ _ _ _ _ hu₁] at hv₁'
      have hbs₁' : Args.LevelEquiv bs₁' (ax.varying decl.varying) :=
        InstanceArgs.varying_withVarying (as₀.uniform decl.varying) bs₁' ▸
          (haxs.symm.split decl.varying).2
      obtain ⟨u₂, hu₂, hXu₂⟩ := hXt _ (Term.LevelEquiv.refl _)
      obtain ⟨w₁, w₂, hw₁, hw₂, hEu⟩ := hEt' _ (Term.LevelEquiv.refl _)
      cases Computesι.det hd hu₂ hw₁
      cases Computesι.det hd hu₂ hw₂
      obtain ⟨z, hz, hYz⟩ := IH D'' _ _ hXu₂ hH₃ hEu bs₁' bs₂' (a₁r.varying decl.varying) hEqb'
        hbB' (hbs₁'.trans hv₁') H₄ hH₄ _ a'' H₅ hev'
      refine ⟨z, ?_, hYz H₆ hH₆ A'' (hA''.symm.trans hB₁)⟩
      rw [Term.recursorAt_motiveAt, InstanceArgs.uniform_withVarying]
      exact (Computesι.redStar_iff hd (RedStar.recursor hu₂.1 hκ₁)).2 hz
    refine ⟨T', hT', rfl, con, hcon, i, ws, _, ⟨_, _, _, _, _, rfl⟩, hci,
      hH''.getElem? List.getElem?_concat_length, ?_⟩
    exact ihS Y hY T' hT' con hcon lsL hIL _ hEcc L hrec decl.scope (con.fields hI.inst)
      (Nesting.ofArgs νs') (Nesting.ofArgs νs) _ _
      (((as₂.uniform decl.varying).withVarying bs₂).toSubst) rfl (fun _ => rfl)
      (Nesting.ofArgs_rel₃ hνs) hσ (fun e x hx => (hpos₁ e x hx).2.2 T' hT' con hcon)
      (hgL ▸ hNTP T' hT' con hcon bs₁ bs₂ hEqb) _ hTe _ hTs ts hSe'' hSX' hHx _ _ hΘ₁ hΘr₁ hW hR₁
      rfl (hagree ⟨i, j, T', con, hcase⟩ fs hfs wv ts) rfl rfl
      (by rw [InstanceArgs.varying_withVarying]) H₁ hH₁ _ _ hs H''
      ((List.prefix_append _ _).trans hH'')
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
    (hleafs : ∀ j, (leaf j).IsLeaf)
    {mark : Name → Option RunNestLeaf} {Pb : Name → Term 0 [] → Term 0 [] → Prop} {n : Nat} :
    {Γ : Scope} → {nms : List Name} → {ds : Destructors 0 Γ nms} →
      {ν' : Nesting RunNestLeaf Γ} → {θ : Subst 0 [] Γ} → {D : Name} → {S : RunObsRel} →
      RunNestDesRel sig ι P n (fun m _ => levelRel sig ι m) D mark @ν' ds @θ S →
      (∀ i, ds.nestInAt mark @ν' i = ds.nestInAt (fun _ => none) @ν' i) →
      ∀ {ν : Nesting Name Γ}, Nesting.Rel (fun D Y => Y = Q D) @ν @ν' → ∀ {θ₂ : Subst 0 [] Γ},
      NestDesPos sig ι Pos .map Pb (fun _ => none) (fun _ => none) @ν @ν ds @θ @θ₂ →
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
  | _, _, _, _, _, _, _, .nil, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _, _, _, _, θ, _, _,
      .cons (d := d) (ps := ps') (p := p) (q := q) (ς := ς) (Θ := Θ) (B := B) (ψ := ψ)
        (ds := ds) hi hν' hΘ hRΘ F R hF hR G hG hresp _, hm, ν, hν, θ₂, hP, hq, H, a, o, f, hH,
        hv, hr =>
      by
    have ihm := levelRel_isPer_lt (ι := ι) hd n
    have hT := TelRel.eqSubst_iff_plain hd hΘ
    have hSp := TelRel.isPer hd ihm (fun _ => .plain) hΘ
    have hνB := Term.nest_rel_of_nest_eq (Nesting.liftN_rel₃ ps'.length hν) B (hm 0)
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
    have hPtail : NestDesPos sig ι Pos .map Pb (fun _ => none) (fun _ => none)
        (Nesting.lift (e := .secondOrder ps' ψ) @ν)
        (Nesting.lift (e := .secondOrder ps' ψ) @ν) ds
        (Subst.snoc (e := .secondOrder ps' ψ) θ (f d ps'))
        (Subst.snoc (e := .secondOrder ps' ψ) θ₂ (f d ps')) := by
      cases hP with
      | nested _ _ hG' => exact hG' _ _
      | recursive hy₁ => exact nomatch hy₁
      | cons _ _ hG' =>
        refine hG' _ _ fun τ₁ τ₂ hτ => ?_
        obtain ⟨ts, rfl⟩ := Subst.exists_args ps' @τ₁
        obtain ⟨us, rfl⟩ := Subst.exists_args ps' @τ₂
        exact hvd.1 ts us hτ
    refine ⟨hAo, fun hp H' hH' ts bs hts ϖ' => ?_, (hresp _ _ hAfo H o a).2
      (RunNestDesRel.resumed (Pb := Pb) hd hpropd hleaf hleafs (hG _ hAf) (fun i => hm (i + 1))
        (Nesting.lift_rel₃ hν) hPtail
        (fun d' p' q' ς' ps'' Ξ' Θ' B' ψ' hpos => hq d' p' q' ς' ps'' Ξ' Θ' B' ψ' (.there hpos)) hH
        (fun d' p' q' ς' ps'' Ξ' Θ' B' ψ' hpos => hv d' p' q' ς' ps'' Ξ' Θ' B' ψ' (.there hpos))
        (fun d' p' q' ς' ps'' Ξ' Θ' B' ψ' hpos => hr d' p' q' ς' ps'' Ξ' Θ' B' ψ' (.there hpos)))⟩
    have htt := RunTelRel.fieldsRel hd ihm hRΘ (fun _ => rfl) _ _ hΘ (fun _ => rfl) H'
      ts.terms bs hts
    have hτ := (hT ts ts).1 htt
    have hgr : ∀ l (p' : Parameter), ps'[l]? = some p' →
        Parameter.grades ps' l ∉ Mode.oneOne.erased → p'.usage ∉ Mode.oneOne.erased :=
      fun _ _ hl h => Parameter.grades_of_getElem? hl ▸ h
    obtain ⟨ϰd, A', x, y, w₁, H₂, tr, hA', hag, hrs, hx, hH₂, hxr, hy, hev⟩ :=
      hr d p q ς ps' _ Θ B ψ .here _ hp hi H' hH' ts bs hτ
        (RunsAsArgs.of_runTelRel_plain hRΘ _ hgr ts hτ bs hts) ϖ'
    rw [hν'] at hνB
    obtain ⟨v, H₃, hres, -, hR'⟩ := RunNestRel.resumed hd hpropd hleaf hleafs (hR ts htt)
      (fun ⟨_, h⟩ => nomatch h) hνB (A₂ := B.subst (Subst.append θ ts.toSubst))
      (by rw [show B.nest (fun _ => none) (Nesting.liftN ps'.length ν) = .plain from hplain]
          exact .plain) hA' hag hrs hx (hH.trans (hH'.trans hH₂)) hxr
      (⟨some .one, fun _ => none⟩ : ResultOwnership Multiplicity 0) (Multiplicity.le_refl' _)
    exact ⟨v, H₃, tr, hev v H₃ hres, hR' _ (List.prefix_refl _) _ hy⟩
  | _, _, _, _, θ, _, _,
      .nested (d := d) (ps := ps') (p := p) (q := q) (ς := ς) (Θ := Θ) (B := B) (ψ := ψ)
        (ds := ds) hi hν' hΘ hRΘ R hR G hG hκB, hm, ν, hν, θ₂, hP, hq, H, a, o, f, hH, hv,
        hr =>
      by
    have ihm := levelRel_isPer_lt (ι := ι) hd n
    have hT := TelRel.eqSubst_iff_plain hd hΘ
    have hνB := Term.nest_rel_of_nest_eq (Nesting.liftN_rel₃ ps'.length hν) B (hm 0)
    have hnp : B.nest (fun _ => none) (Nesting.liftN ps'.length ν) ≠ .plain :=
      fun h => hν' (hνB.eq_plain.1.2 h)
    have hPtail : NestDesPos sig ι Pos .map Pb (fun _ => none) (fun _ => none)
        (Nesting.lift (e := .secondOrder ps' ψ) @ν)
        (Nesting.lift (e := .secondOrder ps' ψ) @ν) ds
        (Subst.snoc (e := .secondOrder ps' ψ) θ (f d ps'))
        (Subst.snoc (e := .secondOrder ps' ψ) θ₂ (f d ps')) := by
      cases hP with
      | cons hν₁ _ _ => exact absurd hν₁ hnp
      | nested _ _ hG' => exact hG' _ _
      | recursive hy₁ => exact nomatch hy₁
    refine ⟨fun hp H' hH' ts bs hts ϖ' => ?_,
      RunNestDesRel.resumed (Pb := Pb) hd hpropd hleaf hleafs (hG (f d ps'))
      (fun i => hm (i + 1)) (Nesting.lift_rel₃ hν) hPtail
      (fun d' p' q' ς' ps'' Ξ' Θ' B' ψ' hpos => hq d' p' q' ς' ps'' Ξ' Θ' B' ψ' (.there hpos)) hH
      (fun d' p' q' ς' ps'' Ξ' Θ' B' ψ' hpos => hv d' p' q' ς' ps'' Ξ' Θ' B' ψ' (.there hpos))
      (fun d' p' q' ς' ps'' Ξ' Θ' B' ψ' hpos => hr d' p' q' ς' ps'' Ξ' Θ' B' ψ' (.there hpos))⟩
    have htt := RunTelRel.fieldsRel hd ihm hRΘ (fun _ => rfl) _ _ hΘ (fun _ => rfl) H'
      ts.terms bs hts
    have hτ := (hT ts ts).1 htt
    have hgr : ∀ l (p' : Parameter), ps'[l]? = some p' →
        Parameter.grades ps' l ∉ Mode.oneOne.erased → p'.usage ∉ Mode.oneOne.erased :=
      fun _ _ hl h => Parameter.grades_of_getElem? hl ▸ h
    have hPos : NestPos sig ι Pos .map (B.nest (fun _ => none) (Nesting.liftN ps'.length ν))
        (B.nest (fun _ => none) (Nesting.liftN ps'.length ν))
        (B.subst (Subst.append θ ts.toSubst)) (B.subst (Subst.append θ₂ ts.toSubst)) := by
      cases hP with
      | cons hν₁ _ _ => exact absurd hν₁ hnp
      | nested _ hB _ => exact hB _ _ hτ
      | recursive hy₁ => exact nomatch hy₁
    obtain ⟨ϰd, A', x, y, w₁, H₂, tr, hA', hag, hrs, hx, hH₂, hxr, hy, hev⟩ :=
      hr d p q ς ps' _ Θ B ψ .here _ hp hi H' hH' ts bs hτ
        (RunsAsArgs.of_runTelRel_plain hRΘ _ hgr ts hτ bs hts) ϖ'
    -- The result type is of the sort of the destructor, a sort of types since its grade is used.
    have hBty : (B.subst (Subst.append θ ts.toSubst)).ComputesToType sig ι := fun v hv => by
      obtain ⟨k, hk⟩ := hκB ts htt
      have e : _ = Quality.type := hq d p q ς ps' _ Θ B ψ .here hp
      refine ⟨k, Computesι.det hd hk.computes hv ▸ ?_⟩
      exact e ▸ hk
    obtain ⟨v, H₃, hres, -, hR'⟩ := RunNestRel.resumed hd hpropd hleaf hleafs (hR ts htt)
      (fun _ => hBty) hνB hPos hA'
      hag hrs hx (hH.trans (hH'.trans hH₂)) hxr
      (⟨some .one, fun _ => none⟩ : ResultOwnership Multiplicity 0) (Multiplicity.le_refl' _)
    exact ⟨v, H₃, tr, hev v H₃ hres, hR' _ (List.prefix_refl _) _ hy⟩
termination_by structural _ _ _ _ _ _ _ h => h

/-- The terms `w̄` that rebuild a constructor of a data type from the terms `t̄` of its fields `Θ`,
at the levels `L`, are related to the addresses of the values that the resumption `ϰ̄` of the fields
evaluates, in each heap that extends the one of the evaluation, by the relation of run time `R` of
the fields at the substitution `σ` of their scope, whose variables have the nestings `Λ`, whose
positions hold the relation `Q`, and whose recursive fields hold `Lt`.
The terms of the fields are equal, and related at run time to the addresses of the source, at the
substitution `σ'` that gives the types of the positions of `σ`, where the recursive fields hold `Xe`
and `Xs`, and `hrec` relates the recursive results of the recursive fields. -/
theorem RunTelRel.resumed (hd : sig.Distinct)
    (hpropd : ∀ {E : Name} {decl' : TypeDeclaration}
      {T'' : CodataType decl'.sorts decl'.grades decl'.levels decl'.scope},
      sig.HasCodataType E decl' T'' → ∀ {I : Instance decl'.sorts decl'.grades},
      decl'.constraint I → ∀ {d : Name} {p q ς : Grade} {ps₁ : List Parameter} {Ξ : Scope}
      {Θ : Telescope decl'.levels Ξ ps₁} {B : Term decl'.levels (Ξ.extend ps₁.length)}
      {ψ : ResultOwnership Grade ps₁.length} (hpos : (T''.body I).Pos d p q ς Ξ Θ B ψ),
      hpos.sort.quality = .prop → p.mode ≠ .oneOne)
    {Pos : IndexRel (Term 0 [])} {Q : Name → RunNestLeaf} {H₀ : Heap}
    (hleaf : RunResumedLeaf sig ι P names r qs ls ps κ Ss gs m E₀ Ps leaf H₀ Pos Q)
    (hleafs : ∀ j, (leaf j).IsLeaf)
    {n : Nat} :
    {pps : List Parameter} → {Θt : Telescope 0 [] pps} → {rs : Nat → Nest RunNestLeaf} →
      {Rt : RunFieldsRel} → RunTelRel sig ι P n (fun m _ => levelRel sig ι m) rs Θt Rt →
      ∀ ⦃ns ne : Nat⦄ ⦃dnames : List Name⦄ ⦃Lt Xs : Name → RunNestLeaf⦄ ⦃Xe : Name → NestLeaf⦄
        ⦃Pr : Name → Term 0 [] → Term 0 [] → Prop⦄ ⦃nv : Nat⦄ ⦃μ : Nest Name⦄
        ⦃v₁ : Lifting.Variables⦄ ⦃ρ₁ : Lifting 0 [] []⦄
        ⦃φ₁ : Name → Term 0
          ((Scope.extend [] (List.replicate nv (⟨.zero, .zero⟩ : Parameter)).length).extend 1)⦄
        ⦃k' : Nat⦄ (L : Fin k' → Level 0) ⦃marks : Name → Nat → Prop⦄ ⦃ks : ResumptionCtors⦄,
      (∀ {Ψ : Scope} (Λ : Nesting Name Ψ) (σ σ' θ₂ : Subst 0 [] Ψ),
        Subst.PositionsOf names κ r Grade.one Ss Λ σ σ' →
        ∀ (B : Term k' Ψ) (D : Name), B.blockNest dnames = .direct D →
        B.nest (fun _ => none) @Λ = μ →
        (∀ (e : Scope.Entry) (x : Var Ψ e), Λ x ≠ .plain → Term.Positive marks x B) →
        ∀ (t : Term 0 []) (H : Heap) (a : Nat), H₀.Extends H →
        Xs D ((B.substLevels L).subst σ') H t a → Xe D ((B.substLevels L).subst σ') t t →
        Pr D ((B.substLevels L).subst σ) ((B.substLevels L).subst θ₂) →
        ∀ {Ξ₁ : Scope} {qs₁ : List Quality} {ls₁ : List (Level 0)} {ps₁ : List Grade}
          (a₁ : InstanceArgs 0 [] (Ξ₁.extend nv)),
          Term.LevelEquiv ((B.substLevels L).subst σ') (.inst D qs₁ ls₁ ps₁ a₁) →
        ∀ H₁, H.Extends H₁ → ∀ a' H', EvalResume H₁ m E₀ Ps (.data ks (dnames.idxOf D))
          (⟨some .one, fun _ => none⟩ : ResultOwnership Multiplicity 0) a a' H' →
        ∀ H'', H'.Extends H'' →
          Lt D ((B.substLevels L).subst σ) H'' ((φ₁ D).motiveAt (a₁.varying nv) t) a') →
      ∀ (Ψ : Scope) (Θ : Telescope k' Ψ pps) (Λ : Nesting Name Ψ) (Λl : Nesting RunNestLeaf Ψ)
        (σ σ' θ₂ : Subst 0 [] Ψ), Θt = (Θ.substLevels L).subst σ →
      (∀ i, rs i = ((Θ.nestIn (Nest.marks dnames Lt) @Λl)[i]?).getD .plain) →
      Nesting.Rel (fun D Y => Y = Q D) @Λ @Λl →
      Subst.PositionsOf names κ r Grade.one Ss Λ σ σ' →
      (∀ (e : Scope.Entry) (x : Var Ψ e), Λ x ≠ .plain → Telescope.Positive marks x Θ) →
      NestTelPos sig ι Pos .map Pr (Nest.marks dnames id) (Nest.marks dnames id) @Λ @Λ
        (Θ.substLevels L) @σ @θ₂ →
      ∀ (Se : FieldsRel), TelRel sig ι ne (fun m _ => levelRel sig ι m) .type
        (fun i => (((Θ.nest dnames)[i]?).getD .plain).map Xe) ((Θ.substLevels L).subst σ') Se →
      ∀ (Rs : RunFieldsRel), RunTelRel sig ι P ns (fun m _ => levelRel sig ι m)
        (fun i => (((Θ.nest dnames)[i]?).getD .plain).map Xs) ((Θ.substLevels L).subst σ') Rs →
      ∀ (ts : Args 0 [] pps) {H : Heap} {as : List Nat}, Se ts.terms ts.terms →
      Rs H ts.terms as → H₀.Extends H →
      ∀ (Θ₁ Θr₁ : Telescope 0 [] pps) {ys ws : Terms 0 []} {pr : List Parameter}
        {rs₁ : Args 0 [] pr},
      Telescope.LevelEquiv ((Θ.substLevels L).subst σ) Θ₁ →
      Telescope.LevelEquiv ((Θ.substLevels L).subst σ') Θr₁ →
      Terms.Resumed (sig.interpret ι) names r qs ls ps κ nv μ Ss gs (Θ.nest dnames)
        (Θ.nestIn (fun _ => none) @Λ) (Θ₁.typesAt ts) ts.terms ys ws →
      Terms.ResultTerms (sig.interpret ι) v₁ ρ₁ φ₁ (Θ.nest dnames) pps (Θr₁.typesAt ts)
        ts.terms rs₁ → ys = rs₁.terms →
      ∀ {fs : ResumedNestFields} {nb νb : List (Nest Name)} {As : Terms 0 []},
      ResumedNestFields.Agrees sig names dnames fs pps nb νb As → nb = Θ.nest dnames →
      νb = Θ.nestIn (fun _ => none) @Λ → As = Θ₁.typesAt ts →
      ∀ H₁, H.Extends H₁ → ∀ as' H', EvalResumeFields H₁ m E₀ Ps ks (fs.erase leaf) as as' H' →
      ∀ H'', H'.Extends H'' → Rt H'' ws as'
  | _, _, _, _, .nil =>
    fun ⦃_ _ _ _ _ _ _ _ _ _ _ _ _⦄ _ ⦃_ _⦄ _ _ Θ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ts {_ _} _ _ _ Θ₁ _
      {_ _ _ _} _ _ hW _ _ {_ _ _ _} hag _ _ _ _ _ _ _ hev _ _ => by
    cases Θ
    cases ts
    cases Θ₁
    cases hW
    cases hag
    cases hev
    trivial
  | _, _, _, _, .cons hA hF hR G hG hrs =>
    have ihG := fun a h => RunTelRel.resumed hd hpropd hleaf hleafs (hG a h)
    fun ⦃ns ne dnames Lt Xs Xe Pr nv μ v₁ ρ₁ φ₁ k'⦄ L ⦃marks ks⦄ hrec Ψ Θ Λ Λl σ σ' θ₂ hΘt hrsΘ
      hΛ hσ hpos hP Se hSe Rs hRs ts {H as} hts has hH Θ₁ Θr₁ {ys ws pr rs₁} hΘ₁ hΘr₁ hW hr₁ hy₁
      {fs nb νb As} hag hnb hνb hAs H₁ hH₁ as' H' hev H'' hH'' => by
    cases Θ with
    | cons q p B Θr => ?_
    simp only [Telescope.substLevels, Telescope.subst] at hΘt hP hΘ₁ hΘr₁
    simp only [Telescope.substLevels, Telescope.subst, Telescope.nest] at hSe hRs
    simp only [Telescope.nest, Telescope.nestIn] at hW hr₁ hnb hνb
    cases hΘt
    cases ts with
    | cons t ts => ?_
    cases hΘ₁ with
    | cons _ _ hA₁ hΘ₁ => ?_
    cases hΘr₁ with
    | cons _ _ hAr₁ hΘr₁ => ?_
    simp only [Telescope.typesAt, Args.terms] at hW hr₁ hts has hAs
    subst hnb hνb hAs
    have hrs0 : B.nest (Nest.marks dnames Lt) @Λl = .plain := (hrsΘ 0).symm.trans hrs
    have hposB : ∀ (e : Scope.Entry) (x : Var Ψ e), Λ x ≠ .plain → Term.Positive marks x B :=
      fun e x hx => (hpos e x hx).cons_inv.1
    generalize hnb : B.blockNest dnames = nb at hW hr₁ hSe hRs hag
    generalize hnu : B.nest (fun _ => none) @Λ = nu at hW hag
    cases hW with
    | recursive _ _ =>
      rw [(Term.nest_marks_of_blockNest_direct dnames Lt Λl hnb).1] at hrs0
      exact nomatch hrs0
    | positioned hν _ _ =>
      rw [Term.nest_marks_of_blockNest dnames Lt (fun _ _ => rfl) Λl B hnb] at hrs0
      exact (hν (hnu ▸ (Term.nest_rel₃ hΛ B).eq_plain.1.1 hrs0)).elim
    | plain hW => ?_
    cases hr₁ with
    | plain hr₁ => ?_
    cases hag with
    | field ha hag => ?_
    cases ha
    cases hSe with
    | nested hrs' => exact (hrs' rfl).elim
    | cons hA' hF' G' hG' _ _ => ?_
    cases hRs with
    | nested hrs' => exact (hrs' rfl).elim
    | cons hA'' hF'' hR'' G'' hG'' _ => ?_
    obtain ⟨ht, hts⟩ := hts
    cases as with
    | nil => simp [RunFieldsRel.cons] at has
    | cons a as => ?_
    obtain ⟨⟨hFt', hRt⟩, has⟩ := has
    cases hev with
    | cons hev₁ hevs => ?_
    have e : ∀ g : Grade,
        (if g.run = .zero then Resumption.none else ResumedNest.erase leaf .plain).unfold
          (.data ks) = .none := fun _ => by
      split <;> rfl
    rw [e] at hev₁
    obtain ⟨rfl, rfl⟩ := EvalResume.det hev₁ .none
    have heq : (B.substLevels L).subst σ' = (B.substLevels L).subst σ :=
      Term.subst_positionsOf_plain (names := names) (κ := κ) (r := r) L hσ hposB hnu
    rw [heq] at hA' hA''
    cases Computesι.det hd hA hA'
    cases Computesι.det hd hA hA''
    have hFF := FieldRel.unique hd (levelRel_isPer_lt hd (max n ne))
      (hF.levelLe (Nat.le_max_left n ne)) _ _ (hF'.levelLe (Nat.le_max_right n ne))
    have hFt := (hFF t t).2 ht
    have hFp := FieldRel.isPer hd (levelRel_isPer_lt hd n) hF
    have hF'p := FieldRel.isPer hd (levelRel_isPer_lt hd ne) hF'
    have hval := hF.validEqTerm hd hA hFt
    have hP' := (NestTelPos.inv_unmarked ((Term.nest_substLevels _ L B).trans hnb) hP).2 t t
      fun _ => hval
    have hS' := hG' t (hF'p.left ht)
    rw [Telescope.subst_lift_single_snoc] at hS'
    have hR' := hG'' t hFt'
    rw [Telescope.subst_lift_single_snoc] at hR'
    have hposr : ∀ (e : Scope.Entry) (x : Var (.var :: Ψ) e),
        Nesting.lift (e := .var) @Λ x ≠ .plain → Telescope.Positive marks x Θr := fun e x hx => by
      cases x with
      | zero => exact absurd rfl hx
      | succ y => exact (hpos e y hx).cons_inv.2
    refine ⟨⟨hFt, fun hp => hR.of_runsAs hd hA
      ((hR''.runsAs hA (hRt hp)).mono hd (hH₁.trans (hevs.extends.trans hH'')))⟩, ?_⟩
    exact ihG t (hFp.left hFt) L hrec _ Θr (Nesting.lift (e := .var) @Λ)
      (Nesting.lift (e := .var) @Λl) (Subst.snoc (e := .var) σ t) (Subst.snoc (e := .var) σ' t)
      (Subst.snoc (e := .var) θ₂ t) (Telescope.subst_lift_single_snoc σ t _)
      (fun i => by rw [hrsΘ (i + 1)]; rfl) (Nesting.lift_rel₃ hΛ) (hσ.snoc (e₀ := .var) t) hposr
      hP' _ hS' _ hR' ts hts has hH _ _ (hΘ₁.rest_snoc t) (hΘr₁.rest_snoc t) hW hr₁ hy₁ hag rfl
      rfl rfl _ hH₁ _ _ hevs H'' hH''
  | _, _, rs, _, .nested hrs hR G hG hκ =>
    have ihR := RunNestRel.resumed hd hpropd hleaf hleafs hR
    have ihG := fun a => RunTelRel.resumed hd hpropd hleaf hleafs (hG a)
    fun ⦃ns ne dnames Lt Xs Xe Pr nv μ v₁ ρ₁ φ₁ k'⦄ L ⦃marks ks⦄ hrec Ψ Θ Λ Λl σ σ' θ₂ hΘt hrsΘ
      hΛ hσ hpos hP Se hSe Rs hRs ts {H as} hts has hH Θ₁ Θr₁ {ys ws pr rs₁} hΘ₁ hΘr₁ hW hr₁ hy₁
      {fs nb νb As} hag hnb hνb hAs H₁ hH₁ as' H' hev H'' hH'' => by
    cases Θ with
    | cons q p B Θr => ?_
    simp only [Telescope.substLevels, Telescope.subst] at hΘt hP hΘ₁ hΘr₁
    simp only [Telescope.substLevels, Telescope.subst, Telescope.nest] at hSe hRs
    simp only [Telescope.nest, Telescope.nestIn] at hW hr₁ hnb hνb
    cases hΘt
    cases ts with
    | cons t ts => ?_
    cases hΘ₁ with
    | cons _ _ hA₁ hΘ₁ => ?_
    cases hΘr₁ with
    | cons _ _ hAr₁ hΘr₁ => ?_
    simp only [Telescope.typesAt, Args.terms] at hW hr₁ hts has hAs
    subst hnb hνb hAs
    have hrs0 : rs 0 = B.nest (Nest.marks dnames Lt) @Λl := hrsΘ 0
    have hposB : ∀ (e : Scope.Entry) (x : Var Ψ e), Λ x ≠ .plain → Term.Positive marks x B :=
      fun e x hx => (hpos e x hx).cons_inv.1
    have hrest : ∀ i, rs (i + 1) =
        ((Θr.nestIn (Nest.marks dnames Lt) (Nesting.lift (e := .var) @Λl))[i]?).getD .plain :=
      fun i => by rw [hrsΘ (i + 1)]; rfl
    have hposr : ∀ (e : Scope.Entry) (x : Var (.var :: Ψ) e),
        Nesting.lift (e := .var) @Λ x ≠ .plain → Telescope.Positive marks x Θr := fun e x hx => by
      cases x with
      | zero => exact absurd rfl hx
      | succ y => exact (hpos e y hx).cons_inv.2
    have hb' := fun {nb : Nest Name} (h : B.blockNest dnames = nb) =>
      (Term.nest_substLevels (Nest.marks dnames id) L B).trans h
    have hz : ∀ g : Grade, g ∉ Mode.oneOne.erased → g.run ≠ .zero := by decide
    generalize hnb : B.blockNest dnames = nb at hW hr₁ hSe hRs hag
    generalize hnu : B.nest (fun _ => none) @Λ = nu at hW hag
    cases hW with
    | plain _ =>
      rw [hrs0, Term.nest_marks_of_blockNest dnames Lt (fun _ _ => rfl) Λl B hnb] at hrs
      exact (hrs ((Term.nest_rel₃ hΛ B).eq_plain.1.2 hnu)).elim
    | positioned hν hw hW =>
      cases hr₁ with
      | plain hr₁ => ?_
      cases hag with
      | field ha hag => ?_
      cases hSe with
      | nested hrs' => exact (hrs' rfl).elim
      | cons hA' hF' G' hG' _ _ => ?_
      cases hRs with
      | nested hrs' => exact (hrs' rfl).elim
      | cons hA'' hF'' hR'' G'' hG'' _ => ?_
      obtain ⟨ht, hts⟩ := hts
      cases as with
      | nil => simp [RunFieldsRel.cons] at has
      | cons a as => ?_
      obtain ⟨⟨hFt', hRt⟩, has⟩ := has
      cases hev with
      | cons hev₁ hevs => ?_
      have hF'p := FieldRel.isPer hd (levelRel_isPer_lt hd ne) hF'
      have hval := hF'.validEqTerm hd hA' ht
      have hBs := Term.subst_positionsOf (names := names) (κ := κ) (r := r) L B hσ hposB
      rw [hBs, hnu] at hval
      have hPP := NestTelPos.inv_unmarked (hb' hnb) hP
      simp only [Term.nest_substLevels, hnu] at hPP
      have hνrel : Nest.Rel (fun D Y => Y = Q D) nu (rs 0) := by
        rw [hrs0, Term.nest_marks_of_blockNest dnames Lt (fun _ _ => rfl) Λl B hnb, ← hnu]
        exact Term.nest_rel₃ hΛ B
      have hS' := hG' t (hF'p.left ht)
      rw [Telescope.subst_lift_single_snoc] at hS'
      have hR' := hG'' t hFt'
      rw [Telescope.subst_lift_single_snoc] at hR'
      refine ⟨fun hp => ?_, ihG t L hrec _ Θr (Nesting.lift (e := .var) @Λ)
        (Nesting.lift (e := .var) @Λl) (Subst.snoc (e := .var) σ t)
        (Subst.snoc (e := .var) σ' t) (Subst.snoc (e := .var) θ₂ t)
        (Telescope.subst_lift_single_snoc σ t _) hrest (Nesting.lift_rel₃ hΛ)
        (hσ.snoc (e₀ := .var) t) hposr (hPP.2 t t fun h => absurd h hν) _ hS' _ hR' ts hts has hH
        _ _ (hΘ₁.rest_snoc t) (hΘr₁.rest_snoc t) hW hr₁ hy₁ hag rfl rfl rfl _
        (hH₁.trans hev₁.extends) _ _ hevs H'' hH''⟩
      rw [ite_eq_right_of_eq_false _ _ (eq_false (hz _ hp)),
        ResumedNest.unfold_erase hleafs (.data ks) (fun j hj => by subst hj; cases ha)] at hev₁
      have hrun := (hR''.runsAs hA'' (hRt hp)).mono hd hH₁
      rw [hBs, hnu] at hrun
      obtain ⟨v, H₃, hres, -, hQ⟩ := ihR (fun hi => hκ hi hp) hνrel (hPP.1 hν) hA₁ ha hw hval
        (hH.trans hH₁) hrun (⟨some .one, fun _ => none⟩ : ResultOwnership Multiplicity 0)
        (Multiplicity.le_refl' _)
      obtain ⟨rfl, rfl⟩ := EvalResume.det hres hev₁
      exact hQ H'' (hevs.extends.trans hH'') _ fun _ => .rfl
    | recursive _ hW =>
      cases hr₁ with
      | recursive hr₁ => ?_
      simp only [Args.terms] at hy₁
      rw [Terms.cons.injEq] at hy₁
      obtain ⟨rfl, hy₁⟩ := hy₁
      cases hag with
      | recursive hag => ?_
      cases hSe with
      | cons _ _ _ _ _ hrs' => exact nomatch hrs'
      | nested _ hF' G' hG' => ?_
      have hF'' : NestRel sig ι ne (fun m _ => levelRel sig ι m) .type (.direct (Xe _))
          ((B.substLevels L).subst σ') _ := hF'
      cases hF'' with
      | direct => ?_
      cases hRs with
      | cons _ _ _ _ _ hrs' => exact nomatch hrs'
      | nested _ hR' G'' hG'' _ => ?_
      have hR'' : RunNestRel sig ι P ns (fun m _ => levelRel sig ι m) (.direct (Xs _))
          ((B.substLevels L).subst σ') _ := hR'
      cases hR'' with
      | direct => ?_
      obtain ⟨ht, hts⟩ := hts
      cases as with
      | nil => simp [RunFieldsRel.cons] at has
      | cons a as => ?_
      obtain ⟨hXt, has⟩ := has
      cases hev with
      | cons hev₁ hevs => ?_
      rw [hrs0, (Term.nest_marks_of_blockNest_direct dnames Lt Λl hnb).1] at hR
      cases hR with
      | direct => ?_
      have hPP := NestTelPos.inv_marked (hb' hnb) hP
      have hS' := hG' t
      rw [Telescope.subst_lift_single_snoc] at hS'
      have hR''' := hG'' t
      rw [Telescope.subst_lift_single_snoc] at hR'''
      refine ⟨fun hp => ?_, ihG t L hrec _ Θr (Nesting.lift (e := .var) @Λ)
        (Nesting.lift (e := .var) @Λl) (Subst.snoc (e := .var) σ t)
        (Subst.snoc (e := .var) σ' t) (Subst.snoc (e := .var) θ₂ t)
        (Telescope.subst_lift_single_snoc σ t _) hrest (Nesting.lift_rel₃ hΛ)
        (hσ.snoc (e₀ := .var) t) hposr (hPP.2 t t) _ hS' _ hR''' ts hts has hH
        _ _ (hΘ₁.rest_snoc t) (hΘr₁.rest_snoc t) hW hr₁ hy₁ hag rfl rfl rfl _
        (hH₁.trans hev₁.extends) _ _ hevs H'' hH''⟩
      rw [ite_eq_right_of_eq_false _ _ (eq_false (hz _ hp))] at hev₁
      exact hrec Λ σ σ' θ₂ hσ B _ hnb hnu hposB t H a hH (hXt hp) ht hPP.1 _ hAr₁ _ hH₁ _ _ hev₁
        H'' (hevs.extends.trans hH'')
termination_by structural _ _ _ _ h => h

end

end Resumed

end Sic.Core
