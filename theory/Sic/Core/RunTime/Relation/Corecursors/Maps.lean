module

public import Sic.Core.RunTime.Relation.DeclaredTypes
public import Sic.Core.Soundness.Corecursors
import Sic.Core.Meaning.Uniqueness
import Sic.Core.RunTime.Relation.Computation
import Sic.Core.Syntax.Signature

/-!
# Run Time of the Maps

This module states the relation of run time of the value that the erasure of a corecursor allocates
for a result whose type is an instance of a codata type that has a map: the value wraps the address
of the term of the branch, and resumes the positions of each observation of the term.

The term of the branch is an instance of a codata type none of whose destructors is recursive or
nested, whose relation of run time gives its observations at the observations of the term itself,
which the types of the resumptions read, since the relation of the destructors after a destructor
is the same at equal abstractions.

ADE have no codata types.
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
none of whose destructors is recursive or nested, at the observations of the term at any annotation:
the relation of run time of the instance gives the observation of the value of the term by a
destructor whose grade is used at run time and whose result is in a universe, without the validity
of the arguments of the instance. -/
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
    (ls' : List (Level 0)) (as' : InstanceArgs 0 [] Δ) {H' : Heap} (hH' : H.Extends H')
    (ts : Args 0 [] ps') (bs : List Nat)
    (hts : EqSubst sig ι (Context.empty.append
      (Θ.subst (hpos.obsSubst (t.observation D qs ls' ps as') as.toSubst))) ts.toSubst ts.toSubst)
    (hbs : RunsAsArgs sig ι P H' (Parameter.grades ps') ts bs
      (Θ.subst (hpos.obsSubst (t.observation D qs ls' ps as') as.toSubst))) (ϖ : Multiplicity) :
    ∃ i w H'' tr, sig.destructorCase D d = some i ∧
      EvalObs P ϖ H' a i (ψ.map Grade.run) ς.run (ps'.map (·.usage.run))
        (ps'.map (·.requirement.run)) bs w H'' tr ∧
      RunsAs sig ι P H'' ((t.observation D qs ls' ps as' d ps').subst ts.toSubst) w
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
      refine ⟨i, w, H'', tr, hi, hev, (RunsAs.congr_computes fun w' => ?_).2 hw⟩
      rcases hf with hf | hf
      · exact nomatch hf
      · exact hf hpos hsd _ w'

end Sic.Core
