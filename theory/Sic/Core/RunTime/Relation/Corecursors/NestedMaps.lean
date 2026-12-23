module

public import Sic.Core.RunTime.Relation.Corecursors.NestedMaps.Evaluation
import Sic.Core.Erasure.Unfolding
import Sic.Core.Meaning.Levels
import Sic.Core.Meaning.Uniqueness.Per
import Sic.Core.Resumption.Shift
import Sic.Core.RunTime.Monotonicity
import Sic.Core.RunTime.Relation.Computation
import Sic.Core.RunTime.Relation.Corecursors.NestedMaps.Agreement
import Sic.Core.RunTime.Relation.DeclaredTypes
import Sic.Core.RunTime.Relation.Recursors.Nested
import Sic.Core.Soundness.Closed
import Sic.Core.Soundness.Substitution
import Sic.Core.Substitution.Nesting

/-!
# Resumption of the Values at Any Nesting

This module proves that the resumption of a value at any nesting of its type, nested destructors
included, runs by the relation of this type, when the resumption of each position does.
The positions, the relation of each and what the resumption does at each are parameters, so that the
step below a map, whose positions are those of its arguments and the types of its block, is the same
statement.

ADE have no declared types, and no corecursor.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {sig : Signature} {ι : Interpretation} {P : Program}

section

variable (sig ι P) (names : List Name) (κ : Universe 0) (r : Grade) (Ss : States 0 [])
  {m : Nat} (E₀ : List Nat) (Ps : TargetCorecBranches m) (leaf : Nat → Resumption)

/-- The resumption of each position `b` runs: under the hypotheses of `EvaluatesPositions`, the term
that `a b` resumes runs as the value of the resumption by the relation `Q b`. -/
def RelatesPositions {β : Type} (q : β → Nest Name) (σ : β → Nest RunNestLeaf)
    (a : ResumeAction β) (E : β → Term 0 [] → Prop) (G : β → ResumedNest → Prop)
    (Q : β → RunNestLeaf) (H₀ : Heap) : Prop :=
  ∀ b ϰ A x y H c, G b ϰ → E b A → a b A x y → H₀.Extends H →
    RunNestAs sig ι P (σ b) (A.positionsIn names κ r Grade.one Ss (q b)) H x c →
    ∀ H₁ v H', H.Extends H₁ → EvalResume H₁ m E₀ Ps (ϰ.erase leaf) resumedOwnership c v H' →
      ∀ H'', H'.Extends H'' → Q b A H'' y v

/-- A destructor of a codata type of the signature whose sort is one of propositions is erased or
ghost. -/
def Signature.UsedDestructors (sig : Signature) : Prop :=
  ∀ {E : Name} {decl' : TypeDeclaration}
      {T'' : CodataType decl'.sorts decl'.grades decl'.levels decl'.scope},
      sig.HasCodataType E decl' T'' → ∀ {I : Instance decl'.sorts decl'.grades},
      decl'.constraint I → ∀ {d : Name} {p q ς : Grade} {ps₁ : List Parameter} {Ξ : Scope}
      {Θ : Telescope decl'.levels Ξ ps₁} {B : Term decl'.levels (Ξ.extend ps₁.length)}
      {ψ : ResultOwnership Grade ps₁.length} (hpos : (T''.body I).Pos d p q ς Ξ Θ B ψ),
      hpos.sort.quality = .prop → p.mode ≠ .oneOne

/-- The value at `v` observes the value at `c` and resumes the observation: each destructor `d` of
the type `D` that is not erased has a sort of types and a resumed nesting that agrees with the
nesting of its result, and an observation of `c` whose value is resumed at it is one of `v`. -/
def ResumedObservations {β : Type} (G : β → ResumedNest → Prop) (D : Name) (mk : Name → Option β)
    {Γ : Scope} (ν : Nesting β Γ) {ns : List Name} (ds : Destructors 0 Γ ns) (θ : Subst 0 [] Γ)
    (o : Observations) (H : Heap) (c v : Nat) : Prop :=
  ∀ (d : Name) (p q' ς : Grade) (ps : List Parameter) (Ξ : Scope) (Θ : Telescope 0 Ξ ps)
    (B : Term 0 (Ξ.extend ps.length)) (ψ : ResultOwnership Grade ps.length)
    (hpos : ds.Pos d p q' ς Ξ Θ B ψ), p ∉ Mode.oneOne.erased → ∀ i,
    sig.destructorCase D d = some i →
    hpos.sort.quality = .type ∧ ∃ ϰ : ResumedNest, ϰ.ClosedAt 0 ∧
      (∀ ts : Args 0 [] ps, ResumedNest.AgreesAt sig G ϰ
        (B.nest mk (Nesting.liftN ps.length (hpos.nesting @ν)))
        (B.subst (Subst.append (hpos.obsSubst o θ) ts.toSubst))) ∧
      ∀ H', H.Extends H' →
        ∀ ϖ {c₀ : Nat} (ψ₀ : ResultOwnership Multiplicity c₀) ς₀ πs ϱs bs w H₂ tr,
        EvalObs P ϖ H' c i ψ₀ ς₀ πs ϱs bs w H₂ tr → ∀ w' H₃,
        EvalResume H₂ m E₀ Ps (ϰ.erase leaf) resumedOwnership w w' H₃ →
        EvalObs P ϖ H' v i ψ₀ ς₀ πs ϱs bs w' H₃ tr

end

variable {names : List Name} {κ : Universe 0} {r : Grade} {Ss : States 0 []}
  {m : Nat} {E₀ : List Nat} {Ps : TargetCorecBranches m} {leaf : Nat → Resumption}

/-- A grade that the run time does not use is erased. -/
theorem erased_of_run {p : Grade} (h : p.run = .zero) : p ∈ Mode.oneOne.erased := by
  revert p
  decide

/-- An instance whose positions are placed computes to a type at the positions of the states, when
it is a type. -/
theorem Term.Placed.computesToType (hd : sig.Distinct) {β : Type} {q : β → Nest Name}
    {E : β → Term 0 [] → Prop} {νs : List (Nest β)} {A : Term 0 []}
    (h : Term.Placed sig ι q E (.inst νs) A) {k : Nat} (hA : A.IsTypeOfSort sig .type k) :
    (A.positionsIn names κ r Grade.one Ss ((Nest.inst νs).bind q)).ComputesToType sig ι := by
  have key : ∀ {decl : TypeDeclaration} {D : Name} {qs : List Quality} {ls : List (Level 0)}
      {ps : List Grade} {as : InstanceArgs 0 [] decl.scope}, .typeDeclaration decl ∈ sig →
      D ∈ decl.names → decl.AsMany qs ls ps → A = .inst D qs ls ps as →
      (A.positionsIn names κ r Grade.one Ss ((Nest.inst νs).bind q)).ComputesToType sig ι := by
    intro decl D qs ls ps as h₀ hD hI e
    subst e
    simp only [Nest.bind]
    rw [Term.positionsIn_ofArgs_inst]
    intro v hv
    cases Computesι.det hd (Whnf.inst ..).computes hv
    exact ⟨_, ((Term.IsTypeOfSort.inst h₀ hD hI rfl).unique hd hA).1 ▸
      Term.IsTypeOfSort.inst h₀ hD hI rfl⟩
  cases h with
  | codata h hI e => exact key h.1 (h.2.2 ▸ TypeDeclaration.codata_name_mem_names h.2.1) hI e
  | data h hI e => exact key h.1 (h.2.2 ▸ TypeDeclaration.name_mem_names h.2.1) hI e

set_option maxRecDepth 2000 in
mutual

/-- A resumed term runs as its resumed value, by the relation `R` of its type `A` at the nesting
`ν`, when the terms of the positions do: the term `t`, which runs as the value at `c` at the
positions of the states, is resumed to `w`, and the resumption of `c` evaluates to the value at `v`.
At an instance of a codata type, the resumed values are in a family consistent with its destructors;
at one of a data type, the values of the source are in a family closed under its constructors. -/
theorem RunNestRel.res (hd : sig.Distinct) (hu : sig.UsedDestructors)
    (hleaf : ∀ j, (leaf j).IsLeaf) {H₀ : Heap} {n : Nat} {τ : Nest RunNestLeaf} {A : Term 0 []}
    {R : RunRel} :
    RunNestRel sig ι P n (fun m _ => levelRel sig ι m) τ A R →
    ∀ {β : Type} {q : β → Nest Name} {σ : β → Nest RunNestLeaf} {a : ResumeAction β}
      {E : β → Term 0 [] → Prop} {G : β → ResumedNest → Prop} {Q : β → RunNestLeaf} {ν : Nest β}
      {ϰ : ResumedNest} {t w : Term 0 []},
      EvaluatesPositions sig ι P names κ r Ss E₀ Ps leaf q σ a E G H₀ →
      RelatesPositions sig ι P names κ r Ss E₀ Ps leaf q σ a E G Q H₀ → τ = ν.map Q →
      ResumedNest.AgreesAt sig G ϰ ν A → ϰ.ClosedAt 0 → Term.Placed sig ι q E ν A →
      Res sig ι True q a ν A t w → ∀ {H : Heap} {c : Nat}, H₀.Extends H →
      RunNestAs sig ι P (ν.bind σ) (A.positionsIn names κ r Grade.one Ss (ν.bind q)) H t c →
      ∀ H₁ v H', H.Extends H₁ → EvalResume H₁ m E₀ Ps (ϰ.erase leaf) resumedOwnership c v H' →
      ∀ H'', H'.Extends H'' → R H'' w v
  | .plain hA hR, β, q, σ, a, E, G, Q, ν, ϰ, t, w, _, _, hν, ha, _, _, hr, H, c, _, hs, H₁, v, H',
      hH₁, hev, H'', hH'' => by
    cases ν <;> cases hν
    cases ha
    cases hev with
    | done ho => exact nomatch ho
    | none =>
    simp only [Nest.bind, Term.positionsIn_plain] at hs
    rcases hr.plain_inv rfl with h | h
    · exact hR.true_of_isProp hd (h.isProp hd hA) _ _ _
    · exact hR.of_runsAs hd hA ((RunsAs.congr_computes h).2
        (((RunNestAs.plain_iff hd).1 hs).mono hd (hH₁.trans hH'')))
  | .direct (Y := Y), β, q, σ, a, E, G, Q, ν, ϰ, t, w, _, hT, hν, ha, _, hp, hr, H, c, hH, hs, H₁,
      v, H', hH₁, hev, H'', hH'' => by
    cases ν <;> cases hν
    cases ha with
    | direct ha =>
    cases hp with
    | direct hp =>
    cases hr with
    | direct hr => exact hT _ _ _ _ _ _ _ ha hp hr hH hs H₁ v H' hH₁ hev H'' hH''
  | .codataProp .., _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _ => trivial
  | .dataProp .., _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _ => trivial
  | .codata (decl := decl) (D := D) (T := T) (qs := qs) (ls := ls) (ps := ps) (as := as)
      h hI hA hadm hκ _ E hE hA₀ S hS _ hb hm _,
      β, q, σ, a, Ep, G, Q, ν, ϰ, t, w, hEv, hT, hν, ha, hcl, hp, hr, H, c, hH, hs, H₁, v, H',
      hH₁, hev, H'', hH'' => by
    subst hA
    cases ν with
    | plain | direct => cases hν
    | inst νs =>
    have hν' := Nest.inst.inj hν
    obtain ⟨ds, S₀, hD, rfl, hds⟩ := ha.codata_inv hd h hI
    cases hev with
    | done ho => exact nomatch ho
    | codata =>
    obtain ⟨Z, hZ, hl, hk, hv, st⟩ := hr.codata_inv hd h hI hκ
    simp only [Nest.bind] at hs
    rw [Term.positionsIn_ofArgs_inst] at hs
    obtain ⟨X₀, hX₀, hc⟩ := hs.codata_inv hd h hI hκ
    rw [← Term.positionsIn_ofArgs_inst names κ r Grade.one] at hX₀
    cases hp with
    | data h' _ hA' => exact (hd.inst_data_codata h' h hA'.symm).elim
    | codata h' _ hA' _ Zp hZp hlp hip _ stp =>
    obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.codataInst_unique h h' hA'
    let p : Term 0 [] → Term 0 [] := fun b =>
      b.positionsIn names κ r Grade.one Ss (Nest.ofArgs (Nest.bindList q νs))
    have hp : ∀ {A A' : Term 0 []}, Term.LevelEquiv A A' → Term.LevelEquiv (p A) (p A') :=
      Term.LevelEquiv.positionsIn names r Grade.one κ.quality (Level.equivalence.refl κ.level)
        (States.LevelEquiv.refl Ss) (Nest.ofArgs (Nest.bindList q νs))
    let maps : Nat → ResumedNest := .codata ds
    have hds' : ds.shift 1 = ds := (ResumedNest.codata.inj hcl).1
    have hm' : ∀ j c, (maps j).ClosedAt c := fun j =>
      ResumedNest.ClosedAt.mono (congrArg (ResumedNest.codata · j) hds')
    let Q₁ : RunBlockFamily := fun D₁ b z => ∃ x y c Hs, H₀.Extends Hs ∧ Hs.Extends z.1 ∧
      RunRel.computed sig ι (fun H v a => X₀ D₁ (p b) (H, v, a)) Hs x c ∧ Z D₁ b x y ∧ Zp D₁ b ∧
      Computesι sig ι y z.2.1 ∧
      z.1[z.2.2]? = some (.resumed m E₀ Ps (ds.erase leaf) (decl.names.idxOf D₁) c)
    let X : RunBlockFamily := fun D c a => ∃ b, Q₁ D b a ∧ IndexRel.Near E D b c
    have hX : X.Respects E := IndexRel.Near.exists_respects hE.isPer Q₁
    have hbi : Family.Bisim E (CodataType.runBlockStep decl.codataTypes S) :=
      fun X hX _ _ _ hA => CodataType.runBlockStep_congr fun T hT hD => hb X hX T hT _ _ (hD ▸ hA)
    have hEv' : EvaluatesPositions sig ι P names κ r Ss E₀ Ps leaf (innerBase q νs)
        (Sum.elim σ fun D => .direct (RunBlockFamily.leaf sig ι X₀ D)) (Sum.elim a Z)
        (Sum.elim Ep Zp) (ResumedNest.unfoldedLeaf G S₀ decl.names maps) H₀ := by
      rintro (b | D') ϰ A x y H c hϰ hE hxy hH hs H₁ hH₁
      · exact hEv b ϰ A x y H c hϰ hE hxy hH hs H₁ hH₁
      · obtain ⟨-, rfl⟩ := hϰ
        exact ⟨_, _, .codata⟩
    -- A term of the source computes to a corecursor, which its resumption computes to in turn.
    have hZv : ∀ D₁ b x y Hs c, RunRel.computed sig ι (fun H v a => X₀ D₁ (p b) (H, v, a)) Hs x c →
        Z D₁ b x y → ∃ v, Computesι sig ι y v := by
      rintro D₁ b x y Hs c ⟨v, hxv, hx⟩ hz
      obtain ⟨T', hT', _, _, _, rfl, _, o, ho, _⟩ := hc _ _ _ _ _ hx
      obtain ⟨v', _, hy, _⟩ := hv T' hT' _ _ _ _ _ hz hxv ho
      exact ⟨v', hy⟩
    have hT' : RelatesPositions sig ι P names κ r Ss E₀ Ps leaf (innerBase q νs)
        (Sum.elim σ fun D => .direct (RunBlockFamily.leaf sig ι X₀ D)) (Sum.elim a Z)
        (Sum.elim Ep Zp) (ResumedNest.unfoldedLeaf G S₀ decl.names maps)
        (Sum.elim Q (RunBlockFamily.leaf sig ι X)) H₀ := by
      rintro (b | D') ϰ A x y H c hϰ hE hxy hH hs H₁ v H' hH₁ hev H'' hH''
      · exact hT b ϰ A x y H c hϰ hE hxy hH hs H₁ v H' hH₁ hev H'' hH''
      · obtain ⟨-, rfl⟩ := hϰ
        cases hev with
        | done ho => exact nomatch ho
        | codata =>
        intro A' hA'
        have hx := hs.direct_inv _ (hp hA')
        have hz := hl _ _ _ _ _ _ _ hA' (fun _ => .rfl) (fun _ => .rfl) hxy
        obtain ⟨v, hy⟩ := hZv _ _ _ _ _ _ hx hz
        exact ⟨v, hy, A', ⟨x, y, c, H, hH, hH₁.trans ((List.prefix_append _ _).trans hH''), hx, hz,
          hlp _ _ _ hA' hE, hy, hH''.getElem? List.getElem?_concat_length⟩, .inl rfl⟩
    obtain ⟨v, hy⟩ := hZv _ _ _ _ _ _ hX₀ hZ
    refine ⟨v, hy, Family.gfp_near (Q := Q₁) hE.isPer hbi ?_ ⟨t, w, c, H, hH,
      hH₁.trans ((List.prefix_append _ _).trans hH''), hX₀, hZ, hZp, hy,
      hH''.getElem? List.getElem?_concat_length⟩⟩
    rintro D₁ b hb' ⟨H₂, y', v₂⟩ ⟨x, y, c, Hs, hHs, hHs₂, ⟨vx, hx, hx₀⟩, hz, hzp, hy, hcell⟩
    dsimp only at hHs₂ hy hcell
    obtain ⟨rfl, l, hI', as', rfl, hls, bs, has⟩ := hip _ _ hzp
    obtain ⟨T', hT'', ls', hI'', as₀, hTD, hb₀, o, ho, hs⟩ := hc _ _ _ _ _ hx₀
    obtain ⟨-, hTT⟩ := hd.hasCodataType_unique h ⟨h.1, hT'', hTD⟩
    cases eq_of_heq hTT
    subst hTD
    obtain ⟨as₁, e₁, rfl⟩ := Term.positionsIn_ofArgs_inst_inv hb₀
    cases e₁
    obtain ⟨y₁, u, hy₁, hu'⟩ := hv T hT'' _ _ _ _ _ hz hx ho
    cases Computesι.det hd hy hy₁
    obtain ⟨hpos, hin⟩ := hk trivial T hT'' _ hI' as' _ _ hz
    have hs' := hs.sourceAt (ν := innerNesting νs) (m := Nest.marks decl.names .inr)
      (q := innerBase q νs) (σ := Sum.elim σ fun D => .direct (RunBlockFamily.leaf sig ι X₀ D))
      (Nest.marksBind_marks _ fun _ => rfl) (innerNesting_bind _ νs) hpos
      (InstanceArgs.positionsOf_toSubst Ss _ as' hin)
    have hobs : Observed sig ι (Nest.marks decl.names .inr) (innerNesting νs)
        ((T.body hI.inst).substLevels hI'.levelSubst) as'.toSubst o o :=
      fun d p q' ς ps' Ξ Θ B ψ hpos => (hs' d p q' ς ps' Ξ Θ B ψ hpos).1
    refine ⟨T, hT'', rfl, u, hu', ?_⟩
    refine RunNestDesRel.res hd hu hleaf (hS X hX T hT'' _ hI' as' hb') hEv' hT'
      (Nest.marks_map _ (Sum.elim Q (RunBlockFamily.leaf sig ι X)) .inr).symm
      (fun e x => hν' ▸ (innerNesting_map (Sum.elim Q (RunBlockFamily.leaf sig ι X)) νs e x).symm)
      hs' (st T hT'' _ hI' as' _ _ _ _ _ _ hz hx hy ho hu' o hobs)
      (stp T hT'' _ hI' as' hzp o o hobs) ?_ hHs hHs₂
    intro d p q' ς ps' Ξ Θ B ψ hpos hpu i hi
    refine ⟨?_, ?_⟩
    · revert hpu
      refine Destructors.Pos.substLevels_rec hI'.levelSubst (T.body hI.inst) ?_ Ξ Θ B ψ hpos
      intro Ξ Θ B ψ hpos hpu
      exact (congrArg Universe.quality (hpos.sort_substLevels _)).trans
        (Quality.eq_type_of_not_erased (hu h hadm hpos) hpu)
    · obtain ⟨ϰ, hϰ, hag⟩ := hds hI' hls has hpos hi
      refine ⟨ϰ.unfold maps, ?_, fun ts => (hag o ts).unfold hm', ?_⟩
      · exact (ϰ.shift_succ_unfold hm' 0).symm.trans
          (congrArg (fun f => f.unfold maps 0) (ds.shift_of_get hds' hϰ))
      · intro H' hH' ϖ c₀ ψ₀ ς₀ πs ϱs bs w H₃ tr hev w' H₄ hev'
        refine .resumed (hH'.getElem? hcell) (by rw [ResumedNestCases.get_erase, hϰ]; rfl) hev ?_
        rw [ite_eq_right fun h => hpu (erased_of_run h)]
        exact (ϰ.erase_unfold (maps := maps) hleaf 0).symm ▸ hev'
  | .data (decl := decl) (D := D) (qs := qs) (ls := ls) (ps := ps) (as := as) h hI hA hadm hκ
      _ E hE hA₀ S hS hr' hb hm _,
      β, q, σ, a, Ep, G, Q, ν, ϰ, t, w, hEv, hT, hν, ha, hcl, hp, hr, H, c, hH, hs, H₁, v, H',
      hH₁, hev, H'', hH'' => by
    subst hA
    cases ν with
    | plain | direct => cases hν
    | inst νs =>
    have hν' := Nest.inst.inj hν
    obtain ⟨cs, rfl, hcs⟩ := ha.data_inv hd h hI
    obtain ⟨Z, hZ, hl, hk, st⟩ := hr.data_inv hd h hI hκ
    simp only [Nest.bind] at hs
    rw [Term.positionsIn_ofArgs_inst] at hs
    obtain ⟨v₀, hv₀, hc⟩ := hs.data_inv hd h hI hκ
    cases hp with
    | codata h' _ hA' => exact (hd.inst_data_codata h h' hA').elim
    | data h' _ hA' _ Zp hZp hlp hip _ stp =>
    obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.dataInst_unique h h' hA'
    let p : Term 0 [] → Term 0 [] := fun b =>
      b.positionsIn names κ r Grade.one Ss (Nest.ofArgs (Nest.bindList q νs))
    have hp : ∀ {A A' : Term 0 []}, Term.LevelEquiv A A' → Term.LevelEquiv (p A) (p A') :=
      Term.LevelEquiv.positionsIn names r Grade.one κ.quality (Level.equivalence.refl κ.level)
        (States.LevelEquiv.refl Ss) (Nest.ofArgs (Nest.bindList q νs))
    let maps : Nat → ResumedNest := .data cs
    have hcs' : cs.shift 1 = cs := (ResumedNest.data.inj hcl).1
    have hm' : ∀ j c, (maps j).ClosedAt c := fun j =>
      ResumedNest.ClosedAt.mono (congrArg (ResumedNest.data · j) hcs')
    let L := Family.lfp E (DataType.runBlockStep sig hI.inst decl.dataTypes S)
    let X : RunBlockFamily := fun D b a => E D b b → L D b a
    have hXL : X.restrict E = L.restrict E := funext fun D => funext fun b => funext fun a =>
      propext ⟨fun h => ⟨h.1, h.2 h.1⟩, fun h => ⟨h.1, fun _ => h.2⟩⟩
    have hX : X.Respects E := fun D b b' hb' a =>
      ⟨fun h _ => (Family.lfp_respects D b b' hb' a).1 (h ((hE.isPer D).left hb')),
        fun h _ => (Family.lfp_respects D b b' hb' a).2 (h ((hE.isPer D).right hb'))⟩
    -- The canonical terms of the source, at the instance of a term of the target, are resumed.
    let C : RunBlockFamily := fun D' β z => ∀ b, β = p b → ∀ x y, Computesι sig ι x z.2.1 →
      Z D' b x y → Zp D' b → H₀.Extends z.1 → ∀ H₁, z.1.Extends H₁ →
      let resume := EvalResume H₁ m E₀ Ps (.data (cs.erase leaf) (decl.names.idxOf D'))
        resumedOwnership z.2.2
      (∃ v H', resume v H') ∧ ∀ v H', resume v H' → ∀ H'', H'.Extends H'' →
        RunRel.computed sig ι (fun H w a => X D' b (H, w, a)) H'' y v
    have hC : C D (.inst D qs ls ps (InstanceArgs.positionsIn names κ r Ss (Nest.bindList q νs) as))
        (H, v₀, c) := by
      refine hc C fun X₀ hX₀ T' hT'' con hcon ls' hI' as₀ H ts bs vx e i hvc hi hcell hs b hb₀ x y
        hx hz hzp hH H₁ hH₁ => ?_
      obtain ⟨as', rfl, rfl⟩ := Term.positionsIn_ofArgs_inst_inv hb₀.symm
      obtain ⟨l, _, as₁, hA₁, hls, us, has⟩ := hip _ _ hzp
      cases hA₁
      obtain ⟨fs, hfs, hag⟩ := hcs hI' hls has T' hT'' con hcon hi
      obtain ⟨v', ws, hy, hws, hrs⟩ :=
        st T' hT'' con hcon ls' hI' as' _ _ _ _ hz hx hvc hs.length_eq
      obtain ⟨hpos, hin⟩ := hk trivial T' hT'' ls' hI' as' _ _ hz
      have hEv' : EvaluatesPositions sig ι P names κ r Ss E₀ Ps leaf (innerBase q νs)
          (Sum.elim σ fun D => .direct (RunBlockFamily.leaf sig ι X₀ D)) (Sum.elim a Z)
          (Sum.elim Ep Zp) (ResumedNest.unfoldedLeaf G (fun _ => True) decl.names maps) H₀ := by
        rintro (b | D') ϰ A x y H c hϰ hE hxy hH hs H₁ hH₁
        · exact hEv b ϰ A x y H c hϰ hE hxy hH hs H₁ hH₁
        · obtain ⟨-, rfl⟩ := hϰ
          obtain ⟨vx, hx, hx₀⟩ := hs.direct_inv _ (.refl _)
          exact (hX₀ _ _ _ hx₀ A rfl x y hx hxy hE hH H₁ hH₁).1
      have hT' : RelatesPositions sig ι P names κ r Ss E₀ Ps leaf (innerBase q νs)
          (Sum.elim σ fun D => .direct (RunBlockFamily.leaf sig ι X₀ D)) (Sum.elim a Z)
          (Sum.elim Ep Zp) (ResumedNest.unfoldedLeaf G (fun _ => True) decl.names maps)
          (Sum.elim Q (RunBlockFamily.leaf sig ι X)) H₀ := by
        rintro (b | D') ϰ A x y H c hϰ hE hxy hH hs H₁ v H' hH₁ hev H'' hH''
        · exact hT b ϰ A x y H c hϰ hE hxy hH hs H₁ v H' hH₁ hev H'' hH''
        · obtain ⟨-, rfl⟩ := hϰ
          intro A' hA'
          obtain ⟨vx, hx, hx₀⟩ := hs.direct_inv _ (hp hA')
          exact (hX₀ _ _ _ hx₀ A' rfl x y hx
            (hl _ _ _ _ _ _ _ hA' (fun _ => .rfl) (fun _ => .rfl) hxy) (hlp _ _ _ hA' hE) hH H₁
            hH₁).2 v H' hev H'' hH''
      have hs' := hs.sourceAt (ν := innerNesting νs) (m := Nest.marks decl.names .inr)
        (q := innerBase q νs) (σ := Sum.elim σ fun D => .direct (RunBlockFamily.leaf sig ι X₀ D))
        (Nest.marksBind_marks _ fun _ => rfl) (innerNesting_bind _ νs) (hpos con hcon)
        (InstanceArgs.positionsOf_toSubst Ss _ as' hin)
      have hfs' := (fs.shift_succ_unfold hm' 0).symm.trans
        (congrArg (fun f => f.unfold maps 0) (cs.shift_of_get hcs' hfs))
      have hfe := fs.erase_unfold (maps := maps) hleaf 0
      have hpf := stp T' hT'' con hcon ls' hI' as' hzp
      constructor
      · obtain ⟨bs', H', hevs⟩ := ResFields.evaluates hd hleaf (ks := cs.erase leaf) hrs trivial id
          hEv' (hag.unfold hm') hfs' hpf hfe hH hs' H₁ hH₁
        exact ⟨_, _, .data (hH₁.getElem? hcell) (by rw [ResumedNestCtors.get_erase, hfs]; rfl) hevs⟩
      intro v H' hev H'' hH''
      cases hev with
      | done ho => exact nomatch ho
      | dataErased h₀ => exact nomatch (hH₁.getElem? hcell).symm.trans h₀
      | data h₀ hi' hevs =>
      cases (hH₁.getElem? hcell).symm.trans h₀
      rw [ResumedNestCtors.get_erase, hfs] at hi'
      cases hi'
      refine ⟨v', hy, fun hb' => ?_⟩
      refine Family.lfp_closed hm _ _ hb' _ ⟨T', hT'', rfl, con, hcon, i, ws, _, hws, hi,
        hH''.getElem? List.getElem?_concat_length, ?_⟩
      refine (hr' L Family.lfp_respects T' hT'' con hcon _ hb' _ _ _).2 (hXL ▸
        (hr' X hX T' hT'' con hcon _ hb' _ _ _).1 ?_)
      exact RunTelRel.res hd hu hleaf (hS X hX T' hT'' con hcon ls' hI' as' hb') hEv' hT' rfl
        (fun i => by
          rw [Telescope.nestInAt_substLevels, Telescope.nestInAt_map _ _ (innerNesting_map _ νs),
            Nest.marks_map, hν']
          rfl) hrs (hag.unfold hm') hfs' hpf hfe hH hs' H₁ _ _ hH₁ hevs H''
        ((List.prefix_append _ _).trans hH'')
    obtain ⟨v', hw, hx⟩ := (hC _ (Term.positionsIn_ofArgs_inst ..).symm _ _ hv₀ hZ hZp hH H₁
      hH₁).2 v H' hev H'' hH''
    exact ⟨v', hw, hx hA₀⟩
termination_by structural h => h

/-- `RunNestRel.res` of the observations. -/
theorem RunNestDesRel.res (hd : sig.Distinct) (hu : sig.UsedDestructors)
    (hleaf : ∀ j, (leaf j).IsLeaf) {H₀ : Heap} {n : Nat} {D : Name}
    {mR : Name → Option RunNestLeaf} {Γ : Scope} {νR : Nesting RunNestLeaf Γ} {ns : List Name}
    {ds : Destructors 0 Γ ns} {θ : Subst 0 [] Γ} {S : RunObsRel} :
    RunNestDesRel sig ι P n (fun m _ => levelRel sig ι m) D mR @νR ds @θ S →
    ∀ {β : Type} {q : β → Nest Name} {σ : β → Nest RunNestLeaf} {a : ResumeAction β}
      {E : β → Term 0 [] → Prop} {G : β → ResumedNest → Prop} {Q : β → RunNestLeaf}
      {mk : Name → Option β} {ν : Nesting β Γ} {o u : Observations} {Hs H : Heap} {c v : Nat},
      EvaluatesPositions sig ι P names κ r Ss E₀ Ps leaf q σ a E G H₀ →
      RelatesPositions sig ι P names κ r Ss E₀ Ps leaf q σ a E G Q H₀ →
      (mR = fun D => (mk D).map Q) → (∀ (e : Scope.Entry) (x : Var Γ e), νR x = (ν x).map Q) →
      RunDesSourceAt sig ι P names κ r Ss q σ D mk @ν ds @θ Hs o c →
      DesSteps sig ι True q a mk @ν ds @θ o o u →
      (∀ (d : Name) (p q' ς : Grade) (ps' : List Parameter) (Ξ : Scope) (Θ : Telescope 0 Ξ ps')
          (B : Term 0 (Ξ.extend ps'.length)) (ψ : ResultOwnership Grade ps'.length)
          (hpos : ds.Pos d p q' ς Ξ Θ B ψ) (ts₀ ts : Args 0 [] ps'),
        EqSubst sig ι (Context.empty.append (Θ.subst (hpos.obsSubst o θ))) ts₀.toSubst
          ts.toSubst →
        Term.Placed sig ι q E (B.nest mk (Nesting.liftN ps'.length (hpos.nesting @ν)))
          (B.subst (Subst.append (hpos.obsSubst o θ) ts₀.toSubst))) →
      ResumedObservations sig P E₀ Ps leaf G D mk @ν ds @θ o H c v →
      H₀.Extends Hs → Hs.Extends H → S H u v
  | .nil, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | .cons (d := d) (ps := ps) (p := p) (κ := κ₀) (B := B) hi hB hΘ hRΘ F R hF hR G hG hresp hκB,
      β, q, σ, a, E, G₀, Q, mk, ν, o, u, Hs, H, c, v, hEv, hT, hmR, hν, hs, hst, hpl, hob, hHs,
      hH => by
    have ihm := levelRel_isPer_lt (ι := ι) hd n
    have hB' := Nest.map_eq_plain.1 ((Term.nest_map Q mk
      (Nesting.liftN_map Q ps.length fun e x => (hν e x).symm) _).trans
        ((congrArg (fun m => Term.nest m _ _) hmR).symm.trans hB))
    have key : ∀ ts us : Args 0 [] ps, _ → F ts.terms ((o d ps).subst ts.toSubst)
          ((o d ps).subst us.toSubst) ∧ F ts.terms ((o d ps).subst ts.toSubst)
          ((u d ps).subst us.toSubst) ∧ F ts.terms ((u d ps).subst ts.toSubst)
          ((u d ps).subst us.toSubst) :=
      fun ts us hts => by
      have hts' := (hΘ.eqSubst_iff_plain hd ts us).1 hts
      have htt := ((hΘ.isPer hd ihm (fun _ => .plain)).left hts)
      have htt' := (hΘ.eqSubst_iff_plain hd ts ts).1 htt
      have iff := NestRel.plain_validEqTerm_iff hd (hF ts htt)
      have hu := ((hs _ _ _ _ _ _ _ _ _ .here).1 hB' ts us hts').1
      have hr₁ := (hst _ _ _ _ _ _ _ _ _ .here ts ts htt' fun _ h => absurd hB' h).plain_inv hB'
      have hr₂ := (hst _ _ _ _ _ _ _ _ _ .here ts us hts' fun _ h => absurd hB' h).plain_inv hB'
      exact ⟨(iff _ _).2 hu, (iff _ _).2 (hu.resumed_right hd hr₂),
        (iff _ _).2 ((hu.resumed_right hd hr₂).symm.resumed_right hd hr₁).symm⟩
    refine ⟨fun ts us hts => (key ts us hts).2.2, fun hp H' hH' ts bs hts ϖ => ?_,
      (hresp _ _ (fun ts us hts => (key ts us hts).2.1) _ _ _).1
        (RunNestDesRel.res hd hu hleaf (hG _ fun ts us hts => (key ts us hts).1) hEv hT hmR
          (fun e x => (Nesting.lift_map Q (fun e x => (hν e x).symm) e x).symm)
          (fun d p q ς ps' Ξ Θ B ψ hpos => hs d p q ς ps' Ξ Θ B ψ (.there hpos))
          (fun d p q ς ps' Ξ Θ B ψ hpos => hst d p q ς ps' Ξ Θ B ψ (.there hpos))
          (fun d p q ς ps' Ξ Θ B ψ hpos => hpl d p q ς ps' Ξ Θ B ψ (.there hpos))
          (fun d p q ς ps' Ξ Θ B ψ hpos => hob d p q ς ps' Ξ Θ B ψ (.there hpos)) hHs hH)⟩
    have htt := RunTelRel.fieldsRel hd ihm hRΘ (fun _ => rfl) _ _ hΘ (fun _ => rfl) H'
      ts.terms bs hts
    have hτ := (hΘ.eqSubst_iff_plain hd ts ts).1 htt
    obtain ⟨i, hi', hrun⟩ := (hs _ _ _ _ _ _ _ _ _ .here).2 hp
    cases hi.symm.trans hi'
    obtain ⟨w, H₂, tr, hev, hw⟩ := hrun H' (hH.trans hH') ts bs hτ
      (RunsAsArgs.of_runTelRel_plain hRΘ _ (fun _ _ hl h => Parameter.grades_of_getElem? hl ▸ h) ts
        hτ bs hts) ϖ
    obtain ⟨hκt, ϰ, hcl, hag, hob'⟩ := hob _ _ _ _ _ _ _ _ _ .here hp _ hi
    have hHs₂ : H₀.Extends H₂ := hHs.trans (hH.trans (hH'.trans hev.extends))
    have hst' := hst _ _ _ _ _ _ _ _ _ .here ts ts hτ fun h => nomatch hκt.symm.trans h
    have hpl' := hpl _ _ _ _ _ _ _ _ _ .here ts ts hτ
    obtain ⟨w', H₃, hres⟩ := Res.evaluates hd hleaf hst' trivial hEv (hag ts) hcl hpl'
      (fun ⟨_, h⟩ => nomatch hB'.symm.trans h) hHs₂ hw H₂ (List.prefix_refl _)
    exact ⟨w', H₃, tr, hob' H' hH' _ _ _ _ _ _ _ _ _ hev _ _ hres,
      RunNestRel.res hd hu hleaf (hR ts htt) hEv hT (congrArg (Nest.map Q) hB').symm
        (hag ts) hcl hpl' hst' hHs₂ hw H₂ w' H₃ (List.prefix_refl _) hres H₃ (List.prefix_refl _)⟩
  | .nested (d := d) (ps := ps) (p := p) (κ := κ₀) (B := B) hi hB hΘ hRΘ R hR G hG hκB, β, q, σ, a,
      E, G₀, Q, mk, ν, o, u, Hs, H, c, v, hEv, hT, hmR, hν, hs, hst, hpl, hob, hHs, hH => by
    have ihm := levelRel_isPer_lt (ι := ι) hd n
    have hB' := ((congrArg (fun m => Term.nest m _ _) hmR).trans
      (Term.nest_map Q mk (Nesting.liftN_map Q ps.length fun e x => (hν e x).symm) B).symm)
    refine ⟨fun hp H' hH' ts bs hts ϖ => ?_,
      RunNestDesRel.res hd hu hleaf (hG (o d ps)) hEv hT hmR
          (fun e x => (Nesting.lift_map Q (fun e x => (hν e x).symm) e x).symm)
          (fun d p q ς ps' Ξ Θ B ψ hpos => hs d p q ς ps' Ξ Θ B ψ (.there hpos))
          (fun d p q ς ps' Ξ Θ B ψ hpos => hst d p q ς ps' Ξ Θ B ψ (.there hpos))
          (fun d p q ς ps' Ξ Θ B ψ hpos => hpl d p q ς ps' Ξ Θ B ψ (.there hpos))
          (fun d p q ς ps' Ξ Θ B ψ hpos => hob d p q ς ps' Ξ Θ B ψ (.there hpos)) hHs hH⟩
    have htt := RunTelRel.fieldsRel hd ihm hRΘ (fun _ => rfl) _ _ hΘ (fun _ => rfl) H'
      ts.terms bs hts
    have hτ := (hΘ.eqSubst_iff_plain hd ts ts).1 htt
    obtain ⟨i, hi', hrun⟩ := (hs _ _ _ _ _ _ _ _ _ .here).2 hp
    cases hi.symm.trans hi'
    obtain ⟨w, H₂, tr, hev, hw⟩ := hrun H' (hH.trans hH') ts bs hτ
      (RunsAsArgs.of_runTelRel_plain hRΘ _ (fun _ _ hl h => Parameter.grades_of_getElem? hl ▸ h) ts
        hτ bs hts) ϖ
    obtain ⟨hκt, ϰ, hcl, hag, hob'⟩ := hob _ _ _ _ _ _ _ _ _ .here hp _ hi
    have hHs₂ : H₀.Extends H₂ := hHs.trans (hH.trans (hH'.trans hev.extends))
    have hst' := hst _ _ _ _ _ _ _ _ _ .here ts ts hτ fun h => nomatch hκt.symm.trans h
    have hpl' := hpl _ _ _ _ _ _ _ _ _ .here ts ts hτ
    obtain ⟨k, hk⟩ := hκB ts htt
    rw [show κ₀.quality = .type from hκt] at hk
    obtain ⟨w', H₃, hres⟩ := Res.evaluates hd hleaf hst' trivial hEv (hag ts) hcl hpl'
      (fun ⟨_, h⟩ => by
        rw [h] at hpl' ⊢
        exact hpl'.computesToType hd hk) hHs₂ hw H₂ (List.prefix_refl _)
    exact ⟨w', H₃, tr, hob' H' hH' _ _ _ _ _ _ _ _ _ hev _ _ hres,
      RunNestRel.res hd hu hleaf (hR ts htt) hEv hT hB'
        (hag ts) hcl hpl' hst' hHs₂ hw H₂ w' H₃ (List.prefix_refl _) hres H₃ (List.prefix_refl _)⟩
termination_by structural h => h

/-- `RunNestRel.res` of the fields of a constructor. -/
theorem RunTelRel.res (hd : sig.Distinct) (hu : sig.UsedDestructors)
    (hleaf : ∀ j, (leaf j).IsLeaf) {H₀ : Heap} {n : Nat} {rs : Nat → Nest RunNestLeaf}
    {ps : List Parameter} {Θ₀ : Telescope 0 [] ps} {S : RunFieldsRel} :
    RunTelRel sig ι P n (fun m _ => levelRel sig ι m) rs Θ₀ S →
    ∀ {β : Type} {q : β → Nest Name} {σ : β → Nest RunNestLeaf} {a : ResumeAction β}
      {E : β → Term 0 [] → Prop} {G : β → ResumedNest → Prop} {Q : β → RunNestLeaf}
      {mk : Name → Option β} {Γ : Scope} {ν : Nesting β Γ} {Θ : Telescope 0 Γ ps}
      {θ : Subst 0 [] Γ} {ts ws : Terms 0 []} {fs : ResumedNestFields} {fse : ResumptionFields}
      {ks : ResumptionCtors},
      EvaluatesPositions sig ι P names κ r Ss E₀ Ps leaf q σ a E G H₀ →
      RelatesPositions sig ι P names κ r Ss E₀ Ps leaf q σ a E G Q H₀ → Θ₀ = Θ.subst θ →
      (∀ i, rs i = (Θ.nestInAt mk @ν i).map Q) →
      ResFields sig ι True False q a mk @ν Θ @θ ts ws →
      ResumedNestFields.AgreesAt sig G mk @ν Θ @θ fs → fs.shift 0 = fs →
      Telescope.Placed sig ι q E mk @ν Θ @θ → fse.unfold (.data ks) 0 = fs.erase leaf →
      ∀ {H : Heap} {as : List Nat}, H₀.Extends H →
      RunTelSourceAt sig ι P names κ r Ss q σ mk @ν Θ @θ H ts as →
      ∀ H₁ as' H', H.Extends H₁ → EvalResumeFields H₁ m E₀ Ps ks fse as as' H' →
      ∀ H'', H'.Extends H'' → S H'' ws as'
  | .nil, _, _, _, _, _, _, _, _, _, _, Θ, _, _, _, _, _, _, _, _, _, _, hr, ha, _, _, he, _, _, _,
      hs, H₁, _, _, _, hev, _, _ => by
    cases Θ
    cases hr
    cases ha
    cases hev with
    | nil => trivial
    | cons => exact nomatch he
  | .cons hA hF hR G hG hrs, β, q, σ, a, E, G₀, Q, mk, Γ, ν, Θ, θ, ts, ws, fs, fse, ks, hEv, hT, hΘ,
      hν, hr, ha, hcl, hp, he, H, as, hH, hs, H₁, as', H', hH₁, hev, H'', hH'' => by
    cases Θ with
    | cons _ _ A Θ =>
    simp only [Telescope.subst, Telescope.cons.injEq] at hΘ
    obtain ⟨-, hΘA, hΘ⟩ := hΘ
    have hB : A.nest mk @ν = .plain := Nest.map_eq_plain.1 ((hν 0).symm.trans hrs)
    cases hr with
    | cons _ hw hrs' =>
    cases ha with
    | cons ha has =>
    cases hp with
    | cons _ hps =>
    cases hev with
    | nil => exact hs.elim
    | cons hev hevs =>
    simp only [ResumptionFields.unfold, ResumedNestFields.erase, ResumptionFields.cons.injEq] at he
    simp only [ResumedNestFields.shift, ResumedNestFields.cons.injEq] at hcl
    obtain ⟨hs₁, hs₂, hs₃⟩ := hs
    cases hw hB
    have htt := hs₁ hB
    rw [hB] at ha hs₂
    cases ha
    rw [he.2.1, show ∀ c : Prop, ∀ [Decidable c], (if c then Resumption.none else
      ResumedNest.plain.erase leaf) = .none from fun c _ => ite_self _] at hev
    cases hev with
    | done ho => exact nomatch ho
    | none =>
    simp only [Nest.bind, Term.positionsIn_plain] at hs₂
    have iff := NestRel.plain_validEqTerm_iff hd (.plain (hΘA ▸ hA) hF)
    have hf := (iff _ _).2 htt
    refine ⟨⟨hf, fun hp => ?_⟩, ?_⟩
    · exact hR.of_runsAs hd (hΘA ▸ hA) (((RunNestAs.plain_iff hd).1 (hs₂ hp).1).mono hd
        (hH₁.trans (hevs.extends.trans hH'')))
    · exact RunTelRel.res hd hu hleaf (hG _ hf) hEv hT
        (hΘ ▸ Telescope.subst_lift_single_snoc θ _ Θ) (fun i => hν (i + 1))
        (hrs' _ fun _ => htt) (has _) hcl.2.2 (hps _ _ fun _ => htt) he.2.2 hH hs₃ _ _ _ hH₁ hevs
        H'' hH''
  | .nested (p := p) hrs hR G hG hκ, β, q, σ, a, E, G₀, Q, mk, Γ, ν, Θ, θ, ts, ws, fs, fse, ks, hEv,
      hT, hΘ, hν, hr, ha, hcl, hp, he, H, as, hH, hs, H₁, as', H', hH₁, hev, H'', hH'' => by
    cases Θ with
    | cons _ _ A Θ =>
    simp only [Telescope.subst, Telescope.cons.injEq] at hΘ
    obtain ⟨-, hΘA, hΘ⟩ := hΘ
    have hB : A.nest mk @ν ≠ .plain := fun h => hrs ((hν 0).trans (congrArg _ h))
    cases hr with
    | @cons _ _ _ _ _ _ _ _ _ _ _ _ _ t w ts ws hr _ hrs' =>
    cases ha with
    | cons ha has =>
    cases hp with
    | cons hp hps =>
    cases hev with
    | nil => exact hs.elim
    | cons hev hevs =>
    simp only [ResumptionFields.unfold, ResumedNestFields.erase, ResumptionFields.cons.injEq] at he
    simp only [ResumedNestFields.shift, ResumedNestFields.cons.injEq] at hcl
    obtain ⟨hs₁, hs₂, hs₃⟩ := hs
    refine ⟨fun hpu => ?_, ?_⟩
    · rw [he.2.1, ite_eq_right fun h => hpu (erased_of_run h)] at hev
      exact RunNestRel.res hd hu hleaf hR hEv hT (hν 0) (hΘA ▸ ha) hcl.2.1 (hΘA ▸ hp)
        (hΘA ▸ hr False.elim) hH (hΘA ▸ (hs₂ hpu).1) H₁ _ _ hH₁ hev H'' (hevs.extends.trans hH'')
    · exact RunTelRel.res hd hu hleaf (hG _) hEv hT
        (hΘ ▸ Telescope.subst_lift_single_snoc θ _ Θ) (fun i => hν (i + 1))
        (hrs' _ fun h => absurd h hB) (has _) hcl.2.2 (hps _ t fun h => absurd h hB) he.2.2 hH hs₃
        _ _ _ (hH₁.trans hev.extends) hevs H'' hH''
termination_by structural h => h

end

end Sic.Core
