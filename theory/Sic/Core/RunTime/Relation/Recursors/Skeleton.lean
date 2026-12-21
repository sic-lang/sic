module

public import Sic.Core.RunTime.Relation.Recursors.Nested
import Sic.Core.Meaning.Uniqueness.Per
import Sic.Core.Soundness.DeclaredTypes
import Sic.Core.Substitution.Nesting

/-!
# Run Time of the Nested Results of an Erased Recursor

This module states the relation of run time of the recursive result of a nested field, `b.Ξ`, when
the recursor is of the multiplicity `0`: the recursor then runs on the term of the skeleton of its
type, whose nested fields are `↯`, and the corecursor of the shape observes no field, since the
result of each of its branches is the recursor on the term of the skeleton of its motive, or the
corecursor of the next lifting.
The fields of the term of the skeleton are related by the equality of the block rather than by its
relation of run time, so that the proof is an induction on the graph of the nestings of the
equality, beside the one on the graph of run time when the recursor is used.

ADE have no nested fields.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

section

variable (sig : Signature) (ι : Interpretation) (P : Program) (v : Lifting.Variables)
  (ρ₁ : Lifting 0 [] []) {nv : Nat} (φ : ResultFamily nv) (block : Name → Option Shape.Motive)
  (ϱ : Multiplicity) {m₀ : Nat} (Ns₀ : TargetBranches m₀) (E₀ : List Nat) (Hb : Heap)

/-- The leaf `x` given at a position that holds the type `D` of the block, for the recursor of the
multiplicity `0`: at each closed instance `A` that `EI` relates to itself, the recursive results of
the terms that `x A` relates run, as `NestedRunsAt` states, from any path, which the recursor
`rec_0 · ◀ ϱ with N̄₀` of the shape of `D` does not evaluate. -/
def SkeletonResultLeaf (EI : IndexRel (Term 0 [])) (D : Name) (x : NestLeaf) : Prop :=
  ∀ A, EI D A A → ∀ t t', x A t t' → ∀ R,
      NestedRunsAt sig ι P v ρ₁ φ block .zero ϱ Ns₀ E₀ Hb (.direct D) A t R

end

section

variable {sig : Signature} {ι : Interpretation} {P : Program} {v : Lifting.Variables}
  {ρ₁ : Lifting 0 [] []} {nv : Nat} {φ : ResultFamily nv} {block : Name → Option Shape.Motive}
  {ϱ : Multiplicity} {m₀ : Nat} {Ns₀ : TargetBranches m₀} {E₀ : List Nat} {Hb : Heap}
  {EI : IndexRel (Term 0 [])}

mutual

theorem NestRel.skeletonRuns (hd : sig.Distinct) (hord : sig.LiftsInOrder)
    (hb : ρ₁.BlockShapes block)
    (hbn : ∀ E m, block E = some m → Shape.Motive.next m ≠ .self)
    {n : Nat} {s : Quality} {τ : Nest NestLeaf} {A : Term 0 []} {F : TermRel} :
    NestRel sig ι n (fun m _ => levelRel sig ι m) s τ A F →
      Nest.All (fun x => LeafCongr sig ι x) τ →
      ∀ {ν : Nest Name}, Nest.Rel (SkeletonResultLeaf sig ι P v ρ₁ φ block ϱ Ns₀ E₀ Hb EI) ν τ →
      NestPos sig ι EI false ν ν A A →
      ∀ t t', F t t' → ∀ R, NestedRunsAt sig ι P v ρ₁ φ block .zero ϱ Ns₀ E₀ Hb ν A t R
  | .plain _ _, _, _, hν, _, _, _, _, _ => by
    cases hν with
    | plain => exact NestedRunsAt.plain _ _ _
  | .direct (Y := Y) _, _, _, hν, hP, _, _, ht, _ => by
    cases hν with
    | direct hx =>
      cases hP with
      | direct hA => exact hx _ hA _ _ ht _
  | .codata (decl := decl) (T := T) (ls := ls) (as := as) h hI hA hadm _ _ _ Eb _ hA₀ Sb hSb _ _
      hm, hτ, _, hν, hP, t, t', ht, R => by
    subst hA
    cases hν with
    | inst hνs =>
      obtain ⟨_, _, _, ⟨⟩, -, hrec, -, -, P', hP', -, hS⟩ := hP.codata_inv hd h hI
      obtain ⟨hdecl, hT, rfl⟩ := id h
      cases hτ with
      | inst hτs =>
        obtain ⟨w₁, w₂, hc₁, -, hw⟩ := ht
        obtain ⟨o₁, o₂, hw₁, -, hSo⟩ := CodataType.blockRel_unfold hm
          (TypeDeclaration.codataTypes_nodup (hd.nodup hdecl)) hT hA₀ hw
        exact NestedRunsAt.inst (n := n) hd hord (fun h0 => (h0 rfl).elim) hb hbn h hI hadm
          (hrec rfl)
          fun d p q ς ps₁ Ξ Θ B ψ hpos _ => by
            obtain ⟨SΘ, hΘ, hN⟩ := NestDesRel.skeletonRuns hd hord hb hbn rfl
              (hpos.substLevels hI.levelSubst)
              (hSb (Family.gfp Eb (CodataType.blockStep decl.codataTypes Sb)) Family.gfp_respects
                T hT ls hI as hA₀)
              (((hrec rfl).substLevels _).direct T.name)
              (Nesting.ofArgs_rel₃ hτs) (Nesting.ofArgs_rel₃ hνs)
              (hS T hT ls ls hI as as hP') hSo
              (ObsEquiv.of_computes hd h hI.toAsMany _ hc₁ hw₁)
              (funext fun _ => funext fun x => (hpos.obsSubst_posSubstLevels _ _ _ x).symm)
              (hpos.nest_substLevels _ _)
            obtain ⟨i, hi⟩ := h.2.2 ▸ Signature.destructorCase_of_mem h.1 h.2.1
              (List.mem_of_getElem? hpos.getElem?_index)
            exact ⟨SΘ, fun _ _ _ _ => False, i, hi, hΘ, fun h0 => (h0 rfl).elim,
              fun ts hts => (hN ts hts).1 ((Term.blockNest_substLevels _ _ B).trans
                ((hrec rfl).pos hpos)) _⟩
  | .codataProp (decl := decl) (T := T) (ls := ls) (as := as) h hI hA hadm _ _ Eb _ hA₀ Sb hSb _ _
      hm, hτ, _, hν, hP, t, _, ht, R => by
    subst hA
    cases hν with
    | inst hνs =>
      obtain ⟨_, _, _, ⟨⟩, -, hrec, -, -, P', hP', -, hS⟩ := hP.codata_inv hd h hI
      obtain ⟨hdecl, hT, rfl⟩ := id h
      cases hτ with
      | inst hτs =>
        obtain ⟨o, hSo⟩ := CodataType.blockTruth_unfold hm
          (TypeDeclaration.codataTypes_nodup (hd.nodup hdecl)) hT hA₀ ht
        exact NestedRunsAt.inst (n := n) hd hord (fun h0 => (h0 rfl).elim) hb hbn h hI hadm
          (hrec rfl)
          fun d p q ς ps₁ Ξ Θ B ψ hpos _ => by
            obtain ⟨SΘ, hΘ, hN⟩ := NestDesRel.skeletonRuns hd hord hb hbn rfl
              (hpos.substLevels hI.levelSubst)
              (hSb (Family.gfp Eb (CodataType.blockTruthStep decl.codataTypes Sb))
                Family.gfp_respects T hT ls hI as hA₀)
              (((hrec rfl).substLevels _).direct T.name)
              (Nesting.ofArgs_rel₃ hτs) (Nesting.ofArgs_rel₃ hνs)
              (hS T hT ls ls hI as as hP') hSo
              (f₁ := t.observation _ _ _ _ _) (.inl rfl)
              (funext fun _ => funext fun x => (hpos.obsSubst_posSubstLevels _ _ _ x).symm)
              (hpos.nest_substLevels _ _)
            obtain ⟨i, hi⟩ := h.2.2 ▸ Signature.destructorCase_of_mem h.1 h.2.1
              (List.mem_of_getElem? hpos.getElem?_index)
            exact ⟨SΘ, fun _ _ _ _ => False, i, hi, hΘ, fun h0 => (h0 rfl).elim,
              fun ts hts => (hN ts hts).1 ((Term.blockNest_substLevels _ _ B).trans
                ((hrec rfl).pos hpos)) _⟩
  | .data h _ hA .., _, _, hν, _, _, _, _, _
  | .dataProp h _ hA .., _, _, hν, _, _, _, _, _ => by
    subst hA
    cases hν with
    | inst _ => exact NestedRunsAt.data hd h _ _
termination_by structural h _ _ _ _ _ _ _ _ => h

theorem NestDesRel.skeletonRuns (hd : sig.Distinct) (hord : sig.LiftsInOrder)
    (hb : ρ₁.BlockShapes block)
    (hbn : ∀ E m, block E = some m → Shape.Motive.next m ≠ .self)
    {names : List Name} {D₀ : Name} {lf : Name → NestLeaf} {mark : Name → Option NestLeaf}
    (hmark : mark = Nest.marks names lf) {Pb : Name → Term 0 [] → Term 0 [] → Prop}
    {n : Nat} {s : Quality} {d : Name} {p q ς : Grade} {ps : List Parameter} :
    {Γ : Scope} → {nms : List Name} → {ds : Destructors 0 Γ nms} → {Ξ : Scope} →
      {Θ : Telescope 0 Ξ ps} → {B : Term 0 (Ξ.extend ps.length)} →
      {ψ : ResultOwnership Grade ps.length} → (hpos : ds.Pos d p q ς Ξ Θ B ψ) →
      {ν' : Nesting NestLeaf Γ} → {θ : Subst 0 [] Γ} → {S : ObsRel} →
      NestDesRel sig ι n (fun m _ => levelRel sig ι m) s mark @ν' ds @θ S →
      ds.Direct names D₀ →
      Nesting.All (fun x => LeafCongr sig ι x) @ν' → {ν : Nesting Name Γ} →
      Nesting.Rel (SkeletonResultLeaf sig ι P v ρ₁ φ block ϱ Ns₀ E₀ Hb EI) @ν @ν' →
      NestDesPos sig ι EI Pb (Nest.marks names id) (Nest.marks names id) @ν @ν ds @θ @θ →
      {o₁ o₂ f₁ : Observations} → S o₁ o₂ →
        ObsEquiv sig ι s ds f₁ o₁ →
      ∀ {σ : (e : Scope.Entry) → Var Ξ e → Term 0 (Scope.extend [] e.params.length)},
      (σ = fun _ x => hpos.obsSubst f₁ θ x) → ∀ {νB : Nest Name},
      νB = B.nest (fun _ => none) (Nesting.liftN ps.length (hpos.nesting @ν)) →
      ∃ SΘ, TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain)
          (Θ.subst fun {e} x => σ e x) SΘ ∧
        ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms →
          (B.blockNest names = .plain → ∀ R,
            NestedRunsAt sig ι P v ρ₁ φ block .zero ϱ Ns₀ E₀ Hb νB
              (B.subst (Subst.append (fun {e} x => σ e x) ts.toSubst)) ((f₁ d ps).subst ts.toSubst)
              R) ∧
          (∀ y, B.blockNest names = .direct y → LeafCongr sig ι (lf y) →
            lf y (B.subst (Subst.append (fun {e} x => σ e x) ts.toSubst))
                ((f₁ d ps).subst ts.toSubst) ((o₂ d ps).subst ts.toSubst) ∧
              Pb y (B.subst (Subst.append (fun {e} x => σ e x) ts.toSubst))
                (B.subst (Subst.append (fun {e} x => σ e x) ts.toSubst)))
  | _, _, _, _, _, B, _, .here, ν', _, _, .cons (SΘ := SΘ) hν hΘ F hF hκ _ _ _ _ _, _, _, _, hRel,
      _, _, _, _, hSo, hf₁, _, hσ, _, hνB => by
    subst hσ hνB
    refine ⟨SΘ, hΘ, fun ts hts => ⟨fun hpl R => ?_, fun y hy _ => ?_⟩⟩
    · have hm : B.nest mark (Nesting.liftN ps.length ν') =
          B.nest (fun _ => none) (Nesting.liftN ps.length ν') := by
        rw [hmark]
        exact Term.nest_marks_of_blockNest names lf (fun _ _ => rfl) _ B hpl
      have hRelB := Term.nest_rel_of_nest_eq (Nesting.liftN_rel₃ ps.length hRel) B hm
      exact NestRel.skeletonRuns hd hord hb hbn (hF ts hts) .plain (hRelB.cast hν hν)
        (by rw [hRelB.eq_plain_of_plain hν]
            exact .plain) _ _
        ((NestRel.congr_computes (hF ts hts) .plain
          (hf₁.at (.inr fun _ _ _ _ => .rfl) hκ _ _)).2 (hSo.1 ts ts hts)) R
    · rw [hmark, (Term.nest_marks_of_blockNest_direct names lf _ hy).1] at hν
      exact nomatch hν
  | _, _, _, _, _, B, _, .here, ν', θ, _, .nested (SΘ := SΘ) hνp hΘ F hF hκ _ _ _ _, _, hAll, ν,
      hRel, hP, _, _, _, hSo, hf₁, _, hσ, _, hνB => by
    subst hσ hνB
    refine ⟨SΘ, hΘ, fun ts hts => ⟨fun hpl R => ?_, fun y hy hlfy => ?_⟩⟩
    · have h0 : B.nest mark (Nesting.liftN ps.length ν') =
          B.nest (fun _ => none) (Nesting.liftN ps.length ν') := by
        rw [hmark]
        exact Term.nest_marks_of_blockNest names lf (fun _ _ => rfl) _ B hpl
      have hAllB := Term.nest_all (p := fun x : NestLeaf => LeafCongr sig ι x)
        (mark := fun _ => none) (fun _ _ h => nomatch h) (Nesting.liftN_rel₃ ps.length hAll) B
      rw [← h0] at hAllB
      have hRelB := Term.nest_rel_of_nest_eq (Nesting.liftN_rel₃ ps.length hRel) B h0
      refine NestRel.skeletonRuns hd hord hb hbn (hF ts hts) hAllB hRelB ?_ _ _
        ((NestRel.congr_computes (hF ts hts) hAllB (hf₁.at (.inr fun _ _ _ _ => .rfl) hκ _ _)).2
          (hSo.1 ts ts hts)) R
      cases hP with
      | cons hν₁ _ _ =>
        rw [Term.nest_marks_of_blockNest names id (fun _ _ => rfl) _ B hpl] at hν₁
        exact absurd (hRelB.plain_of_plain hν₁) hνp
      | nested _ hB _ => exact hB _ _ ((TelRel.eqSubst_iff_plain hd hΘ ts ts).1 hts)
      | recursive hy₁ =>
        revert hpl hy₁
        simp only [Term.blockNest, Term.nest, Nest.marks]
        split <;> simp
    · have hmk : B.nest mark (Nesting.liftN ps.length ν') = .direct (lf y) := by
        rw [hmark]
        exact (Term.nest_marks_of_blockNest_direct names lf _ hy).1
      have hFt := hF ts hts
      rw [hmk] at hFt
      have key : ∀ {s' τ A G}, NestRel sig ι n (fun m _ => levelRel sig ι m) s' τ A G →
          τ = .direct (lf y) → G = lf y A := by
        intro s' τ A G h e
        cases h with
        | direct => cases e; rfl
        | _ => cases e
      have hlf := (NestRel.congr_computes hFt (.direct hlfy)
        (hf₁.at (.inr fun _ _ _ _ => .rfl) hκ _ _)).2 (hSo.1 ts ts hts)
      refine ⟨key hFt rfl ▸ hlf, ?_⟩
      cases hP with
      | cons hν₁ _ _ =>
        rw [(Term.nest_marks_of_blockNest_direct names id _ hy).1] at hν₁
        exact nomatch hν₁
      | nested hm _ _ =>
        rw [(Term.nest_marks_of_blockNest_direct names id _ hy).1] at hm
        exact absurd hm.symm ((Term.nest_marks_of_blockNest_direct names id _ hy).2 y)
      | recursive hy₁ _ hP' _ =>
        have e := (Term.nest_marks_of_blockNest_direct names id (Nesting.liftN ps.length ν) hy).1
        simp only [Term.nest, hy₁, id] at e
        cases e
        exact hP' _ _ ((TelRel.eqSubst_iff_plain hd hΘ ts ts).1 hts)
  | _, _, _, _, _, _, _, .there (d' := d') (ps' := ps') hp, _, _, _,
      .cons (SΘ := SΘ) (κ := κ) _ hΘ F hF hκ hBresp G hG hresp _, hds, hAll, _, hRel, hP, o₁, o₂,
      f₁, hSo, hf₁, _, hσ, _, hνB => by
    have ih := levelRel_isPer_lt (ι := ι) hd n
    have hSp := TelRel.isPer hd ih (fun _ => .plain) hΘ
    have hFv : ∀ ts : Args 0 [] ps', SΘ ts.terms ts.terms →
        ∃ v, FieldRel sig ι n (fun m _ => levelRel sig ι m) κ.quality v (F ts.terms) :=
      fun ts hts => by
        cases hF ts hts with
        | plain _ hF' => exact ⟨_, hF'⟩
    have hEp := AbstractionRel.isPer hSp
      (fun ts hts => NestRel.isPer hd ih .plain (hF ts hts)) hBresp
    have ho₁ := hEp.left hSo.1
    have hfo : AbstractionRel SΘ F (f₁ d' ps') (o₁ d' ps') :=
      (AbstractionRel.congr_computes hSp hFv
        ((hf₁.head hκ (by cases κ.quality <;> simp)).imp_right fun h =>
          ⟨h, fun _ _ => .rfl⟩)).2 ho₁
    refine NestDesRel.skeletonRuns (Pb := Pb) hd hord hb hbn hmark hp (hG _ (hEp.left hfo))
      hds.cons_inv.2 (Nesting.lift_rel₃ hAll) (Nesting.lift_rel₃ hRel) ?_
      ((hresp _ _ hfo o₁ o₂).2 hSo.2) hf₁.tail hσ hνB
    cases hP with
    | cons _ _ hG' => exact hG' _ _ (AbstractionRel.validEqTerm hd hΘ hF (hEp.left hfo))
    | nested _ _ hG' => exact hG' _ _
    | recursive _ _ _ hG' => exact hG' _ _
  | _, _, _, _, _, _, _, .there (d' := d') (ps' := ps') hp, _, _, _,
      .nested (B := B') hν _ _ _ _ _ _ hG _, hds, hAll, _, hRel, hP, _, _, f₁, hSo, hf₁, _, hσ, _,
      hνB => by
    refine NestDesRel.skeletonRuns (Pb := Pb) hd hord hb hbn hmark hp (hG (f₁ d' ps'))
      hds.cons_inv.2 (Nesting.lift_rel₃ hAll) (Nesting.lift_rel₃ hRel) ?_ hSo.2 hf₁.tail hσ hνB
    subst hmark
    cases hP with
    | cons hν₁ _ _ =>
      rcases hds.cons_inv.1 with hpl | hy
      · rw [Term.nest_marks_of_blockNest names id (fun _ _ => rfl) _ B' hpl] at hν₁
        exact absurd ((Term.nest_rel_of_nest_eq (Nesting.liftN_rel₃ _ hRel) B'
          (Term.nest_marks_of_blockNest names lf (fun _ _ => rfl) _ B' hpl)).plain_of_plain
          hν₁) hν
      · rw [(Term.nest_marks_of_blockNest_direct names id _ hy).1] at hν₁
        exact nomatch hν₁
    | nested _ _ hG' => exact hG' _ _
    | recursive _ _ _ hG' => exact hG' _ _
termination_by structural _ _ _ _ _ _ _ _ _ _ _ h _ _ _ _ _ _ _ _ _ _ _ _ _ _ => h

end

/-- The oracle of `NestedRunsAt.inst_coind` for the recursor of the multiplicity `0` at an instance
of a codata type whose destructors are plain or recursive to their own type, from the recursive
results of the destructors read at an instance equal to it up to its levels.
At a recursive destructor, the leaf of the type relates the result of the observation, at an
instance that `Pb` relates to itself, equal up to its levels to the instance at the arguments that
vary of the result. -/
theorem NestedRunsAt.skeletonOracle (hd : sig.Distinct) {n : Nat} {decl : TypeDeclaration}
    {D : Name} {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
    {ls lB : List (Level 0)} {ps : List Grade} (hI : decl.AsMany qs ls ps)
    (hIB : decl.AsMany qs lB ps) (hlB : Level.ListEquiv lB ls)
    {au : InstanceArgs 0 [] decl.uniformScope} {aB : InstanceArgs 0 [] decl.scope}
    {b : Args 0 [] decl.varyingParams} (haB : InstanceArgs.LevelEquiv aB (au.withVarying b))
    (hdir : (T.body hI.inst).Direct decl.names D) {Pb : Name → Term 0 [] → Term 0 [] → Prop}
    (hu : ¬ (T.body hI.inst).Plain decl.names → ∀ y B₁ B₂, Pb y B₁ B₂ →
      ∃ bs : Args 0 [] decl.varyingParams,
        Term.LevelEquiv B₁ (.inst D qs ls ps (au.withVarying bs)))
    {lf : Name → NestLeaf} (hlf : LeafCongr sig ι (lf D)) {ns : List (Nest Name)}
    {t : Term 0 []} {o : Observations} {d : Name} {p q ς : Grade} {ps₁ : List Parameter}
    {Ξ : Scope} {Θ : Telescope decl.levels Ξ ps₁} {B : Term decl.levels (Ξ.extend ps₁.length)}
    {ψ : ResultOwnership Grade ps₁.length} (hpos : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ)
    (H : ∃ SΘ, TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain)
        ((Θ.substLevels hIB.levelSubst).subst
          (hpos.obsSubst (t.observation D qs ls ps (au.withVarying b)) aB.toSubst)) SΘ ∧
      ∀ ts : Args 0 [] ps₁, SΘ ts.terms ts.terms →
        ((B.substLevels hIB.levelSubst).blockNest decl.names = .plain → ∀ R,
          NestedRunsAt sig ι P v ρ₁ φ block .zero ϱ Ns₀ E₀ Hb
            (B.nest (fun _ => none) (Nesting.liftN ps₁.length (hpos.nesting (Nesting.ofArgs ns))))
            ((B.substLevels hIB.levelSubst).subst (Subst.append
              (hpos.obsSubst (t.observation D qs ls ps (au.withVarying b)) aB.toSubst)
              ts.toSubst))
            ((t.observation D qs ls ps (au.withVarying b) d ps₁).subst ts.toSubst) R) ∧
        (∀ y, (B.substLevels hIB.levelSubst).blockNest decl.names = .direct y →
          LeafCongr sig ι (lf y) →
          lf y ((B.substLevels hIB.levelSubst).subst (Subst.append
              (hpos.obsSubst (t.observation D qs ls ps (au.withVarying b)) aB.toSubst)
              ts.toSubst))
            ((t.observation D qs ls ps (au.withVarying b) d ps₁).subst ts.toSubst)
            ((o d ps₁).subst ts.toSubst) ∧
          Pb y ((B.substLevels hIB.levelSubst).subst (Subst.append
              (hpos.obsSubst (t.observation D qs ls ps (au.withVarying b)) aB.toSubst)
              ts.toSubst))
            ((B.substLevels hIB.levelSubst).subst (Subst.append
              (hpos.obsSubst (t.observation D qs ls ps (au.withVarying b)) aB.toSubst)
              ts.toSubst)))) :
    ∃ SΘ, TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain)
        ((Θ.substLevels hI.levelSubst).subst
          (hpos.obsSubstOf D qs ls ps (au.withVarying b) t)) SΘ ∧
      ∀ ts : Args 0 [] ps₁, SΘ ts.terms ts.terms →
        (B.blockNest decl.names ≠ .direct D → ∀ R,
          NestedRunsAt sig ι P v ρ₁ φ block .zero ϱ Ns₀ E₀ Hb
            (B.nest (fun _ => none) (Nesting.liftN ps₁.length (hpos.nesting (Nesting.ofArgs ns))))
            ((B.substLevels hI.levelSubst).subst
              (Subst.append (hpos.obsSubstOf D qs ls ps (au.withVarying b) t) ts.toSubst))
            ((t.observation D qs ls ps (au.withVarying b) d ps₁).subst ts.toSubst) R) ∧
        (B.blockNest decl.names = .direct D →
          ∀ {Δ : Scope} {qs' : List Quality} {ls' : List (Level 0)} {ps' : List Grade}
            (cs : InstanceArgs 0 [] (Δ.extend decl.varying)),
            (B.substLevels hI.levelSubst).subst
                (Subst.append (hpos.obsSubstOf D qs ls ps (au.withVarying b) t) ts.toSubst) =
              .inst D qs' ls' ps' cs →
            ∃ B₁ t', Pb D B₁ B₁ ∧
              Term.LevelEquiv B₁ (.inst D qs ls ps (au.withVarying (cs.varying decl.varying))) ∧
              lf D B₁ ((t.observation D qs ls ps (au.withVarying b) d ps₁).subst ts.toSubst)
                t') := by
  obtain ⟨SΘ, hΘ, hs⟩ := H
  refine ⟨SΘ, Destructors.Pos.telRel_atLevels hd hIB hlB haB hpos hΘ, fun ts hts =>
    ⟨fun hne R => ?_, fun hB _ _ _ _ cs e => ?_⟩⟩
  · exact NestedRunsAt.levelEquiv hd ((hs ts hts).1 ((Term.blockNest_substLevels _ _ B).trans
      ((hdir.pos hpos).resolve_right hne)) R)
      (Destructors.Pos.result_atLevels hIB hlB haB hpos ts)
  · obtain ⟨hl, hp⟩ := (hs ts hts).2 D ((Term.blockNest_substLevels _ _ B).trans hB) hlf
    obtain ⟨_, h₁⟩ := hu (fun hpl => nomatch (hpl.pos hpos).symm.trans hB) D _ _ hp
    have f₁ := Destructors.Pos.result_atLevels (D := D) (t := t) hIB hlB haB hpos ts
    rw [e] at f₁
    exact ⟨_, _, hp, h₁.withVarying_of_inst f₁, hl⟩

theorem RunsAs.nestedSkeleton (hd : sig.Distinct) (hord : sig.LiftsInOrder)
    (hb : ρ₁.BlockShapes block)
    (hbn : ∀ E m, block E = some m → Shape.Motive.next m ≠ .self)
    {n : Nat} {s : Quality} {τ : Nest NestLeaf} {A : Term 0 []} {F : TermRel}
    (hF : NestRel sig ι n (fun m _ => levelRel sig ι m) s τ A F)
    (hτ : Nest.All (fun x => LeafCongr sig ι x) τ)
    {ν : Nest Name} (hν : Nest.Rel (SkeletonResultLeaf sig ι P v ρ₁ φ block ϱ Ns₀ E₀ Hb EI) ν τ)
    {top : Bool} (hP : NestPos sig ι EI top ν ν A A)
    {t t' e A' : Term 0 []} (ht : F t t') {mr : Lifting.Result 0}
    (hres : Term.NestedResult sig v ρ₁ φ ν A t e) (hL : Term.Lifts sig v ρ₁ ν t A A' mr)
    {σ : Shape} {π χ : Grade}
    (hsh : A.shape v (Signature.shapes v .oneOne Grade.run sig) block Nesting.plain ν =
      some ⟨.lifting σ, π, χ⟩)
    (hrun : ∃ vA R', Computesι sig ι A' vA ∧ HasRun sig ι P vA R') (hval : ValidTerm₀ sig ι e A')
    (c : Nat) (H : Heap) (hHb : Hb.Extends H) (ϖ : Multiplicity) (H₁ : Heap)
    (hH₁ : H.Extends H₁) :
    ∃ w H₂ tr, Eval P ϖ H₁ (c :: E₀) (Target.nested .zero ϱ σ Ns₀) w H₂ tr ∧ H₁.Extends H₂ ∧
      RunsAs sig ι P H₂ e w A' := by
  have hfin : NestPos sig ι EI false ν ν A A → ∃ w H₂ tr,
      Eval P ϖ H₁ (c :: E₀) (Target.nested .zero ϱ σ Ns₀) w H₂ tr ∧ H₁.Extends H₂ ∧
        RunsAs sig ι P H₂ e w A' := fun hP' =>
    NestRel.skeletonRuns hd hord hb hbn hF hτ hν hP' t t' ht (fun _ _ _ => False) e A' mr _ hres
      hL hsh hrun hval (TargetRen.shift m₀ 1) (c :: E₀)
      (fun x => ⟨x.addNat 1, rfl, List.getElem?_cons_succ⟩) H (.var 0) hHb
        (fun h0 => (h0 rfl).elim) ϖ H₁ hH₁
  cases hF with
  | plain => exact hfin (by cases hν; cases hP; exact .plain)
  | direct => exact hfin (by cases hν; cases hP with | direct h => exact .direct h)
  | data h _ hA | dataProp h _ hA =>
    subst hA
    exact hfin (NestPos.false_of_data hd h hP)
  | codata h hI hA hadm _ hκ _ Eb hEb hA₀ Sb hSb hr _ hm =>
    rename_i decl _ T qs ls ps as _ _ _ _
    subst hA
    cases hν with
    | inst hνs =>
    cases hτ with
    | inst hτs =>
    obtain ⟨hdecl, hT, rfl⟩ := id h
    obtain ⟨_, _, _, ⟨⟩, -, hrec, hdir, hpre, P', hP', hu, hS⟩ := hP.codata_inv hd h hI
    have hD : (T.body hI.inst).Direct decl.names T.name := by
      cases top
      · exact (hrec rfl).direct _
      · exact hdir rfl
    let X := (Family.gfp Eb (CodataType.blockStep decl.codataTypes Sb)).restrict Eb
    have hX : X.Respects Eb := Family.Respects.restrict hEb.isPer Family.gfp_respects
    have hXtype := CodataType.gfp_restrict_isTypeOfSort h hI hκ hEb hm
    obtain ⟨w₁, w₂, hc₁, hc₂, hw⟩ := ht
    exact NestedRunsAt.inst_coind (ρ := .zero) (n := n) hd hord (fun h0 => (h0 rfl).elim) hb hbn
      h hI
      (as := as.uniform decl.varying) hadm hpre
      (fun bs t _ => ∃ B t', P' T.name B B ∧
        Term.LevelEquiv B (.inst T.name qs ls ps ((as.uniform decl.varying).withVarying bs)) ∧
        TermRel.computed sig ι (fun v w => X T.name B (v, w)) t t')
      (fun _ t _ ⟨B, _, hPB, e, w₁, w₂, hc₁, hc₂, hEbB, hg⟩ d p q ς ps₁ Ξ Θ B' ψ hpos _ => by
        obtain ⟨lB, aB, rfl, hlB, haB⟩ := e.inst_inv_right
        have hIB := hI.levelEquiv hlB.symm
        obtain ⟨o₁, o₂, hw₁, -, hSo⟩ := CodataType.blockRel_unfold hm
          (TypeDeclaration.codataTypes_nodup (hd.nodup hdecl)) hT hEbB hg
        obtain ⟨SΘ, hΘ, hN⟩ := NestedRunsAt.skeletonOracle hd hI hIB hlB haB hD
          (fun hnp y B₁ B₂ h' => have ⟨b₁, _, h₁, _⟩ := hu hnp y B₁ B₂ h'; ⟨b₁, h₁⟩)
          (LeafCongr.blockFamily hd hXtype T.name) hpos
          (NestDesRel.skeletonRuns hd hord hb hbn rfl (hpos.substLevels hIB.levelSubst)
            (hSb X hX T hT lB hIB aB hEbB) (hD.substLevels _) (Nesting.ofArgs_rel₃ hτs)
            (Nesting.ofArgs_rel₃ hνs) (hS T hT lB lB hIB aB aB hPB)
            ((hr _ Family.gfp_respects T hT _ hEbB o₁ o₂).1 hSo)
            (ObsEquiv.of_computes hd h hI.toAsMany _ hc₁ hw₁)
            (funext fun _ => funext fun x => (hpos.obsSubst_posSubstLevels _ _ _ x).symm)
            (hpos.nest_substLevels _ _))
        obtain ⟨i, hi⟩ := h.2.2 ▸ Signature.destructorCase_of_mem h.1 h.2.1
          (List.mem_of_getElem? hpos.getElem?_index)
        exact ⟨SΘ, fun _ _ _ _ => False, i, hi, hΘ, fun h0 => (h0 rfl).elim, fun ts hts =>
          ⟨fun hne => (hN ts hts).1 hne _, fun hB _ _ _ _ cs e =>
            have ⟨B₁, t₁, hp, he, hl⟩ := (hN ts hts).2 hB cs e
            ⟨⟨B₁, t₁, hp, he, hl B₁ (.refl _)⟩, fun _ => id⟩⟩⟩)
      (g := TargetRen.shift m₀ 1) (O := .var 0) (fun E => ∃ c, E = c :: E₀)
      (fun _ ⟨_, hE⟩ => by
        subst hE
        exact ⟨fun x => ⟨x.addNat 1, rfl, List.getElem?_cons_succ⟩,
          fun _ => ⟨_, E₀, rfl, fun c' => ⟨⟨c', rfl⟩, fun _ _ _ _ _ hca hQm hQ =>
            Target.RunsTo.var_zero hQm hca hQ⟩⟩⟩)
      (bs := as.varying decl.varying) (R := fun _ _ _ => False)
      ⟨_, t', hP', by rw [InstanceArgs.withVarying_split]; exact .refl _,
        w₁, w₂, hc₁, hc₂, hA₀, hw⟩
      (by rwa [InstanceArgs.withVarying_split]) (by rwa [InstanceArgs.withVarying_split])
      (by rwa [InstanceArgs.withVarying_split]) hrun hval ⟨c, rfl⟩ hHb (fun h0 => (h0 rfl).elim)
      ϖ H₁ hH₁
  | codataProp h hI hA hadm _ _ Eb hEb hA₀ Sb hSb hr _ hm =>
    rename_i decl _ T qs ls ps as _ _ _ _
    subst hA
    cases hν with
    | inst hνs =>
    cases hτ with
    | inst hτs =>
    obtain ⟨hdecl, hT, rfl⟩ := id h
    obtain ⟨_, _, _, ⟨⟩, -, hrec, hdir, hpre, P', hP', hu, hS⟩ := hP.codata_inv hd h hI
    have hD : (T.body hI.inst).Direct decl.names T.name := by
      cases top
      · exact (hrec rfl).direct _
      · exact hdir rfl
    let X := (Family.gfp Eb (CodataType.blockTruthStep decl.codataTypes Sb)).restrict Eb
    have hX : X.Respects Eb := Family.Respects.restrict hEb.isPer Family.gfp_respects
    exact NestedRunsAt.inst_coind (ρ := .zero) (n := n) hd hord (fun h0 => (h0 rfl).elim) hb hbn
      h hI
      (as := as.uniform decl.varying) hadm hpre
      (fun bs _ _ => ∃ B, P' T.name B B ∧
        Term.LevelEquiv B (.inst T.name qs ls ps ((as.uniform decl.varying).withVarying bs)) ∧
        X T.name B ())
      (fun _ t _ ⟨B, hPB, e, hEbB, hg⟩ d p q ς ps₁ Ξ Θ B' ψ hpos _ => by
        obtain ⟨lB, aB, rfl, hlB, haB⟩ := e.inst_inv_right
        have hIB := hI.levelEquiv hlB.symm
        obtain ⟨o, hSo⟩ := CodataType.blockTruth_unfold hm
          (TypeDeclaration.codataTypes_nodup (hd.nodup hdecl)) hT hEbB hg
        obtain ⟨SΘ, hΘ, hN⟩ := NestedRunsAt.skeletonOracle hd hI hIB hlB haB hD
          (fun hnp y B₁ B₂ h' => have ⟨b₁, _, h₁, _⟩ := hu hnp y B₁ B₂ h'; ⟨b₁, h₁⟩)
          (LeafCongr.blockTruths X T.name) hpos
          (NestDesRel.skeletonRuns hd hord hb hbn rfl (hpos.substLevels hIB.levelSubst)
            (hSb X hX T hT lB hIB aB hEbB) (hD.substLevels _) (Nesting.ofArgs_rel₃ hτs)
            (Nesting.ofArgs_rel₃ hνs) (hS T hT lB lB hIB aB aB hPB)
            ((hr _ Family.gfp_respects T hT _ hEbB o o).1 hSo)
            (f₁ := t.observation _ _ _ _ _) (.inl rfl)
            (funext fun _ => funext fun x => (hpos.obsSubst_posSubstLevels _ _ _ x).symm)
            (hpos.nest_substLevels _ _))
        obtain ⟨i, hi⟩ := h.2.2 ▸ Signature.destructorCase_of_mem h.1 h.2.1
          (List.mem_of_getElem? hpos.getElem?_index)
        exact ⟨SΘ, fun _ _ _ _ => False, i, hi, hΘ, fun h0 => (h0 rfl).elim, fun ts hts =>
          ⟨fun hne => (hN ts hts).1 hne _, fun hB _ _ _ _ cs e =>
            have ⟨B₁, _, hp, he, hl⟩ := (hN ts hts).2 hB cs e
            ⟨⟨B₁, hp, he, hl B₁ (.refl _)⟩, fun _ => id⟩⟩⟩)
      (g := TargetRen.shift m₀ 1) (O := .var 0) (fun E => ∃ c, E = c :: E₀)
      (fun _ ⟨_, hE⟩ => by
        subst hE
        exact ⟨fun x => ⟨x.addNat 1, rfl, List.getElem?_cons_succ⟩,
          fun _ => ⟨_, E₀, rfl, fun c' => ⟨⟨c', rfl⟩, fun _ _ _ _ _ hca hQm hQ =>
            Target.RunsTo.var_zero hQm hca hQ⟩⟩⟩)
      (bs := as.varying decl.varying) (R := fun _ _ _ => False)
      ⟨_, hP', by rw [InstanceArgs.withVarying_split]; exact .refl _, hA₀, ht⟩
      (by rwa [InstanceArgs.withVarying_split]) (by rwa [InstanceArgs.withVarying_split])
      (by rwa [InstanceArgs.withVarying_split]) hrun hval ⟨c, rfl⟩ hHb (fun h0 => (h0 rfl).elim)
      ϖ H₁ hH₁

end

end Sic.Core
