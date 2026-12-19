module

public import Sic.Core.RunTime.Relation.Recursors.Nested
import Sic.Core.Meaning.Levels
import Sic.Core.Meaning.Uniqueness.Per
import Sic.Core.Soundness.DeclaredTypes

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

/-- The telescope of the arguments of a destructor at the values of the levels of the instance is
related as at its levels. -/
theorem skeleton_telRel {k : Nat} (hd : sig.Distinct) {ls : List (Level 0)} (hl : ls.length = k)
    {Γ : Scope} {nms : List Name} {ds : Destructors k Γ nms} {d : Name} {p q ς : Grade}
    {ps : List Parameter} {Ξ : Scope} {Θ : Telescope k Ξ ps} {B : Term k (Ξ.extend ps.length)}
    {ψ : ResultOwnership Grade ps.length} (_ : ds.Pos d p q ς Ξ Θ B ψ) {σ : Subst 0 [] Ξ}
    {n : Nat} {SΘ : FieldsRel}
    (h : TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain)
      ((Θ.substLevels fun i => .ofNat (ls.getFin hl i).closedValue).subst σ) SΘ) :
    TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain)
      ((Θ.substLevels (ls.getFin hl)).subst σ) SΘ :=
  TelRel.levelEquiv hd (levelRel_levelInvariant_lt hd n) h
    ((Telescope.substLevels_levelEquiv (fun _ => Level.ofNat_closedValue _) Θ).subst
      (Subst.LevelEquiv.refl σ)) (fun _ => .plain)

/-- The recursive results run at the result type of a destructor at the values of the levels of
the instance as at its levels. -/
theorem skeleton_nested {k : Nat} (hd : sig.Distinct) {ls : List (Level 0)} (hl : ls.length = k)
    {Γ : Scope} {nms : List Name} {ds : Destructors k Γ nms} {d : Name} {p q ς : Grade}
    {ps : List Parameter} {Ξ : Scope} {Θ : Telescope k Ξ ps} {B : Term k (Ξ.extend ps.length)}
    {ψ : ResultOwnership Grade ps.length} (_ : ds.Pos d p q ς Ξ Θ B ψ)
    {σ : Subst 0 [] (Ξ.extend ps.length)} {ν : Nest Name} {t : Term 0 []} {R : RunRel}
    {ρ : Multiplicity}
    (h : NestedRunsAt sig ι P v ρ₁ φ block ρ ϱ Ns₀ E₀ Hb ν
      ((B.substLevels fun i => .ofNat (ls.getFin hl i).closedValue).subst σ) t R) :
    NestedRunsAt sig ι P v ρ₁ φ block ρ ϱ Ns₀ E₀ Hb ν ((B.substLevels (ls.getFin hl)).subst σ) t
      R :=
  h.levelEquiv hd ((Term.substLevels_levelEquiv (fun _ => Level.ofNat_closedValue _) B).subst
    (Subst.LevelEquiv.refl σ))

mutual

theorem NestRel.skeletonRuns (hd : sig.Distinct) (hord : sig.LiftsInOrder)
    (hb : ρ₁.BlockShapes block)
    (hbn : ∀ E m, block E = some m → Shape.Motive.next m ≠ .self)
    {n : Nat} {s : Quality} {τ : Nest NestLeaf} {A : Term 0 []} {F : TermRel} :
    NestRel sig ι n (fun m _ => levelRel sig ι m) s τ A F →
      Nest.All (fun x => LeafCongr sig ι x) τ →
      ∀ {ν : Nest Name}, Nest.Rel (SkeletonResultLeaf sig ι P v ρ₁ φ block ϱ Ns₀ E₀ Hb EI) ν τ →
      NestPos sig ι EI ν ν A A →
      ∀ t t', F t t' → ∀ R, NestedRunsAt sig ι P v ρ₁ φ block .zero ϱ Ns₀ E₀ Hb ν A t R
  | .plain _ _, _, _, hν, _, _, _, _, _ => by
    cases hν with
    | plain => exact NestedRunsAt.plain _ _ _
  | .direct (Y := Y) _, _, _, hν, hP, _, _, ht, _ => by
    cases hν with
    | direct hx =>
      cases hP with
      | direct hA => exact hx _ hA _ _ ht _
  | .codata (ls := ls) h hI hA hadm _ _ _ hrec _ hS, hτ, _, hν, hP, t, t', ht, R => by
    subst hA
    cases hν with
    | inst hνs =>
      obtain ⟨_, _, _, ⟨⟩, -, hSP⟩ := hP.inst_inv hd h hI
      cases hτ with
      | inst hτs =>
        obtain ⟨w₁, w₂, hc₁, -, o₁, o₂, hw₁, -, hSo⟩ := ht
        exact NestedRunsAt.inst (n := n) hd hord (fun h0 => (h0 rfl).elim) hb hbn h hI hadm hrec
          fun d p q ς ps₁ Ξ Θ B ψ hpos _ => by
            obtain ⟨SΘ, hΘ, hN⟩ := NestDesRel.skeletonRuns hd hord hb hbn (fun _ => rfl)
              (hpos.substLevels fun i => .ofNat (hI.levelSubst i).closedValue) hS
              (Nesting.ofArgs_rel₃ hτs)
              (Nesting.ofArgs_rel₃ hνs) hSP hSo (ObsEquiv.of_computes hd h hI.toAsMany _ hc₁ hw₁)
              (funext fun _ => funext fun x => (hpos.obsSubst_posSubstLevels _ _ _ x).symm)
              (hpos.nest_substLevels _ _)
            obtain ⟨i, hi⟩ := h.2.2 ▸ Signature.destructorCase_of_mem h.1 h.2.1
              (List.mem_of_getElem? hpos.getElem?_index)
            exact ⟨SΘ, fun _ _ _ _ => False, i, hi, skeleton_telRel hd hI.levels hpos hΘ,
              fun h0 => (h0 rfl).elim, fun ts hts => skeleton_nested hd hI.levels hpos
                (hN ts hts _)⟩
  | .codataProp (ls := ls) h hI hA hadm _ _ hrec _ hS, hτ, _, hν, hP, t, _, ht, R => by
    subst hA
    cases hν with
    | inst hνs =>
      obtain ⟨_, _, _, ⟨⟩, -, hSP⟩ := hP.inst_inv hd h hI
      cases hτ with
      | inst hτs =>
        obtain ⟨o, hSo⟩ := ht
        exact NestedRunsAt.inst (n := n) hd hord (fun h0 => (h0 rfl).elim) hb hbn h hI hadm hrec
          fun d p q ς ps₁ Ξ Θ B ψ hpos _ => by
            obtain ⟨SΘ, hΘ, hN⟩ := NestDesRel.skeletonRuns hd hord hb hbn (fun _ => rfl)
              (hpos.substLevels fun i => .ofNat (hI.levelSubst i).closedValue) hS
              (Nesting.ofArgs_rel₃ hτs)
              (Nesting.ofArgs_rel₃ hνs) hSP hSo (f₁ := t.observation _ _ _ _ _) (.inl rfl)
              (funext fun _ => funext fun x => (hpos.obsSubst_posSubstLevels _ _ _ x).symm)
              (hpos.nest_substLevels _ _)
            obtain ⟨i, hi⟩ := h.2.2 ▸ Signature.destructorCase_of_mem h.1 h.2.1
              (List.mem_of_getElem? hpos.getElem?_index)
            exact ⟨SΘ, fun _ _ _ _ => False, i, hi, skeleton_telRel hd hI.levels hpos hΘ,
              fun h0 => (h0 rfl).elim, fun ts hts => skeleton_nested hd hI.levels hpos
                (hN ts hts _)⟩
  | .data h _ hA .., _, _, hν, _, _, _, _, _
  | .dataProp h _ hA .., _, _, hν, _, _, _, _, _ => by
    subst hA
    cases hν with
    | inst _ => exact NestedRunsAt.data hd h _ _
termination_by structural h _ _ _ _ _ _ _ _ => h

theorem NestDesRel.skeletonRuns (hd : sig.Distinct) (hord : sig.LiftsInOrder)
    (hb : ρ₁.BlockShapes block)
    (hbn : ∀ E m, block E = some m → Shape.Motive.next m ≠ .self)
    {mark : Name → Option NestLeaf} (hm : ∀ D, mark D = none)
    {n : Nat} {s : Quality} {d : Name} {p q ς : Grade} {ps : List Parameter} :
    {Γ : Scope} → {nms : List Name} → {ds : Destructors 0 Γ nms} → {Ξ : Scope} →
      {Θ : Telescope 0 Ξ ps} → {B : Term 0 (Ξ.extend ps.length)} →
      {ψ : ResultOwnership Grade ps.length} → (hpos : ds.Pos d p q ς Ξ Θ B ψ) →
      {ν' : Nesting NestLeaf Γ} → {θ : Subst 0 [] Γ} → {S : ObsRel} →
      NestDesRel sig ι n (fun m _ => levelRel sig ι m) s mark @ν' ds @θ S →
      Nesting.All (fun x => LeafCongr sig ι x) @ν' → {ν : Nesting Name Γ} →
      Nesting.Rel (SkeletonResultLeaf sig ι P v ρ₁ φ block ϱ Ns₀ E₀ Hb EI) @ν @ν' →
      NestDesPos sig ι EI @ν @ν ds @θ @θ → {o₁ o₂ f₁ : Observations} → S o₁ o₂ →
        ObsEquiv sig ι s ds f₁ o₁ →
      ∀ {σ : (e : Scope.Entry) → Var Ξ e → Term 0 (Scope.extend [] e.params.length)},
      (σ = fun _ x => hpos.obsSubst f₁ θ x) → ∀ {νB : Nest Name},
      νB = B.nest (fun _ => none) (Nesting.liftN ps.length (hpos.nesting @ν)) →
      ∃ SΘ, TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain)
          (Θ.subst fun {e} x => σ e x) SΘ ∧
        ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms → ∀ R,
          NestedRunsAt sig ι P v ρ₁ φ block .zero ϱ Ns₀ E₀ Hb νB
            (B.subst (Subst.append (fun {e} x => σ e x) ts.toSubst)) ((f₁ d ps).subst ts.toSubst) R
  | _, _, _, _, _, B, _, .here, _, _, _, .cons (SΘ := SΘ) hν hΘ F hF hκ _ _ _ _ _, _, _, hRel, _,
      _, _, _, hSo, hf₁, _, hσ, _, hνB => by
    subst hσ hνB
    refine ⟨SΘ, hΘ, fun ts hts => ?_⟩
    exact NestRel.skeletonRuns hd hord hb hbn (hF ts hts) .plain
      ((Term.nest_rel₃_of_none hm (Nesting.liftN_rel₃ ps.length hRel) B).cast hν hν)
      (by rw [(Term.nest_rel₃_of_none hm (Nesting.liftN_rel₃ ps.length hRel) B).eq_plain_of_plain
        hν]
          exact .plain) _ _
      ((NestRel.congr_computes (hF ts hts) .plain
        (hf₁.at (.inr fun _ _ _ _ => .rfl) hκ _ _)).2 (hSo.1 ts ts hts))
  | _, _, _, _, _, B, _, .here, _, _, _, .nested (SΘ := SΘ) hνp hΘ F hF hκ _ _ _ _, hAll, ν, hRel,
      hP, _, _, _, hSo, hf₁, _, hσ, _, hνB => by
    subst hσ hνB
    refine ⟨SΘ, hΘ, fun ts hts => ?_⟩
    have hAllB := Term.nest_all (p := fun x : NestLeaf => LeafCongr sig ι x)
      (fun D _ h => nomatch (hm D).symm.trans h) (Nesting.liftN_rel₃ ps.length hAll) B
    have hRelB := Term.nest_rel₃_of_none hm (Nesting.liftN_rel₃ ps.length hRel) B
    refine NestRel.skeletonRuns hd hord hb hbn (hF ts hts) hAllB hRelB ?_ _ _
      ((NestRel.congr_computes (hF ts hts) hAllB (hf₁.at (.inr fun _ _ _ _ => .rfl) hκ _ _)).2
        (hSo.1 ts ts hts))
    cases hP with
    | cons hν₁ _ _ => exact absurd (hRelB.plain_of_plain hν₁) hνp
    | nested hB _ => exact hB _ _ ((TelRel.eqSubst_iff_plain hd hΘ ts ts).1 hts)
  | _, _, _, _, _, _, _, .there (d' := d') (ps' := ps') hp, _, _, _,
      .cons (SΘ := SΘ) (κ := κ) _ hΘ F hF hκ hBresp G hG hresp _, hAll, _, hRel, hP, o₁, o₂, f₁,
      hSo, hf₁, _, hσ, _, hνB => by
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
    refine NestDesRel.skeletonRuns hd hord hb hbn hm hp (hG _ (hEp.left hfo))
      (Nesting.lift_rel₃ hAll) (Nesting.lift_rel₃ hRel) ?_ ((hresp _ _ hfo o₁ o₂).2 hSo.2) hf₁.tail
      hσ hνB
    cases hP with
    | cons _ _ hG' => exact hG' _ _ (AbstractionRel.validEqTerm hd hΘ hF (hEp.left hfo))
    | nested _ hG' => exact hG' _ _
  | _, _, _, _, _, _, _, .there (d' := d') (ps' := ps') hp, _, _, _, .nested hν _ _ _ _ _ _ hG _,
      hAll, _, hRel, hP, _, _, f₁, hSo, hf₁, _, hσ, _, hνB => by
    refine NestDesRel.skeletonRuns hd hord hb hbn hm hp (hG (f₁ d' ps')) (Nesting.lift_rel₃ hAll)
      (Nesting.lift_rel₃ hRel) ?_ hSo.2 hf₁.tail hσ hνB
    cases hP with
    | cons hν₁ _ _ =>
      exact absurd ((Term.nest_rel₃_of_none hm (Nesting.liftN_rel₃ _ hRel) _).plain_of_plain hν₁) hν
    | nested _ hG' => exact hG' _ _
termination_by structural _ _ _ _ _ _ _ _ _ _ _ h _ _ _ _ _ _ _ _ _ _ _ _ _ => h

end

theorem RunsAs.nestedSkeleton (hd : sig.Distinct) (hord : sig.LiftsInOrder)
    (hb : ρ₁.BlockShapes block)
    (hbn : ∀ E m, block E = some m → Shape.Motive.next m ≠ .self)
    {n : Nat} {s : Quality} {τ : Nest NestLeaf} {A : Term 0 []} {F : TermRel}
    (hF : NestRel sig ι n (fun m _ => levelRel sig ι m) s τ A F)
    (hτ : Nest.All (fun x => LeafCongr sig ι x) τ)
    {ν : Nest Name} (hν : Nest.Rel (SkeletonResultLeaf sig ι P v ρ₁ φ block ϱ Ns₀ E₀ Hb EI) ν τ)
    (hP : NestPos sig ι EI ν ν A A)
    {t t' e A' : Term 0 []} (ht : F t t') {mr : Lifting.Result 0}
    (hres : Term.NestedResult sig v ρ₁ φ ν A t e) (hL : Term.Lifts sig v ρ₁ ν t A A' mr)
    {σ : Shape} {π χ : Grade}
    (hsh : A.shape v (Signature.shapes v .oneOne Grade.run sig) block Nesting.plain ν =
      some ⟨.lifting σ, π, χ⟩)
    (hrun : ∃ vA R', Computesι sig ι A' vA ∧ HasRun sig ι P vA R') (hval : ValidTerm₀ sig ι e A')
    (c : Nat) (H : Heap) (hHb : Hb.Extends H) (ϖ : Multiplicity) (H₁ : Heap)
    (hH₁ : H.Extends H₁) :
    ∃ w H₂ tr, Eval P ϖ H₁ (c :: E₀) (Target.nested .zero ϱ σ Ns₀) w H₂ tr ∧ H₁.Extends H₂ ∧
      RunsAs sig ι P H₂ e w A' :=
  NestRel.skeletonRuns hd hord hb hbn hF hτ hν hP t t' ht (fun _ _ _ => False) e A' mr _ hres hL
    hsh hrun hval (TargetRen.shift m₀ 1) (c :: E₀)
    (fun x => ⟨x.addNat 1, rfl, List.getElem?_cons_succ⟩) H (.var 0) hHb
      (fun h0 => (h0 rfl).elim) ϖ H₁ hH₁

end

end Sic.Core
