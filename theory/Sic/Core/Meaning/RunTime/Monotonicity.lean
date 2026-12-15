module

public import Sic.Core.Meaning
public import Sic.Core.Nesting.Relation
import Sic.Core.Meaning.Equality.Properties
import Sic.Core.Meaning.Uniqueness
import Sic.Core.Syntax.Signature
import Sic.Math.Nat

/-!
# Monotonicity of the Relations of Run Time

This module states that the relations of run time of annex 21 of RFC 36 are monotone in the heap:
the relations of the data types read only values that the heap keeps, by induction on their least
fixed points, and those of the codata types are stated in each heap that extends it.
The relation that the graph of the nestings of run time gives a type is monotone in the heap too,
when the relations that the nesting holds are.

ADE have no heap in their target language, so that they have no monotonicity.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

/-! ## Monotone Relations

A relation of run time is monotone in the heap when it keeps its pairs in each heap that extends the
heap, and the relations that the computation, the fields and the constructors build grow with their
parts, from a heap to one that extends it. -/

/-- A relation of run time is monotone in the heap. -/
abbrev RunRel.Monotone (R : RunRel) : Prop :=
  ∀ {H H' : Heap}, H.Extends H' → ∀ {t : Term 0 []} {a : Nat}, R H t a → R H' t a

/-- The relations of run time of the types of a level are monotone in the heap. -/
abbrev RunLevelRel.Monotone (L : RunLevelRel) : Prop :=
  ∀ {v : Term 0 []} {R : RunRel}, L v R → R.Monotone

theorem RunRel.computed_mono {sig : Signature} {ι : Interpretation} {R₁ R₂ : RunRel} {H H' : Heap}
    (h : ∀ v a, R₁ H v a → R₂ H' v a) {t : Term 0 []} {a : Nat} :
    R₁.computed sig ι H t a → R₂.computed sig ι H' t a :=
  fun ⟨v, ht, hv⟩ => ⟨v, ht, h v a hv⟩

theorem DataType.runCtorRel_mono {j g k : Nat} {Δ : Scope} {sig : Signature} {I : Instance j g}
    {D : Name} {T : DataType j g k Δ} {S S' : Constructor j g k Δ → RunFieldsRel} {H H' : Heap}
    (hH : H.Extends H') (h : ∀ c ∈ T.constructors, ∀ ts as, S c H ts as → S' c H' ts as)
    {v : Term 0 []} {a : Nat} : T.runCtorRel sig I D S H v a → T.runCtorRel sig I D S' H' v a :=
  fun ⟨c, hc, i, ts, as, hv, hi, ha, hs⟩ =>
    ⟨c, hc, i, ts, as, hv, hi, hH.getElem? ha, h c hc ts as hs⟩



/-! ## Monotonicity in the Heap

A relation of run time relates a term to an address in each heap that extends a heap in which it
relates them: the relations of the data types read the values of the heap, which every heap that
extends it keeps, by induction on their least fixed points, and those of the codata types relate the
observations in each heap that extends the heap of the closure, which a later heap extends too.
The relation that the graph of the nestings gives a type, which the fields of a telescope read at
their nestings, is monotone when the relations of its positions are.
An observation of a value of a codata type reads the relation of its result in the heap that the
observation gives, which is not the heap of the value, so that the relations of the positions are
compared at each pair of heaps of a relation `K` between heaps, contained in the extension and
reflexive: the extension itself for the monotonicity, and the equality of the heaps for the growth
of the relation with those of the positions. -/

mutual

theorem RunUnivRel.mono {sig : Signature} {ι : Interpretation} {P : Program} {n : Nat}
    (hd : sig.Distinct)
    (ih : ∀ m, m < n → RunLevelRel.Monotone ((levelRel sig ι m).run P)) {v : Term 0 []}
    {R : RunRel} : RunUnivRel sig ι P n (fun m _ => levelRel sig ι m) v R → R.Monotone
  | .univ _ _ => fun _ {_ _} _ => trivial
  | .prop _ _ => fun _ {_ _} _ => trivial
  | .data (decl := decl) _ hqp hl _ _ _ E hE _ S hS hr _ hm _ => fun hH {_ _} h => by
    have hstep : ∀ (K : Heap → Heap → Prop), (∀ {H H' : Heap}, K H H' → H.Extends H') →
        (∀ H, K H H) → ∀ (X Y : RunBlockFamily), X.Respects E → Y.Respects E →
          (∀ D B, E D B B → ∀ H H', K H H' → ∀ t a, X D B (H, t, a) → Y D B (H', t, a)) →
          ∀ T ∈ decl.dataTypes, ∀ c ∈ T.constructors, ∀ A, E T.name A A →
            ∀ H H', K H H' → ∀ ts as, S X c A H ts as → S Y c A H' ts as := by
      intro K hK hKr X Y hX hY hXY T hT c hc A hA H H' hHK ts as hs
      obtain ⟨ls', hl', as', rfl⟩ := hE.inst hl hA
      have hX' := hX.restrict hE.isPer
      have hY' := hY.restrict hE.isPer
      refine (hr Y hY T hT c hc _ hA H' ts as).2 (RunTelRel.mono hd ih hK hKr
        (hS _ hX' T hT c hc ls' hl' as' hA) _ _ (hS _ hY' T hT c hc ls' hl' as' hA)
        (fun _ => Nest.map_rel₃ (fun D' _ H₁ H₂ hH₁ _ _ h B hB' => RunRel.computed_mono
          (fun v a ⟨hB, hx⟩ => ⟨hB, hXY D' B hB H₁ H₂ hH₁ v a hx⟩) (h B hB')) _)
        H H' hHK ts as ((hr X hX T hT c hc _ hA H ts as).1 hs))
    let X : RunBlockFamily := fun D B x => ∀ H', x.1.Extends H' →
      DataType.runBlockRel sig hqp.inst decl.dataTypes E S D B H' x.2.1 x.2.2
    have hX : X.Respects E := fun D B B' hB x => forall_congr' fun H' => imp_congr_right fun _ =>
      Family.lfp_respects D B B' hB (H', x.2.1, x.2.2)
    exact Family.lfp_least hX (fun D B hB x ⟨T, hT, hD, hc⟩ H' hH' =>
      Family.lfp_closed hm D B hB (H', x.2.1, x.2.2) ⟨T, hT, hD, DataType.runCtorRel_mono hH'
        (fun c hc ts as => hstep Heap.Extends id List.prefix_refl X _ hX Family.lfp_respects
          (fun _ _ _ H₁ H₂ hH₁ _ _ h => h H₂ hH₁) T hT c hc B (hD ▸ hB) x.1 H' hH' ts as) hc⟩)
      h _ hH
  | .codata (decl := decl) _ _ hl _ _ _ E hE _ S hS _ _ hm => fun hH {_ _} h => by
    let Y : RunBlockFamily := fun D B x =>
      ∃ H, H.Extends x.1 ∧ CodataType.runBlockRel decl.codataTypes E S D B H x.2.1 x.2.2
    have hY : Y.Respects E := fun D B B' hB x => exists_congr fun H => and_congr_right fun _ =>
      Family.gfp_respects D B B' hB (H, x.2.1, x.2.2)
    refine Family.gfp_greatest hY (fun D B hB x ⟨H₀, hH₀, hx⟩ => ?_) ⟨_, hH, h⟩
    obtain ⟨T, hT, hD, hc⟩ := Family.gfp_consistent hm D B hB (H₀, x.2.1, x.2.2) hx
    subst hD
    obtain ⟨ls', hl', as', rfl⟩ := hE.inst hl hB
    exact ⟨T, hT, rfl, runCorecRel_mono
      (RunDesRel.mono hd ih hH₀ (hS _ Family.gfp_respects T hT ls' hl' as' hB) _ _
        (hS Y hY T hT ls' hl' as' hB)
        (fun _ => Nest.map_rel₃ (fun _ _ H'' _ _ hg B hB =>
          RunRel.computed_mono (fun _ _ h => ⟨H'', List.prefix_refl H'', h⟩) (hg B hB)) _)) hc⟩
termination_by structural h => h

theorem RunTelRel.mono {sig : Signature} {ι : Interpretation} {P : Program} {n : Nat}
    (hd : sig.Distinct) (ih : ∀ m, m < n → RunLevelRel.Monotone ((levelRel sig ι m).run P))
    {K : Heap → Heap → Prop} (hK : ∀ {H H' : Heap}, K H H' → H.Extends H') (hKr : ∀ H, K H H)
    {rs₁ : Nat → Nest RunNestLeaf} {ps : List Parameter} {Θ : Telescope 0 [] ps}
    {S₁ : RunFieldsRel} :
    RunTelRel sig ι P n (fun m _ => levelRel sig ι m) rs₁ Θ S₁ →
      ∀ (rs₂ : Nat → Nest RunNestLeaf) (S₂ : RunFieldsRel),
        RunTelRel sig ι P n (fun m _ => levelRel sig ι m) rs₂ Θ S₂ →
        (∀ i, Nest.Rel (fun x y => ∀ B H H', K H H' → ∀ t a, x B H t a → y B H' t a)
          (rs₁ i) (rs₂ i)) →
        ∀ H H', K H H' → ∀ ts as, S₁ H ts as → S₂ H' ts as
  | .nil, _, _, h', _ => by
    cases h'
    exact fun _ _ _ ts as h => match ts, as, h with
      | .nil, [], _ => trivial
  | .cons hA hF hR _ hG hrs, _, _, h', hRs => by
    cases h' with
    | cons hA' hF' hR' _ hG' _ =>
      cases Computesι.det hd hA hA'
      have hFF := FieldRel.unique hd (levelRel_isPer_lt hd _) hF _ _ hF'
      have hRR := RunFieldRel.congr hd (levelRel_isPer_lt hd _)
        (levelRel_run_unique_lt hd _) hR _ hR'
      exact fun H H' hH => RunFieldsRel.cons_mono
        (fun t a ⟨htt, hr⟩ => ⟨(hFF t t).1 htt,
          fun hp => (hRR H' t a).1 (RunFieldRel.mono hd ih hR (hK hH) (hr hp))⟩)
        fun t _ ⟨htt, _⟩ => RunTelRel.mono hd ih hK hKr (hG t htt) _ _ (hG' t ((hFF t t).1 htt))
          (fun i => hRs (i + 1)) H H' hH
    | nested hrs' _ _ _ _ => exact absurd ((hRs 0).eq_plain.1.2 hrs) hrs'
  | .nested hrs hR _ hG _, _, _, h', hRs => by
    cases h' with
    | cons _ _ _ _ _ hrs' => exact absurd ((hRs 0).eq_plain.1.1 hrs') hrs
    | nested hrs' hR' _ hG' _ =>
      exact fun H H' hH => RunFieldsRel.cons_mono
        (fun t a h hp => RunNestRel.mono hd ih hK hKr hR _ _ hR' (hRs 0) H H' hH t a (h hp))
        fun t _ _ => RunTelRel.mono hd ih hK hKr (hG t) _ _ (hG' t) (fun i => hRs (i + 1)) H H' hH
termination_by structural h _ _ _ _ => h

theorem RunFieldRel.mono {sig : Signature} {ι : Interpretation} {P : Program} {n : Nat}
    (hd : sig.Distinct)
    (ih : ∀ m, m < n → RunLevelRel.Monotone ((levelRel sig ι m).run P)) {v : Term 0 []}
    {R : RunRel} : RunFieldRel sig ι P n (fun m _ => levelRel sig ι m) v R → R.Monotone
  | .univ h => fun hH => RunRel.computed_mono fun _ _ hv => RunUnivRel.mono hd ih h hH hv
  | .univBelow m hm h => fun hH => RunRel.computed_mono fun _ _ hv => ih m hm h hH hv
  | .prop _ => fun _ {_ _} _ => trivial
  | .propBelow _ _ _ => fun _ {_ _} _ => trivial
termination_by structural h => h

theorem RunNestRel.mono {sig : Signature} {ι : Interpretation} {P : Program} {n : Nat}
    (hd : sig.Distinct) (ih : ∀ m, m < n → RunLevelRel.Monotone ((levelRel sig ι m).run P))
    {K : Heap → Heap → Prop} (hK : ∀ {H H' : Heap}, K H H' → H.Extends H') (hKr : ∀ H, K H H)
    {τ₁ : Nest RunNestLeaf} {A : Term 0 []} {R₁ : RunRel} :
    RunNestRel sig ι P n (fun m _ => levelRel sig ι m) τ₁ A R₁ →
      ∀ (τ₂ : Nest RunNestLeaf) (R₂ : RunRel),
        RunNestRel sig ι P n (fun m _ => levelRel sig ι m) τ₂ A R₂ →
        Nest.Rel (fun x y => ∀ B H H', K H H' → ∀ t a, x B H t a → y B H' t a) τ₁ τ₂ →
        ∀ H H', K H H' → ∀ t a, R₁ H t a → R₂ H' t a
  | .plain hA hR, _, _, h', hτ => by
    cases hτ
    cases h' with
    | plain hA' hR' =>
      cases Computesι.det hd hA hA'
      have hRR := RunFieldRel.congr hd (levelRel_isPer_lt hd _)
        (levelRel_run_unique_lt hd _) hR _ hR'
      exact fun _ H' hH t a h => (hRR H' t a).1 (RunFieldRel.mono hd ih hR (hK hH) h)
  | .direct (Y := Y), _, _, h', hτ => by
    cases hτ with
    | direct hr =>
      cases h' with
      | direct => exact hr _
  | .codata h _ _ hA _ hκ _ _ _ hS, _, _, h', hτ => by
    cases hτ with
    | inst hνs =>
      cases h' with
      | codata h' _ _ hA' _ _ _ _ _ hS' =>
        subst hA
        obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.codataInst_unique h h' hA'
        exact fun H _ hH _ _ => RunRel.computed_mono fun _ _ => runCorecRel_mono
          (RunNestDesRel.mono hd ih hK hKr hS _ _ hS' (Nesting.ofArgs_rel₃ hνs) H _ hH)
      | codataProp h' _ _ hA' _ hκ' =>
        subst hA
        obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.codataInst_unique h h' hA'
        exact nomatch hκ.symm.trans hκ'
      | data h' _ _ hA' | dataProp h' _ _ hA' =>
        subst hA
        exact (hd.inst_data_codata h' h hA'.symm).elim
  | .codataProp h _ _ hA _ hκ _ _, _, _, h', hτ => by
    cases hτ with
    | inst hνs =>
      cases h' with
      | codata h' _ _ hA' _ hκ' =>
        subst hA
        obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.codataInst_unique h h' hA'
        exact nomatch hκ.symm.trans hκ'
      | codataProp => exact fun _ _ _ _ _ _ => trivial
      | data h' _ _ hA' | dataProp h' _ _ hA' =>
        subst hA
        exact (hd.inst_data_codata h' h hA'.symm).elim
  | .data h hqp hl hA _ hκ _ E hE _ S hS _ hb _ _, _, _, h', hτ => by
    cases hτ with
    | inst hνs =>
      subst hA
      cases h' with
      | codata h' _ _ hA' | codataProp h' _ _ hA' => exact (hd.inst_data_codata h h' hA').elim
      | dataProp h' _ _ hA' _ hκ' =>
        obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.dataInst_unique h h' hA'
        exact nomatch hκ.symm.trans hκ'
      | data h' _ _ hA' _ _ _ E' hE' hA₀' S' hS' _ _ hm' =>
        obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.dataInst_unique h h' hA'
        exact fun H H' hH _ _ => RunRel.computed_mono fun _ _ hx =>
          Family.lfp_rel (F₁ := DataType.runBlockStep sig hqp.inst _ S)
            (F₂ := DataType.runBlockStep sig hqp.inst _ S') (a := (H, _, _)) (a' := (H', _, _))
            (fun x x' => K x.1 x'.1 ∧ x'.2 = x.2)
            hE.isPer hE'.isPer
            (fun X hX _ _ _ hA => DataType.runBlockStep_congr fun T hT hD c hc =>
              hb X hX T hT c hc _ _ (hD ▸ hA))
            hm' (fun X Y hX hY hXY _ A hA₁ hA₂ x x' ⟨T, hT, hD, hc⟩ ⟨hK', hx'⟩ => by
              obtain ⟨H₁, v₁, a₁⟩ := x
              obtain ⟨H₂, v₂, a₂⟩ := x'
              cases hx'
              subst hD
              obtain ⟨ls', hl', as', rfl⟩ := hE.inst hl hA₁
              exact ⟨T, hT, rfl, DataType.runCtorRel_mono (hK hK') (fun c hc ts as hs =>
                RunTelRel.mono hd ih hK hKr (hS X hX T hT c hc ls' hl' as' hA₁) _ _
                  (hS' Y hY T hT c hc ls' hl' as' hA₂)
                  (Telescope.nestInAt_rel₃ (Nest.marks_rel₃ _ fun D B H₁ H₂ hH₁ t a hx A' hA' =>
                    have ⟨v, hv, hx'⟩ := hx A' hA'
                    ⟨v, hv, hXY D A' (H₁, v, a) (H₂, v, a) hx' ⟨hH₁, rfl⟩⟩)
                    (Nesting.ofArgs_rel₃ hνs) _) H₁ H₂ hK' ts as hs) hc⟩)
            hA₀' hx ⟨hH, rfl⟩
  | .dataProp h _ _ hA _ hκ _, _, _, h', hτ => by
    cases hτ with
    | inst hνs =>
      subst hA
      cases h' with
      | codata h' _ _ hA' | codataProp h' _ _ hA' => exact (hd.inst_data_codata h h' hA').elim
      | data h' _ _ hA' _ hκ' =>
        obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.dataInst_unique h h' hA'
        exact nomatch hκ.symm.trans hκ'
      | dataProp => exact fun _ _ _ _ _ _ => trivial
termination_by structural h _ _ _ _ => h

theorem RunNestDesRel.mono {sig : Signature} {ι : Interpretation} {P : Program} {n : Nat}
    (hd : sig.Distinct) (ih : ∀ m, m < n → RunLevelRel.Monotone ((levelRel sig ι m).run P))
    {K : Heap → Heap → Prop} (hK : ∀ {H H' : Heap}, K H H' → H.Extends H') (hKr : ∀ H, K H H)
    {D : Name} {Γ : Scope} {ν₁ : Nesting RunNestLeaf Γ} {ns : List Name}
    {ds : Destructors 0 Γ ns} {θ : Subst 0 [] Γ} {S₁ : RunObsRel} :
    RunNestDesRel sig ι P n (fun m _ => levelRel sig ι m) D @ν₁ ds @θ S₁ →
      ∀ (ν₂ : Nesting RunNestLeaf Γ) (S₂ : RunObsRel),
        RunNestDesRel sig ι P n (fun m _ => levelRel sig ι m) D @ν₂ ds @θ S₂ →
        Nesting.Rel (fun x y => ∀ B H H', K H H' → ∀ t a, x B H t a → y B H' t a) @ν₁ @ν₂ →
        ∀ H H', K H H' → ∀ o a, S₁ H o a → S₂ H' o a
  | .nil, _, _, h', _ => by cases h'; exact fun _ _ _ _ _ _ => trivial
  | .cons (ps := ps) (B := B) (ψ := ψ) (ς := ς) (SΘ := SΘ) (i := i) hi hν hΘ hRΘ F R hF hR _ hG _
      _, _, _, h', hτ => by
    have ihu : ∀ m, m < n → RunLevelRel.Unique ((levelRel sig ι m).run P) :=
      levelRel_run_unique_lt hd _
    have ihm := levelRel_isPer_lt (ι := ι) hd n
    have hB := Term.nest_rel₃ (Nesting.liftN_rel₃ ps.length hτ) B
    cases h' with
    | cons hi' _ hΘ' hRΘ' F' R' hF' hR' _ hG' _ =>
      obtain rfl := Option.some.inj (hi.symm.trans hi')
      have hEE := AbstractionRel.unique_of_nestRel hd ihm hΘ hF hΘ' hF'
      have hAA := RunAbstractionRel.unique_of_runNestRel (i := i) (ψ := ψ) (ς := ς) hd ihm ihu
        hΘ hRΘ hR hΘ' hRΘ' hR'
      exact fun H H' hH o a ⟨h₁, h₂, h₃⟩ =>
        ⟨(hEE _ _).1 h₁,
          fun hp => (hAA _ H' a).1 fun H₁ hH₁ => h₂ hp H₁ ((hK hH).trans hH₁),
          RunNestDesRel.mono hd ih hK hKr (hG _ h₁) _ _ (hG' _ ((hEE _ _).1 h₁))
            (Nesting.lift_rel₃ hτ) H H' hH o a h₃⟩
    | nested _ hν' => exact absurd (hB.eq_plain.1.2 hν) hν'
  | .nested (ps := ps) (B := B) (SΘ := SΘ) hi hν hΘ hRΘ R hR _ hG _, _, _, h', hτ => by
    have ihu : ∀ m, m < n → RunLevelRel.Unique ((levelRel sig ι m).run P) :=
      levelRel_run_unique_lt hd _
    have ihm := levelRel_isPer_lt (ι := ι) hd n
    have hB := Term.nest_rel₃ (Nesting.liftN_rel₃ ps.length hτ) B
    cases h' with
    | cons _ hν' => exact absurd (hB.eq_plain.1.1 hν') hν
    | nested hi' _ hΘ' hRΘ' R' hR' _ hG' =>
      obtain rfl := Option.some.inj (hi.symm.trans hi')
      have hSS := TelRel.unique hd ihm hΘ _ _ hΘ'
      have hRΘΘ := RunTelRel.congr hd ihm ihu hRΘ _ _ hRΘ' fun _ => .plain
      exact fun H H' hH o a ⟨h₁, h₂⟩ =>
        ⟨fun hp H₁ hH₁ ts bs hts ϖ =>
          have hts₁ := (hRΘΘ _ _ _).2 hts
          have hts' := RunTelRel.fieldsRel hd ihm hRΘ (fun _ => rfl) _ _ hΘ (fun _ => rfl) H₁ _ bs
            hts₁
          have ⟨w, H₂, Rc, he, hw⟩ := h₁ hp H₁ ((hK hH).trans hH₁) ts bs hts₁ ϖ
          ⟨w, H₂, Rc, he, RunNestRel.mono hd ih hK hKr (hR ts hts') _ _
            (hR' ts ((hSS _ _).1 hts')) hB H₂ H₂ (hKr H₂) _ _ hw⟩,
          RunNestDesRel.mono hd ih hK hKr (hG (.sort ⟨.type, .zero⟩)) _ _
            (hG' (.sort ⟨.type, .zero⟩)) (Nesting.lift_rel₃ hτ) H H' hH o a h₂⟩
termination_by structural h _ _ _ _ => h

theorem RunDesRel.mono {sig : Signature} {ι : Interpretation} {P : Program} {n : Nat}
    (hd : sig.Distinct) (ih : ∀ m, m < n → RunLevelRel.Monotone ((levelRel sig ι m).run P))
    {H H' : Heap} (hH : H.Extends H') {D : Name} {rs₁ : Nat → Nest RunNestLeaf}
    {Γ : Scope} {ns : List Name} {ds : Destructors 0 Γ ns} {θ : Subst 0 [] Γ} {S₁ : RunObsRel} :
    RunDesRel sig ι P n (fun m _ => levelRel sig ι m) D rs₁ ds @θ S₁ →
      ∀ (rs₂ : Nat → Nest RunNestLeaf) (S₂ : RunObsRel),
        RunDesRel sig ι P n (fun m _ => levelRel sig ι m) D rs₂ ds @θ S₂ →
        (∀ i, Nest.Rel (fun x y => ∀ B H t a, x B H t a → y B H t a) (rs₁ i) (rs₂ i)) →
        ∀ o a, S₁ H o a → S₂ H' o a
  | .nil, _, _, h', _ => by cases h'; exact fun _ _ _ => trivial
  | .cons (ps := ps) (ψ := ψ) (ς := ς) (SΘ := SΘ) (i := i) hi hΘ hRΘ F R hB hF hR
      _ hG _ hrs _, _, _, h', hRs => by
    have ihu : ∀ m, m < n → RunLevelRel.Unique ((levelRel sig ι m).run P) :=
      levelRel_run_unique_lt hd _
    have ihm := levelRel_isPer_lt (ι := ι) hd n
    cases h' with
    | cons hi' hΘ' hRΘ' F' R' _ hF' hR' _ hG' _ =>
      obtain rfl := Option.some.inj (hi.symm.trans hi')
      have hEE := AbstractionRel.unique_of_fieldRel hd ihm hΘ hB hF hΘ' hF'
      have hAA := RunAbstractionRel.unique_of_runFieldRel (i := i) (ψ := ψ) (ς := ς) hd ihm ihu
        hΘ hRΘ hB hR hΘ' hRΘ' hR'
      exact fun o a ⟨h₁, h₂, h₃⟩ =>
        ⟨(hEE _ _).1 h₁,
          fun hp => (hAA _ H' a).1 fun H'' hH'' => h₂ hp H'' (hH.trans hH''),
          RunDesRel.mono hd ih hH (hG _ h₁) _ _ (hG' _ ((hEE _ _).1 h₁)) (fun i => hRs (i + 1)) o a
            h₃⟩
    | recursive _ hrs' => have h0 := hRs 0; rw [hrs, hrs'] at h0; cases h0
    | nested _ hrs' => have h0 := hRs 0; rw [hrs, hrs'] at h0; cases h0
  | .recursive hi hrs hRΘ _ hR _ hG, _, _, h', hRs => by
    have ihu : ∀ m, m < n → RunLevelRel.Unique ((levelRel sig ι m).run P) :=
      levelRel_run_unique_lt hd _
    cases h' with
    | cons _ _ _ _ _ _ _ _ _ _ _ hrs' => have h0 := hRs 0; rw [hrs, hrs'] at h0; cases h0
    | nested _ hrs' => have h0 := hRs 0; rw [hrs, hrs'] at h0; cases h0
    | recursive hi' hrs' hRΘ' _ hR' _ hG' =>
      obtain rfl := Option.some.inj (hi.symm.trans hi')
      have h0 := hRs 0
      rw [hrs, hrs'] at h0
      cases h0 with
      | direct hr =>
        have hRΘΘ := RunTelRel.congr hd (levelRel_isPer_lt hd _) ihu hRΘ _ _ hRΘ'
          fun _ => .plain
        exact fun o a ⟨h₁, h₂⟩ =>
          ⟨fun hp H'' hH'' ts bs hts ϖ =>
            have hts' := (hRΘΘ _ _ _).2 hts
            have ⟨w, H''', R, he, hw⟩ := h₁ hp H'' (hH.trans hH'') ts bs hts' ϖ
            ⟨w, H''', R, he,
              (hR' ts _ _ hts _ _ _).2 (hr _ _ _ _ ((hR ts _ _ hts' _ _ _).1 hw))⟩,
            RunDesRel.mono hd ih hH (hG (.sort ⟨.type, .zero⟩)) _ _ (hG' (.sort ⟨.type, .zero⟩))
              (fun i => hRs (i + 1)) o a h₂⟩
  | .nested hi hrs hRΘ _ hR _ hG, _, _, h', hRs => by
    have ihu : ∀ m, m < n → RunLevelRel.Unique ((levelRel sig ι m).run P) :=
      levelRel_run_unique_lt hd _
    cases h' with
    | cons _ _ _ _ _ _ _ _ _ _ _ hrs' => have h0 := hRs 0; rw [hrs, hrs'] at h0; cases h0
    | recursive _ hrs' => have h0 := hRs 0; rw [hrs, hrs'] at h0; cases h0
    | nested hi' hrs' hRΘ' _ hR' _ hG' =>
      obtain rfl := Option.some.inj (hi.symm.trans hi')
      have hRΘΘ := RunTelRel.congr hd (levelRel_isPer_lt hd _) ihu hRΘ _ _ hRΘ'
        fun _ => .plain
      -- The result is read at the heap that the observation gives, the same at both sides.
      have hRR := (hRs 0).imp (r' := fun x y _ =>
          ∀ B H₁ H₂, H₁ = H₂ → ∀ t a, x B H₁ t a → y B H₂ t a)
        fun _ _ _ h B H₁ _ e t a hx => e ▸ h B H₁ t a hx
      exact fun o a ⟨h₁, h₂⟩ =>
        ⟨fun hp H'' hH'' ts bs hts ϖ =>
          have hts' := (hRΘΘ _ _ _).2 hts
          have ⟨w, H''', R, he, hw⟩ := h₁ hp H'' (hH.trans hH'') ts bs hts' ϖ
          ⟨w, H''', R, he, RunNestRel.mono hd ih (K := fun H₁ H₂ => H₁ = H₂)
            (fun e => e ▸ List.prefix_refl _) (fun _ => rfl) (hR ts _ _ hts') _ _
            (hR' ts _ _ hts) hRR _ _ rfl _ _ hw⟩,
          RunDesRel.mono hd ih hH (hG (.sort ⟨.type, .zero⟩)) _ _ (hG' (.sort ⟨.type, .zero⟩))
            (fun i => hRs (i + 1)) o a h₂⟩
termination_by structural h _ _ _ _ => h

end



theorem levelRel_run_mono {sig : Signature} {ι : Interpretation} {P : Program}
    (hd : sig.Distinct) (n : Nat) : RunLevelRel.Monotone ((levelRel sig ι n).run P) :=
  have ih : ∀ m, m < n → RunLevelRel.Monotone ((levelRel sig ι m).run P) :=
    fun m _ => levelRel_run_mono hd m
  fun h => RunUnivRel.mono hd ih (levelRel_run_iff.1 h)
termination_by n
decreasing_by all_goals assumption

/-- The hypothesis that the laws of the graphs of the level `n` take. -/
theorem levelRel_run_mono_lt {sig : Signature} {ι : Interpretation} {P : Program}
    (hd : sig.Distinct) (n : Nat) : ∀ m, m < n → RunLevelRel.Monotone ((levelRel sig ι m).run P) :=
  Nat.forall_lt (levelRel_run_mono hd) n

/-! ## Monotonicity at a Nesting

The relation of run time that the graph of the nestings gives a type is monotone in the heap when
the relations of its positions are, the relation `K` being the extension of the heaps. -/

theorem RunNestRel.monotone {sig : Signature} {ι : Interpretation} {P : Program} {n : Nat}
    (hd : sig.Distinct) (ih : ∀ m, m < n → RunLevelRel.Monotone ((levelRel sig ι m).run P))
    {τ : Nest RunNestLeaf} (hτ : Nest.All (fun Y => ∀ B, (Y B).Monotone) τ) {A : Term 0 []}
    {R : RunRel}
    (h : RunNestRel sig ι P n (fun m _ => levelRel sig ι m) τ A R) : R.Monotone :=
  fun {_ _} hH {_ _} hr => RunNestRel.mono hd ih (K := Heap.Extends) id List.prefix_refl h _ _ h
    (hτ.rel₃ fun _ hx => by intro B _ _ hH _ _ h; exact hx B hH h) _ _ hH _ _ hr

/-- The monotonicity in the heap of the relations of run time that `rt(U_n)[λ]` gives.
RFC: `\mathsf{ext}_{\circledR\lambda}` -/
theorem levelRel_runNest_mono {sig : Signature} {ι : Interpretation} {P : Program} {n : Nat}
    {τ : Nest RunNestLeaf} {A : Term 0 []} {R : RunRel} (hd : sig.Distinct)
    (h : RunNestRel sig ι P n (fun m _ => levelRel sig ι m) τ A R)
    (hτ : Nest.All (fun Y => ∀ B, (Y B).Monotone) τ) : R.Monotone :=
  RunNestRel.monotone hd (levelRel_run_mono_lt hd _) hτ h

end Sic.Core
