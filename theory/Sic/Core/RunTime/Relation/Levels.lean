module

public import Sic.Core.Nesting.Relation
public import Sic.Core.RunTime.Relation
import Sic.Core.Meaning.Equality.Properties
import Sic.Core.Meaning.Levels
import Sic.Core.Meaning.Uniqueness
import Sic.Core.Syntax.Signature

/-!
# Levels of the Relation of Run Time

This module states that the relation of run time of annex 22 of RFC 36 reads the levels of its type
and of its term by their values, as the meaning does.

ADE have levels as terms, and no counterpart is needed there.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

/-! ## Types Equal up to the Values of Their Levels

Two types that differ only by levels of the same values compute to canonical types that differ in
the same way, which the graph of run time does not tell apart, so that a term related to an address
at one is related to it at the other, and so are the arguments of two telescopes that differ in the
same way. -/

theorem RunsAs.levelEquiv {sig : Signature} {ι : Interpretation} {P : Program} {H : Heap}
    {t : Term 0 []} {a : Nat} {A A' : Term 0 []} (hd : sig.Distinct)
    (hAA : Term.LevelEquiv A A') : RunsAs sig ι P H t a A → RunsAs sig ι P H t a A'
  | ⟨_, hA, h⟩ => by
    obtain ⟨v', hA', hv⟩ := Computes.levelEquiv hd.interpret hA hAA
    rcases h with hp | ⟨R, hR, ht⟩
    · exact ⟨v', hA', .inl (hp.levelEquiv hd hv)⟩
    · exact ⟨v', hA', .inr ⟨R, hR.levelEquiv hd hv, ht⟩⟩

theorem RunsAsArgs.levelEquiv {sig : Signature} {ι : Interpretation} {P : Program} {H : Heap}
    (hd : sig.Distinct) : {ps : List Parameter} → {g : Nat → Grade} → {ts : Args 0 [] ps} →
    {bs : List Nat} →
    {Θ Θ' : Telescope 0 [] ps} → Telescope.LevelEquiv Θ Θ' → RunsAsArgs sig ι P H g ts bs Θ →
      RunsAsArgs sig ι P H g ts bs Θ'
  | [], _, .nil, [], .nil, .nil, .nil, h => h
  | _ :: _, _, .cons _ _, _ :: _, .cons _ _ _ _, .cons _ _ _ _, .cons _ _ hA hΘ, h => by
    obtain ⟨ht, hts⟩ := h
    exact ⟨fun hp => (ht hp).levelEquiv hd hA,
      RunsAsArgs.levelEquiv hd (hΘ.subst₀ (Subst₀.LevelEquiv.single (Term.LevelEquiv.refl _))) hts⟩

/-! ## Terms Equal up to the Values of Their Levels

A term whose levels change for equal ones is related to the same addresses, by mutual recursion on
the graph of run time, level by level, as its monotonicity in the heap is proved, since the
canonical term that it computes changes in the same way, and the relations of its type read its
levels only through the equality of the terms of its fields and of its observations, which the
meaning proves to read them by their values.
The relations of the data types relate it by induction on their least fixed points, which relate the
terms that a related term equals up to its levels, and those of the codata types by the consistency
of the relations of the terms that a related term equals up to its levels.
The rest of a telescope, and the destructors after a destructor, given for the term of the first
field or for the observation by the first destructor, have relations of run time at the term whose
levels change, which those at the term itself are, by the relation of run time of the types up to
their levels. -/

/-- A relation of run time relates a term whose levels change for equal ones to the same addresses.
-/
abbrev RunRel.LevelInvariant (R : RunRel) : Prop :=
  ∀ {H : Heap} {t t' : Term 0 []} {a : Nat}, R H t a → Term.LevelEquiv t t' → R H t' a

/-- The relations of run time of the types of a level relate a term whose levels change for equal
ones to the same addresses. -/
abbrev RunLevelRel.LevelInvariant (L : RunLevelRel) : Prop :=
  ∀ {v : Term 0 []} {R : RunRel}, L v R → R.LevelInvariant

theorem RunRel.computed_levelEquiv {sig : Signature} {ι : Interpretation} {R₁ R₂ : RunRel}
    {H : Heap} (hd : sig.Distinct) (h : ∀ v v' a, R₁ H v a → Term.LevelEquiv v v' → R₂ H v' a)
    {t t' : Term 0 []} {a : Nat} :
    R₁.computed sig ι H t a → Term.LevelEquiv t t' → R₂.computed sig ι H t' a :=
  fun ⟨_, hc, hv⟩ ht =>
    have ⟨v', hc', hvv⟩ := Computes.levelEquiv hd.interpret hc ht
    ⟨v', hc', h _ _ a hv hvv⟩

theorem RunFieldsRel.cons_levelEquiv {F F' : RunRel} {G G' : Term 0 [] → RunFieldsRel} {H : Heap}
    (hF : ∀ t t' a, F H t a → Term.LevelEquiv t t' → F' H t' a)
    (hG : ∀ t t' a, F H t a → Term.LevelEquiv t t' → ∀ ts ts' as, G t H ts as →
      Terms.LevelEquiv ts ts' → G' t' H ts' as) :
    ∀ ts ts' as, RunFieldsRel.cons F G H ts as → Terms.LevelEquiv ts ts' →
      RunFieldsRel.cons F' G' H ts' as
  | .cons t ts, .cons t' ts', a :: as, ⟨h₁, h₂⟩, .cons ht hts =>
    ⟨hF t t' a h₁ ht, hG t t' a h₁ ht ts ts' as h₂ hts⟩

theorem RunAbstractionRel.levelEquiv {P : Program} {ps : List Parameter} {i : Nat}
    {ψ : ResultOwnership Grade ps.length} {ς : Grade} {SΘ : RunFieldsRel}
    {F : Terms 0 [] → RunRel}
    (hF : ∀ H (ts : Args 0 [] ps) bs, SΘ H ts.terms bs → (F ts.terms).LevelInvariant)
    {f f' : Term 0 (Scope.extend [] ps.length)} {H : Heap} {a : Nat}
    (h : RunAbstractionRel P i ψ ς SΘ F f H a) (hf : Term.LevelEquiv f f') :
    RunAbstractionRel P i ψ ς SΘ F f' H a :=
  fun H₁ hH ts bs hts ϖ =>
    have ⟨w, H₂, R, he, hr⟩ := h H₁ hH ts bs hts ϖ
    ⟨w, H₂, R, he, hF H₁ ts bs hts hr (hf.subst (Subst.LevelEquiv.refl _))⟩

mutual

theorem RunUnivRel.rel_levelEquiv {sig : Signature} {ι : Interpretation} {P : Program} {n : Nat}
    (hd : sig.Distinct) (ih : ∀ m, m < n → RunLevelRel.LevelInvariant ((levelRel sig ι m).run P))
    {v : Term 0 []} {R : RunRel} :
    RunUnivRel sig ι P n (fun m _ => levelRel sig ι m) v R → R.LevelInvariant
  | .univ _ _ => fun _ _ => trivial
  | .prop _ _ => fun _ _ => trivial
  | .data (decl := decl) _ hqp hl _ _ _ E hE _ S hS _ _ hm _ => fun h ht => by
    let X : RunBlockFamily := fun D A x => ∀ w', Term.LevelEquiv x.2.1 w' →
      DataType.runBlockRel sig hqp.inst decl.dataTypes E S D A x.1 w' x.2.2
    have hX : X.Respects E := fun D A A' hA x => forall_congr' fun w' => imp_congr_right fun _ =>
      Family.lfp_respects D A A' hA (x.1, w', x.2.2)
    refine Family.lfp_least hX ?_ h _ ht
    intro D A hA ⟨H, w, a⟩ hF w' hw'
    obtain ⟨T, hT, rfl, c, hc, i, ts, as, hw, hi, ha, hs⟩ := hF
    obtain ⟨_, _, _, _, _, rfl⟩ := hw
    obtain ⟨ls', hl', as', rfl⟩ := hE.inst hl hA
    cases hw' with
    | ctor _ _ _ _ _ _ hts =>
      exact Family.lfp_closed hm T.name _ hA _ ⟨T, hT, rfl, c, hc, i, _, as,
        ⟨_, _, _, _, _, rfl⟩, hi, ha,
        RunTelRel.rel_levelEquiv hd ih (hS X hX T hT c hc ls' hl' as' hA) _ _
          (hS _ Family.lfp_respects T hT c hc ls' hl' as' hA)
          (fun _ => Nest.map_rel₃
            (r := fun (x y _ : RunNestLeaf) => ∀ B H t t' a, x B H t a → Term.LevelEquiv t t' →
              y B H t' a) (f := X.leaf sig ι)
            (g := RunBlockFamily.leaf sig ι
              (Family.lfp E (DataType.runBlockStep sig hqp.inst decl.dataTypes S)))
            (fun _ _ _ _ _ _ h ht B hB =>
              RunRel.computed_levelEquiv hd (fun _ _ _ h hv => h _ hv) (h B hB) ht) _)
          (fun _ => Nest.map_rel₃
            (r := fun (x y _ : RunNestLeaf) => ∀ B B', Term.LevelEquiv B B' → x B = y B')
            (fun D _ _ hB => RunBlockFamily.leaf_levelEquiv _ D hB) _)
          H _ _ as hs hts⟩
  | .codata (decl := decl) _ _ hl _ _ _ E hE _ S hS _ _ hm => fun h ht => by
    let Y : RunBlockFamily := fun D A x => ∃ w, Term.LevelEquiv w x.2.1 ∧
      CodataType.runBlockRel decl.codataTypes E S D A x.1 w x.2.2
    have hY : Y.Respects E := fun D A A' hA x => exists_congr fun w => and_congr_right fun _ =>
      Family.gfp_respects D A A' hA (x.1, w, x.2.2)
    refine Family.gfp_greatest hY ?_ ⟨_, ht, h⟩
    intro D A hA ⟨H, w', a⟩ ⟨w, hww, hw⟩
    obtain ⟨T, hT, rfl, hc⟩ := Family.gfp_consistent hm D A hA (H, w, a) hw
    obtain ⟨ls', hl', as', rfl⟩ := hE.inst hl hA
    obtain ⟨o, ⟨r, qs, ls, ps, Δ, as, ss, Ss, gs, rfl, rfl⟩, ho⟩ := hc
    cases hww with
    | corec _ _ _ _ hl₁ has hss hSs hgs =>
      refine ⟨T, hT, rfl, _, ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩,
        RunDesRel.rel_levelEquiv hd ih (hS _ Family.gfp_respects T hT ls' hl' as' hA) _ _
          (hS Y hY T hT ls' hl' as' hA)
          (fun _ => Nest.map_rel₃ (fun _ _ _ _ _ _ h ht B hB => RunRel.computed_levelEquiv hd
            (fun _ _ _ h hv => ⟨_, hv, h⟩) (h B hB) ht) _)
          (fun _ => Nest.map_rel₃
            (r := fun (x y _ : RunNestLeaf) => ∀ B B', Term.LevelEquiv B B' → x B = y B')
            (fun D _ _ hB => RunBlockFamily.leaf_levelEquiv _ D hB) _)
          H _ _ a ho fun d _ => ?_⟩
      exact .obs _ _ _ d hl₁ (has.rename _)
        (Term.LevelEquiv.rename _ (.corec _ _ _ _ hl₁ has hss hSs hgs))
        (Terms.LevelEquiv.refl _)

theorem RunTelRel.rel_levelEquiv {sig : Signature} {ι : Interpretation} {P : Program} {n : Nat}
    (hd : sig.Distinct) (ih : ∀ m, m < n → RunLevelRel.LevelInvariant ((levelRel sig ι m).run P))
    {rs₁ : Nat → Nest RunNestLeaf} {ps : List Parameter} {Θ : Telescope 0 [] ps}
    {S₁ : RunFieldsRel} :
    RunTelRel sig ι P n (fun m _ => levelRel sig ι m) rs₁ Θ S₁ →
      ∀ (rs₂ : Nat → Nest RunNestLeaf) (S₂ : RunFieldsRel),
        RunTelRel sig ι P n (fun m _ => levelRel sig ι m) rs₂ Θ S₂ →
        (∀ i, Nest.Rel (fun x y => ∀ B H t t' a, x B H t a → Term.LevelEquiv t t' → y B H t' a)
          (rs₁ i) (rs₂ i)) →
        (∀ i, Nest.Rel (fun x y => ∀ B B', Term.LevelEquiv B B' → x B = y B') (rs₂ i) (rs₂ i)) →
        ∀ H ts ts' as, S₁ H ts as → Terms.LevelEquiv ts ts' → S₂ H ts' as
  | .nil, _, _, h', _, _ => by
    cases h'
    exact fun _ ts ts' as h hts => match ts, ts', as, h, hts with
      | .nil, .nil, [], _, _ => trivial
  | .cons hA hF hR _ hG hrs, _, _, h', hRs, hinv => by
    cases h' with
    | cons hA' hF' hR' _ hG' _ =>
      cases Computesι.det hd hA hA'
      have ihm := levelRel_isPer_lt (ι := ι) hd n
      have hFF := FieldRel.unique hd ihm hF _ _ hF'
      have hRR := RunFieldRel.congr hd ihm (levelRel_run_unique_lt hd _) hR _ hR'
      have hFt := fun t t' htt (ht : Term.LevelEquiv t t') =>
        (hFF t' t').1
          (FieldRel.rel_levelEquiv hd (levelRel_levelInvariant_lt hd _) hF htt ht ht)
      exact fun H => RunFieldsRel.cons_levelEquiv
        (fun t t' a ⟨htt, hr⟩ ht => ⟨hFt t t' htt ht,
          fun hp => (hRR H t' a).1 (RunFieldRel.rel_levelEquiv hd ih hR (hr hp) ht)⟩)
        fun t t' _ ⟨htt, _⟩ ht => RunTelRel.rel_levelEquiv hd ih (hG t htt) _ _
          (RunTelRel.levelEquiv hd (levelRel_levelInvariant_lt hd _)
            (hG' t' (hFt t t' htt ht))
            ((Telescope.LevelEquiv.refl _).subst₀ (Subst₀.LevelEquiv.single ht.symm))
            (fun i => hinv (i + 1)))
          (fun i => hRs (i + 1)) (fun i => hinv (i + 1)) H
    | nested hrs' _ _ _ _ => exact absurd ((hRs 0).eq_plain.1.2 hrs) hrs'
  | .nested hrs hR _ hG _, _, _, h', hRs, hinv => by
    cases h' with
    | cons _ _ _ _ _ hrs' => exact absurd ((hRs 0).eq_plain.1.1 hrs') hrs
    | nested hrs' hR' _ hG' _ =>
      exact fun H => RunFieldsRel.cons_levelEquiv
        (fun t t' a h ht hp =>
          RunNestRel.rel_levelEquiv hd ih hR _ _ hR' (hRs 0) (hinv 0) H t t' a (h hp) ht)
        fun t _ _ _ _ => RunTelRel.rel_levelEquiv hd ih (hG t) _ _ (hG' t)
          (fun i => hRs (i + 1)) (fun i => hinv (i + 1)) H
termination_by structural h _ _ _ _ => h

theorem RunNestRel.rel_levelEquiv {sig : Signature} {ι : Interpretation} {P : Program} {n : Nat}
    (hd : sig.Distinct) (ih : ∀ m, m < n → RunLevelRel.LevelInvariant ((levelRel sig ι m).run P))
    {τ₁ : Nest RunNestLeaf} {A : Term 0 []} {R₁ : RunRel} :
    RunNestRel sig ι P n (fun m _ => levelRel sig ι m) τ₁ A R₁ →
      ∀ (τ₂ : Nest RunNestLeaf) (R₂ : RunRel),
        RunNestRel sig ι P n (fun m _ => levelRel sig ι m) τ₂ A R₂ →
        Nest.Rel (fun x y => ∀ B H t t' a, x B H t a → Term.LevelEquiv t t' → y B H t' a) τ₁ τ₂ →
        Nest.Rel (fun x y => ∀ B B', Term.LevelEquiv B B' → x B = y B') τ₂ τ₂ →
        ∀ H t t' a, R₁ H t a → Term.LevelEquiv t t' → R₂ H t' a
  | .plain hA hR, _, _, h', hτ, _ => by
    cases hτ
    cases h' with
    | plain hA' hR' =>
      cases Computesι.det hd hA hA'
      have hRR := RunFieldRel.congr hd (levelRel_isPer_lt hd _)
        (levelRel_run_unique_lt hd _) hR _ hR'
      exact fun H t t' a h ht => (hRR H t' a).1 (RunFieldRel.rel_levelEquiv hd ih hR h ht)
  | .direct (Y := Y), _, _, h', hτ, _ => by
    cases hτ with
    | direct hr =>
      cases h' with
      | direct => exact hr _
  | .codata hD _ _ hA _ hκ _ _ _ hS, _, _, h', hτ, hinv => by
    cases hτ with
    | inst hνs =>
      cases hinv
      rename_i hνs₂
      cases h' with
      | codata hD' _ _ hA' _ _ _ _ _ hS' =>
        subst hA
        obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.codataInst_unique hD hD' hA'
        refine fun H _ _ _ => RunRel.computed_levelEquiv hd fun v v' a hv hvv => ?_
        obtain ⟨o, ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩, ho⟩ := hv
        cases hvv with
        | corec _ _ _ _ hl has hss hSs hgs =>
          refine ⟨_, ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩,
            RunNestDesRel.rel_levelEquiv hd ih hS _ _ hS' (Nesting.ofArgs_rel₃ hνs)
              (Nesting.ofArgs_rel₃ hνs₂) H _ _ a ho
              fun d _ => ?_⟩
          exact .obs _ _ _ d hl (has.rename _)
            (Term.LevelEquiv.rename _ (.corec _ _ _ _ hl has hss hSs hgs)) (Terms.LevelEquiv.refl _)
      | codataProp hD' _ _ hA' _ hκ' =>
        subst hA
        obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.codataInst_unique hD hD' hA'
        exact nomatch hκ.symm.trans hκ'
      | data hD' _ _ hA' | dataProp hD' _ _ hA' =>
        subst hA
        exact (hd.inst_data_codata hD' hD hA'.symm).elim
  | .codataProp hD _ _ hA _ hκ _ _, _, _, h', hτ, _ => by
    cases hτ with
    | inst hνs =>
      cases h' with
      | codata hD' _ _ hA' _ hκ' =>
        subst hA
        obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.codataInst_unique hD hD' hA'
        exact nomatch hκ.symm.trans hκ'
      | codataProp => exact fun _ _ _ _ _ _ => trivial
      | data hD' _ _ hA' | dataProp hD' _ _ hA' =>
        subst hA
        exact (hd.inst_data_codata hD' hD hA'.symm).elim
  | .data hD hqp hl hA _ hκ _ E hE _ S hS _ hb _ _, _, _, h', hτ, hinv => by
    cases hτ with
    | inst hνs =>
      cases hinv
      rename_i hνs₂
      subst hA
      cases h' with
      | codata hD' _ _ hA' | codataProp hD' _ _ hA' =>
        exact (hd.inst_data_codata hD hD' hA').elim
      | dataProp hD' _ _ hA' _ hκ' =>
        obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.dataInst_unique hD hD' hA'
        exact nomatch hκ.symm.trans hκ'
      | data hD' _ _ hA' _ _ _ E' hE' hA₀' S' hS' _ _ hm' =>
        obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.dataInst_unique hD hD' hA'
        exact fun H _ _ _ => RunRel.computed_levelEquiv hd fun v v' a hv hvv =>
          Family.lfp_rel (F₁ := DataType.runBlockStep sig hqp.inst _ S)
            (F₂ := DataType.runBlockStep sig hqp.inst _ S') (a := (H, v, a)) (a' := (H, v', a))
            (fun x x' => x'.1 = x.1 ∧ Term.LevelEquiv x.2.1 x'.2.1 ∧ x'.2.2 = x.2.2)
            hE.isPer hE'.isPer
            (fun X hX _ _ _ hA => DataType.runBlockStep_congr fun T hT hD c hc =>
              hb X hX T hT c hc _ _ (hD ▸ hA))
            hm' (fun X Y hX hY hXY _ A hA₁ hA₂ x x' ⟨T, hT, hD, c, hc, i, ts, as, hw, hi, ha, hs⟩
                ⟨hH, hww, ha'⟩ => by
              obtain ⟨H₁, w, a₁⟩ := x
              obtain ⟨H₂, w', a₂⟩ := x'
              obtain ⟨rfl, rfl⟩ : H₂ = H₁ ∧ a₂ = a₁ := ⟨hH, ha'⟩
              subst hD
              obtain ⟨_, _, _, _, _, rfl⟩ := hw
              obtain ⟨ls', hl', as', rfl⟩ := hE.inst hl hA₁
              cases hww with
              | ctor _ _ _ _ _ _ hts =>
                exact ⟨T, hT, rfl, c, hc, i, _, as, ⟨_, _, _, _, _, rfl⟩, hi, ha,
                  RunTelRel.rel_levelEquiv hd ih (hS X hX T hT c hc ls' hl' as' hA₁) _ _
                    (hS' Y hY T hT c hc ls' hl' as' hA₂)
                    (Telescope.nestInAt_rel₃ (Nest.marks_rel₃ _ fun D B H t t' a hx ht A' hA' =>
                      RunRel.computed_levelEquiv hd (fun v v' a hv hvv =>
                        hXY D A' (H, v, a) (H, v', a) hv ⟨rfl, hvv, rfl⟩) (hx A' hA') ht)
                      (Nesting.ofArgs_rel₃ hνs) _)
                    (Telescope.nestInAt_rel₃ (Nest.marks_rel₃ _ fun D _ _ hB =>
                      RunBlockFamily.leaf_levelEquiv Y D hB) (Nesting.ofArgs_rel₃ hνs₂) _)
                    _ _ _ as hs hts⟩)
            hA₀' hv ⟨rfl, hvv, rfl⟩
  | .dataProp hD _ _ hA _ hκ _, _, _, h', hτ, _ => by
    cases hτ with
    | inst hνs =>
      subst hA
      cases h' with
      | codata hD' _ _ hA' | codataProp hD' _ _ hA' =>
        exact (hd.inst_data_codata hD hD' hA').elim
      | data hD' _ _ hA' _ hκ' =>
        obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.dataInst_unique hD hD' hA'
        exact nomatch hκ.symm.trans hκ'
      | dataProp => exact fun _ _ _ _ _ _ => trivial
termination_by structural h _ _ _ _ => h

theorem RunNestDesRel.rel_levelEquiv {sig : Signature} {ι : Interpretation} {P : Program}
    {n : Nat} (hd : sig.Distinct)
    (ih : ∀ m, m < n → RunLevelRel.LevelInvariant ((levelRel sig ι m).run P)) {D : Name}
    {Γ : Scope} {ν₁ : Nesting RunNestLeaf Γ} {ns : List Name} {ds : Destructors 0 Γ ns}
    {θ : Subst 0 [] Γ} {S₁ : RunObsRel} :
    RunNestDesRel sig ι P n (fun m _ => levelRel sig ι m) D @ν₁ ds @θ S₁ →
      ∀ (ν₂ : Nesting RunNestLeaf Γ) (S₂ : RunObsRel),
        RunNestDesRel sig ι P n (fun m _ => levelRel sig ι m) D @ν₂ ds @θ S₂ →
        Nesting.Rel (fun x y => ∀ B H t t' a, x B H t a → Term.LevelEquiv t t' → y B H t' a)
          @ν₁ @ν₂ →
        Nesting.Rel (fun x y => ∀ B B', Term.LevelEquiv B B' → x B = y B') @ν₂ @ν₂ →
        ∀ H o o' a, S₁ H o a → (∀ d ps, Term.LevelEquiv (o d ps) (o' d ps)) → S₂ H o' a
  | .nil, _, _, h', _, _ => by cases h'; exact fun _ _ _ _ _ _ => trivial
  | .cons (d := d) (ps := ps) (B := B) (ψ := ψ) (ς := ς) (SΘ := SΘ) (RΘ := RΘ) (i := i) hi hν hΘ
      hRΘ F R hF hR _ hG _ _, _, _, h', hRs, hinv => by
    have ihu : ∀ m, m < n → RunLevelRel.Unique ((levelRel sig ι m).run P) :=
      levelRel_run_unique_lt hd _
    have ihm := levelRel_isPer_lt (ι := ι) hd n
    have hSΘp := TelRel.isPer hd ihm (fun _ => .plain) hΘ
    have hB := Term.nest_rel₃ (Nesting.liftN_rel₃ ps.length hRs) B
    cases h' with
    | cons hi' _ hΘ' hRΘ' F' R' hF' hR' _ hG' _ =>
      obtain rfl := Option.some.inj (hi.symm.trans hi')
      have hEE := AbstractionRel.unique_of_nestRel hd ihm hΘ hF hΘ' hF'
      have hE : ∀ f f', AbstractionRel (ps := ps) SΘ F f f → Term.LevelEquiv f f' →
          AbstractionRel (ps := ps) SΘ F f' f' :=
        fun _ _ h ef ts us hts =>
          have hts' := hSΘp.left hts
          NestRel.rel_levelEquiv hd (levelRel_levelInvariant_lt hd _) (hF ts hts')
            _ _ _ (hF ts hts') .plain (h ts us hts) (ef.subst (Subst.LevelEquiv.refl _))
            (ef.subst (Subst.LevelEquiv.refl _))
      have hfields : ∀ H (ts : Args 0 [] ps) bs, RΘ H ts.terms bs → SΘ ts.terms ts.terms :=
        fun H ts bs hts =>
          RunTelRel.fieldsRel hd ihm hRΘ (fun _ => rfl) _ _ hΘ (fun _ => rfl) H _ bs hts
      have hAA := RunAbstractionRel.unique_of_runNestRel (i := i) (ψ := ψ) (ς := ς) hd ihm ihu
        hΘ hRΘ hR hΘ' hRΘ' hR'
      have hRinv : ∀ H (ts : Args 0 [] ps) bs, RΘ H ts.terms bs → (R ts.terms).LevelInvariant :=
        fun H ts bs hts =>
          have hts' := hfields H ts bs hts
          fun h ht => RunNestRel.rel_levelEquiv hd ih (hR ts hts') _ _ (hR ts hts') .plain .plain
            _ _ _ _ h ht
      exact fun H o o' a ⟨h₁, h₂, h₃⟩ e =>
        have h₁' := hE _ _ h₁ (e d ps)
        ⟨(hEE _ _).1 h₁', fun hp => (hAA _ H a).1 ((h₂ hp).levelEquiv hRinv (e d ps)),
          RunNestDesRel.rel_levelEquiv hd ih (hG _ h₁) _ _
            (RunNestDesRel.levelEquiv hd (levelRel_levelInvariant_lt hd _)
              (hG' _ ((hEE _ _).1 h₁')) (Destructors.LevelEquiv.refl _)
              (Subst.LevelEquiv.snoc (Subst.LevelEquiv.refl θ) (e d ps).symm)
              (Nesting.lift_rel₃ hinv))
            (Nesting.lift_rel₃ hRs) (Nesting.lift_rel₃ hinv) H o o' a h₃ e⟩
    | nested _ hν' => exact absurd (hB.eq_plain.1.2 hν) hν'
  | .nested (d := d) (ps := ps) (B := B) (SΘ := SΘ) (RΘ := RΘ) hi hν hΘ hRΘ R hR _ hG _, _, _, h',
      hRs, hinv => by
    have ihu : ∀ m, m < n → RunLevelRel.Unique ((levelRel sig ι m).run P) :=
      levelRel_run_unique_lt hd _
    have ihm := levelRel_isPer_lt (ι := ι) hd n
    have hB := Term.nest_rel₃ (Nesting.liftN_rel₃ ps.length hRs) B
    have hBi := Term.nest_rel₃ (Nesting.liftN_rel₃ ps.length hinv) B
    cases h' with
    | cons _ hν' => exact absurd (hB.eq_plain.1.1 hν') hν
    | nested hi' _ hΘ' hRΘ' R' hR' _ hG' =>
      obtain rfl := Option.some.inj (hi.symm.trans hi')
      have hSS := TelRel.unique hd ihm hΘ _ _ hΘ'
      have hRΘΘ := RunTelRel.congr hd ihm ihu hRΘ _ _ hRΘ' fun _ => .plain
      have hfields : ∀ H (ts : Args 0 [] ps) bs, RΘ H ts.terms bs → SΘ ts.terms ts.terms :=
        fun H ts bs hts =>
          RunTelRel.fieldsRel hd ihm hRΘ (fun _ => rfl) _ _ hΘ (fun _ => rfl) H _ bs hts
      exact fun H o o' a ⟨h₁, h₂⟩ e =>
        ⟨fun hp H₁ hH₁ ts bs hts ϖ =>
          have hts' := (hRΘΘ _ _ _).2 hts
          have htt := hfields _ ts bs hts'
          have ⟨w, H₂, Rr, he, hw⟩ := h₁ hp H₁ hH₁ ts bs hts' ϖ
          ⟨w, H₂, Rr, he, RunNestRel.rel_levelEquiv hd ih (hR ts htt) _ _
            (hR' ts ((hSS _ _).1 htt)) hB hBi _ _ _ _ hw
              ((e d ps).subst (Subst.LevelEquiv.refl _))⟩,
          RunNestDesRel.rel_levelEquiv hd ih (hG (.sort ⟨.type, .zero⟩)) _ _
            (hG' (.sort ⟨.type, .zero⟩)) (Nesting.lift_rel₃ hRs) (Nesting.lift_rel₃ hinv) H o o' a
            h₂ e⟩
termination_by structural h _ _ _ _ => h

theorem RunDesRel.rel_levelEquiv {sig : Signature} {ι : Interpretation} {P : Program} {n : Nat}
    (hd : sig.Distinct) (ih : ∀ m, m < n → RunLevelRel.LevelInvariant ((levelRel sig ι m).run P))
    {D : Name} {rs₁ : Nat → Nest RunNestLeaf} {Γ : Scope} {ns : List Name}
    {ds : Destructors 0 Γ ns} {θ : Subst 0 [] Γ} {S₁ : RunObsRel} :
    RunDesRel sig ι P n (fun m _ => levelRel sig ι m) D rs₁ ds @θ S₁ →
      ∀ (rs₂ : Nat → Nest RunNestLeaf) (S₂ : RunObsRel),
        RunDesRel sig ι P n (fun m _ => levelRel sig ι m) D rs₂ ds @θ S₂ →
        (∀ i, Nest.Rel (fun x y => ∀ B H t t' a, x B H t a → Term.LevelEquiv t t' → y B H t' a)
          (rs₁ i) (rs₂ i)) →
        (∀ i, Nest.Rel (fun x y => ∀ B B', Term.LevelEquiv B B' → x B = y B') (rs₂ i) (rs₂ i)) →
        ∀ H o o' a, S₁ H o a → (∀ d ps, Term.LevelEquiv (o d ps) (o' d ps)) → S₂ H o' a
  | .nil, _, _, h', _, _ => by cases h'; exact fun _ _ _ _ _ _ => trivial
  | .cons (d := d) (ps := ps) (ψ := ψ) (ς := ς) (SΘ := SΘ) (RΘ := RΘ) (i := i) hi hΘ hRΘ F R hB
      hF hR _ hG _ hrs _, _, _, h', hRs, hinv => by
    have ihu : ∀ m, m < n → RunLevelRel.Unique ((levelRel sig ι m).run P) :=
      levelRel_run_unique_lt hd _
    have ihm := levelRel_isPer_lt (ι := ι) hd n
    have hSΘp := TelRel.isPer hd ihm (fun _ => .plain) hΘ
    cases h' with
    | cons hi' hΘ' hRΘ' F' R' _ hF' hR' _ hG' _ =>
      obtain rfl := Option.some.inj (hi.symm.trans hi')
      have hEE := AbstractionRel.unique_of_fieldRel hd ihm hΘ hB hF hΘ' hF'
      have hE : ∀ f f', AbstractionRel (ps := ps) SΘ F f f → Term.LevelEquiv f f' →
          AbstractionRel (ps := ps) SΘ F f' f' :=
        fun _ _ h ef ts us hts =>
          have hts' := hSΘp.left hts
          have ⟨_, hv⟩ := hB ts hts'
          FieldRel.rel_levelEquiv hd (levelRel_levelInvariant_lt hd _)
            (hF ts hts' _ hv)
            (h ts us hts) (ef.subst (Subst.LevelEquiv.refl _)) (ef.subst (Subst.LevelEquiv.refl _))
      have hfields : ∀ H (ts : Args 0 [] ps) bs, RΘ H ts.terms bs → SΘ ts.terms ts.terms :=
        fun H ts bs hts =>
          RunTelRel.fieldsRel hd ihm hRΘ (fun _ => rfl) _ _ hΘ (fun _ => rfl) H _ bs hts
      have hAA := RunAbstractionRel.unique_of_runFieldRel (i := i) (ψ := ψ) (ς := ς) hd ihm ihu
        hΘ hRΘ hB hR hΘ' hRΘ' hR'
      have hRinv : ∀ H (ts : Args 0 [] ps) bs, RΘ H ts.terms bs → (R ts.terms).LevelInvariant :=
        fun H ts bs hts =>
          have hts' := hfields H ts bs hts
          have ⟨_, hv⟩ := hB ts hts'
          RunFieldRel.rel_levelEquiv hd ih (hR ts hts' _ hv)
      exact fun H o o' a ⟨h₁, h₂, h₃⟩ e =>
        have h₁' := hE _ _ h₁ (e d ps)
        ⟨(hEE _ _).1 h₁', fun hp => (hAA _ H a).1 ((h₂ hp).levelEquiv hRinv (e d ps)),
          RunDesRel.rel_levelEquiv hd ih (hG _ h₁) _ _
            (RunDesRel.levelEquiv hd (levelRel_levelInvariant_lt hd _)
              (hG' _ ((hEE _ _).1 h₁'))
              (Destructors.LevelEquiv.refl _)
              (Subst.LevelEquiv.snoc (Subst.LevelEquiv.refl θ) (e d ps).symm)
              (fun i => hinv (i + 1)))
            (fun i => hRs (i + 1)) (fun i => hinv (i + 1)) H o o' a h₃ e⟩
    | recursive _ hrs' => have h0 := hRs 0; rw [hrs, hrs'] at h0; cases h0
    | nested _ hrs' => have h0 := hRs 0; rw [hrs, hrs'] at h0; cases h0
  | .recursive (d := d) (ps := ps) hi hrs hRΘ _ hR _ hG, _, _, h', hRs, hinv => by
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
        exact fun H o o' a ⟨h₁, h₂⟩ e =>
          ⟨fun hp H₁ hH₁ ts bs hts ϖ =>
            have hts' := (hRΘΘ _ _ _).2 hts
            have ⟨w, H₂, R, he, hw⟩ := h₁ hp H₁ hH₁ ts bs hts' ϖ
            ⟨w, H₂, R, he, (hR' ts _ _ hts _ _ _).2 (hr _ _ _ _ _ ((hR ts _ _ hts' _ _ _).1 hw)
              ((e d ps).subst (Subst.LevelEquiv.refl _)))⟩,
            RunDesRel.rel_levelEquiv hd ih (hG (.sort ⟨.type, .zero⟩)) _ _
              (hG' (.sort ⟨.type, .zero⟩)) (fun i => hRs (i + 1)) (fun i => hinv (i + 1)) H o o'
              a h₂ e⟩
  | .nested (d := d) (ps := ps) hi hrs hRΘ _ hR _ hG, _, _, h', hRs, hinv => by
    have ihu : ∀ m, m < n → RunLevelRel.Unique ((levelRel sig ι m).run P) :=
      levelRel_run_unique_lt hd _
    cases h' with
    | cons _ _ _ _ _ _ _ _ _ _ _ hrs' => have h0 := hRs 0; rw [hrs, hrs'] at h0; cases h0
    | recursive _ hrs' => have h0 := hRs 0; rw [hrs, hrs'] at h0; cases h0
    | nested hi' hrs' hRΘ' _ hR' _ hG' =>
      obtain rfl := Option.some.inj (hi.symm.trans hi')
      have hRΘΘ := RunTelRel.congr hd (levelRel_isPer_lt hd _) ihu hRΘ _ _ hRΘ'
        fun _ => .plain
      exact fun H o o' a ⟨h₁, h₂⟩ e =>
        ⟨fun hp H₁ hH₁ ts bs hts ϖ =>
          have hts' := (hRΘΘ _ _ _).2 hts
          have ⟨w, H₂, R, he, hw⟩ := h₁ hp H₁ hH₁ ts bs hts' ϖ
          ⟨w, H₂, R, he, RunNestRel.rel_levelEquiv hd ih (hR ts _ _ hts') _ _ (hR' ts _ _ hts)
            (hRs 0) (hinv 0) _ _ _ _ hw ((e d ps).subst (Subst.LevelEquiv.refl _))⟩,
          RunDesRel.rel_levelEquiv hd ih (hG (.sort ⟨.type, .zero⟩)) _ _
            (hG' (.sort ⟨.type, .zero⟩)) (fun i => hRs (i + 1)) (fun i => hinv (i + 1)) H o o'
            a h₂ e⟩
termination_by structural h _ _ _ _ => h

theorem RunFieldRel.rel_levelEquiv {sig : Signature} {ι : Interpretation} {P : Program} {n : Nat}
    (hd : sig.Distinct) (ih : ∀ m, m < n → RunLevelRel.LevelInvariant ((levelRel sig ι m).run P))
    {v : Term 0 []} {R : RunRel} :
    RunFieldRel sig ι P n (fun m _ => levelRel sig ι m) v R → R.LevelInvariant
  | .univ h =>
    RunRel.computed_levelEquiv hd fun _ _ _ hv hvv => RunUnivRel.rel_levelEquiv hd ih h hv hvv
  | .univBelow m hm h => RunRel.computed_levelEquiv hd fun _ _ _ hv hvv => ih m hm h hv hvv
  | .prop _ => fun _ _ => trivial
  | .propBelow _ _ _ => fun _ _ => trivial

end

theorem levelRel_run_levelInvariant {sig : Signature} {ι : Interpretation} {P : Program}
    (hd : sig.Distinct) (n : Nat) : RunLevelRel.LevelInvariant ((levelRel sig ι n).run P) :=
  have ih : ∀ m, m < n → RunLevelRel.LevelInvariant ((levelRel sig ι m).run P) :=
    fun m _ => levelRel_run_levelInvariant hd m
  fun h => RunUnivRel.rel_levelEquiv hd ih (levelRel_run_iff.1 h)
termination_by n
decreasing_by all_goals assumption

theorem HasRun.rel_levelEquiv {sig : Signature} {ι : Interpretation} {P : Program} {v : Term 0 []}
    {R : RunRel} (hd : sig.Distinct) : HasRun sig ι P v R → R.LevelInvariant
  | .univ n hn => levelRel_run_levelInvariant hd n hn
  | .prop _ _ _ hR => fun _ _ => hR _ _ _

theorem RunsAs.term_levelEquiv {sig : Signature} {ι : Interpretation} {P : Program} {H : Heap}
    {t t' : Term 0 []} {a : Nat} {A : Term 0 []} (hd : sig.Distinct)
    (ht : Term.LevelEquiv t t') : RunsAs sig ι P H t a A → RunsAs sig ι P H t' a A
  | ⟨v, hA, .inl hp⟩ => ⟨v, hA, .inl hp⟩
  | ⟨v, hA, .inr ⟨R, hR, hr⟩⟩ =>
    ⟨v, hA, .inr ⟨R, hR, RunRel.computed_levelEquiv hd (fun _ _ _ h hw => hR.rel_levelEquiv hd h hw)
      hr ht⟩⟩

end Sic.Core
