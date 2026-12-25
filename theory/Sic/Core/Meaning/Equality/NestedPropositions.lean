module

public import Sic.Core.Meaning
public import Sic.Core.Nesting.Relation
import Sic.Core.Meaning.Equality.Nesting
import Sic.Core.Substitution.Nesting
import Sic.Core.Syntax.Signature

/-!
# Truth of the Nested Propositions

This module states that a proposition true in the graph of the types is true in the graph of the
nestings, at positions that hold of the propositions, whatever the terms of the others.

The agreement of the graph of the nestings with the graph of the types does not give it, since the
relations at the positions of a nesting may hold of the terms that compute only, while a true
proposition holds of all the closed terms.
The truth of a declared proposition only asks for some fields, or for some abstractions for its
destructors, so that the recursion replaces those that the graph of the types gives by terms that
compute, since what a proposition holds of does not depend on them.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading
open Sic.Math (IsPer)

/-- The relation `Y` at a position holds, at each proposition, of the terms that compute. -/
def NestLeaf.HoldsOfProps (sig : Signature) (ι : Interpretation) (Y : NestLeaf) : Prop :=
  ∀ A k, A.IsTypeOfSort sig .prop k → ∀ t u v w, Computesι sig ι t v → Computesι sig ι u w → Y A t u

/-- The relation `x` at a position holds, at each proposition at which the relation `y` holds of
some terms, of the terms that compute. -/
def NestLeaf.Provable (sig : Signature) (ι : Interpretation) (x y : NestLeaf) : Prop :=
  ∀ A k, A.IsTypeOfSort sig .prop k → ∀ t' u', y A t' u' →
    ∀ t u v w, Computesι sig ι t v → Computesι sig ι u w → x A t u

theorem BlockTruths.leaf_provable {sig : Signature} {ι : Interpretation} {X Y : BlockTruths}
    (h : ∀ D b a, Y D b a → X D b a) (D : Name) :
    NestLeaf.Provable sig ι (X.leaf D) (Y.leaf D) :=
  fun _ _ _ _ _ hY _ _ _ _ _ _ A' hA => h D A' () (hY A' hA)

theorem BlockTruths.marks_provable {sig : Signature} {ι : Interpretation} {X Y : BlockTruths}
    (h : ∀ D b a, Y D b a → X D b a) {names : List Name} :
    Nest.MarksRel₃ (fun x y _ => NestLeaf.Provable sig ι x y) (Nest.marks names X.leaf)
      (Nest.marks names Y.leaf) (Nest.marks names Y.leaf) :=
  Nest.marks_rel₃ names fun D => BlockTruths.leaf_provable h D

/-- The graph of the nestings gives a type of a sort of propositions the same truth at all the
terms, when its nesting has no position. -/
theorem NestRel.plain_prop {sig : Signature} {ι : Interpretation} {n : Nat}
    {below : LevelRel.Below n}
    {A : Term 0 []} {F : TermRel} (h : NestRel sig ι n below .prop .plain A F) {t u : Term 0 []}
    (ht : F t u) (t' u' : Term 0 []) : F t' u' := by
  cases h with
  | plain _ hF =>
    cases hF with
    | univ hs | univBelow hs => cases hs
    | prop | propBelow => exact ht

theorem NestRel.direct_sort {sig : Signature} {ι : Interpretation} {n : Nat}
    {below : LevelRel.Below n} {s : Quality} {τ : Nest NestLeaf} {A : Term 0 []} {F : TermRel}
    (h : NestRel sig ι n below s τ A F) {x : NestLeaf} (hτ : τ = .direct x) :
    ∃ k, A.IsTypeOfSort sig s k := by
  cases h <;> cases hτ
  assumption

theorem FieldsRel.cons_eq {F : TermRel} {G : Term 0 [] → FieldsRel} :
    {ts us : Terms 0 []} → FieldsRel.cons F G ts us →
      ∃ t ts' u us', ts = .cons t ts' ∧ us = .cons u us'
  | .cons t ts', .cons u us', _ => ⟨t, ts', u, us', rfl, rfl⟩

/-- The observations that are the universe `U_0`, a term that computes. -/
def Observations.sort : Observations := fun _ _ => .sort ⟨.type, .zero⟩

theorem computesι_sort {sig : Signature} {ι : Interpretation} {κ : Universe 0} :
    Computesι sig ι (.sort κ) (.sort κ) := (Whnf.sort κ).computes

/-- The abstractions for a destructor whose results are propositions are all related, as soon as a
second relation of its arguments and of its results relates two of them. -/
theorem AbstractionRel.provable {sig : Signature} {ι : Interpretation} {n : Nat} (hd : sig.Distinct)
    (ih : ∀ m, m < n → (levelRel sig ι m).IsPer)
    {ps : List Parameter} {Θ : Telescope 0 [] ps} {A : Args 0 [] ps → Term 0 []} {s : Quality}
    {SΘ SΘ' : FieldsRel} {F F' : Terms 0 [] → TermRel}
    (hΘ : TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain) Θ SΘ)
    (hΘ' : TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain) Θ SΘ')
    (hF : ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms →
      NestRel sig ι n (fun m _ => levelRel sig ι m) .prop .plain (A ts) (F ts.terms))
    (hF' : ∀ ts : Args 0 [] ps, SΘ' ts.terms ts.terms →
      NestRel sig ι n (fun m _ => levelRel sig ι m) s .plain (A ts) (F' ts.terms))
    {f g : Term 0 (Scope.extend [] ps.length)} (h : AbstractionRel (ps := ps) SΘ' F' f g) :
    (∀ f₁ f₂, AbstractionRel (ps := ps) SΘ F f₁ f₂) ∧
      ∀ f₁ f₂, AbstractionRel (ps := ps) SΘ' F' f₁ f₂ := by
  have hW : ∀ f₁ f₂, AbstractionRel (ps := ps) SΘ F f₁ f₂ := fun f₁ f₂ ts us hts => by
    have hl := (TelRel.isPer hd ih (fun _ => .plain) hΘ).left hts
    have hts' := (TelRel.unique hd ih hΘ _ _ hΘ' _ _).1 hts
    have hl' := (TelRel.unique hd ih hΘ _ _ hΘ' _ _).1 hl
    exact NestRel.plain_prop (hF ts hl)
      ((NestRel.unique hd ih (hF ts hl) _ _ (hF' ts hl') _ _).2 (h ts us hts')) _ _
  exact ⟨hW, fun f₁ f₂ => (AbstractionRel.unique_of_nestRel hd ih hΘ hF hΘ' hF' f₁ f₂).1 (hW f₁ f₂)⟩

/-- The abstractions that are the universe `U_0` are related as soon as a second relation of the
arguments and of the results relates two of them. -/
theorem AbstractionRel.sort_of {sig : Signature} {ι : Interpretation} {n : Nat} (hd : sig.Distinct)
    (ih : ∀ m, m < n → (levelRel sig ι m).IsPer)
    {ps : List Parameter} {Θ : Telescope 0 [] ps} {SΘ SΘ' : FieldsRel} {F F' : Terms 0 [] → TermRel}
    (hΘ : TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain) Θ SΘ)
    (hΘ' : TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain) Θ SΘ')
    {f g : Term 0 (Scope.extend [] ps.length)} (h : AbstractionRel (ps := ps) SΘ' F' f g)
    (hF : ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms → SΘ' ts.terms ts.terms → ∀ t u,
      F' ts.terms t u → F ts.terms (.sort ⟨.type, .zero⟩) (.sort ⟨.type, .zero⟩)) :
    AbstractionRel (ps := ps) SΘ F (.sort ⟨.type, .zero⟩) (.sort ⟨.type, .zero⟩) :=
  fun ts us hts =>
    have hl := (TelRel.isPer hd ih (fun _ => .plain) hΘ).left hts
    hF ts hl ((TelRel.unique hd ih hΘ _ _ hΘ' _ _).1 hl) _ _
      (h ts us ((TelRel.unique hd ih hΘ _ _ hΘ' _ _).1 hts))

mutual

/-- A proposition true in the graph of the types, or at a nesting, is true at a nesting whose
positions hold of the propositions that are true at those of the other one. -/
theorem NestRel.provable {sig : Signature} {ι : Interpretation} {n : Nat} (hd : sig.Distinct)
    (ih : ∀ m, m < n → (levelRel sig ι m).IsPer)
    {s : Quality} {τ : Nest NestLeaf} {A : Term 0 []} {F : TermRel} :
    NestRel sig ι n (fun m _ => levelRel sig ι m) s τ A F → s = .prop → ∀ {τ' : Nest NestLeaf},
      Nest.Drop (NestLeaf.HoldsOfProps sig ι) (NestLeaf.Provable sig ι) τ τ' →
      ∀ (s' : Quality) (F' : TermRel),
        NestRel sig ι n (fun m _ => levelRel sig ι m) s' τ' A F' → ∀ t' u', F' t' u' →
          ∀ t u v w, Computesι sig ι t v → Computesι sig ι u w → F t u
  | .plain hA hF, hs, _, hτ, _, _, h', _, _, ht' => by
    subst hs
    cases hτ
    intro t u _ _ _ _
    exact NestRel.plain_prop (.plain hA hF)
      ((NestRel.unique hd ih (.plain hA hF) _ _ h' _ _).2 ht') t u
  | .direct (Y := Y) hA, hs, _, hτ, _, _, h', _, _, ht' => by
    obtain ⟨k, hk⟩ := hs ▸ hA
    cases hτ with
    | plain hτ =>
      cases hτ with
      | direct hY => exact hY _ k hk
    | direct hr =>
      cases h' with
      | direct _ => exact hr _ k hk _ _ ht'
  | .codata _ _ _ _ hs' .., hs, _, _, _, _, _, _, _, _ | .data _ _ _ _ hs' ..,
    hs, _, _, _, _, _, _, _, _ =>
    nomatch hs'.symm.trans hs
  | .codataProp (D := D) (qs := qs) (ls := ls) (ps := ps) (as := as) h hI hA _ hκ _ E hE hA₀ S
      hS _ hb hm, _, _, hτ, _, _, h', _, _, ht' => by
    subst hA
    intro _ _ _ _ _ _
    cases hτ with
    | inst hνs =>
      revert ht'
      refine NestRel.codataProp_inv hd h hI hκ h' fun _ _ E' hE' hA₀' S' hS' _ hb' hm' ht' => ?_
      exact CodataType.blockTruth_mono_of_truth hE'.isPer hE.isPer hm' hb
        (fun Y X hY hX hXY T hT A hA₂ hA₁ ⟨o, ho⟩ => by
          obtain ⟨ls', hI', as', rfl⟩ := hE.inst hI hA₁
          exact ⟨_, NestDesRel.provable_drop hd ih (hS X hX T hT ls' hI' as' hA₁) rfl
            (BlockTruths.marks_provable hXY)
            (Nesting.ofArgs_drop₃ hνs) _ _ (hS' Y hY T hT ls' hI' as' hA₂) o o ho⟩) hA₀' ht'
    | plain hτ =>
      cases hτ with
      | inst hνs =>
      cases h' with
      | plain hA' hF' =>
        cases Computesι.det hd (Whnf.inst D qs ls ps as).computes hA'
        obtain ⟨m, hm', _, hu, rfl⟩ := FieldRel.codata_prop hd h hI.toAsMany hκ hF'
        cases hu with
        | data h' _ hv' => exact (hd.inst_data_codata h' h hv'.symm).elim
        | codata h' _ hv' _ _ _ E' hE' hv₀' _ hS' _ hb' hmr =>
        obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.codataInst_unique h h' hv'
        exact CodataType.blockTruth_mono_of_truth hE'.isPer hE.isPer hmr hb
          (fun Y X hY hX hXY T hT A hA₂ hA₁ ⟨o, ho⟩ => by
            obtain ⟨ls', hI', as', rfl⟩ := hE.inst hI hA₁
            exact ⟨_, NestDesRel.provable hd ih (hS X hX T hT ls' hI' as' hA₁) rfl
              (fun i => by
                rw [Destructors.nestInAt_substLevels,
                  ← Destructors.nestInAt_plain _ _ (ν := Nesting.plain) (fun _ _ => rfl)]
                exact Destructors.nestInAt_drop₃
                  (BlockTruths.marks_provable hXY)
                  (fun _ x => .plain (p := NestLeaf.HoldsOfProps sig ι)
                    (Nesting.ofArgs_rel₃ hνs _ x)) _ i) _ _
              ((hS' Y hY T hT ls' hI' as' hA₂).levelLe hm') o o ho⟩) hv₀' ht'
  | .dataProp (D := D) (qs := qs) (ls := ls) (ps := ps) (as := as) h hI hA _ hκ _ E hE hA₀ S
      hS _ hb hm, _, _, hτ, _, _, h', _, _, ht' => by
    subst hA
    intro _ _ _ _ _ _
    cases hτ with
    | inst hνs =>
      revert ht'
      refine NestRel.dataProp_inv hd h hI hκ h' fun _ _ E' hE' hA₀' S' hS' _ hb' hm' ht' => ?_
      exact DataType.blockTruth_mono_of_exists hE'.isPer hE.isPer hb' hm
        (fun Y X hY hX hXY T hT c hc A hA₂ hA₁ ⟨ts, hts⟩ => by
          obtain ⟨ls', hI', as', rfl⟩ := hE.inst hI hA₁
          exact TelRel.provable hd ih (hS X hX T hT c hc ls' hI' as' hA₁) rfl
            (Telescope.nestInAt_drop₃ (BlockTruths.marks_provable hXY)
              (Nesting.ofArgs_drop₃ hνs) _) _ _ (hS' Y hY T hT c hc ls' hI' as' hA₂)
              ts ts hts) hA₀ ht'
    | plain hτ =>
      cases hτ with
      | inst hνs =>
      cases h' with
      | plain hA' hF' =>
        cases Computesι.det hd (Whnf.inst D qs ls ps as).computes hA'
        obtain ⟨m, hm', _, hu, rfl⟩ := FieldRel.data_prop hd h hI.toAsMany hκ hF'
        cases hu with
        | codata h' _ hv' => exact (hd.inst_data_codata h h' hv').elim
        | data h' _ hv' _ _ _ E' hE' hv₀' _ hS' _ hb' hmr =>
        obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.dataInst_unique h h' hv'
        exact DataType.blockTruth_mono_of_exists hE'.isPer hE.isPer hb' hm
          (fun Y X hY hX hXY T hT c hc A hA₂ hA₁ ⟨ts, hts⟩ => by
            obtain ⟨ls', hI', as', rfl⟩ := hE.inst hI hA₁
            exact TelRel.provable hd ih (hS X hX T hT c hc ls' hI' as' hA₁) rfl
              (Telescope.nestInAt_drop₃_nestAt _ (r := fun x y _ => NestLeaf.Provable sig ι x y)
                (fun D => BlockTruths.leaf_provable hXY D)
                (fun _ x => .plain (p := NestLeaf.HoldsOfProps sig ι)
                  (Nesting.ofArgs_rel₃ hνs _ x)) _) _ _
              ((hS' Y hY T hT c hc ls' hI' as' hA₂).levelLe hm') ts ts hts) hA₀ ht'
termination_by structural h => h

theorem TelRel.provable {sig : Signature} {ι : Interpretation} {n : Nat} (hd : sig.Distinct)
    (ih : ∀ m, m < n → (levelRel sig ι m).IsPer)
    {s : Quality} {rs : Nat → Nest NestLeaf} {ps : List Parameter} {Θ : Telescope 0 [] ps}
    {S : FieldsRel} :
    TelRel sig ι n (fun m _ => levelRel sig ι m) s rs Θ S → s = .prop →
      ∀ {rs' : Nat → Nest NestLeaf},
      (∀ i, Nest.Drop (NestLeaf.HoldsOfProps sig ι) (NestLeaf.Provable sig ι) (rs i) (rs' i)) →
      ∀ (s' : Quality) (S' : FieldsRel),
        TelRel sig ι n (fun m _ => levelRel sig ι m) s' rs' Θ S' → ∀ ts' us', S' ts' us' →
          ∃ ts, S ts ts
  | .nil, _, _, _, _, _, _, _, _, _ => ⟨.nil, trivial⟩
  | .cons hA hF _ hG _ hrs, hs, _, hR, _, _, h', ts', us', hts' => by
    revert hts'
    refine TelRel.cons_inv h' ((hR 0).eq_plain hrs).1 fun _ _ hA' hF' _ hG' _ hts' => ?_
    cases Computesι.det hd hA hA'
    obtain ⟨a, as, b, bs, rfl, rfl⟩ := FieldsRel.cons_eq hts'
    have ha₀ := (FieldRel.isPer hd ih hF').left hts'.1
    have ha := (FieldRel.unique hd ih hF _ _ hF' _ _).2 ha₀
    obtain ⟨ts, hts⟩ := TelRel.provable hd ih (hG _ ha) hs (fun i => hR (i + 1)) _ _ (hG' _ ha₀) _ _
      hts'.2
    exact ⟨.cons a ts, ha, hts⟩
  | .nested hrs hF _ hG, hs, _, hR, _, _, h', ts', us', hts' => by
    cases h' with
    | cons hA' hF' _ hG' _ hrs' =>
      obtain ⟨a, as, b, bs, rfl, rfl⟩ := FieldsRel.cons_eq hts'
      obtain ⟨ts, hts⟩ := TelRel.provable hd ih (hG _) hs (fun i => hR (i + 1)) _ _
        (hG' _ ((FieldRel.isPer hd ih hF').left hts'.1)) _ _ hts'.2
      exact ⟨.cons (.sort ⟨.type, .zero⟩) ts, NestRel.provable hd ih hF hs (hrs' ▸ hR 0) _ _
        (.plain hA' hF') _ _ hts'.1 _ _ _ _ computesι_sort computesι_sort, hts⟩
    | nested _ hF' _ hG' =>
      obtain ⟨a, as, b, bs, rfl, rfl⟩ := FieldsRel.cons_eq hts'
      obtain ⟨ts, hts⟩ := TelRel.provable hd ih (hG (.sort ⟨.type, .zero⟩)) hs
        (fun i => hR (i + 1)) _ _ (hG' _) _ _ hts'.2
      exact ⟨.cons (.sort ⟨.type, .zero⟩) ts, NestRel.provable hd ih hF hs (hR 0) _ _ hF' _ _
        hts'.1 _ _ _ _ computesι_sort computesι_sort, hts⟩
termination_by structural h => h

theorem NestDesRel.provable_drop {sig : Signature} {ι : Interpretation} {n : Nat}
    (hd : sig.Distinct)
    (ih : ∀ m, m < n → (levelRel sig ι m).IsPer)
    {s : Quality} {Γ : Scope} {m : Name → Option NestLeaf} {ν : Nesting NestLeaf Γ}
    {ns : List Name} {ds : Destructors 0 Γ ns} {θ : Subst 0 [] Γ} {S : ObsRel} :
    NestDesRel sig ι n (fun m _ => levelRel sig ι m) s m @ν ds @θ S → s = .prop →
      ∀ {m' : Name → Option NestLeaf} {ν' : Nesting NestLeaf Γ},
      Nest.MarksRel₃ (fun x y _ => NestLeaf.Provable sig ι x y) m m' m' →
      Nesting.Drop (NestLeaf.HoldsOfProps sig ι) (NestLeaf.Provable sig ι) @ν @ν' →
      ∀ (s' : Quality) (S' : ObsRel),
        NestDesRel sig ι n (fun m _ => levelRel sig ι m) s' m' @ν' ds @θ S' →
        ∀ o₁ o₂, S' o₁ o₂ → S .sort .sort
  | .nil, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | .cons (ps := ps) (B := B) hν hΘ F hF hκ hBresp _ hG hresp _, hs, _, _, hm, hR, _, _, h',
      o₁, o₂, ho => by
    have hB := Term.nest_drop₃ hm (Nesting.liftN_drop₃ ps.length hR) B
    revert ho
    refine NestDesRel.cons_inv h' (hB.eq_plain hν).1 fun _ hΘ' F' hF' _ hBresp' _ hG' hresp'
      _ ho => ?_
    obtain ⟨hW, hW'⟩ := AbstractionRel.provable hd ih hΘ hΘ'
      (fun ts hts => (hκ hs) ▸ hF ts hts) hF' ho.1
    exact ⟨hW _ _, NestDesRel.provable_drop hd ih (hG _ (hW _ _)) hs hm (Nesting.lift_drop₃ hR) _ _
      (hG' _ (hW' _ _)) o₁ o₂ ((hresp' _ _ (hW' _ _) _ _).1 ho.2)⟩
  | .nested (ps := ps) (B := B) hν hΘ F hF hκ _ _ hG _, hs, _, _, hm, hR, _, _, h', o₁, o₂, ho => by
    have hB := Term.nest_drop₃ hm (Nesting.liftN_drop₃ ps.length hR) B
    cases h' with
    | cons hν' hΘ' F' hF' _ hBresp' _ hG' _ _ =>
      have hEp' := AbstractionRel.isPer (TelRel.isPer hd ih (fun _ => .plain) hΘ')
        (fun ts hts => NestRel.isPer hd ih .plain (hF' ts hts)) hBresp'
      exact ⟨AbstractionRel.sort_of hd ih hΘ hΘ' ho.1 fun ts hts hts' t u ht =>
          NestRel.provable hd ih (hF ts hts) (hκ hs) (hν' ▸ hB) _ _ (hF' ts hts') t u ht _ _ _ _
            computesι_sort computesι_sort,
        NestDesRel.provable_drop hd ih (hG _) hs hm (Nesting.lift_drop₃ hR) _ _
          (hG' _ (hEp'.left ho.1)) o₁ o₂ ho.2⟩
    | nested _ hΘ' F' hF' _ _ _ hG' _ =>
      exact ⟨AbstractionRel.sort_of hd ih hΘ hΘ' ho.1 fun ts hts hts' t u ht =>
          NestRel.provable hd ih (hF ts hts) (hκ hs) hB _ _ (hF' ts hts') t u ht _ _ _ _
            computesι_sort computesι_sort,
        NestDesRel.provable_drop hd ih (hG (.sort ⟨.type, .zero⟩)) hs hm (Nesting.lift_drop₃ hR) _ _
          (hG' _) o₁ o₂ ho.2⟩
termination_by structural h => h

theorem NestDesRel.provable {sig : Signature} {ι : Interpretation} {n : Nat} (hd : sig.Distinct)
    (ih : ∀ m, m < n → (levelRel sig ι m).IsPer)
    {s : Quality} {mark : Name → Option NestLeaf} {Γ : Scope} {ν : Nesting NestLeaf Γ}
    {ns : List Name} {ds : Destructors 0 Γ ns} {θ : Subst 0 [] Γ} {S : ObsRel} :
    NestDesRel sig ι n (fun m _ => levelRel sig ι m) s mark @ν ds @θ S → s = .prop →
      ∀ {rs : Nat → Nest NestLeaf},
      (∀ i, Nest.Drop (NestLeaf.HoldsOfProps sig ι) (NestLeaf.Provable sig ι)
        (ds.nestInAt mark @ν i) (rs i)) →
      ∀ (s' : Quality) (S' : ObsRel),
        DesRel sig ι n (fun m _ => levelRel sig ι m) s' rs ds @θ S' →
        ∀ o₁ o₂, S' o₁ o₂ → S .sort .sort
  | .nil, _, _, _, _, _, _, _, _, _ => trivial
  | .cons (ps := ps) hν hΘ F hF hκ hBresp _ hG hresp _, hs, _, hR, _, _, h', o₁, o₂, ho => by
    revert ho
    refine DesRel.cons_inv h' ((hR 0).eq_plain hν).1
      fun _ hΘ' F' hB' hF' _ hBresp' _ hG' hresp' _ ho => ?_
    obtain ⟨hW, hW'⟩ := AbstractionRel.provable hd ih hΘ hΘ' (fun ts hts => (hκ hs) ▸ hF ts hts)
      (fun ts hts => have ⟨_, hv⟩ := hB' ts hts; .plain hv (hF' ts hts _ hv)) ho.1
    exact ⟨hW _ _, NestDesRel.provable hd ih (hG _ (hW _ _)) hs (fun i => hR (i + 1)) _ _
      (hG' _ (hW' _ _)) o₁ o₂ ((hresp' _ _ (hW' _ _) _ _).1 ho.2)⟩
  | .nested (ps := ps) _ hΘ F hF hκ _ _ hG _, hs, _, hR, _, _, h', o₁, o₂, ho => by
    cases h' with
    | cons hΘ' F' hB' hF' _ hBresp' _ hG' _ hrs _ =>
      have hEp' := AbstractionRel.isPer (TelRel.isPer hd ih (fun _ => .plain) hΘ')
        (fun ts hts => have ⟨_, hv⟩ := hB' ts hts; FieldRel.isPer hd ih (hF' ts hts _ hv))
        hBresp'
      exact ⟨AbstractionRel.sort_of hd ih hΘ hΘ' ho.1 fun ts hts hts' t u ht =>
          have ⟨_, hv⟩ := hB' ts hts'
          NestRel.provable hd ih (hF ts hts) (hκ hs) ((hR 0).plain_of_plain hrs) _ _
            (.plain hv (hF' ts hts' _ hv)) t u ht _ _ _ _ computesι_sort computesι_sort,
        NestDesRel.provable hd ih (hG _) hs (fun i => hR (i + 1)) _ _
          (hG' _ (hEp'.left ho.1)) o₁ o₂ ho.2⟩
    | recursive hrs hΘ' F' hF' _ _ hG' =>
      obtain ⟨x, _, hx, -, hxY⟩ := (hR 0).direct_inv hrs
      exact ⟨AbstractionRel.sort_of hd ih hΘ hΘ' ho.1 fun ts hts hts' t u ht =>
          have ⟨k, hk⟩ := (hF ts hts).direct_sort hx
          (NestRel.direct_inv (hF ts hts) hx _ _).2 (hxY _ k ((hκ hs) ▸ hk) _ _
            ((hF' ts hts' t u).1 ht) _ _ _ _ computesι_sort computesι_sort),
        NestDesRel.provable hd ih (hG (.sort ⟨.type, .zero⟩)) hs (fun i => hR (i + 1)) _ _
          (hG' _) o₁ o₂ ho.2⟩
    | nested _ hΘ' F' hF' _ _ hG' =>
      exact ⟨AbstractionRel.sort_of hd ih hΘ hΘ' ho.1 fun ts hts hts' t u ht =>
          NestRel.provable hd ih (hF ts hts) (hκ hs) (hR 0) _ _ (hF' ts hts') t u ht _ _ _ _
            computesι_sort computesι_sort,
        NestDesRel.provable hd ih (hG (.sort ⟨.type, .zero⟩)) hs (fun i => hR (i + 1)) _ _
          (hG' _) o₁ o₂ ho.2⟩
termination_by structural h => h

end

end Sic.Core
