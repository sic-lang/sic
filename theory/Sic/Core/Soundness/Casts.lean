module

public import Sic.Core.Soundness.Casts.DeclaredTypes
import Sic.Core.Meaning.Equality.Nesting
import Sic.Core.Meaning.Exactness
import Sic.Core.Meaning.Levels.Results
import Sic.Core.Meaning.StructuralEquality.Terms
import Sic.Core.Meaning.StructuralEquality.Unfolding
import Sic.Core.Meaning.StructuralEqualityLaws
import Sic.Core.Meaning.Uniqueness.Per
import Sic.Core.Soundness.Closed
import Sic.Core.Soundness.DeclaredTypes
import Sic.Core.Soundness.StructuralEquality
import Sic.Core.Substitution.Nesting
import Sic.Core.Syntax.Signature

/-!
# Casts between Structurally Equal Types

This module proves that a cast between two structurally equal types keeps the equality of the terms
that the graph of a level gives them.

The proof is a recursion on the derivation of one of the two types in the graph.
A cast between two sorts computes as its term, and one between two instances of a declared type
through the fields of its constructors or the results of its destructors, by the fixed points that
`DataType.blockRel_cast` and `CodataType.blockRel_cast` compare.
The fields and the results are followed at the nestings of a second derivation of the same type,
whose positions hold the relation that the induction, or the coinduction, gives.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading
open Sic.Math (IsPer)

variable {sig : Signature} {ι : Interpretation} {n : Nat}

/-! ## Abstractions -/

section Abstractions

variable (hd : sig.Distinct) (hP : ∀ m, m < n → (levelRel sig ι m).IsPer) {ps : List Parameter}
  {Θ Θ' : Telescope 0 [] ps} {SΘ SΘ₂ : FieldsRel} {F F₂ : Terms 0 [] → TermRel}
  {B B' : Args 0 [] ps → Term 0 []} {κs : List (Universe 0)} {κ : Universe 0}
  {f f' g : Term 0 (Scope.extend [] ps.length)}
include hd hP

/-- Two abstractions that a relation contained in the graph relates are equal in the graph. -/
theorem AbstractionRel.graphEqAbs
    (hΘ : TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain) Θ SΘ)
    (hF : ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms → ∀ t u, F ts.terms t u →
      GraphEq sig ι n (B ts) t u)
    (h : AbstractionRel SΘ F f g) : GraphEqAbs sig ι n Θ B f g := fun ts us hts =>
  have hts := (GraphEqTel.iff hd hP hΘ _ _).1 hts
  hF ts ((TelRel.isPer hd hP (fun _ => .plain) hΘ).left hts) _ _ (h ts us hts)

theorem GraphEqAbs.abstractionRel
    (hΘ : TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain) Θ SΘ)
    (hF : ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms → ∀ t u, GraphEq sig ι n (B ts) t u →
      F ts.terms t u)
    (h : GraphEqAbs sig ι n Θ B f g) : AbstractionRel SΘ F f g := fun ts us hts =>
  hF ts ((TelRel.isPer hd hP (fun _ => .plain) hΘ).left hts) _ _
    (h ts us ((GraphEqTel.iff hd hP hΘ _ _).2 hts))

/-- An abstraction whose results are, at each arguments, the casts of those of another one at these
arguments cast back is equal to the abstractions equal to this other one, when the casts keep the
equalities of the arguments and of the results. -/
theorem AbstractionRel.cast
    (hΘ : TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain) Θ SΘ)
    (hΘ₂ : TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain) Θ SΘ₂)
    (hargs : ∀ (pf : Terms 0 [] → Term 0 []) (ts : Args 0 [] ps) (us : Terms 0 []),
      SΘ ts.terms us → SΘ (ts.cast pf Θ Θ' κs).terms us ∧ SΘ (ts.cast pf Θ' Θ κs).terms us)
    (hB : ∀ ts us : Args 0 [] ps, GraphEqTel sig ι n Θ ts.terms us.terms →
      StructTypeAt sig ι n κ (B ts) (B' us))
    (hw : κ.quality = .type → ∀ ts : Args 0 [] ps, ∃ pf : Terms 0 [] → Term 0 [],
      CastTo sig ι κ (B (ts.cast pf Θ' Θ κs)) (B' ts) (f.subst (ts.cast pf Θ' Θ κs).toSubst)
          (f'.subst ts.toSubst) ∨
        CastTo sig ι κ (B' (ts.cast pf Θ Θ' κs)) (B ts) (f.subst (ts.cast pf Θ Θ' κs).toSubst)
          (f'.subst ts.toSubst))
    (hresp : ∀ ts us, SΘ ts us → ∀ t u, F ts t u ↔ F us t u)
    (hresp₂ : ∀ ts us, SΘ₂ ts us → ∀ t u, F₂ ts t u ↔ F₂ us t u)
    (hF : ∀ ts us : Args 0 [] ps, SΘ ts.terms ts.terms → SΘ₂ ts.terms ts.terms →
      StructTypeAt sig ι n κ (B ts) (B' us) →
      ∀ t t' u, (κ.quality = .type → CastBetween sig ι κ (B ts) (B' us) t t') →
        F ts.terms t u → F₂ ts.terms t' u)
    (h : AbstractionRel SΘ F f g) : AbstractionRel SΘ₂ F₂ f' g := fun ts us hts₂ => by
  have hSS := TelRel.unique hd hP hΘ .type _ hΘ₂
  have hSp := TelRel.isPer hd hP (fun _ => .plain) hΘ
  have hts := (hSS _ _).2 hts₂
  have hGr : ∀ {ts us : Args 0 [] ps}, SΘ ts.terms us.terms →
      StructTypeAt sig ι n κ (B ts) (B' us) := fun h =>
    hB _ _ ((GraphEqTel.iff hd hP hΘ _ _).2 h)
  have hF := fun ts us h => hF ts us h ((hSS _ _).1 h)
  cases hκ : κ.quality with
  | prop =>
    exact hF ts ts (hSp.left hts) (hGr (hSp.left hts)) _ _ _ (fun h => nomatch hκ.symm.trans h)
      (h ts us hts)
  | type =>
    obtain ⟨pf, hc | hc⟩ := hw hκ ts
    · have h' := (hargs pf ts _ hts).2
      have h'' := hSp.trans h' (hSp.symm hts)
      exact (hresp₂ _ _ ((hSS _ _).1 h'') _ _).1
        (hF _ ts (hSp.left h') (hGr h'') _ _ _ (fun _ => .inl hc) (h _ us h'))
    · have h' := (hargs pf ts _ hts).1
      have h'' := hSp.trans hts (hSp.symm h')
      exact hF ts _ (hSp.left hts) (hGr h'') _ _ _ (fun _ => .inr hc)
        ((hresp _ _ h'' _ _).2 (h _ us h'))

end Abstractions

/-! ## Terms -/

/-- The casts at the levels below `n` keep the equality of the terms. -/
def CastBelow (sig : Signature) (ι : Interpretation) (n : Nat) : Prop :=
  ∀ m, m < n → ∀ {κ : Universe 0} {v w : Term 0 []} {R : TermRel} {t t' u : Term 0 []},
    UnivRel sig ι m (fun k _ => levelRel sig ι k) v R → κ.quality = .type →
    κ.level.closedValue = m → (levelRel sig ι m).struct v w → CastBetween sig ι κ v w t t' →
    R.computed sig ι t u → R.computed sig ι t' u

/-- The nestings `τ₁`, `τ₂` and `σ` have the same positions, at which `τ₂` relates the casts of the
terms that `τ₁` relates, between the types that `σ` holds at. -/
abbrev NestCastLe (sig : Signature) (ι : Interpretation) (n : Nat) (τ₁ τ₂ : Nest NestLeaf)
    (σ : Nest (Term 0 [] → Prop)) : Prop :=
  Nest.Rel₃ (NestLeaf.CastLe sig ι n) τ₁ τ₂ σ

theorem NestCastLe.withinGraph {τ₁ τ₂ : Nest NestLeaf} {σ : Nest (Term 0 [] → Prop)}
    (h : NestCastLe sig ι n τ₁ τ₂ σ) : Nest.All (NestLeaf.WithinGraph sig ι n) τ₁ :=
  h.first fun _ _ _ h => h.2.1

theorem NestCastLe.holdsOfProps {τ₁ τ₂ : Nest NestLeaf} {σ : Nest (Term 0 [] → Prop)}
    (h : NestCastLe sig ι n τ₁ τ₂ σ) : Nest.All (NestLeaf.HoldsOfProps sig ι) τ₂ :=
  h.second fun _ _ _ h => h.2.2

/-- A proposition at a nesting has the same proofs at another one that has the same positions. -/
theorem NestRel.cast_prop (hd : sig.Distinct) (hP : ∀ m, m < n → (levelRel sig ι m).IsPer)
    {s₁ s₂ : Quality} {νs : List (Nest NestLeaf)} {τ₂ : Nest NestLeaf}
    {σ : Nest (Term 0 [] → Prop)} {A A' : Term 0 []} {F₁ F₂ : TermRel} {κ : Universe 0}
    (h₁ : NestRel sig ι n (fun m _ => levelRel sig ι m) s₁ (.inst νs) A F₁)
    (h₂ : NestRel sig ι n (fun m _ => levelRel sig ι m) s₂ τ₂ A F₂)
    (hτ : NestCastLe sig ι n (.inst νs) τ₂ σ) (hs : StructTypeAt sig ι n κ A A') {k : Nat}
    (hk : A.IsTypeOfSort sig .prop k) {t t' u : Term 0 []} (ht : F₁ t u) : F₂ t' u := by
  cases hτ with
  | inst hν =>
    have hc := h₁.inst_computes
    obtain ⟨v, w, hv, hw, hs⟩ := hs
    cases Computesι.det hd hc hv
    obtain ⟨m, -, b, -, hm, -, hb, -⟩ := hs.canonical.of_prop hd hk
    exact (h₂.sort_quality hd rfl hk).2 _ _ _ _ (h₁.sameTruth hd hP h₂ hc hc
      ⟨m, m, b, b, hm, hm, hb, hb, .rfl⟩ (NestCastLe.withinGraph (.inst hν))
      (NestCastLe.holdsOfProps (.inst hν)) ht)

mutual

theorem UnivRel.cast (hd : sig.Distinct) (hp : sig.Positions)
    (hP : ∀ m, m < n → (levelRel sig ι m).IsPer) (ih : CastBelow sig ι n) {v : Term 0 []}
    {R : TermRel} :
    UnivRel sig ι n (fun m _ => levelRel sig ι m) v R → ∀ {κ : Universe 0} {w t t' u : Term 0 []},
      κ.quality = .type → κ.level.closedValue = n → (levelRel sig ι n).struct v w →
      CastBetween sig ι κ v w t t' → R.computed sig ι t u → R.computed sig ι t' u
  | .univ hl hk, _, _, _, _, _, hκ, _, hs, hc, ⟨v, w, ht, hu, h⟩ => by
    obtain ⟨l', rfl, he⟩ := StructUpTo.sort (n := n) ⟨_, Nat.le_refl _, hs⟩
    exact ⟨v, w, (hc.sort hd hκ he v).2 ht, hu, h⟩
  | .prop hl hk, _, _, _, _, _, hκ, _, hs, hc, ⟨v, w, ht, hu, h⟩ => by
    obtain ⟨l', rfl, he⟩ := StructUpTo.sort (n := n) ⟨_, Nat.le_refl _, hs⟩
    exact ⟨v, w, (hc.sort hd hκ he v).2 ht, hu, h⟩
  | .codata h hI hv hadm hκ hn E hE hv₀ S hS hr hb hm, κ, w, _, _, _, hκ', hn', hs, hc, ht => by
    subst hv
    obtain ⟨ls', hI', as', rfl, -⟩ := StructUpTo.codata hd ⟨_, Nat.le_refl _, hs⟩ h hI
    exact CodataType.blockRel_cast (σs := []) hd hP hp h.1 hI hadm hκ hE hE hr hr hm hb
      (fun D b hbb hin t u => CodataType.blockRel_graphEq h.1 hI hE
        (fun hT hI'' hl hE' hbb _ t u hx => ⟨.type, _, .plain computesι_inst (.univ rfl
          (.codata hT hI'' rfl hadm hκ (hl.trans hn) E hE' hbb S hS hr hb hm)), hx⟩) hbb hin)
      (fun X Y hX hY hXY T hT l h a e₁ e₂ ds' θ' o o' o₂ hds => DesRel.cast hd hp hP ih
        (hS X hX T hT l h a e₁) (hS Y hY T hT l h a e₂) (fun i => by
          rw [← Destructors.nestInAt_plain _ _ (fun _ => Nesting.ofArgs_nil),
            ← Destructors.nestInAt_plain _ _ (fun _ => Nesting.ofArgs_nil)]
          exact Destructors.nestInAt_rel₃ (Nest.marks_rel₃_of_mem
            (r := NestLeaf.CastLe sig ι n) hXY) (Nesting.ofArgs_rel₃ .nil) _ i) hds)
      hv₀ hv₀ ⟨κ, _, hκ', Nat.le_of_eq hn', hn' ▸ hs, .inst_nil .., .inst_nil .., hc⟩ ht
  | .data h hI hv hadm hκ hn E hE hv₀ S hS hr hb hm, κ, w, _, _, _, hκ', hn', hs, hc, ht => by
    subst hv
    have hdecl := h.1
    obtain ⟨ls', hI', as', rfl, -⟩ := StructUpTo.data hd ⟨_, Nat.le_refl _, hs⟩ h hI
    exact DataType.blockRel_cast (σs := []) hd hP h.1 hI hκ hE hE hr hr hm hm hb
      (fun D b hbb hin t u => DataType.blockRel_graphEq h.1 hI hE hm hb
        (fun hT hI'' hl hE' hbb _ t u hx => ⟨.type, _, .plain computesι_inst (.univ rfl
          (.data hT hI'' rfl hadm hκ (hl.trans hn) E hE' hbb S hS hr hb hm)), hx⟩) hbb hin)
      (fun X hX T hT c hc l h a e ts us ho =>
        have ⟨ts', _, h, _⟩ := TelRel.exists_args hd (hS X hX T hT c hc l h a e) _ _ ho
        ⟨ts', h⟩)
      (fun X Y hX hY hXY T hT c hc l l' h h' a a' e₁ e₂ hg hg' κs hΘ pf ts us => TelRel.cast hd hp
        hP ih (hS X hX T hT c hc l h a e₁) (hS Y hY T hT c hc l h a e₂) (fun i => by
          rw [← Telescope.nestInAt_plain _ _ (fun _ => Nesting.ofArgs_nil),
            ← Telescope.nestInAt_plain _ _ (fun _ => Nesting.ofArgs_nil)]
          exact Telescope.nestInAt_rel₃ (Nest.marks_rel₃_of_mem
            (r := NestLeaf.CastLe sig ι n) hXY) (Nesting.ofArgs_rel₃ .nil) _ i) hΘ
        (Held.fields hd hp hadm _ ⟨hdecl, hT, rfl⟩ hc hg)
        (Held.fields hd hp hadm _ ⟨hdecl, hT, rfl⟩ hc hg') pf ts us)
      hv₀ hv₀ ⟨κ, _, hκ', Nat.le_of_eq hn', hn' ▸ hs, .inst_nil .., .inst_nil .., hc⟩ ht
termination_by structural h => h

theorem FieldRel.cast (hd : sig.Distinct) (hp : sig.Positions)
    (hP : ∀ m, m < n → (levelRel sig ι m).IsPer) (ih : CastBelow sig ι n) {s : Quality}
    {v : Term 0 []} {F : TermRel} :
    FieldRel sig ι n (fun m _ => levelRel sig ι m) s v F →
    ∀ {κ : Universe 0} {w t t' u : Term 0 []},
      StructAt sig ι n (fun m _ => levelRel sig ι m) (levelRel sig ι n).struct κ v w →
      (κ.quality = .type → CastBetween sig ι κ v w t t') → F t u → F t' u
  | .univ _ h, _, _, _, _, _, hs, hc, ht => by
    obtain ⟨hκ, hn⟩ := hs.hasStruct.1.unique hd h.isTypeOfSort
    exact UnivRel.cast hd hp hP ih h hκ hn (hn ▸ (hs.struct hκ).2) (hc hκ) ht
  | .univBelow _ m hm h, _, _, _, _, _, hs, hc, ht => by
    have h := levelRel_univ_iff.1 h
    obtain ⟨hκ, hn⟩ := hs.hasStruct.1.unique hd h.isTypeOfSort
    exact ih m hm h hκ hn (hn ▸ (hs.struct hκ).2) (hc hκ) ht
  | .prop _, _, _, _, _, _, _, _, ht => ht
  | .propBelow _ _ _, _, _, _, _, _, _, _, ht => ht
termination_by structural h => h

theorem NestRel.cast (hd : sig.Distinct) (hp : sig.Positions)
    (hP : ∀ m, m < n → (levelRel sig ι m).IsPer) (ih : CastBelow sig ι n) {s₁ : Quality}
    {τ₁ : Nest NestLeaf} {A : Term 0 []} {F₁ : TermRel} :
    NestRel sig ι n (fun m _ => levelRel sig ι m) s₁ τ₁ A F₁ →
    ∀ {s₂ : Quality} {τ₂ : Nest NestLeaf} {F₂ : TermRel} {σ : Nest (Term 0 [] → Prop)}
      {κ : Universe 0} {A' t t' u : Term 0 []},
      NestRel sig ι n (fun m _ => levelRel sig ι m) s₂ τ₂ A F₂ → NestCastLe sig ι n τ₁ τ₂ σ →
      StructTypeAt sig ι n κ A A' → Held sig σ A → Held sig σ A' →
      (κ.quality = .type → CastBetween sig ι κ A A' t t') → F₁ t u → F₂ t' u
  | .plain hA hF, _, _, _, _, _, _, _, _, _, h', hτ, hs, _, _, hc, ht => by
    cases hτ
    obtain ⟨w, hs, hc'⟩ := hs.canonical hd hA
    have ht := FieldRel.cast hd hp hP ih hF hs (hc' _ _ hc) ht
    exact (NestRel.unique hd hP (.plain hA hF) _ _ h' _ _).1 ht
  | .direct (Y := Y) _, _, _, _, _, _, _, _, _, _, h', hτ, hs, hg, hg', hc, ht => by
    cases hτ with
    | direct hle =>
      cases h' with
      | direct _ =>
        cases hg with | direct hg => ?_
        cases hg' with | direct hg' => ?_
        exact hle.1 _ _ _ _ _ _ hs hg hg' hc ht
  | .codata (as := as) h hI hA hadm hs hκ hn E hE hA₀ S hS hr hb hm, _, _, _, _, κ, A', _, _, _,
      h', hτ, hst, hg, hg', hc, ht => by
    subst hA hs
    cases hτ with
    | inst hν =>
      rename_i σs
      have hk := Term.IsTypeOfSort.inst (as := as) h.1
        (h.2.2 ▸ TypeDeclaration.codata_name_mem_names h.2.1) hI rfl
      obtain ⟨v, w, hv, hw, hst⟩ := hst
      cases Computesι.det hd computesι_inst hv
      have hκ' := (hst.hasStruct.1.unique hd hk).1.trans hκ
      obtain ⟨hl, hst⟩ := hst.struct hκ'
      have hw' : w = A' := by
        obtain ⟨_, _, _, _, _, _, rfl⟩ := hg'.exists_inst
        exact Computesι.det hd hw computesι_inst
      subst hw'
      refine NestRel.codata_inv hd h hI hκ h' fun hadm₂ _ hn₂ E₂ hE₂ hv₂ S₂ hS₂ hr₂ hb₂ hm₂ => ?_
      exact CodataType.blockRel_cast (σs := σs) hd hP hp h.1 hI hadm hκ hE hE₂ hr hr₂ hm hb₂
        (fun D b hbb hin t u => CodataType.blockRel_graphEq h.1 hI hE
          (fun hT hI'' hl hE' hbb hin t u => NestRel.graphEq hd hP
            (.codata hT hI'' rfl hadm rfl hκ (hl ▸ hn) E hE' hbb S hS hr hb hm)
            (NestCastLe.withinGraph (.inst hν)) hin) hbb hin)
        (fun X Y hX hY hXY T hT l h a e₁ e₂ ds' θ' o o' o₂ hds => NestDesRel.cast hd hp hP ih
          (hS X hX T hT l h a e₁) (hS₂ Y hY T hT l h a e₂) (fun i => by
            rw [Destructors.nestInAt_substLevels, Destructors.nestInAt_substLevels]
            exact Destructors.nestInAt_rel₃ (Nest.marks_rel₃_of_mem
              (r := NestLeaf.CastLe sig ι n) hXY) (Nesting.ofArgs_rel₃ hν) _ i) hds)
        hA₀ hv₂ ⟨κ, _, hκ', hl, hst, hg, hg', hc hκ'⟩ ht
  | .data (as := as) h hI hA hadm hs hκ hn E hE hA₀ S hS hr hb hm, _, _, _, _, κ, A', _, _, _,
      h', hτ, hst, hg, hg', hc, ht => by
    subst hA hs
    have hdecl := h.1
    cases hτ with
    | inst hν =>
      rename_i σs
      have hk := Term.IsTypeOfSort.inst (as := as) h.1
        (h.2.2 ▸ TypeDeclaration.name_mem_names h.2.1) hI rfl
      obtain ⟨v, w, hv, hw, hst⟩ := hst
      cases Computesι.det hd computesι_inst hv
      have hκ' := (hst.hasStruct.1.unique hd hk).1.trans hκ
      obtain ⟨hl, hst⟩ := hst.struct hκ'
      have hw' : w = A' := by
        obtain ⟨_, _, _, _, _, _, rfl⟩ := hg'.exists_inst
        exact Computesι.det hd hw computesι_inst
      subst hw'
      refine NestRel.data_inv hd h hI hκ h' fun hadm₂ _ hn₂ E₂ hE₂ hv₂ S₂ hS₂ hr₂ hb₂ hm₂ => ?_
      exact DataType.blockRel_cast (σs := σs) hd hP h.1 hI hκ hE hE₂ hr hr₂ hm hm₂ hb
        (fun D b hbb hin t u => DataType.blockRel_graphEq h.1 hI hE hm hb
          (fun hT hI'' hl hE' hbb hin t u => NestRel.graphEq hd hP
            (.data hT hI'' rfl hadm rfl hκ (hl ▸ hn) E hE' hbb S hS hr hb hm)
            (NestCastLe.withinGraph (.inst hν)) hin) hbb hin)
        (fun X hX T hT c hc l h a e ts us ho =>
          have ⟨ts', _, h, _⟩ := TelRel.exists_args hd (hS X hX T hT c hc l h a e) _ _ ho
          ⟨ts', h⟩)
        (fun X Y hX hY hXY T hT c hc l l' h h' a a' e₁ e₂ hg hg' κs hΘ pf ts us => TelRel.cast hd
          hp hP ih (hS X hX T hT c hc l h a e₁) (hS₂ Y hY T hT c hc l h a e₂) (fun i =>
            Telescope.nestInAt_rel₃ (Nest.marks_rel₃_of_mem
              (r := NestLeaf.CastLe sig ι n) hXY) (Nesting.ofArgs_rel₃ hν) _ i) hΘ
          (Held.fields hd hp hadm _ ⟨hdecl, hT, rfl⟩ hc hg)
          (Held.fields hd hp hadm _ ⟨hdecl, hT, rfl⟩ hc hg') pf ts us)
        hA₀ hv₂ ⟨κ, _, hκ', hl, hst, hg, hg', hc hκ'⟩ ht
  | .codataProp (as := as) h hI hA hadm hκ hn E hE hA₀ S hS hr hb hm, _, _, _, _, _, _, _, _, _,
      h', hτ, hs, _, _, _, ht =>
    NestRel.cast_prop hd hP
      (.codataProp (s := .prop) h hI hA hadm hκ hn E hE hA₀ S hS hr hb hm) h' hτ hs
      (hκ ▸ hA ▸ Term.IsTypeOfSort.inst (as := as) h.1
        (h.2.2 ▸ TypeDeclaration.codata_name_mem_names h.2.1) hI rfl) (t := ‹_›) ht
  | .dataProp (as := as) h hI hA hadm hκ hn E hE hA₀ S hS hr hb hm, _, _, _, _, _, _, _, _, _,
      h', hτ, hs, _, _, _, ht =>
    NestRel.cast_prop hd hP
      (.dataProp (s := .prop) h hI hA hadm hκ hn E hE hA₀ S hS hr hb hm) h' hτ hs
      (hκ ▸ hA ▸ Term.IsTypeOfSort.inst (as := as) h.1
        (h.2.2 ▸ TypeDeclaration.name_mem_names h.2.1) hI rfl) (t := ‹_›) ht
termination_by structural h => h

theorem TelRel.cast (hd : sig.Distinct) (hp : sig.Positions)
    (hP : ∀ m, m < n → (levelRel sig ι m).IsPer) (ih : CastBelow sig ι n) {s₁ : Quality}
    {rs₁ : Nat → Nest NestLeaf} {ps : List Parameter} {Θ : Telescope 0 [] ps} {S₁ : FieldsRel} :
    TelRel sig ι n (fun m _ => levelRel sig ι m) s₁ rs₁ Θ S₁ →
    ∀ {s₂ : Quality} {rs₂ : Nat → Nest NestLeaf} {S₂ : FieldsRel}
      {σs : Nat → Nest (Term 0 [] → Prop)} {κs : List (Universe 0)} {Θ' : Telescope 0 [] ps},
      TelRel sig ι n (fun m _ => levelRel sig ι m) s₂ rs₂ Θ S₂ →
      (∀ i, NestCastLe sig ι n (rs₁ i) (rs₂ i) (σs i)) → StructTelAt sig ι n κs Θ Θ' →
      Telescope.Held sig σs Θ → Telescope.Held sig σs Θ' →
      ∀ (pf : Terms 0 [] → Term 0 []) (ts : Args 0 [] ps) (us : Terms 0 []), S₁ ts.terms us →
        S₂ (ts.cast pf Θ Θ' κs).terms us ∧ S₂ (ts.cast pf Θ' Θ κs).terms us
  | .nil, _, _, _, _, _, .nil, h', _, _, _, _, _, .nil, _, ht => by cases h'; exact ⟨ht, ht⟩
  | .cons hA hF G hG hresp hrs, _, _, _, _, _, .cons _ _ A' Θ', h', hR, hs, hg, hg', pf,
      .cons t ts, us, ht => by
    cases us with | nil => exact ht.elim | cons u us => ?_
    obtain ⟨ht, hts⟩ := ht
    cases h' with
    | nested hrs' => exact (hrs' ((hR 0).eq_plain.1.2 hrs)).elim
    | cons hA₂ hF₂ G₂ hG₂ hresp₂ _ =>
      cases Computesι.det hd hA hA₂
      obtain ⟨κ, κs, rfl, hAA, hΘ⟩ := StructTelAt.cons_inv hd hP hs
      obtain ⟨-, -, hg⟩ := hg.cons_inv
      obtain ⟨-, -, hg'⟩ := hg'.cons_inv
      obtain ⟨w, hvw, hc⟩ := hAA.canonical hd hA
      have hFp := FieldRel.isPer hd hP hF
      have hFF := FieldRel.unique hd hP hF _ _ hF₂
      have h₁ : ∀ e, _ := fun e => FieldRel.cast hd hp hP ih hF hvw
        (hc t _ fun _ => .inl ⟨e, t, .refl _, .refl _⟩) ht
      have h₂ : ∀ e, _ := fun e => FieldRel.cast hd hp hP ih hF hvw
        (hc t _ fun _ => .inr ⟨e, t, .refl _, .refl _⟩) ht
      have ht₁ := hFp.trans ht (hFp.symm (h₁ (pf .nil)))
      have ht₂ := hFp.trans (h₂ (pf .nil)) (hFp.symm ht)
      have hl := hFp.left ht
      have hl₂ := hFp.left ht₂
      exact ⟨⟨(hFF _ _).1 (h₁ _), (hresp₂ _ _ ((hFF _ _).1 ht₁) _ _).1
          (TelRel.cast hd hp hP ih (hG t hl) (hG₂ t ((hFF _ _).1 hl)) (fun i => hR (i + 1))
            (hΘ _ _ ((GraphEq.iff hd hP hA hF _ _).2 ht₁)) (hg _) (hg' _) _ ts us hts).1⟩,
        (hFF _ _).1 (h₂ _),
        (TelRel.cast hd hp hP ih (hG _ hl₂) (hG₂ _ ((hFF _ _).1 hl₂)) (fun i => hR (i + 1))
          (hΘ _ _ ((GraphEq.iff hd hP hA hF _ _).2 ht₂)) (hg _) (hg' _) _ ts us
          ((hresp _ _ ht₂ _ _).2 hts)).2⟩
  | .nested hrs hF G hG, _, _, _, _, _, .cons _ _ A' Θ', h', hR, hs, hg, hg', pf,
      .cons t ts, us, ht => by
    cases us with | nil => exact ht.elim | cons u us => ?_
    obtain ⟨ht, hts⟩ := ht
    cases h' with
    | cons _ _ _ _ _ hrs' => exact (hrs ((hR 0).eq_plain.1.1 hrs')).elim
    | nested _ hF₂ G₂ hG₂ =>
      obtain ⟨κ, κs, rfl, hAA, hΘ⟩ := StructTelAt.cons_inv hd hP hs
      obtain ⟨hA, hi, hg⟩ := hg.cons_inv
      obtain ⟨hA', hi', hg'⟩ := hg'.cons_inv
      have hσ := fun h => hrs ((hR 0).eq_plain.2.1 h)
      have h₁ : ∀ e, _ := fun e => NestRel.cast hd hp hP ih hF hF₂ (hR 0) hAA hA hA'
        (fun _ => .inl ⟨e, t, .refl _, .refl _⟩) ht
      have h₂ : ∀ e, _ := fun e => NestRel.cast hd hp hP ih hF hF₂ (hR 0) hAA hA hA'
        (fun _ => .inr ⟨e, t, .refl _, .refl _⟩) ht
      have hl := hΘ _ _ ((GraphEq.isPer hd hP _).left
        (hF.graphEq hd hP (NestCastLe.withinGraph (hR 0)) hAA.structType.inGraph ht))
      exact ⟨⟨h₁ _, (TelRel.cast hd hp hP ih (hG t) (hG₂ t) (fun i => hR (i + 1))
          (hi' hσ t _ ▸ hl) (hg _) (hg' _) _ ts us hts).1⟩,
        h₂ _, (TelRel.cast hd hp hP ih (hG _) (hG₂ _) (fun i => hR (i + 1))
          (hi hσ t _ ▸ hl) (hg _) (hg' _) _ ts us hts).2⟩
termination_by structural h => h

theorem DesRel.cast (hd : sig.Distinct) (hp : sig.Positions)
    (hP : ∀ m, m < n → (levelRel sig ι m).IsPer) (ih : CastBelow sig ι n) {s₁ : Quality}
    {rs₁ : Nat → Nest NestLeaf} {Γ : Scope} {ns : List Name} {ds : Destructors 0 Γ ns}
    {θ : Subst 0 [] Γ} {S₁ : ObsRel} :
    DesRel sig ι n (fun m _ => levelRel sig ι m) s₁ rs₁ ds @θ S₁ →
    ∀ {s₂ : Quality} {rs₂ : Nat → Nest NestLeaf} {S₂ : ObsRel}
      {σs : Nat → Nest (Term 0 [] → Prop)} {ds' : Destructors 0 Γ ns} {θ' : Subst 0 [] Γ}
      {o o' o₂ : Observations},
      DesRel sig ι n (fun m _ => levelRel sig ι m) s₂ rs₂ ds @θ S₂ →
      (∀ i, NestCastLe sig ι n (rs₁ i) (rs₂ i) (σs i)) →
      CastDestructors sig ι n o o' o₂ σs ds ds' @θ @θ' → S₁ o o₂ → S₂ o' o₂
  | .nil, _, _, _, _, _, _, _, _, _, h', _, _, _ => by cases h'; exact trivial
  | .cons hΘ F hB hF _ hBresp G hG hresp hrs _, _, _, _, σs, _, _, o, o', o₂, h', hR, hc,
      ⟨h, ho⟩ => by
    cases h' with
    | recursive hrs' | nested hrs' => exact nomatch hrs'.symm.trans ((hR 0).eq_plain.1.2 hrs)
    | cons hΘ₂ F₂ hB₂ hF₂ _ hBresp₂ G₂ hG₂ hresp₂ _ _ =>
      cases hc with
      | cons hΘs hBs hg hg' hw f f' hf hds =>
        have hSp := TelRel.isPer hd hP (fun _ => .plain) hΘ
        have hSp₂ := TelRel.isPer hd hP (fun _ => .plain) hΘ₂
        have h' := AbstractionRel.cast hd hP hΘ hΘ₂
          (fun pf ts us => TelRel.cast hd hp hP ih hΘ hΘ (fun _ => .plain) hΘs (.of_plain _)
            (.of_plain _) pf ts us) hBs hw hBresp hBresp₂ (fun ts us hts hts₂ hs t t' u hc ht =>
            have ⟨v, hv⟩ := hB ts hts
            have ⟨_, hvw, hc'⟩ := hs.canonical hd hv
            (FieldRel.unique hd hP (hF ts hts v hv) _ _ (hF₂ ts hts₂ v hv) _ _).1
              (FieldRel.cast hd hp hP ih (hF ts hts v hv) hvw (hc' _ _ hc) ht)) h
        have hG₁ := AbstractionRel.graphEqAbs hd hP hΘ (fun ts hts _ _ h =>
          have ⟨v, hv⟩ := hB ts hts; (GraphEq.iff hd hP hv (hF ts hts v hv) _ _).2 h) h
        have hG₁' := AbstractionRel.graphEqAbs hd hP hΘ₂ (fun ts hts _ _ h =>
          have ⟨v, hv⟩ := hB₂ ts hts; (GraphEq.iff hd hP hv (hF₂ ts hts v hv) _ _).2 h) h'
        have hf := hf ((hR 0).eq_plain.2.2 hrs) hG₁ hG₁'
        have hf₁ := GraphEqAbs.abstractionRel hd hP hΘ (fun ts hts _ _ h =>
          have ⟨v, hv⟩ := hB ts hts; (GraphEq.iff hd hP hv (hF ts hts v hv) _ _).1 h) hf
        have hf₂ := GraphEqAbs.abstractionRel hd hP hΘ₂ (fun ts hts _ _ h =>
          have ⟨v, hv⟩ := hB₂ ts hts; (GraphEq.iff hd hP hv (hF₂ ts hts v hv) _ _).1 h) hf
        have hEp := AbstractionRel.isPer hSp (fun ts hts =>
          have ⟨_, hv⟩ := hB ts hts; FieldRel.isPer hd hP (hF ts hts _ hv)) hBresp
        have hEp₂ := AbstractionRel.isPer hSp₂ (fun ts hts =>
          have ⟨_, hv⟩ := hB₂ ts hts; FieldRel.isPer hd hP (hF₂ ts hts _ hv)) hBresp₂
        exact ⟨h', (hresp₂ _ _ (hEp₂.trans hf₂ (hEp₂.symm h')) _ _).1
          (DesRel.cast hd hp hP ih (hG f (hEp.left hf₁)) (hG₂ f (hEp₂.left hf₂))
            (fun i => hR (i + 1)) (hds hG₁ fun _ => hG₁')
            ((hresp _ _ (hEp.trans hf₁ (hEp.symm h)) _ _).2 ho))⟩
  | .recursive hrs hΘ F hF hBresp G hG, _, _, _, σs, _, _, o, o', o₂, h', hR, hc, ⟨h, ho⟩ => by
    have hle := hR 0
    rw [hrs] at hle
    cases h' with
    | cons _ _ _ _ _ _ _ _ _ hrs' _ | nested hrs' => rw [hrs'] at hle; cases hle
    | recursive hrs' hΘ₂ F₂ hF₂ hBresp₂ G₂ hG₂ =>
      rw [hrs'] at hle
      cases hc with
      | cons hΘs hBs hg hg' hw f f' hf hds =>
        generalize hσ : σs 0 = σ at hle hg hg'
        cases hle with | direct hle => ?_
        have hgd : ∀ {g : Term 0 [] → Prop} {A : Term 0 []}, Held sig (.direct g) A → g A :=
          fun | .direct h => h
        have h' := AbstractionRel.cast hd hP hΘ hΘ₂
          (fun pf ts us => TelRel.cast hd hp hP ih hΘ hΘ (fun _ => .plain) hΘs (.of_plain _)
            (.of_plain _) pf ts us) hBs hw hBresp hBresp₂ (fun ts us hts hts₂ hs t t' u hc ht =>
            (hF₂ ts hts₂ _ _).2 (hle.1 _ _ _ _ _ _ hs (hgd (hg _)) (hgd (hg' _)) hc
              ((hF ts hts _ _).1 ht))) h
        have hG₁ := AbstractionRel.graphEqAbs hd hP hΘ (fun ts hts _ _ h =>
          hle.2.1 _ (hBs ts ts ((GraphEqTel.iff hd hP hΘ _ _).2 hts)).structType.inGraph _ _
            ((hF ts hts _ _).1 h)) h
        exact ⟨h', DesRel.cast hd hp hP ih (hG f) (hG₂ f) (fun i => hR (i + 1))
          (hds hG₁ fun h => nomatch hσ.symm.trans h) ho⟩
  | .nested hrs hΘ F hF hBresp G hG, _, _, _, σs, _, _, o, o', o₂, h', hR, hc, ⟨h, ho⟩ => by
    have hle := hR 0
    rw [hrs] at hle
    cases h' with
    | cons _ _ _ _ _ _ _ _ _ hrs' _ | recursive hrs' => rw [hrs'] at hle; cases hle
    | nested hrs' hΘ₂ F₂ hF₂ hBresp₂ G₂ hG₂ =>
      cases hc with
      | cons hΘs hBs hg hg' hw f f' hf hds =>
        have h' := AbstractionRel.cast hd hP hΘ hΘ₂
          (fun pf ts us => TelRel.cast hd hp hP ih hΘ hΘ (fun _ => .plain) hΘs (.of_plain _)
            (.of_plain _) pf ts us) hBs hw hBresp hBresp₂ (fun ts us hts hts₂ hs t t' u hc ht =>
            NestRel.cast hd hp hP ih (hF ts hts) (hF₂ ts hts₂) (hR 0) hs (hg _) (hg' _) hc ht) h
        have hG₁ := AbstractionRel.graphEqAbs hd hP hΘ (fun ts hts _ _ h =>
          (hF ts hts).graphEq hd hP (NestCastLe.withinGraph (hR 0))
            (hBs ts ts ((GraphEqTel.iff hd hP hΘ _ _).2 hts)).structType.inGraph h) h
        exact ⟨h', DesRel.cast hd hp hP ih (hG f) (hG₂ f) (fun i => hR (i + 1))
          (hds hG₁ fun h => nomatch hrs.symm.trans ((hR 0).eq_plain.2.1 h)) ho⟩
termination_by structural h => h

theorem NestDesRel.cast (hd : sig.Distinct) (hp : sig.Positions)
    (hP : ∀ m, m < n → (levelRel sig ι m).IsPer) (ih : CastBelow sig ι n) {s₁ : Quality}
    {m₁ : Name → Option NestLeaf} {Γ : Scope} {ν₁ : Nesting NestLeaf Γ} {ns : List Name}
    {ds : Destructors 0 Γ ns} {θ : Subst 0 [] Γ} {S₁ : ObsRel} :
    NestDesRel sig ι n (fun m _ => levelRel sig ι m) s₁ m₁ @ν₁ ds @θ S₁ →
    ∀ {s₂ : Quality} {m₂ : Name → Option NestLeaf} {ν₂ : Nesting NestLeaf Γ} {S₂ : ObsRel}
      {σs : Nat → Nest (Term 0 [] → Prop)} {ds' : Destructors 0 Γ ns} {θ' : Subst 0 [] Γ}
      {o o' o₂ : Observations},
      NestDesRel sig ι n (fun m _ => levelRel sig ι m) s₂ m₂ @ν₂ ds @θ S₂ →
      (∀ i, NestCastLe sig ι n (ds.nestInAt m₁ @ν₁ i) (ds.nestInAt m₂ @ν₂ i) (σs i)) →
      CastDestructors sig ι n o o' o₂ σs ds ds' @θ @θ' → S₁ o o₂ → S₂ o' o₂
  | .nil, _, _, _, _, _, _, _, _, _, _, h', _, _, _ => by cases h'; exact trivial
  | .cons hν hΘ F hF _ hBresp G hG hresp _, _, _, _, _, σs, _, _, o, o', o₂, h', hR, hc,
      ⟨h, ho⟩ => by
    cases h' with
    | nested hν' => exact (hν' ((hR 0).eq_plain.1.2 hν)).elim
    | cons hν' hΘ₂ F₂ hF₂ _ hBresp₂ G₂ hG₂ hresp₂ _ =>
      cases hc with
      | cons hΘs hBs hg hg' hw f f' hf hds =>
        have hSp := TelRel.isPer hd hP (fun _ => .plain) hΘ
        have hSp₂ := TelRel.isPer hd hP (fun _ => .plain) hΘ₂
        have h' := AbstractionRel.cast hd hP hΘ hΘ₂
          (fun pf ts us => TelRel.cast hd hp hP ih hΘ hΘ (fun _ => .plain) hΘs (.of_plain _)
            (.of_plain _) pf ts us) hBs hw hBresp hBresp₂ (fun ts us hts hts₂ hs t t' u hc ht =>
            NestRel.cast hd hp hP ih (hF ts hts) (hF₂ ts hts₂) .plain hs (.plain _) (.plain _) hc
              ht) h
        have hG₁ := AbstractionRel.graphEqAbs hd hP hΘ (fun ts hts _ _ =>
          (GraphEq.iff_nest hd hP (hF ts hts) _ _).2) h
        have hG₁' := AbstractionRel.graphEqAbs hd hP hΘ₂ (fun ts hts _ _ =>
          (GraphEq.iff_nest hd hP (hF₂ ts hts) _ _).2) h'
        have hf := hf ((hR 0).eq_plain.2.2 hν) hG₁ hG₁'
        have hf₁ := GraphEqAbs.abstractionRel hd hP hΘ (fun ts hts _ _ =>
          (GraphEq.iff_nest hd hP (hF ts hts) _ _).1) hf
        have hf₂ := GraphEqAbs.abstractionRel hd hP hΘ₂ (fun ts hts _ _ =>
          (GraphEq.iff_nest hd hP (hF₂ ts hts) _ _).1) hf
        have hEp := AbstractionRel.isPer hSp
          (fun ts hts => NestRel.isPer hd hP .plain (hF ts hts)) hBresp
        have hEp₂ := AbstractionRel.isPer hSp₂
          (fun ts hts => NestRel.isPer hd hP .plain (hF₂ ts hts)) hBresp₂
        exact ⟨h', (hresp₂ _ _ (hEp₂.trans hf₂ (hEp₂.symm h')) _ _).1
          (NestDesRel.cast hd hp hP ih (hG f (hEp.left hf₁)) (hG₂ f (hEp₂.left hf₂))
            (fun i => hR (i + 1)) (hds hG₁ fun _ => hG₁')
            ((hresp _ _ (hEp.trans hf₁ (hEp.symm h)) _ _).2 ho))⟩
  | .nested hν hΘ F hF _ hBresp G hG _, _, _, _, _, σs, _, _, o, o', o₂, h', hR, hc, ⟨h, ho⟩ => by
    cases h' with
    | cons hν' => exact (hν ((hR 0).eq_plain.1.1 hν')).elim
    | nested hν' hΘ₂ F₂ hF₂ _ hBresp₂ G₂ hG₂ _ =>
      cases hc with
      | cons hΘs hBs hg hg' hw f f' hf hds =>
        have h' := AbstractionRel.cast hd hP hΘ hΘ₂
          (fun pf ts us => TelRel.cast hd hp hP ih hΘ hΘ (fun _ => .plain) hΘs (.of_plain _)
            (.of_plain _) pf ts us) hBs hw hBresp hBresp₂ (fun ts us hts hts₂ hs t t' u hc ht =>
            NestRel.cast hd hp hP ih (hF ts hts) (hF₂ ts hts₂) (hR 0) hs (hg _) (hg' _) hc ht) h
        have hG₁ := AbstractionRel.graphEqAbs hd hP hΘ (fun ts hts _ _ h =>
          (hF ts hts).graphEq hd hP (NestCastLe.withinGraph (hR 0))
            (hBs ts ts ((GraphEqTel.iff hd hP hΘ _ _).2 hts)).structType.inGraph h) h
        exact ⟨h', NestDesRel.cast hd hp hP ih (hG f) (hG₂ f) (fun i => hR (i + 1))
          (hds hG₁ fun h => (hν ((hR 0).eq_plain.2.1 h)).elim) ho⟩
termination_by structural h => h

end

/-- The casts keep the equality of the terms at each level below `n`. -/
theorem castBelow (hd : sig.Distinct) (hp : sig.Positions) :
    ∀ n, (∀ m, m < n → (levelRel sig ι m).IsPer) → CastBelow sig ι n
  | 0, _ => fun _ hm => absurd hm (Nat.not_lt_zero _)
  | n + 1, hP => fun m hm _ _ _ _ _ _ _ h hκ hn hs hc ht => by
    have ih := castBelow hd hp n fun k hk => hP k (Nat.lt_succ_of_lt hk)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hlt | rfl
    · exact ih m hlt h hκ hn hs hc ht
    · exact UnivRel.cast hd hp (fun k hk => hP k (Nat.lt_succ_of_lt hk)) ih h hκ hn hs hc ht

/-- A cast of a term between two types that the unfolding relates at a sort, one way or the other,
is equal in the graph to the terms equal to this term. -/
theorem StructTypeAt.graphEq_cast (hd : sig.Distinct) (hp : sig.Positions)
    (hP : ∀ m, m < n → (levelRel sig ι m).IsPer) {κ : Universe 0} {A B t t' u : Term 0 []}
    (h : StructTypeAt sig ι n κ A B) (hc : κ.quality = .type → CastBetween sig ι κ A B t t')
    (ht : GraphEq sig ι n A t u) : GraphEq sig ι n A t' u := by
  obtain ⟨s, F, hF, ht⟩ := ht
  exact ⟨s, F, hF, NestRel.cast hd hp hP (castBelow hd hp n hP) hF hF .plain h (.plain _) (.plain _)
    hc ht⟩

/-! ## Closed Judgments -/

/-- The cast of a closed term along the equality of two closed types is equal, in the second type,
to the terms equal to this term in the first, whatever its proof, which no step reads.
The Lean asks what the formation of the signature checks of its positions, which the RFC does not:
at a position, the equality of the terms is one that an induction or a coinduction gives, which does
not make the types after the position equal, so that they must not depend on it.

RFC: `\mathsf{cast}_\vDash` -/
theorem ValidEqTerm₀.cast (hp : sig.Positions) {κ : Universe 0} {A B u₁ u₂ : Term 0 []}
    (e : Term 0 []) (hT : ValidEqTerm₀ sig ι A B (.sort κ)) (hu : ValidEqTerm₀ sig ι u₁ u₂ A) :
    ValidEqTerm₀ sig ι (.cast κ A B e u₁) u₂ B := by
  have hd := hT.1.1
  have hu' := hu.conv hT.sortType
  cases hκ : κ.quality with
  | prop => exact hu'.prop_any hd (hT.symm.computesToProp hκ)
  | type =>
    obtain ⟨v, w, hv, hw, h₁, h₂, hs⟩ := hT.hasStruct
    rw [hκ] at h₁
    cases hs with
    | prop _ hs =>
      obtain ⟨_, _, h, -⟩ := hs
      exact nomatch (h₁.unique hd (levelRel_prop_iff.1 h).isTypeOfSort).1
    | univ n hs =>
      have hP := levelRel_isPer_lt (ι := ι) hd n
      obtain ⟨R, hR⟩ := (levelRel_struct_iff.1 hs).left
      obtain ⟨R', hR'⟩ := (levelRel_struct_iff.1 hs).symm.left
      have hT : StructTypeAt sig ι n κ A B :=
        ⟨v, w, hv, hw, .univ hκ (h₁.unique hd hR.isTypeOfSort).2 hs⟩
      have h := hT.graphEq_cast hd hp hP (t' := .cast κ A B e u₁)
        (fun _ => .inl ⟨e, u₁, .refl _, .refl _⟩)
        ((GraphEq.iff hd hP hv (.univ rfl hR) _ _).2 ((FieldRel.univ rfl hR).of_validEqTerm hv hu))
      exact (FieldRel.univ rfl hR').validEqTerm hd hw ((GraphEq.iff hd hP hw (.univ rfl hR') _ _).1
        ((hT.structType.graphEq_iff hd hP _ _).1 h))

end Sic.Core
