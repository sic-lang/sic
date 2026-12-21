module

public import Sic.Core.Meaning
public import Sic.Core.Nesting.Relation
import Sic.Core.Meaning.Equality.Properties
import Sic.Core.Syntax.Signature

/-!
# Properties of the Relations of Run Time

This module states that the relations of run time of annex 21 of RFC 36 are unique: two derivations
of `rt(U_n)` for the same type relate the same terms to the same addresses in each heap, by mutual
recursion on the graph, as the equality proves its uniqueness, of which it reads the equality of the
terms of each field and of each result.
The uniqueness of a level follows from that of the levels below it, which
`Sic/Core/Meaning/Uniqueness.lean` proves by induction on the level.
The graph of the nestings of run time is unique in the same way, at positions whose relations relate
the same terms to the same addresses.

ADE prove the irrelevance of the derivations of their relation, in
`Graded/Erasure/LogicalRelation/Irrelevance.agda`.
Their target language has no heap.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading
open Sic.Math (IsPer)

/-! ## Statements

The uniqueness of the relations of run time of a level is stated once, for the hypotheses of the
laws of the levels above it. -/

/-- The relations of run time of the types of a level are unique. -/
abbrev RunLevelRel.Unique (L : RunLevelRel) : Prop :=
  ∀ {v : Term 0 []} {R R' : RunRel}, L v R → L v R' → ∀ H t a, R H t a ↔ R' H t a

/-! ## Unfolding of a Level

The relations of run time of a level unfold into the clauses of `RunUnivRel`. -/

theorem levelRel_run_iff {sig : Signature} {ι : Interpretation} {P : Program} {n : Nat}
    {v : Term 0 []} {R : RunRel} :
    (levelRel sig ι n).run P v R ↔ RunUnivRel sig ι P n (fun m _ => levelRel sig ι m) v R := by
  rw [levelRel]

/-! ## Relations Built from Others

The relations of run time built from others relate the same terms and addresses at relations that
do, and those of the codata types keep what they relate in the heaps that extend theirs. -/

theorem RunRel.computed_congr {sig : Signature} {ι : Interpretation} {R R' : RunRel}
    (h : ∀ H t a, R H t a ↔ R' H t a) :
    ∀ H t a, R.computed sig ι H t a ↔ R'.computed sig ι H t a :=
  fun H _ a =>
    ⟨fun ⟨v, ht, hv⟩ => ⟨v, ht, (h H v a).1 hv⟩, fun ⟨v, ht, hv⟩ => ⟨v, ht, (h H v a).2 hv⟩⟩

theorem RunRel.atGrade_congr {p : Grade} {R R' : RunRel} {H : Heap} {t : Term 0 []} {a : Nat}
    (h : R H t a ↔ R' H t a) : RunRel.atGrade p R H t a ↔ RunRel.atGrade p R' H t a :=
  imp_congr_right fun _ => h

theorem RunFieldsRel.cons_congr {F F' : RunRel} {G G' : Term 0 [] → RunFieldsRel} {H : Heap}
    (hF : ∀ t a, F H t a ↔ F' H t a)
    (hG : ∀ t a, F H t a → ∀ ts as, G t H ts as ↔ G' t H ts as) :
    ∀ ts as, RunFieldsRel.cons F G H ts as ↔ RunFieldsRel.cons F' G' H ts as
  | .nil, _ => .rfl
  | .cons _ _, [] => .rfl
  | .cons t ts, a :: as =>
    ⟨fun ⟨h₁, h₂⟩ => ⟨(hF t a).1 h₁, (hG t a h₁ ts as).1 h₂⟩,
      fun ⟨h₁, h₂⟩ =>
        have h₁' := (hF t a).2 h₁
        ⟨h₁', (hG t a h₁' ts as).2 h₂⟩⟩

theorem RunFieldsRel.cons_mono {F F' : RunRel} {G G' : Term 0 [] → RunFieldsRel} {H H' : Heap}
    (hF : ∀ t a, F H t a → F' H' t a)
    (hG : ∀ t a, F H t a → ∀ ts as, G t H ts as → G' t H' ts as) :
    ∀ ts as, RunFieldsRel.cons F G H ts as → RunFieldsRel.cons F' G' H' ts as
  | .cons t ts, a :: as, ⟨h₁, h₂⟩ => ⟨hF t a h₁, hG t a h₁ ts as h₂⟩

/-- The relation of run time of the terms of the fields of a telescope is contained in a second one
on the terms that an equality of the fields relates to themselves, when the relations of the first
field and of the rest are so contained. -/
theorem RunFieldsRel.cons_meet {F F' : RunRel} {G G' : Term 0 [] → RunFieldsRel} {FE : TermRel}
    {GE : Term 0 [] → FieldsRel} {H : Heap}
    (hF : ∀ t a, FE t t → F H t a → F' H t a)
    (hG : ∀ t a, FE t t → F H t a → ∀ ts as, GE t ts ts → G t H ts as → G' t H ts as) :
    ∀ ts as, FieldsRel.cons FE GE ts ts → RunFieldsRel.cons F G H ts as →
      RunFieldsRel.cons F' G' H ts as
  | .nil, _ => fun _ => id
  | .cons _ _, [] => fun _ => id
  | .cons t ts, a :: as => fun ⟨e₁, e₂⟩ ⟨h₁, h₂⟩ => ⟨hF t a e₁ h₁, hG t a e₁ h₁ ts as e₂ h₂⟩

theorem DataType.runCtorRel_congr {j g k : Nat} {Δ : Scope} {sig : Signature} {I : Instance j g}
    {D : Name}
    {T : DataType j g k Δ} {S S' : Constructor j g k Δ → RunFieldsRel}
    (h : ∀ c ∈ T.constructors, ∀ H ts as, S c H ts as ↔ S' c H ts as) :
    ∀ H v a, T.runCtorRel sig I D S H v a ↔ T.runCtorRel sig I D S' H v a :=
  fun H _ _ =>
    ⟨fun ⟨c, hc, i, ts, as, hv, hi, ha, hs⟩ =>
        ⟨c, hc, i, ts, as, hv, hi, ha, (h c hc H ts as).1 hs⟩,
      fun ⟨c, hc, i, ts, as, hv, hi, ha, hs⟩ =>
        ⟨c, hc, i, ts, as, hv, hi, ha, (h c hc H ts as).2 hs⟩⟩

/-- `(®_c)` at two families and two instances is the same when the relations of the fields of the
constructors of the type named `D` are. -/
theorem DataType.runBlockStep_congr {j g k : Nat} {Δ : Scope} {sig : Signature}
    {I : Instance j g} {Ts : List (DataType j g k Δ)}
    {J J' : RunBlockFamily → Constructor j g k Δ → Term 0 [] → RunFieldsRel} {X Y : RunBlockFamily}
    {D : Name} {A A' : Term 0 []}
    (h : ∀ T ∈ Ts, T.name = D → ∀ c ∈ T.constructors, ∀ H ts as,
      J X c A H ts as ↔ J' Y c A' H ts as) (x : Heap × Term 0 [] × Nat) :
    DataType.runBlockStep sig I Ts J X D A x ↔ DataType.runBlockStep sig I Ts J' Y D A' x :=
  ⟨fun ⟨T, hT, hD, hc⟩ =>
      ⟨T, hT, hD, (DataType.runCtorRel_congr (h T hT hD) _ _ _).1 hc⟩,
    fun ⟨T, hT, hD, hc⟩ =>
      ⟨T, hT, hD, (DataType.runCtorRel_congr (h T hT hD) _ _ _).2 hc⟩⟩

/-- `(®_μ)` is the same at two instances that `E` relates. -/
theorem DataType.runBlockRel_eq {j g k : Nat} {Δ : Scope} {sig : Signature} {I : Instance j g}
    {Ts : List (DataType j g k Δ)} {E : IndexRel (Term 0 [])}
    {J : RunBlockFamily → Constructor j g k Δ → Term 0 [] → RunFieldsRel} {D : Name}
    {A A' : Term 0 []} (hA : E D A A') :
    DataType.runBlockRel sig I Ts E J D A = DataType.runBlockRel sig I Ts E J D A' := by
  unfold DataType.runBlockRel
  rw [Family.Respects.eq Family.lfp_respects hA]

/-- `(®_μ)` is the same at an instance of the supports of two relations between the instances,
when the relations of the fields are the same on both supports. -/
theorem DataType.runBlockRel_iff {j g k : Nat} {Δ : Scope} {sig : Signature} {I : Instance j g}
    {Ts : List (DataType j g k Δ)} {E₁ E₂ : IndexRel (Term 0 [])}
    {J₁ J₂ : RunBlockFamily → Constructor j g k Δ → Term 0 [] → RunFieldsRel}
    (hE₁ : ∀ D, IsPer (E₁ D)) (hE₂ : ∀ D, IsPer (E₂ D))
    (hm₁ : Family.Mono E₁ (DataType.runBlockStep sig I Ts J₁))
    (hm₂ : Family.Mono E₂ (DataType.runBlockStep sig I Ts J₂))
    (hb₁ : ∀ X : RunBlockFamily, X.Respects E₁ → ∀ T ∈ Ts, ∀ c ∈ T.constructors,
      ∀ A A', E₁ T.name A A' → ∀ H ts as, J₁ X c A H ts as ↔ J₁ X c A' H ts as)
    (hb₂ : ∀ X : RunBlockFamily, X.Respects E₂ → ∀ T ∈ Ts, ∀ c ∈ T.constructors,
      ∀ A A', E₂ T.name A A' → ∀ H ts as, J₂ X c A H ts as ↔ J₂ X c A' H ts as)
    (hag : ∀ X : RunBlockFamily, X.Respects E₁ → X.Respects E₂ → ∀ T ∈ Ts,
      ∀ c ∈ T.constructors, ∀ A, E₁ T.name A A → E₂ T.name A A →
        ∀ H ts as, J₁ X c A H ts as ↔ J₂ X c A H ts as)
    {D : Name} {A : Term 0 []} (h₁ : E₁ D A A) (h₂ : E₂ D A A) (H : Heap) (v : Term 0 [])
    (a : Nat) :
    DataType.runBlockRel sig I Ts E₁ J₁ D A H v a ↔ DataType.runBlockRel sig I Ts E₂ J₂ D A H v a :=
  Family.lfp_iff (F₁ := DataType.runBlockStep sig I Ts J₁) (F₂ := DataType.runBlockStep sig I Ts J₂)
    hE₁ hE₂ (fun X hX _ _ _ hA => DataType.runBlockStep_congr fun T hT hD c hc =>
      hb₁ X hX T hT c hc _ _ (hD ▸ hA))
    (fun X hX _ _ _ hA => DataType.runBlockStep_congr fun T hT hD c hc =>
      hb₂ X hX T hT c hc _ _ (hD ▸ hA))
    hm₁ hm₂
    (fun X hX₁ hX₂ _ _ hA₁ hA₂ => DataType.runBlockStep_congr fun T hT hD c hc =>
      hag X hX₁ hX₂ T hT c hc _ (hD ▸ hA₁) (hD ▸ hA₂))
    h₁ h₂ (H, v, a)

/-- `(®_μ)` is `(®_c)` of itself on the support of `E`. -/
theorem DataType.runBlockRel_inv {j g k : Nat} {Δ : Scope} {sig : Signature} {I : Instance j g}
    {Ts : List (DataType j g k Δ)} {E : IndexRel (Term 0 [])}
    {J : RunBlockFamily → Constructor j g k Δ → Term 0 [] → RunFieldsRel}
    (hE : ∀ D, IsPer (E D)) (hm : Family.Mono E (DataType.runBlockStep sig I Ts J))
    (hb : ∀ X : RunBlockFamily, X.Respects E → ∀ T ∈ Ts, ∀ c ∈ T.constructors,
      ∀ A A', E T.name A A' → ∀ H ts as, J X c A H ts as ↔ J X c A' H ts as)
    {D : Name} {A : Term 0 []} (hA : E D A A) {H : Heap} {v : Term 0 []} {a : Nat}
    (h : DataType.runBlockRel sig I Ts E J D A H v a) :
    ∃ T ∈ Ts, T.name = D ∧ T.runCtorRel sig I D
      (fun c => J (Family.lfp E (DataType.runBlockStep sig I Ts J)) c A) H v a :=
  Family.lfp_inv hE hm (fun X hX _ _ _ hA => DataType.runBlockStep_congr fun T hT hD c hc =>
    hb X hX T hT c hc _ _ (hD ▸ hA)) hA h

/-- `(®_μ)` is closed under `(®_c)` on the support of `E`. -/
theorem DataType.runBlockRel_fold {j g k : Nat} {Δ : Scope} {sig : Signature} {I : Instance j g}
    {Ts : List (DataType j g k Δ)} {E : IndexRel (Term 0 [])}
    {J : RunBlockFamily → Constructor j g k Δ → Term 0 [] → RunFieldsRel}
    (hm : Family.Mono E (DataType.runBlockStep sig I Ts J)) {T : DataType j g k Δ} (hT : T ∈ Ts)
    {A : Term 0 []} (hA : E T.name A A) {H : Heap} {v : Term 0 []} {a : Nat}
    (h : T.runCtorRel sig I T.name
      (fun c => J (Family.lfp E (DataType.runBlockStep sig I Ts J)) c A) H v a) :
    DataType.runBlockRel sig I Ts E J T.name A H v a :=
  Family.lfp_closed hm T.name A hA (H, v, a) ⟨T, hT, rfl, h⟩

/-- `(®_μ)` given by a datum is contained in the one that a second datum gives, at an instance of
the support of the second one, when the relations of the fields are so contained at an instance of
both supports for families so contained. -/
theorem DataType.runBlockRel_mono_of {j g k : Nat} {Δ : Scope} {sig : Signature}
    {I : Instance j g} {Ts : List (DataType j g k Δ)} {E₁ E₂ : IndexRel (Term 0 [])}
    {J₁ J₂ : RunBlockFamily → Constructor j g k Δ → Term 0 [] → RunFieldsRel}
    (hE₁ : ∀ D, IsPer (E₁ D)) (hE₂ : ∀ D, IsPer (E₂ D))
    (hb₁ : ∀ X : RunBlockFamily, X.Respects E₁ → ∀ T ∈ Ts, ∀ c ∈ T.constructors,
      ∀ A A', E₁ T.name A A' → ∀ H ts as, J₁ X c A H ts as ↔ J₁ X c A' H ts as)
    (hm₂ : Family.Mono E₂ (DataType.runBlockStep sig I Ts J₂))
    (hJ : ∀ X Y : RunBlockFamily, X.Respects E₁ → Y.Respects E₂ → (∀ D b x, X D b x → Y D b x) →
      ∀ T ∈ Ts, ∀ c ∈ T.constructors, ∀ A, E₁ T.name A A → E₂ T.name A A → ∀ H ts as,
        J₁ X c A H ts as → J₂ Y c A H ts as)
    {D : Name} {A : Term 0 []} (h₂ : E₂ D A A) {H : Heap} {v : Term 0 []} {a : Nat}
    (h : DataType.runBlockRel sig I Ts E₁ J₁ D A H v a) :
    DataType.runBlockRel sig I Ts E₂ J₂ D A H v a :=
  Family.lfp_rel (F₁ := DataType.runBlockStep sig I Ts J₁)
    (F₂ := DataType.runBlockStep sig I Ts J₂) (fun x x' => x' = x) hE₁ hE₂
    (fun X hX _ _ _ hA => DataType.runBlockStep_congr fun T hT hD c hc =>
      hb₁ X hX T hT c hc _ _ (hD ▸ hA))
    hm₂
    (fun X Y hX hY hXY _ A hA₁ hA₂ _ _ ⟨T, hT, hD, c, hc, i, ts, as, hv, hi, ha, hs⟩ hx => by
      subst hx
      exact ⟨T, hT, hD, c, hc, i, ts, as, hv, hi, ha, hJ X Y hX hY
        (fun D b x h => hXY D b x x h rfl) T hT c hc A (hD ▸ hA₁) (hD ▸ hA₂) _ ts as hs⟩)
    h₂ h rfl

/-- `(®_μ)` given by a datum is contained in the one that a third datum gives, at an instance of the
support of the third one, on the terms that `(eq_μ)` given by a second datum relates to themselves,
when the relations of the fields are so contained at an instance of the three supports for families
so contained. -/
theorem DataType.runBlockRel_meet_of {j g k : Nat} {Δ : Scope} {sig : Signature}
    {I : Instance j g} {Ts : List (DataType j g k Δ)} {E₁ E₂ E₃ : IndexRel (Term 0 [])}
    {J₁ J₃ : RunBlockFamily → Constructor j g k Δ → Term 0 [] → RunFieldsRel}
    {G : BlockFamily → Constructor j g k Δ → Term 0 [] → FieldsRel}
    (hE₁ : ∀ D, IsPer (E₁ D)) (hE₂ : ∀ D, IsPer (E₂ D)) (hE₃ : ∀ D, IsPer (E₃ D))
    (hb₁ : ∀ X : RunBlockFamily, X.Respects E₁ → ∀ T ∈ Ts, ∀ c ∈ T.constructors,
      ∀ A A', E₁ T.name A A' → ∀ H ts as, J₁ X c A H ts as ↔ J₁ X c A' H ts as)
    (hm₂ : Family.Mono E₂ (DataType.blockStep Ts G))
    (hb₂ : Family.Bisim E₂ (DataType.blockStep Ts G))
    (hm₃ : Family.Mono E₃ (DataType.runBlockStep sig I Ts J₃))
    (hn : (Ts.map (·.name)).Nodup) (hc : ∀ T ∈ Ts, (T.constructors.map (·.name)).Nodup)
    (hJ : ∀ (X : RunBlockFamily) (Y : BlockFamily) (Z : RunBlockFamily), X.Respects E₁ →
      Y.Respects E₂ → Z.Respects E₃ →
      (∀ D b H v a, X D b (H, v, a) → Y D b (v, v) → Z D b (H, v, a)) →
      ∀ T ∈ Ts, ∀ c ∈ T.constructors, ∀ A, E₁ T.name A A → E₂ T.name A A → E₃ T.name A A →
        ∀ H ts as, J₁ X c A H ts as → G Y c A ts ts → J₃ Z c A H ts as)
    {D : Name} {A : Term 0 []} (h₃ : E₃ D A A) {H : Heap} {v : Term 0 []} {a : Nat}
    (h : DataType.runBlockRel sig I Ts E₁ J₁ D A H v a) (h' : DataType.blockRel Ts E₂ G D A v v) :
    DataType.runBlockRel sig I Ts E₃ J₃ D A H v a :=
  Family.lfp_meet (F₁ := DataType.runBlockStep sig I Ts J₁) (F₂ := DataType.blockStep Ts G)
    (F₃ := DataType.runBlockStep sig I Ts J₃) (fun x y => y = (x.2.1, x.2.1)) hE₁ hE₂ hE₃
    (fun X hX _ _ _ hA => DataType.runBlockStep_congr fun T hT hD c hc =>
      hb₁ X hX T hT c hc _ _ (hD ▸ hA))
    hm₂ hb₂ hm₃
    (fun X Y Z hX hY hZ hXYZ _ A hA₁ hA₂ hA₃ x y ⟨T, hT, hD, c, hcm, i, ts, as, hv, hi, ha, hs⟩
        ⟨T', hT', hD', c', hcm', ts', us', hv', hw', hs'⟩ hxy => by
      subst hxy
      cases List.eq_of_nodup_map hn hT' hT (hD'.trans hD.symm)
      obtain ⟨-, hcn, rfl⟩ := hv.inj hv'
      obtain ⟨-, -, rfl⟩ := hv.inj hw'
      cases List.eq_of_nodup_map (hc T hT) hcm hcm' hcn
      exact ⟨T, hT, hD, c, hcm, i, ts, as, hv, hi, ha, hJ X Y Z hX hY hZ
        (fun D b H v a hx hy => hXYZ D b (H, v, a) (v, v) hx hy rfl) T hT c hcm A (hD ▸ hA₁)
        (hD ▸ hA₂) (hD ▸ hA₃) _ ts as hs hs'⟩)
    h₃ h h' rfl

theorem runCorecRel_mono {D : Name} {S S' : RunObsRel} {H H' : Heap}
    (h : ∀ o a, S H o a → S' H' o a) {v : Term 0 []} {a : Nat} :
    runCorecRel D S H v a → runCorecRel D S' H' v a :=
  fun ⟨o, hv, hs⟩ => ⟨o, hv, h o a hs⟩

/-- `(®_d)` at two families and two instances is the same when the relations of the observations
of the type named `D` are. -/
theorem CodataType.runBlockStep_congr {j g k : Nat} {Δ : Scope} {Ts : List (CodataType j g k Δ)}
    {J J' : RunBlockFamily → CodataType j g k Δ → Term 0 [] → RunObsRel} {X Y : RunBlockFamily}
    {D : Name} {A A' : Term 0 []}
    (h : ∀ T ∈ Ts, T.name = D → ∀ H o a, J X T A H o a ↔ J' Y T A' H o a)
    (x : Heap × Term 0 [] × Nat) :
    CodataType.runBlockStep Ts J X D A x ↔ CodataType.runBlockStep Ts J' Y D A' x :=
  ⟨fun ⟨T, hT, hD, hc⟩ =>
      ⟨T, hT, hD, runCorecRel_mono (fun o a => (h T hT hD _ o a).1) hc⟩,
    fun ⟨T, hT, hD, hc⟩ =>
      ⟨T, hT, hD, runCorecRel_mono (fun o a => (h T hT hD _ o a).2) hc⟩⟩

/-- `(®_ν)` is the same at two instances that `E` relates. -/
theorem CodataType.runBlockRel_eq {j g k : Nat} {Δ : Scope} {Ts : List (CodataType j g k Δ)}
    {E : IndexRel (Term 0 [])} {J : RunBlockFamily → CodataType j g k Δ → Term 0 [] → RunObsRel}
    {D : Name} {A A' : Term 0 []} (hA : E D A A') :
    CodataType.runBlockRel Ts E J D A = CodataType.runBlockRel Ts E J D A' := by
  unfold CodataType.runBlockRel
  rw [Family.Respects.eq Family.gfp_respects hA]

/-- `(®_ν)` is the same at an instance of the supports of two relations between the instances,
when the relations of the destructors are the same on both supports. -/
theorem CodataType.runBlockRel_iff {j g k : Nat} {Δ : Scope} {Ts : List (CodataType j g k Δ)}
    {E₁ E₂ : IndexRel (Term 0 [])}
    {J₁ J₂ : RunBlockFamily → CodataType j g k Δ → Term 0 [] → RunObsRel}
    (hE₁ : ∀ D, IsPer (E₁ D)) (hE₂ : ∀ D, IsPer (E₂ D))
    (hm₁ : Family.Mono E₁ (CodataType.runBlockStep Ts J₁))
    (hm₂ : Family.Mono E₂ (CodataType.runBlockStep Ts J₂))
    (hb₁ : ∀ X : RunBlockFamily, X.Respects E₁ → ∀ T ∈ Ts,
      ∀ A A', E₁ T.name A A' → ∀ H o a, J₁ X T A H o a ↔ J₁ X T A' H o a)
    (hb₂ : ∀ X : RunBlockFamily, X.Respects E₂ → ∀ T ∈ Ts,
      ∀ A A', E₂ T.name A A' → ∀ H o a, J₂ X T A H o a ↔ J₂ X T A' H o a)
    (hag : ∀ X : RunBlockFamily, X.Respects E₁ → X.Respects E₂ → ∀ T ∈ Ts, ∀ A,
      E₁ T.name A A → E₂ T.name A A → ∀ H o a, J₁ X T A H o a ↔ J₂ X T A H o a)
    {D : Name} {A : Term 0 []} (h₁ : E₁ D A A) (h₂ : E₂ D A A) (H : Heap) (v : Term 0 [])
    (a : Nat) :
    CodataType.runBlockRel Ts E₁ J₁ D A H v a ↔ CodataType.runBlockRel Ts E₂ J₂ D A H v a :=
  Family.gfp_iff (F₁ := CodataType.runBlockStep Ts J₁) (F₂ := CodataType.runBlockStep Ts J₂)
    hE₁ hE₂ (fun X hX _ _ _ hA => CodataType.runBlockStep_congr fun T hT hD =>
      hb₁ X hX T hT _ _ (hD ▸ hA))
    (fun X hX _ _ _ hA => CodataType.runBlockStep_congr fun T hT hD =>
      hb₂ X hX T hT _ _ (hD ▸ hA))
    hm₁ hm₂
    (fun X hX₁ hX₂ _ _ hA₁ hA₂ => CodataType.runBlockStep_congr fun T hT hD =>
      hag X hX₁ hX₂ T hT _ (hD ▸ hA₁) (hD ▸ hA₂))
    h₁ h₂ (H, v, a)

/-- `(®_ν)` is consistent with `(®_d)` on the support of `E`. -/
theorem CodataType.runBlockRel_unfold {j g k : Nat} {Δ : Scope} {Ts : List (CodataType j g k Δ)}
    {E : IndexRel (Term 0 [])} {J : RunBlockFamily → CodataType j g k Δ → Term 0 [] → RunObsRel}
    (hm : Family.Mono E (CodataType.runBlockStep Ts J)) (hn : (Ts.map (·.name)).Nodup)
    {T : CodataType j g k Δ} (hT : T ∈ Ts) {A : Term 0 []} (hA : E T.name A A) {H : Heap}
    {v : Term 0 []} {a : Nat} (h : CodataType.runBlockRel Ts E J T.name A H v a) :
    runCorecRel T.name (J (Family.gfp E (CodataType.runBlockStep Ts J)) T A) H v a :=
  have ⟨_, hT', hD, hc⟩ := Family.gfp_consistent hm T.name A hA (H, v, a) h
  List.eq_of_nodup_map hn hT' hT hD ▸ hc

/-- `(®_ν)` is closed under `(®_d)` on the support of `E`. -/
theorem CodataType.runBlockRel_fold {j g k : Nat} {Δ : Scope} {Ts : List (CodataType j g k Δ)}
    {E : IndexRel (Term 0 [])} {J : RunBlockFamily → CodataType j g k Δ → Term 0 [] → RunObsRel}
    (hE : ∀ D, IsPer (E D)) (hm : Family.Mono E (CodataType.runBlockStep Ts J))
    (hb : ∀ X : RunBlockFamily, X.Respects E → ∀ T ∈ Ts,
      ∀ A A', E T.name A A' → ∀ H o a, J X T A H o a ↔ J X T A' H o a)
    {T : CodataType j g k Δ} (hT : T ∈ Ts) {A : Term 0 []} (hA : E T.name A A) {H : Heap}
    {v : Term 0 []} {a : Nat}
    (h : runCorecRel T.name (J (Family.gfp E (CodataType.runBlockStep Ts J)) T A) H v a) :
    CodataType.runBlockRel Ts E J T.name A H v a :=
  Family.gfp_fold hE hm (fun X hX _ _ _ hA => CodataType.runBlockStep_congr fun T hT hD =>
    hb X hX T hT _ _ (hD ▸ hA)) hA ⟨T, hT, rfl, h⟩

/-- Reads `(®_ν)` as `(®_d)` for a type whose relation of the destructors reads no relation of the
block, such as a type without recursive destructor. -/
theorem CodataType.runBlockRel_iff_runCorecRel {j g k : Nat} {Δ : Scope}
    {Ts : List (CodataType j g k Δ)} {E : IndexRel (Term 0 [])}
    {J : RunBlockFamily → CodataType j g k Δ → Term 0 [] → RunObsRel} (hE : ∀ D, IsPer (E D))
    (hm : Family.Mono E (CodataType.runBlockStep Ts J)) (hn : (Ts.map (·.name)).Nodup)
    {T : CodataType j g k Δ} (hT : T ∈ Ts) {A : Term 0 []} (hA : E T.name A A) {S₀ : RunObsRel}
    (h : ∀ X : RunBlockFamily, X.Respects E → ∀ A', E T.name A A' →
      ∀ H o a, J X T A' H o a ↔ S₀ H o a) (H : Heap) (v : Term 0 []) (a : Nat) :
    CodataType.runBlockRel Ts E J T.name A H v a ↔ runCorecRel T.name S₀ H v a := by
  let P : RunBlockFamily := fun D b x =>
    D = T.name ∧ E D A b ∧ runCorecRel T.name S₀ x.1 x.2.1 x.2.2
  have hP : P.Respects E := fun D b b' hb x => and_congr_right fun _ =>
    and_congr_left' ⟨fun h => (hE D).trans h hb, fun h => (hE D).trans h ((hE D).symm hb)⟩
  refine ⟨fun hv => ?_, fun hc => ?_⟩
  · obtain ⟨o, ho, hJ⟩ := CodataType.runBlockRel_unfold hm hn hT hA hv
    exact ⟨o, ho, (h _ Family.gfp_respects A hA H o a).1 hJ⟩
  · refine Family.gfp_coind hE hm hP (fun D b _ x ⟨hD, hAb, o, ho, hJ⟩ => ?_) hA ⟨rfl, hA, hc⟩
    subst hD
    exact ⟨T, hT, rfl, o, ho, (h _ (fun D b b' hb x => or_congr (Family.gfp_respects D b b' hb x)
      (hP D b b' hb x)) b hAb x.1 o x.2.2).2 hJ⟩

/-- `(®_ν)` given by a datum is contained in the one that a second datum gives, at an instance of
both supports, when the relations of the destructors are so contained at an instance of both
supports for families so contained. -/
theorem CodataType.runBlockRel_mono_of {j g k : Nat} {Δ : Scope} {Ts : List (CodataType j g k Δ)}
    {E₁ E₂ : IndexRel (Term 0 [])}
    {J₁ J₂ : RunBlockFamily → CodataType j g k Δ → Term 0 [] → RunObsRel}
    (hE₁ : ∀ D, IsPer (E₁ D)) (hE₂ : ∀ D, IsPer (E₂ D))
    (hm₁ : Family.Mono E₁ (CodataType.runBlockStep Ts J₁))
    (hb₂ : ∀ X : RunBlockFamily, X.Respects E₂ → ∀ T ∈ Ts,
      ∀ A A', E₂ T.name A A' → ∀ H o a, J₂ X T A H o a ↔ J₂ X T A' H o a)
    (hJ : ∀ X Y : RunBlockFamily, X.Respects E₁ → Y.Respects E₂ → (∀ D b x, X D b x → Y D b x) →
      ∀ T ∈ Ts, ∀ A, E₁ T.name A A → E₂ T.name A A → ∀ H o a, J₁ X T A H o a → J₂ Y T A H o a)
    {D : Name} {A : Term 0 []} (h₁ : E₁ D A A) {H : Heap} {v : Term 0 []}
    {a : Nat} (h : CodataType.runBlockRel Ts E₁ J₁ D A H v a) :
    CodataType.runBlockRel Ts E₂ J₂ D A H v a :=
  Family.gfp_rel (F₁ := CodataType.runBlockStep Ts J₁) (F₂ := CodataType.runBlockStep Ts J₂)
    (fun x x' => x' = x) hE₁ hE₂ hm₁
    (fun X hX _ _ _ hA => CodataType.runBlockStep_congr fun T hT hD =>
      hb₂ X hX T hT _ _ (hD ▸ hA))
    (fun X Y hX hY hXY _ A hA₁ hA₂ _ _ ⟨T, hT, hD, hc⟩ hx => by
      subst hx
      exact ⟨T, hT, hD, runCorecRel_mono (fun o a => hJ X Y hX hY
        (fun D b x h => hXY D b x x h rfl) T hT A (hD ▸ hA₁) (hD ▸ hA₂) _ o a) hc⟩)
    h₁ h rfl

/-- `(®_ν)` given by a datum is contained in the one that a third datum gives, at an instance of the
three supports, on the terms that `(eq_ν)` given by a second datum relates to themselves, when the
relations of the destructors are so contained at an instance of the three supports for families
so contained. -/
theorem CodataType.runBlockRel_meet_of {j g k : Nat} {Δ : Scope}
    {Ts : List (CodataType j g k Δ)} {E₁ E₂ E₃ : IndexRel (Term 0 [])}
    {J₁ J₃ : RunBlockFamily → CodataType j g k Δ → Term 0 [] → RunObsRel}
    {G : BlockFamily → CodataType j g k Δ → Term 0 [] → ObsRel}
    (hE₁ : ∀ D, IsPer (E₁ D)) (hE₂ : ∀ D, IsPer (E₂ D)) (hE₃ : ∀ D, IsPer (E₃ D))
    (hm₁ : Family.Mono E₁ (CodataType.runBlockStep Ts J₁))
    (hm₂ : Family.Mono E₂ (CodataType.blockStep Ts G))
    (hb₃ : ∀ X : RunBlockFamily, X.Respects E₃ → ∀ T ∈ Ts,
      ∀ A A', E₃ T.name A A' → ∀ H o a, J₃ X T A H o a ↔ J₃ X T A' H o a)
    (hn : (Ts.map (·.name)).Nodup)
    (hJ : ∀ (X : RunBlockFamily) (Y : BlockFamily) (Z : RunBlockFamily), X.Respects E₁ →
      Y.Respects E₂ → Z.Respects E₃ →
      (∀ D b H v a, X D b (H, v, a) → Y D b (v, v) → Z D b (H, v, a)) →
      ∀ T ∈ Ts, ∀ A, E₁ T.name A A → E₂ T.name A A → E₃ T.name A A →
        ∀ H o a, J₁ X T A H o a → G Y T A o o → J₃ Z T A H o a)
    {D : Name} {A : Term 0 []} (h₁ : E₁ D A A) (h₂ : E₂ D A A) {H : Heap} {v : Term 0 []}
    {a : Nat} (h : CodataType.runBlockRel Ts E₁ J₁ D A H v a)
    (h' : CodataType.blockRel Ts E₂ G D A v v) :
    CodataType.runBlockRel Ts E₃ J₃ D A H v a :=
  Family.gfp_meet (F₁ := CodataType.runBlockStep Ts J₁) (F₂ := CodataType.blockStep Ts G)
    (F₃ := CodataType.runBlockStep Ts J₃) (fun x y => y = (x.2.1, x.2.1)) hE₁ hE₂ hE₃ hm₁ hm₂
    (fun X hX _ _ _ hA => CodataType.runBlockStep_congr fun T hT hD =>
      hb₃ X hX T hT _ _ (hD ▸ hA))
    (fun X Y Z hX hY hZ hXYZ _ A hA₁ hA₂ hA₃ x y ⟨T, hT, hD, o, hv, hs⟩
        ⟨T', hT', hD', o₁, o₂, hv₁, hv₂, hs'⟩ hxy => by
      subst hxy
      cases List.eq_of_nodup_map hn hT' hT (hD'.trans hD.symm)
      cases hv.unique hv₁
      cases hv.unique hv₂
      exact ⟨T, hT, hD, o, hv, hJ X Y Z hX hY hZ
        (fun D b H v a hx hy => hXYZ D b (H, v, a) (v, v) hx hy rfl) T hT A (hD ▸ hA₁)
        (hD ▸ hA₂) (hD ▸ hA₃) _ o _ hs hs'⟩)
    h₁ h₂ h h' rfl

/-! ### Positions

The relation of run time at a position does not depend on how the levels of its instance are
written, and it is the family itself at an instance of the support of a relation that the family
respects and that holds the instances equal to it up to the values of their levels. -/

theorem RunBlockFamily.leaf_levelEquiv {sig : Signature} {ι : Interpretation}
    (X : RunBlockFamily) (D : Name) {A A' : Term 0 []} (h : Term.LevelEquiv A A') :
    X.leaf sig ι D A = X.leaf sig ι D A' :=
  funext fun _ => funext fun _ => funext fun _ =>
    propext ⟨fun hX B hB => hX B (h.trans hB), fun hX B hB => hX B (h.symm.trans hB)⟩

theorem RunBlockFamily.leaf_iff {sig : Signature} {ι : Interpretation}
    {E : IndexRel (Term 0 [])} (hr : E.KeepsSupport Term.LevelEquiv) {X : RunBlockFamily}
    (hX : X.Respects E) {D : Name} {A : Term 0 []} (hA : E D A A) (H : Heap) (t : Term 0 [])
    (a : Nat) :
    X.leaf sig ι D A H t a ↔ RunRel.computed sig ι (fun H v a => X D A (H, v, a)) H t a :=
  ⟨fun h => h A (Term.LevelEquiv.refl A), fun h B hB =>
    (RunRel.computed_congr (fun H v a => hX D A B (hr D A B hB hA) (H, v, a)) H t a).1 h⟩

/-- The relation of run time at a position grows with the family. -/
theorem RunBlockFamily.leaf_mono {sig : Signature} {ι : Interpretation} {X Y : RunBlockFamily}
    (hXY : ∀ D b x, X D b x → Y D b x) (D : Name) (B : Term 0 []) (H : Heap) (t : Term 0 [])
    (a : Nat) : X.leaf sig ι D B H t a → Y.leaf sig ι D B H t a :=
  fun hx A' hA' =>
    have ⟨v, hv, hx'⟩ := hx A' hA'
    ⟨v, hv, hXY D A' _ hx'⟩

/-- The relation of run time at a position is contained in that of a third family, on the terms
that the equality at the position relates to themselves, when the families are so contained. -/
theorem RunBlockFamily.leaf_meet {sig : Signature} {ι : Interpretation} (hd : sig.Distinct)
    {X : RunBlockFamily} {Y : BlockFamily} {Z : RunBlockFamily}
    (hXYZ : ∀ D b H v a, X D b (H, v, a) → Y D b (v, v) → Z D b (H, v, a)) (D : Name)
    (B : Term 0 []) (H : Heap) (t : Term 0 []) (a : Nat) :
    Y.leaf sig ι D B t t → X.leaf sig ι D B H t a → Z.leaf sig ι D B H t a :=
  fun he hx A' hA' => by
    obtain ⟨v, hv, hx'⟩ := hx A' hA'
    obtain ⟨v₁, v₂, h₁, h₂, hy⟩ := he A' hA'
    cases Computesι.det hd hv h₁
    cases Computesι.det hd hv h₂
    exact ⟨v, hv, hXYZ D A' H v a hx' hy⟩

theorem RunAbstractionRel.mono {P : Program} {ps : List Parameter} {i : Nat}
    {ψ : ResultOwnership Grade ps.length} {ς : Grade}
    {SΘ SΘ' : RunFieldsRel} {F F' : Terms 0 [] → RunRel}
    (hS : ∀ H ts bs, SΘ' H ts bs → SΘ H ts bs)
    (hF : ∀ H (ts : Args 0 [] ps) bs, SΘ' H ts.terms bs →
      ∀ H' t w, F ts.terms H' t w → F' ts.terms H' t w)
    {f : Term 0 (Scope.extend [] ps.length)} {H : Heap} {a : Nat} :
    RunAbstractionRel P i ψ ς SΘ F f H a → RunAbstractionRel P i ψ ς SΘ' F' f H a :=
  fun h H' hH ts bs hts ϖ =>
    have ⟨w, H'', R, he, hr⟩ := h H' hH ts bs (hS H' ts.terms bs hts) ϖ
    ⟨w, H'', R, he, hF H' ts bs hts H'' _ w hr⟩

theorem RunAbstractionRel.congr {P : Program} {ps : List Parameter} {i : Nat}
    {ψ : ResultOwnership Grade ps.length} {ς : Grade}
    {SΘ SΘ' : RunFieldsRel} {F F' : Terms 0 [] → RunRel}
    (hS : ∀ H ts bs, SΘ H ts bs ↔ SΘ' H ts bs)
    (hF : ∀ H (ts : Args 0 [] ps) bs, SΘ H ts.terms bs →
      ∀ H' t w, F ts.terms H' t w ↔ F' ts.terms H' t w)
    {f : Term 0 (Scope.extend [] ps.length)} {H : Heap} {a : Nat} :
    RunAbstractionRel P i ψ ς SΘ F f H a ↔ RunAbstractionRel P i ψ ς SΘ' F' f H a :=
  ⟨fun h H' hH ts bs hts ϖ =>
      have hts' := (hS H' ts.terms bs).2 hts
      have ⟨w, H'', R, he, hr⟩ := h H' hH ts bs hts' ϖ
      ⟨w, H'', R, he, (hF H' ts bs hts' H'' _ w).1 hr⟩,
    fun h H' hH ts bs hts ϖ =>
      have ⟨w, H'', R, he, hr⟩ := h H' hH ts bs ((hS H' ts.terms bs).1 hts) ϖ
      ⟨w, H'', R, he, (hF H' ts bs hts H'' _ w).2 hr⟩⟩

/-! ## A Type Has One Level and One Sort

A type that `rt(U_n)` gives is a type of the universes at the level `n`, of one level and not a
proposition, in a signature whose names are distinct. -/

theorem RunUnivRel.isTypeOfSort {sig : Signature} {ι : Interpretation} {P : Program} {n : Nat}
    {below : LevelRel.Below n} {v : Term 0 []} {R : RunRel} (h : RunUnivRel sig ι P n below v R) :
    v.IsTypeOfSort sig .type n := by
  cases h with
  | univ hl hk => subst hk; exact .univ _ hl rfl
  | prop hl hk => subst hk; exact .univ _ hl rfl
  | data h hI hv hs hn =>
    exact hs ▸ hn ▸ .inst h.1 (h.2.2 ▸ TypeDeclaration.name_mem_names h.2.1) hI hv
  | codata h hI hv hs hn =>
    exact hs ▸ hn ▸ .inst h.1 (h.2.2 ▸ TypeDeclaration.codata_name_mem_names h.2.1) hI hv

theorem RunUnivRel.level {sig : Signature} {ι : Interpretation} {P : Program} {n m : Nat}
    {below₁ : LevelRel.Below n} {below₂ : LevelRel.Below m} {v : Term 0 []} {R R' : RunRel}
    (hd : sig.Distinct) (h : RunUnivRel sig ι P n below₁ v R)
    (h' : RunUnivRel sig ι P m below₂ v R') : n = m :=
  (h.isTypeOfSort.unique hd h'.isTypeOfSort).2

theorem RunUnivRel.not_prop {sig : Signature} {ι : Interpretation} {P : Program} {n m : Nat}
    {below₁ : LevelRel.Below n} {below₂ : LevelRel.Below m} {v : Term 0 []} {R : RunRel}
    {b : Prop} (hd : sig.Distinct) (h : RunUnivRel sig ι P n below₁ v R)
    (h' : PropRel sig ι m below₂ v b) : False :=
  nomatch (h.isTypeOfSort.unique hd h'.isTypeOfSort).1

/-! ## The Relation of Run Time Reads the Equality

The relation of run time of the fields of a telescope without position relates only terms that the
equality gives to them. -/

theorem RunTelRel.fieldsRel {sig : Signature} {ι : Interpretation} {P : Program} {n : Nat}
    (hd : sig.Distinct) (ihm : ∀ m, m < n → (levelRel sig ι m).IsPer)
    {rs : Nat → Nest RunNestLeaf} {ps : List Parameter} {Θ : Telescope 0 [] ps}
    {RΘ : RunFieldsRel} :
    RunTelRel sig ι P n (fun m _ => levelRel sig ι m) rs Θ RΘ → (∀ i, rs i = .plain) →
      ∀ (rs' : Nat → Nest NestLeaf) (SΘ : FieldsRel),
        TelRel sig ι n (fun m _ => levelRel sig ι m) .type rs' Θ SΘ → (∀ i, rs' i = .plain) →
        ∀ H ts bs, RΘ H ts bs → SΘ ts ts
  | .nil, _, _, _, h', _, _, ts, bs, hr => by
    cases h'
    match ts, bs, hr with
    | .nil, [], _ => trivial
  | .cons hA hF _ _ hG _, hn, _, _, h', hn', H, ts, bs, hr => by
    refine TelRel.cons_inv h' (hn' 0) fun _ _ hA' hF' _ hG' _ => ?_
    cases Computesι.det hd hA hA'
    have hFF := FieldRel.unique hd ihm hF _ _ hF'
    match ts, bs, hr with
    | .cons t ts, _ :: bs, ⟨⟨htt, _⟩, hg⟩ =>
      exact ⟨(hFF t t).1 htt, RunTelRel.fieldsRel hd ihm (hG t htt) (fun i => hn (i + 1)) _ _
        (hG' t ((hFF t t).1 htt)) (fun i => hn' (i + 1)) H ts bs hg⟩
  | .nested hrs _ _ _ _, hn, _, _, _, _, _, _, _, _ => absurd (hn 0) hrs
termination_by structural h _ _ _ _ _ _ _ _ _ => h

/-- The relation of run time of the fields of a telescope relates only the terms of its fields. -/
theorem RunTelRel.exists_args {sig : Signature} {ι : Interpretation} {P : Program} {n : Nat}
    {below : LevelRel.Below n} :
    {rs : Nat → Nest RunNestLeaf} → {ps : List Parameter} → {Θ : Telescope 0 [] ps} →
      {RΘ : RunFieldsRel} → RunTelRel sig ι P n below rs Θ RΘ →
      ∀ H ts bs, RΘ H ts bs → ∃ ts' : Args 0 [] ps, ts'.terms = ts
  | _, _, _, _, .nil, _, .nil, _, _ => ⟨.nil, rfl⟩
  | _, _, _, _, .nil, _, .cons _ _, _, h => by simp [RunFieldsRel.nil] at h
  | _, _, _, _, .cons _ _ _ _ hG _, H, .cons t ts, _ :: bs, ⟨ht, h⟩ => by
    obtain ⟨ts', rfl⟩ := RunTelRel.exists_args (hG t ht.1) H ts bs h
    exact ⟨.cons t ts', rfl⟩
  | _, _, _, _, .nested _ _ _ hG _, H, .cons t ts, _ :: bs, ⟨_, h⟩ => by
    obtain ⟨ts', rfl⟩ := RunTelRel.exists_args (hG t) H ts bs h
    exact ⟨.cons t ts', rfl⟩
  | _, _, _, _, .cons .., _, .nil, _, h | _, _, _, _, .nested .., _, .nil, _, h
  | _, _, _, _, .cons .., _, .cons _ _, [], h | _, _, _, _, .nested .., _, .cons _ _, [], h => by
    simp [RunFieldsRel.cons] at h

/-! ## Inversion of a Derivation

A derivation of run time of a telescope, of destructors or of a type at a nesting is one by the
clause that the nesting, or the signature at an instance of a declared type, selects, so that the
proofs on two derivations of the same object invert the second one at the clause of the first one,
as those of the equality do. -/

section Inversion

variable {sig : Signature} {ι : Interpretation} {P : Program} {n : Nat} {below : LevelRel.Below n}

/-- A telescope whose first entry has no position is one of run time by `(rt_Θ,)`. -/
@[elab_as_elim]
theorem RunTelRel.cons_inv {rs : Nat → Nest RunNestLeaf} {q : Grade} {p : Parameter}
    {ps : List Parameter} {A : Term 0 []} {Θ : Telescope 0 [.var] ps} {S : RunFieldsRel}
    {motive : (S : RunFieldsRel) → RunTelRel sig ι P n below rs (.cons q p A Θ) S → Prop}
    (h : RunTelRel sig ι P n below rs (.cons q p A Θ) S) (hrs : rs 0 = .plain)
    (cons : ∀ v F R hA hF hR G hG,
      motive _ (.cons (v := v) (F := F) (R := R) hA hF hR G hG hrs)) :
    motive S h := by
  cases h with
  | cons hA hF hR G hG _ => exact cons _ _ _ hA hF hR G hG
  | nested hrs' => exact absurd hrs hrs'

/-- A telescope whose first entry has a position is one of run time by `(rt_Θλ)`. -/
@[elab_as_elim]
theorem RunTelRel.nested_inv {rs : Nat → Nest RunNestLeaf} {q : Grade} {p : Parameter}
    {ps : List Parameter} {A : Term 0 []} {Θ : Telescope 0 [.var] ps} {S : RunFieldsRel}
    {motive : (S : RunFieldsRel) → RunTelRel sig ι P n below rs (.cons q p A Θ) S → Prop}
    (h : RunTelRel sig ι P n below rs (.cons q p A Θ) S) (hrs : rs 0 ≠ .plain)
    (nested : ∀ Q hR G hG hκ, motive _ (.nested (Q := Q) hrs hR G hG hκ)) :
    motive S h := by
  cases h with
  | cons _ _ _ _ _ hrs' => exact absurd hrs' hrs
  | nested _ hR G hG hκ => exact nested _ hR G hG hκ

section Destructors

variable {D : Name} {rs : Nat → Nest RunNestLeaf} {Γ : Scope} {d : Name} {ns : List Name}
  {ps : List Parameter} {p q ς : Grade} {Θ : Telescope 0 Γ ps} {B : Term 0 (Γ.extend ps.length)}
  {κ : Universe 0} {ψ : ResultOwnership Grade ps.length}
  {ds : Destructors 0 (.secondOrder ps ψ :: Γ) ns} {θ : Subst 0 [] Γ} {S : RunObsRel}

/-- Destructors whose first one has no position are of run time by `(rt_d̄|)`. -/
@[elab_as_elim]
theorem RunDesRel.cons_inv
    {motive : (S : RunObsRel) →
      RunDesRel sig ι P n below D rs (.cons (d := d) p q ς Θ B κ ψ ds) @θ S → Prop}
    (h : RunDesRel sig ι P n below D rs (.cons (d := d) p q ς Θ B κ ψ ds) @θ S)
    (hrs : rs 0 = .plain)
    (cons : ∀ i hi SΘ hΘ RΘ hRΘ F R hB hF hR G hG hresp hκB,
      motive _ (.cons (SΘ := SΘ) (RΘ := RΘ) (i := i) hi hΘ hRΘ F R hB hF hR G hG hresp hrs
        hκB)) :
    motive S h := by
  cases h with
  | cons hi hΘ hRΘ F R hB hF hR G hG hresp _ hκB =>
    exact cons _ hi _ hΘ _ hRΘ F R hB hF hR G hG hresp hκB
  | recursive _ hrs' | nested _ hrs' => exact nomatch hrs.symm.trans hrs'

/-- Destructors whose first one is recursive are of run time by `(rt_d̄rec)`. -/
@[elab_as_elim]
theorem RunDesRel.recursive_inv
    {motive : (S : RunObsRel) →
      RunDesRel sig ι P n below D rs (.cons (d := d) p q ς Θ B κ ψ ds) @θ S → Prop}
    (h : RunDesRel sig ι P n below D rs (.cons (d := d) p q ς Θ B κ ψ ds) @θ S)
    (hrs : ∃ Y, rs 0 = .direct Y)
    (recursive : ∀ i hi (Y : RunNestLeaf) (hrs : rs 0 = .direct Y) RΘ hRΘ R hR G hG,
      motive _ (.recursive (RΘ := RΘ) (i := i) hi hrs hRΘ R hR G hG)) :
    motive S h := by
  obtain ⟨Y, hY⟩ := hrs
  cases h with
  | recursive hi hrs hRΘ R hR G hG => exact recursive _ hi _ hrs _ hRΘ R hR G hG
  | cons _ _ _ _ _ _ _ _ _ _ _ hrs' _ | nested _ hrs' => exact nomatch hY.symm.trans hrs'

/-- Destructors whose first one is nested are of run time by the clause of the nested
destructors. -/
@[elab_as_elim]
theorem RunDesRel.nested_inv
    {motive : (S : RunObsRel) →
      RunDesRel sig ι P n below D rs (.cons (d := d) p q ς Θ B κ ψ ds) @θ S → Prop}
    (h : RunDesRel sig ι P n below D rs (.cons (d := d) p q ς Θ B κ ψ ds) @θ S)
    (hrs : ∃ νs, rs 0 = .inst νs)
    (nested : ∀ i hi (νs : List (Nest RunNestLeaf)) (hrs : rs 0 = .inst νs) RΘ hRΘ R hR G hG,
      motive _ (.nested (RΘ := RΘ) (i := i) hi hrs hRΘ R hR G hG)) :
    motive S h := by
  obtain ⟨νs, hνs⟩ := hrs
  cases h with
  | nested hi hrs hRΘ R hR G hG => exact nested _ hi _ hrs _ hRΘ R hR G hG
  | cons _ _ _ _ _ _ _ _ _ _ _ hrs' _ | recursive _ hrs' => exact nomatch hνs.symm.trans hrs'

variable {mark : Name → Option RunNestLeaf} {ν : Nesting RunNestLeaf Γ}

/-- Destructors whose first result has no position at the nestings `Λ` are of run time by
`(rt_λ|)`. -/
@[elab_as_elim]
theorem RunNestDesRel.cons_inv
    {motive : (S : RunObsRel) →
      RunNestDesRel sig ι P n below D mark @ν (.cons (d := d) p q ς Θ B κ ψ ds) @θ S → Prop}
    (h : RunNestDesRel sig ι P n below D mark @ν (.cons (d := d) p q ς Θ B κ ψ ds) @θ S)
    (hν : B.nest mark (Nesting.liftN ps.length @ν) = .plain)
    (cons : ∀ i hi SΘ hΘ RΘ hRΘ F R hF hR G hG hresp hκB,
      motive _ (.cons (SΘ := SΘ) (RΘ := RΘ) (i := i) hi hν hΘ hRΘ F R hF hR G hG hresp hκB)) :
    motive S h := by
  cases h with
  | cons hi _ hΘ hRΘ F R hF hR G hG hresp hκB =>
    exact cons _ hi _ hΘ _ hRΘ F R hF hR G hG hresp hκB
  | nested _ hν' => exact absurd hν hν'

/-- Destructors whose first result has a position at the nestings `Λ` are of run time by
`(rt_λ|λ)`. -/
@[elab_as_elim]
theorem RunNestDesRel.nested_inv
    {motive : (S : RunObsRel) →
      RunNestDesRel sig ι P n below D mark @ν (.cons (d := d) p q ς Θ B κ ψ ds) @θ S → Prop}
    (h : RunNestDesRel sig ι P n below D mark @ν (.cons (d := d) p q ς Θ B κ ψ ds) @θ S)
    (hν : B.nest mark (Nesting.liftN ps.length @ν) ≠ .plain)
    (nested : ∀ i hi SΘ hΘ RΘ hRΘ R hR G hG hκB,
      motive _ (.nested (SΘ := SΘ) (RΘ := RΘ) (i := i) hi hν hΘ hRΘ R hR G hG hκB)) :
    motive S h := by
  cases h with
  | cons _ hν' => exact absurd hν' hν
  | nested hi _ hΘ hRΘ R hR G hG hκB => exact nested _ hi _ hΘ _ hRΘ R hR G hG hκB

end Destructors

section Instances

variable {decl : TypeDeclaration} {D : Name} {qs : List Quality} {ls : List (Level 0)}
  {ps : List Grade} {as : InstanceArgs 0 [] decl.scope} {νs : List (Nest RunNestLeaf)} {R : RunRel}

/-- An instance of a codata type of a sort of types at its nesting is one of run time by
`(rt_λD)`. -/
@[elab_as_elim]
theorem RunNestRel.codata_inv {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (hd : sig.Distinct) (h : sig.HasCodataType D decl T)
    (hI : decl.AsMany qs ls ps)
    (hκ : hI.sort.quality = .type)
    {motive : (R : RunRel) → RunNestRel sig ι P n below (.inst νs) (.inst D qs ls ps as) R → Prop}
    (hR : RunNestRel sig ι P n below (.inst νs) (.inst D qs ls ps as) R)
    (codata : ∀ hadm hn E hE hA₀ S hS hr hb hm hcl,
      motive _ (.codata h hI rfl hadm hκ hn E hE hA₀ S hS hr hb hm hcl)) :
    motive R hR := by
  cases hR with
  | data h' _ hA' | dataProp h' _ hA' => exact (hd.inst_data_codata h' h hA'.symm).elim
  | codata h' _ hA' hadm _ hn E hE hA₀ S hS hr hb hm hcl =>
    obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.codataInst_unique h h' hA'
    exact codata hadm hn E hE hA₀ S hS hr hb hm hcl
  | codataProp h' _ hA' _ hκ' =>
    obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.codataInst_unique h h' hA'
    exact nomatch hκ.symm.trans hκ'

/-- An instance of a codata type of a sort of propositions at its nesting is one of run time by
`(rt_λDΩ)`. -/
@[elab_as_elim]
theorem RunNestRel.codataProp_inv {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (hd : sig.Distinct) (h : sig.HasCodataType D decl T)
    (hI : decl.AsMany qs ls ps)
    (hκ : hI.sort.quality = .prop)
    {motive : (R : RunRel) → RunNestRel sig ι P n below (.inst νs) (.inst D qs ls ps as) R → Prop}
    (hR : RunNestRel sig ι P n below (.inst νs) (.inst D qs ls ps as) R)
    (codataProp : ∀ hadm hn, motive _ (.codataProp h hI rfl hadm hκ hn)) :
    motive R hR := by
  cases hR with
  | data h' _ hA' | dataProp h' _ hA' => exact (hd.inst_data_codata h' h hA'.symm).elim
  | codata h' _ hA' _ hκ' =>
    obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.codataInst_unique h h' hA'
    exact nomatch hκ.symm.trans hκ'
  | codataProp h' _ hA' hadm _ hn =>
    obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.codataInst_unique h h' hA'
    exact codataProp hadm hn

/-- An instance of a data type of a sort of types at its nesting is one of run time by the clause
of the data types. -/
@[elab_as_elim]
theorem RunNestRel.data_inv {T : DataType decl.sorts decl.grades decl.levels decl.scope}
    (hd : sig.Distinct) (h : sig.HasDataType D decl T)
    (hI : decl.AsMany qs ls ps)
    (hκ : hI.sort.quality = .type)
    {motive : (R : RunRel) → RunNestRel sig ι P n below (.inst νs) (.inst D qs ls ps as) R → Prop}
    (hR : RunNestRel sig ι P n below (.inst νs) (.inst D qs ls ps as) R)
    (data : ∀ hadm hn E hE hA₀ S hS hr hb hm hq,
      motive _ (.data h hI rfl hadm hκ hn E hE hA₀ S hS hr hb hm hq)) :
    motive R hR := by
  cases hR with
  | codata h' _ hA' | codataProp h' _ hA' => exact (hd.inst_data_codata h h' hA').elim
  | data h' _ hA' hadm _ hn E hE hA₀ S hS hr hb hm hq =>
    obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.dataInst_unique h h' hA'
    exact data hadm hn E hE hA₀ S hS hr hb hm hq
  | dataProp h' _ hA' _ hκ' =>
    obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.dataInst_unique h h' hA'
    exact nomatch hκ.symm.trans hκ'

/-- An instance of a data type of a sort of propositions at its nesting is one of run time by the
clause of the data types of propositions. -/
@[elab_as_elim]
theorem RunNestRel.dataProp_inv {T : DataType decl.sorts decl.grades decl.levels decl.scope}
    (hd : sig.Distinct) (h : sig.HasDataType D decl T)
    (hI : decl.AsMany qs ls ps)
    (hκ : hI.sort.quality = .prop)
    {motive : (R : RunRel) → RunNestRel sig ι P n below (.inst νs) (.inst D qs ls ps as) R → Prop}
    (hR : RunNestRel sig ι P n below (.inst νs) (.inst D qs ls ps as) R)
    (dataProp : ∀ hadm hn, motive _ (.dataProp h hI rfl hadm hκ hn)) :
    motive R hR := by
  cases hR with
  | codata h' _ hA' | codataProp h' _ hA' => exact (hd.inst_data_codata h h' hA').elim
  | data h' _ hA' _ hκ' =>
    obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.dataInst_unique h h' hA'
    exact nomatch hκ.symm.trans hκ'
  | dataProp h' _ hA' hadm _ hn =>
    obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.dataInst_unique h h' hA'
    exact dataProp hadm hn

end Instances

end Inversion

/-! ## Uniqueness

A type has one relation of run time, by mutual recursion on the graph: the relations of the fields,
of the arguments and of the results of the destructors are unique, those of the equality by its own
uniqueness, and those of run time by recursion.
A type has one relation of run time at a nesting, at given relations of its positions: the clause of
a type without position is unique as the relation of the type of a field is, a position gives its
relation, and the relations of the destructors of an instance of a codata type are unique by
recursion. -/

mutual

theorem RunUnivRel.congr {sig : Signature} {ι : Interpretation} {P : Program} {n : Nat}
    (hd : sig.Distinct) (ihm : ∀ m, m < n → (levelRel sig ι m).IsPer)
    (ih : ∀ m, m < n → RunLevelRel.Unique ((levelRel sig ι m).run P)) {v : Term 0 []}
    {R : RunRel} :
    RunUnivRel sig ι P n (fun m _ => levelRel sig ι m) v R →
      ∀ (R' : RunRel), RunUnivRel sig ι P n (fun m _ => levelRel sig ι m) v R' →
        ∀ H t a, R H t a ↔ R' H t a
  | .univ hl _, _, h' => by
    cases h' with
    | univ => exact fun _ _ _ => .rfl
    | data _ _ hv => cases hv
    | codata _ _ hv => cases hv
  | .prop hl _, _, h' => by
    cases h' with
    | prop => exact fun _ _ _ => .rfl
    | data _ _ hv => cases hv
    | codata _ _ hv => cases hv
  | .data h hI hv _ _ _ hE hv₀ _ hS _ hb hm _, _, h' => by
    cases h' with
    | univ => cases hv
    | prop => cases hv
    | data h' _ hv' _ _ _ hE' hv₀' _ hS' _ hb' hm' =>
      subst hv
      obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.dataInst_unique h h' hv'
      exact DataType.runBlockRel_iff hE.isPer hE'.isPer hm hm' hb hb'
        (fun X hX hX' T hT c hc A hA hA' H ts as => by
          obtain ⟨ls', hI', as', rfl⟩ := hE.inst hI hA
          exact RunTelRel.congr hd ihm ih (hS X hX T hT c hc ls' hI' as' hA) _ _
            (hS' X hX' T hT c hc ls' hI' as' hA')
            (fun _ => Nest.rel₃_refl (fun _ _ _ _ _ => .rfl) _) H ts as)
        hv₀ hv₀'
    | codata h' _ hv' => subst hv; exact (hd.inst_data_codata h h' hv').elim
  | .codata h hI hv _ _ _ hE hv₀ _ hS _ hb hm, _, h' => by
    cases h' with
    | univ => cases hv
    | prop => cases hv
    | data h' _ hv' => subst hv; exact (hd.inst_data_codata h' h hv'.symm).elim
    | codata h' _ hv' _ _ _ hE' hv₀' _ hS' _ hb' hm' =>
      subst hv
      obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.codataInst_unique h h' hv'
      exact CodataType.runBlockRel_iff hE.isPer hE'.isPer hm hm' hb hb'
        (fun X hX hX' T hT A hA hA' H o a => by
          obtain ⟨ls', hI', as', rfl⟩ := hE.inst hI hA
          exact RunDesRel.congr hd ihm ih (hS X hX T hT ls' hI' as' hA) _ _
            (hS' X hX' T hT ls' hI' as' hA') (fun _ => Nest.rel₃_refl (fun _ _ _ _ _ => .rfl) _)
            H o a)
        hv₀ hv₀'
termination_by structural h _ _ => h

theorem RunTelRel.congr {sig : Signature} {ι : Interpretation} {P : Program} {n : Nat}
    (hd : sig.Distinct) (ihm : ∀ m, m < n → (levelRel sig ι m).IsPer)
    (ih : ∀ m, m < n → RunLevelRel.Unique ((levelRel sig ι m).run P))
    {rs₁ : Nat → Nest RunNestLeaf} {ps : List Parameter} {Θ : Telescope 0 [] ps}
    {S₁ : RunFieldsRel} :
    RunTelRel sig ι P n (fun m _ => levelRel sig ι m) rs₁ Θ S₁ →
      ∀ (rs₂ : Nat → Nest RunNestLeaf) (S₂ : RunFieldsRel),
        RunTelRel sig ι P n (fun m _ => levelRel sig ι m) rs₂ Θ S₂ →
        (∀ i, Nest.Rel (fun x y => ∀ A H t a, x A H t a ↔ y A H t a) (rs₁ i) (rs₂ i)) →
        ∀ H ts as, S₁ H ts as ↔ S₂ H ts as
  | .nil, _, _, h', _ => by cases h'; exact fun _ _ _ => .rfl
  | .cons hA hF hR _ hG hrs, _, _, h', hRs => by
    refine RunTelRel.cons_inv h' ((hRs 0).eq_plain.1.2 hrs) fun _ _ _ hA' hF' hR' _ hG' => ?_
    cases Computesι.det hd hA hA'
    have hFF := FieldRel.unique hd ihm hF _ _ hF'
    have hRR := RunFieldRel.congr hd ihm ih hR _ hR'
    exact fun H => RunFieldsRel.cons_congr
      (fun t a => and_congr (hFF t t) (RunRel.atGrade_congr (hRR H t a)))
      fun t _ ⟨htt, _⟩ => RunTelRel.congr hd ihm ih (hG t htt) _ _ (hG' t ((hFF t t).1 htt))
        (fun i => hRs (i + 1)) H
  | .nested hrs hR _ hG _, _, _, h', hRs => by
    refine RunTelRel.nested_inv h' (mt (hRs 0).eq_plain.1.1 hrs) fun _ hR' _ hG' _ => ?_
    have hRR := RunNestRel.congr hd ihm ih hR _ _ hR' (hRs 0)
    exact fun H => RunFieldsRel.cons_congr (fun t a => RunRel.atGrade_congr (hRR H t a))
      fun t _ _ => RunTelRel.congr hd ihm ih (hG t) _ _ (hG' t) (fun i => hRs (i + 1)) H
termination_by structural h _ _ _ _ => h

theorem RunDesRel.congr {sig : Signature} {ι : Interpretation} {P : Program} {n : Nat}
    (hd : sig.Distinct) (ihm : ∀ m, m < n → (levelRel sig ι m).IsPer)
    (ih : ∀ m, m < n → RunLevelRel.Unique ((levelRel sig ι m).run P)) {D : Name}
    {rs₁ : Nat → Nest RunNestLeaf} {Γ : Scope} {ns : List Name} {ds : Destructors 0 Γ ns}
    {θ : Subst 0 [] Γ} {S₁ : RunObsRel} :
    RunDesRel sig ι P n (fun m _ => levelRel sig ι m) D rs₁ ds @θ S₁ →
      ∀ (rs₂ : Nat → Nest RunNestLeaf) (S₂ : RunObsRel),
        RunDesRel sig ι P n (fun m _ => levelRel sig ι m) D rs₂ ds @θ S₂ →
        (∀ i, Nest.Rel (fun x y => ∀ A H t a, x A H t a ↔ y A H t a) (rs₁ i) (rs₂ i)) →
        ∀ H o a, S₁ H o a ↔ S₂ H o a
  | .nil, _, _, h', _ => by cases h'; exact fun _ _ _ => .rfl
  | .cons (ps := ps) (ψ := ψ) (ς := ς) (SΘ := SΘ) (i := i) hi hΘ hRΘ F R hB hF hR
      _ hG _ hrs _, _, _, h', hRs => by
    refine RunDesRel.cons_inv h' ((hRs 0).eq_plain.1.2 hrs)
      fun _ hi' _ hΘ' _ hRΘ' F' R' _ hF' hR' _ hG' _ _ => ?_
    obtain rfl := Option.some.inj (hi.symm.trans hi')
    have hSS := TelRel.unique hd ihm hΘ _ _ hΘ'
    have hEE := AbstractionRel.unique_of_fieldRel hd ihm hΘ hB hF hΘ' hF'
    have hRΘΘ := RunTelRel.congr hd ihm ih hRΘ _ _ hRΘ' fun _ => .plain
    have hAA := fun f H a => RunAbstractionRel.congr (P := P) (ps := ps) (i := i) (ψ := ψ)
      (ς := ς) (f := f) (H := H) (a := a) (F := R) (F' := R') hRΘΘ fun H ts bs hts =>
        have hts' :=
          RunTelRel.fieldsRel hd ihm hRΘ (fun _ => rfl) _ _ hΘ (fun _ => rfl) H _ bs hts
        have ⟨_, hv⟩ := hB ts hts'
        RunFieldRel.congr hd ihm ih (hR ts hts' _ hv) _ (hR' ts ((hSS _ _).1 hts') _ hv)
    exact fun H o a =>
      ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨(hEE _ _).1 h₁, fun hp => (hAA _ H a).1 (h₂ hp),
          (RunDesRel.congr hd ihm ih (hG _ h₁) _ _ (hG' _ ((hEE _ _).1 h₁)) (fun i => hRs (i + 1))
            H o a).1 h₃⟩,
        fun ⟨h₁, h₂, h₃⟩ =>
          have h₁' := (hEE _ _).2 h₁
          ⟨h₁', fun hp => (hAA _ H a).2 (h₂ hp),
            (RunDesRel.congr hd ihm ih (hG _ h₁') _ _ (hG' _ h₁)
              (fun i => hRs (i + 1)) H o a).2 h₃⟩⟩
  | .recursive hi hrs hRΘ _ hR _ hG, _, _, h', hRs => by
    refine RunDesRel.recursive_inv h' ((hRs 0).eq_direct.1.2 ⟨_, hrs⟩)
      fun _ hi' _ hrs' _ hRΘ' _ hR' _ hG' => ?_
    obtain rfl := Option.some.inj (hi.symm.trans hi')
    have h0 := hRs 0
    rw [hrs, hrs'] at h0
    cases h0 with
    | direct hr =>
      have hRΘΘ := RunTelRel.congr hd ihm ih hRΘ _ _ hRΘ' fun _ => .plain
      have hGG := RunDesRel.congr hd ihm ih (hG (.sort ⟨.type, .zero⟩)) _ _
        (hG' (.sort ⟨.type, .zero⟩)) (fun i => hRs (i + 1))
      exact fun H o a => and_congr
        (imp_congr_right fun _ => RunAbstractionRel.congr hRΘΘ fun H ts bs hts H' t w =>
          (hR ts H bs hts H' t w).trans ((hr _ H' t w).trans
            (hR' ts H bs ((hRΘΘ _ _ _).1 hts) H' t w).symm))
        (hGG H o a)
  | .nested hi hrs hRΘ _ hR _ hG, _, _, h', hRs => by
    refine RunDesRel.nested_inv h' ((hRs 0).eq_inst.1.2 ⟨_, hrs⟩)
      fun _ hi' _ hrs' _ hRΘ' _ hR' _ hG' => ?_
    obtain rfl := Option.some.inj (hi.symm.trans hi')
    have hRΘΘ := RunTelRel.congr hd ihm ih hRΘ _ _ hRΘ' fun _ => .plain
    have hGG := RunDesRel.congr hd ihm ih (hG (.sort ⟨.type, .zero⟩)) _ _
      (hG' (.sort ⟨.type, .zero⟩)) (fun i => hRs (i + 1))
    exact fun H o a => and_congr
      (imp_congr_right fun _ => RunAbstractionRel.congr hRΘΘ fun H ts bs hts =>
        RunNestRel.congr hd ihm ih (hR ts H bs hts) _ _ (hR' ts H bs ((hRΘΘ _ _ _).1 hts))
          (hRs 0))
      (hGG H o a)
termination_by structural h _ _ _ _ => h

theorem RunFieldRel.congr {sig : Signature} {ι : Interpretation} {P : Program} {n : Nat}
    (hd : sig.Distinct) (ihm : ∀ m, m < n → (levelRel sig ι m).IsPer)
    (ih : ∀ m, m < n → RunLevelRel.Unique ((levelRel sig ι m).run P)) {v : Term 0 []}
    {R : RunRel} :
    RunFieldRel sig ι P n (fun m _ => levelRel sig ι m) v R →
      ∀ (R' : RunRel), RunFieldRel sig ι P n (fun m _ => levelRel sig ι m) v R' →
        ∀ H t a, R H t a ↔ R' H t a
  | .univ h, _, h' => by
    cases h' with
    | univ h' => exact RunRel.computed_congr (RunUnivRel.congr hd ihm ih h _ h')
    | univBelow m hm h' => exact absurd (RunUnivRel.level hd h (levelRel_run_iff.1 h')) (by omega)
    | prop h' => exact (RunUnivRel.not_prop hd h h').elim
    | propBelow m _ h' => exact (RunUnivRel.not_prop hd h (levelRel_prop_iff.1 h')).elim
  | .univBelow m hm h, _, h' => by
    cases h' with
    | univ h' => exact absurd (RunUnivRel.level hd h' (levelRel_run_iff.1 h)) (by omega)
    | univBelow m' hm' h' =>
      cases RunUnivRel.level hd (levelRel_run_iff.1 h) (levelRel_run_iff.1 h')
      exact RunRel.computed_congr (ih m hm h h')
    | prop h' => exact (RunUnivRel.not_prop hd (levelRel_run_iff.1 h) h').elim
    | propBelow m' _ h' =>
      exact (RunUnivRel.not_prop hd (levelRel_run_iff.1 h) (levelRel_prop_iff.1 h')).elim
  | .prop h, _, h' => by
    cases h' with
    | univ h' => exact (RunUnivRel.not_prop hd h' h).elim
    | univBelow _ _ h' => exact (RunUnivRel.not_prop hd (levelRel_run_iff.1 h') h).elim
    | prop => exact fun _ _ _ => .rfl
    | propBelow => exact fun _ _ _ => .rfl
  | .propBelow _ _ h, _, h' => by
    cases h' with
    | univ h' => exact (RunUnivRel.not_prop hd h' (levelRel_prop_iff.1 h)).elim
    | univBelow _ _ h' =>
      exact (RunUnivRel.not_prop hd (levelRel_run_iff.1 h') (levelRel_prop_iff.1 h)).elim
    | prop => exact fun _ _ _ => .rfl
    | propBelow => exact fun _ _ _ => .rfl
termination_by structural h _ _ => h

theorem RunNestRel.congr {sig : Signature} {ι : Interpretation} {P : Program} {n : Nat}
    (hd : sig.Distinct) (ihm : ∀ m, m < n → (levelRel sig ι m).IsPer)
    (ih : ∀ m, m < n → RunLevelRel.Unique ((levelRel sig ι m).run P))
    {τ₁ : Nest RunNestLeaf} {A : Term 0 []} {R₁ : RunRel} :
    RunNestRel sig ι P n (fun m _ => levelRel sig ι m) τ₁ A R₁ →
      ∀ (τ₂ : Nest RunNestLeaf) (R₂ : RunRel),
        RunNestRel sig ι P n (fun m _ => levelRel sig ι m) τ₂ A R₂ →
        Nest.Rel (fun x y => ∀ A H t a, x A H t a ↔ y A H t a) τ₁ τ₂ →
        ∀ H t a, R₁ H t a ↔ R₂ H t a
  | .plain hA hR, _, _, h', hτ => by
    cases hτ
    cases h' with
    | plain hA' hR' =>
      cases Computesι.det hd hA hA'
      exact RunFieldRel.congr hd ihm ih hR _ hR'
  | .direct (Y := Y), _, _, h', hτ => by
    cases hτ with
    | direct hr =>
      cases h' with
      | direct => exact hr _
  | .codata h hI hA _ hκ _ E hE hA₀ S hS _ hb hm _, _, _, h', hτ => by
    cases hτ with
    | inst hνs =>
      subst hA
      refine RunNestRel.codata_inv hd h hI hκ h' fun _ _ E' hE' hA₀' S' hS' _ hb' hm' _ => ?_
      exact RunRel.computed_congr (CodataType.runBlockRel_iff hE.isPer hE'.isPer hm hm' hb hb'
        (fun X hX hX' T hT A hA₁ hA₂ H o a => by
          obtain ⟨ls', hI', as', rfl⟩ := hE.inst hI hA₁
          exact RunNestDesRel.congr hd ihm ih (hS X hX T hT ls' hI' as' hA₁) _ _ _
            (hS' X hX' T hT ls' hI' as' hA₂) (Nest.marks_rel₃ _ fun _ _ _ _ _ => .rfl)
            (Nesting.ofArgs_rel₃ hνs) H o a) hA₀ hA₀')
  | .codataProp h hI hA _ hκ _, _, _, h', hτ => by
    cases hτ with
    | inst hνs =>
      subst hA
      refine RunNestRel.codataProp_inv hd h hI hκ h' fun _ _ => ?_
      exact fun _ _ _ => .rfl
  | .data h hI hA _ hκ _ E hE hA₀ S hS _ hb hm _, _, _, h', hτ => by
    cases hτ with
    | inst hνs =>
      subst hA
      refine RunNestRel.data_inv hd h hI hκ h' fun _ _ E' hE' hA₀' S' hS' _ hb' hm' _ => ?_
      exact RunRel.computed_congr (DataType.runBlockRel_iff hE.isPer hE'.isPer hm hm' hb hb'
        (fun X hX hX' T hT c hc A hA₁ hA₂ H ts as => by
          obtain ⟨ls', hI', as', rfl⟩ := hE.inst hI hA₁
          exact RunTelRel.congr hd ihm ih (hS X hX T hT c hc ls' hI' as' hA₁) _ _
            (hS' X hX' T hT c hc ls' hI' as' hA₂)
            (Telescope.nestInAt_rel₃ (Nest.marks_rel₃ _ fun _ _ _ _ _ => .rfl)
              (Nesting.ofArgs_rel₃ hνs) _) H ts as) hA₀ hA₀')
  | .dataProp h hI hA _ hκ _, _, _, h', hτ => by
    cases hτ with
    | inst hνs =>
      subst hA
      refine RunNestRel.dataProp_inv hd h hI hκ h' fun _ _ => ?_
      exact fun _ _ _ => .rfl
termination_by structural h _ _ _ _ => h

theorem RunNestDesRel.congr {sig : Signature} {ι : Interpretation} {P : Program} {n : Nat}
    (hd : sig.Distinct) (ihm : ∀ m, m < n → (levelRel sig ι m).IsPer)
    (ih : ∀ m, m < n → RunLevelRel.Unique ((levelRel sig ι m).run P)) {D : Name} {Γ : Scope}
    {m₁ : Name → Option RunNestLeaf}
    {ν₁ : Nesting RunNestLeaf Γ} {ns : List Name} {ds : Destructors 0 Γ ns} {θ : Subst 0 [] Γ}
    {S₁ : RunObsRel} :
    RunNestDesRel sig ι P n (fun m _ => levelRel sig ι m) D m₁ @ν₁ ds @θ S₁ →
      ∀ (m₂ : Name → Option RunNestLeaf) (ν₂ : Nesting RunNestLeaf Γ)
        (S₂ : RunObsRel),
        RunNestDesRel sig ι P n (fun m _ => levelRel sig ι m) D m₂ @ν₂ ds @θ S₂ →
        Nest.MarksRel₃ (fun x y _ => ∀ A H t a, x A H t a ↔ y A H t a) m₁ m₂ m₂ →
        Nesting.Rel (fun x y => ∀ A H t a, x A H t a ↔ y A H t a) @ν₁ @ν₂ →
        ∀ H o a, S₁ H o a ↔ S₂ H o a
  | .nil, _, _, _, h', _, _ => by cases h'; exact fun _ _ _ => .rfl
  | .cons (ps := ps) (B := B) (ψ := ψ) (ς := ς) (SΘ := SΘ) (i := i) hi hν hΘ hRΘ F R hF hR _ hG _
      _, _, _, _, h', hm, hτ => by
    have hB := Term.nest_marks_rel₃ hm (Nesting.liftN_rel₃ ps.length hτ) B
    refine RunNestDesRel.cons_inv h' (hB.eq_plain.1.2 hν)
      fun _ hi' _ hΘ' _ hRΘ' F' R' hF' hR' _ hG' _ _ => ?_
    obtain rfl := Option.some.inj (hi.symm.trans hi')
    have hSS := TelRel.unique hd ihm hΘ _ _ hΘ'
    have hEE := AbstractionRel.unique_of_nestRel hd ihm hΘ hF hΘ' hF'
    have hRΘΘ := RunTelRel.congr hd ihm ih hRΘ _ _ hRΘ' fun _ => .plain
    have hAA := fun f H a => RunAbstractionRel.congr (P := P) (ps := ps) (i := i) (ψ := ψ)
      (ς := ς) (f := f) (H := H) (a := a) (F := R) (F' := R') hRΘΘ fun H ts bs hts =>
        have hts' :=
          RunTelRel.fieldsRel hd ihm hRΘ (fun _ => rfl) _ _ hΘ (fun _ => rfl) H _ bs hts
        RunNestRel.congr hd ihm ih (hR ts hts') _ _ (hR' ts ((hSS _ _).1 hts')) .plain
    exact fun H o a =>
      ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨(hEE _ _).1 h₁, fun hp => (hAA _ H a).1 (h₂ hp),
          (RunNestDesRel.congr hd ihm ih (hG _ h₁) _ _ _ (hG' _ ((hEE _ _).1 h₁))
            hm (Nesting.lift_rel₃ hτ) H o a).1 h₃⟩,
        fun ⟨h₁, h₂, h₃⟩ =>
          have h₁' := (hEE _ _).2 h₁
          ⟨h₁', fun hp => (hAA _ H a).2 (h₂ hp),
            (RunNestDesRel.congr hd ihm ih (hG _ h₁') _ _ _ (hG' _ h₁) hm
              (Nesting.lift_rel₃ hτ) H o a).2 h₃⟩⟩
  | .nested (ps := ps) (B := B) (SΘ := SΘ) hi hν hΘ hRΘ R hR _ hG _, _, _, _, h', hm, hτ => by
    have hB := Term.nest_marks_rel₃ hm (Nesting.liftN_rel₃ ps.length hτ) B
    refine RunNestDesRel.nested_inv h' (mt hB.eq_plain.1.1 hν)
      fun _ hi' _ hΘ' _ hRΘ' R' hR' _ hG' _ => ?_
    obtain rfl := Option.some.inj (hi.symm.trans hi')
    have hSS := TelRel.unique hd ihm hΘ _ _ hΘ'
    have hRΘΘ := RunTelRel.congr hd ihm ih hRΘ _ _ hRΘ' fun _ => .plain
    have hGG := RunNestDesRel.congr hd ihm ih (hG (.sort ⟨.type, .zero⟩)) _ _ _
      (hG' (.sort ⟨.type, .zero⟩)) hm (Nesting.lift_rel₃ hτ)
    exact fun H o a => and_congr
      (imp_congr_right fun _ => RunAbstractionRel.congr hRΘΘ fun H ts bs hts =>
        have hts' :=
          RunTelRel.fieldsRel hd ihm hRΘ (fun _ => rfl) _ _ hΘ (fun _ => rfl) H _ bs hts
        RunNestRel.congr hd ihm ih (hR ts hts') _ _ (hR' ts ((hSS _ _).1 hts')) hB)
      (hGG H o a)
termination_by structural h _ _ _ _ => h

end

theorem RunNestRel.unique {sig : Signature} {ι : Interpretation} {P : Program} {n : Nat}
    (hd : sig.Distinct) (ihm : ∀ m, m < n → (levelRel sig ι m).IsPer)
    (ih : ∀ m, m < n → RunLevelRel.Unique ((levelRel sig ι m).run P)) {τ : Nest RunNestLeaf}
    {A : Term 0 []} {R : RunRel}
    (h : RunNestRel sig ι P n (fun m _ => levelRel sig ι m) τ A R) (R' : RunRel)
    (h' : RunNestRel sig ι P n (fun m _ => levelRel sig ι m) τ A R') :
    ∀ H t a, R H t a ↔ R' H t a :=
  RunNestRel.congr hd ihm ih h _ _ h' (Nest.rel₃_refl (fun _ _ _ _ _ => .rfl) τ)

/-- The relation of run time of the terms of the types `A t̄` at the arguments `t̄` of a telescope,
by the graph of run time of a sort, indexed by the terms of the arguments. -/
def RunFieldRel.atArgs (sig : Signature) (ι : Interpretation) (P : Program) (n : Nat)
    {ps : List Parameter} (A : Args 0 [] ps → Term 0 []) : Terms 0 [] → RunRel :=
  Math.Rel₃.ofGraph fun tms R => ∃ ts : Args 0 [] ps, ts.terms = tms ∧
    ∃ w, Computesι sig ι (A ts) w ∧ RunFieldRel sig ι P n (fun m _ => levelRel sig ι m) w R

theorem RunFieldRel.atArgs_eq {sig : Signature} {ι : Interpretation} {P : Program} {n : Nat}
    (hd : sig.Distinct) (ihm : ∀ m, m < n → (levelRel sig ι m).IsPer)
    (ih : ∀ m, m < n → RunLevelRel.Unique ((levelRel sig ι m).run P)) {ps : List Parameter}
    {A : Args 0 [] ps → Term 0 []} {ts : Args 0 [] ps} {w : Term 0 []} {R : RunRel}
    (hw : Computesι sig ι (A ts) w) (hR : RunFieldRel sig ι P n (fun m _ => levelRel sig ι m) w R) :
    RunFieldRel.atArgs sig ι P n A ts.terms = R :=
  Math.Rel₃.ofGraph_eq ⟨ts, rfl, w, hw, hR⟩ fun _ ⟨_, hts', w', hw', hR'⟩ => by
    cases Args.terms_inj hts'
    cases Computesι.det hd hw hw'
    exact RunFieldRel.congr hd ihm ih hR' _ hR

/-- The relation of run time of the terms of the types `A t̄` at the arguments `t̄` of a telescope,
by the graph of run time of the nestings at the nesting `λ`, indexed by the terms of the arguments.
The binder `τ` stands for `λ`. -/
def RunNestRel.atArgs (sig : Signature) (ι : Interpretation) (P : Program) (n : Nat)
    (τ : Nest RunNestLeaf) {ps : List Parameter} (A : Args 0 [] ps → Term 0 []) :
    Terms 0 [] → RunRel :=
  Math.Rel₃.ofGraph fun tms R => ∃ ts : Args 0 [] ps, ts.terms = tms ∧
    RunNestRel sig ι P n (fun m _ => levelRel sig ι m) τ (A ts) R

theorem RunNestRel.atArgs_eq {sig : Signature} {ι : Interpretation} {P : Program} {n : Nat}
    (hd : sig.Distinct) (ihm : ∀ m, m < n → (levelRel sig ι m).IsPer)
    (ih : ∀ m, m < n → RunLevelRel.Unique ((levelRel sig ι m).run P)) {τ : Nest RunNestLeaf}
    {ps : List Parameter} {A : Args 0 [] ps → Term 0 []} {ts : Args 0 [] ps} {R : RunRel}
    (hR : RunNestRel sig ι P n (fun m _ => levelRel sig ι m) τ (A ts) R) :
    RunNestRel.atArgs sig ι P n τ A ts.terms = R :=
  Math.Rel₃.ofGraph_eq ⟨ts, rfl, hR⟩ fun _ ⟨_, hts', hR'⟩ => by
    cases Args.terms_inj hts'
    exact RunNestRel.unique hd ihm ih hR' _ hR

theorem RunAbstractionRel.unique_of_agree {sig : Signature} {ι : Interpretation} {P : Program}
    {n : Nat} (hd : sig.Distinct) (ihm : ∀ m, m < n → (levelRel sig ι m).IsPer)
    (ih : ∀ m, m < n → RunLevelRel.Unique ((levelRel sig ι m).run P)) {ps : List Parameter}
    {i : Nat} {ψ : ResultOwnership Grade ps.length} {ς : Grade} {Θ : Telescope 0 [] ps}
    {SΘ SΘ' : FieldsRel} {RΘ RΘ' : RunFieldsRel} {R R' : Terms 0 [] → RunRel}
    (hΘ : TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain) Θ SΘ)
    (hRΘ : RunTelRel sig ι P n (fun m _ => levelRel sig ι m) (fun _ => .plain) Θ RΘ)
    (hΘ' : TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain) Θ SΘ')
    (hRΘ' : RunTelRel sig ι P n (fun m _ => levelRel sig ι m) (fun _ => .plain) Θ RΘ')
    (hR : ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms → SΘ' ts.terms ts.terms →
      ∀ H t a, R ts.terms H t a ↔ R' ts.terms H t a) :
    ∀ f H a, RunAbstractionRel P i ψ ς RΘ R f H a ↔ RunAbstractionRel P i ψ ς RΘ' R' f H a :=
  have hSS := TelRel.unique hd ihm hΘ _ _ hΘ'
  fun _ _ _ => RunAbstractionRel.congr (RunTelRel.congr hd ihm ih hRΘ _ _ hRΘ' fun _ => .plain)
    fun H ts bs hts =>
      have hts' := RunTelRel.fieldsRel hd ihm hRΘ (fun _ => rfl) _ _ hΘ (fun _ => rfl) H _ bs hts
      hR ts hts' ((hSS _ _).1 hts')

theorem RunAbstractionRel.unique_of_runFieldRel {sig : Signature} {ι : Interpretation} {P : Program}
    {n : Nat} (hd : sig.Distinct) (ihm : ∀ m, m < n → (levelRel sig ι m).IsPer)
    (ih : ∀ m, m < n → RunLevelRel.Unique ((levelRel sig ι m).run P)) {ps : List Parameter}
    {i : Nat} {ψ : ResultOwnership Grade ps.length} {ς : Grade} {Θ : Telescope 0 [] ps}
    {A : Args 0 [] ps → Term 0 []} {SΘ SΘ' : FieldsRel} {RΘ RΘ' : RunFieldsRel}
    {R R' : Terms 0 [] → RunRel}
    (hΘ : TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain) Θ SΘ)
    (hRΘ : RunTelRel sig ι P n (fun m _ => levelRel sig ι m) (fun _ => .plain) Θ RΘ)
    (hB : ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms → ∃ v, Computesι sig ι (A ts) v)
    (hR : ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms → ∀ v, Computesι sig ι (A ts) v →
      RunFieldRel sig ι P n (fun m _ => levelRel sig ι m) v (R ts.terms))
    (hΘ' : TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain) Θ SΘ')
    (hRΘ' : RunTelRel sig ι P n (fun m _ => levelRel sig ι m) (fun _ => .plain) Θ RΘ')
    (hR' : ∀ ts : Args 0 [] ps, SΘ' ts.terms ts.terms → ∀ v, Computesι sig ι (A ts) v →
      RunFieldRel sig ι P n (fun m _ => levelRel sig ι m) v (R' ts.terms)) :
    ∀ f H a, RunAbstractionRel P i ψ ς RΘ R f H a ↔ RunAbstractionRel P i ψ ς RΘ' R' f H a :=
  RunAbstractionRel.unique_of_agree hd ihm ih hΘ hRΘ hΘ' hRΘ' fun ts hts hts' =>
    have ⟨_, hv⟩ := hB ts hts
    RunFieldRel.congr hd ihm ih (hR ts hts _ hv) _ (hR' ts hts' _ hv)

theorem RunAbstractionRel.unique_of_runNestRel {sig : Signature} {ι : Interpretation} {P : Program}
    {n : Nat} (hd : sig.Distinct) (ihm : ∀ m, m < n → (levelRel sig ι m).IsPer)
    (ih : ∀ m, m < n → RunLevelRel.Unique ((levelRel sig ι m).run P)) {ps : List Parameter}
    {i : Nat} {ψ : ResultOwnership Grade ps.length} {ς : Grade} {Θ : Telescope 0 [] ps}
    {A : Args 0 [] ps → Term 0 []} {SΘ SΘ' : FieldsRel} {RΘ RΘ' : RunFieldsRel}
    {R R' : Terms 0 [] → RunRel}
    (hΘ : TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain) Θ SΘ)
    (hRΘ : RunTelRel sig ι P n (fun m _ => levelRel sig ι m) (fun _ => .plain) Θ RΘ)
    (hR : ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms →
      RunNestRel sig ι P n (fun m _ => levelRel sig ι m) .plain (A ts) (R ts.terms))
    (hΘ' : TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain) Θ SΘ')
    (hRΘ' : RunTelRel sig ι P n (fun m _ => levelRel sig ι m) (fun _ => .plain) Θ RΘ')
    (hR' : ∀ ts : Args 0 [] ps, SΘ' ts.terms ts.terms →
      RunNestRel sig ι P n (fun m _ => levelRel sig ι m) .plain (A ts) (R' ts.terms)) :
    ∀ f H a, RunAbstractionRel P i ψ ς RΘ R f H a ↔ RunAbstractionRel P i ψ ς RΘ' R' f H a :=
  RunAbstractionRel.unique_of_agree hd ihm ih hΘ hRΘ hΘ' hRΘ' fun ts hts hts' =>
    RunNestRel.unique hd ihm ih (hR ts hts) _ (hR' ts hts')

theorem RunNestDesRel.unique {sig : Signature} {ι : Interpretation} {P : Program} {n : Nat}
    (hd : sig.Distinct) (ihm : ∀ m, m < n → (levelRel sig ι m).IsPer)
    (ih : ∀ m, m < n → RunLevelRel.Unique ((levelRel sig ι m).run P)) {D : Name} {Γ : Scope}
    {mark : Name → Option RunNestLeaf} {ν : Nesting RunNestLeaf Γ} {ns : List Name}
    {ds : Destructors 0 Γ ns} {θ : Subst 0 [] Γ} {S : RunObsRel}
    (h : RunNestDesRel sig ι P n (fun m _ => levelRel sig ι m) D mark @ν ds @θ S)
    (S' : RunObsRel)
    (h' : RunNestDesRel sig ι P n (fun m _ => levelRel sig ι m) D mark @ν ds @θ S') :
    ∀ H o a, S H o a ↔ S' H o a :=
  RunNestDesRel.congr hd ihm ih h _ _ _ h' (Nest.marksRel₃_refl (fun _ _ _ _ _ => .rfl) mark)
    fun _ x => Nest.rel₃_refl (fun _ _ _ _ _ => .rfl) (ν x)

end Sic.Core
