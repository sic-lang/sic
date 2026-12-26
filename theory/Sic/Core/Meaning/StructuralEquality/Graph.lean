module

public import Sic.Core.Meaning
import Sic.Core.Meaning.Equality.Nesting
import Sic.Core.Meaning.StructuralEquality.Unfolding
import Sic.Core.Syntax.Signature

/-!
# Structural Equality in the Graph

This module reads the structural equality of the types of the levels up to `n` in the graph of the
level `n`, so that its properties are proved on the derivations of one level: the structural
equality of the types of a level `m ≤ n`, the equality of the terms that the graph of the level `n`
gives a type, and what an unfolding at a type, a telescope or destructors says of them.
An unfolding compares each entry at the sorts that its declaration records, which only serve to
find the level of the comparison: read in the graph, two types are related when they compute to two
types that are structurally equal at a level up to `n`, or to two propositions of these levels with
the same truth.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading
open Sic.Math (IsPer)

/-! ## The Unfoldings at a Higher Level -/

section LevelLe

variable {sig : Signature} {ι : Interpretation} {m n : Nat}

theorem StructAt.levelLe (hmn : m ≤ n) {κ : Universe 0} {v w : Term 0 []}
    (h : StructAt sig ι m (fun k _ => levelRel sig ι k) (levelRel sig ι m).struct κ v w) :
    StructAt sig ι n (fun k _ => levelRel sig ι k) (levelRel sig ι n).struct κ v w := by
  rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
  · exact h
  · cases h with
    | univ hs hn h => exact .univBelow hs (hn ▸ hlt) (hn ▸ h)
    | univBelow hs hk h => exact .univBelow hs (Nat.lt_trans hk hlt) h
    | prop hs hn h =>
      obtain ⟨b₁, b₂, h₁, h₂, hb⟩ := h
      exact .propBelow hs (hn ▸ hlt)
        (hn ▸ ⟨b₁, b₂, levelRel_prop_iff.2 h₁, levelRel_prop_iff.2 h₂, hb⟩)
    | propBelow hs hk h => exact .propBelow hs (Nat.lt_trans hk hlt) h

theorem StructAt.Computed.levelLe (hmn : m ≤ n) {κ : Universe 0} {A B : Term 0 []} :
    StructAt.Computed sig ι m (fun k _ => levelRel sig ι k) (levelRel sig ι m).struct κ A B →
      StructAt.Computed sig ι n (fun k _ => levelRel sig ι k) (levelRel sig ι n).struct κ A B
  | ⟨v, w, hv, hw, h⟩ => ⟨v, w, hv, hw, h.levelLe hmn⟩

theorem TelStruct.levelLe (hmn : m ≤ n) {κs : List (Universe 0)} {ps : List Parameter}
    {Θ₁ Θ₂ : Telescope 0 [] ps} :
    TelStruct sig ι m (fun k _ => levelRel sig ι k) (levelRel sig ι m).struct κs Θ₁ Θ₂ →
      TelStruct sig ι n (fun k _ => levelRel sig ι k) (levelRel sig ι n).struct κs Θ₁ Θ₂
  | .nil => .nil
  | .cons hA hv hF hΘ =>
    .cons (hA.levelLe hmn) hv (hF.levelLe hmn) fun a₁ a₂ ha => (hΘ a₁ a₂ ha).levelLe hmn

theorem DesStruct.levelLe (hmn : m ≤ n) {Γ : Scope} {ns : List Name} {ds₁ ds₂ : Destructors 0 Γ ns}
    {θ₁ θ₂ : Subst 0 [] Γ} :
    DesStruct sig ι m (fun k _ => levelRel sig ι k) (levelRel sig ι m).struct ds₁ ds₂ @θ₁ @θ₂ →
      DesStruct sig ι n (fun k _ => levelRel sig ι k) (levelRel sig ι n).struct ds₁ ds₂ @θ₁ @θ₂
  | .nil => .nil
  | .cons hΘ hG hB F hF hds =>
    .cons (hΘ.levelLe hmn) (hG.levelLe hmn) (fun ts us h => (hB ts us h).levelLe hmn) F
      (fun ts h => have ⟨v, hv, hF⟩ := hF ts h; ⟨v, hv, hF.levelLe hmn⟩)
      fun f₁ f₂ h => (hds f₁ f₂ h).levelLe hmn

end LevelLe

section Definitions

variable (sig : Signature) (ι : Interpretation) (n : Nat)

/-- `v` and `w` are structurally equal types of a level up to `n`. -/
def StructUpTo (v w : Term 0 []) : Prop :=
  ∃ m, m ≤ n ∧ (levelRel sig ι m).struct v w

/-- `v` and `w` are propositions of levels up to `n`, with the same truth. -/
def SameTruth (v w : Term 0 []) : Prop :=
  ∃ m m' b b', m ≤ n ∧ m' ≤ n ∧ (levelRel sig ι m).prop v b ∧ (levelRel sig ι m').prop w b' ∧
    (b ↔ b')

/-- `v` and `w` are structurally equal types, or propositions with the same truth, of levels up to
`n`. -/
def StructCanonical (v w : Term 0 []) : Prop :=
  StructUpTo sig ι n v w ∨ SameTruth sig ι n v w

/-- The closed types `A` and `B` compute to structurally equal types of levels up to `n`. -/
def StructType (A B : Term 0 []) : Prop :=
  ∃ v w, Computesι sig ι A v ∧ Computesι sig ι B w ∧ StructCanonical sig ι n v w

/-- The graph of the level `n` gives the closed type `A` an equality. -/
def InGraph (A : Term 0 []) : Prop :=
  ∃ s F, NestRel sig ι n (fun m _ => levelRel sig ι m) s .plain A F

/-- The equality that the graph of the level `n` gives `A` relates `t` and `u`. -/
def GraphEq (A t u : Term 0 []) : Prop :=
  ∃ s F, NestRel sig ι n (fun m _ => levelRel sig ι m) s .plain A F ∧ F t u

/-- The equality that the graph of the level `n` gives the telescope `Θ` relates `t̄` and `ū`. -/
def GraphEqTel {ps : List Parameter} (Θ : Telescope 0 [] ps) (ts us : Terms 0 []) : Prop :=
  ∃ S, TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain) Θ S ∧ S ts us

/-- The unfolding at the level `n` relates two telescopes at some sorts. -/
def StructTel {ps : List Parameter} (Θ₁ Θ₂ : Telescope 0 [] ps) : Prop :=
  ∃ κs, TelStruct sig ι n (fun m _ => levelRel sig ι m) (levelRel sig ι n).struct κs Θ₁ Θ₂

/-- The unfolding at the level `n` relates two sequences of destructors. -/
def StructDes {Γ : Scope} {ns : List Name} (ds₁ ds₂ : Destructors 0 Γ ns) (θ₁ θ₂ : Subst 0 [] Γ) :
    Prop :=
  DesStruct sig ι n (fun m _ => levelRel sig ι m) (levelRel sig ι n).struct ds₁ ds₂ @θ₁ @θ₂

end Definitions

variable {sig : Signature} {ι : Interpretation} {n : Nat}

/-! ## Structurally Equal Types -/

theorem StructUpTo.symm {v w : Term 0 []} : StructUpTo sig ι n v w → StructUpTo sig ι n w v
  | ⟨m, hm, h⟩ => ⟨m, hm, levelRel_struct_iff.2 (levelRel_struct_iff.1 h).symm⟩

theorem StructUpTo.levelEquiv (hd : sig.Distinct) (hP : ∀ m, m < n → (levelRel sig ι m).IsPer)
    {v v' w w' : Term 0 []} (hv : Term.LevelEquiv v v') (hw : Term.LevelEquiv w w') :
    StructUpTo sig ι n v w → StructUpTo sig ι n v' w'
  | ⟨m, hm, h⟩ => ⟨m, hm, levelRel_struct_iff.2 ((levelRel_struct_iff.1 h).levelEquiv hd
      (levelRel_levelInvariant_of_isPer hd m fun k hk => hP k (Nat.lt_of_lt_of_le hk hm)) hv hw)⟩

theorem StructUpTo.left {v w : Term 0 []} : StructUpTo sig ι n v w →
    ∃ m R, m ≤ n ∧ UnivRel sig ι m (fun m _ => levelRel sig ι m) v R
  | ⟨m, hm, h⟩ => have ⟨R, hR⟩ := (levelRel_struct_iff.1 h).left; ⟨m, R, hm, hR⟩

theorem SameTruth.symm {v w : Term 0 []} : SameTruth sig ι n v w → SameTruth sig ι n w v :=
  fun ⟨m, m', b, b', hm, hm', h₁, h₂, h⟩ => ⟨m', m, b', b, hm', hm, h₂, h₁, h.symm⟩

theorem StructCanonical.symm {v w : Term 0 []} (h : StructCanonical sig ι n v w) :
    StructCanonical sig ι n w v :=
  h.imp StructUpTo.symm SameTruth.symm

theorem StructCanonical.of_type (hd : sig.Distinct) {v w : Term 0 []} {k : Nat}
    (hv : v.IsTypeOfSort sig .type k) (h : StructCanonical sig ι n v w) : StructUpTo sig ι n v w :=
  h.resolve_right fun ⟨_, _, _, _, _, _, h, _⟩ =>
    nomatch (hv.unique hd (levelRel_prop_iff.1 h).isTypeOfSort).1

theorem StructCanonical.of_prop (hd : sig.Distinct) {v w : Term 0 []} {k : Nat}
    (hv : v.IsTypeOfSort sig .prop k) (h : StructCanonical sig ι n v w) : SameTruth sig ι n v w :=
  h.resolve_left fun h => have ⟨_, _, _, hR⟩ := h.left; nomatch (hv.unique hd hR.isTypeOfSort).1

theorem StructType.symm {A B : Term 0 []} : StructType sig ι n A B → StructType sig ι n B A
  | ⟨v, w, hv, hw, h⟩ => ⟨w, v, hw, hv, h.symm⟩

theorem StructType.canonical (hd : sig.Distinct) {A B v w : Term 0 []}
    (h : StructType sig ι n A B) (hv : Computesι sig ι A v) (hw : Computesι sig ι B w) :
    StructCanonical sig ι n v w := by
  obtain ⟨v', w', hv', hw', h⟩ := h
  cases Computesι.det hd hv hv'
  cases Computesι.det hd hw hw'
  exact h

theorem StructType.inGraph {A B : Term 0 []} (h : StructType sig ι n A B) : InGraph sig ι n A := by
  obtain ⟨v, w, hv, -, h | ⟨m, m', b, b', hm, -, h, -⟩⟩ := h
  · obtain ⟨m, R, hm, hR⟩ := h.left
    exact ⟨.type, _, .plain hv ((FieldRel.univ rfl hR).levelLe hm)⟩
  · exact ⟨.type, _, .plain hv ((FieldRel.prop (levelRel_prop_iff.1 h)).levelLe hm)⟩

/-- Two types that the unfolding relates at a sort are structurally equal types of exactly this
sort. -/
theorem StructAt.hasStruct {κ : Universe 0} {v w : Term 0 []}
    (h : StructAt sig ι n (fun m _ => levelRel sig ι m) (levelRel sig ι n).struct κ v w) :
    v.IsTypeOfSort sig κ.quality κ.level.closedValue ∧
      w.IsTypeOfSort sig κ.quality κ.level.closedValue ∧ HasStruct sig ι v w := by
  have type : ∀ {m}, (levelRel sig ι m).struct v w →
      v.IsTypeOfSort sig .type m ∧ w.IsTypeOfSort sig .type m := fun h =>
    have ⟨_, h₁⟩ := (levelRel_struct_iff.1 h).left
    have ⟨_, h₂⟩ := (levelRel_struct_iff.1 h).symm.left
    ⟨h₁.isTypeOfSort, h₂.isTypeOfSort⟩
  cases h with
  | univ hs hn h => rw [hs, hn]; exact ⟨(type h).1, (type h).2, .univ _ h⟩
  | univBelow hs _ h => rw [hs]; exact ⟨(type h).1, (type h).2, .univ _ h⟩
  | prop hs hn h =>
    obtain ⟨b₁, b₂, h₁, h₂, hb⟩ := h
    rw [hs, hn]
    exact ⟨h₁.isTypeOfSort, h₂.isTypeOfSort,
      .prop _ ⟨b₁, b₂, levelRel_prop_iff.2 h₁, levelRel_prop_iff.2 h₂, hb⟩⟩
  | propBelow hs _ h =>
    obtain ⟨b₁, b₂, h₁, h₂, hb⟩ := h
    rw [hs]
    exact ⟨(levelRel_prop_iff.1 h₁).isTypeOfSort, (levelRel_prop_iff.1 h₂).isTypeOfSort,
      .prop _ ⟨b₁, b₂, h₁, h₂, hb⟩⟩

theorem StructAt.canonical {κ : Universe 0} {v w : Term 0 []} :
    StructAt sig ι n (fun m _ => levelRel sig ι m) (levelRel sig ι n).struct κ v w →
      StructCanonical sig ι n v w
  | .univ _ _ h => .inl ⟨n, Nat.le_refl n, h⟩
  | .univBelow _ hm h => .inl ⟨_, Nat.le_of_lt hm, h⟩
  | .prop _ _ ⟨b, b', h, h', hb⟩ =>
    .inr ⟨n, n, b, b', Nat.le_refl n, Nat.le_refl n, levelRel_prop_iff.2 h, levelRel_prop_iff.2 h',
      hb⟩
  | .propBelow _ hm ⟨b, b', h, h', hb⟩ =>
    .inr ⟨_, _, b, b', Nat.le_of_lt hm, Nat.le_of_lt hm, h, h', hb⟩

theorem StructAt.Computed.structType {κ : Universe 0} {A B : Term 0 []} :
    StructAt.Computed sig ι n (fun m _ => levelRel sig ι m) (levelRel sig ι n).struct κ A B →
      StructType sig ι n A B
  | ⟨v, w, hv, hw, h⟩ => ⟨v, w, hv, hw, h.canonical⟩

/-! ## Structurally Equal Instances -/

theorem StructUpTo.sort {κ : Universe 0} {w : Term 0 []} :
    StructUpTo sig ι n (.sort κ) w →
      ∃ l', w = .sort ⟨κ.quality, l'⟩ ∧ κ.level.closedValue = l'.closedValue
  | ⟨_, _, h⟩ => by
    cases (levelRel_struct_iff.1 h).unfold with
    | sort hl _ => exact ⟨_, rfl, hl⟩

section Instances

variable {decl : TypeDeclaration} {D : Name} {qs : List Quality} {ls : List (Level 0)}
  {ps : List Grade} {as : InstanceArgs 0 [] decl.scope} {w : Term 0 []}

theorem StructUpTo.codata (hd : sig.Distinct)
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : StructUpTo sig ι n (.inst D qs ls ps as) w) (hT : sig.HasCodataType D decl T)
    (hI : decl.AsMany qs ls ps) :
    ∃ (ls' : List (Level 0)) (hI' : decl.AsMany qs ls' ps) (as' : InstanceArgs 0 [] decl.scope),
      w = .inst D qs ls' ps as' ∧
        StructDes sig ι n ((T.body hI.inst).substLevels hI.levelSubst)
          ((T.body hI.inst).substLevels hI'.levelSubst) as.toSubst as'.toSubst := by
  obtain ⟨m, hm, h⟩ := h
  generalize hv : Term.inst D qs ls ps as = v at h
  cases (levelRel_struct_iff.1 h).unfold with
  | sort => cases hv
  | data hT' => exact (hd.inst_data_codata hT' hT hv.symm).elim
  | codata hT' _ hI₂ _ _ _ hds =>
    obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.codataInst_unique hT hT' hv
    exact ⟨_, hI₂, _, rfl, (hds.mono fun h => levelRel_struct_iff.2 h).levelLe hm⟩

theorem StructUpTo.data (hd : sig.Distinct)
    {T : DataType decl.sorts decl.grades decl.levels decl.scope}
    (h : StructUpTo sig ι n (.inst D qs ls ps as) w) (hT : sig.HasDataType D decl T)
    (hI : decl.AsMany qs ls ps) :
    ∃ (ls' : List (Level 0)) (hI' : decl.AsMany qs ls' ps) (as' : InstanceArgs 0 [] decl.scope),
      w = .inst D qs ls' ps as' ∧
        ∀ c ∈ T.constructors, StructTel sig ι n (c.fieldsAt hI.inst hI.levelSubst as)
          (c.fieldsAt hI.inst hI'.levelSubst as') := by
  obtain ⟨m, hm, h⟩ := h
  generalize hv : Term.inst D qs ls ps as = v at h
  cases (levelRel_struct_iff.1 h).unfold with
  | sort => cases hv
  | codata hT' => exact (hd.inst_data_codata hT hT' hv).elim
  | data hT' _ hI₂ _ _ _ hΘ =>
    obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.dataInst_unique hT hT' hv
    exact ⟨_, hI₂, _, rfl, fun c hc =>
      ⟨_, ((hΘ c hc).mono fun h => levelRel_struct_iff.2 h).levelLe hm⟩⟩

end Instances

/-! ## Equal Terms

The equality that the graph gives a type or a telescope is unique, so that an unfolding, which reads
one of its derivations, is read at every other one. -/

section Terms

variable (hd : sig.Distinct) (hP : ∀ m, m < n → (levelRel sig ι m).IsPer)
include hd hP

theorem GraphEq.iff_nest {s : Quality} {A : Term 0 []} {F : TermRel}
    (hF : NestRel sig ι n (fun m _ => levelRel sig ι m) s .plain A F) (t u : Term 0 []) :
    GraphEq sig ι n A t u ↔ F t u :=
  ⟨fun ⟨_, _, h, ht⟩ => (NestRel.unique hd hP h _ _ hF t u).1 ht, fun h => ⟨s, F, hF, h⟩⟩

theorem GraphEq.iff {s : Quality} {A v : Term 0 []} {F : TermRel} (hA : Computesι sig ι A v)
    (hF : FieldRel sig ι n (fun m _ => levelRel sig ι m) s v F) (t u : Term 0 []) :
    GraphEq sig ι n A t u ↔ F t u :=
  GraphEq.iff_nest hd hP (.plain hA hF) t u

theorem GraphEq.isPer (A : Term 0 []) : IsPer (GraphEq sig ι n A) where
  symm := fun ⟨s, F, h, ht⟩ => ⟨s, F, h, (NestRel.isPer hd hP .plain h).symm ht⟩
  trans := fun ⟨s, F, h, ht⟩ hu =>
    ⟨s, F, h, (NestRel.isPer hd hP .plain h).trans ht ((GraphEq.iff_nest hd hP h _ _).1 hu)⟩

theorem GraphEqTel.iff {ps : List Parameter} {Θ : Telescope 0 [] ps} {S : FieldsRel}
    (hS : TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain) Θ S)
    (ts us : Terms 0 []) : GraphEqTel sig ι n Θ ts us ↔ S ts us :=
  ⟨fun ⟨_, h, ht⟩ => (TelRel.unique hd hP h _ _ hS ts us).1 ht, fun h => ⟨S, hS, h⟩⟩

theorem StructTel.cons_inv {q q' : Grade} {p : Parameter} {ps : List Parameter} {A₁ A₂ : Term 0 []}
    {Θ₁ Θ₂ : Telescope 0 [.var] ps}
    (h : StructTel sig ι n (.cons q p A₁ Θ₁) (.cons q' p A₂ Θ₂)) :
    StructType sig ι n A₁ A₂ ∧ ∀ a₁ a₂, GraphEq sig ι n A₁ a₁ a₂ →
      StructTel sig ι n (Θ₁.subst₀ (Subst₀.single a₁)) (Θ₂.subst₀ (Subst₀.single a₂)) := by
  obtain ⟨κs, h⟩ := h
  cases h with
  | cons hA hv hF hΘ =>
    exact ⟨hA.structType, fun a₁ a₂ ha => ⟨_, hΘ a₁ a₂ ((GraphEq.iff hd hP hv hF _ _).1 ha)⟩⟩

theorem StructDes.cons_inv {Γ : Scope} {d : Name} {ns : List Name} {ps : List Parameter}
    {p q ς p' q' ς' : Grade} {Θ₁ Θ₂ : Telescope 0 Γ ps} {κs₁ κs₂ : List (Universe 0)}
    {B₁ B₂ : Term 0 (Γ.extend ps.length)} {κ₁ κ₂ : Universe 0}
    {ψ : ResultOwnership Grade ps.length} {ds₁ ds₂ : Destructors 0 (.secondOrder ps ψ :: Γ) ns}
    {θ₁ θ₂ : Subst 0 [] Γ}
    (h : StructDes sig ι n (.cons (d := d) p q ς Θ₁ κs₁ B₁ κ₁ ψ ds₁)
      (.cons (d := d) p' q' ς' Θ₂ κs₂ B₂ κ₂ ψ ds₂) @θ₁ @θ₂) :
    StructTel sig ι n (Θ₁.subst θ₁) (Θ₂.subst θ₂) ∧
      (∀ ts us : Args 0 [] ps, GraphEqTel sig ι n (Θ₁.subst θ₁) ts.terms us.terms →
        StructType sig ι n (B₁.subst (Subst.append θ₁ ts.toSubst))
          (B₂.subst (Subst.append θ₂ us.toSubst))) ∧
      ∀ f₁ f₂ : Term 0 (Scope.extend [] ps.length),
        (∀ ts us : Args 0 [] ps, GraphEqTel sig ι n (Θ₁.subst θ₁) ts.terms us.terms →
          GraphEq sig ι n (B₁.subst (Subst.append θ₁ ts.toSubst)) (f₁.subst ts.toSubst)
            (f₂.subst us.toSubst)) →
        StructDes sig ι n ds₁ ds₂ (Subst.snoc (e := .secondOrder ps ψ) θ₁ f₁)
          (Subst.snoc (e := .secondOrder ps ψ) θ₂ f₂) := by
  cases h with
  | cons hΘ hG hB F hF hds =>
    refine ⟨⟨_, hΘ⟩, fun ts us h => (hB ts us ((GraphEqTel.iff hd hP hG _ _).1 h)).structType,
      fun f₁ f₂ h => hds f₁ f₂ fun ts us hts => ?_⟩
    obtain ⟨v, hv, hF⟩ := hF ts ((TelRel.isPer hd hP (fun _ => .plain) hG).left hts)
    exact (GraphEq.iff hd hP hv hF _ _).1 (h ts us ((GraphEqTel.iff hd hP hG _ _).2 hts))

end Terms

end Sic.Core
