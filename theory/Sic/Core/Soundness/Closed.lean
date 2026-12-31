module

public import Sic.Core.Meaning
import Sic.Core.Meaning.Equality.Properties
import Sic.Core.Meaning.Exactness
import Sic.Core.Meaning.Judgments
import Sic.Core.Meaning.StructuralEquality.Unfolding
import Sic.Core.Meaning.StructuralEqualityLaws
import Sic.Core.Meaning.Uniqueness
import Sic.Core.Results.Extension
import Sic.Core.Resumption.Extension

/-!
# Closed Judgments

This module states the properties of the closed judgments of the meaning that the soundness of the
rules uses.
They hold in every signature whose names are distinct, so that a closed term computes to one
canonical term at most, and each type has a unique equality of its terms.

ADE prove these properties on their logical relation, at two derivations of the reducibility of the
types, which their relation does not identify.
The meaning of Sic gives each type a unique equality, `HasEq.unique`, from which they follow at
once.
-/

@[expose] public section

namespace Sic.Core

/-! ## Canonical Terms

The equality `eq(v)` of a closed canonical type that is not a proposition relates canonical terms,
as the meaning of the judgments says, while the equality of the proofs of a proposition relates all
the closed terms when it is true.
A type that has the equality of a proposition, and relates some terms, is then a proposition too,
which the conversion needs, since the clauses of the equality of terms depend on whether the type
computes to a proposition. -/

theorem UnivRel.type_canonical {sig sig' : Signature} {ι : Interpretation} {n : Nat}
    {below : LevelRel.Below n} {v : Term 0 []} {R : TermRel} (h : UnivRel sig ι n below v R) :
    Canonical sig' v := by
  cases h with
  | univ => exact .sort _
  | prop => exact .sort _
  | data _ _ hv => subst hv; exact .inst _ _ _ _ _
  | codata _ _ hv => subst hv; exact .inst _ _ _ _ _

theorem PropRel.type_canonical {sig sig' : Signature} {ι : Interpretation} {n : Nat}
    {below : LevelRel.Below n} {v : Term 0 []} {b : Prop} (h : PropRel sig ι n below v b) :
    Canonical sig' v := by
  cases h with
  | data _ _ hv => subst hv; exact .inst _ _ _ _ _
  | codata _ _ hv => subst hv; exact .inst _ _ _ _ _
  | equalityUniv | equalityProp => exact .equality _ _ _ _ _

theorem DataType.ctorRel_canonical {sig' : Signature} {j g k : Nat} {Δ : Scope} {D : Name}
    {T : DataType j g k Δ} {S : Constructor j g k Δ → FieldsRel} {v w : Term 0 []}
    (h : T.ctorRel D S v w) : Canonical sig' v ∧ Canonical sig' w := by
  obtain ⟨_, _, _, _, ⟨_, _, _, _, _, rfl⟩, ⟨_, _, _, _, _, rfl⟩, _⟩ := h
  exact ⟨.ctor _ _ _ _ _ _ _, .ctor _ _ _ _ _ _ _⟩

theorem DataType.blockRel_canonical {sig' : Signature} {j g k : Nat} {Δ : Scope}
    {Ts : List (DataType j g k Δ)} {E : IndexRel (Term 0 [])}
    {G : BlockFamily → Constructor j g k Δ → Term 0 [] → FieldsRel} {D : Name} {A v w : Term 0 []}
    (h : DataType.blockRel Ts E G D A v w) : Canonical sig' v ∧ Canonical sig' w :=
  Family.lfp_least (X := fun _ _ a => Canonical sig' a.1 ∧ Canonical sig' a.2)
    (fun _ _ _ _ _ => .rfl) (fun _ _ _ _ ⟨_, _, _, hc⟩ => DataType.ctorRel_canonical hc) h

theorem canonicalRel_canonical {sig : Signature} {ι : Interpretation} {D : Name} {S : ObsRel}
    {v w : Term 0 []} (h : canonicalRel sig D S v w) :
    Canonical (sig.interpret ι) v ∧ Canonical (sig.interpret ι) w :=
  have ⟨_, _, h₁, h₂, _⟩ := h
  ⟨h₁.canonical.interpret, h₂.canonical.interpret⟩

theorem CodataType.blockRel_canonical {sig : Signature} {ι : Interpretation} {j g k : Nat}
    {Δ : Scope} {Ts : List (CodataType j g k Δ)} {E : IndexRel (Term 0 [])}
    {G : BlockFamily → CodataType j g k Δ → Term 0 [] → ObsRel} {D : Name} {A v w : Term 0 []}
    (hA : E D A A) (h : CodataType.blockRel sig Ts E G D A v w) :
    Canonical (sig.interpret ι) v ∧ Canonical (sig.interpret ι) w :=
  have ⟨_, _, hc, hx⟩ := h
  have ⟨_, _, _, hcr⟩ := hc D A hA _ hx
  canonicalRel_canonical hcr

/-- The terms that the equality of a type that is not a proposition relates are canonical forms
of the signature of the meaning. -/
theorem HasEq.canonical {sig : Signature} {ι : Interpretation} {v w₁ w₂ : Term 0 []} {R : TermRel} :
    HasEq sig ι v R → ¬ IsProp sig ι v → R w₁ w₂ →
      Canonical (sig.interpret ι) w₁ ∧ Canonical (sig.interpret ι) w₂
  | .univ _ h, _, hvw => by
    cases levelRel_univ_iff.1 h with
    | univ =>
      have h := levelRel_struct_iff.1 hvw.1
      obtain ⟨_, h₁⟩ := h.left
      obtain ⟨_, h₂⟩ := h.symm.left
      exact ⟨h₁.type_canonical, h₂.type_canonical⟩
    | prop =>
      obtain ⟨_, _, h₁, h₂, -⟩ := hvw
      exact ⟨(levelRel_prop_iff.1 h₁).type_canonical, (levelRel_prop_iff.1 h₂).type_canonical⟩
    | data => exact DataType.blockRel_canonical hvw
    | codata _ _ _ _ _ _ _ _ hv₀ => exact CodataType.blockRel_canonical hv₀ hvw
  | .prop k b h _, hn, _ => absurd ⟨k, b, h⟩ hn

/-- A closed term that is a head normal form of no signature: a proof, which neither computes nor is
stuck. -/
def Term.unknown : Term 0 [] := .refl .prop .zero (.sort ⟨.prop, .zero⟩) (.sort ⟨.prop, .zero⟩)

theorem Term.unknown_not_whnf {sig : Signature} : ¬ Whnf sig Term.unknown := by
  generalize h : Term.unknown = t
  intro hw
  cases hw with
  | canonical hc => cases hc <;> exact nomatch h
  | ne hn => cases hn <;> exact nomatch h

theorem HasEq.prop_any {sig : Signature} {ι : Interpretation} {v t u t' u' : Term 0 []}
    {R : TermRel} (hd : sig.Distinct) (hA : HasEq sig ι v R) (hp : IsProp sig ι v) (htu : R t u) :
    R t' u' := by
  obtain ⟨k, b, hk⟩ := hp
  have hR : ∀ t u, R t u ↔ b := hA.unique hd (.prop k b hk fun _ _ => .rfl)
  exact (hR _ _).2 ((hR t u).1 htu)

theorem ValidEqTerm₀.prop_true {sig : Signature} {ι : Interpretation} {t u A v : Term 0 []}
    {n : Nat} {b : Prop} (h : ValidEqTerm₀ sig ι t u A) (hA : Computesι sig ι A v)
    (hb : (levelRel sig ι n).prop v b) : b := by
  obtain ⟨v', R, hv', hR, htu⟩ := h.2.2 ⟨_, hA, n, b, hb⟩
  cases Computesι.det h.1.1 hv' hA
  exact (hR.unique h.1.1 (.prop n b hb fun _ _ => .rfl) _ _).1 htu

theorem ComputesToProp.isProp {sig : Signature} {ι : Interpretation} {A v : Term 0 []}
    (hp : ComputesToProp sig ι A) (hd : sig.Distinct) (hA : Computesι sig ι A v) :
    IsProp sig ι v := by
  obtain ⟨A₁, hA₁, hp⟩ := hp
  cases Computesι.det hd hA hA₁
  exact hp

theorem ValidEqTerm₀.prop_any {sig : Signature} {ι : Interpretation} (hd : sig.Distinct)
    {t u t' u' A : Term 0 []} (h : ValidEqTerm₀ sig ι t u A) (hA : ComputesToProp sig ι A) :
    ValidEqTerm₀ sig ι t' u' A := by
  obtain ⟨w, R, hw, hR, hrel⟩ := h.2.2 hA
  exact ⟨h.1, fun hn => absurd hA hn,
    fun _ => ⟨w, R, hw, hR, hR.prop_any hd (hA.isProp hd hw) hrel⟩⟩

theorem HasEq.isProp_or {sig : Signature} {ι : Interpretation} {v : Term 0 []} {R : TermRel}
    (hd : sig.Distinct) : HasEq sig ι v R → IsProp sig ι v ∨ ¬ IsProp sig ι v
  | .univ _ h => .inr fun ⟨_, _, h'⟩ => HasEq.univ_not_prop hd h h'
  | .prop k b h _ => .inl ⟨k, b, h⟩

theorem HasEq.isProp_of_prop {sig : Signature} {ι : Interpretation} {v w t u : Term 0 []}
    {R : TermRel} (hd : sig.Distinct) (hA : HasEq sig ι v R) (hB : HasEq sig ι w R)
    (hp : IsProp sig ι v) (htu : R t u) : IsProp sig ι w :=
  (hB.isProp_or hd).elim id fun hn =>
    (Term.unknown_not_whnf (.canonical (hB.canonical hn (hA.prop_any hd hp htu
      (u' := Term.unknown))).1)).elim

theorem HasEq.isProp_iff {sig : Signature} {ι : Interpretation} {v w t u : Term 0 []}
    {R : TermRel} (hd : sig.Distinct) (hA : HasEq sig ι v R) (hB : HasEq sig ι w R) (htu : R t u) :
    IsProp sig ι v ↔ IsProp sig ι w :=
  ⟨fun hp => hA.isProp_of_prop hd hB hp htu, fun hp => hB.isProp_of_prop hd hA hp htu⟩

/-! ## Partial Equivalence Relations

The closed judgments of equality are symmetric and transitive, as the rules `(sym)` and `(trans)`
say, so that they relate each of their sides to itself. -/

theorem EqTypeClause.symm {sig : Signature} {ι : Interpretation} {A B : Term 0 []} :
    EqTypeClause sig ι A B → EqTypeClause sig ι B A
  | ⟨A₀, B₀, hA, hB, h⟩ => ⟨B₀, A₀, hB, hA, h.symm⟩

/-- ADE: [`symEq`][ADE], in `Definition/LogicalRelation/Properties/Symmetry.agda`. -/
theorem ValidEqType₀.symm {sig : Signature} {ι : Interpretation} {A B : Term 0 []}
    (h : ValidEqType₀ sig ι A B) : ValidEqType₀ sig ι B A :=
  ⟨h.1, h.2.symm⟩

theorem EqTypeClause.trans {sig : Signature} {ι : Interpretation} {A B C : Term 0 []}
    (hd : sig.Distinct) :
    EqTypeClause sig ι A B → EqTypeClause sig ι B C → EqTypeClause sig ι A C
  | ⟨A₀, B₀, hA, hB, h⟩, ⟨B₁, C₀, hB', hC, h'⟩ => by
    cases Computesι.det hd hB hB'
    exact ⟨A₀, C₀, hA, hC, h.trans hd h'⟩

/-- ADE: [`transEq`][ADE], in `Definition/LogicalRelation/Properties/Transitivity.agda`. -/
theorem ValidEqType₀.trans {sig : Signature} {ι : Interpretation} {A B C : Term 0 []}
    (h : ValidEqType₀ sig ι A B) (h' : ValidEqType₀ sig ι B C) : ValidEqType₀ sig ι A C :=
  ⟨h.1, h.2.trans h.1 h'.2⟩

/-- The first of two equal closed types computes to a type of a sort. -/
theorem ValidEqType₀.isType {sig : Signature} {ι : Interpretation} {A B : Term 0 []}
    (h : ValidEqType₀ sig ι A B) : IsType₀ sig ι A :=
  ⟨h.1, h.2.computesToTypeOfSort⟩

theorem EqTermClause.symm {sig : Signature} {ι : Interpretation} {t u A : Term 0 []}
    (hd : sig.Distinct) (h : EqTermClause sig ι t u A) : EqTermClause sig ι u t A := by
  refine ⟨fun hn => ?_, fun hp => ?_⟩
  · obtain ⟨A₀, v, w, R, hA, ht, hu, hR, hvw⟩ := h.1 hn
    exact ⟨A₀, w, v, R, hA, hu, ht, hR, (hR.isPer hd).symm hvw⟩
  · obtain ⟨A₀, R, hA, hR, htu⟩ := h.2 hp
    exact ⟨A₀, R, hA, hR, (hR.isPer hd).symm htu⟩

/-- ADE: [`symEqTerm`][ADE], in `Definition/LogicalRelation/Properties/Symmetry.agda`. -/
theorem ValidEqTerm₀.symm {sig : Signature} {ι : Interpretation} {t u A : Term 0 []}
    (h : ValidEqTerm₀ sig ι t u A) : ValidEqTerm₀ sig ι u t A :=
  ⟨h.1, h.2.symm h.1.1⟩

theorem EqTermClause.trans {sig : Signature} {ι : Interpretation} {t u w A : Term 0 []}
    (hd : sig.Distinct) (h : EqTermClause sig ι t u A) (h' : EqTermClause sig ι u w A) :
    EqTermClause sig ι t w A := by
  refine ⟨fun hn => ?_, fun hp => ?_⟩
  · obtain ⟨A₀, v₁, v₂, R, hA, ht, hu, hR, hv⟩ := h.1 hn
    obtain ⟨A₁, v₃, v₄, R', hA', hu', hw, hR', hv'⟩ := h'.1 hn
    cases Computesι.det hd hA hA'
    cases Computesι.det hd hu hu'
    exact ⟨A₀, v₁, v₄, R, hA, ht, hw, hR, (hR.isPer hd).trans hv ((hR'.unique hd hR _ _).1 hv')⟩
  · obtain ⟨A₀, R, hA, hR, htu⟩ := h.2 hp
    obtain ⟨A₁, R', hA', hR', huw⟩ := h'.2 hp
    cases Computesι.det hd hA hA'
    exact ⟨A₀, R, hA, hR, (hR.isPer hd).trans htu ((hR'.unique hd hR _ _).1 huw)⟩

/-- ADE: [`transEqTerm`][ADE], in `Definition/LogicalRelation/Properties/Transitivity.agda`. -/
theorem ValidEqTerm₀.trans {sig : Signature} {ι : Interpretation} {t u w A : Term 0 []}
    (h : ValidEqTerm₀ sig ι t u A) (h' : ValidEqTerm₀ sig ι u w A) : ValidEqTerm₀ sig ι t w A :=
  ⟨h.1, h.2.trans h.1.1 h'.2⟩

theorem ValidEqTerm₀.left {sig : Signature} {ι : Interpretation} {t u A : Term 0 []}
    (h : ValidEqTerm₀ sig ι t u A) : ValidTerm₀ sig ι t A :=
  h.trans h.symm

theorem ValidEqTerm₀.right {sig : Signature} {ι : Interpretation} {t u A : Term 0 []}
    (h : ValidEqTerm₀ sig ι t u A) : ValidTerm₀ sig ι u A :=
  h.symm.trans h

/-! ## Conversion

The equality of terms holds at every type equal to its own, as `(conv_≡)` says. -/

theorem EqTermClause.conv {sig : Signature} {ι : Interpretation} {t u A B : Term 0 []}
    (hd : sig.Distinct) (h : EqTermClause sig ι t u A) (hAB : EqTypeClause sig ι A B) :
    EqTermClause sig ι t u B := by
  obtain ⟨A₀, B₀, hA, hB, hs⟩ := hAB
  obtain ⟨R, hA₀, hB₀⟩ := hs.exists_hasEq hd
  rcases hA₀.isProp_or hd with hpA₀ | hnA₀
  · have hpA : ComputesToProp sig ι A := ⟨A₀, hA, hpA₀⟩
    obtain ⟨A₁, R', hA', hR', htu⟩ := h.2 hpA
    cases Computesι.det hd hA hA'
    have htu : R t u := (hR'.unique hd hA₀ t u).1 htu
    have hpB₀ : IsProp sig ι B₀ := (hA₀.isProp_iff hd hB₀ htu).1 hpA₀
    exact ⟨fun hn => absurd ⟨B₀, hB, hpB₀⟩ hn, fun _ => ⟨B₀, R, hB, hB₀, htu⟩⟩
  · obtain ⟨A₁, v, w, R', hA', ht, hu, hR', hvw⟩ := h.1 fun hpA => hnA₀ (hpA.isProp hd hA)
    cases Computesι.det hd hA hA'
    have hvw : R v w := (hR'.unique hd hA₀ v w).1 hvw
    refine ⟨fun _ => ⟨B₀, v, w, R, hB, ht, hu, hB₀, hvw⟩, fun hpB => ?_⟩
    exact ⟨B₀, R, hB, hB₀, hB₀.prop_any hd (hpB.isProp hd hB) hvw⟩

/-- ADE: [`convEqTerm₁`][ADE], in `Definition/LogicalRelation/Properties/Conversion.agda`. -/
theorem ValidEqTerm₀.conv {sig : Signature} {ι : Interpretation} {t u A B : Term 0 []}
    (h : ValidEqTerm₀ sig ι t u A) (hAB : ValidEqType₀ sig ι A B) : ValidEqTerm₀ sig ι t u B :=
  ⟨hAB.symm.isType, h.2.conv hAB.1 hAB.2⟩

/-! ## Reduction

A step of reduction of a term or of a type changes no closed judgment, as `(δ)` needs.
The steps are those of the signature whose constants are interpreted, where the meaning computes, so
that a declared constant whose entry records a universe as the sort of its type steps to its
interpretation.
`Red.interpret` gives the steps of the signature itself.
-/

theorem Red.interpret {sig : Signature} {ι : Interpretation} {k : Nat} {Γ : Scope}
    {t u : Term k Γ} : Red sig t u → Red (sig.interpret ι) t u
  | .delta h hqp hl hκ => .delta (List.mem_map_of_mem (f := Entry.interpret ι) h) hqp hl hκ
  | .iota h hi hD hc hI hu hrs hv hκ =>
    .iota (List.mem_map_of_mem (f := Entry.interpret ι) h) hi hD hc hI hu
      (Terms.ResultTerms.ofTypeDeclarations
        (fun _ hdecl => List.mem_map_of_mem (f := Entry.interpret ι) hdecl) hrs) hv hκ
  | .recursor h hκ => .recursor h.interpret hκ
  | .beta h hi hD hI hg hv hd hT hB hκ hw =>
    .beta (List.mem_map_of_mem (f := Entry.interpret ι) h) hi hD hI hg hv hd hT hB hκ
      (hw.ofTypeDeclarations fun _ hdecl => List.mem_map_of_mem (f := Entry.interpret ι) hdecl)
  | .obs h hT hqp hB hκ =>
    .obs h.interpret hT.interpret hqp hB hκ
  | .transpU hκ hC => .transpU hκ hC
  | .castLeft hκ₀ hκ h => .castLeft hκ₀ hκ h.interpret
  | .castRight hκ₀ hκ hc h => .castRight hκ₀ hκ hc.interpret h.interpret
  | .castTerm hκ₀ hκ hT h₁ h₂ hh h =>
    .castTerm hκ₀ hκ hT.interpret h₁ h₂ (Term.SameHead.interpret_iff.2 hh) h.interpret
  | .castSort hκ₀ hκ hl => .castSort hκ₀ hκ hl
  | .castCtor hκ₀ hκ hT hc hn hI₁ hI₂ h₁ h₂ hh ts =>
    .castCtor hκ₀ hκ hT.interpret hc hn hI₁ hI₂ h₁ h₂ (Term.SameHead.interpret_iff.2 hh) ts
  | .castObs hκ₀ hκ hT hI₁ hI₂ h₁ h₂ hh hd hB hκB ts ts' u' hu' hts' =>
    .castObs hκ₀ hκ hT.interpret hI₁ hI₂ h₁ h₂ (Term.SameHead.interpret_iff.2 hh) hd hB hκB ts ts'
      u' hu' hts'

theorem RedStar.interpret {sig : Signature} {ι : Interpretation} {k : Nat} {Γ : Scope}
    {t u : Term k Γ} (h : RedStar sig t u) : RedStar (sig.interpret ι) t u := by
  induction h with
  | refl => exact .refl _
  | step h _ ih => exact .step h.interpret ih

open Sic.Grading in
theorem Red.iota_plain {sig : Signature} {k : Nat} {Γ : Scope} {decl : TypeDeclaration}
    {i j : Nat} {T : DataType decl.sorts decl.grades decl.levels decl.scope}
    {con : Constructor decl.sorts decl.grades decl.levels decl.scope} {Δ : Scope} {r ς χ : Grade}
    {κ : Universe k} {D D' : Name} {qs qs' : List Quality} {ls ls' : List (Level k)}
    {ps ps' : List Grade} {as : InstanceArgs k Γ Δ} {as' : InstanceArgs k Γ decl.scope} {c : Name}
    {fs : Terms k Γ} {Cs : Motives k Γ} {us : Branches k Γ} {nv n : Nat}
    {u : Term k (((Γ.extend nv).extend n).extend 0)} {v : Term k Γ}
    (h : .typeDeclaration decl ∈ sig)
    (hi : decl.cases[i]? = some (j, T, con)) (hD : T.name = D) (hc : con.name = c)
    (hI : decl.AsMany qs' ls' ps')
    (hpl : ∀ ν ∈ (con.fields hI.inst).nest decl.names, ν = .plain)
    (ts : Args k Γ (con.params hI.inst)) (hts : ts.terms = fs)
    (hu : us.get i = some ⟨nv, n, 0, u⟩)
    (hv : u.instantiateTerms₃ (as'.varyingTerms nv .nil) fs .nil = some v)
    (hκ : κ.quality = .type) :
    Red sig (.recursor r ς χ D' qs' ls' ps' as' (.ctor D qs ls ps as c fs) κ Cs us) v := by
  subst hts
  exact .iota h hi hD hc hI hu (Telescope.resultTerms_of_plain _ _ _ ts hpl) hv hκ

open Sic.Grading in
theorem RedStar.recursor {sig' : Signature} {k : Nat} {Γ Δ : Scope} {r ς χ : Grade}
    {κ : Universe k} {D : Name}
    {qs : List Quality} {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ Δ}
    {Cs : Motives k Γ} {us : Branches k Γ} {t t' : Term k Γ} (h : RedStar sig' t t')
    (hκ : κ.quality = .type) :
    RedStar sig' (.recursor r ς χ D qs ls ps as t κ Cs us)
      (.recursor r ς χ D qs ls ps as t' κ Cs us) := by
  induction h with
  | refl => exact .refl _
  | step h _ ih => exact .step (.recursor h hκ) ih

theorem Computesι.red_iff {sig : Signature} {ι : Interpretation} {t t' v : Term 0 []}
    (hd : sig.Distinct) (h : Red (sig.interpret ι) t t') :
    Computesι sig ι t v ↔ Computesι sig ι t' v := by
  have hd := hd.interpret (ι := ι)
  constructor
  · rintro ⟨hs, hw⟩
    cases hs with
    | refl => exact (hw.not_red hd h).elim
    | step h' hs => cases h.det hd h'; exact ⟨hs, hw⟩
  · rintro ⟨hs, hw⟩
    exact ⟨.step h hs, hw⟩

theorem Computesι.redStar_iff {sig : Signature} {ι : Interpretation} (hd : sig.Distinct)
    {t t' v : Term 0 []} (h : RedStar (sig.interpret ι) t t') :
    Computesι sig ι t v ↔ Computesι sig ι t' v := by
  induction h with
  | refl => exact .rfl
  | step h _ ih => exact (Computesι.red_iff hd h).trans ih

theorem ComputesToProp.red_iff {sig : Signature} {ι : Interpretation} {A A' : Term 0 []}
    (hd : sig.Distinct) (h : Red (sig.interpret ι) A A') :
    ComputesToProp sig ι A ↔ ComputesToProp sig ι A' := by
  simp only [ComputesToProp, Computesι.red_iff hd h]

theorem EqTermClause.red_iff {sig : Signature} {ι : Interpretation} {t t' u A : Term 0 []}
    (hd : sig.Distinct) (h : Red (sig.interpret ι) t t') :
    EqTermClause sig ι t u A ↔ EqTermClause sig ι t' u A := by
  refine and_congr (by simp only [Computesι.red_iff hd h]) ⟨fun h' hp => ?_, fun h' hp => ?_⟩
  · obtain ⟨A₀, R, hA, hR, htu⟩ := h' hp
    exact ⟨A₀, R, hA, hR, hR.prop_any hd (hp.isProp hd hA) htu⟩
  · obtain ⟨A₀, R, hA, hR, htu⟩ := h' hp
    exact ⟨A₀, R, hA, hR, hR.prop_any hd (hp.isProp hd hA) htu⟩

theorem EqTermClause.red_type_iff {sig : Signature} {ι : Interpretation} {t u A A' : Term 0 []}
    (hd : sig.Distinct) (h : Red (sig.interpret ι) A A') :
    EqTermClause sig ι t u A ↔ EqTermClause sig ι t u A' := by
  simp only [EqTermClause, ComputesToProp.red_iff hd h, Computesι.red_iff hd h]

/-- ADE: [`redSubst*Term`][ADE], in `Definition/LogicalRelation/Properties/Reduction.agda`. -/
theorem ValidEqTerm₀.red_iff {sig : Signature} {ι : Interpretation} {t t' u A : Term 0 []}
    (hd : sig.Distinct) (h : Red (sig.interpret ι) t t') :
    ValidEqTerm₀ sig ι t u A ↔ ValidEqTerm₀ sig ι t' u A := by
  simp only [ValidEqTerm₀, EqTermClause.red_iff hd h]

theorem ValidEqTerm₀.redStar_iff {sig : Signature} {ι : Interpretation} (hd : sig.Distinct)
    {t t' u A : Term 0 []}
    (h : RedStar (sig.interpret ι) t t') :
    ValidEqTerm₀ sig ι t u A ↔ ValidEqTerm₀ sig ι t' u A := by
  induction h with
  | refl => exact .rfl
  | step h _ ih => exact (ValidEqTerm₀.red_iff hd h).trans ih

theorem ValidEqTerm₀.red_type_iff {sig : Signature} {ι : Interpretation} {t u A A' : Term 0 []}
    (hd : sig.Distinct) (h : Red (sig.interpret ι) A A') :
    ValidEqTerm₀ sig ι t u A ↔ ValidEqTerm₀ sig ι t u A' := by
  simp only [ValidEqTerm₀, IsType₀, ComputesToTypeOfSort, Computesι.red_iff hd h,
    EqTermClause.red_type_iff hd h]

/-! ## Sorts

Equal terms of a sort are equal types, as `(U_type≡)` and `(Ω_type≡)` say, and two sorts at levels
of the same value are equal terms of the universe above them, as `(U_≡)` and `(Ω_≡)` say. -/

/-- The closed case of `(U_type≡)`.

ADE: [`⊩≡∷U→⊩≡`][ADE], in `Definition/LogicalRelation/Substitution/Introductions/Universe.agda`. -/
theorem ValidEqTerm₀.univType {sig : Signature} {ι : Interpretation} {A B : Term 0 []}
    {l : Level 0} (h : ValidEqTerm₀ sig ι A B (.sort ⟨.type, l⟩)) : ValidEqType₀ sig ι A B := by
  obtain ⟨⟨hd, -⟩, hcl⟩ := h
  obtain ⟨v, w, R, hv, hw, hR, hvw⟩ := hcl.sort_inv
  cases hR with
  | univ n hn =>
    cases levelRel_univ_iff.1 hn with
    | univ =>
      exact ⟨hd, v, w, hv, hw, .univ _ hvw.1⟩
    | data _ _ hv => cases hv
    | codata _ _ hv => cases hv
  | prop _ _ hp => exact absurd ⟨_, _, hp⟩ not_isProp_sort

/-- The closed case of `(Ω_type≡)`. -/
theorem ValidEqTerm₀.propType {sig : Signature} {ι : Interpretation} {A B : Term 0 []}
    {l : Level 0} (h : ValidEqTerm₀ sig ι A B (.sort ⟨.prop, l⟩)) : ValidEqType₀ sig ι A B := by
  obtain ⟨⟨hd, -⟩, hcl⟩ := h
  obtain ⟨v, w, R, hv, hw, hR, hvw⟩ := hcl.sort_inv
  cases hR with
  | univ n hn =>
    cases levelRel_univ_iff.1 hn with
    | prop =>
      exact ⟨hd, v, w, hv, hw, .prop _ hvw⟩
    | data _ _ hv => cases hv
    | codata _ _ hv => cases hv
  | prop _ _ hp => exact absurd ⟨_, _, hp⟩ not_isProp_sort

/-- Two equal types of a sort are equal types. -/
theorem ValidEqTerm₀.sortType {sig : Signature} {ι : Interpretation} {A B : Term 0 []}
    {κ : Universe 0} (h : ValidEqTerm₀ sig ι A B (.sort κ)) : ValidEqType₀ sig ι A B := by
  obtain ⟨q, l⟩ := κ
  cases q with
  | type => exact h.univType
  | prop => exact h.propType

/-- A sort is a closed type. -/
theorem ValidType₀.sort {sig : Signature} (ι : Interpretation) (hd : sig.Distinct)
    (κ : Universe 0) : ValidType₀ sig ι (.sort κ) :=
  ⟨hd, _, _, (Whnf.sort _).computes, (Whnf.sort _).computes, hasStruct_sort_iff.2 ⟨rfl, rfl⟩⟩

/-- The closed case of `(U_≡)` and `(Ω_≡)`.

ADE: [`⊩U≡U∷U`][ADE], in `Definition/LogicalRelation/Substitution/Introductions/Universe.agda`. -/
theorem ValidEqTerm₀.sort {sig : Signature} {ι : Interpretation} (hd : sig.Distinct)
    {q : Quality} {l₁ l₂ : Level 0} (hl : l₁ ≈ l₂) :
    ValidEqTerm₀ sig ι (.sort ⟨q, l₁⟩) (.sort ⟨q, l₂⟩) (.sort ⟨.type, .succ l₁⟩) := by
  have hU := HasEq.univ (sig := sig) (ι := ι) (l₁.closedValue + 2)
    (levelRel_univ_iff.2 (.univ (l := .succ l₁) (k := l₁.closedValue + 1) rfl rfl))
  have h₂ : l₂.closedValue = l₁.closedValue := (hl Fin.elim0).symm
  refine ⟨(ValidType₀.sort ι hd _).isType,
    fun _ => ⟨_, _, _, _, (Whnf.sort _).computes, (Whnf.sort _).computes, (Whnf.sort _).computes,
      hU, ?_⟩,
    fun hP => absurd hP not_computesToProp_sort⟩
  refine ⟨levelRel_struct_iff.2 (StructRel.iff_unfold.2
    ⟨.sort h₂.symm rfl, .sort h₂ (congrArg Nat.succ h₂)⟩), fun _ => ?_⟩
  cases q
  · exact ⟨_, levelRel_run_iff.2 (.univ rfl rfl), levelRel_run_iff.2 (.univ h₂ rfl)⟩
  · exact ⟨_, levelRel_run_iff.2 (.prop rfl rfl), levelRel_run_iff.2 (.prop h₂ rfl)⟩

/-! ## Telescopes

The equality of two closed telescopes, in a sort or in one sort for each entry, is symmetric: two
equal terms of an entry of the second telescope are equal terms of the entry of the first, whose
type is equal, and both entries have the same grades, so that run time uses both or neither. -/

/-- The equality of two closed telescopes in a sort is symmetric.
RFC: `{\vDash}\mathsf{tel}_\kappa.\mathsf{symm}` -/
theorem ValidEqTelescope₀.symm {sig : Signature} {ι : Interpretation} {κ : Universe 0} :
    {ps : List Parameter} → {Θ₁ Θ₂ : Telescope 0 [] ps} → ValidEqTelescope₀ sig ι κ Θ₁ Θ₂ →
      ValidEqTelescope₀ sig ι κ Θ₂ Θ₁
  | [], .nil, .nil, h => h
  | _ :: _, .cons .., .cons .., h => by
    obtain ⟨⟨κ₁, hκ, hA, hp⟩, hΘ⟩ := h
    exact ⟨⟨κ₁, hκ, hA.symm, hp⟩, fun v₁ v₂ hv =>
      ValidEqTelescope₀.symm (hΘ v₂ v₁ (hv.symm.conv hA.symm.sortType))⟩

/-- The equality of two closed telescopes, each entry in its sort, is symmetric.
RFC: `{\vDash}\mathsf{tel}_{\bar\kappa}.\mathsf{symm}` -/
theorem ValidEqTelescopeSorts₀.symm {sig : Signature} {ι : Interpretation} {l : Level 0} :
    {ps : List Parameter} → {Θ₁ Θ₂ : Telescope 0 [] ps} → {κs : List (Universe 0)} →
      ValidEqTelescopeSorts₀ sig ι l Θ₁ Θ₂ κs → ValidEqTelescopeSorts₀ sig ι l Θ₂ Θ₁ κs
  | [], .nil, .nil, [], h => h
  | _ :: _, .cons .., .cons .., _ :: _, h => by
    obtain ⟨hκ, hA, hp, hΘ⟩ := h
    exact ⟨hκ, hA.symm, hp, fun v₁ v₂ hv =>
      ValidEqTelescopeSorts₀.symm (hΘ v₂ v₁ (hv.symm.conv hA.symm.sortType))⟩

end Sic.Core
