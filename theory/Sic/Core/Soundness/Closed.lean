module

public import Sic.Core.Meaning
import Sic.Core.Meaning.Equality.Properties
import Sic.Core.Meaning.Exactness
import Sic.Core.Meaning.Judgments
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

theorem UnivRel.whnf {sig sig' : Signature} {ι : Interpretation} {n : Nat}
    {below : LevelRel.Below n} {v : Term 0 []} {R : TermRel} (h : UnivRel sig ι n below v R) :
    Whnf sig' v := by
  cases h with
  | univ => exact .sort _
  | prop => exact .sort _
  | data _ _ hv => subst hv; exact .inst _ _ _ _ _
  | codata _ _ hv => subst hv; exact .inst _ _ _ _ _

theorem PropRel.whnf {sig sig' : Signature} {ι : Interpretation} {n : Nat}
    {below : LevelRel.Below n} {v : Term 0 []} {b : Prop} (h : PropRel sig ι n below v b) :
    Whnf sig' v := by
  cases h with
  | data _ _ hv => subst hv; exact .inst _ _ _ _ _
  | codata _ _ hv => subst hv; exact .inst _ _ _ _ _
  | equalityUniv | equalityProp => exact .equality _ _ _ _ _

theorem DataType.ctorRel_whnf {sig' : Signature} {j g k : Nat} {Δ : Scope} {D : Name}
    {T : DataType j g k Δ} {S : Constructor j g k Δ → FieldsRel} {v w : Term 0 []}
    (h : T.ctorRel D S v w) : Whnf sig' v ∧ Whnf sig' w := by
  obtain ⟨_, _, _, _, ⟨_, _, _, _, _, rfl⟩, ⟨_, _, _, _, _, rfl⟩, _⟩ := h
  exact ⟨.ctor _ _ _ _ _ _ _, .ctor _ _ _ _ _ _ _⟩

theorem DataType.blockRel_whnf {sig' : Signature} {j g k : Nat} {Δ : Scope}
    {Ts : List (DataType j g k Δ)} {E : IndexRel (Term 0 [])}
    {G : BlockFamily → Constructor j g k Δ → Term 0 [] → FieldsRel} {D : Name} {A v w : Term 0 []}
    (h : DataType.blockRel Ts E G D A v w) : Whnf sig' v ∧ Whnf sig' w :=
  Family.lfp_least (X := fun _ _ a => Whnf sig' a.1 ∧ Whnf sig' a.2) (fun _ _ _ _ _ => .rfl)
    (fun _ _ _ _ ⟨_, _, _, hc⟩ => DataType.ctorRel_whnf hc) h

theorem corecRel_whnf {sig' : Signature} {D : Name} {S : ObsRel} {v w : Term 0 []}
    (h : corecRel D S v w) : Whnf sig' v ∧ Whnf sig' w := by
  obtain ⟨_, _, ⟨_, _, _, _, _, _, _, _, _, rfl, -⟩, ⟨_, _, _, _, _, _, _, _, _, rfl, -⟩, _⟩ := h
  exact ⟨.corec _ _ _ _ _ _ _ _ _, .corec _ _ _ _ _ _ _ _ _⟩

theorem CodataType.blockRel_whnf {sig' : Signature} {j g k : Nat} {Δ : Scope}
    {Ts : List (CodataType j g k Δ)} {E : IndexRel (Term 0 [])}
    {G : BlockFamily → CodataType j g k Δ → Term 0 [] → ObsRel} {D : Name} {A v w : Term 0 []}
    (hA : E D A A) (h : CodataType.blockRel Ts E G D A v w) : Whnf sig' v ∧ Whnf sig' w :=
  have ⟨_, _, hc, hx⟩ := h
  have ⟨_, _, _, hcr⟩ := hc D A hA _ hx
  corecRel_whnf hcr

theorem HasEq.canonical {sig : Signature} {ι : Interpretation} {v w₁ w₂ : Term 0 []} {R : TermRel}
    (sig' : Signature) : HasEq sig ι v R → ¬ IsProp sig ι v → R w₁ w₂ → Whnf sig' w₁ ∧ Whnf sig' w₂
  | .univ _ h, _, hvw => by
    cases levelRel_univ_iff.1 h with
    | univ =>
      obtain ⟨⟨_, h₁, h₂⟩, -⟩ := hvw
      exact ⟨(levelRel_univ_iff.1 h₁).whnf, (levelRel_univ_iff.1 h₂).whnf⟩
    | prop =>
      obtain ⟨_, _, h₁, h₂, -⟩ := hvw
      exact ⟨(levelRel_prop_iff.1 h₁).whnf, (levelRel_prop_iff.1 h₂).whnf⟩
    | data => exact DataType.blockRel_whnf hvw
    | codata _ _ _ _ _ _ _ hv₀ => exact CodataType.blockRel_whnf hv₀ hvw
  | .prop k b h _, hn, _ => absurd ⟨k, b, h⟩ hn

/-- A closed term that is no head normal form of the empty signature. -/
def Term.unknown : Term 0 [] := .const "" [] [] []

theorem Term.unknown_not_whnf : ¬ Whnf [] Term.unknown := by
  have : ∀ {t : Term 0 []}, Whnf [] t → t ≠ Term.unknown := by
    intro t h ht
    cases h with
    | sort => cases ht
    | inst => cases ht
    | ctor => cases ht
    | corec => cases ht
    | equality => cases ht
    | ne hn =>
      cases hn with
      | var => cases ht
      | const hc => nomatch hc
      | recursor => cases ht
      | obs => cases ht
  exact fun h => this h rfl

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
    (Term.unknown_not_whnf (hB.canonical [] hn (hA.prop_any hd hp htu (u' := Term.unknown))).1).elim

theorem HasEq.isProp_iff {sig : Signature} {ι : Interpretation} {v w t u : Term 0 []}
    {R : TermRel} (hd : sig.Distinct) (hA : HasEq sig ι v R) (hB : HasEq sig ι w R) (htu : R t u) :
    IsProp sig ι v ↔ IsProp sig ι w :=
  ⟨fun hp => hA.isProp_of_prop hd hB hp htu, fun hp => hB.isProp_of_prop hd hA hp htu⟩

/-! ## Partial Equivalence Relations

The closed judgments of equality are symmetric and transitive, as the rules `(sym)` and `(trans)`
say, so that they relate each of their sides to itself. -/

theorem EqTypeClause.symm {sig : Signature} {ι : Interpretation} {A B : Term 0 []} :
    EqTypeClause sig ι A B → EqTypeClause sig ι B A
  | ⟨A₀, B₀, R, hA, hB, hA₀, hB₀, hr⟩ =>
    ⟨B₀, A₀, R, hB, hA, hB₀, hA₀, fun P Q => (hr P Q).symm⟩

/-- ADE: [`symEq`][ADE], in `Definition/LogicalRelation/Properties/Symmetry.agda`. -/
theorem ValidEqType₀.symm {sig : Signature} {ι : Interpretation} {A B : Term 0 []}
    (h : ValidEqType₀ sig ι A B) : ValidEqType₀ sig ι B A :=
  ⟨h.1, h.2.symm⟩

theorem EqTypeClause.trans {sig : Signature} {ι : Interpretation} {A B C : Term 0 []}
    (hd : sig.Distinct) :
    EqTypeClause sig ι A B → EqTypeClause sig ι B C → EqTypeClause sig ι A C
  | ⟨A₀, B₀, R, hA, hB, hA₀, hB₀, hr⟩, ⟨B₁, C₀, R', hB', hC, hB₁, hC₀, hr'⟩ => by
    cases Computesι.det hd hB hB'
    have hRR' : R = R' := Math.Rel₂.ext_of_iff (hB₀.unique hd hB₁)
    subst hRR'
    exact ⟨A₀, C₀, R, hA, hC, hA₀, hC₀, fun P Q => (hr P Q).trans (hr' P Q)⟩

/-- ADE: [`transEq`][ADE], in `Definition/LogicalRelation/Properties/Transitivity.agda`. -/
theorem ValidEqType₀.trans {sig : Signature} {ι : Interpretation} {A B C : Term 0 []}
    (h : ValidEqType₀ sig ι A B) (h' : ValidEqType₀ sig ι B C) : ValidEqType₀ sig ι A C :=
  ⟨h.1, h.2.trans h.1 h'.2⟩

/-- The first of two equal closed types computes to a type of a sort. -/
theorem ValidEqType₀.isType {sig : Signature} {ι : Interpretation} {A B : Term 0 []}
    (h : ValidEqType₀ sig ι A B) : IsType₀ sig ι A :=
  ⟨h.1, h.2.computesToTypeOfSort⟩

theorem ValidEqType₀.left {sig : Signature} {ι : Interpretation} {A B : Term 0 []}
    (h : ValidEqType₀ sig ι A B) : ValidType₀ sig ι A :=
  h.trans h.symm

theorem ValidEqType₀.right {sig : Signature} {ι : Interpretation} {A B : Term 0 []}
    (h : ValidEqType₀ sig ι A B) : ValidType₀ sig ι B :=
  h.symm.trans h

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
  obtain ⟨A₀, B₀, R, hA, hB, hA₀, hB₀, -⟩ := hAB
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

theorem Signature.HasCodataType.interpret {sig : Signature} {ι : Interpretation} {D : Name}
    {decl : TypeDeclaration} {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) : (sig.interpret ι).HasCodataType D decl T :=
  ⟨List.mem_map_of_mem (f := Entry.interpret ι) h.1, h.2⟩

theorem Signature.HasDataType.interpret {sig : Signature} {ι : Interpretation} {D : Name}
    {decl : TypeDeclaration} {T : DataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasDataType D decl T) : (sig.interpret ι).HasDataType D decl T :=
  ⟨List.mem_map_of_mem (f := Entry.interpret ι) h.1, h.2⟩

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
  | .transp hκ => .transp hκ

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

theorem EqTypeClause.red_iff {sig : Signature} {ι : Interpretation} {A A' B : Term 0 []}
    (hd : sig.Distinct) (h : Red (sig.interpret ι) A A') :
    EqTypeClause sig ι A B ↔ EqTypeClause sig ι A' B := by
  simp only [EqTypeClause, Computesι.red_iff hd h]

/-- ADE: [`redSubst*`][ADE], in `Definition/LogicalRelation/Properties/Reduction.agda`. -/
theorem ValidEqType₀.red_iff {sig : Signature} {ι : Interpretation} {A A' B : Term 0 []}
    (hd : sig.Distinct) (h : Red (sig.interpret ι) A A') :
    ValidEqType₀ sig ι A B ↔ ValidEqType₀ sig ι A' B := by
  simp only [ValidEqType₀, EqTypeClause.red_iff hd h]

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
      obtain ⟨⟨R', h₁, h₂⟩, hr⟩ := hvw
      exact ⟨hd, v, w, R', hv, hw, .univ _ h₁, .univ _ h₂, fun P =>
        have ⟨_, h₁, h₂⟩ := hr P
        HasRun.iff_of_common hd (.univ _ h₁) (.univ _ h₂)⟩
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
      obtain ⟨b₁, b₂, h₁, h₂, hb⟩ := hvw
      exact ⟨hd, v, w, fun _ _ => b₁, hv, hw, .prop _ b₁ h₁ fun _ _ => .rfl,
        .prop _ b₂ h₂ fun _ _ => hb, fun _ Q =>
          (HasRun.prop_iff hd h₁ Q).trans (HasRun.prop_iff hd h₂ Q).symm⟩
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
    (κ : Universe 0) : ValidType₀ sig ι (.sort κ) := by
  have hU : ∃ R, HasEq sig ι (.sort κ) R := by
    obtain ⟨q, l⟩ := κ
    cases q
    · exact ⟨_, .univ (l.closedValue + 1) (levelRel_univ_iff.2 (.univ rfl rfl))⟩
    · exact ⟨_, .univ (l.closedValue + 1) (levelRel_univ_iff.2 (.prop rfl rfl))⟩
  obtain ⟨R, hU⟩ := hU
  exact ⟨hd, _, _, R, (Whnf.sort _).computes, (Whnf.sort _).computes, hU, hU, fun _ _ => .rfl⟩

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
  cases q
  · exact ⟨⟨_, levelRel_univ_iff.2 (.univ rfl rfl), levelRel_univ_iff.2 (.univ h₂ rfl)⟩,
      fun _ => ⟨_, levelRel_run_iff.2 (.univ rfl rfl), levelRel_run_iff.2 (.univ h₂ rfl)⟩⟩
  · exact ⟨⟨_, levelRel_univ_iff.2 (.prop rfl rfl), levelRel_univ_iff.2 (.prop h₂ rfl)⟩,
      fun _ => ⟨_, levelRel_run_iff.2 (.prop rfl rfl), levelRel_run_iff.2 (.prop h₂ rfl)⟩⟩

end Sic.Core
