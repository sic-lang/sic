module

public import Sic.Core.Soundness.Casts.Observations
import Sic.Core.Meaning.Equality.Nesting
import Sic.Core.Meaning.Levels.Results
public import Sic.Core.Meaning.StructuralEquality.Terms
import Sic.Core.Meaning.StructuralEquality.Unfolding
import Sic.Core.Meaning.StructuralEqualityLaws
import Sic.Core.Soundness.Closed
import Sic.Core.Soundness.Corecursors
import Sic.Core.Soundness.Substitution
import Sic.Core.Substitution.Nesting
import Sic.Core.Syntax.Signature

/-!
# Casts between Instances of a Declared Type

This module proves that a cast between two structurally equal instances of a declared type keeps the
equality of the canonical terms that the graph gives the one of them, when it does so for the fields
of the constructors or for the results of the destructors.
The equality of the terms of a data type is a least fixed point, so that the proof is an induction
on the pairs of an instance and of a term cast to it or from it; that of a codata type is a greatest
one, and the proof a coinduction on the same pairs.
A cast of a constructor computes to the constructor applied to the casts of its fields, by
`(transp_c⟶)`, and an observation of a cast to the cast of the observation of its term, by
`(transp_d⟶)`.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading
open Sic.Math (IsPer)

variable {sig : Signature} {ι : Interpretation} {n : Nat}

/-! ## Computation of the Casts of the Canonical Terms -/

theorem RedStar.castTerm {κ : Universe 0} (hκ : κ.quality = .type) {decl : TypeDeclaration}
    {D : Name} {T : DataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
    {ls₁ ls₂ : List (Level 0)} {ps : List Grade} {as₁ as₂ : InstanceArgs 0 [] decl.scope}
    (hT : sig.HasDataType D decl T)
    (hh : Term.SameHead sig κ (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂)) {e u u' : Term 0 []}
    (h : RedStar sig u u') :
    RedStar sig (.cast κ (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂) e u)
      (.cast κ (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂) e u') := by
  induction h with
  | refl => exact .refl _
  | step h _ ih => exact .step (.castTerm (.refl _) hκ hT rfl rfl hh h) ih

/-- A cast of a term that computes to a constructor computes to this constructor applied to the
casts of its fields. -/
theorem CastTo.ctor {κ : Universe 0} (hκ : κ.quality = .type)
    {decl : TypeDeclaration} {D : Name}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope}
    {c : Constructor decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
    {ls₁ ls₂ : List (Level 0)} {ps : List Grade} {as₁ as₂ : InstanceArgs 0 [] decl.scope}
    (hT : sig.HasDataType D decl T) (hc : c ∈ T.constructors) (hI₁ : decl.AsMany qs ls₁ ps)
    (hI₂ : decl.AsMany qs ls₂ ps)
    (hh : Term.SameHead sig κ (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂)) {t t' v : Term 0 []}
    {ts : Args 0 [] (c.params hI₁.inst)}
    (h : CastTo sig ι κ (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂) t t')
    (ht : Computesι sig ι t v) (hv : v.IsCtor D c.name ts.terms) :
    ∃ (pf : Terms 0 [] → Term 0 []) (v' : Term 0 []), Computesι sig ι t' v' ∧
      v'.IsCtor D c.name (ts.cast pf (c.fieldsAt hI₁.inst hI₁.levelSubst as₁)
        (c.fieldsAt hI₁.inst hI₂.levelSubst as₂) (c.sortsAt hI₁.inst hI₁.levelSubst)).terms := by
  obtain ⟨e, t₀, h₀, h⟩ := h
  obtain ⟨_, _, _, _, _, rfl⟩ := hv
  have hh := Term.SameHead.interpret_iff (ι := ι) |>.2 hh
  have ht₀ := (h₀ _).2 ht
  refine ⟨_, _, (h _).2 ⟨(RedStar.castTerm hκ hT.interpret hh ht₀.1).trans
    (.step (.castCtor (.refl _) hκ hT.interpret hc rfl hI₁ hI₂ rfl rfl hh ts) (.refl _)),
    Whnf.ctor ..⟩, _, _, _, _, _, rfl⟩

/-- The observations of a cast between two instances of a codata type give, at each destructor whose
result is not a proposition, the cast of the observations of its term at the arguments cast back. -/
theorem CastsBack.of_cast (hd : sig.Distinct) {κ : Universe 0} (hκ : κ.quality = .type)
    {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
    {ls₁ ls₂ : List (Level 0)} {ps : List Grade} {as₁ as₂ : InstanceArgs 0 [] decl.scope}
    (hT : sig.HasCodataType D decl T) (hI₁ : decl.AsMany qs ls₁ ps) (hI₂ : decl.AsMany qs ls₂ ps)
    (hh : Term.SameHead sig κ (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂)) (e : Term 0 [])
    {t v : Term 0 []} {o : Observations} (ht : Computesι sig ι t v)
    (hv : v.CanonicalObservations sig D o) :
    CastsBack sig ι (t.observation D qs ls₁ ps as₁) o
      ((Term.cast κ (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂) e t).observation D qs ls₂ ps
        as₂) hI₁.levelSubst hI₂.levelSubst (T.body hI₁.inst) as₁.toSubst as₂.toSubst := by
  intro d p q ς ps' Ξ Θ B ψ hpos hq ts
  have hB := hpos.resultSort (hd.destructors_nodup hT)
  have hu : ∀ ts : Args 0 [] ps', ComputeAlike sig ι
      ((t.observation D qs ls₁ ps as₁ d ps').subst ts.toSubst) ((o d ps').subst ts.toSubst) := by
    intro ts w
    rw [Term.observation_subst_args, Computesι.redStar_iff hd
      (RedStar.obs hT.interpret ⟨hI₁.sorts, hI₁.grades⟩ hB hq ht.1)]
    exact hv.computes_obs_iff hd
  refine ⟨(hu ts).symm, fun us => .proj (.argument d us.length) (.inst D qs ls₁ ps as₁)
    (.inst D qs ls₂ ps as₂) e (.cons t us), ?_⟩
  have hstep := Red.castObs (D' := D) (qs' := qs) (ls' := ls₂) (ps' := ps) (as' := as₂) (e := e)
    (.refl κ) hκ hT.interpret hI₁ hI₂ rfl rfl
    (Term.SameHead.interpret_iff (ι := ι) |>.2 hh) hpos hB hq ts _ (u := t) _ rfl rfl
  refine ⟨.proj (.result d) (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂) e (.cons t ts.terms), _,
    hu _, ?_⟩
  rw [Term.observation_subst_args]
  refine (ComputeAlike.of_redStar hd (.step hstep (.refl _))).trans ?_
  rw [Term.instantiate_eq_subst, Term.instantiate_eq_subst, Term.subst_append, Term.subst_append,
    Term.observation_subst_args]
  exact .refl _

/-! ## Relations at the Positions -/

/-- The relation `x` at a position gives, at each type `A` that satisfies `g`, a term cast to
another such type or from it the terms that `y` gives it, where `x` is contained in the equalities
of the graph and `y` holds of the terms that compute at each proposition. -/
def NestLeaf.CastLe (sig : Signature) (ι : Interpretation) (n : Nat) (x y : NestLeaf)
    (g : Term 0 [] → Prop) : Prop :=
  (∀ κ A B t t' u, StructTypeAt sig ι n κ A B → g A → g B →
    (κ.quality = .type → CastBetween sig ι κ A B t t') → x A t u → y A t' u) ∧
    x.WithinGraph sig ι n ∧ y.HoldsOfProps sig ι

section Block

variable {decl : TypeDeclaration} {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
  {E₁ E₂ : IndexRel (Term 0 [])} {σs : List (Nest (Term 0 [] → Prop))}

/-- What two instances `b` and `B` of the types of a block and two terms `v` and `v'` satisfy when
`v'` is a cast of `v`, one way or the other between `b` and `B`. -/
def CastAt (sig : Signature) (ι : Interpretation) (n : Nat) (σs : List (Nest (Term 0 [] → Prop)))
    (b : Term 0 []) (v v' : Term 0 []) : Prop :=
  ∃ (κ : Universe 0) (B : Term 0 []), κ.quality = .type ∧ κ.level.closedValue ≤ n ∧
    (levelRel sig ι κ.level.closedValue).struct b B ∧ Held sig (.inst σs) b ∧
    Held sig (.inst σs) B ∧ CastBetween sig ι κ b B v v'

/-- Two families of a block of types, the first of which is contained in the graph on its support
and gives a cast of a term that it holds to the second one, are so as relations at the positions. -/
theorem BlockFamily.leaf_castLe (hd : sig.Distinct) (hdecl : .typeDeclaration decl ∈ sig)
    {D : Name} (hD : D ∈ decl.names) (hI : decl.AsMany qs ls ps) (hκ : hI.sort.quality = .type)
    (hE₁ : decl.IndexData qs ls ps E₁) (hE₂ : decl.IndexData qs ls ps E₂) {X Y : BlockFamily}
    (hX : ∀ b a, X D b a → E₁ D b b) (hY : Y.Respects E₂)
    (hG : ∀ b, E₁ D b b → InGraph sig ι n b → ∀ t u,
      TermRel.computed sig ι (fun v w => X D b (v, w)) t u → GraphEq sig ι n b t u)
    (hval : ∀ b v w t', E₁ D b b → X D b (v, w) → CastAt sig ι n σs b v t' →
      ∃ v', Computesι sig ι t' v')
    (hXY : ∀ b v v' w, E₁ D b b → E₂ D b b → X D b (v, w) → CastAt sig ι n σs b v v' →
      Whnf (sig.interpret ι) v' → Y D b (v', w)) :
    NestLeaf.CastLe sig ι n (X.leaf sig ι D)
      (BlockFamily.leaf sig ι (fun D b a => E₂ D b b → Y D b a) D) (Held sig (.inst σs)) := by
  refine ⟨fun κ A B t t' u hs hgA hgB hc h A' hA' => ?_, fun A hA t u h => ?_,
    fun A k hA t u v w ht hu B hB => ?_⟩
  · obtain ⟨v, w, ht, hu, hx⟩ := h A (.refl _)
    have hA := hX _ _ hx
    have hcA : Canonical (sig.interpret ι) A := by
      obtain ⟨_, _, _, _, _, _, rfl⟩ := hgA.exists_inst
      exact .inst ..
    have hcB : Canonical (sig.interpret ι) B := by
      obtain ⟨_, _, _, _, _, _, rfl⟩ := hgB.exists_inst
      exact .inst ..
    obtain ⟨A₀, B₀, hA₀, hB₀, hs⟩ := hs
    cases Computesι.det hd hA₀ (Whnf.canonical hcA).computes
    cases Computesι.det hd hB₀ (Whnf.canonical hcB).computes
    obtain ⟨k, hk⟩ := hE₁.isTypeOfSort hdecl hD hI hκ hA
    have hκ' := (hs.hasStruct.1.unique hd hk).1
    obtain ⟨hl, hs⟩ := hs.struct hκ'
    have hc : CastAt sig ι n σs A v t' := ⟨κ, B, hκ', hl, hs, hgA, hgB,
      (hc hκ').congr (.of_computes hd ht) (.refl _)⟩
    obtain ⟨v', ht'⟩ := hval A v w t' hA hx hc
    refine ⟨v', w, ht', hu, fun hE => ?_⟩
    have hE := (hE₂.isPer D).symm (hE₂.levelEquiv D A' A' A hE hA'.symm)
    have ⟨κ, B, h₁, h₂, h₃, h₄, h₅, hc⟩ := hc
    exact (hY D _ _ hE _).1 (hXY A v v' w hA ((hE₂.isPer D).left hE) hx
      ⟨κ, B, h₁, h₂, h₃, h₄, h₅, hc.congr (.refl _) (.of_computes hd ht')⟩ ht'.2)
  · obtain ⟨v, w, ht, hu, hx⟩ := h A (.refl _)
    exact hG A (hX _ _ hx) hA t u ⟨v, w, ht, hu, hx⟩
  · refine ⟨v, w, ht, hu, fun hE => ?_⟩
    obtain ⟨k', hk⟩ := hE₂.isTypeOfSort hdecl hD hI hκ hE
    exact nomatch (hk.unique hd (hA.levelEquiv hB)).1

end Block

/-! ## Casts of the Values of an Instance -/

section Values

variable {decl : TypeDeclaration} {D : Name} {qs : List Quality} {ls : List (Level 0)}
  {ps : List Grade} {as : InstanceArgs 0 [] decl.scope} {w : Term 0 []}

/-- An instance of a data type structurally equal to another one is an instance of it whose fields
the unfolding relates at the sorts that the first instance records. -/
theorem levelRel_struct_data (hd : sig.Distinct) {m : Nat}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope}
    (h : (levelRel sig ι m).struct (.inst D qs ls ps as) w) (hT : sig.HasDataType D decl T)
    (hI : decl.AsMany qs ls ps) :
    ∃ (ls' : List (Level 0)) (hI' : decl.AsMany qs ls' ps) (as' : InstanceArgs 0 [] decl.scope),
      w = .inst D qs ls' ps as' ∧ ∀ c ∈ T.constructors,
        StructTelAt sig ι m (c.sortsAt hI.inst hI.levelSubst)
          (c.fieldsAt hI.inst hI.levelSubst as) (c.fieldsAt hI.inst hI'.levelSubst as') := by
  generalize hv : Term.inst D qs ls ps as = v at h
  cases (levelRel_struct_iff.1 h).unfold with
  | sort => cases hv
  | codata hT' => exact (hd.inst_data_codata hT hT' hv).elim
  | data hT' _ hI₂ _ _ _ hΘ =>
    obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.dataInst_unique hT hT' hv
    exact ⟨_, hI₂, _, rfl, fun c hc => (hΘ c hc).mono fun h => levelRel_struct_iff.2 h⟩

variable {σs : List (Nest (Term 0 [] → Prop))} {v t' : Term 0 []}

theorem levelRel_struct_symm {m : Nat} {v w : Term 0 []} (h : (levelRel sig ι m).struct v w) :
    (levelRel sig ι m).struct w v :=
  levelRel_struct_iff.2 (levelRel_struct_iff.1 h).symm

/-- A cast of a constructor, to an instance of its data type or from it, computes to the constructor
applied to the casts of its fields. -/
theorem CastAt.ctor (hd : sig.Distinct) (hP : ∀ m, m < n → (levelRel sig ι m).IsPer)
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} (hT : sig.HasDataType D decl T)
    {c : Constructor decl.sorts decl.grades decl.levels decl.scope} (hc : c ∈ T.constructors)
    (hI : decl.AsMany qs ls ps) (h : CastAt sig ι n σs (.inst D qs ls ps as) v t')
    {ts : Args 0 [] (c.params hI.inst)} (hv : v.IsCtor D c.name ts.terms) :
    ∃ (ls' : List (Level 0)) (hI' : decl.AsMany qs ls' ps) (as' : InstanceArgs 0 [] decl.scope)
      (κs : List (Universe 0)), Held sig (.inst σs) (.inst D qs ls ps as) ∧
      Held sig (.inst σs) (.inst D qs ls' ps as') ∧
      StructTelAt sig ι n κs (c.fieldsAt hI.inst hI.levelSubst as)
        (c.fieldsAt hI.inst hI'.levelSubst as') ∧
      ∃ (pf : Terms 0 [] → Term 0 []) (v' : Term 0 []), Computesι sig ι t' v' ∧
        (v'.IsCtor D c.name (ts.cast pf (c.fieldsAt hI.inst hI.levelSubst as)
            (c.fieldsAt hI.inst hI'.levelSubst as') κs).terms ∨
          v'.IsCtor D c.name (ts.cast pf (c.fieldsAt hI.inst hI'.levelSubst as')
            (c.fieldsAt hI.inst hI.levelSubst as) κs).terms) := by
  obtain ⟨⟨s, l⟩, B, hκ, hl, hs, hg, hg', h⟩ := h
  cases hκ
  have hvc : Computesι sig ι v v := by
    obtain ⟨_, _, _, _, _, rfl⟩ := hv
    exact (Whnf.ctor ..).computes
  obtain ⟨ls', hI', as', rfl, hΘ⟩ := levelRel_struct_data hd hs hT hI
  rcases h with h | h
  · have ⟨pf, v', hv', hc'⟩ := h.ctor rfl hT hc hI hI' (levelRel_struct_head hd rfl hs) hvc hv
    exact ⟨ls', hI', as', _, hg, hg', (hΘ c hc).levelLe hl, pf, v', hv', .inl hc'⟩
  · have hs' := levelRel_struct_symm hs
    obtain ⟨_, _, _, e, hΘ'⟩ := levelRel_struct_data hd hs' hT hI'
    cases e
    have ⟨pf, v', hv', hc'⟩ := h.ctor rfl hT hc hI' hI (levelRel_struct_head hd rfl hs') hvc hv
    exact ⟨ls', hI', as', _, hg, hg', StructTelAt.symm hd hP ((hΘ' c hc).levelLe hl), pf, v', hv',
      .inr hc'⟩

/-- A cast of a canonical term of an instance of a codata type, to another instance or from it,
computes to a canonical term, whose observations are the casts of those of the term. -/
theorem CastAt.observations (hd : sig.Distinct) (hP : ∀ m, m < n → (levelRel sig ι m).IsPer)
    (hp : sig.Positions) {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (hT : sig.HasCodataType D decl T) (hI : decl.AsMany qs ls ps) (hadm : decl.constraint hI.inst)
    (h : CastAt sig ι n σs (.inst D qs ls ps as) v t') {o : Observations}
    (hv : v.CanonicalObservations sig D o) :
    ∃ (v' : Term 0 []) (o' : Observations), Computesι sig ι t' v' ∧
      v'.CanonicalObservations sig D o' ∧ ∀ o₂, ∃ (ds' : Destructors 0 decl.scope T.destructors)
        (θ' : Subst 0 [] decl.scope), CastDestructors sig ι n o o' o₂
          ((T.body hI.inst).nestInAt (Held.mark sig decl.names σs) (Nesting.ofArgs σs))
          ((T.body hI.inst).substLevels hI.levelSubst) ds' as.toSubst @θ' := by
  obtain ⟨⟨s, l⟩, B, hκ, hl, hs, hg, hg', h⟩ := h
  cases hκ
  have hvc : Computesι sig ι v v := hv.computes
  obtain ⟨ls', hI', as', rfl, hds⟩ := StructUpTo.codata hd ⟨_, hl, hs⟩ hT hI
  have hD := hg.destructors hd hp hadm hI.levelSubst hT
  have hD' := hg'.destructors hd hp hadm hI'.levelSubst hT
  rcases h with ⟨e, t₀, h₀, h⟩ | ⟨e, t₀, h₀, h⟩
  · have hh := levelRel_struct_head hd rfl hs
    have hc : Term.CanonicalObservations sig D _ _ := .cast e t₀ (.refl _) rfl hT hh
    exact ⟨_, _, (h _).2 hc.computes, hc, fun o₂ => ⟨_, _, .of_first hd hP _ _ _ hds hD hD'
      (CastsBack.of_cast hd rfl hT hI hI' hh e ((h₀ _).2 hvc) hv)⟩⟩
  · have hs := levelRel_struct_symm hs
    have hh := levelRel_struct_head hd rfl hs
    have hc : Term.CanonicalObservations sig D _ _ := .cast e t₀ (.refl _) rfl hT hh
    obtain ⟨_, _, _, e', hds⟩ := StructUpTo.codata hd ⟨_, hl, hs⟩ hT hI'
    cases e'
    exact ⟨_, _, (h _).2 hc.computes, hc, fun o₂ => ⟨_, _, .of_second hd hP _ _ _ hds hD' hD
      (CastsBack.of_cast hd rfl hT hI' hI hh e ((h₀ _).2 hvc) hv)⟩⟩

end Values

/-! ## Blocks of Types -/

section Blocks

variable {decl : TypeDeclaration} {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
  {E₁ E₂ : IndexRel (Term 0 [])} {σs : List (Nest (Term 0 [] → Prop))}

/-- The equality of the terms of a data type of a block at an instance relates a cast of a term, to
this instance or from it, to the terms equal to it, when the relations of the fields do so at
relations of the recursive fields that do so. -/
theorem DataType.blockRel_cast (hd : sig.Distinct) (hP : ∀ m, m < n → (levelRel sig ι m).IsPer)
    (hdecl : .typeDeclaration decl ∈ sig) (hI : decl.AsMany qs ls ps)
    (hκ : hI.sort.quality = .type) (hE₁ : decl.IndexData qs ls ps E₁)
    (hE₂ : decl.IndexData qs ls ps E₂)
    {S₁ S₂ : BlockFamily → Constructor decl.sorts decl.grades decl.levels decl.scope → Term 0 [] →
      FieldsRel}
    (hr₁ : DataType.BlockRestricts decl.dataTypes E₁ S₁)
    (hr₂ : DataType.BlockRestricts decl.dataTypes E₂ S₂)
    (hm₁ : Family.Mono E₁ (DataType.blockStep decl.dataTypes S₁))
    (hm₂ : Family.Mono E₂ (DataType.blockStep decl.dataTypes S₂))
    (hb₁ : DataType.BlockBisim decl.dataTypes E₁ S₁)
    (hG : ∀ D b, E₁ D b b → InGraph sig ι n b → ∀ t u,
      (DataType.blockRel decl.dataTypes E₁ S₁ D b).computed sig ι t u → GraphEq sig ι n b t u)
    (hargs : ∀ X : BlockFamily, X.Respects E₁ → ∀ T ∈ decl.dataTypes, ∀ c ∈ T.constructors,
      ∀ (l : List (Level 0)) (h : decl.AsMany qs l ps) (a : InstanceArgs 0 [] decl.scope),
      E₁ T.name (.inst T.name qs l ps a) (.inst T.name qs l ps a) →
      ∀ ts us, S₁ X c (.inst T.name qs l ps a) ts us →
        ∃ ts' : Args 0 [] (c.params h.inst), ts'.terms = ts)
    (step : ∀ X Y : BlockFamily, X.Respects E₁ → Y.Respects E₂ →
      (∀ D ∈ decl.names, NestLeaf.CastLe sig ι n (X.leaf sig ι D) (Y.leaf sig ι D)
        (Held sig (.inst σs))) →
      ∀ T ∈ decl.dataTypes, ∀ c ∈ T.constructors, ∀ (l l' : List (Level 0))
        (h : decl.AsMany qs l ps) (h' : decl.AsMany qs l' ps)
        (a a' : InstanceArgs 0 [] decl.scope),
      E₁ T.name (.inst T.name qs l ps a) (.inst T.name qs l ps a) →
      E₂ T.name (.inst T.name qs l ps a) (.inst T.name qs l ps a) →
      Held sig (.inst σs) (.inst T.name qs l ps a) →
      Held sig (.inst σs) (.inst T.name qs l' ps a') → ∀ κs : List (Universe 0),
      StructTelAt sig ι n κs (c.fieldsAt h.inst h.levelSubst a)
        (c.fieldsAt h.inst h'.levelSubst a') →
      ∀ (pf : Terms 0 [] → Term 0 []) (ts : Args 0 [] (c.params h.inst)) (us : Terms 0 []),
      S₁ X c (.inst T.name qs l ps a) ts.terms us →
        S₂ Y c (.inst T.name qs l ps a) (ts.cast pf (c.fieldsAt h.inst h.levelSubst a)
          (c.fieldsAt h.inst h'.levelSubst a') κs).terms us ∧
        S₂ Y c (.inst T.name qs l ps a) (ts.cast pf (c.fieldsAt h.inst h'.levelSubst a')
          (c.fieldsAt h.inst h.levelSubst a) κs).terms us)
    {D : Name} {A : Term 0 []} (hA₁ : E₁ D A A) (hA₂ : E₂ D A A) {t t' u : Term 0 []}
    (hc : CastAt sig ι n σs A t t') :
    (DataType.blockRel decl.dataTypes E₁ S₁ D A).computed sig ι t u →
      (DataType.blockRel decl.dataTypes E₂ S₂ D A).computed sig ι t' u := by
  have hval : ∀ D b v w t', E₁ D b b → DataType.blockRel decl.dataTypes E₁ S₁ D b v w →
      CastAt sig ι n σs b v t' → ∃ v', Computesι sig ι t' v' := fun D b v w t' hb h hc => by
    obtain ⟨T, hT, rfl, c, hct, ts, us, h₁, h₂, ho⟩ := DataType.blockRel_inv hE₁.isPer hm₁ hb₁ hb h
    obtain ⟨l, hl, a, rfl⟩ := hE₁.inst hI hb
    obtain ⟨ts, rfl⟩ := hargs _ Family.lfp_respects T hT c hct l hl a hb _ _ ho
    obtain ⟨_, _, _, _, _, _, _, _, v', hv', _⟩ := hc.ctor hd hP ⟨hdecl, hT, rfl⟩ hct hl h₁
    exact ⟨v', hv'⟩
  rintro ⟨v, w, ht, hu, h⟩
  have hcv : ∀ {t''}, ComputeAlike sig ι t' t'' → CastAt sig ι n σs A v t'' := fun ht' =>
    have ⟨κ, B, h₁, h₂, h₃, h₄, h₅, hc⟩ := hc
    ⟨κ, B, h₁, h₂, h₃, h₄, h₅, hc.congr (.of_computes hd ht) ht'⟩
  obtain ⟨v', ht'⟩ := hval D A v w t' hA₁ h (hcv (.refl _))
  refine ⟨v', w, ht', hu, ?_⟩
  refine Family.lfp_rel_within (fun _ b c a a' => b = c ∧ CastAt sig ι n σs b a.1 a'.1 ∧
    Whnf (sig.interpret ι) a'.1 ∧ a.2 = a'.2) hE₁.isPer hm₁ hb₁.step hm₂
    (fun X Y hX hY hle hXY D b c hb hc a a' h₀ hρ => ?_) hA₂ h
    ⟨rfl, hcv (.of_computes hd ht'), ht'.2, rfl⟩
  obtain ⟨rfl, hcast, hwh, hw⟩ := hρ
  obtain ⟨T, hT, rfl, c, hct, ts, us, h₁, h₂, ho⟩ := h₀
  obtain ⟨l, hl, a, rfl⟩ := hE₁.inst hI hb
  obtain ⟨ts, rfl⟩ := hargs _ hX T hT c hct l hl a hb _ _ ho
  obtain ⟨l', hl', a', κs, hg, hg', hΘ, pf, v'', hv'', hctor⟩ :=
    hcast.ctor hd hP ⟨hdecl, hT, rfl⟩ hct hl h₁
  cases Computesι.det hd hv'' hwh.computes
  have hconv : ∀ ts us, S₂ (fun D b a => E₂ D b b → Y D b a) c (.inst T.name qs l ps a) ts us →
      S₂ Y c (.inst T.name qs l ps a) ts us := fun ts us h => by
    rw [hr₂ Y hY T hT c hct _ hc, ← Family.restrict_imp, ← hr₂ _ (hY.imp hE₂.isPer) T hT c hct _ hc]
    exact h
  have hle' : ∀ D ∈ decl.names, NestLeaf.CastLe sig ι n (BlockFamily.leaf sig ι (X.restrict E₁) D)
      (BlockFamily.leaf sig ι (fun D b a => E₂ D b b → Y D b a) D) (Held sig (.inst σs)) :=
    fun D hD => BlockFamily.leaf_castLe hd hdecl hD hI hκ hE₁ hE₂ (fun _ _ h => h.1) hY
      (fun b hb hb' t u ⟨v, w, ht, hu, hx⟩ => hG D b hb hb' t u ⟨v, w, ht, hu, hle _ _ _ hx.2⟩)
      (fun b v w t' hb h hc => hval D b v w t' hb (hle _ _ _ h.2) hc)
      fun b v v' w hb hc h hcast hw => hXY D b b (v, w) (v', w) hb hc h.2 ⟨rfl, hcast, hw, rfl⟩
  have hs := step _ _ (hX.restrict hE₁.isPer) (hY.imp hE₂.isPer) hle' T hT c hct l l' hl hl' a a'
    hb hc hg hg' κs hΘ pf ts us ((hr₁ X hX T hT c hct _ hb _ _).1 ho)
  rcases hctor with h | h
  · exact ⟨T, hT, rfl, c, hct, _, us, h, hw ▸ h₂, hconv _ _ hs.1⟩
  · exact ⟨T, hT, rfl, c, hct, _, us, h, hw ▸ h₂, hconv _ _ hs.2⟩

/-- `DataType.blockRel_cast` for the codata types, whose recursive destructors take the place of the
recursive fields. -/
theorem CodataType.blockRel_cast (hd : sig.Distinct) (hP : ∀ m, m < n → (levelRel sig ι m).IsPer)
    (hp : sig.Positions) (hdecl : .typeDeclaration decl ∈ sig) (hI : decl.AsMany qs ls ps)
    (hadm : decl.constraint hI.inst) (hκ : hI.sort.quality = .type)
    (hE₁ : decl.IndexData qs ls ps E₁) (hE₂ : decl.IndexData qs ls ps E₂)
    {S₁ S₂ : BlockFamily → CodataType decl.sorts decl.grades decl.levels decl.scope → Term 0 [] →
      ObsRel}
    (hr₁ : CodataType.BlockRestricts decl.codataTypes E₁ S₁)
    (hr₂ : CodataType.BlockRestricts decl.codataTypes E₂ S₂)
    (hm₁ : Family.Mono E₁ (CodataType.blockStep sig decl.codataTypes S₁))
    (hb₂ : CodataType.BlockBisim decl.codataTypes E₂ S₂)
    (hG : ∀ D b, E₁ D b b → InGraph sig ι n b → ∀ t u,
      (CodataType.blockRel sig decl.codataTypes E₁ S₁ D b).computed sig ι t u →
        GraphEq sig ι n b t u)
    (step : ∀ X Y : BlockFamily, X.Respects E₁ → Y.Respects E₂ →
      (∀ D ∈ decl.names, NestLeaf.CastLe sig ι n (X.leaf sig ι D) (Y.leaf sig ι D)
        (Held sig (.inst σs))) →
      ∀ T ∈ decl.codataTypes, ∀ (l : List (Level 0)) (h : decl.AsMany qs l ps)
        (a : InstanceArgs 0 [] decl.scope),
      E₁ T.name (.inst T.name qs l ps a) (.inst T.name qs l ps a) →
      E₂ T.name (.inst T.name qs l ps a) (.inst T.name qs l ps a) →
      ∀ (ds' : Destructors 0 decl.scope T.destructors) (θ' : Subst 0 [] decl.scope)
        (o o' o₂ : Observations),
      CastDestructors sig ι n o o' o₂
        ((T.body h.inst).nestInAt (Held.mark sig decl.names σs) (Nesting.ofArgs σs))
        ((T.body h.inst).substLevels h.levelSubst) ds' a.toSubst @θ' →
      S₁ X T (.inst T.name qs l ps a) o o₂ → S₂ Y T (.inst T.name qs l ps a) o' o₂)
    {D : Name} {A : Term 0 []} (hA₁ : E₁ D A A) (hA₂ : E₂ D A A) {t t' u : Term 0 []}
    (hc : CastAt sig ι n σs A t t') :
    (CodataType.blockRel sig decl.codataTypes E₁ S₁ D A).computed sig ι t u →
      (CodataType.blockRel sig decl.codataTypes E₂ S₂ D A).computed sig ι t' u := by
  have hval : ∀ D b v w t', E₁ D b b → CodataType.blockRel sig decl.codataTypes E₁ S₁ D b v w →
      CastAt sig ι n σs b v t' → ∃ v', Computesι sig ι t' v' := fun D b v w t' hb h hc => by
    obtain ⟨T, hT, rfl, o₁, o₂, h₁, h₂, ho⟩ := Family.gfp_consistent hm₁ D b hb _ h
    obtain ⟨l, hl, a, rfl⟩ := hE₁.inst hI hb
    obtain ⟨v', _, hv', _⟩ := hc.observations hd hP hp ⟨hdecl, hT, rfl⟩ hl hadm h₁
    exact ⟨v', hv'⟩
  rintro ⟨v, w, ht, hu, h⟩
  have hcv : ∀ {t''}, ComputeAlike sig ι t' t'' → CastAt sig ι n σs A v t'' := fun ht' =>
    have ⟨κ, B, h₁, h₂, h₃, h₄, h₅, hc⟩ := hc
    ⟨κ, B, h₁, h₂, h₃, h₄, h₅, hc.congr (.of_computes hd ht) ht'⟩
  obtain ⟨v', ht'⟩ := hval D A v w t' hA₁ h (hcv (.refl _))
  refine ⟨v', w, ht', hu, ?_⟩
  refine Family.gfp_rel_within (fun _ b c a a' => b = c ∧ CastAt sig ι n σs b a.1 a'.1 ∧
    Whnf (sig.interpret ι) a'.1 ∧ a.2 = a'.2) hE₂.isPer hm₁ hb₂.step
    (fun X Y hX hY hle hXY D b c hb hc a a' h₀ hρ => ?_) hA₁ hA₂ h
    ⟨rfl, hcv (.of_computes hd ht'), ht'.2, rfl⟩
  obtain ⟨rfl, hcast, hwh, hw⟩ := hρ
  obtain ⟨T, hT, rfl, o₁, o₂, h₁, h₂, ho⟩ := h₀
  obtain ⟨l, hl, a, rfl⟩ := hE₁.inst hI hb
  obtain ⟨v'', o', hv'', ho', hds⟩ :=
    hcast.observations hd hP hp ⟨hdecl, hT, rfl⟩ hl hadm h₁
  cases Computesι.det hd hv'' hwh.computes
  obtain ⟨ds', θ', hds⟩ := hds o₂
  refine ⟨T, hT, rfl, o', o₂, ho', hw ▸ h₂, ?_⟩
  rw [hr₂ Y hY T hT _ hc, ← Family.restrict_imp, ← hr₂ _ (hY.imp hE₂.isPer) T hT _ hc]
  exact step _ _ (hX.restrict hE₁.isPer) (hY.imp hE₂.isPer)
    (fun D hD => BlockFamily.leaf_castLe hd hdecl hD hI hκ hE₁ hE₂ (fun _ _ h => h.1) hY
      (fun b hb hb' t u ⟨v, w, ht, hu, hx⟩ => hG D b hb hb' t u ⟨v, w, ht, hu, hle _ _ _ hx.2⟩)
      (fun b v w t' hb h hc => hval D b v w t' hb (hle _ _ _ h.2) hc)
      fun b v v' w hb hc h hcast hw => hXY D b b (v, w) (v', w) hb hc h.2 ⟨rfl, hcast, hw, rfl⟩)
    T hT l hl a hb hc ds' θ' o₁ o' o₂ hds ((hr₁ X hX T hT _ hb _ _).1 ho)

end Blocks

end Sic.Core
