module

public import Sic.Core.Lifting.Existence
public import Sic.Core.Typing.Block
import Sic.Core.Positivity.Block
import Sic.Core.Positivity.Nesting
import Sic.Core.Positivity.Substitution
import Sic.Core.Syntax.Signature
import Sic.Core.Typing.Lifting
import Sic.Core.Typing.Presuppositions
import Sic.Core.Typing.Signature

/-!
# Existence of the Liftings of the Codata Types

This module proves that a codata type of a well-formed signature has a lifting at the parameters in
which it is strictly positive, at every depth, under the conditions on its levels, on its instances
and on the liftings of the signature that `Sic.Core.Lifting.Conditions` defines.
The well-formedness of the declaration gives the declared type of each instance in the results of
the destructors, and the uniformity of the parameters of the plain codata types that they go
through.
With the uniqueness of the lifting, in `Sic.Core.Lifting.Functionality`, and its typing, in
`Sic.Core.Typing.Lifting`, the lifting of a codata type is a well-formed declaration that the type
determines.

ADE have no declared types, and no liftings.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {k : Nat}

/-! ## Factors -/

/-- A well-formed signature declares liftings of its types only, which have factors. -/
theorem WfSig.hasFactors {sig : Signature} (h : WfSig sig) : sig.HasFactors :=
  fun hd hD hL I => (h.lifts hd hD hL).exists_factor hD I

/-! ## Strictly Positive Results

A result of a destructor that is strictly positive in the parameters lifted and in the types of the
block goes through plain codata types only, at uniform parameters. -/

theorem Signature.PlainAt.directCodata {sig : Signature} (hd : sig.Distinct) {D : Name} {i : Nat}
    (h : sig.PlainAt D i) {decl : TypeDeclaration} (he : .typeDeclaration decl ∈ sig)
    (hD : D ∈ decl.names) :
    decl.DirectCodata D ∧ ∃ T, sig.HasCodataType D decl T ∧ T.positive i := by
  cases h with
  | intro hT hi hplain hmarks hpos =>
    rename_i decl' T marks
    have hm : D ∈ decl'.names := hT.hasDeclaredType.mem_names
    cases hd.entry_unique hT.1 he hm hD
    refine ⟨fun T' hT' hn I => ?_, T, hT, hi⟩
    obtain ⟨-, hTT⟩ := hd.hasCodataType_unique ⟨hT.1, hT', hn⟩ hT
    cases hTT
    exact fun ν hν => .inl (hplain I ν hν)

/-- The type is strictly positive in uniform parameters only. -/
theorem WfSig.uniform_of_positive {sig : Signature} (hsig : WfSig sig) {D : Name}
    {decl : TypeDeclaration} {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (hT : sig.HasCodataType D decl T) {i : Nat} (hi : i < decl.scope.length) (hp : T.positive i) :
    i + decl.varying < decl.scope.length := by
  obtain ⟨_, -, hdecl⟩ := hsig.wfTypeDeclaration hT.1
  cases hdecl with
  | data hb' =>
    have := hT.2.1
    simp [TypeDeclaration.codataTypes, hb'] at this
  | codata _ _ _ _ _ _ _ hu => exact hu T hT.2.1 i hi hp

/-- An instance of a codata type has a lifting when each of its arguments with a position has one,
at a parameter at which the type is plain at every depth. -/
theorem InstanceArgs.liftable_of_args {sig : Signature} (hsig : WfSig sig) {names : List Name}
    {F : Name} {Δ₀ : Scope} {p : Nat → Bool} {a b c : Nat} {Γ : Scope} {decl' : TypeDeclaration}
    {D : Name} {as' : InstanceArgs k Γ decl'.scope} {ns : List Name}
    {body : decl'.LiftingBody (Outline.positions names p as'.outline) ns}
    (ha : a = decl'.sorts) (hb : b = decl'.levels) (hc : c = decl'.grades)
    (h₂ : .typeDeclaration decl' ∈ sig) (hD₂ : D ∈ decl'.names) (hD : D ∉ names)
    (hargs : ∀ {e : Scope.Entry} (y : Var decl'.scope e),
      (as'.toSubst y).outline.isPlain names p = false →
        sig.PlainAt D y.level ∧ Outline.Liftable sig names F Δ₀ p (as'.toSubst y).outline)
    (hA : Outline.allPlain names p as'.outline = false)
    (hL : .typeDeclaration (decl'.lifting D (Outline.positions names p as'.outline) ns body)
      ∈ sig) :
    Outline.Liftable sig names F Δ₀ p (.inst D a b c decl'.scope as'.outline) := by
  have hex : ∃ o ∈ as'.outline, o.isPlain names p = false := by
    refine Decidable.byContradiction fun h => ?_
    rw [Outline.allPlain_iff.2 fun o ho => ?_] at hA
    · exact nomatch hA
    · cases ho' : o.isPlain names p with
      | true => rfl
      | false => exact absurd ⟨o, ho, ho'⟩ h
  have hvar : ∀ {e : Scope.Entry} (y : Var decl'.scope e),
      (as'.toSubst y).outline.isPlain names p = false →
        decl'.DirectCodata D ∧ y.level + decl'.varying < decl'.scope.length := fun y hy => by
    obtain ⟨hq, T, hT', hi⟩ := (hargs y hy).1.directCodata hsig.distinct h₂ hD₂
    exact ⟨hq, hsig.uniform_of_positive hT' y.level_lt hi⟩
  have hall : ∀ o ∈ as'.outline, ∃ (e : Scope.Entry) (y : Var decl'.scope e),
      (as'.toSubst y).outline = o := fun o ho => by
    obtain ⟨e, y, hy, -⟩ := as'.exists_outline (n := as'.outline.length)
      (by rwa [List.take_length])
    exact ⟨e, y, hy⟩
  refine .inst h₂ hD₂ hD ha hb hc rfl ?_ hA ?_ hL ?_
  · refine Outline.allPlain_iff.2 fun o ho => ?_
    obtain ⟨e, y, rfl, hy⟩ := as'.exists_outline ho
    cases hy' : (as'.toSubst y).outline.isPlain names p with
    | true => rfl
    | false => exact absurd (hvar y hy').2 (Nat.not_lt.2 hy)
  · obtain ⟨o, ho, ho'⟩ := hex
    obtain ⟨e, y, rfl⟩ := hall o ho
    exact (hvar y ho').1
  · intro o ho ho'
    obtain ⟨e, y, rfl⟩ := hall o ho
    exact (hargs y ho').2

mutual

/-- The outline of a result of a destructor that has a position has a lifting, when the result is
strictly positive in the parameters lifted and in the type `F` of the block, the only one that it
holds, and the signature declares the liftings of the types that it goes through. -/
theorem Term.outline_liftable {sig sig₀ : Signature} (hsig : WfSig sig) (hs : sig₀ ⊆ sig)
    {decl : TypeDeclaration} {marks : Name → Nat → Prop} {F : Name} {p : Nat → Bool} :
    {Γ : Scope} → {Λ : Nesting Unit Γ} → {as : InstanceArgs k Γ decl.scope} → (A : Term k Γ) →
      Nesting.At @Λ p → A.InBlock sig₀ decl marks as →
      (∀ {e : Scope.Entry} (x : Var Γ e), Λ x ≠ .plain → A.Positive (sig.PositiveIn decl) x) →
      A.BlockPositive sig.PlainAt decl.names → (A.blockNest decl.names).HoldsOnly F →
      A.outline.Declared sig decl.names p → A.outline.isPlain decl.names p = false →
        Outline.Liftable sig decl.names F decl.scope p A.outline
  | _, Λ, _, .var x ts, hΛ, _, hp, _, _, _, hA => by
    rw [Term.outline, Outline.isPlain] at hA
    rw [Term.outline]
    refine .var (by simpa using hA) ?_
    rw [← Args.all_isPlain_nest (mark := fun _ => none) (by simp) hΛ ts]
    exact Nest.all_isPlain_iff.2 (Args.nest_eq_plain_of_avoids fun y hy => (hp y hy).var_args)
  | _, Λ, as, .inst (Δ := Δ) D qs ls ps as', hΛ, hb, hp, hB, hF, hd, hA => by
    have hrec := fun hb hp hB hD hF hd => @InstanceArgs.outline_liftable sig sig₀ hsig hs decl
      marks F D p _ _ Λ as as' hΛ hb hp hB hD hF hd
    simp only [Term.InBlock] at hb
    rw [Term.outline] at hd hA ⊢
    rcases hb with ⟨hD, hI, bs, he⟩ | ⟨hD, ⟨decl', hΔ, hI, hT, hc⟩, hb⟩
    · obtain rfl : Δ = decl.scope := congrArg Sigma.fst he
      rw [Term.blockNest, Term.nest, show Nest.marks decl.names id D = some D from
        ite_eq_left hD] at hF
      obtain rfl : D = F := hF
      exact .block
    · subst hΔ
      rw [Outline.isPlain, decide_eq_false hD] at hA
      have hA : Outline.allPlain decl.names p as'.outline = false := hA
      simp only [Outline.Declared] at hd
      obtain ⟨hL, hdas⟩ := hd hD
      obtain ⟨decl₂, ns, body, h₂, hD₂, hL⟩ := hL hA
      have hD' : D ∈ decl'.names := hT.mem_names
      cases hsig.distinct.entry_unique (hs hT.1) h₂ hD' hD₂
      have hargs : ∀ {e : Scope.Entry} (y : Var decl'.scope e),
          (as'.toSubst y).outline.isPlain decl.names p = false →
            sig.PlainAt D y.level ∧ Outline.Liftable sig decl.names F decl.scope p
              (as'.toSubst y).outline := hrec hb
        (fun x hx => (hp x hx).inst_args) (hB.inst_args hD) hD (by
          rw [Term.blockNest, Term.nest, show Nest.marks decl.names id D = none from
            ite_eq_right hD] at hF
          intro ν hν
          simp only [Nest.ofArgs] at hF
          split at hF
          · next h => rw [Nest.all_isPlain_iff.1 h ν hν]; trivial
          · exact Nest.AllHoldOnly.mem hF hν) hdas
      exact InstanceArgs.liftable_of_args hsig hI.toAsMany.sorts hI.levels hI.toAsMany.grades
        h₂ hD₂ hD hargs hA hL
  | _, _, _, .sort _, _, _, _, _, _, _, h | _, _, _, .const .., _, _, _, _, _, _, h
  | _, _, _, .ctor .., _, _, _, _, _, _, h | _, _, _, .recursor .., _, _, _, _, _, _, h
  | _, _, _, .obs .., _, _, _, _, _, _, h | _, _, _, .corec .., _, _, _, _, _, _, h
  | _, _, _, .equality .., _, _, _, _, _, _, h | _, _, _, .refl .., _, _, _, _, _, _, h
  | _, _, _, .transp .., _, _, _, _, _, _, h | _, _, _, .propExt .., _, _, _, _, _, _, h
  | _, _, _, .proj .., _, _, _, _, _, _, h | _, _, _, .coind .., _, _, _, _, _, _, h => by
    simp only [Term.outline, Outline.isPlain] at h
    exact nomatch h
termination_by structural _ _ _ A => A

/-- The outline of each argument with a position of an instance has a lifting, at a parameter at
which the type of the instance is plain at every depth. -/
theorem InstanceArgs.outline_liftable {sig sig₀ : Signature} (hsig : WfSig sig) (hs : sig₀ ⊆ sig)
    {decl : TypeDeclaration} {marks : Name → Nat → Prop} {F E : Name} {p : Nat → Bool} :
    {Γ Δ : Scope} → {Λ : Nesting Unit Γ} → {as : InstanceArgs k Γ decl.scope} →
      (as' : InstanceArgs k Γ Δ) → Nesting.At @Λ p →
      InstanceArgs.InBlock sig₀ decl marks E as' as →
      (∀ {e : Scope.Entry} (x : Var Γ e), Λ x ≠ .plain →
        InstanceArgs.Positive (sig.PositiveIn decl) (sig.PositiveIn decl E) x as') →
      as'.BlockPositive sig.PlainAt decl.names (sig.PlainAt E) → E ∉ decl.names →
      (∀ ν ∈ as'.nest (Nest.marks decl.names id) Nesting.plain, ν.HoldsOnly F) →
      Outline.AllDeclared sig decl.names p as'.outline →
        ∀ {e : Scope.Entry} (y : Var Δ e), (as'.toSubst y).outline.isPlain decl.names p = false →
          sig.PlainAt E y.level ∧
            Outline.Liftable sig decl.names F decl.scope p (as'.toSubst y).outline
  | Γ, _, Λ, as, .snoc (Δ := Δ) (e := e) as' B, hΛ, hb, hp, hB, hE, hF, hd, _, .zero, hA => by
    simp only [InstanceArgs.InBlock] at hb
    simp only [InstanceArgs.outline, Outline.AllDeclared] at hd
    rw [InstanceArgs.nest, Nesting.liftN_plain_eq] at hF
    have hA : B.outline.isPlain decl.names p = false := hA
    have hpB : ∀ {e' : Scope.Entry} (x : Var Γ e'), Λ x ≠ .plain →
        Term.Positive (sig.PositiveIn decl) (x.weakenN e.params.length) B ∧
          (sig.PositiveIn decl E Δ.length ∨ B.Avoids (x.weakenN e.params.length)) :=
      fun x hx => by
        cases hp x hx with
        | positive hm _ hB => exact ⟨hB, .inl hm⟩
        | absent _ hB => exact ⟨.absent hB, .inr hB⟩
    refine ⟨?_, Term.outline_liftable hsig hs B (hΛ.liftN _) hb.2.1 (fun z hz => ?_)
      hB.snoc_inv.2.1 (hF _ (.head _)) hd.1 hA⟩
    · show sig.PlainAt E Δ.length
      rcases Outline.isPlain_eq_and hA with h | h
      · refine hB.snoc_inv.1 fun h' => ?_
        rw [← Term.isPlain_blockNest, h'] at h
        exact nomatch h
      · obtain ⟨e', z, hz, hf⟩ := Term.exists_of_nest (ν := Nesting.liftN e.params.length @Λ) B
          fun h' => by
            rw [← Term.isPlain_nest (mark := fun _ => none) (by simp) (hΛ.liftN _) B, h'] at h
            exact nomatch h
        obtain ⟨x, rfl, hx⟩ := Nesting.exists_of_liftN _ z hz
        exact ((hpB x hx).2.resolve_right hf).resolve_left fun h => hE h.mem_names
    · obtain ⟨x, rfl, hx⟩ := Nesting.exists_of_liftN _ z hz
      exact (hpB x hx).1
  | _, _, Λ, as, .snoc (Δ := Δ) as' B, hΛ, hb, hp, hB, hE, hF, hd, _, .succ y, hA => by
    simp only [InstanceArgs.InBlock] at hb
    simp only [InstanceArgs.outline, Outline.AllDeclared] at hd
    rw [InstanceArgs.nest] at hF
    exact InstanceArgs.outline_liftable hsig hs as' hΛ hb.2.2 (fun x hx => by
        cases hp x hx with
        | positive _ h _ => exact h
        | absent h _ => exact h) hB.snoc_inv.2.2 hE (fun ν hν => hF ν (.tail _ hν)) hd.2 y hA
termination_by structural _ _ _ _ as' => as'

end

/-- The outlines of the results of the destructors of a codata type that have a position have a
lifting. -/
theorem Destructors.outline_liftable {sig sig₀ : Signature} (hsig : WfSig sig) (hs : sig₀ ⊆ sig)
    {decl : TypeDeclaration} {marks : Name → Nat → Prop} {F : Name} {p : Nat → Bool} :
    {Γ : Scope} → {ns : List Name} → {Λ : Nesting Unit Γ} → {as : InstanceArgs k Γ decl.scope} →
      (ds : Destructors k Γ ns) → Nesting.At @Λ p → ds.InBlock sig₀ decl marks as →
      (∀ {e : Scope.Entry} (x : Var Γ e), Λ x ≠ .plain → ds.Positive (sig.PositiveIn decl) x) →
      ds.BlockPositive sig.PlainAt decl.names → ds.HoldsOnly decl.names F →
      Outline.AllDeclared sig decl.names p ds.outline →
        ∀ o ∈ ds.outline, o.isPlain decl.names p = false →
          Outline.Liftable sig decl.names F decl.scope p o
  | _, _, _, _, .nil, _, _, _, _, _, _, _, ho, _ => nomatch ho
  | _, _, Λ, _, .cons _ _ _ _ _ B _ _ ds, hΛ, hb, hp, hB, hF, hd, o, ho, hA => by
    simp only [Destructors.outline, Outline.AllDeclared] at hd
    rcases List.mem_cons.1 ho with rfl | ho
    · refine Term.outline_liftable hsig hs B (hΛ.liftN _) hb.1 (fun z hz => ?_) hB.1
        (hF _ (.head _)) hd.1 hA
      obtain ⟨x, rfl, hx⟩ := Nesting.exists_of_liftN _ z hz
      exact (hp x hx).cons_inv.2.1
    · refine Destructors.outline_liftable hsig hs ds hΛ.lift hb.2 (fun z hz => ?_) hB.2
        (fun ν hν => hF ν (.tail _ hν)) hd.2 o ho hA
      cases z with
      | zero => exact absurd rfl hz
      | succ x => exact (hp x hz).cons_inv.2.2

/-! ## Existence of the Lifting of a Codata Type -/

/-- A codata type of a well-formed signature that has a lifting at each of the parameters at the
positions `S`, as the types of the nested fields read it, has one at all of them, when the levels of
the declared types that its destructors go through are at most that of its block, the results of its
destructors have the same outlines at every instance, and the signature declares the liftings of
these declared types. -/
theorem TypeDeclaration.exists_lifts {sig : Signature} (hsig : WfSig sig) {decl : TypeDeclaration}
    {F : Name} {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (hT : sig.HasCodataType F decl T) {S : List Nat} (hF : decl.LiftableCodata sig F)
    (hS : ∀ i ∈ S, sig.RecursiveAt F i) (hl : decl.LiftingLevels sig F S)
    (hu : decl.UniformResults F) (hd : decl.LiftingsDeclared sig F S) :
    ∃ (ns : List Name) (body : decl.LiftingBody S ns), decl.Lifts sig F S body := by
  have hF' : F ∈ decl.names := hT.hasDeclaredType.mem_names
  have hO : ∃ I₀, ∀ o ∈ (T.body I₀).outline, o.isPlain decl.names (decl.liftedAt S) = false →
      Outline.Liftable sig decl.names F decl.scope (decl.liftedAt S) o := by
    obtain ⟨sig₀, hs, hdecl⟩ := hsig.wfTypeDeclaration hT.1
    have hT' := hT.2.1
    cases hdecl with
    | data hb' => simp [TypeDeclaration.codataTypes, hb'] at hT'
    | codata _ hadm _ hds _ _ fresh _ =>
      obtain ⟨I, hI⟩ := hadm
      refine ⟨I, Destructors.outline_liftable hsig (Signature.subset_of_cons_suffix hs) (T.body I)
        (Λ := Nesting.ofLevels (decl.liftedAt S)) (.ofLevels fun l hl => ?_)
        ((hds I hI T hT').inBlock fresh) (fun x hx => ?_) (hF T hT' hT.2.2 I).blockPositive
        (hF T hT' hT.2.2 I).holdsOnly (hd T hT' hT.2.2 I hI)⟩
      · rw [show decl.scope = _ from rfl, Scope.length_extend]
        exact Nat.lt_add_right _ (TypeDeclaration.liftedAt_iff.1 hl).2
      · have hx : decl.liftedAt S x.level = true := by
          unfold Nesting.ofLevels at hx
          split at hx
          · assumption
          · exact absurd rfl hx
        exact ((hS _ (TypeDeclaration.liftedAt_iff.1 hx).1).inv hsig.distinct hT).2 I hI x rfl
  obtain ⟨I₀, hO⟩ := hO
  obtain ⟨body, hbody⟩ := Instance.finiteChoice (decl.sorts + 1) (decl.liftingGrades S)
    (β := Destructors (decl.levels + S.length)
      ((decl.uniformScope.lifted S).extend (decl.varying + 1))
      (Outline.lifted decl.names (decl.liftedAt S) T.destructors (T.body I₀).outline))
    (fun I ds' => Destructors.Lifts sig I.liftingVariables (decl.liftingSort S I) decl.names
        (decl.liftedObservation F S.length I.lifted) (decl.liftingScope F S I)
        ((InstanceArgs.identity decl.scope).rename (Ren.weakenTop decl.varying)).toSubst
        ((T.body I.lifted).substLevels (Level.lifted S.length)) ds') fun I => by
    have he : ((T.body I.lifted).substLevels (Level.lifted S.length)).outline =
        (T.body I₀).outline :=
      (Destructors.outline_substLevels _ _).trans (hu T hT.2.1 hT.2.2 _ _)
    rw [← he] at hO ⊢
    exact Destructors.exists_lifts hF' hsig.hasFactors rfl
      (decl.liftedObservation_eq F S.length I.lifted) _ hO
      (((hl T hT.2.1 hT.2.2 I.lifted).substLevels _).mono
        (Level.le_joins _ _ fun _ => Nat.le_refl _))
      (decl.liftingScope_reads F S I)
  exact ⟨_, body, T, hT.2.1, hT.2.2, hbody⟩

end Sic.Core
