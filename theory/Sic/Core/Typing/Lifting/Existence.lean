module

public import Sic.Core.Lifting.Existence
public import Sic.Core.Typing.Block
import Sic.Core.Positivity.Substitution
import Sic.Core.Typing.Presuppositions
import Sic.Core.Typing.Signature

/-!
# Liftings of Strictly Positive Results

This module proves what the existence of the lifting of a codata type of annex 13 of RFC 36 reads of
its strict positivity: the outline of each result of a destructor that has a position has a lifting,
when the result is strictly positive in the parameters lifted, at every depth, and the signature
declares the liftings of the types that it goes through.
The well-formedness of the declaration gives the declared type of each instance in the results of
the destructors, and the uniformity of the parameters of the plain codata types that they go
through.
It also bounds the levels of these types in the whole signature.

ADE have no declared types, and no liftings.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {k : Nat}

/-! ## Strictly Positive Results

A result of a destructor that is strictly positive in the parameters lifted and in the types of the
block goes through plain codata types only, at uniform parameters. -/

theorem Signature.PlainAt.directCodata {sig : Signature} (hd : sig.Distinct) {D : Name} {i : Nat}
    (h : sig.PlainAt D i) {decl : TypeDeclaration} (he : .typeDeclaration decl ∈ sig)
    (hD : D ∈ decl.names) :
    decl.DirectCodata D ∧ ∃ T, sig.HasCodataType D decl T ∧ T.positive i := by
  cases h with
  | intro hT hi hplain hmarks hpos hsort =>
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
  | codata _ _ _ _ _ _ _ hu _ _ => exact hu T hT.2.1 i hi hp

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

/-- An instance of a type out of the block, strictly positive in the parameters lifted and in the
types of the block, has an argument with a position only at a parameter at which its type is plain at
every depth. -/
theorem InstanceArgs.plainAt_of_position {sig : Signature} {decl : TypeDeclaration} {E : Name}
    {p : Nat → Bool} : {Γ Δ : Scope} → {Λ : Nesting Unit Γ} → (as : InstanceArgs k Γ Δ) →
      Nesting.At @Λ p →
      (∀ {e : Scope.Entry} (x : Var Γ e), Λ x ≠ .plain →
        InstanceArgs.Positive (sig.PositiveIn decl) (sig.PositiveIn decl E) x as) →
      as.BlockPositive sig.PlainAt decl.names (sig.PlainAt E) → E ∉ decl.names →
        ∀ {e : Scope.Entry} (y : Var Δ e), (as.toSubst y).outline.isPlain decl.names p = false →
          sig.PlainAt E y.level
  | _, _, Λ, .snoc (Δ := Δ) (e := e) as B, hΛ, hp, hB, hE, _, .zero, hA => by
    have hA : B.outline.isPlain decl.names p = false := hA
    show sig.PlainAt E Δ.length
    rcases Outline.isPlain_eq_and hA with h | h
    · refine hB.snoc_inv.1 fun h' => ?_
      rw [← Term.isPlain_blockNest, h'] at h
      exact nomatch h
    · obtain ⟨e', z, hz, hf⟩ := Term.exists_of_nest (ν := Nesting.liftN e.params.length @Λ) B
        fun h' => by
          rw [← Term.isPlain_nest (mark := fun _ => none) (by simp) (hΛ.liftN _) B, h'] at h
          exact nomatch h
      obtain ⟨x, rfl, hx⟩ := Nesting.exists_of_liftN _ z hz
      cases hp x hx with
      | positive hm _ _ => exact hm.resolve_left fun h => hE h.mem_names
      | absent _ hB => exact absurd hB hf
  | _, _, _, .snoc as _, hΛ, hp, hB, hE, _, .succ y, hA =>
    InstanceArgs.plainAt_of_position as hΛ (fun x hx => by
      cases hp x hx with
      | positive _ h _ => exact h
      | absent h _ => exact h) hB.snoc_inv.2.2 hE y hA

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
    refine ⟨InstanceArgs.plainAt_of_position (.snoc as' B) hΛ hp hB hE .zero hA,
      Term.outline_liftable hsig hs B (hΛ.liftN _) hb.2.1 (fun z hz => ?_)
      hB.snoc_inv.2.1 (hF _ (.head _)) hd.1 hA⟩
    obtain ⟨x, rfl, hx⟩ := Nesting.exists_of_liftN _ z hz
    cases hp x hx with
    | positive _ _ h => exact h
    | absent _ h => exact .absent h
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

/-! ## Parameters Lifted

A codata type that may head a nested field at the positions `S` is strictly positive in each of its
parameters at these positions, those that its lifting lifts. -/

/-- The nestings of the parameters lifted have a position at their levels. -/
theorem TypeDeclaration.liftedAt_nesting (decl : TypeDeclaration) (S : List Nat) :
    Nesting.At (Γ := decl.scope)
      (Nesting.map (fun _ => ()) (Nesting.ofPositive (decl.liftedAt S))) (decl.liftedAt S) :=
  .ofPositive fun l hl => by
    rw [show decl.scope = _ from rfl, Scope.length_extend]
    exact Nat.lt_add_right _ (TypeDeclaration.liftedAt_iff.1 hl).2

/-- The destructors are strictly positive in the parameters lifted, at each admissible instance. -/
theorem Signature.RecursiveAt.positive_liftedAt {sig : Signature} (hd : sig.Distinct)
    {decl : TypeDeclaration} {F : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (hT : sig.HasCodataType F decl T) {S : List Nat} (hS : ∀ i ∈ S, sig.RecursiveAt F i)
    {I : Instance decl.sorts decl.grades} (hI : decl.constraint I) {e : Scope.Entry}
    (x : Var decl.scope e)
    (hx : Nesting.map (fun _ => ()) (Nesting.ofPositive (decl.liftedAt S)) x ≠ .plain) :
    (T.body I).Positive (sig.PositiveIn decl) x := by
  have hl : decl.liftedAt S x.level = true := by
    rw [Nesting.map_ofPositive] at hx
    split at hx
    · assumption
    · exact absurd rfl hx
  exact ((hS _ (TypeDeclaration.liftedAt_iff.1 hl).1).inv hd hT).2 I hI x rfl

/-! ## Levels in the Whole Signature

The formation of a block bounds the levels of the declared types of the signature before it, while
the existence of its liftings reads the whole signature, where an instance that the constraint
excludes may hold a type declared later.
The results have the same outlines at an admissible instance, which holds declared types of the
signature before the block only, so that the formation bounds every type that they go through. -/

section

variable {k' : Nat} {sig₀ sig : Signature} {decl : TypeDeclaration} {marks : Name → Nat → Prop}
  {p q : Nat → Bool}

mutual

/-- A type of the outline of a type of the block satisfies `Term.LevelsBelow` in the whole signature
when it does in the signature before the block. -/
theorem Term.LevelsBelow.transfer (hs : sig₀ ⊆ sig) (hd : sig.Distinct)
    (hpq : ∀ l, p l = true → q l = true) {l : Level k} :
    {Γ₁ Γ₂ : Scope} → (A : Term k Γ₁) → (B : Term k' Γ₂) →
      {as₀ : InstanceArgs k' Γ₂ decl.scope} → B.InBlock sig₀ decl marks as₀ →
      A.outline = B.outline → A.LevelsBelow sig₀ decl.names q l → A.LevelsBelow sig decl.names p l
  | _, _, .inst D qs ls ps as, B, as₀, hB, hO, hA => by
    cases B with
    | inst D' qs' ls' ps' as' =>
      simp only [Term.outline, Outline.inst.injEq] at hO
      obtain ⟨rfl, -, -, -, rfl, has⟩ := hO
      simp only [Term.LevelsBelow, Term.InBlock] at hA hB ⊢
      intro hD
      rcases hB with ⟨hD', -⟩ | ⟨-, ⟨decl', -, -, hT, -⟩, hB⟩
      · exact absurd hD' hD
      refine ⟨fun ho d hd' hn hI => ?_, InstanceArgs.LevelsBelow.transfer hs hd hpq as as' hB has
        (hA hD).2⟩
      cases hd.entry_unique (hs hT.1) hd' hT.mem_names hn
      refine (hA hD).1 ?_ _ hT.1 hn hI
      cases h : Outline.allPlain decl.names q as.outline with
      | false => rfl
      | true => exact nomatch (Outline.allPlain_mono hpq _ h).symm.trans ho
    | _ => simp [Term.outline] at hO
  | _, _, .var .., _, _, _, _, _ | _, _, .sort _, _, _, _, _, _ | _, _, .const .., _, _, _, _, _
  | _, _, .ctor .., _, _, _, _, _ | _, _, .recursor .., _, _, _, _, _
  | _, _, .obs .., _, _, _, _, _ | _, _, .corec .., _, _, _, _, _
  | _, _, .equality .., _, _, _, _, _ | _, _, .refl .., _, _, _, _, _
  | _, _, .transp .., _, _, _, _, _
  | _, _, .propExt .., _, _, _, _, _ | _, _, .proj .., _, _, _, _, _
  | _, _, .coind .., _, _, _, _, _ => by simp only [Term.LevelsBelow]

theorem InstanceArgs.LevelsBelow.transfer (hs : sig₀ ⊆ sig) (hd : sig.Distinct)
    (hpq : ∀ l, p l = true → q l = true) {l : Level k} {E : Name} :
    {Γ₁ Γ₂ Δ : Scope} → (as : InstanceArgs k Γ₁ Δ) → (bs : InstanceArgs k' Γ₂ Δ) →
      {as₀ : InstanceArgs k' Γ₂ decl.scope} → InstanceArgs.InBlock sig₀ decl marks E bs as₀ →
      as.outline = bs.outline → as.LevelsBelow sig₀ decl.names q l →
        as.LevelsBelow sig decl.names p l
  | _, _, _, .nil, _, _, _, _, _ => by simp only [InstanceArgs.LevelsBelow]
  | _, _, _, .snoc as A, .snoc bs B, _, hB, hO, hA => by
    simp only [InstanceArgs.LevelsBelow, InstanceArgs.InBlock, InstanceArgs.outline,
      List.cons.injEq] at hA hB hO ⊢
    exact ⟨Term.LevelsBelow.transfer hs hd hpq A B hB.2.1 hO.1 hA.1,
      InstanceArgs.LevelsBelow.transfer hs hd hpq as bs hB.2.2 hO.2 hA.2⟩

end

theorem Destructors.LevelsBelow.transfer (hs : sig₀ ⊆ sig) (hd : sig.Distinct)
    (hpq : ∀ l, p l = true → q l = true) {l : Level k} :
    {Γ₁ Γ₂ : Scope} → {ns : List Name} → (ds : Destructors k Γ₁ ns) → (es : Destructors k' Γ₂ ns) →
      {as₀ : InstanceArgs k' Γ₂ decl.scope} → es.InBlock sig₀ decl marks as₀ →
      ds.outline = es.outline → ds.LevelsBelow sig₀ decl.names q l →
        ds.LevelsBelow sig decl.names p l
  | _, _, _, .nil, _, _, _, _, _ => trivial
  | _, _, _, .cons _ _ _ _ _ A _ _ ds, .cons _ _ _ _ _ B _ _ es, _, hB, hO, hA => by
    simp only [Destructors.outline, List.cons.injEq] at hO
    exact ⟨Term.LevelsBelow.transfer hs hd hpq A B hB.1 hO.1 hA.1,
      Destructors.LevelsBelow.transfer hs hd hpq ds es hB.2 hO.2 hA.2⟩

end

end Sic.Core
