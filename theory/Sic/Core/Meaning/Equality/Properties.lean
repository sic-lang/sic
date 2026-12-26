module

public import Sic.Core.Meaning
public import Sic.Core.Nesting.Relation
import Sic.Core.Syntax.Signature

/-!
# Relations of the Meaning

This module states that the relations of annex 21 of RFC 36 are partial equivalence relations, and
that each type has one: the relations built from others, the least fixed points of the data types
and the greatest fixed points of the codata types, and the relations of a level, by mutual recursion
on the graph, which gives a type a single level and a single sort.
The graph of the nestings is in the same recursion: its relations grow with those that the nestings
hold, invert them and compose them, as the relations of the telescopes and of the destructors do
with those of their recursive positions.

ADE prove the symmetry, the transitivity and the irrelevance of the derivations of their logical
relation, in `Definition/LogicalRelation/Properties/`, for their universes and without data or
codata types.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading
open Sic.Math (IsPer)

/-! ## Unfolding of a Level

The relations of a level unfold into the graphs of its sorts. -/

theorem levelRel_univ (sig : Signature) (ι : Interpretation) (n : Nat) :
    (levelRel sig ι n).univ = UnivRel sig ι n fun m _ => levelRel sig ι m := by
  rw [levelRel]

theorem levelRel_prop (sig : Signature) (ι : Interpretation) (n : Nat) :
    (levelRel sig ι n).prop = PropRel sig ι n fun m _ => levelRel sig ι m := by
  rw [levelRel]

/-! ## Partial Equivalence Relations

The equality `eq(v)` of the terms of a type is a partial equivalence relation, and it is unique, in
a signature whose names are distinct, so that a closed term computes to one canonical term at most
and a declared type is the data type of one declaration.
These properties are proved level by level: those of the relations of a level, `LevelRel.IsPer`,
follow from those of the levels below it, by induction on the clauses that give a type of the level,
together with the telescopes of the fields of its constructors, so that each kind of declaration
adds the cases of its clauses.
A type is given by the clauses of one level and one sort at most, which `UnivRel.level`,
`UnivRel.not_prop` and `PropRel.level` show by cases, without induction. -/

theorem Signature.Distinct.interpret {ι : Interpretation} :
    {sig : Signature} → sig.Distinct → (sig.interpret ι).Distinct
  | [], _ => trivial
  | e :: _, ⟨h, hnodup, hfresh, hc⟩ => by
    have hnames : ∀ e : Entry, (e.interpret ι).names = e.names := by
      intro e; cases e <;> rfl
    refine ⟨h.interpret, (hnames e).symm ▸ hnodup, fun e' he' n hn => ?_, ?_⟩
    · obtain ⟨e'', he'', rfl⟩ := List.mem_map.1 he'
      rw [hnames] at hn ⊢
      exact hfresh e'' he'' n hn
    · cases e <;> exact hc

theorem Computesι.det {sig : Signature} {ι : Interpretation} {t v₁ v₂ : Term 0 []}
    (hd : sig.Distinct) (h₁ : Computesι sig ι t v₁) (h₂ : Computesι sig ι t v₂) : v₁ = v₂ :=
  Computes.det hd.interpret h₁ h₂

theorem LevelRel.IsPer.run_eq {L : LevelRel} (hL : L.IsPer) {P : Program} {v : Term 0 []}
    {R R' : RunRel} (h : L.run P v R) (h' : L.run P v R') : R = R' :=
  Math.Rel₃.ext_of_iff (hL.run_unique h h')

theorem levelRel_univ_iff {sig : Signature} {ι : Interpretation} {n : Nat} {v : Term 0 []}
    {R : TermRel} :
    (levelRel sig ι n).univ v R ↔ UnivRel sig ι n (fun m _ => levelRel sig ι m) v R := by
  rw [levelRel_univ]

theorem levelRel_prop_iff {sig : Signature} {ι : Interpretation} {n : Nat} {v : Term 0 []}
    {b : Prop} :
    (levelRel sig ι n).prop v b ↔ PropRel sig ι n (fun m _ => levelRel sig ι m) v b := by
  rw [levelRel_prop]

/-! ### Relations Built From Others

The relations built from others are partial equivalence relations when these are, and grow with
them, invert them and compose them as they do. -/

theorem TermRel.computed_isPer {sig : Signature} {ι : Interpretation} {R : TermRel}
    (hd : sig.Distinct) (hR : IsPer R) : IsPer (R.computed sig ι) where
  symm := fun ⟨v, w, ht, hu, h⟩ => ⟨w, v, hu, ht, hR.symm h⟩
  trans := fun ⟨v, _, ht, hu, h⟩ ⟨_, x, hu', hx, h'⟩ => by
    cases Computesι.det hd hu hu'
    exact ⟨v, x, ht, hx, hR.trans h h'⟩

theorem TermRel.computed_congr {sig : Signature} {ι : Interpretation} {R R' : TermRel}
    (h : ∀ t u, R t u ↔ R' t u) : ∀ t u, R.computed sig ι t u ↔ R'.computed sig ι t u :=
  fun _ _ => ⟨fun ⟨v, w, ht, hu, hvw⟩ => ⟨v, w, ht, hu, (h v w).1 hvw⟩,
    fun ⟨v, w, ht, hu, hvw⟩ => ⟨v, w, ht, hu, (h v w).2 hvw⟩⟩

/-! ### Positions

The relation at a position does not depend on how the levels of its instance are written, and it is
the family itself at an instance of the support of a relation that the family respects and that
holds the instances equal to it up to the values of their levels. -/

theorem BlockFamily.leaf_levelEquiv {sig : Signature} {ι : Interpretation} (X : BlockFamily)
    (D : Name) {A A' : Term 0 []} (h : Term.LevelEquiv A A') :
    X.leaf sig ι D A = X.leaf sig ι D A' :=
  funext fun _ => funext fun _ =>
    propext ⟨fun hX B hB => hX B (h.trans hB), fun hX B hB => hX B (h.symm.trans hB)⟩

theorem BlockFamily.leaf_iff {sig : Signature} {ι : Interpretation} {E : IndexRel (Term 0 [])}
    (hr : E.KeepsSupport Term.LevelEquiv) {X : BlockFamily} (hX : X.Respects E) {D : Name}
    {A : Term 0 []} (hA : E D A A) (t u : Term 0 []) :
    X.leaf sig ι D A t u ↔ TermRel.computed sig ι (fun v w => X D A (v, w)) t u :=
  ⟨fun h => h A (Term.LevelEquiv.refl A), fun h B hB =>
    (TermRel.computed_congr (fun v w => hX D A B (hr D A B hB hA) (v, w)) t u).1 h⟩

/-- The leaves of a family that respects a partial equivalence relation `E` that keeps its support
are the same at the instances that `E` relates. -/
theorem BlockFamily.leaf_respects {sig : Signature} {ι : Interpretation}
    {E : IndexRel (Term 0 [])} (hr : E.KeepsSupport Term.LevelEquiv) (hp : ∀ D, IsPer (E D))
    {X : BlockFamily} (hX : X.Respects E) {D : Name} {B₁ B₂ : Term 0 []} (hB : E D B₁ B₂)
    (t u : Term 0 []) : X.leaf sig ι D B₁ t u ↔ X.leaf sig ι D B₂ t u := by
  rw [BlockFamily.leaf_iff hr hX ((hp D).left hB), BlockFamily.leaf_iff hr hX ((hp D).right hB)]
  exact TermRel.computed_congr (fun v w => hX D B₁ B₂ hB (v, w)) t u

theorem BlockTruths.leaf_levelEquiv (B : BlockTruths) (D : Name) {A A' : Term 0 []}
    (h : Term.LevelEquiv A A') : B.leaf D A = B.leaf D A' :=
  funext fun _ => funext fun _ =>
    propext ⟨fun hB C hC => hB C (h.trans hC), fun hB C hC => hB C (h.symm.trans hC)⟩

theorem BlockTruths.leaf_iff {E : IndexRel (Term 0 [])} (hr : E.KeepsSupport Term.LevelEquiv)
    {B : BlockTruths} (hB : B.Respects E) {D : Name} {A : Term 0 []} (hA : E D A A)
    (t u : Term 0 []) : B.leaf D A t u ↔ B D A () :=
  ⟨fun h => h A (Term.LevelEquiv.refl A), fun h C hC => (hB D A C (hr D A C hC hA) ()).1 h⟩

/-- The leaves of the truths that respect a partial equivalence relation `E` that keeps its support
are the same at the instances that `E` relates. -/
theorem BlockTruths.leaf_respects {E : IndexRel (Term 0 [])}
    (hr : E.KeepsSupport Term.LevelEquiv) (hp : ∀ D, IsPer (E D)) {B : BlockTruths}
    (hB : B.Respects E) {D : Name} {B₁ B₂ : Term 0 []} (h : E D B₁ B₂) (t u : Term 0 []) :
    B.leaf D B₁ t u ↔ B.leaf D B₂ t u := by
  rw [BlockTruths.leaf_iff hr hB ((hp D).left h), BlockTruths.leaf_iff hr hB ((hp D).right h)]
  exact hB D B₁ B₂ h ()

theorem FieldsRel.nil_isPer : IsPer FieldsRel.nil where
  symm {ts us} h := match ts, us, h with
    | .nil, .nil, _ => trivial
  trans {ts us ws} h h' := match ts, us, ws, h, h' with
    | .nil, .nil, .nil, _, _ => trivial

theorem FieldsRel.cons_isPer {F : TermRel} {G : Term 0 [] → FieldsRel} (hF : IsPer F)
    (hG : ∀ a, F a a → IsPer (G a))
    (hresp : ∀ a₁ a₂, F a₁ a₂ → ∀ ts us, G a₁ ts us ↔ G a₂ ts us) :
    IsPer (FieldsRel.cons F G) where
  symm {ts us} h := match ts, us, h with
    | .cons t ts, .cons u us, ⟨h₁, h₂⟩ =>
      ⟨hF.symm h₁, (hG u (hF.right h₁)).symm ((hresp t u h₁ ts us).1 h₂)⟩
  trans {ts us ws} h h' := match ts, us, ws, h, h' with
    | .cons t _ts, .cons u us, .cons _w ws, ⟨h₁, h₂⟩, ⟨h₁', h₂'⟩ =>
      ⟨hF.trans h₁ h₁', (hG t (hF.left h₁)).trans h₂ ((hresp t u h₁ us ws).2 h₂')⟩

theorem FieldsRel.cons_congr {F F' : TermRel} {G G' : Term 0 [] → FieldsRel} (hFp : IsPer F)
    (hF : ∀ t u, F t u ↔ F' t u) (hG : ∀ a, F a a → ∀ ts us, G a ts us ↔ G' a ts us) :
    ∀ ts us, FieldsRel.cons F G ts us ↔ FieldsRel.cons F' G' ts us
  | .nil, _ => .rfl
  | .cons _ _, .nil => .rfl
  | .cons t ts, .cons u us =>
    ⟨fun ⟨h₁, h₂⟩ => ⟨(hF t u).1 h₁, (hG t (hFp.left h₁) ts us).1 h₂⟩,
      fun ⟨h₁, h₂⟩ =>
        have h₁' := (hF t u).2 h₁
        ⟨h₁', (hG t (hFp.left h₁') ts us).2 h₂⟩⟩

theorem Term.IsCtor.inj {D D' c c' : Name} {ts ts' : Terms 0 []} {v : Term 0 []}
    (h : v.IsCtor D c ts) (h' : v.IsCtor D' c' ts') : D = D' ∧ c = c' ∧ ts = ts' := by
  obtain ⟨_, _, _, _, _, rfl⟩ := h
  obtain ⟨_, _, _, _, _, h'⟩ := h'
  cases h'
  exact ⟨rfl, rfl, rfl⟩

theorem DataType.ctorRel_isPer {j g k : Nat} {Δ : Scope} {D : Name} {T : DataType j g k Δ}
    {S : Constructor j g k Δ → FieldsRel} (hc : (T.constructors.map (·.name)).Nodup)
    (hS : ∀ c ∈ T.constructors, IsPer (S c)) : IsPer (T.ctorRel D S) where
  symm := fun ⟨c, hcm, ts, us, hv, hw, h⟩ => ⟨c, hcm, us, ts, hw, hv, (hS c hcm).symm h⟩
  trans := fun ⟨c, hcm, ts, _, hv, hw, h⟩ ⟨_, hcm', _, vs, hw', hx, h'⟩ => by
    obtain ⟨-, hn, rfl⟩ := hw.inj hw'
    cases List.eq_of_nodup_map hc hcm hcm' hn
    exact ⟨c, hcm, ts, vs, hv, hx, (hS c hcm).trans h h'⟩

theorem DataType.ctorRel_congr {j g k : Nat} {Δ : Scope} {D : Name} {T : DataType j g k Δ}
    {S S' : Constructor j g k Δ → FieldsRel}
    (h : ∀ c ∈ T.constructors, ∀ ts us, S c ts us ↔ S' c ts us) :
    ∀ v w, T.ctorRel D S v w ↔ T.ctorRel D S' v w :=
  fun _ _ => ⟨fun ⟨c, hcm, ts, us, hv, hw, hS⟩ => ⟨c, hcm, ts, us, hv, hw, (h c hcm ts us).1 hS⟩,
    fun ⟨c, hcm, ts, us, hv, hw, hS⟩ => ⟨c, hcm, ts, us, hv, hw, (h c hcm ts us).2 hS⟩⟩

theorem DataType.truth_congr {j g k : Nat} {Δ : Scope} {T : DataType j g k Δ}
    {S S' : Constructor j g k Δ → FieldsRel}
    (h : ∀ c ∈ T.constructors, ∀ ts us, S c ts us ↔ S' c ts us) : T.truth S ↔ T.truth S' :=
  ⟨fun ⟨c, hcm, ts, hS⟩ => ⟨c, hcm, ts, (h c hcm ts ts).1 hS⟩,
    fun ⟨c, hcm, ts, hS⟩ => ⟨c, hcm, ts, (h c hcm ts ts).2 hS⟩⟩

theorem FieldsRel.cons_mono {F₁ F₂ : TermRel} {G₁ G₂ : Term 0 [] → FieldsRel}
    (hF : ∀ t u, F₁ t u → F₂ t u) (hG : ∀ t u, F₁ t u → ∀ ts us, G₁ t ts us → G₂ t ts us) :
    ∀ ts us, FieldsRel.cons F₁ G₁ ts us → FieldsRel.cons F₂ G₂ ts us
  | .nil, _, h => h.elim
  | .cons _ _, .nil, h => h.elim
  | .cons t ts, .cons u us, ⟨h₁, h₂⟩ => ⟨hF t u h₁, hG t u h₁ ts us h₂⟩

theorem FieldsRel.cons_symm {F₁ F₂ : TermRel} {G₁ G₂ : Term 0 [] → FieldsRel}
    (hF : ∀ t u, F₁ t u → F₂ u t) (hG : ∀ t u, F₁ t u → ∀ ts us, G₁ t ts us → G₂ u us ts) :
    ∀ ts us, FieldsRel.cons F₁ G₁ ts us → FieldsRel.cons F₂ G₂ us ts
  | .nil, _, h => h.elim
  | .cons _ _, .nil, h => h.elim
  | .cons t ts, .cons u us, ⟨h₁, h₂⟩ => ⟨hF t u h₁, hG t u h₁ ts us h₂⟩

theorem FieldsRel.cons_trans {F₁ F₂ F₃ : TermRel} {G₁ G₂ G₃ : Term 0 [] → FieldsRel}
    (hF : ∀ t u v, F₁ t u → F₂ u v → F₃ t v)
    (hG : ∀ t u v, F₁ t u → F₂ u v → ∀ ts us vs, G₁ t ts us → G₂ u us vs → G₃ t ts vs) :
    ∀ ts us vs, FieldsRel.cons F₁ G₁ ts us → FieldsRel.cons F₂ G₂ us vs →
      FieldsRel.cons F₃ G₃ ts vs
  | .nil, _, _, h, _ => h.elim
  | .cons _ _, .nil, _, h, _ => h.elim
  | .cons _ _, .cons _ _, .nil, _, h => h.elim
  | .cons t ts, .cons u us, .cons v vs, ⟨h₁, h₂⟩, ⟨h₁', h₂'⟩ =>
    ⟨hF t u v h₁ h₁', hG t u v h₁ h₁' ts us vs h₂ h₂'⟩

theorem TermRel.computed_mono {sig : Signature} {ι : Interpretation} {R₁ R₂ : TermRel}
    (h : ∀ v w, R₁ v w → R₂ v w) {t u : Term 0 []} :
    R₁.computed sig ι t u → R₂.computed sig ι t u :=
  fun ⟨v, w, ht, hu, hvw⟩ => ⟨v, w, ht, hu, h v w hvw⟩

theorem TermRel.computed_symm {sig : Signature} {ι : Interpretation} {R₁ R₂ : TermRel}
    (h : ∀ v w, R₁ v w → R₂ w v) {t u : Term 0 []} :
    R₁.computed sig ι t u → R₂.computed sig ι u t :=
  fun ⟨v, w, ht, hu, hvw⟩ => ⟨w, v, hu, ht, h v w hvw⟩

theorem TermRel.computed_trans {sig : Signature} {ι : Interpretation} {R₁ R₂ R₃ : TermRel}
    (hd : sig.Distinct) (h : ∀ v w x, R₁ v w → R₂ w x → R₃ v x) {t u w : Term 0 []} :
    R₁.computed sig ι t u → R₂.computed sig ι u w → R₃.computed sig ι t w :=
  fun ⟨v, _, ht, hu, h₁⟩ ⟨_, x, hu', hw, h₂⟩ => by
    cases Computesι.det hd hu hu'
    exact ⟨v, x, ht, hw, h _ _ _ h₁ h₂⟩

/-! ### Options

The relations given at the recursive positions, through options, relate the images of two options by
the relations of the images of their values. -/

theorem Option.rel_map {α β γ : Type} {r : β → γ → Prop} {f : α → β} {g : α → γ}
    (h : ∀ x, r (f x) (g x)) : (o : Option α) → Option.Rel r (o.map f) (o.map g)
  | none => .none
  | some x => .some (h x)

theorem Option.rel_map₃ {α β : Type} {r : β → β → β → Prop} {f g h : α → β}
    (hr : ∀ x, r (f x) (g x) (h x)) (o : Option α) :
    (o.map f = none ∧ o.map g = none ∧ o.map h = none) ∨
      ∃ x y z, o.map f = some x ∧ o.map g = some y ∧ o.map h = some z ∧ r x y z :=
  match o with
  | none => .inl ⟨rfl, rfl, rfl⟩
  | some x => .inr ⟨_, _, _, rfl, rfl, rfl, hr x⟩

theorem Option.rel_refl {α : Type} {r : α → α → Prop} (h : ∀ x, r x x) :
    (o : Option α) → Option.Rel r o o
  | none => .none
  | some x => .some (h x)

/-- An instance of the support of the data of a block is an instance of a type of the block at an
instance of its declaration with the qualities and the grades of the block. -/
theorem TypeDeclaration.IndexData.inst {decl : TypeDeclaration} {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} {E : IndexRel (Term 0 [])}
    (hE : decl.IndexData qs ls ps E) (hI : decl.AsMany qs ls ps) {D : Name} {A : Term 0 []}
    (hA : E D A A) :
    ∃ (ls' : List (Level 0)) (_ : decl.AsMany qs ls' ps)
      (as' : InstanceArgs 0 [] decl.scope), A = .inst D qs ls' ps as' :=
  have ⟨ls', as', hls, hA⟩ := hE.support D A hA
  ⟨ls', hI.levelEquiv hls.symm, as', hA⟩

/-- A datum of a block at the types whose names satisfy `S` only is a datum of the block. -/
theorem TypeDeclaration.IndexData.on {decl : TypeDeclaration} {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} {E : IndexRel (Term 0 [])}
    (hE : decl.IndexData qs ls ps E) (S : Name → Prop) : decl.IndexData qs ls ps (E.on S) where
  isPer := IndexRel.on_isPer hE.isPer S
  support D' A := fun ⟨_, h⟩ => hE.support D' A h
  levelEquiv D' A B B' := fun ⟨e, h⟩ hB => ⟨e, hE.levelEquiv D' A B B' h hB⟩

/-- The equivalence of the levels keeps the support of a datum of a block. -/
theorem TypeDeclaration.IndexData.keepsSupport {decl : TypeDeclaration} {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} {E : IndexRel (Term 0 [])}
    (hE : decl.IndexData qs ls ps E) : E.KeepsSupport Term.LevelEquiv :=
  fun D A _ h hA => hE.levelEquiv D A A _ hA h

/-- A datum of a block at the levels `ls` is one at levels of the same values. -/
theorem TypeDeclaration.IndexData.ofListEquiv {decl : TypeDeclaration} {qs : List Quality}
    {ls ls' : List (Level 0)} {ps : List Grade} {E : IndexRel (Term 0 [])}
    (hE : decl.IndexData qs ls ps E) (hls : Level.ListEquiv ls ls') : decl.IndexData qs ls' ps E :=
  { hE with support := fun D A hA =>
      have ⟨ls'', as', h, hA⟩ := hE.support D A hA
      ⟨ls'', as', h.trans hls, hA⟩ }

/-! ### Least Fixed Points

The equality `(eq_μ)` of the terms of the instances of a block is the least family that respects the
relation between the instances and is closed under the clauses of its constructors on its support.
It is closed under them itself, and is a partial equivalence relation at each instance, when the
equality of the terms of the fields grows with the family of the recursive fields on the support, is
the same at two instances that the relation relates, and inverts and composes the families, by the
strict positivity of their occurrences. -/

section LeastFixedPoints

variable {j g k : Nat} {Δ : Scope} {Ts : List (DataType j g k Δ)} {E : IndexRel (Term 0 [])}



/-- The equalities `G X c A` of the fields of the constructors `c` of the data types `Ts` grow with
the family `X` of the recursive fields, of relations or of truths, on the support of `E`. -/
def DataType.BlockMono {α : Type} (Ts : List (DataType j g k Δ)) (E : IndexRel (Term 0 []))
    (G : Family (Term 0 []) α → Constructor j g k Δ → Term 0 [] → FieldsRel) : Prop :=
  ∀ X Y : Family (Term 0 []) α, X.Respects E → Y.Respects E →
    (∀ D b, E D b b → ∀ a, X D b a → Y D b a) → ∀ T ∈ Ts, ∀ c ∈ T.constructors, ∀ A,
      E T.name A A → ∀ ts us, G X c A ts us → G Y c A ts us

/-- The equalities `G X c A` of the fields read the family `X` on the support of `E` only. -/
def DataType.BlockRestricts {α : Type} (Ts : List (DataType j g k Δ)) (E : IndexRel (Term 0 []))
    (G : Family (Term 0 []) α → Constructor j g k Δ → Term 0 [] → FieldsRel) : Prop :=
  ∀ X : Family (Term 0 []) α, X.Respects E → ∀ T ∈ Ts, ∀ c ∈ T.constructors, ∀ A,
    E T.name A A → ∀ ts us, G X c A ts us ↔ G (X.restrict E) c A ts us

theorem DataType.BlockMono.of_restrict {α : Type}
    {G : Family (Term 0 []) α → Constructor j g k Δ → Term 0 [] → FieldsRel}
    (hE : ∀ D, IsPer (E D)) (hr : DataType.BlockRestricts Ts E G)
    (h : ∀ X Y : Family (Term 0 []) α, X.Respects E → Y.Respects E →
      (∀ D b a, X D b a → Y D b a) → ∀ T ∈ Ts, ∀ c ∈ T.constructors, ∀ A,
        E T.name A A → ∀ ts us, G X c A ts us → G Y c A ts us) :
    DataType.BlockMono Ts E G :=
  fun X Y hX hY hXY T hT c hc A hA ts us hs =>
    (hr Y hY T hT c hc A hA ts us).2 (h _ _ (hX.restrict hE) (hY.restrict hE)
      (fun D b a h => ⟨h.1, hXY D b h.1 a h.2⟩) T hT c hc A hA ts us
      ((hr X hX T hT c hc A hA ts us).1 hs))

/-- The equalities `G X c A` of the fields of the constructors `c` of the data types `Ts` are the
same at two instances that `E` relates. -/
def DataType.BlockBisim {α : Type} (Ts : List (DataType j g k Δ)) (E : IndexRel (Term 0 []))
    (G : Family (Term 0 []) α → Constructor j g k Δ → Term 0 [] → FieldsRel) : Prop :=
  ∀ X : Family (Term 0 []) α, X.Respects E → ∀ T ∈ Ts, ∀ c ∈ T.constructors, ∀ A A',
    E T.name A A' → ∀ ts us, G X c A ts us ↔ G X c A' ts us

/-- The equalities `G X c A` of the fields of the constructors `c` of the data types `Ts` are
inverted by a family `Y` of the recursive fields that inverts the family `X` on the support of `E`.
-/
def DataType.BlockSymm (Ts : List (DataType j g k Δ)) (E : IndexRel (Term 0 []))
    (G : BlockFamily → Constructor j g k Δ → Term 0 [] → FieldsRel) : Prop :=
  ∀ X Y : BlockFamily, X.Respects E → Y.Respects E →
    (∀ D b, E D b b → ∀ v w, X D b (v, w) → Y D b (w, v)) → ∀ T ∈ Ts, ∀ c ∈ T.constructors,
      ∀ A, E T.name A A → ∀ ts us, G X c A ts us → G Y c A us ts

/-- The equalities `G X c A` and `G Y c A` of the fields of the constructors `c` of the data types
`Ts` compose into `G Z c A` by a family `Z` of the recursive fields that composes the families `X`
and `Y` and also contains `X` on the support of `E`. -/
def DataType.BlockTrans (Ts : List (DataType j g k Δ)) (E : IndexRel (Term 0 []))
    (G : BlockFamily → Constructor j g k Δ → Term 0 [] → FieldsRel) : Prop :=
  ∀ X Y Z : BlockFamily, X.Respects E → Y.Respects E → Z.Respects E →
    (∀ D b, E D b b → ∀ u v w, X D b (u, v) → Y D b (v, w) → Z D b (u, w)) →
    (∀ D b, E D b b → ∀ u v, X D b (u, v) → Z D b (u, v)) → ∀ T ∈ Ts, ∀ c ∈ T.constructors,
      ∀ A, E T.name A A → ∀ ts us vs, G X c A ts us → G Y c A us vs → G Z c A ts vs

variable {G : BlockFamily → Constructor j g k Δ → Term 0 [] → FieldsRel}

theorem DataType.BlockSymm.of_restrict (hE : ∀ D, IsPer (E D))
    (hr : DataType.BlockRestricts Ts E G)
    (h : ∀ X Y : BlockFamily, X.Respects E → Y.Respects E →
      (∀ D b v w, X D b (v, w) → Y D b (w, v)) → ∀ T ∈ Ts, ∀ c ∈ T.constructors,
        ∀ A, E T.name A A → ∀ ts us, G X c A ts us → G Y c A us ts) :
    DataType.BlockSymm Ts E G :=
  fun X Y hX hY hXY T hT c hc A hA ts us hs =>
    (hr Y hY T hT c hc A hA us ts).2 (h _ _ (hX.restrict hE) (hY.restrict hE)
      (fun D b v w h => ⟨h.1, hXY D b h.1 v w h.2⟩) T hT c hc A hA ts us
      ((hr X hX T hT c hc A hA ts us).1 hs))

theorem DataType.BlockTrans.of_restrict (hE : ∀ D, IsPer (E D))
    (hr : DataType.BlockRestricts Ts E G)
    (h : ∀ X Y Z : BlockFamily, X.Respects E → Y.Respects E → Z.Respects E →
      (∀ D b u v w, X D b (u, v) → Y D b (v, w) → Z D b (u, w)) →
      (∀ D b u v, X D b (u, v) → Z D b (u, v)) → ∀ T ∈ Ts, ∀ c ∈ T.constructors,
        ∀ A, E T.name A A → ∀ ts us vs, G X c A ts us → G Y c A us vs → G Z c A ts vs) :
    DataType.BlockTrans Ts E G :=
  fun X Y Z hX hY hZ hXYZ hXZ T hT c hc A hA ts us vs hs hs' =>
    (hr Z hZ T hT c hc A hA ts vs).2 (h _ _ _ (hX.restrict hE) (hY.restrict hE) (hZ.restrict hE)
      (fun D b u v w h h' => ⟨h.1, hXYZ D b h.1 u v w h.2 h'.2⟩)
      (fun D b u v h => ⟨h.1, hXZ D b h.1 u v h.2⟩) T hT c hc A hA ts us vs
      ((hr X hX T hT c hc A hA ts us).1 hs) ((hr Y hY T hT c hc A hA us vs).1 hs'))

theorem DataType.BlockMono.step (h : DataType.BlockMono Ts E G) :
    Family.Mono E (DataType.blockStep Ts G) :=
  fun X Y hX hY hXY _ A _ _ ⟨T, hT, hD, c, hc, ts, us, hv, hw, hs⟩ =>
    ⟨T, hT, hD, c, hc, ts, us, hv, hw, h X Y hX hY hXY T hT c hc A (hD ▸ ‹_›) ts us hs⟩

theorem DataType.BlockBisim.step (h : DataType.BlockBisim Ts E G) :
    Family.Bisim E (DataType.blockStep Ts G) :=
  fun X hX _ A A' hA _ =>
    ⟨fun ⟨T, hT, hD, c, hc, ts, us, hv, hw, hs⟩ =>
        ⟨T, hT, hD, c, hc, ts, us, hv, hw, (h X hX T hT c hc A A' (hD ▸ hA) ts us).1 hs⟩,
      fun ⟨T, hT, hD, c, hc, ts, us, hv, hw, hs⟩ =>
        ⟨T, hT, hD, c, hc, ts, us, hv, hw, (h X hX T hT c hc A A' (hD ▸ hA) ts us).2 hs⟩⟩

theorem DataType.BlockSymm.step (h : DataType.BlockSymm Ts E G) :
    Family.Symm E (DataType.blockStep Ts G) :=
  fun X Y hX hY hXY _ A hA _ _ ⟨T, hT, hD, c, hc, ts, us, hv, hw, hs⟩ =>
    ⟨T, hT, hD, c, hc, us, ts, hw, hv, h X Y hX hY hXY T hT c hc A (hD ▸ hA) ts us hs⟩

theorem DataType.BlockTrans.step (h : DataType.BlockTrans Ts E G)
    (hn : (Ts.map (·.name)).Nodup) (hc : ∀ T ∈ Ts, (T.constructors.map (·.name)).Nodup) :
    Family.TransIncl E (DataType.blockStep Ts G) :=
  fun X Y Z hX hY hZ hXYZ hXZ _ A hA _ _ _ ⟨T, hT, hD, c, hcm, ts, us, hu, hv, hs⟩
      ⟨T', hT', hD', c', hcm', us', vs, hv', hw, hs'⟩ => by
    cases List.eq_of_nodup_map hn hT' hT (hD'.trans hD.symm)
    obtain ⟨-, hcn, rfl⟩ := hv.inj hv'
    cases List.eq_of_nodup_map (hc T hT) hcm hcm' hcn
    exact ⟨T, hT, hD, c, hcm, ts, vs, hu, hw,
      h X Y Z hX hY hZ hXYZ hXZ T hT c hcm A (hD ▸ hA) ts us vs hs hs'⟩

/-- `(eq_μ)` is the same at two instances that `E` relates. -/
theorem DataType.blockRel_eq {D : Name} {A A' : Term 0 []} (hA : E D A A') :
    DataType.blockRel Ts E G D A = DataType.blockRel Ts E G D A' := by
  unfold DataType.blockRel
  rw [Family.Respects.eq Family.lfp_respects hA]

theorem DataType.blockRel_closed (hm : Family.Mono E (DataType.blockStep Ts G))
    {T : DataType j g k Δ}
    (hT : T ∈ Ts) {A : Term 0 []} (hA : E T.name A A) {v w : Term 0 []}
    (h : T.ctorRel T.name (fun c => G (Family.lfp E (DataType.blockStep Ts G)) c A) v w) :
    DataType.blockRel Ts E G T.name A v w :=
  Family.lfp_closed hm T.name A hA (v, w) ⟨T, hT, rfl, h⟩

theorem DataType.blockRel_inv (hE : ∀ D, IsPer (E D))
    (hm : Family.Mono E (DataType.blockStep Ts G))
    (hb : DataType.BlockBisim Ts E G) {D : Name} {A : Term 0 []} (hA : E D A A)
    {v w : Term 0 []} (h : DataType.blockRel Ts E G D A v w) :
    ∃ T ∈ Ts, T.name = D ∧
      T.ctorRel D (fun c => G (Family.lfp E (DataType.blockStep Ts G)) c A) v w :=
  Family.lfp_inv hE hm hb.step hA h

theorem DataType.blockRel_isPer (hE : ∀ D, IsPer (E D))
    (hm : Family.Mono E (DataType.blockStep Ts G))
    (hb : DataType.BlockBisim Ts E G) (hs : DataType.BlockSymm Ts E G)
    (ht : DataType.BlockTrans Ts E G) (hn : (Ts.map (·.name)).Nodup)
    (hc : ∀ T ∈ Ts, (T.constructors.map (·.name)).Nodup) (D : Name) (A : Term 0 []) :
    IsPer (DataType.blockRel Ts E G D A) :=
  Family.lfp_isPer hE hm hb.step hs.step (ht.step hn hc)

variable {G' : BlockTruths → Constructor j g k Δ → Term 0 [] → FieldsRel}

theorem DataType.BlockMono.truthStep (h : DataType.BlockMono Ts E G') :
    Family.Mono E (DataType.blockTruthStep Ts G') :=
  fun X Y hX hY hXY _ A _ _ ⟨T, hT, hD, c, hc, ts, hs⟩ =>
    ⟨T, hT, hD, c, hc, ts, h X Y hX hY hXY T hT c hc A (hD ▸ ‹_›) ts ts hs⟩

theorem DataType.BlockBisim.truthStep (h : DataType.BlockBisim Ts E G') :
    Family.Bisim E (DataType.blockTruthStep Ts G') :=
  fun X hX _ A A' hA _ =>
    ⟨fun ⟨T, hT, hD, c, hc, ts, hs⟩ =>
        ⟨T, hT, hD, c, hc, ts, (h X hX T hT c hc A A' (hD ▸ hA) ts ts).1 hs⟩,
      fun ⟨T, hT, hD, c, hc, ts, hs⟩ =>
        ⟨T, hT, hD, c, hc, ts, (h X hX T hT c hc A A' (hD ▸ hA) ts ts).2 hs⟩⟩

/-- `(true_μ)` is the same at two instances that `E` relates. -/
theorem DataType.blockTruth_eq {D : Name} {A A' : Term 0 []} (hA : E D A A') :
    DataType.blockTruth Ts E G' D A = DataType.blockTruth Ts E G' D A' := by
  unfold DataType.blockTruth
  rw [Family.Respects.eq Family.lfp_respects hA]

theorem DataType.blockTruth_closed (hm : Family.Mono E (DataType.blockTruthStep Ts G'))
    {T : DataType j g k Δ} (hT : T ∈ Ts) {A : Term 0 []} (hA : E T.name A A)
    (h : T.truth fun c => G' (Family.lfp E (DataType.blockTruthStep Ts G')) c A) :
    DataType.blockTruth Ts E G' T.name A :=
  Family.lfp_closed hm T.name A hA () ⟨T, hT, rfl, h⟩

theorem DataType.blockTruth_inv (hE : ∀ D, IsPer (E D))
    (hm : Family.Mono E (DataType.blockTruthStep Ts G'))
    (hb : DataType.BlockBisim Ts E G') {D : Name} {A : Term 0 []} (hA : E D A A)
    (h : DataType.blockTruth Ts E G' D A) :
    ∃ T ∈ Ts, T.name = D ∧ T.truth fun c => G' (Family.lfp E (DataType.blockTruthStep Ts G')) c A :=
  Family.lfp_inv hE hm hb.truthStep hA h

/-- The equalities `G₁ X c A` and `G₂ X c A` of the fields of the constructors `c` of the data types
`Ts` are the same at an instance of the supports of `E₁` and `E₂`. -/
def DataType.BlockAgree {α : Type} (Ts : List (DataType j g k Δ)) (E₁ E₂ : IndexRel (Term 0 []))
    (G₁ G₂ : Family (Term 0 []) α → Constructor j g k Δ → Term 0 [] → FieldsRel) : Prop :=
  ∀ X : Family (Term 0 []) α, X.Respects E₁ → X.Respects E₂ → ∀ T ∈ Ts, ∀ c ∈ T.constructors,
    ∀ A, E₁ T.name A A → E₂ T.name A A → ∀ ts us, G₁ X c A ts us ↔ G₂ X c A ts us

section Agree

variable {E₁ E₂ : IndexRel (Term 0 [])} (hE₁ : ∀ D, IsPer (E₁ D)) (hE₂ : ∀ D, IsPer (E₂ D))

theorem DataType.BlockAgree.step {G₁ G₂ : BlockFamily → Constructor j g k Δ → Term 0 [] → FieldsRel}
    (h : DataType.BlockAgree Ts E₁ E₂ G₁ G₂) :
    Family.Agree E₁ E₂ (DataType.blockStep Ts G₁) (DataType.blockStep Ts G₂) :=
  fun X hX₁ hX₂ _ A hA₁ hA₂ _ =>
    ⟨fun ⟨T, hT, hD, hc⟩ => ⟨T, hT, hD, (DataType.ctorRel_congr
        (fun c hcm => h X hX₁ hX₂ T hT c hcm A (hD ▸ hA₁) (hD ▸ hA₂)) _ _).1 hc⟩,
      fun ⟨T, hT, hD, hc⟩ => ⟨T, hT, hD, (DataType.ctorRel_congr
        (fun c hcm => h X hX₁ hX₂ T hT c hcm A (hD ▸ hA₁) (hD ▸ hA₂)) _ _).2 hc⟩⟩

theorem DataType.BlockAgree.truthStep
    {G₁ G₂ : BlockTruths → Constructor j g k Δ → Term 0 [] → FieldsRel}
    (h : DataType.BlockAgree Ts E₁ E₂ G₁ G₂) :
    Family.Agree E₁ E₂ (DataType.blockTruthStep Ts G₁) (DataType.blockTruthStep Ts G₂) :=
  fun X hX₁ hX₂ _ A hA₁ hA₂ _ =>
    ⟨fun ⟨T, hT, hD, hc⟩ => ⟨T, hT, hD, (DataType.truth_congr
        (fun c hcm => h X hX₁ hX₂ T hT c hcm A (hD ▸ hA₁) (hD ▸ hA₂))).1 hc⟩,
      fun ⟨T, hT, hD, hc⟩ => ⟨T, hT, hD, (DataType.truth_congr
        (fun c hcm => h X hX₁ hX₂ T hT c hcm A (hD ▸ hA₁) (hD ▸ hA₂))).2 hc⟩⟩

include hE₁ hE₂ in
/-- `(eq_μ)` is the same at an instance of the supports of two relations between the instances,
when the equalities of the fields are the same on both supports. -/
theorem DataType.blockRel_iff {G₁ G₂ : BlockFamily → Constructor j g k Δ → Term 0 [] → FieldsRel}
    (hm₁ : Family.Mono E₁ (DataType.blockStep Ts G₁))
    (hm₂ : Family.Mono E₂ (DataType.blockStep Ts G₂))
    (hb₁ : DataType.BlockBisim Ts E₁ G₁) (hb₂ : DataType.BlockBisim Ts E₂ G₂)
    (hag : DataType.BlockAgree Ts E₁ E₂ G₁ G₂) {D : Name} {A : Term 0 []} (h₁ : E₁ D A A)
    (h₂ : E₂ D A A) (v w : Term 0 []) :
    DataType.blockRel Ts E₁ G₁ D A v w ↔ DataType.blockRel Ts E₂ G₂ D A v w :=
  Family.lfp_iff hE₁ hE₂ hb₁.step hb₂.step hm₁ hm₂ hag.step h₁ h₂ (v, w)

include hE₁ hE₂ in
/-- `(true_μ)` is the same at an instance of the supports of two relations between the instances,
when the equalities of the fields are the same on both supports. -/
theorem DataType.blockTruth_iff
    {G₁ G₂ : BlockTruths → Constructor j g k Δ → Term 0 [] → FieldsRel}
    (hm₁ : Family.Mono E₁ (DataType.blockTruthStep Ts G₁))
    (hm₂ : Family.Mono E₂ (DataType.blockTruthStep Ts G₂))
    (hb₁ : DataType.BlockBisim Ts E₁ G₁) (hb₂ : DataType.BlockBisim Ts E₂ G₂)
    (hag : DataType.BlockAgree Ts E₁ E₂ G₁ G₂) {D : Name} {A : Term 0 []} (h₁ : E₁ D A A)
    (h₂ : E₂ D A A) :
    DataType.blockTruth Ts E₁ G₁ D A ↔ DataType.blockTruth Ts E₂ G₂ D A :=
  Family.lfp_iff hE₁ hE₂ hb₁.truthStep hb₂.truthStep hm₁ hm₂ hag.truthStep h₁ h₂ ()

end Agree

/-! #### Two Data Compared

The equality and the truth of the terms of an instance given by a datum are contained in, inverted
in, or composed into those given by other data, at an instance of their supports, when the
equalities of the fields are so for families of the recursive fields that are so. -/

section Compared

variable {E₁ E₂ E₃ : IndexRel (Term 0 [])} (hE₁ : ∀ D, IsPer (E₁ D)) (hE₂ : ∀ D, IsPer (E₂ D))

include hE₁ hE₂ in
theorem DataType.blockRel_mono_of
    {G₁ G₂ : BlockFamily → Constructor j g k Δ → Term 0 [] → FieldsRel}
    (hb₁ : DataType.BlockBisim Ts E₁ G₁) (hm₂ : Family.Mono E₂ (DataType.blockStep Ts G₂))
    (hG : ∀ X Y : BlockFamily, X.Respects E₁ → Y.Respects E₂ → (∀ D b a, X D b a → Y D b a) →
      ∀ T ∈ Ts, ∀ c ∈ T.constructors, ∀ A, E₁ T.name A A → E₂ T.name A A → ∀ ts us,
        G₁ X c A ts us → G₂ Y c A ts us)
    {D : Name} {A : Term 0 []} (h₂ : E₂ D A A) {v w : Term 0 []}
    (h : DataType.blockRel Ts E₁ G₁ D A v w) : DataType.blockRel Ts E₂ G₂ D A v w :=
  Family.lfp_rel (fun a a' => a' = a) hE₁ hE₂ hb₁.step hm₂
    (fun X Y hX hY hXY _ A hA₁ hA₂ _ _ ⟨T, hT, hD, c, hc, ts, us, hv, hw, hs⟩ ha => ha ▸
      ⟨T, hT, hD, c, hc, ts, us, hv, hw, hG X Y hX hY (fun D b a h => hXY D b a a h rfl) T hT c
        hc A (hD ▸ hA₁) (hD ▸ hA₂) ts us hs⟩) h₂ h rfl

include hE₁ hE₂ in
theorem DataType.blockRel_symm_of
    {G₁ G₂ : BlockFamily → Constructor j g k Δ → Term 0 [] → FieldsRel}
    (hb₁ : DataType.BlockBisim Ts E₁ G₁) (hm₂ : Family.Mono E₂ (DataType.blockStep Ts G₂))
    (hG : ∀ X Y : BlockFamily, X.Respects E₁ → Y.Respects E₂ →
      (∀ D b v w, X D b (v, w) → Y D b (w, v)) → ∀ T ∈ Ts, ∀ c ∈ T.constructors, ∀ A,
        E₁ T.name A A → E₂ T.name A A → ∀ ts us, G₁ X c A ts us → G₂ Y c A us ts)
    {D : Name} {A : Term 0 []} (h₂ : E₂ D A A) {v w : Term 0 []}
    (h : DataType.blockRel Ts E₁ G₁ D A v w) : DataType.blockRel Ts E₂ G₂ D A w v :=
  Family.lfp_rel (fun a a' => a' = a.swap) hE₁ hE₂ hb₁.step hm₂
    (fun X Y hX hY hXY _ A hA₁ hA₂ _ _ ⟨T, hT, hD, c, hc, ts, us, hv, hw, hs⟩ ha => ha ▸
      ⟨T, hT, hD, c, hc, us, ts, hw, hv, hG X Y hX hY (fun D b _ _ h => hXY D b _ _ h rfl) T hT c
        hc A (hD ▸ hA₁) (hD ▸ hA₂) ts us hs⟩) h₂ h rfl

include hE₁ hE₂ in
theorem DataType.blockRel_trans_of (hE₃ : ∀ D, IsPer (E₃ D))
    {G₁ G₂ G₃ : BlockFamily → Constructor j g k Δ → Term 0 [] → FieldsRel}
    (hm₁ : Family.Mono E₁ (DataType.blockStep Ts G₁)) (hb₁ : DataType.BlockBisim Ts E₁ G₁)
    (hm₂ : Family.Mono E₂ (DataType.blockStep Ts G₂)) (hb₂ : DataType.BlockBisim Ts E₂ G₂)
    (hm₃ : Family.Mono E₃ (DataType.blockStep Ts G₃))
    (hn : (Ts.map (·.name)).Nodup) (hc : ∀ T ∈ Ts, (T.constructors.map (·.name)).Nodup)
    (hG : ∀ X Y : BlockFamily, X.Respects E₁ → Y.Respects E₃ → (∀ D b a, X D b a → Y D b a) →
      ∀ T ∈ Ts, ∀ c ∈ T.constructors, ∀ A, E₁ T.name A A → E₃ T.name A A → ∀ ts us,
        G₁ X c A ts us → G₃ Y c A ts us)
    (hG' : ∀ X Y Z : BlockFamily, X.Respects E₁ → Y.Respects E₂ → Z.Respects E₃ →
      (∀ D b u v w, X D b (u, v) → Y D b (v, w) → Z D b (u, w)) →
      (∀ D b u v, X D b (u, v) → Z D b (u, v)) → ∀ T ∈ Ts, ∀ c ∈ T.constructors, ∀ A,
        E₁ T.name A A → E₂ T.name A A → E₃ T.name A A → ∀ ts us vs,
          G₁ X c A ts us → G₂ Y c A us vs → G₃ Z c A ts vs)
    {D : Name} {A : Term 0 []} (h₃ : E₃ D A A) {u v w : Term 0 []}
    (h : DataType.blockRel Ts E₁ G₁ D A u v) (h' : DataType.blockRel Ts E₂ G₂ D A v w) :
    DataType.blockRel Ts E₃ G₃ D A u w :=
  Family.lfp_trans hE₁ hE₂ hE₃ hm₁ hb₁.step hm₂ hb₂.step hm₃
    (fun _ _ hb _ h => DataType.blockRel_mono_of hE₁ hE₃ hb₁ hm₃ hG hb h)
    (fun X Y Z hX hY hZ hXYZ hXZ _ A hA₁ hA₂ hA₃ _ _ _ ⟨T, hT, hD, c, hcm, ts, us, hu, hv, hs⟩
        ⟨T', hT', hD', c', hcm', us', vs, hv', hw, hs'⟩ => by
      cases List.eq_of_nodup_map hn hT' hT (hD'.trans hD.symm)
      obtain ⟨-, hcn, rfl⟩ := hv.inj hv'
      cases List.eq_of_nodup_map (hc T hT) hcm hcm' hcn
      exact ⟨T, hT, hD, c, hcm, ts, vs, hu, hw, hG' X Y Z hX hY hZ hXYZ hXZ T hT c hcm A
        (hD ▸ hA₁) (hD ▸ hA₂) (hD ▸ hA₃) ts us vs hs hs'⟩) h₃ h h'

include hE₁ hE₂ in
theorem DataType.blockTruth_mono_of_exists
    {G₁ G₂ : BlockTruths → Constructor j g k Δ → Term 0 [] → FieldsRel}
    (hb₁ : DataType.BlockBisim Ts E₁ G₁) (hm₂ : Family.Mono E₂ (DataType.blockTruthStep Ts G₂))
    (hG : ∀ X Y : BlockTruths, X.Respects E₁ → Y.Respects E₂ → (∀ D b a, X D b a → Y D b a) →
      ∀ T ∈ Ts, ∀ c ∈ T.constructors, ∀ A, E₁ T.name A A → E₂ T.name A A →
        (∃ ts, G₁ X c A ts ts) → ∃ ts, G₂ Y c A ts ts)
    {D : Name} {A : Term 0 []} (h₂ : E₂ D A A) (h : DataType.blockTruth Ts E₁ G₁ D A) :
    DataType.blockTruth Ts E₂ G₂ D A :=
  Family.lfp_rel (fun a a' => a' = a) hE₁ hE₂ hb₁.truthStep hm₂
    (fun X Y hX hY hXY _ A hA₁ hA₂ _ _ ⟨T, hT, hD, c, hc, h⟩ ha => ha ▸
      ⟨T, hT, hD, c, hc, hG X Y hX hY (fun D b a h => hXY D b a a h rfl) T hT c hc A
        (hD ▸ hA₁) (hD ▸ hA₂) h⟩) h₂ h rfl

include hE₁ hE₂ in
theorem DataType.blockTruth_mono_of
    {G₁ G₂ : BlockTruths → Constructor j g k Δ → Term 0 [] → FieldsRel}
    (hb₁ : DataType.BlockBisim Ts E₁ G₁) (hm₂ : Family.Mono E₂ (DataType.blockTruthStep Ts G₂))
    (hG : ∀ X Y : BlockTruths, X.Respects E₁ → Y.Respects E₂ → (∀ D b a, X D b a → Y D b a) →
      ∀ T ∈ Ts, ∀ c ∈ T.constructors, ∀ A, E₁ T.name A A → E₂ T.name A A → ∀ ts,
        G₁ X c A ts ts → G₂ Y c A ts ts)
    {D : Name} {A : Term 0 []} (h₂ : E₂ D A A) (h : DataType.blockTruth Ts E₁ G₁ D A) :
    DataType.blockTruth Ts E₂ G₂ D A :=
  DataType.blockTruth_mono_of_exists hE₁ hE₂ hb₁ hm₂
    (fun X Y hX hY hXY T hT c hc A hA₁ hA₂ ⟨ts, hs⟩ =>
      ⟨ts, hG X Y hX hY hXY T hT c hc A hA₁ hA₂ ts hs⟩) h₂ h

include hE₁ hE₂ in
/-- `(eq_μ)` given by a datum relates terms equal up to the values of their levels to those that it
relates, in `(eq_μ)` given by a second datum, at an instance of the support of the second one, when
the equalities of the fields do so for families that do so. -/
theorem DataType.blockRel_levelEquiv_of
    {G₁ G₂ : BlockFamily → Constructor j g k Δ → Term 0 [] → FieldsRel}
    (hb₁ : DataType.BlockBisim Ts E₁ G₁) (hm₂ : Family.Mono E₂ (DataType.blockStep Ts G₂))
    (hG : ∀ X Y : BlockFamily, X.Respects E₁ → Y.Respects E₂ →
      (∀ D b v w v' w', X D b (v, w) → Term.LevelEquiv v v' → Term.LevelEquiv w w' →
        Y D b (v', w')) →
      ∀ T ∈ Ts, ∀ c ∈ T.constructors, ∀ A, E₁ T.name A A → E₂ T.name A A → ∀ ts us ts' us',
        G₁ X c A ts us → Terms.LevelEquiv ts ts' → Terms.LevelEquiv us us' → G₂ Y c A ts' us')
    {D : Name} {A : Term 0 []} (h₂ : E₂ D A A) {v w v' w' : Term 0 []}
    (h : DataType.blockRel Ts E₁ G₁ D A v w) (hv : Term.LevelEquiv v v')
    (hw : Term.LevelEquiv w w') : DataType.blockRel Ts E₂ G₂ D A v' w' :=
  Family.lfp_rel (fun a a' => Term.LevelEquiv a.1 a'.1 ∧ Term.LevelEquiv a.2 a'.2) hE₁ hE₂
    hb₁.step hm₂
    (fun X Y hX hY hXY _ A hA₁ hA₂ ⟨_, _⟩ ⟨_, _⟩ ⟨T, hT, hD, c, hc, ts, us, hv, hw, hs⟩
        ⟨hv', hw'⟩ => by
      obtain ⟨_, _, _, _, _, rfl⟩ := hv
      obtain ⟨_, _, _, _, _, rfl⟩ := hw
      cases hv' with
      | ctor _ _ _ _ _ _ hts =>
        cases hw' with
        | ctor _ _ _ _ _ _ hus =>
          exact ⟨T, hT, hD, c, hc, _, _, ⟨_, _, _, _, _, rfl⟩, ⟨_, _, _, _, _, rfl⟩,
            hG X Y hX hY (fun D b v w v' w' h hv hw => hXY D b (v, w) (v', w') h ⟨hv, hw⟩) T hT
              c hc A (hD ▸ hA₁) (hD ▸ hA₂) _ _ _ _ hs hts hus⟩)
    h₂ h ⟨hv, hw⟩

end Compared

end LeastFixedPoints

/-! ### Observations

A closed term has the observations of one canonical term at most, and is then a head normal form.
The relations of the observations and of the abstractions for the destructors, the equality
`canonicalRel` of the canonical terms and the truth of the observations grow with the relations that
they read.
These relations are partial equivalence relations when the relations that they read are, and invert
and compose them as these do. -/

theorem Term.CanonicalObservations.unique {sig : Signature} {D D' : Name} {v : Term 0 []}
    {o o' : Observations}
    (h : v.CanonicalObservations sig D o) (h' : v.CanonicalObservations sig D' o') : o = o' := by
  have inst : ∀ {Δ Δ' : Scope} {qs qs' : List Quality} {ls ls' : List (Level 0)}
      {ps ps' : List Grade} {as : InstanceArgs 0 [] Δ} {as' : InstanceArgs 0 [] Δ'},
      Term.inst D qs ls ps as = .inst D' qs' ls' ps' as' →
      v.observation D qs ls ps as = v.observation D' qs' ls' ps' as' := fun h => by cases h; rfl
  generalize hv : v = v' at h'
  cases h with
  | corec => cases h' <;> cases hv; rfl
  | cast =>
    cases h' with
    | corec => cases hv
    | cast =>
      have h := inst (Term.transp.inj hv).2.2.1
      rw [h, hv]

theorem Term.CanonicalObservations.canonical {sig : Signature} {D : Name} {v : Term 0 []}
    {o : Observations} (h : v.CanonicalObservations sig D o) : Canonical sig v := by
  cases h with
  | corec => exact .corec ..
  | cast _ _ hκ₀ hκ hT hh => exact .cast hκ₀ hκ hT rfl rfl hh

theorem Term.CanonicalObservations.computes {sig : Signature} {ι : Interpretation} {D : Name}
    {v : Term 0 []} {o : Observations} (h : v.CanonicalObservations sig D o) :
    Computesι sig ι v v :=
  (Whnf.canonical h.canonical.interpret).computes

theorem AbstractionRel.isPer {ps : List Parameter} {SΘ : FieldsRel} {F : Terms 0 [] → TermRel}
    (hS : IsPer SΘ) (hF : ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms → IsPer (F ts.terms))
    (hresp : ∀ ts us, SΘ ts us → ∀ t u, F ts t u ↔ F us t u) :
    IsPer (AbstractionRel (ps := ps) SΘ F) where
  symm {_ _} h ts us hts :=
    have hst := hS.symm hts
    (hresp _ _ hst _ _).1 ((hF us (hS.trans hst hts)).symm (h us ts hst))
  trans {_ _ _} h h' ts us hts :=
    have huu := hS.right hts
    (hF ts (hS.left hts)).trans (h ts us hts) ((hresp _ _ hts _ _).2 (h' us us huu))

theorem AbstractionRel.congr {ps : List Parameter} {SΘ SΘ' : FieldsRel}
    {F F' : Terms 0 [] → TermRel} (hSp : IsPer SΘ) (hS : ∀ ts us, SΘ ts us ↔ SΘ' ts us)
    (hF : ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms → ∀ t u, F ts.terms t u ↔ F' ts.terms t u) :
    ∀ f₁ f₂, AbstractionRel (ps := ps) SΘ F f₁ f₂ ↔ AbstractionRel SΘ' F' f₁ f₂ :=
  fun _ _ =>
    ⟨fun h ts us hts =>
      have hts' := (hS _ _).2 hts
      (hF ts (hSp.left hts') _ _).1 (h ts us hts'),
    fun h ts us hts => (hF ts (hSp.left hts) _ _).2 (h ts us ((hS _ _).1 hts))⟩

theorem ObsRel.cons_isPer {d : Name} {ps : List Parameter}
    {W : Term 0 (Scope.extend [] ps.length) → Term 0 (Scope.extend [] ps.length) → Prop}
    {G : Term 0 (Scope.extend [] ps.length) → ObsRel} (hW : IsPer W) (hG : ∀ f, W f f → IsPer (G f))
    (hresp : ∀ f₁ f₂, W f₁ f₂ → ∀ o₁ o₂, G f₁ o₁ o₂ ↔ G f₂ o₁ o₂) :
    IsPer (fun o₁ o₂ : Observations => W (o₁ d ps) (o₂ d ps) ∧ G (o₁ d ps) o₁ o₂) where
  symm := fun ⟨h₁, h₂⟩ =>
    ⟨hW.symm h₁, (hG _ (hW.right h₁)).symm ((hresp _ _ h₁ _ _).1 h₂)⟩
  trans := fun ⟨h₁, h₂⟩ ⟨h₁', h₂'⟩ =>
    ⟨hW.trans h₁ h₁', (hG _ (hW.left h₁)).trans h₂ ((hresp _ _ h₁ _ _).2 h₂')⟩

theorem ObsRel.cons_congr {d : Name} {ps : List Parameter}
    {W W' : Term 0 (Scope.extend [] ps.length) → Term 0 (Scope.extend [] ps.length) → Prop}
    {G G' : Term 0 (Scope.extend [] ps.length) → ObsRel} (hWp : IsPer W)
    (hW : ∀ f₁ f₂, W f₁ f₂ ↔ W' f₁ f₂) (hG : ∀ f, W f f → ∀ o₁ o₂, G f o₁ o₂ ↔ G' f o₁ o₂) :
    ∀ o₁ o₂ : Observations, (W (o₁ d ps) (o₂ d ps) ∧ G (o₁ d ps) o₁ o₂) ↔
      (W' (o₁ d ps) (o₂ d ps) ∧ G' (o₁ d ps) o₁ o₂) :=
  fun _ _ =>
    ⟨fun ⟨h₁, h₂⟩ => ⟨(hW _ _).1 h₁, (hG _ (hWp.left h₁) _ _).1 h₂⟩,
      fun ⟨h₁, h₂⟩ =>
        have h₁' := (hW _ _).2 h₁
        ⟨h₁', (hG _ (hWp.left h₁') _ _).2 h₂⟩⟩

theorem canonicalRel_mono {sig : Signature} {D : Name} {S S' : ObsRel}
    (h : ∀ o₁ o₂, S o₁ o₂ → S' o₁ o₂) :
    ∀ v w, canonicalRel sig D S v w → canonicalRel sig D S' v w :=
  fun _ _ ⟨o₁, o₂, hv, hw, hS⟩ => ⟨o₁, o₂, hv, hw, h _ _ hS⟩

theorem canonicalRel_symm {sig : Signature} {D : Name} {S S' : ObsRel}
    (h : ∀ o₁ o₂, S o₁ o₂ → S' o₂ o₁) :
    ∀ v w, canonicalRel sig D S v w → canonicalRel sig D S' w v :=
  fun _ _ ⟨o₁, o₂, hv, hw, hS⟩ => ⟨o₂, o₁, hw, hv, h _ _ hS⟩

theorem canonicalRel_trans {sig : Signature} {D : Name} {S S' S'' : ObsRel}
    (h : ∀ o₁ o₂ o₃, S o₁ o₂ → S' o₂ o₃ → S'' o₁ o₃) :
    ∀ u v w, canonicalRel sig D S u v → canonicalRel sig D S' v w → canonicalRel sig D S'' u w :=
  fun _ _ _ ⟨o₁, o₂, hu, hv, hS⟩ ⟨o₂', o₃, hv', hw, hS'⟩ => by
    cases hv.unique hv'
    exact ⟨o₁, o₃, hu, hw, h _ _ _ hS hS'⟩

theorem canonicalRel_congr {sig : Signature} {D : Name} {S S' : ObsRel}
    (h : ∀ o₁ o₂, S o₁ o₂ ↔ S' o₁ o₂) :
    ∀ v w, canonicalRel sig D S v w ↔ canonicalRel sig D S' v w :=
  fun _ _ => ⟨canonicalRel_mono (fun o₁ o₂ => (h o₁ o₂).1) _ _,
    canonicalRel_mono (fun o₁ o₂ => (h o₁ o₂).2) _ _⟩

theorem ObsRel.truth_mono {S S' : ObsRel} (h : ∀ o₁ o₂, S o₁ o₂ → S' o₁ o₂) :
    S.truth → S'.truth :=
  fun ⟨o, ho⟩ => ⟨o, h o o ho⟩

/-- The observations by the destructors after the first one compute alike when those by all of them
do. -/
theorem ObsEquiv.tail {sig : Signature} {ι : Interpretation} {s : Quality} {k : Nat} {Γ : Scope}
    {d : Name} {ns : List Name} {ps : List Parameter} {p q ς : Grade} {Θ : Telescope k Γ ps}
    {κs : List (Universe k)} {B : Term k (Γ.extend ps.length)} {κ : Universe k}
    {ψ : ResultOwnership Grade ps.length}
    {ds : Destructors k (.secondOrder ps ψ :: Γ) ns} {f o : Observations}
    (h : ObsEquiv sig ι s (.cons (d := d) p q ς Θ κs B κ ψ ds) f o) : ObsEquiv sig ι s ds f o :=
  h.imp_right fun h _ _ _ _ _ _ _ _ _ hpos hq => h (.there hpos) hq

/-! ### Greatest Fixed Points

The equality `(eq_ν)` of the terms of the instances of a block of codata types is the greatest
family that respects the relation between the instances and is consistent with the clauses of its
destructors on its support, which contains every such family.
It is consistent with them itself, closed under them, and a partial equivalence relation at each
instance, when the equality of the destructors grows with the family of the recursive destructors on
the support, is the same at two instances that the relation relates, and inverts and composes the
families, by the strict positivity of their occurrences. -/

section GreatestFixedPoints

variable {j g k : Nat} {Δ : Scope} {Ts : List (CodataType j g k Δ)} {E : IndexRel (Term 0 [])}



/-- The equalities `G X T A` of the destructors of the codata types `T` of `Ts` grow with the family
`X` of the recursive destructors on the support of `E`. -/
def CodataType.BlockMono {α : Type} (Ts : List (CodataType j g k Δ)) (E : IndexRel (Term 0 []))
    (G : Family (Term 0 []) α → CodataType j g k Δ → Term 0 [] → ObsRel) : Prop :=
  ∀ X Y : Family (Term 0 []) α, X.Respects E → Y.Respects E →
    (∀ D b, E D b b → ∀ a, X D b a → Y D b a) → ∀ T ∈ Ts, ∀ A, E T.name A A →
      ∀ o₁ o₂, G X T A o₁ o₂ → G Y T A o₁ o₂

/-- The equalities `G X T A` of the destructors of the codata types `T` of `Ts` are the same at two
instances that `E` relates. -/
def CodataType.BlockBisim {α : Type} (Ts : List (CodataType j g k Δ)) (E : IndexRel (Term 0 []))
    (G : Family (Term 0 []) α → CodataType j g k Δ → Term 0 [] → ObsRel) : Prop :=
  ∀ X : Family (Term 0 []) α, X.Respects E → ∀ T ∈ Ts, ∀ A A', E T.name A A' →
    ∀ o₁ o₂, G X T A o₁ o₂ ↔ G X T A' o₁ o₂

/-- The equalities `G X T A` of the destructors of the codata types `T` of `Ts` are inverted by a
family `Y` of the recursive destructors that inverts the family `X` on the support of `E`. -/
def CodataType.BlockSymm (Ts : List (CodataType j g k Δ)) (E : IndexRel (Term 0 []))
    (G : BlockFamily → CodataType j g k Δ → Term 0 [] → ObsRel) : Prop :=
  ∀ X Y : BlockFamily, X.Respects E → Y.Respects E →
    (∀ D b, E D b b → ∀ v w, X D b (v, w) → Y D b (w, v)) → ∀ T ∈ Ts, ∀ A, E T.name A A →
      ∀ o₁ o₂, G X T A o₁ o₂ → G Y T A o₂ o₁

/-- The equalities `G X T A` and `G Y T A` of the destructors of the codata types `T` of `Ts`
compose into `G Z T A` by a family `Z` of the recursive destructors that composes the families `X`
and `Y` on the support of `E`, and also contains `X` there. -/
def CodataType.BlockTrans (Ts : List (CodataType j g k Δ)) (E : IndexRel (Term 0 []))
    (G : BlockFamily → CodataType j g k Δ → Term 0 [] → ObsRel) : Prop :=
  ∀ X Y Z : BlockFamily, X.Respects E → Y.Respects E → Z.Respects E →
    (∀ D b, E D b b → ∀ u v w, X D b (u, v) → Y D b (v, w) → Z D b (u, w)) →
    (∀ D b, E D b b → ∀ u v, X D b (u, v) → Z D b (u, v)) → ∀ T ∈ Ts, ∀ A, E T.name A A →
      ∀ o₁ o₂ o₃, G X T A o₁ o₂ → G Y T A o₂ o₃ → G Z T A o₁ o₃

/-- The equalities `G X T A` of the destructors read the family `X` on the support of `E` only. -/
def CodataType.BlockRestricts {α : Type} (Ts : List (CodataType j g k Δ))
    (E : IndexRel (Term 0 []))
    (G : Family (Term 0 []) α → CodataType j g k Δ → Term 0 [] → ObsRel) : Prop :=
  ∀ X : Family (Term 0 []) α, X.Respects E → ∀ T ∈ Ts, ∀ A, E T.name A A →
    ∀ o₁ o₂, G X T A o₁ o₂ ↔ G (X.restrict E) T A o₁ o₂

theorem CodataType.BlockMono.of_restrict {α : Type}
    {G : Family (Term 0 []) α → CodataType j g k Δ → Term 0 [] → ObsRel}
    (hE : ∀ D, IsPer (E D)) (hr : CodataType.BlockRestricts Ts E G)
    (h : ∀ X Y : Family (Term 0 []) α, X.Respects E → Y.Respects E →
      (∀ D b a, X D b a → Y D b a) → ∀ T ∈ Ts, ∀ A, E T.name A A →
        ∀ o₁ o₂, G X T A o₁ o₂ → G Y T A o₁ o₂) :
    CodataType.BlockMono Ts E G :=
  fun X Y hX hY hXY T hT A hA o₁ o₂ hs =>
    (hr Y hY T hT A hA o₁ o₂).2 (h _ _ (hX.restrict hE) (hY.restrict hE)
      (fun D b a h => ⟨h.1, hXY D b h.1 a h.2⟩) T hT A hA o₁ o₂
      ((hr X hX T hT A hA o₁ o₂).1 hs))

variable {G : BlockFamily → CodataType j g k Δ → Term 0 [] → ObsRel}

theorem CodataType.BlockSymm.of_restrict (hE : ∀ D, IsPer (E D))
    (hr : CodataType.BlockRestricts Ts E G)
    (h : ∀ X Y : BlockFamily, X.Respects E → Y.Respects E →
      (∀ D b v w, X D b (v, w) → Y D b (w, v)) → ∀ T ∈ Ts, ∀ A, E T.name A A →
        ∀ o₁ o₂, G X T A o₁ o₂ → G Y T A o₂ o₁) :
    CodataType.BlockSymm Ts E G :=
  fun X Y hX hY hXY T hT A hA o₁ o₂ hs =>
    (hr Y hY T hT A hA o₂ o₁).2 (h _ _ (hX.restrict hE) (hY.restrict hE)
      (fun D b v w h => ⟨h.1, hXY D b h.1 v w h.2⟩) T hT A hA o₁ o₂
      ((hr X hX T hT A hA o₁ o₂).1 hs))

theorem CodataType.BlockTrans.of_restrict (hE : ∀ D, IsPer (E D))
    (hr : CodataType.BlockRestricts Ts E G)
    (h : ∀ X Y Z : BlockFamily, X.Respects E → Y.Respects E → Z.Respects E →
      (∀ D b u v w, X D b (u, v) → Y D b (v, w) → Z D b (u, w)) →
      (∀ D b u v, X D b (u, v) → Z D b (u, v)) → ∀ T ∈ Ts, ∀ A, E T.name A A →
        ∀ o₁ o₂ o₃, G X T A o₁ o₂ → G Y T A o₂ o₃ → G Z T A o₁ o₃) :
    CodataType.BlockTrans Ts E G :=
  fun X Y Z hX hY hZ hXYZ hXZ T hT A hA o₁ o₂ o₃ hs hs' =>
    (hr Z hZ T hT A hA o₁ o₃).2 (h _ _ _ (hX.restrict hE) (hY.restrict hE) (hZ.restrict hE)
      (fun D b u v w h h' => ⟨h.1, hXYZ D b h.1 u v w h.2 h'.2⟩)
      (fun D b u v h => ⟨h.1, hXZ D b h.1 u v h.2⟩) T hT A hA o₁ o₂ o₃
      ((hr X hX T hT A hA o₁ o₂).1 hs) ((hr Y hY T hT A hA o₂ o₃).1 hs'))

theorem CodataType.BlockMono.step {sig : Signature} (h : CodataType.BlockMono Ts E G) :
    Family.Mono E (CodataType.blockStep sig Ts G) :=
  fun X Y hX hY hXY _ A hA _ ⟨T, hT, hD, hc⟩ =>
    ⟨T, hT, hD, canonicalRel_mono (h X Y hX hY hXY T hT A (hD ▸ hA)) _ _ hc⟩

theorem CodataType.BlockBisim.step {sig : Signature} (h : CodataType.BlockBisim Ts E G) :
    Family.Bisim E (CodataType.blockStep sig Ts G) :=
  fun X hX _ A A' hA _ =>
    ⟨fun ⟨T, hT, hD, hc⟩ => ⟨T, hT, hD,
        canonicalRel_mono (fun o₁ o₂ => (h X hX T hT A A' (hD ▸ hA) o₁ o₂).1) _ _ hc⟩,
      fun ⟨T, hT, hD, hc⟩ => ⟨T, hT, hD,
        canonicalRel_mono (fun o₁ o₂ => (h X hX T hT A A' (hD ▸ hA) o₁ o₂).2) _ _ hc⟩⟩

theorem CodataType.BlockSymm.step {sig : Signature} (h : CodataType.BlockSymm Ts E G) :
    Family.Symm E (CodataType.blockStep sig Ts G) :=
  fun X Y hX hY hXY _ A hA _ _ ⟨T, hT, hD, hc⟩ =>
    ⟨T, hT, hD, canonicalRel_symm (h X Y hX hY hXY T hT A (hD ▸ hA)) _ _ hc⟩

theorem CodataType.BlockTrans.step {sig : Signature} (h : CodataType.BlockTrans Ts E G)
    (hn : (Ts.map (·.name)).Nodup) : Family.TransIncl E (CodataType.blockStep sig Ts G) :=
  fun X Y Z hX hY hZ hXYZ hXZ _ A hA _ _ _ ⟨T, hT, hD, hc⟩ ⟨T', hT', hD', hc'⟩ => by
    cases List.eq_of_nodup_map hn hT' hT (hD'.trans hD.symm)
    exact ⟨T, hT, hD,
      canonicalRel_trans (h X Y Z hX hY hZ hXYZ hXZ T hT A (hD ▸ hA)) _ _ _ hc hc'⟩

/-- `(eq_ν)` is the same at two instances that `E` relates. -/
theorem CodataType.blockRel_eq {sig : Signature} {D : Name} {A A' : Term 0 []} (hA : E D A A') :
    CodataType.blockRel sig Ts E G D A = CodataType.blockRel sig Ts E G D A' := by
  unfold CodataType.blockRel
  rw [Family.Respects.eq Family.gfp_respects hA]

theorem CodataType.blockRel_unfold {sig : Signature} (hm : Family.Mono E
    (CodataType.blockStep sig Ts G))
    (hn : (Ts.map (·.name)).Nodup) {T : CodataType j g k Δ} (hT : T ∈ Ts) {A : Term 0 []}
    (hA : E T.name A A) {v w : Term 0 []} (h : CodataType.blockRel sig Ts E G T.name A v w) :
    canonicalRel sig T.name (G (Family.gfp E (CodataType.blockStep sig Ts G)) T A) v w :=
  have ⟨_, hT', hD, hc⟩ := Family.gfp_consistent hm T.name A hA (v, w) h
  List.eq_of_nodup_map hn hT' hT hD ▸ hc

theorem CodataType.blockRel_fold {sig : Signature} (hE : ∀ D, IsPer (E D))
    (hm : Family.Mono E (CodataType.blockStep sig Ts G))
    (hb : CodataType.BlockBisim Ts E G) {T : CodataType j g k Δ} (hT : T ∈ Ts) {A : Term 0 []}
    (hA : E T.name A A) {v w : Term 0 []}
    (h : canonicalRel sig T.name (G (Family.gfp E (CodataType.blockStep sig Ts G)) T A) v w) :
    CodataType.blockRel sig Ts E G T.name A v w :=
  Family.gfp_fold hE hm hb.step hA ⟨T, hT, rfl, h⟩

theorem CodataType.blockRel_isPer {sig : Signature}
    (hs : CodataType.BlockSymm Ts E G) (hm : Family.Mono E (CodataType.blockStep sig Ts G))
    (ht : CodataType.BlockTrans Ts E G) (hn : (Ts.map (·.name)).Nodup) (D : Name)
    (A : Term 0 []) : IsPer (CodataType.blockRel sig Ts E G D A) :=
  Family.gfp_isPer hs.step hm (ht.step hn)

/-- Reads `(eq_ν)` as `canonicalRel` for a type whose equality of the destructors reads no relation
of the block, such as a type without recursive destructor. -/
theorem CodataType.blockRel_iff_canonicalRel {sig : Signature} (hE : ∀ D, IsPer (E D))
    (hm : Family.Mono E (CodataType.blockStep sig Ts G)) (hn : (Ts.map (·.name)).Nodup)
    {T : CodataType j g k Δ} (hT : T ∈ Ts) {A : Term 0 []} (hA : E T.name A A) {S₀ : ObsRel}
    (h : ∀ X : BlockFamily, X.Respects E → ∀ A', E T.name A A' →
      ∀ o₁ o₂, G X T A' o₁ o₂ ↔ S₀ o₁ o₂) :
    ∀ v w, CodataType.blockRel sig Ts E G T.name A v w ↔ canonicalRel sig T.name S₀ v w := by
  let P : BlockFamily := fun D b a => D = T.name ∧ E D A b ∧ canonicalRel sig T.name S₀ a.1 a.2
  have hP : P.Respects E := fun D b b' hb a => and_congr_right fun _ =>
    and_congr_left' ⟨fun h => (hE D).trans h hb, fun h => (hE D).trans h ((hE D).symm hb)⟩
  exact fun v w => ⟨fun hv =>
      canonicalRel_mono (fun o₁ o₂ => (h _ Family.gfp_respects A hA o₁ o₂).1) _ _
        (CodataType.blockRel_unfold hm hn hT hA hv),
    fun hc => Family.gfp_coind hE hm hP
      (fun D b _ a ⟨hD, hAb, hc⟩ => by
        subst hD
        exact ⟨T, hT, rfl, canonicalRel_mono (fun o₁ o₂ => (h _ (fun D b b' hb a =>
          or_congr (Family.gfp_respects D b b' hb a) (hP D b b' hb a)) b hAb o₁ o₂).2) _ _ hc⟩)
      hA ⟨rfl, hA, hc⟩⟩

variable {G' : BlockTruths → CodataType j g k Δ → Term 0 [] → ObsRel}

theorem CodataType.BlockMono.truthStep (h : CodataType.BlockMono Ts E G') :
    Family.Mono E (CodataType.blockTruthStep Ts G') :=
  fun X Y hX hY hXY _ A hA _ ⟨T, hT, hD, hc⟩ =>
    ⟨T, hT, hD, ObsRel.truth_mono (h X Y hX hY hXY T hT A (hD ▸ hA)) hc⟩

theorem CodataType.BlockBisim.truthStep (h : CodataType.BlockBisim Ts E G') :
    Family.Bisim E (CodataType.blockTruthStep Ts G') :=
  fun X hX _ A A' hA _ =>
    ⟨fun ⟨T, hT, hD, hc⟩ => ⟨T, hT, hD,
        ObsRel.truth_mono (fun o₁ o₂ => (h X hX T hT A A' (hD ▸ hA) o₁ o₂).1) hc⟩,
      fun ⟨T, hT, hD, hc⟩ => ⟨T, hT, hD,
        ObsRel.truth_mono (fun o₁ o₂ => (h X hX T hT A A' (hD ▸ hA) o₁ o₂).2) hc⟩⟩

/-- `(true_ν)` is the same at two instances that `E` relates. -/
theorem CodataType.blockTruth_eq {D : Name} {A A' : Term 0 []} (hA : E D A A') :
    CodataType.blockTruth Ts E G' D A = CodataType.blockTruth Ts E G' D A' := by
  unfold CodataType.blockTruth
  rw [Family.Respects.eq Family.gfp_respects hA]

theorem CodataType.blockTruth_unfold (hm : Family.Mono E (CodataType.blockTruthStep Ts G'))
    (hn : (Ts.map (·.name)).Nodup) {T : CodataType j g k Δ} (hT : T ∈ Ts) {A : Term 0 []}
    (hA : E T.name A A) (h : CodataType.blockTruth Ts E G' T.name A) :
    (G' (Family.gfp E (CodataType.blockTruthStep Ts G')) T A).truth :=
  have ⟨_, hT', hD, hc⟩ := Family.gfp_consistent hm T.name A hA () h
  List.eq_of_nodup_map hn hT' hT hD ▸ hc

theorem CodataType.blockTruth_fold (hE : ∀ D, IsPer (E D))
    (hm : Family.Mono E (CodataType.blockTruthStep Ts G'))
    (hb : CodataType.BlockBisim Ts E G') {T : CodataType j g k Δ} (hT : T ∈ Ts) {A : Term 0 []}
    (hA : E T.name A A) (h : (G' (Family.gfp E (CodataType.blockTruthStep Ts G')) T A).truth) :
    CodataType.blockTruth Ts E G' T.name A :=
  Family.gfp_fold hE hm hb.truthStep hA ⟨T, hT, rfl, h⟩

/-- Reads `(true_ν)` as `(true_d)` for a type whose equality of the destructors reads no truth of
the block, such as a type without recursive destructor. -/
theorem CodataType.blockTruth_iff_truth (hE : ∀ D, IsPer (E D))
    (hm : Family.Mono E (CodataType.blockTruthStep Ts G')) (hn : (Ts.map (·.name)).Nodup)
    {T : CodataType j g k Δ} (hT : T ∈ Ts) {A : Term 0 []} (hA : E T.name A A) {S₀ : ObsRel}
    (h : ∀ X : BlockTruths, X.Respects E → ∀ A', E T.name A A' →
      ∀ o₁ o₂, G' X T A' o₁ o₂ ↔ S₀ o₁ o₂) :
    CodataType.blockTruth Ts E G' T.name A ↔ S₀.truth := by
  let P : BlockTruths := fun D b _ => D = T.name ∧ E D A b ∧ S₀.truth
  have hP : P.Respects E := fun D b b' hb a => and_congr_right fun _ =>
    and_congr_left' ⟨fun h => (hE D).trans h hb, fun h => (hE D).trans h ((hE D).symm hb)⟩
  exact ⟨fun hv => ObsRel.truth_mono (fun o₁ o₂ => (h _ Family.gfp_respects A hA o₁ o₂).1)
      (CodataType.blockTruth_unfold hm hn hT hA hv),
    fun hc => Family.gfp_coind hE hm hP
      (fun D b _ a ⟨hD, hAb, hc⟩ => by
        subst hD
        exact ⟨T, hT, rfl, ObsRel.truth_mono (fun o₁ o₂ => (h _ (fun D b b' hb a =>
          or_congr (Family.gfp_respects D b b' hb a) (hP D b b' hb a)) b hAb o₁ o₂).2) hc⟩)
      hA ⟨rfl, hA, hc⟩⟩

/-- The equalities `G₁ X T A` and `G₂ X T A` of the destructors of the codata types `T` of `Ts` are
the same at an instance of the supports of `E₁` and `E₂`. -/
def CodataType.BlockAgree {α : Type} (Ts : List (CodataType j g k Δ))
    (E₁ E₂ : IndexRel (Term 0 []))
    (G₁ G₂ : Family (Term 0 []) α → CodataType j g k Δ → Term 0 [] → ObsRel) : Prop :=
  ∀ X : Family (Term 0 []) α, X.Respects E₁ → X.Respects E₂ → ∀ T ∈ Ts, ∀ A, E₁ T.name A A →
    E₂ T.name A A → ∀ o₁ o₂, G₁ X T A o₁ o₂ ↔ G₂ X T A o₁ o₂

section Agree

variable {E₁ E₂ : IndexRel (Term 0 [])} (hE₁ : ∀ D, IsPer (E₁ D)) (hE₂ : ∀ D, IsPer (E₂ D))

theorem CodataType.BlockAgree.step {sig : Signature}
    {G₁ G₂ : BlockFamily → CodataType j g k Δ → Term 0 [] → ObsRel}
    (h : CodataType.BlockAgree Ts E₁ E₂ G₁ G₂) :
    Family.Agree E₁ E₂ (CodataType.blockStep sig Ts G₁) (CodataType.blockStep sig Ts G₂) :=
  fun X hX₁ hX₂ _ A hA₁ hA₂ _ =>
    ⟨fun ⟨T, hT, hD, hc⟩ => ⟨T, hT, hD,
        (canonicalRel_congr (h X hX₁ hX₂ T hT A (hD ▸ hA₁) (hD ▸ hA₂)) _ _).1 hc⟩,
      fun ⟨T, hT, hD, hc⟩ => ⟨T, hT, hD,
        (canonicalRel_congr (h X hX₁ hX₂ T hT A (hD ▸ hA₁) (hD ▸ hA₂)) _ _).2 hc⟩⟩

theorem CodataType.BlockAgree.truthStep
    {G₁ G₂ : BlockTruths → CodataType j g k Δ → Term 0 [] → ObsRel}
    (h : CodataType.BlockAgree Ts E₁ E₂ G₁ G₂) :
    Family.Agree E₁ E₂ (CodataType.blockTruthStep Ts G₁) (CodataType.blockTruthStep Ts G₂) :=
  fun X hX₁ hX₂ _ A hA₁ hA₂ _ =>
    ⟨fun ⟨T, hT, hD, hc⟩ => ⟨T, hT, hD, ObsRel.truth_mono
        (fun o₁ o₂ => (h X hX₁ hX₂ T hT A (hD ▸ hA₁) (hD ▸ hA₂) o₁ o₂).1) hc⟩,
      fun ⟨T, hT, hD, hc⟩ => ⟨T, hT, hD, ObsRel.truth_mono
        (fun o₁ o₂ => (h X hX₁ hX₂ T hT A (hD ▸ hA₁) (hD ▸ hA₂) o₁ o₂).2) hc⟩⟩

include hE₁ hE₂ in
/-- `(eq_ν)` is the same at an instance of the supports of two relations between the instances,
when the equalities of the destructors are the same on both supports. -/
theorem CodataType.blockRel_iff {sig : Signature}
    {G₁ G₂ : BlockFamily → CodataType j g k Δ → Term 0 [] → ObsRel}
    (hm₁ : Family.Mono E₁ (CodataType.blockStep sig Ts G₁))
    (hm₂ : Family.Mono E₂ (CodataType.blockStep sig Ts G₂))
    (hb₁ : CodataType.BlockBisim Ts E₁ G₁) (hb₂ : CodataType.BlockBisim Ts E₂ G₂)
    (hag : CodataType.BlockAgree Ts E₁ E₂ G₁ G₂) {D : Name} {A : Term 0 []} (h₁ : E₁ D A A)
    (h₂ : E₂ D A A) (v w : Term 0 []) :
    CodataType.blockRel sig Ts E₁ G₁ D A v w ↔ CodataType.blockRel sig Ts E₂ G₂ D A v w :=
  Family.gfp_iff hE₁ hE₂ hb₁.step hb₂.step hm₁ hm₂ hag.step h₁ h₂ (v, w)

include hE₁ hE₂ in
/-- `(true_ν)` is the same at an instance of the supports of two relations between the instances,
when the equalities of the destructors are the same on both supports. -/
theorem CodataType.blockTruth_iff
    {G₁ G₂ : BlockTruths → CodataType j g k Δ → Term 0 [] → ObsRel}
    (hm₁ : Family.Mono E₁ (CodataType.blockTruthStep Ts G₁))
    (hm₂ : Family.Mono E₂ (CodataType.blockTruthStep Ts G₂))
    (hb₁ : CodataType.BlockBisim Ts E₁ G₁) (hb₂ : CodataType.BlockBisim Ts E₂ G₂)
    (hag : CodataType.BlockAgree Ts E₁ E₂ G₁ G₂) {D : Name} {A : Term 0 []} (h₁ : E₁ D A A)
    (h₂ : E₂ D A A) :
    CodataType.blockTruth Ts E₁ G₁ D A ↔ CodataType.blockTruth Ts E₂ G₂ D A :=
  Family.gfp_iff hE₁ hE₂ hb₁.truthStep hb₂.truthStep hm₁ hm₂ hag.truthStep h₁ h₂ ()

end Agree

/-! #### Two Data Compared

The equality and the truth of the terms of an instance given by a datum are contained in, inverted
in, or composed into those given by other data, at an instance of their supports, when the
equalities of the destructors are so for families of the recursive destructors that are so. -/

section Compared

variable {E₁ E₂ E₃ : IndexRel (Term 0 [])} (hE₁ : ∀ D, IsPer (E₁ D)) (hE₂ : ∀ D, IsPer (E₂ D))

include hE₁ hE₂ in
theorem CodataType.blockRel_mono_of {sig : Signature}
    {G₁ G₂ : BlockFamily → CodataType j g k Δ → Term 0 [] → ObsRel}
    (hm₁ : Family.Mono E₁ (CodataType.blockStep sig Ts G₁)) (hb₂ : CodataType.BlockBisim Ts E₂ G₂)
    (hG : ∀ X Y : BlockFamily, X.Respects E₁ → Y.Respects E₂ → (∀ D b a, X D b a → Y D b a) →
      ∀ T ∈ Ts, ∀ A, E₁ T.name A A → E₂ T.name A A → ∀ o₁ o₂,
        G₁ X T A o₁ o₂ → G₂ Y T A o₁ o₂)
    {D : Name} {A : Term 0 []} (h₁ : E₁ D A A) {v w : Term 0 []}
    (h : CodataType.blockRel sig Ts E₁ G₁ D A v w) : CodataType.blockRel sig Ts E₂ G₂ D A v w :=
  Family.gfp_rel (fun a a' => a' = a) hE₁ hE₂ hm₁ hb₂.step
    (fun X Y hX hY hXY _ A hA₁ hA₂ _ _ ⟨T, hT, hD, hc⟩ ha => ha ▸
      ⟨T, hT, hD, canonicalRel_mono (hG X Y hX hY (fun D b a h => hXY D b a a h rfl) T hT A
        (hD ▸ hA₁) (hD ▸ hA₂)) _ _ hc⟩) h₁ h rfl

include hE₁ hE₂ in
theorem CodataType.blockRel_symm_of {sig : Signature}
    {G₁ G₂ : BlockFamily → CodataType j g k Δ → Term 0 [] → ObsRel}
    (hm₁ : Family.Mono E₁ (CodataType.blockStep sig Ts G₁)) (hb₂ : CodataType.BlockBisim Ts E₂ G₂)
    (hG : ∀ X Y : BlockFamily, X.Respects E₁ → Y.Respects E₂ →
      (∀ D b v w, X D b (v, w) → Y D b (w, v)) → ∀ T ∈ Ts, ∀ A, E₁ T.name A A →
        E₂ T.name A A → ∀ o₁ o₂, G₁ X T A o₁ o₂ → G₂ Y T A o₂ o₁)
    {D : Name} {A : Term 0 []} (h₁ : E₁ D A A) {v w : Term 0 []}
    (h : CodataType.blockRel sig Ts E₁ G₁ D A v w) : CodataType.blockRel sig Ts E₂ G₂ D A w v :=
  Family.gfp_rel (fun a a' => a' = a.swap) hE₁ hE₂ hm₁ hb₂.step
    (fun X Y hX hY hXY _ A hA₁ hA₂ _ _ ⟨T, hT, hD, hc⟩ ha => ha ▸
      ⟨T, hT, hD, canonicalRel_symm (hG X Y hX hY (fun D b _ _ h => hXY D b _ _ h rfl) T hT A
        (hD ▸ hA₁) (hD ▸ hA₂)) _ _ hc⟩) h₁ h rfl

include hE₁ hE₂ in
theorem CodataType.blockRel_trans_of {sig : Signature} (hE₃ : ∀ D, IsPer (E₃ D))
    {G₁ G₂ G₃ : BlockFamily → CodataType j g k Δ → Term 0 [] → ObsRel}
    (hm₁ : Family.Mono E₁ (CodataType.blockStep sig Ts G₁))
    (hm₂ : Family.Mono E₂ (CodataType.blockStep sig Ts G₂))
    (hm₃ : Family.Mono E₃ (CodataType.blockStep sig Ts G₃)) (hb₃ : CodataType.BlockBisim Ts E₃ G₃)
    (hn : (Ts.map (·.name)).Nodup)
    (hG : ∀ X Y : BlockFamily, X.Respects E₁ → Y.Respects E₃ → (∀ D b a, X D b a → Y D b a) →
      ∀ T ∈ Ts, ∀ A, E₁ T.name A A → E₃ T.name A A → ∀ o₁ o₂,
        G₁ X T A o₁ o₂ → G₃ Y T A o₁ o₂)
    (hG' : ∀ X Y Z : BlockFamily, X.Respects E₁ → Y.Respects E₂ → Z.Respects E₃ →
      (∀ D b u v w, X D b (u, v) → Y D b (v, w) → Z D b (u, w)) →
      (∀ D b u v, X D b (u, v) → Z D b (u, v)) → ∀ T ∈ Ts, ∀ A,
        E₁ T.name A A → E₂ T.name A A → E₃ T.name A A → ∀ o₁ o₂ o₃,
          G₁ X T A o₁ o₂ → G₂ Y T A o₂ o₃ → G₃ Z T A o₁ o₃)
    {D : Name} {A : Term 0 []} (h₁ : E₁ D A A) (h₂ : E₂ D A A) {u v w : Term 0 []}
    (h : CodataType.blockRel sig Ts E₁ G₁ D A u v) (h' : CodataType.blockRel sig Ts E₂ G₂ D A v w) :
    CodataType.blockRel sig Ts E₃ G₃ D A u w :=
  Family.gfp_trans hE₁ hE₂ hE₃ hm₁ hm₂ hm₃ hb₃.step
    (fun _ _ hA₁ hA₃ _ h => CodataType.blockRel_mono_of hE₁ hE₃ hm₁ hb₃ hG hA₁ h)
    (fun X Y Z hX hY hZ hXYZ hXZ _ A hA₁ hA₂ hA₃ _ _ _ ⟨T, hT, hD, hc⟩ ⟨T', hT', hD', hc'⟩ => by
      cases List.eq_of_nodup_map hn hT' hT (hD'.trans hD.symm)
      exact ⟨T, hT, hD, canonicalRel_trans (hG' X Y Z hX hY hZ hXYZ hXZ T hT A (hD ▸ hA₁)
        (hD ▸ hA₂) (hD ▸ hA₃)) _ _ _ hc hc'⟩) h₁ h₂ h h'

include hE₁ hE₂ in
theorem CodataType.blockTruth_mono_of_truth
    {G₁ G₂ : BlockTruths → CodataType j g k Δ → Term 0 [] → ObsRel}
    (hm₁ : Family.Mono E₁ (CodataType.blockTruthStep Ts G₁))
    (hb₂ : CodataType.BlockBisim Ts E₂ G₂)
    (hG : ∀ X Y : BlockTruths, X.Respects E₁ → Y.Respects E₂ → (∀ D b a, X D b a → Y D b a) →
      ∀ T ∈ Ts, ∀ A, E₁ T.name A A → E₂ T.name A A → (G₁ X T A).truth → (G₂ Y T A).truth)
    {D : Name} {A : Term 0 []} (h₁ : E₁ D A A)
    (h : CodataType.blockTruth Ts E₁ G₁ D A) : CodataType.blockTruth Ts E₂ G₂ D A :=
  Family.gfp_rel (fun a a' => a' = a) hE₁ hE₂ hm₁ hb₂.truthStep
    (fun X Y hX hY hXY _ A hA₁ hA₂ _ _ ⟨T, hT, hD, h⟩ ha => ha ▸
      ⟨T, hT, hD, hG X Y hX hY (fun D b a h => hXY D b a a h rfl) T hT A (hD ▸ hA₁)
        (hD ▸ hA₂) h⟩) h₁ h rfl

include hE₁ hE₂ in
theorem CodataType.blockTruth_mono_of
    {G₁ G₂ : BlockTruths → CodataType j g k Δ → Term 0 [] → ObsRel}
    (hm₁ : Family.Mono E₁ (CodataType.blockTruthStep Ts G₁))
    (hb₂ : CodataType.BlockBisim Ts E₂ G₂)
    (hG : ∀ X Y : BlockTruths, X.Respects E₁ → Y.Respects E₂ → (∀ D b a, X D b a → Y D b a) →
      ∀ T ∈ Ts, ∀ A, E₁ T.name A A → E₂ T.name A A → ∀ o, G₁ X T A o o → G₂ Y T A o o)
    {D : Name} {A : Term 0 []} (h₁ : E₁ D A A)
    (h : CodataType.blockTruth Ts E₁ G₁ D A) : CodataType.blockTruth Ts E₂ G₂ D A :=
  CodataType.blockTruth_mono_of_truth hE₁ hE₂ hm₁ hb₂
    (fun X Y hX hY hXY T hT A hA₁ hA₂ ⟨o, ho⟩ => ⟨o, hG X Y hX hY hXY T hT A hA₁ hA₂ o ho⟩) h₁ h

end Compared

end GreatestFixedPoints

/-! ### A Type Has One Level and One Sort

A closed canonical type is a type of one sort at most, which its form and the signature give, in a
signature whose names are distinct. -/

theorem Term.IsTypeOfSort.unique {sig : Signature} (hd : sig.Distinct) {v : Term 0 []}
    {s s' : Quality} {n n' : Nat} (h : v.IsTypeOfSort sig s n) (h' : v.IsTypeOfSort sig s' n') :
    s = s' ∧ n = n' := by
  cases h with
  | univ s hl hv => cases h' with
    | univ _ hl' hv' => subst hv; cases hv'; exact ⟨rfl, by omega⟩
    | inst _ _ _ hv' | equality _ hv' => subst hv; cases hv'
  | equality _ hv => cases h' with
    | equality _ hv' => subst hv; cases hv'; exact ⟨rfl, rfl⟩
    | univ _ _ hv' | inst _ _ _ hv' => subst hv; cases hv'
  | inst h hD hI hv => cases h' with
    | inst h' hD' hI' hv' =>
      subst hv
      obtain ⟨-, rfl, rfl, rfl, rfl, -⟩ := Term.inst.inj hv'
      cases hd.entry_unique h h' hD hD'
      exact ⟨rfl, rfl⟩
    | univ _ _ hv' | equality _ hv' => subst hv; cases hv'

/-- A canonical type computes to itself. -/
theorem Term.IsTypeOfSort.computes {sig : Signature} {ι : Interpretation} {v : Term 0 []}
    {s : Quality} {k : Nat} (h : v.IsTypeOfSort sig s k) : Computesι sig ι v v := by
  cases h with
  | univ _ _ hv => subst hv; exact (Whnf.sort _).computes
  | inst _ _ _ hv => subst hv; exact (Whnf.inst ..).computes
  | equality _ hv => subst hv; exact (Whnf.equality ..).computes

/-- A canonical type of a sort computes only to types of this sort. -/
theorem Term.IsTypeOfSort.of_computes {sig : Signature} {ι : Interpretation}
    (hd : sig.Distinct) {v w : Term 0 []} {s : Quality} {k : Nat} (h : v.IsTypeOfSort sig s k)
    (hw : Computesι sig ι v w) : w.IsTypeOfSort sig s k :=
  Computesι.det hd h.computes hw ▸ h

/-- A canonical type of a sort of the quality `type` computes only to such types. -/
theorem Term.IsTypeOfSort.computesToType {sig : Signature} {ι : Interpretation}
    (hd : sig.Distinct) {v : Term 0 []} {k : Nat} (h : v.IsTypeOfSort sig .type k) :
    v.ComputesToType sig ι := fun _ hv =>
  ⟨k, h.of_computes hd hv⟩

theorem UnivRel.isTypeOfSort {sig : Signature} {ι : Interpretation} {n : Nat}
    {below : LevelRel.Below n} {v : Term 0 []} {R : TermRel} (h : UnivRel sig ι n below v R) :
    v.IsTypeOfSort sig .type n := by
  cases h with
  | univ hl hk => subst hk; exact .univ _ hl rfl
  | prop hl hk => subst hk; exact .univ _ hl rfl
  | data h hI hv _ hs hn =>
    exact hs ▸ hn ▸ .inst h.1 (h.2.2 ▸ TypeDeclaration.name_mem_names h.2.1) hI hv
  | codata h hI hv _ hs hn =>
    exact hs ▸ hn ▸ .inst h.1 (h.2.2 ▸ TypeDeclaration.codata_name_mem_names h.2.1) hI hv

theorem PropRel.isTypeOfSort {sig : Signature} {ι : Interpretation} {n : Nat}
    {below : LevelRel.Below n} {v : Term 0 []} {b : Prop} (h : PropRel sig ι n below v b) :
    v.IsTypeOfSort sig .prop n := by
  cases h with
  | data h hI hv _ hs hn =>
    exact hs ▸ hn ▸ .inst h.1 (h.2.2 ▸ TypeDeclaration.name_mem_names h.2.1) hI hv
  | codata h hI hv _ hs hn =>
    exact hs ▸ hn ▸ .inst h.1 (h.2.2 ▸ TypeDeclaration.codata_name_mem_names h.2.1) hI hv
  | equalityUniv hl => exact hl ▸ .equality _ rfl
  | equalityProp hl => exact hl ▸ .equality _ rfl

theorem Signature.Distinct.inst_data_codata {sig : Signature} (hd : sig.Distinct)
    {decl₁ decl₂ : TypeDeclaration} {D₁ D₂ : Name}
    {T₁ : DataType decl₁.sorts decl₁.grades decl₁.levels decl₁.scope}
    {T₂ : CodataType decl₂.sorts decl₂.grades decl₂.levels decl₂.scope} {qs₁ qs₂ : List Quality}
    {ls₁ ls₂ : List (Level 0)} {ps₁ ps₂ : List Grade} {as₁ : InstanceArgs 0 [] decl₁.scope}
    {as₂ : InstanceArgs 0 [] decl₂.scope} (h₁ : sig.HasDataType D₁ decl₁ T₁)
    (h₂ : sig.HasCodataType D₂ decl₂ T₂)
    (hv : Term.inst D₁ qs₁ ls₁ ps₁ as₁ = Term.inst D₂ qs₂ ls₂ ps₂ as₂) : False := by
  obtain ⟨-, hD, -⟩ := Term.inst.inj hv
  subst hD
  exact hd.not_hasDataType_hasCodataType h₁ h₂

theorem UnivRel.level {sig : Signature} {ι : Interpretation} {n m : Nat} {below₁ : LevelRel.Below n}
    {below₂ : LevelRel.Below m} {v : Term 0 []} {R R' : TermRel} (hd : sig.Distinct)
    (h : UnivRel sig ι n below₁ v R) (h' : UnivRel sig ι m below₂ v R') : n = m :=
  (h.isTypeOfSort.unique hd h'.isTypeOfSort).2

theorem UnivRel.not_prop {sig : Signature} {ι : Interpretation} {n m : Nat}
    {below₁ : LevelRel.Below n} {below₂ : LevelRel.Below m} {v : Term 0 []} {R : TermRel} {b : Prop}
    (hd : sig.Distinct) (h : UnivRel sig ι n below₁ v R) (h' : PropRel sig ι m below₂ v b) :
    False :=
  nomatch (h.isTypeOfSort.unique hd h'.isTypeOfSort).1

theorem PropRel.level {sig : Signature} {ι : Interpretation} {n m : Nat} {below₁ : LevelRel.Below n}
    {below₂ : LevelRel.Below m} {v : Term 0 []} {b b' : Prop} (hd : sig.Distinct)
    (h : PropRel sig ι n below₁ v b) (h' : PropRel sig ι m below₂ v b') : n = m :=
  (h.isTypeOfSort.unique hd h'.isTypeOfSort).2

/-! ### Relations Without Position

The relation of a telescope none of whose entries has a position, or of a type at no position, is a
partial equivalence relation when the relations of the same telescope or type that it relates to
itself invert it and compose with it, which the proofs on the derivations of destructors give by
recursion. -/

/-- The relation of a telescope without position is a partial equivalence relation when its
symmetry and its transitivity with the relations of the same telescope hold. -/
theorem TelRel.isPer_of_chains {sig : Signature} {ι : Interpretation} {n : Nat}
    {below : LevelRel.Below n} {s : Quality} {ps : List Parameter} {Θ : Telescope 0 [] ps}
    {S : FieldsRel} (hΘ : TelRel sig ι n below s (fun _ => .plain) Θ S)
    (symm : ∀ (s₂ : Quality) (rs₂ : Nat → Nest NestLeaf) (S₂ : FieldsRel),
      TelRel sig ι n below s₂ rs₂ Θ S₂ →
      (∀ i, Nest.Rel (fun x y => ∀ A t u, x A t u → y A u t) (.plain : Nest NestLeaf) (rs₂ i)) →
      ∀ ts us, S ts us → S₂ us ts)
    (trans : ∀ (s₂ : Quality) (rs₂ : Nat → Nest NestLeaf) (S₂ : FieldsRel),
      TelRel sig ι n below s₂ rs₂ Θ S₂ →
      ∀ (s₃ : Quality) (rs₃ : Nat → Nest NestLeaf) (S₃ : FieldsRel),
      TelRel sig ι n below s₃ rs₃ Θ S₃ →
      (∀ i, Nest.Rel₃
        (fun x y z => (∀ A t u w, x A t u → y A u w → z A t w) ∧ ∀ A t u, x A t u → z A t u)
        (.plain : Nest NestLeaf) (rs₂ i) (rs₃ i)) →
      ∀ ts us vs, S ts us → S₂ us vs → S₃ ts vs) :
    IsPer S :=
  ⟨fun h => symm _ _ _ hΘ (fun _ => .plain) _ _ h,
    fun h h' => trans _ _ _ hΘ _ _ _ hΘ (fun _ => .plain) _ _ _ h h'⟩

/-- The relation of a type at no position is a partial equivalence relation when its symmetry and
its transitivity with the relations of the same type hold. -/
theorem NestRel.isPer_of_chains {sig : Signature} {ι : Interpretation} {n : Nat}
    {below : LevelRel.Below n} {s : Quality} {A : Term 0 []} {F : TermRel}
    (hF : NestRel sig ι n below s .plain A F)
    (symm : ∀ (s₂ : Quality) (τ₂ : Nest NestLeaf) (F₂ : TermRel),
      NestRel sig ι n below s₂ τ₂ A F₂ →
      Nest.Rel (fun x y => ∀ A t u, x A t u → y A u t) (.plain : Nest NestLeaf) τ₂ →
      ∀ t u, F t u → F₂ u t)
    (trans : ∀ (s₂ : Quality) (τ₂ : Nest NestLeaf) (F₂ : TermRel),
      NestRel sig ι n below s₂ τ₂ A F₂ →
      ∀ (s₃ : Quality) (τ₃ : Nest NestLeaf) (F₃ : TermRel),
      NestRel sig ι n below s₃ τ₃ A F₃ →
      Nest.Rel₃
        (fun x y z => (∀ A t u w, x A t u → y A u w → z A t w) ∧ ∀ A t u, x A t u → z A t u)
        (.plain : Nest NestLeaf) τ₂ τ₃ →
      ∀ t u w, F t u → F₂ u w → F₃ t w) :
    IsPer F :=
  ⟨fun h => symm _ _ _ hF .plain _ _ h, fun h h' => trans _ _ _ hF _ _ _ hF .plain _ _ _ h h'⟩

/-! ### Inversion of a Derivation

A derivation of a telescope, of destructors or of a type at a nesting is one by the clause that the
nesting, or the signature at an instance of a declared type, selects, so that the proofs on two
derivations of the same object invert the second one at the clause of the first one. -/

section Inversion

variable {sig : Signature} {ι : Interpretation} {n : Nat} {below : LevelRel.Below n}

/-- A telescope whose first entry has no position is one by `(ty_Θ,)`. -/
@[elab_as_elim]
theorem TelRel.cons_inv {s : Quality} {rs : Nat → Nest NestLeaf} {q : Grade} {p : Parameter}
    {ps : List Parameter} {A : Term 0 []} {Θ : Telescope 0 [.var] ps} {S : FieldsRel}
    {motive : (S : FieldsRel) → TelRel sig ι n below s rs (.cons q p A Θ) S → Prop}
    (h : TelRel sig ι n below s rs (.cons q p A Θ) S) (hrs : rs 0 = .plain)
    (cons : ∀ v F hA hF G hG hresp, motive _ (.cons (v := v) (F := F) hA hF G hG hresp hrs)) :
    motive S h := by
  cases h with
  | cons hA hF G hG hresp _ => exact cons _ _ hA hF G hG hresp
  | nested hrs' => exact absurd hrs hrs'

/-- A telescope whose first entry has a position is one by `(ty_Θλ)`. -/
@[elab_as_elim]
theorem TelRel.nested_inv {s : Quality} {rs : Nat → Nest NestLeaf} {q : Grade} {p : Parameter}
    {ps : List Parameter} {A : Term 0 []} {Θ : Telescope 0 [.var] ps} {S : FieldsRel}
    {motive : (S : FieldsRel) → TelRel sig ι n below s rs (.cons q p A Θ) S → Prop}
    (h : TelRel sig ι n below s rs (.cons q p A Θ) S) (hrs : rs 0 ≠ .plain)
    (nested : ∀ F hF G hG, motive _ (.nested (F := F) hrs hF G hG)) :
    motive S h := by
  cases h with
  | cons _ _ _ _ _ hrs' => exact absurd hrs' hrs
  | nested _ hF G hG => exact nested _ hF G hG

section Destructors

variable {s : Quality} {rs : Nat → Nest NestLeaf} {Γ : Scope} {d : Name} {ns : List Name}
  {ps : List Parameter} {p q ς : Grade} {Θ : Telescope 0 Γ ps} {κs : List (Universe 0)}
  {B : Term 0 (Γ.extend ps.length)} {κ : Universe 0} {ψ : ResultOwnership Grade ps.length}
  {ds : Destructors 0 (.secondOrder ps ψ :: Γ) ns} {θ : Subst 0 [] Γ} {S : ObsRel}

/-- Destructors whose first one has no position are in a sort by `(ty_d̄|)`. -/
@[elab_as_elim]
theorem DesRel.cons_inv
    {motive : (S : ObsRel) → DesRel sig ι n below s rs (.cons (d := d) p q ς Θ κs B κ ψ ds) @θ S →
      Prop}
    (h : DesRel sig ι n below s rs (.cons (d := d) p q ς Θ κs B κ ψ ds) @θ S) (hrs : rs 0 = .plain)
    (cons : ∀ SΘ hΘ F hB hF hκ hBresp G hG hresp hκB,
      motive _ (.cons (SΘ := SΘ) hΘ F hB hF hκ hBresp G hG hresp hrs hκB)) :
    motive S h := by
  cases h with
  | cons hΘ F hB hF hκ hBresp G hG hresp _ hκB => exact cons _ hΘ F hB hF hκ hBresp G hG hresp hκB
  | recursive hrs' | nested hrs' => exact nomatch hrs.symm.trans hrs'

/-- Destructors whose first one is recursive are in a sort by `(ty_d̄rec)`. -/
@[elab_as_elim]
theorem DesRel.recursive_inv
    {motive : (S : ObsRel) → DesRel sig ι n below s rs (.cons (d := d) p q ς Θ κs B κ ψ ds) @θ S →
      Prop}
    (h : DesRel sig ι n below s rs (.cons (d := d) p q ς Θ κs B κ ψ ds) @θ S)
    (hrs : ∃ Y, rs 0 = .direct Y)
    (recursive : ∀ (Y : NestLeaf) (hrs : rs 0 = .direct Y) SΘ hΘ F hF hBresp G hG,
      motive _ (.recursive (SΘ := SΘ) hrs hΘ F hF hBresp G hG)) :
    motive S h := by
  obtain ⟨Y, hY⟩ := hrs
  cases h with
  | recursive hrs hΘ F hF hBresp G hG => exact recursive _ hrs _ hΘ F hF hBresp G hG
  | cons _ _ _ _ _ _ _ _ _ hrs' _ | nested hrs' => exact nomatch hY.symm.trans hrs'

/-- Destructors whose first one is nested are in a sort by the clause of the nested destructors. -/
@[elab_as_elim]
theorem DesRel.nested_inv
    {motive : (S : ObsRel) → DesRel sig ι n below s rs (.cons (d := d) p q ς Θ κs B κ ψ ds) @θ S →
      Prop}
    (h : DesRel sig ι n below s rs (.cons (d := d) p q ς Θ κs B κ ψ ds) @θ S)
    (hrs : ∃ νs, rs 0 = .inst νs)
    (nested : ∀ (νs : List (Nest NestLeaf)) (hrs : rs 0 = .inst νs) SΘ hΘ F hF hBresp G hG,
      motive _ (.nested (SΘ := SΘ) hrs hΘ F hF hBresp G hG)) :
    motive S h := by
  obtain ⟨νs, hνs⟩ := hrs
  cases h with
  | nested hrs hΘ F hF hBresp G hG => exact nested _ hrs _ hΘ F hF hBresp G hG
  | cons _ _ _ _ _ _ _ _ _ hrs' _ | recursive hrs' => exact nomatch hνs.symm.trans hrs'

variable {mark : Name → Option NestLeaf} {ν : Nesting NestLeaf Γ}

/-- Destructors whose first result has no position at the nestings `Λ` are in a sort by
`(ty_λ|)`. -/
@[elab_as_elim]
theorem NestDesRel.cons_inv
    {motive : (S : ObsRel) →
      NestDesRel sig ι n below s mark @ν (.cons (d := d) p q ς Θ κs B κ ψ ds) @θ S → Prop}
    (h : NestDesRel sig ι n below s mark @ν (.cons (d := d) p q ς Θ κs B κ ψ ds) @θ S)
    (hν : B.nest mark (Nesting.liftN ps.length @ν) = .plain)
    (cons : ∀ SΘ hΘ F hF hκ hBresp G hG hresp hκB,
      motive _ (.cons (SΘ := SΘ) hν hΘ F hF hκ hBresp G hG hresp hκB)) :
    motive S h := by
  cases h with
  | cons _ hΘ F hF hκ hBresp G hG hresp hκB => exact cons _ hΘ F hF hκ hBresp G hG hresp hκB
  | nested hν' => exact absurd hν hν'

/-- Destructors whose first result has a position at the nestings `Λ` are in a sort by
`(ty_λ|λ)`. -/
@[elab_as_elim]
theorem NestDesRel.nested_inv
    {motive : (S : ObsRel) →
      NestDesRel sig ι n below s mark @ν (.cons (d := d) p q ς Θ κs B κ ψ ds) @θ S → Prop}
    (h : NestDesRel sig ι n below s mark @ν (.cons (d := d) p q ς Θ κs B κ ψ ds) @θ S)
    (hν : B.nest mark (Nesting.liftN ps.length @ν) ≠ .plain)
    (nested : ∀ SΘ hΘ F hF hκ hBresp G hG hκB,
      motive _ (.nested (SΘ := SΘ) hν hΘ F hF hκ hBresp G hG hκB)) :
    motive S h := by
  cases h with
  | cons hν' => exact absurd hν' hν
  | nested _ hΘ F hF hκ hBresp G hG hκB => exact nested _ hΘ F hF hκ hBresp G hG hκB

end Destructors

section Instances

variable {s : Quality} {decl : TypeDeclaration} {D : Name} {qs : List Quality}
  {ls : List (Level 0)} {ps : List Grade} {as : InstanceArgs 0 [] decl.scope}
  {νs : List (Nest NestLeaf)} {F : TermRel}

/-- An instance of a codata type of a sort of types at its nesting is one by `(ty_λD)`. -/
@[elab_as_elim]
theorem NestRel.codata_inv {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (hd : sig.Distinct) (h : sig.HasCodataType D decl T)
    (hI : decl.AsMany qs ls ps)
    (hκ : hI.sort.quality = .type)
    {motive : (F : TermRel) → NestRel sig ι n below s (.inst νs) (.inst D qs ls ps as) F → Prop}
    (hF : NestRel sig ι n below s (.inst νs) (.inst D qs ls ps as) F)
    (codata : ∀ hadm hs hn E hE hA₀ S hS hr hb hm,
      motive _ (.codata h hI rfl hadm hs hκ hn E hE hA₀ S hS hr hb hm)) :
    motive F hF := by
  cases hF with
  | data h' _ hA' | dataProp h' _ hA' => exact (hd.inst_data_codata h' h hA'.symm).elim
  | codata h' _ hA' hadm hs _ hn E hE hA₀ S hS hr hb hm =>
    obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.codataInst_unique h h' hA'
    exact codata hadm hs hn E hE hA₀ S hS hr hb hm
  | codataProp h' _ hA' _ hκ' =>
    obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.codataInst_unique h h' hA'
    exact nomatch hκ.symm.trans hκ'

/-- An instance of a codata type of a sort of propositions at its nesting is one by
`(ty_λDΩ)`. -/
@[elab_as_elim]
theorem NestRel.codataProp_inv {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (hd : sig.Distinct) (h : sig.HasCodataType D decl T)
    (hI : decl.AsMany qs ls ps)
    (hκ : hI.sort.quality = .prop)
    {motive : (F : TermRel) → NestRel sig ι n below s (.inst νs) (.inst D qs ls ps as) F → Prop}
    (hF : NestRel sig ι n below s (.inst νs) (.inst D qs ls ps as) F)
    (codataProp : ∀ hadm hn E hE hA₀ S hS hr hb hm,
      motive _ (.codataProp h hI rfl hadm hκ hn E hE hA₀ S hS hr hb hm)) :
    motive F hF := by
  cases hF with
  | data h' _ hA' | dataProp h' _ hA' => exact (hd.inst_data_codata h' h hA'.symm).elim
  | codata h' _ hA' _ _ hκ' =>
    obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.codataInst_unique h h' hA'
    exact nomatch hκ.symm.trans hκ'
  | codataProp h' _ hA' hadm _ hn E hE hA₀ S hS hr hb hm =>
    obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.codataInst_unique h h' hA'
    exact codataProp hadm hn E hE hA₀ S hS hr hb hm

/-- An instance of a data type of a sort of types at its nesting is one by the clause of the data
types. -/
@[elab_as_elim]
theorem NestRel.data_inv {T : DataType decl.sorts decl.grades decl.levels decl.scope}
    (hd : sig.Distinct) (h : sig.HasDataType D decl T)
    (hI : decl.AsMany qs ls ps)
    (hκ : hI.sort.quality = .type)
    {motive : (F : TermRel) → NestRel sig ι n below s (.inst νs) (.inst D qs ls ps as) F → Prop}
    (hF : NestRel sig ι n below s (.inst νs) (.inst D qs ls ps as) F)
    (data : ∀ hadm hs hn E hE hA₀ S hS hr hb hm,
      motive _ (.data h hI rfl hadm hs hκ hn E hE hA₀ S hS hr hb hm)) :
    motive F hF := by
  cases hF with
  | codata h' _ hA' | codataProp h' _ hA' => exact (hd.inst_data_codata h h' hA').elim
  | data h' _ hA' hadm hs _ hn E hE hA₀ S hS hr hb hm =>
    obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.dataInst_unique h h' hA'
    exact data hadm hs hn E hE hA₀ S hS hr hb hm
  | dataProp h' _ hA' _ hκ' =>
    obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.dataInst_unique h h' hA'
    exact nomatch hκ.symm.trans hκ'

/-- An instance of a data type of a sort of propositions at its nesting is one by the clause of
the data types of propositions. -/
@[elab_as_elim]
theorem NestRel.dataProp_inv {T : DataType decl.sorts decl.grades decl.levels decl.scope}
    (hd : sig.Distinct) (h : sig.HasDataType D decl T)
    (hI : decl.AsMany qs ls ps)
    (hκ : hI.sort.quality = .prop)
    {motive : (F : TermRel) → NestRel sig ι n below s (.inst νs) (.inst D qs ls ps as) F → Prop}
    (hF : NestRel sig ι n below s (.inst νs) (.inst D qs ls ps as) F)
    (dataProp : ∀ hadm hn E hE hA₀ S hS hr hb hm,
      motive _ (.dataProp h hI rfl hadm hκ hn E hE hA₀ S hS hr hb hm)) :
    motive F hF := by
  cases hF with
  | codata h' _ hA' | codataProp h' _ hA' => exact (hd.inst_data_codata h h' hA').elim
  | data h' _ hA' _ _ hκ' =>
    obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.dataInst_unique h h' hA'
    exact nomatch hκ.symm.trans hκ'
  | dataProp h' _ hA' hadm _ hn E hE hA₀ S hS hr hb hm =>
    obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.dataInst_unique h h' hA'
    exact dataProp hadm hn E hE hA₀ S hS hr hb hm

end Instances

end Inversion

/-! ### The Relations of a Level

The partial equivalence and the uniqueness are proved together, since the equality `(eq_μ)` of a
block is a partial equivalence relation by the transfer of the equalities of the fields between
relations of the recursive fields, which identifies the equalities of the fields that are not
recursive by their uniqueness.
The transfer between the relations that nestings hold compares nestings with the same positions,
`Nest.Rel` and `Nest.Rel₃`.
A chain of three asks that the third relation of a position relate the terms that the first one
relates, since the truth of a proposition nested at a position reads its relations at one term,
which a chain of two relations does not give. -/

mutual

theorem UnivRel.isPer {sig : Signature} {ι : Interpretation} {n : Nat} (hd : sig.Distinct)
    (ih : ∀ m, m < n → (levelRel sig ι m).IsPer) {v : Term 0 []} {R : TermRel} :
    UnivRel sig ι n (fun m _ => levelRel sig ι m) v R → IsPer R
  | .univ (k := k) _ hk =>
    have hL := ih k (hk ▸ Nat.lt_succ_self k)
    ⟨fun ⟨h, hr⟩ => ⟨hL.struct_isPer.symm h, fun P => have ⟨Q, h₁, h₂⟩ := hr P; ⟨Q, h₂, h₁⟩⟩,
      fun ⟨h, hr⟩ ⟨h', hr'⟩ => ⟨hL.struct_isPer.trans h h', fun P =>
        have ⟨Q₁, h₁, h₂⟩ := hr P
        have ⟨_, h₂', h₃⟩ := hr' P
        ⟨Q₁, h₁, hL.run_eq h₂' h₂ ▸ h₃⟩⟩⟩
  | .prop (k := k) _ hk =>
    have hL := ih k (hk ▸ Nat.lt_succ_self k)
    ⟨fun ⟨b₁, b₂, h₁, h₂, hb⟩ => ⟨b₂, b₁, h₂, h₁, hb.symm⟩,
      fun ⟨b₁, _, h₁, h₂, hb⟩ ⟨_, b₃, h₂', h₃, hb'⟩ =>
        ⟨b₁, b₃, h₁, h₃, hb.trans ((hL.prop_unique h₂ h₂').trans hb')⟩⟩
  | .data h hI _ _ _ _ _ hE _ _ hS hr hb hm =>
    DataType.blockRel_isPer hE.isPer hm hb
      (DataType.BlockSymm.of_restrict hE.isPer hr fun X Y hX hY hXY T hT c hc A hA ts us hs => by
        obtain ⟨ls', hI', as', rfl⟩ := hE.inst hI hA
        exact TelRel.symm_of hd ih (hS X hX T hT c hc ls' hI' as' hA) _ _ _
          (hS Y hY T hT c hc ls' hI' as' hA)
          (fun _ => Nest.map_rel₃
            (fun D A _ _ h A' hA => TermRel.computed_symm (fun v w => hXY D A' v w) (h A' hA))
            _) ts us hs)
      (DataType.BlockTrans.of_restrict hE.isPer hr
        fun X Y Z hX hY hZ hXYZ hXZ T hT c hc A hA ts us vs hs hs' => by
          obtain ⟨ls', hI', as', rfl⟩ := hE.inst hI hA
          exact TelRel.trans_of hd ih (hS X hX T hT c hc ls' hI' as' hA) _ _ _
            (hS Y hY T hT c hc ls' hI' as' hA) _ _ _ (hS Z hZ T hT c hc ls' hI' as' hA)
            (fun _ => Nest.map_rel₃ (fun D =>
              ⟨fun A _ _ _ h h' A' hA =>
                TermRel.computed_trans hd (fun u v w => hXYZ D A' u v w) (h A' hA) (h' A' hA),
                fun A _ _ h A' hA =>
                TermRel.computed_mono (fun u v => hXZ D A' u v) (h A' hA)⟩) _)
            ts us vs hs hs')
      (TypeDeclaration.dataTypes_nodup (hd.nodup h.1))
      (fun _ hT => hd.constructors_nodup ⟨h.1, hT, rfl⟩) _ _
  | .codata h hI _ _ _ _ _ hE _ _ hS hr _ hm =>
    CodataType.blockRel_isPer
      (CodataType.BlockSymm.of_restrict hE.isPer hr fun X Y hX hY hXY T hT A hA o₁ o₂ hs => by
        obtain ⟨ls', hI', as', rfl⟩ := hE.inst hI hA
        exact DesRel.symm_of hd ih (hS X hX T hT ls' hI' as' hA) _ _ _
          (hS Y hY T hT ls' hI' as' hA)
          (fun _ => Nest.map_rel₃
            (fun D A _ _ h A' hA => TermRel.computed_symm (fun v w => hXY D A' v w) (h A' hA))
            _) o₁ o₂ hs) hm
      (CodataType.BlockTrans.of_restrict hE.isPer hr
        fun X Y Z hX hY hZ hXYZ hXZ T hT A hA o₁ o₂ o₃ hs hs' => by
          obtain ⟨ls', hI', as', rfl⟩ := hE.inst hI hA
          exact DesRel.trans_of hd ih (hS X hX T hT ls' hI' as' hA) _ _ _
            (hS Y hY T hT ls' hI' as' hA) _ _ _ (hS Z hZ T hT ls' hI' as' hA)
            (fun _ => Nest.map_rel₃ (fun D =>
              ⟨fun A _ _ _ h h' A' hA =>
                TermRel.computed_trans hd (fun u v w => hXYZ D A' u v w) (h A' hA) (h' A' hA),
                fun A _ _ h A' hA =>
                TermRel.computed_mono (fun u v => hXZ D A' u v) (h A' hA)⟩) _)
            o₁ o₂ o₃ hs hs')
      (TypeDeclaration.codataTypes_nodup (hd.nodup h.1)) _ _
termination_by structural h => h

theorem DesRel.symm_of {sig : Signature} {ι : Interpretation} {n : Nat} (hd : sig.Distinct)
    (ih : ∀ m, m < n → (levelRel sig ι m).IsPer) {s₁ : Quality} {rs₁ : Nat → Nest NestLeaf}
    {Γ : Scope} {ns : List Name} {ds : Destructors 0 Γ ns} {θ : Subst 0 [] Γ} {S₁ : ObsRel} :
    DesRel sig ι n (fun m _ => levelRel sig ι m) s₁ rs₁ ds @θ S₁ →
      ∀ (s₂ : Quality) (rs₂ : Nat → Nest NestLeaf) (S₂ : ObsRel),
        DesRel sig ι n (fun m _ => levelRel sig ι m) s₂ rs₂ ds @θ S₂ →
        (∀ i, Nest.Rel (fun x y => ∀ A t u, x A t u → y A u t) (rs₁ i) (rs₂ i)) →
        ∀ o₁ o₂, S₁ o₁ o₂ → S₂ o₂ o₁
  | .nil, _, _, _, h', _ => by cases h'; exact fun _ _ _ => trivial
  | .cons (ps := ps) (SΘ := SΘ) hΘ F hB hF _ hBresp _ hG _ hrs _, _, _, _, h', hR => by
    have hSΘp := TelRel.isPer_of_chains hΘ (TelRel.symm_of hd ih hΘ) (TelRel.trans_of hd ih hΘ)
    have hEp := AbstractionRel.isPer hSΘp
      (fun ts hts => have ⟨_, hv⟩ := hB ts hts; FieldRel.isPer hd ih (hF ts hts _ hv)) hBresp
    refine DesRel.cons_inv h' ((hR 0).eq_plain.1.2 hrs) fun _ hΘ' F' _ hF' _ _ _ hG' hresp' _ => ?_
    have hSS := TelRel.congr hd ih hΘ _ _ _ hΘ' (fun _ => .plain)
    have hFF : ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms → ∀ t u,
        F ts.terms t u ↔ F' ts.terms t u := fun ts hts =>
      have ⟨_, hv⟩ := hB ts hts
      FieldRel.unique hd ih (hF ts hts _ hv) _ _ (hF' ts ((hSS _ _).1 hts) _ hv)
    have hEE := AbstractionRel.congr hSΘp hSS hFF
    exact fun o₁ o₂ ⟨h₁, h₂⟩ =>
      have hf := hEp.left h₁
      ⟨(hEE _ _).1 (hEp.symm h₁), (hresp' _ _ ((hEE _ _).1 h₁) _ _).1
        (DesRel.symm_of hd ih (hG _ hf) _ _ _ (hG' _ ((hEE _ _).1 hf)) (fun i => hR (i + 1))
          _ _ h₂)⟩
  | .recursive (SΘ := SΘ) hrs hΘ _ hF hBresp _ hG, _, _, _, h', hR => by
    have hSΘp := TelRel.isPer_of_chains hΘ (TelRel.symm_of hd ih hΘ) (TelRel.trans_of hd ih hΘ)
    refine DesRel.recursive_inv h' ((hR 0).eq_direct.1.2 ⟨_, hrs⟩)
      fun _ hrs' _ hΘ' _ hF' _ _ hG' => ?_
    have h0 := hR 0
    rw [hrs, hrs'] at h0
    cases h0 with
    | direct hr =>
      have hSS := TelRel.congr hd ih hΘ _ _ _ hΘ' (fun _ => .plain)
      exact fun o₁ o₂ ⟨h₁, h₂⟩ =>
        ⟨fun ts us hts =>
          have hts' := (hSS _ _).2 hts
          have hst := hSΘp.symm hts'
          have htt := hSΘp.left hts'
          (hF' ts ((hSS _ _).1 htt) _ _).2 (hr _ _ _
            ((hF ts htt _ _).1 ((hBresp _ _ hst _ _).1 (h₁ us ts hst)))),
          DesRel.symm_of hd ih (hG (.sort ⟨.type, .zero⟩)) _ _ _ (hG' (.sort ⟨.type, .zero⟩))
            (fun i => hR (i + 1)) _ _ h₂⟩
  | .nested (SΘ := SΘ) hrs hΘ _ hF hBresp _ hG, _, _, _, h', hR => by
    have hSΘp := TelRel.isPer_of_chains hΘ (TelRel.symm_of hd ih hΘ) (TelRel.trans_of hd ih hΘ)
    refine DesRel.nested_inv h' ((hR 0).eq_inst.1.2 ⟨_, hrs⟩) fun _ _ _ hΘ' _ hF' _ _ hG' => ?_
    have hSS := TelRel.congr hd ih hΘ _ _ _ hΘ' (fun _ => .plain)
    exact fun o₁ o₂ ⟨h₁, h₂⟩ =>
      ⟨fun ts us hts =>
        have hts' := (hSS _ _).2 hts
        have hst := hSΘp.symm hts'
        have htt := hSΘp.left hts'
        NestRel.symm_of hd ih (hF ts htt) _ _ _ (hF' ts ((hSS _ _).1 htt)) (hR 0) _ _
          ((hBresp _ _ hst _ _).1 (h₁ us ts hst)),
        DesRel.symm_of hd ih (hG (.sort ⟨.type, .zero⟩)) _ _ _ (hG' (.sort ⟨.type, .zero⟩))
          (fun i => hR (i + 1)) _ _ h₂⟩
termination_by structural h _ _ _ _ _ => h

theorem DesRel.trans_of {sig : Signature} {ι : Interpretation} {n : Nat} (hd : sig.Distinct)
    (ih : ∀ m, m < n → (levelRel sig ι m).IsPer) {s₁ : Quality} {rs₁ : Nat → Nest NestLeaf}
    {Γ : Scope} {ns : List Name} {ds : Destructors 0 Γ ns} {θ : Subst 0 [] Γ} {S₁ : ObsRel} :
    DesRel sig ι n (fun m _ => levelRel sig ι m) s₁ rs₁ ds @θ S₁ →
      ∀ (s₂ : Quality) (rs₂ : Nat → Nest NestLeaf) (S₂ : ObsRel),
        DesRel sig ι n (fun m _ => levelRel sig ι m) s₂ rs₂ ds @θ S₂ →
      ∀ (s₃ : Quality) (rs₃ : Nat → Nest NestLeaf) (S₃ : ObsRel),
        DesRel sig ι n (fun m _ => levelRel sig ι m) s₃ rs₃ ds @θ S₃ →
        (∀ i, Nest.Rel₃
          (fun x y z => (∀ A t u w, x A t u → y A u w → z A t w) ∧ ∀ A t u, x A t u → z A t u)
          (rs₁ i) (rs₂ i) (rs₃ i)) →
        ∀ o₁ o₂ o₃, S₁ o₁ o₂ → S₂ o₂ o₃ → S₃ o₁ o₃
  | .nil, _, _, _, h', _, _, _, h'', _ => by
    cases h'; cases h''; exact fun _ _ _ _ _ => trivial
  | .cons (ps := ps) (SΘ := SΘ) hΘ F hB hF _ hBresp _ hG _ hrs _, _, _, _, h', _, _, _, h'',
      hR => by
    have hSΘp := TelRel.isPer_of_chains hΘ (TelRel.symm_of hd ih hΘ) (TelRel.trans_of hd ih hΘ)
    have hEp := AbstractionRel.isPer hSΘp
      (fun ts hts => have ⟨_, hv⟩ := hB ts hts; FieldRel.isPer hd ih (hF ts hts _ hv)) hBresp
    refine DesRel.cons_inv h' ((hR 0).eq_plain.1.2 hrs) fun _ hΘ' F' _ hF' _ _ _ hG' hresp' _ => ?_
    refine DesRel.cons_inv h'' ((hR 0).eq_plain.2.2 hrs) fun _ hΘ'' F'' _ hF'' _ _ _ hG'' _ _ => ?_
    have hSS' := TelRel.congr hd ih hΘ _ _ _ hΘ' (fun _ => .plain)
    have hSS'' := TelRel.congr hd ih hΘ _ _ _ hΘ'' (fun _ => .plain)
    have hFF' : ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms → ∀ t u,
        F ts.terms t u ↔ F' ts.terms t u := fun ts hts =>
      have ⟨_, hv⟩ := hB ts hts
      FieldRel.unique hd ih (hF ts hts _ hv) _ _ (hF' ts ((hSS' _ _).1 hts) _ hv)
    have hFF'' : ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms → ∀ t u,
        F ts.terms t u ↔ F'' ts.terms t u := fun ts hts =>
      have ⟨_, hv⟩ := hB ts hts
      FieldRel.unique hd ih (hF ts hts _ hv) _ _ (hF'' ts ((hSS'' _ _).1 hts) _ hv)
    have hEE' := AbstractionRel.congr hSΘp hSS' hFF'
    have hEE'' := AbstractionRel.congr hSΘp hSS'' hFF''
    exact fun o₁ o₂ o₃ ⟨h₁, h₂⟩ ⟨h₁', h₂'⟩ =>
      have hf := hEp.left h₁
      ⟨(hEE'' _ _).1 (hEp.trans h₁ ((hEE' _ _).2 h₁')),
        DesRel.trans_of hd ih (hG _ hf) _ _ _ (hG' _ ((hEE' _ _).1 hf)) _ _ _
          (hG'' _ ((hEE'' _ _).1 hf)) (fun i => hR (i + 1)) _ _ _ h₂
          ((hresp' _ _ ((hEE' _ _).1 h₁) _ _).2 h₂')⟩
  | .recursive (SΘ := SΘ) hrs hΘ _ hF _ _ hG, _, _, _, h', _, _, _, h'', hR => by
    have hSΘp := TelRel.isPer_of_chains hΘ (TelRel.symm_of hd ih hΘ) (TelRel.trans_of hd ih hΘ)
    refine DesRel.recursive_inv h' ((hR 0).eq_direct.1.2 ⟨_, hrs⟩)
      fun _ hrs' _ hΘ' _ hF' hBresp' _ hG' => ?_
    refine DesRel.recursive_inv h'' ((hR 0).eq_direct.2.2 ⟨_, hrs⟩)
      fun _ hrs'' _ hΘ'' _ hF'' _ _ hG'' => ?_
    have h0 := hR 0
    rw [hrs, hrs', hrs''] at h0
    cases h0 with
    | direct hr =>
      have hSS' := TelRel.congr hd ih hΘ _ _ _ hΘ' (fun _ => .plain)
      have hSS'' := TelRel.congr hd ih hΘ _ _ _ hΘ'' (fun _ => .plain)
      exact fun o₁ o₂ o₃ ⟨h₁, h₂⟩ ⟨h₁', h₂'⟩ =>
        ⟨fun ts us hts =>
          have hts' := (hSS'' _ _).2 hts
          have hus := hSΘp.right hts'
          have htt := hSΘp.left hts'
          (hF'' ts ((hSS'' _ _).1 htt) _ _).2 (hr.1 _ _ _ _
            ((hF ts htt _ _).1 (h₁ ts us hts'))
            ((hF' ts ((hSS' _ _).1 htt) _ _).1
              ((hBresp' _ _ ((hSS' _ _).1 hts') _ _).2 (h₁' us us ((hSS' _ _).1 hus))))),
          DesRel.trans_of hd ih (hG (.sort ⟨.type, .zero⟩)) _ _ _ (hG' (.sort ⟨.type, .zero⟩))
            _ _ _ (hG'' (.sort ⟨.type, .zero⟩)) (fun i => hR (i + 1)) _ _ _ h₂ h₂'⟩
  | .nested (SΘ := SΘ) hrs hΘ _ hF _ _ hG, _, _, _, h', _, _, _, h'', hR => by
    have hSΘp := TelRel.isPer_of_chains hΘ (TelRel.symm_of hd ih hΘ) (TelRel.trans_of hd ih hΘ)
    refine DesRel.nested_inv h' ((hR 0).eq_inst.1.2 ⟨_, hrs⟩)
      fun _ _ _ hΘ' _ hF' hBresp' _ hG' => ?_
    refine DesRel.nested_inv h'' ((hR 0).eq_inst.2.2 ⟨_, hrs⟩)
      fun _ _ _ hΘ'' _ hF'' _ _ hG'' => ?_
    have hSS' := TelRel.congr hd ih hΘ _ _ _ hΘ' (fun _ => .plain)
    have hSS'' := TelRel.congr hd ih hΘ _ _ _ hΘ'' (fun _ => .plain)
    exact fun o₁ o₂ o₃ ⟨h₁, h₂⟩ ⟨h₁', h₂'⟩ =>
      ⟨fun ts us hts =>
        have hts' := (hSS'' _ _).2 hts
        have hus := hSΘp.right hts'
        have htt := hSΘp.left hts'
        NestRel.trans_of hd ih (hF ts htt) _ _ _ (hF' ts ((hSS' _ _).1 htt)) _ _ _
          (hF'' ts ((hSS'' _ _).1 htt)) (hR 0) _ _ _ (h₁ ts us hts')
          ((hBresp' _ _ ((hSS' _ _).1 hts') _ _).2 (h₁' us us ((hSS' _ _).1 hus))),
        DesRel.trans_of hd ih (hG (.sort ⟨.type, .zero⟩)) _ _ _ (hG' (.sort ⟨.type, .zero⟩))
          _ _ _ (hG'' (.sort ⟨.type, .zero⟩)) (fun i => hR (i + 1)) _ _ _ h₂ h₂'⟩
termination_by structural h _ _ _ _ _ _ _ _ _ => h

theorem DesRel.congr {sig : Signature} {ι : Interpretation} {n : Nat} (hd : sig.Distinct)
    (ih : ∀ m, m < n → (levelRel sig ι m).IsPer) {s₁ : Quality} {rs₁ : Nat → Nest NestLeaf}
    {Γ : Scope} {ns : List Name} {ds : Destructors 0 Γ ns} {θ : Subst 0 [] Γ} {S₁ : ObsRel} :
    DesRel sig ι n (fun m _ => levelRel sig ι m) s₁ rs₁ ds @θ S₁ →
      ∀ (s₂ : Quality) (rs₂ : Nat → Nest NestLeaf) (S₂ : ObsRel),
        DesRel sig ι n (fun m _ => levelRel sig ι m) s₂ rs₂ ds @θ S₂ →
        (∀ i, Nest.Rel (fun x y => ∀ A t u, x A t u ↔ y A t u) (rs₁ i) (rs₂ i)) →
        ∀ o₁ o₂, S₁ o₁ o₂ ↔ S₂ o₁ o₂
  | .nil, _, _, _, h', _ => by cases h'; exact fun _ _ => .rfl
  | .cons (ps := ps) (SΘ := SΘ) hΘ F hB hF _ hBresp _ hG _ hrs _, _, _, _, h', hR => by
    have hSΘp := TelRel.isPer_of_chains hΘ (TelRel.symm_of hd ih hΘ) (TelRel.trans_of hd ih hΘ)
    have hEp := AbstractionRel.isPer hSΘp
      (fun ts hts => have ⟨_, hv⟩ := hB ts hts; FieldRel.isPer hd ih (hF ts hts _ hv)) hBresp
    refine DesRel.cons_inv h' ((hR 0).eq_plain.1.2 hrs) fun _ hΘ' F' _ hF' _ _ _ hG' _ _ => ?_
    have hSS := TelRel.congr hd ih hΘ _ _ _ hΘ' (fun _ => .plain)
    have hFF : ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms → ∀ t u,
        F ts.terms t u ↔ F' ts.terms t u := fun ts hts =>
      have ⟨_, hv⟩ := hB ts hts
      FieldRel.unique hd ih (hF ts hts _ hv) _ _ (hF' ts ((hSS _ _).1 hts) _ hv)
    have hEE := AbstractionRel.congr hSΘp hSS hFF
    exact ObsRel.cons_congr hEp hEE fun f hf =>
      DesRel.congr hd ih (hG f hf) _ _ _ (hG' f ((hEE f f).1 hf)) (fun i => hR (i + 1))
  | .recursive (SΘ := SΘ) hrs hΘ _ hF _ _ hG, _, _, _, h', hR => by
    have hSΘp := TelRel.isPer_of_chains hΘ (TelRel.symm_of hd ih hΘ) (TelRel.trans_of hd ih hΘ)
    refine DesRel.recursive_inv h' ((hR 0).eq_direct.1.2 ⟨_, hrs⟩)
      fun _ hrs' _ hΘ' _ hF' _ _ hG' => ?_
    have h0 := hR 0
    rw [hrs, hrs'] at h0
    cases h0 with
    | direct hr =>
      have hSS := TelRel.congr hd ih hΘ _ _ _ hΘ' (fun _ => .plain)
      have hGG := DesRel.congr hd ih (hG (.sort ⟨.type, .zero⟩)) _ _ _
        (hG' (.sort ⟨.type, .zero⟩)) (fun i => hR (i + 1))
      exact fun o₁ o₂ =>
        and_congr (AbstractionRel.congr hSΘp hSS (fun ts hts _ _ =>
          (hF ts hts _ _).trans ((hr _ _ _).trans (hF' ts ((hSS _ _).1 hts) _ _).symm)) _ _)
          (hGG o₁ o₂)
  | .nested (SΘ := SΘ) hrs hΘ _ hF _ _ hG, _, _, _, h', hR => by
    have hSΘp := TelRel.isPer_of_chains hΘ (TelRel.symm_of hd ih hΘ) (TelRel.trans_of hd ih hΘ)
    refine DesRel.nested_inv h' ((hR 0).eq_inst.1.2 ⟨_, hrs⟩) fun _ _ _ hΘ' _ hF' _ _ hG' => ?_
    have hSS := TelRel.congr hd ih hΘ _ _ _ hΘ' (fun _ => .plain)
    have hGG := DesRel.congr hd ih (hG (.sort ⟨.type, .zero⟩)) _ _ _
      (hG' (.sort ⟨.type, .zero⟩)) (fun i => hR (i + 1))
    exact fun o₁ o₂ =>
      and_congr (AbstractionRel.congr hSΘp hSS (fun ts hts =>
        NestRel.congr hd ih (hF ts hts) _ _ _ (hF' ts ((hSS _ _).1 hts)) (hR 0)) _ _)
        (hGG o₁ o₂)
termination_by structural h _ _ _ _ _ => h

theorem DesRel.mono {sig : Signature} {ι : Interpretation} {n : Nat} (hd : sig.Distinct)
    (ih : ∀ m, m < n → (levelRel sig ι m).IsPer) {s₁ : Quality} {rs₁ : Nat → Nest NestLeaf}
    {Γ : Scope} {ns : List Name} {ds : Destructors 0 Γ ns} {θ : Subst 0 [] Γ} {S₁ : ObsRel} :
    DesRel sig ι n (fun m _ => levelRel sig ι m) s₁ rs₁ ds @θ S₁ →
      ∀ (s₂ : Quality) (rs₂ : Nat → Nest NestLeaf) (S₂ : ObsRel),
        DesRel sig ι n (fun m _ => levelRel sig ι m) s₂ rs₂ ds @θ S₂ →
        (∀ i, Nest.Rel (fun x y => ∀ A t u, x A t u → y A t u) (rs₁ i) (rs₂ i)) →
        ∀ o₁ o₂, S₁ o₁ o₂ → S₂ o₁ o₂
  | .nil, _, _, _, h', _ => by cases h'; exact fun _ _ _ => trivial
  | .cons (ps := ps) (SΘ := SΘ) hΘ F hB hF _ hBresp _ hG _ hrs _, _, _, _, h', hR => by
    have hSΘp := TelRel.isPer_of_chains hΘ (TelRel.symm_of hd ih hΘ) (TelRel.trans_of hd ih hΘ)
    have hEp := AbstractionRel.isPer hSΘp
      (fun ts hts => have ⟨_, hv⟩ := hB ts hts; FieldRel.isPer hd ih (hF ts hts _ hv)) hBresp
    refine DesRel.cons_inv h' ((hR 0).eq_plain.1.2 hrs) fun _ hΘ' F' _ hF' _ _ _ hG' _ _ => ?_
    have hSS := TelRel.congr hd ih hΘ _ _ _ hΘ' (fun _ => .plain)
    have hFF : ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms → ∀ t u,
        F ts.terms t u ↔ F' ts.terms t u := fun ts hts =>
      have ⟨_, hv⟩ := hB ts hts
      FieldRel.unique hd ih (hF ts hts _ hv) _ _ (hF' ts ((hSS _ _).1 hts) _ hv)
    have hEE := AbstractionRel.congr hSΘp hSS hFF
    exact fun o₁ o₂ ⟨h₁, h₂⟩ =>
      have hf := hEp.left h₁
      ⟨(hEE _ _).1 h₁, DesRel.mono hd ih (hG _ hf) _ _ _ (hG' _ ((hEE _ _).1 hf))
        (fun i => hR (i + 1)) _ _ h₂⟩
  | .recursive (SΘ := SΘ) hrs hΘ _ hF _ _ hG, _, _, _, h', hR => by
    have hSΘp := TelRel.isPer_of_chains hΘ (TelRel.symm_of hd ih hΘ) (TelRel.trans_of hd ih hΘ)
    refine DesRel.recursive_inv h' ((hR 0).eq_direct.1.2 ⟨_, hrs⟩)
      fun _ hrs' _ hΘ' _ hF' _ _ hG' => ?_
    have h0 := hR 0
    rw [hrs, hrs'] at h0
    cases h0 with
    | direct hr =>
      have hSS := TelRel.congr hd ih hΘ _ _ _ hΘ' (fun _ => .plain)
      exact fun o₁ o₂ ⟨h₁, h₂⟩ =>
        ⟨fun ts us hts =>
          have hts' := (hSS _ _).2 hts
          have htt := hSΘp.left hts'
          (hF' ts ((hSS _ _).1 htt) _ _).2 (hr _ _ _ ((hF ts htt _ _).1 (h₁ ts us hts'))),
        DesRel.mono hd ih (hG (.sort ⟨.type, .zero⟩)) _ _ _ (hG' (.sort ⟨.type, .zero⟩))
          (fun i => hR (i + 1)) _ _ h₂⟩
  | .nested (SΘ := SΘ) hrs hΘ _ hF _ _ hG, _, _, _, h', hR => by
    have hSΘp := TelRel.isPer_of_chains hΘ (TelRel.symm_of hd ih hΘ) (TelRel.trans_of hd ih hΘ)
    refine DesRel.nested_inv h' ((hR 0).eq_inst.1.2 ⟨_, hrs⟩) fun _ _ _ hΘ' _ hF' _ _ hG' => ?_
    have hSS := TelRel.congr hd ih hΘ _ _ _ hΘ' (fun _ => .plain)
    exact fun o₁ o₂ ⟨h₁, h₂⟩ =>
      ⟨fun ts us hts =>
        have hts' := (hSS _ _).2 hts
        have htt := hSΘp.left hts'
        NestRel.mono hd ih (hF ts htt) _ _ _ (hF' ts ((hSS _ _).1 htt)) (hR 0) _ _
          (h₁ ts us hts'),
        DesRel.mono hd ih (hG (.sort ⟨.type, .zero⟩)) _ _ _ (hG' (.sort ⟨.type, .zero⟩))
          (fun i => hR (i + 1)) _ _ h₂⟩
termination_by structural h _ _ _ _ _ => h

/-- A type of a sort that the sort of a quality bounds is one of a sort that the sort of a quality
above it, at the same level, bounds. -/
theorem FieldRel.qualityLe {sig : Signature} {ι : Interpretation} {n : Nat}
    {below : LevelRel.Below n} {s₁ s₂ : Quality} (hs : s₁ ≤ s₂) {v : Term 0 []} {F : TermRel} :
    FieldRel sig ι n below s₁ v F → FieldRel sig ι n below s₂ v F
  | .univ h₁ h => .univ (by cases s₂ <;> simp_all [LE.le, Quality.Le]) h
  | .univBelow h₁ m hm h => .univBelow (by cases s₂ <;> simp_all [LE.le, Quality.Le]) m hm h
  | .prop h => .prop h
  | .propBelow m hm h => .propBelow m hm h

/-- A type without position of a sort that the sort of a quality bounds is one of a sort that the
sort of a quality above it, at the same level, bounds. -/
theorem NestRel.qualityLe {sig : Signature} {ι : Interpretation} {n : Nat}
    {below : LevelRel.Below n} {s₁ s₂ : Quality} (hs : s₁ ≤ s₂) {A : Term 0 []} {F : TermRel} :
    NestRel sig ι n below s₁ .plain A F → NestRel sig ι n below s₂ .plain A F
  | .plain hA hF => .plain hA (hF.qualityLe hs)

/-- An instance of a sort that the sort of a quality bounds is, at a nesting, one of a sort that the
sort of a quality above it, at the same level, bounds. -/
theorem NestRel.inst_qualityLe {sig : Signature} {ι : Interpretation}
    {n : Nat} {below : LevelRel.Below n} {s₁ s₂ : Quality}
    (hs : s₁ ≤ s₂) {νs : List (Nest NestLeaf)} {A : Term 0 []} {F : TermRel} :
    NestRel sig ι n below s₁ (.inst νs) A F → NestRel sig ι n below s₂ (.inst νs) A F
  | .codata h hI hA hadm hq hκ hn E hE hA₀ S hS hr hb hm =>
    .codata h hI hA hadm (Quality.eq_type_of_le (hq ▸ hs)) hκ hn E hE hA₀ S hS hr hb hm
  | .codataProp h hI hA hadm hκ hn E hE hA₀ S hS hr hb hm =>
    .codataProp h hI hA hadm hκ hn E hE hA₀ S hS hr hb hm
  | .data h hI hA hadm hq hκ hn E hE hA₀ S hS hr hb hm =>
    .data h hI hA hadm (Quality.eq_type_of_le (hq ▸ hs)) hκ hn E hE hA₀ S hS hr hb hm
  | .dataProp h hI hA hadm hκ hn E hE hA₀ S hS hr hb hm =>
    .dataProp h hI hA hadm hκ hn E hE hA₀ S hS hr hb hm

theorem FieldRel.isPer {sig : Signature} {ι : Interpretation} {n : Nat} (hd : sig.Distinct)
    (ih : ∀ m, m < n → (levelRel sig ι m).IsPer) {s : Quality} {v : Term 0 []} {F : TermRel} :
    FieldRel sig ι n (fun m _ => levelRel sig ι m) s v F → IsPer F
  | .univ _ h => TermRel.computed_isPer hd (UnivRel.isPer hd ih h)
  | .univBelow _ m hm h => TermRel.computed_isPer hd ((ih m hm).univ_isPer h)
  | .prop _ => ⟨id, fun h _ => h⟩
  | .propBelow _ _ _ => ⟨id, fun h _ => h⟩
termination_by structural h => h

theorem TelRel.mono {sig : Signature} {ι : Interpretation} {n : Nat} (hd : sig.Distinct)
    (ih : ∀ m, m < n → (levelRel sig ι m).IsPer) {s₁ : Quality}
    {rs₁ : Nat → Nest NestLeaf} {ps : List Parameter} {Θ : Telescope 0 [] ps}
    {S₁ : FieldsRel} :
    TelRel sig ι n (fun m _ => levelRel sig ι m) s₁ rs₁ Θ S₁ →
      ∀ (s₂ : Quality) (rs₂ : Nat → Nest NestLeaf) (S₂ : FieldsRel),
        TelRel sig ι n (fun m _ => levelRel sig ι m) s₂ rs₂ Θ S₂ →
        (∀ i, Nest.Rel (fun x y => ∀ A t u, x A t u → y A t u) (rs₁ i) (rs₂ i)) →
        ∀ ts us, S₁ ts us → S₂ ts us
  | .nil, _, _, _, h', _ => by cases h'; exact fun _ _ h => h
  | .cons hA hF _ hG hresp hrs, _, _, _, h', hR => by
    have hFp := FieldRel.isPer hd ih hF
    refine TelRel.cons_inv h' ((hR 0).eq_plain.1.2 hrs) fun _ _ hA' hF' _ hG' _ => ?_
    cases Computesι.det hd hA hA'
    have hFF := FieldRel.unique hd ih hF _ _ hF'
    refine FieldsRel.cons_mono (fun t u h => (hFF t u).1 h) fun t u htu ts us hg => ?_
    have htt := hFp.left htu
    exact TelRel.mono hd ih (hG t htt) _ _ _ (hG' t ((hFF t t).1 htt)) (fun i => hR (i + 1))
      ts us hg
  | .nested hrs hF _ hG, _, _, _, h', hR => by
    refine TelRel.nested_inv h' (mt (hR 0).eq_plain.1.1 hrs) fun _ hF' _ hG' => ?_
    exact FieldsRel.cons_mono (NestRel.mono hd ih hF _ _ _ hF' (hR 0)) fun t _ _ ts us hg =>
      TelRel.mono hd ih (hG t) _ _ _ (hG' t) (fun i => hR (i + 1)) ts us hg
termination_by structural h _ _ _ _ _ => h

theorem TelRel.symm_of {sig : Signature} {ι : Interpretation} {n : Nat} (hd : sig.Distinct)
    (ih : ∀ m, m < n → (levelRel sig ι m).IsPer) {s₁ : Quality}
    {rs₁ : Nat → Nest NestLeaf} {ps : List Parameter} {Θ : Telescope 0 [] ps}
    {S₁ : FieldsRel} :
    TelRel sig ι n (fun m _ => levelRel sig ι m) s₁ rs₁ Θ S₁ →
      ∀ (s₂ : Quality) (rs₂ : Nat → Nest NestLeaf) (S₂ : FieldsRel),
        TelRel sig ι n (fun m _ => levelRel sig ι m) s₂ rs₂ Θ S₂ →
        (∀ i, Nest.Rel (fun x y => ∀ A t u, x A t u → y A u t) (rs₁ i) (rs₂ i)) →
        ∀ ts us, S₁ ts us → S₂ us ts
  | .nil, _, _, _, h', _ => by cases h'; exact fun _ _ h => FieldsRel.nil_isPer.symm h
  | .cons hA hF _ hG hresp hrs, _, _, _, h', hR => by
    have hFp := FieldRel.isPer hd ih hF
    refine TelRel.cons_inv h' ((hR 0).eq_plain.1.2 hrs) fun _ _ hA' hF' _ hG' _ => ?_
    cases Computesι.det hd hA hA'
    have hFF := FieldRel.unique hd ih hF _ _ hF'
    refine FieldsRel.cons_symm (fun t u h => (hFF u t).1 (hFp.symm h)) fun t u htu ts us hg => ?_
    have huu := hFp.right htu
    exact TelRel.symm_of hd ih (hG u huu) _ _ _ (hG' u ((hFF u u).1 huu)) (fun i => hR (i + 1))
      ts us ((hresp t u htu ts us).1 hg)
  | .nested hrs hF _ hG, _, _, _, h', hR => by
    refine TelRel.nested_inv h' (mt (hR 0).eq_plain.1.1 hrs) fun _ hF' _ hG' => ?_
    exact FieldsRel.cons_symm (NestRel.symm_of hd ih hF _ _ _ hF' (hR 0)) fun _ u _ ts us hg =>
      TelRel.symm_of hd ih (hG u) _ _ _ (hG' u) (fun i => hR (i + 1)) ts us hg
termination_by structural h _ _ _ _ _ => h

theorem TelRel.trans_of {sig : Signature} {ι : Interpretation} {n : Nat} (hd : sig.Distinct)
    (ih : ∀ m, m < n → (levelRel sig ι m).IsPer) {s₁ : Quality}
    {rs₁ : Nat → Nest NestLeaf} {ps : List Parameter} {Θ : Telescope 0 [] ps}
    {S₁ : FieldsRel} :
    TelRel sig ι n (fun m _ => levelRel sig ι m) s₁ rs₁ Θ S₁ →
      ∀ (s₂ : Quality) (rs₂ : Nat → Nest NestLeaf) (S₂ : FieldsRel),
        TelRel sig ι n (fun m _ => levelRel sig ι m) s₂ rs₂ Θ S₂ →
      ∀ (s₃ : Quality) (rs₃ : Nat → Nest NestLeaf) (S₃ : FieldsRel),
        TelRel sig ι n (fun m _ => levelRel sig ι m) s₃ rs₃ Θ S₃ →
        (∀ i, Nest.Rel₃
          (fun x y z => (∀ A t u w, x A t u → y A u w → z A t w) ∧ ∀ A t u, x A t u → z A t u)
          (rs₁ i) (rs₂ i) (rs₃ i)) →
        ∀ ts us vs, S₁ ts us → S₂ us vs → S₃ ts vs
  | .nil, _, _, _, h', _, _, _, h'', _ => by
    cases h'; cases h''; exact fun _ _ _ h h' => FieldsRel.nil_isPer.trans h h'
  | .cons hA hF _ hG _ hrs, _, _, _, h', _, _, _, h'', hR => by
    have hFp := FieldRel.isPer hd ih hF
    refine TelRel.cons_inv h' ((hR 0).eq_plain.1.2 hrs) fun _ _ hA' hF' _ hG' hresp' => ?_
    refine TelRel.cons_inv h'' ((hR 0).eq_plain.2.2 hrs) fun _ _ hA'' hF'' _ hG'' _ => ?_
    cases Computesι.det hd hA hA'
    cases Computesι.det hd hA hA''
    have hFF' := FieldRel.unique hd ih hF _ _ hF'
    have hFF'' := FieldRel.unique hd ih hF _ _ hF''
    refine FieldsRel.cons_trans
      (fun t u w h₁ h₂ => (hFF'' t w).1 (hFp.trans h₁ ((hFF' u w).2 h₂)))
      fun t u w htu huw ts us vs hg hg' => ?_
    have htt := hFp.left htu
    exact TelRel.trans_of hd ih (hG t htt) _ _ _ (hG' t ((hFF' t t).1 htt)) _ _ _
      (hG'' t ((hFF'' t t).1 htt)) (fun i => hR (i + 1)) ts us vs hg
      ((hresp' t u ((hFF' t u).1 htu) us vs).2 hg')
  | .nested hrs hF _ hG, _, _, _, h', _, _, _, h'', hR => by
    refine TelRel.nested_inv h' (mt (hR 0).eq_plain.1.1 hrs) fun _ hF' _ hG' => ?_
    refine TelRel.nested_inv h'' (mt (hR 0).eq_plain.2.1 hrs) fun _ hF'' _ hG'' => ?_
    exact FieldsRel.cons_trans (NestRel.trans_of hd ih hF _ _ _ hF' _ _ _ hF'' (hR 0))
      fun t _ _ _ _ ts us vs hg hg' =>
        TelRel.trans_of hd ih (hG t) _ _ _ (hG' t) _ _ _ (hG'' t) (fun i => hR (i + 1))
          ts us vs hg hg'
termination_by structural h _ _ _ _ _ _ _ _ _ => h

theorem TelRel.congr {sig : Signature} {ι : Interpretation} {n : Nat} (hd : sig.Distinct)
    (ih : ∀ m, m < n → (levelRel sig ι m).IsPer) {s₁ : Quality}
    {rs₁ : Nat → Nest NestLeaf} {ps : List Parameter} {Θ : Telescope 0 [] ps}
    {S₁ : FieldsRel} :
    TelRel sig ι n (fun m _ => levelRel sig ι m) s₁ rs₁ Θ S₁ →
      ∀ (s₂ : Quality) (rs₂ : Nat → Nest NestLeaf) (S₂ : FieldsRel),
        TelRel sig ι n (fun m _ => levelRel sig ι m) s₂ rs₂ Θ S₂ →
        (∀ i, Nest.Rel (fun x y => ∀ A t u, x A t u ↔ y A t u) (rs₁ i) (rs₂ i)) →
        ∀ ts us, S₁ ts us ↔ S₂ ts us
  | .nil, _, _, _, h', _ => by cases h'; exact fun _ _ => .rfl
  | .cons hA hF _ hG _ hrs, _, _, _, h', hR => by
    have hFp := FieldRel.isPer hd ih hF
    refine TelRel.cons_inv h' ((hR 0).eq_plain.1.2 hrs) fun _ _ hA' hF' _ hG' _ => ?_
    cases Computesι.det hd hA hA'
    have hFF := FieldRel.unique hd ih hF _ _ hF'
    exact FieldsRel.cons_congr hFp hFF fun a ha =>
      TelRel.congr hd ih (hG a ha) _ _ _ (hG' a ((hFF a a).1 ha)) (fun i => hR (i + 1))
  | .nested hrs hF _ hG, _, _, _, h', hR => by
    refine TelRel.nested_inv h' (mt (hR 0).eq_plain.1.1 hrs) fun _ hF' _ hG' => ?_
    have hFF := NestRel.congr hd ih hF _ _ _ hF' (hR 0)
    have hGG := TelRel.congr hd ih (hG (.sort ⟨.type, .zero⟩)) _ _ _ (hG' (.sort ⟨.type, .zero⟩))
      (fun i => hR (i + 1))
    intro ts us
    match ts, us with
    | .nil, _ => exact .rfl
    | .cons _ _, .nil => exact .rfl
    | .cons t ts, .cons u us => exact and_congr (hFF t u) (hGG ts us)
termination_by structural h _ _ _ _ _ => h

theorem UnivRel.unique {sig : Signature} {ι : Interpretation} {n : Nat} (hd : sig.Distinct)
    (ih : ∀ m, m < n → (levelRel sig ι m).IsPer) {v : Term 0 []} {R : TermRel} :
    UnivRel sig ι n (fun m _ => levelRel sig ι m) v R →
      ∀ (R' : TermRel), UnivRel sig ι n (fun m _ => levelRel sig ι m) v R' →
        ∀ t u, R t u ↔ R' t u
  | .univ hl _, _, h' => by
    cases h' with
    | univ hl' _ => subst hl; subst hl'; exact fun _ _ => .rfl
    | data _ _ hv => cases hv
    | codata _ _ hv => cases hv
  | .prop hl _, _, h' => by
    cases h' with
    | prop hl' _ => subst hl; subst hl'; exact fun _ _ => .rfl
    | data _ _ hv => cases hv
    | codata _ _ hv => cases hv
  | .data h hI hv _ _ _ _ hE hv₀ _ hS _ hb hm, _, h' => by
    cases h' with
    | univ => cases hv
    | prop => cases hv
    | data h' _ hv' _ _ _ _ hE' hv₀' _ hS' _ hb' hm' =>
      subst hv
      obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.dataInst_unique h h' hv'
      exact DataType.blockRel_iff hE.isPer hE'.isPer hm hm' hb hb'
        (fun X hX hX' T hT c hc A hA hA' ts us => by
          obtain ⟨ls', hI', as', rfl⟩ := hE.inst hI hA
          exact TelRel.congr hd ih (hS X hX T hT c hc ls' hI' as' hA) _ _ _
            (hS' X hX' T hT c hc ls' hI' as' hA') (fun _ => Nest.rel₃_refl (fun _ _ _ _ => .rfl) _)
            ts us)
        hv₀ hv₀'
    | codata h' _ hv' => subst hv; exact (hd.inst_data_codata h h' hv').elim
  | .codata h hI hv _ _ _ _ hE hv₀ _ hS _ hb hm, _, h' => by
    cases h' with
    | univ => cases hv
    | prop => cases hv
    | data h' _ hv' => subst hv; exact (hd.inst_data_codata h' h hv'.symm).elim
    | codata h' _ hv' _ _ _ _ hE' hv₀' _ hS' _ hb' hm' =>
      subst hv
      obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.codataInst_unique h h' hv'
      exact CodataType.blockRel_iff hE.isPer hE'.isPer hm hm' hb hb'
        (fun X hX hX' T hT A hA hA' o₁ o₂ => by
          obtain ⟨ls', hI', as', rfl⟩ := hE.inst hI hA
          exact DesRel.congr hd ih (hS X hX T hT ls' hI' as' hA) _ _ _
            (hS' X hX' T hT ls' hI' as' hA') (fun _ => Nest.rel₃_refl (fun _ _ _ _ => .rfl) _)
            o₁ o₂)
        hv₀ hv₀'
termination_by structural h _ _ => h

theorem PropRel.unique {sig : Signature} {ι : Interpretation} {n : Nat} (hd : sig.Distinct)
    (ih : ∀ m, m < n → (levelRel sig ι m).IsPer) {v : Term 0 []} {b : Prop} :
    PropRel sig ι n (fun m _ => levelRel sig ι m) v b →
      ∀ (b' : Prop), PropRel sig ι n (fun m _ => levelRel sig ι m) v b' → (b ↔ b')
  | .data h hI hv _ _ _ _ hE hv₀ _ hS _ hb hm, _, h' => by
    cases h' with
    | data h' _ hv' _ _ _ _ hE' hv₀' _ hS' _ hb' hm' =>
      subst hv
      obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.dataInst_unique h h' hv'
      exact DataType.blockTruth_iff hE.isPer hE'.isPer hm hm' hb hb'
        (fun X hX hX' T hT c hc A hA hA' ts us => by
          obtain ⟨ls', hI', as', rfl⟩ := hE.inst hI hA
          exact TelRel.congr hd ih (hS X hX T hT c hc ls' hI' as' hA) _ _ _
            (hS' X hX' T hT c hc ls' hI' as' hA') (fun _ => Nest.rel₃_refl (fun _ _ _ _ => .rfl) _)
            ts us)
        hv₀ hv₀'
    | codata h' _ hv' => subst hv; exact (hd.inst_data_codata h h' hv').elim
    | equalityUniv | equalityProp => cases hv
  | .codata h hI hv _ _ _ _ hE hv₀ _ hS _ hb hm, _, h' => by
    cases h' with
    | data h' _ hv' => subst hv; exact (hd.inst_data_codata h' h hv'.symm).elim
    | codata h' _ hv' _ _ _ _ hE' hv₀' _ hS' _ hb' hm' =>
      subst hv
      obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.codataInst_unique h h' hv'
      exact CodataType.blockTruth_iff hE.isPer hE'.isPer hm hm' hb hb'
        (fun X hX hX' T hT A hA hA' o₁ o₂ => by
          obtain ⟨ls', hI', as', rfl⟩ := hE.inst hI hA
          exact DesRel.congr hd ih (hS X hX T hT ls' hI' as' hA) _ _ _
            (hS' X hX' T hT ls' hI' as' hA') (fun _ => Nest.rel₃_refl (fun _ _ _ _ => .rfl) _)
            o₁ o₂)
        hv₀ hv₀'
    | equalityUniv | equalityProp => cases hv
  -- The truth `R.computed sig ι t u` of the case is a pattern of its index only once `R` is named:
  -- the application of an unnamed relation is not one.
  | .equalityUniv (R := R) _ hA hR, _, h' => by
    cases h' with
    | data _ _ hv' | codata _ _ hv' => cases hv'
    | equalityUniv _ hA' hR' =>
      cases Computesι.det hd hA hA'
      exact TermRel.computed_congr (UnivRel.unique hd ih hR _ hR') _ _
  | .equalityProp _ hA hP, _, h' => by
    cases h' with
    | data _ _ hv' | codata _ _ hv' => cases hv'
    | equalityProp _ hA' hP' =>
      cases Computesι.det hd hA hA'
      exact PropRel.unique hd ih hP _ hP'
termination_by structural h _ _ => h

theorem FieldRel.unique {sig : Signature} {ι : Interpretation} {n : Nat} (hd : sig.Distinct)
    (ih : ∀ m, m < n → (levelRel sig ι m).IsPer) {s : Quality} {v : Term 0 []} {F : TermRel} :
    FieldRel sig ι n (fun m _ => levelRel sig ι m) s v F →
      ∀ (s' : Quality) (F' : TermRel), FieldRel sig ι n (fun m _ => levelRel sig ι m) s' v F' →
        ∀ t u, F t u ↔ F' t u
  | .univ _ h, _, _, h' => by
    have hu := UnivRel.unique hd ih h
    cases h' with
    | univ _ h' => exact TermRel.computed_congr (hu _ h')
    | univBelow _ m hm h' => exact absurd (UnivRel.level hd h (levelRel_univ_iff.1 h')) (by omega)
    | prop h' => exact (UnivRel.not_prop hd h h').elim
    | propBelow m _ h' => exact (UnivRel.not_prop hd h (levelRel_prop_iff.1 h')).elim
  | .univBelow _ m hm h, _, _, h' => by
    cases h' with
    | univ _ h' => exact absurd (UnivRel.level hd h' (levelRel_univ_iff.1 h)) (by omega)
    | univBelow _ m' hm' h' =>
      cases UnivRel.level hd (levelRel_univ_iff.1 h) (levelRel_univ_iff.1 h')
      exact TermRel.computed_congr ((ih m hm).univ_unique h h')
    | prop h' => exact (UnivRel.not_prop hd (levelRel_univ_iff.1 h) h').elim
    | propBelow m' _ h' =>
      exact (UnivRel.not_prop hd (levelRel_univ_iff.1 h) (levelRel_prop_iff.1 h')).elim
  | .prop h, _, _, h' => by
    have hu := PropRel.unique hd ih h
    cases h' with
    | univ _ h' => exact (UnivRel.not_prop hd h' h).elim
    | univBelow _ m _ h' => exact (UnivRel.not_prop hd (levelRel_univ_iff.1 h') h).elim
    | prop h' => exact fun _ _ => hu _ h'
    | propBelow m hm h' => exact absurd (PropRel.level hd h (levelRel_prop_iff.1 h')) (by omega)
  | .propBelow m hm h, _, _, h' => by
    cases h' with
    | univ _ h' => exact (UnivRel.not_prop hd h' (levelRel_prop_iff.1 h)).elim
    | univBelow _ m' _ h' =>
      exact (UnivRel.not_prop hd (levelRel_univ_iff.1 h') (levelRel_prop_iff.1 h)).elim
    | prop h' => exact absurd (PropRel.level hd h' (levelRel_prop_iff.1 h)) (by omega)
    | propBelow m' hm' h' =>
      cases PropRel.level hd (levelRel_prop_iff.1 h) (levelRel_prop_iff.1 h')
      exact fun _ _ => (ih m hm).prop_unique h h'
termination_by structural h _ _ _ => h

theorem NestRel.mono {sig : Signature} {ι : Interpretation} {n : Nat} (hd : sig.Distinct)
    (ih : ∀ m, m < n → (levelRel sig ι m).IsPer) {s₁ : Quality} {τ₁ : Nest NestLeaf}
    {A : Term 0 []} {F₁ : TermRel} :
    NestRel sig ι n (fun m _ => levelRel sig ι m) s₁ τ₁ A F₁ →
      ∀ (s₂ : Quality) (τ₂ : Nest NestLeaf) (F₂ : TermRel),
        NestRel sig ι n (fun m _ => levelRel sig ι m) s₂ τ₂ A F₂ →
        Nest.Rel (fun x y => ∀ A t u, x A t u → y A t u) τ₁ τ₂ →
        ∀ t u, F₁ t u → F₂ t u
  | .plain hA hF, _, _, _, h', hR => by
    cases hR
    cases h' with
    | plain hA' hF' =>
      cases Computesι.det hd hA hA'
      have hFF := FieldRel.unique hd ih hF _ _ hF'
      have hFp := FieldRel.isPer hd ih hF
      exact fun t u h => (hFF t u).1 h
  | .direct (Y := Y) _, _, _, _, h', hR => by
    cases hR with
    | direct hr =>
      cases h' with
      | direct _ => exact hr _
  | .codata h hI hA _ _ hκ _ E hE hA₀ S hS _ _ hm, _, _, _, h', hR => by
    cases hR with
    | inst hνs =>
      subst hA
      refine NestRel.codata_inv hd h hI hκ h' fun _ _ _ E' hE' hA₀' S' hS' _ hb' _ => ?_
      exact fun _ _ => TermRel.computed_mono fun _ _ =>
        CodataType.blockRel_mono_of hE.isPer hE'.isPer hm hb'
          (fun X Y hX hY hXY T hT A hA₁ hA₂ o₁ o₂ => by
            obtain ⟨ls', hI', as', rfl⟩ := hE.inst hI hA₁
            exact NestDesRel.mono hd ih (hS X hX T hT ls' hI' as' hA₁) _ _ _ _
              (hS' Y hY T hT ls' hI' as' hA₂)
              (Nest.marks_rel₃ _ fun D _ _ _ h A' hA' =>
                TermRel.computed_mono (fun v w => hXY D A' (v, w)) (h A' hA'))
              (Nesting.ofArgs_rel₃ hνs) o₁ o₂) hA₀
  | .codataProp h hI hA _ hκ _ E hE hA₀ S hS _ _ hm, _, _, _, h', hR => by
    cases hR with
    | inst hνs =>
      subst hA
      refine NestRel.codataProp_inv hd h hI hκ h' fun _ _ E' hE' hA₀' S' hS' _ hb' _ => ?_
      exact fun _ _ => CodataType.blockTruth_mono_of hE.isPer hE'.isPer hm hb'
        (fun X Y hX hY hXY T hT A hA₁ hA₂ o => by
          obtain ⟨ls', hI', as', rfl⟩ := hE.inst hI hA₁
          exact NestDesRel.mono hd ih (hS X hX T hT ls' hI' as' hA₁) _ _ _ _
            (hS' Y hY T hT ls' hI' as' hA₂)
            (Nest.marks_rel₃ _ fun D _ _ _ h A' hA' => hXY D A' () (h A' hA'))
            (Nesting.ofArgs_rel₃ hνs) o o) hA₀
  | .data h hI hA _ _ hκ _ E hE _ S hS _ hb hm, _, _, _, h', hR => by
    cases hR with
    | inst hνs =>
      subst hA
      refine NestRel.data_inv hd h hI hκ h' fun _ _ _ E' hE' hA₀' S' hS' _ _ hm' => ?_
      exact fun _ _ => TermRel.computed_mono fun _ _ =>
        DataType.blockRel_mono_of hE.isPer hE'.isPer hb hm'
          (fun X Y hX hY hXY T hT c hc A hA₁ hA₂ ts us => by
            obtain ⟨ls', hI', as', rfl⟩ := hE.inst hI hA₁
            exact TelRel.mono hd ih (hS X hX T hT c hc ls' hI' as' hA₁) _ _ _
              (hS' Y hY T hT c hc ls' hI' as' hA₂)
              (Telescope.nestInAt_rel₃ (Nest.marks_rel₃ _ fun D _ _ _ h A' hA' =>
                TermRel.computed_mono (fun v w => hXY D A' (v, w)) (h A' hA'))
                (Nesting.ofArgs_rel₃ hνs) _) ts us) hA₀'
  | .dataProp h hI hA _ hκ _ E hE _ S hS _ hb hm, _, _, _, h', hR => by
    cases hR with
    | inst hνs =>
      subst hA
      refine NestRel.dataProp_inv hd h hI hκ h' fun _ _ E' hE' hA₀' S' hS' _ _ hm' => ?_
      exact fun _ _ => DataType.blockTruth_mono_of hE.isPer hE'.isPer hb hm'
        (fun X Y hX hY hXY T hT c hc A hA₁ hA₂ ts => by
          obtain ⟨ls', hI', as', rfl⟩ := hE.inst hI hA₁
          exact TelRel.mono hd ih (hS X hX T hT c hc ls' hI' as' hA₁) _ _ _
            (hS' Y hY T hT c hc ls' hI' as' hA₂)
            (Telescope.nestInAt_rel₃ (Nest.marks_rel₃ _ fun D _ _ _ h A' hA' =>
              hXY D A' () (h A' hA')) (Nesting.ofArgs_rel₃ hνs) _) ts ts) hA₀'
termination_by structural h _ _ _ _ _ => h

theorem NestRel.symm_of {sig : Signature} {ι : Interpretation} {n : Nat} (hd : sig.Distinct)
    (ih : ∀ m, m < n → (levelRel sig ι m).IsPer) {s₁ : Quality} {τ₁ : Nest NestLeaf}
    {A : Term 0 []} {F₁ : TermRel} :
    NestRel sig ι n (fun m _ => levelRel sig ι m) s₁ τ₁ A F₁ →
      ∀ (s₂ : Quality) (τ₂ : Nest NestLeaf) (F₂ : TermRel),
        NestRel sig ι n (fun m _ => levelRel sig ι m) s₂ τ₂ A F₂ →
        Nest.Rel (fun x y => ∀ A t u, x A t u → y A u t) τ₁ τ₂ →
        ∀ t u, F₁ t u → F₂ u t
  | .plain hA hF, _, _, _, h', hR => by
    cases hR
    cases h' with
    | plain hA' hF' =>
      cases Computesι.det hd hA hA'
      have hFF := FieldRel.unique hd ih hF _ _ hF'
      have hFp := FieldRel.isPer hd ih hF
      exact fun t u h => (hFF u t).1 (hFp.symm h)
  | .direct (Y := Y) _, _, _, _, h', hR => by
    cases hR with
    | direct hr =>
      cases h' with
      | direct _ => exact hr _
  | .codata h hI hA _ _ hκ _ E hE hA₀ S hS _ _ hm, _, _, _, h', hR => by
    cases hR with
    | inst hνs =>
      subst hA
      refine NestRel.codata_inv hd h hI hκ h' fun _ _ _ E' hE' hA₀' S' hS' _ hb' _ => ?_
      exact fun _ _ => TermRel.computed_symm fun _ _ =>
        CodataType.blockRel_symm_of hE.isPer hE'.isPer hm hb'
          (fun X Y hX hY hXY T hT A hA₁ hA₂ o₁ o₂ => by
            obtain ⟨ls', hI', as', rfl⟩ := hE.inst hI hA₁
            exact NestDesRel.symm_of hd ih (hS X hX T hT ls' hI' as' hA₁) _ _ _ _
              (hS' Y hY T hT ls' hI' as' hA₂)
              (Nest.marks_rel₃ _ fun D _ _ _ h A' hA' =>
                TermRel.computed_symm (fun v w => hXY D A' v w) (h A' hA'))
              (Nesting.ofArgs_rel₃ hνs) o₁ o₂) hA₀
  | .codataProp h hI hA _ hκ _ E hE hA₀ S hS _ _ hm, _, _, _, h', hR => by
    cases hR with
    | inst hνs =>
      subst hA
      refine NestRel.codataProp_inv hd h hI hκ h' fun _ _ E' hE' hA₀' S' hS' _ hb' _ => ?_
      exact fun _ _ => CodataType.blockTruth_mono_of hE.isPer hE'.isPer hm hb'
        (fun X Y hX hY hXY T hT A hA₁ hA₂ o => by
          obtain ⟨ls', hI', as', rfl⟩ := hE.inst hI hA₁
          exact NestDesRel.symm_of hd ih (hS X hX T hT ls' hI' as' hA₁) _ _ _ _
            (hS' Y hY T hT ls' hI' as' hA₂)
            (Nest.marks_rel₃ _ fun D _ _ _ h A' hA' => hXY D A' () (h A' hA'))
            (Nesting.ofArgs_rel₃ hνs) o o) hA₀
  | .data h hI hA _ _ hκ _ E hE _ S hS _ hb hm, _, _, _, h', hR => by
    cases hR with
    | inst hνs =>
      subst hA
      refine NestRel.data_inv hd h hI hκ h' fun _ _ _ E' hE' hA₀' S' hS' _ _ hm' => ?_
      exact fun _ _ => TermRel.computed_symm fun _ _ =>
        DataType.blockRel_symm_of hE.isPer hE'.isPer hb hm'
          (fun X Y hX hY hXY T hT c hc A hA₁ hA₂ ts us => by
            obtain ⟨ls', hI', as', rfl⟩ := hE.inst hI hA₁
            exact TelRel.symm_of hd ih (hS X hX T hT c hc ls' hI' as' hA₁) _ _ _
              (hS' Y hY T hT c hc ls' hI' as' hA₂)
              (Telescope.nestInAt_rel₃ (Nest.marks_rel₃ _ fun D _ _ _ h A' hA' =>
                TermRel.computed_symm (fun v w => hXY D A' v w) (h A' hA'))
                (Nesting.ofArgs_rel₃ hνs) _) ts us) hA₀'
  | .dataProp h hI hA _ hκ _ E hE _ S hS _ hb hm, _, _, _, h', hR => by
    cases hR with
    | inst hνs =>
      subst hA
      refine NestRel.dataProp_inv hd h hI hκ h' fun _ _ E' hE' hA₀' S' hS' _ _ hm' => ?_
      exact fun _ _ => DataType.blockTruth_mono_of hE.isPer hE'.isPer hb hm'
        (fun X Y hX hY hXY T hT c hc A hA₁ hA₂ ts => by
          obtain ⟨ls', hI', as', rfl⟩ := hE.inst hI hA₁
          exact TelRel.symm_of hd ih (hS X hX T hT c hc ls' hI' as' hA₁) _ _ _
            (hS' Y hY T hT c hc ls' hI' as' hA₂)
            (Telescope.nestInAt_rel₃ (Nest.marks_rel₃ _ fun D _ _ _ h A' hA' =>
              hXY D A' () (h A' hA')) (Nesting.ofArgs_rel₃ hνs) _) ts ts) hA₀'
termination_by structural h _ _ _ _ _ => h

theorem NestRel.congr {sig : Signature} {ι : Interpretation} {n : Nat} (hd : sig.Distinct)
    (ih : ∀ m, m < n → (levelRel sig ι m).IsPer) {s₁ : Quality} {τ₁ : Nest NestLeaf}
    {A : Term 0 []} {F₁ : TermRel} :
    NestRel sig ι n (fun m _ => levelRel sig ι m) s₁ τ₁ A F₁ →
      ∀ (s₂ : Quality) (τ₂ : Nest NestLeaf) (F₂ : TermRel),
        NestRel sig ι n (fun m _ => levelRel sig ι m) s₂ τ₂ A F₂ →
        Nest.Rel (fun x y => ∀ A t u, x A t u ↔ y A t u) τ₁ τ₂ →
        ∀ t u, F₁ t u ↔ F₂ t u
  | .plain hA hF, _, _, _, h', hR => by
    cases hR
    cases h' with
    | plain hA' hF' =>
      cases Computesι.det hd hA hA'
      have hFF := FieldRel.unique hd ih hF _ _ hF'
      have hFp := FieldRel.isPer hd ih hF
      exact hFF
  | .direct (Y := Y) _, _, _, _, h', hR => by
    cases hR with
    | direct hr =>
      cases h' with
      | direct _ => exact hr _
  | .codata h hI hA _ _ hκ _ E hE hA₀ S hS _ hb hm, _, _, _, h', hR => by
    cases hR with
    | inst hνs =>
      subst hA
      refine NestRel.codata_inv hd h hI hκ h' fun _ _ _ E' hE' hA₀' S' hS' _ hb' hm' => ?_
      exact TermRel.computed_congr (CodataType.blockRel_iff hE.isPer hE'.isPer hm hm' hb hb'
        (fun X hX hX' T hT A hA₁ hA₂ o₁ o₂ => by
          obtain ⟨ls', hI', as', rfl⟩ := hE.inst hI hA₁
          exact NestDesRel.congr hd ih (hS X hX T hT ls' hI' as' hA₁) _ _ _ _
            (hS' X hX' T hT ls' hI' as' hA₂) (Nest.marks_rel₃ _ fun _ _ _ _ => .rfl)
            (Nesting.ofArgs_rel₃ hνs) o₁ o₂) hA₀ hA₀')
  | .codataProp h hI hA _ hκ _ E hE hA₀ S hS _ hb hm, _, _, _, h', hR => by
    cases hR with
    | inst hνs =>
      subst hA
      refine NestRel.codataProp_inv hd h hI hκ h' fun _ _ E' hE' hA₀' S' hS' _ hb' hm' => ?_
      exact fun _ _ => CodataType.blockTruth_iff hE.isPer hE'.isPer hm hm' hb hb'
        (fun X hX hX' T hT A hA₁ hA₂ o₁ o₂ => by
          obtain ⟨ls', hI', as', rfl⟩ := hE.inst hI hA₁
          exact NestDesRel.congr hd ih (hS X hX T hT ls' hI' as' hA₁) _ _ _ _
            (hS' X hX' T hT ls' hI' as' hA₂) (Nest.marks_rel₃ _ fun _ _ _ _ => .rfl)
            (Nesting.ofArgs_rel₃ hνs) o₁ o₂) hA₀ hA₀'
  | .data h hI hA _ _ hκ _ E hE hA₀ S hS _ hb hm, _, _, _, h', hR => by
    cases hR with
    | inst hνs =>
      subst hA
      refine NestRel.data_inv hd h hI hκ h' fun _ _ _ E' hE' hA₀' S' hS' _ hb' hm' => ?_
      exact TermRel.computed_congr (DataType.blockRel_iff hE.isPer hE'.isPer hm hm' hb hb'
        (fun X hX hX' T hT c hc A hA₁ hA₂ ts us => by
          obtain ⟨ls', hI', as', rfl⟩ := hE.inst hI hA₁
          exact TelRel.congr hd ih (hS X hX T hT c hc ls' hI' as' hA₁) _ _ _
            (hS' X hX' T hT c hc ls' hI' as' hA₂)
            (Telescope.nestInAt_rel₃ (Nest.marks_rel₃ _ fun _ _ _ _ => .rfl)
              (Nesting.ofArgs_rel₃ hνs) _) ts us) hA₀ hA₀')
  | .dataProp h hI hA _ hκ _ E hE hA₀ S hS _ hb hm, _, _, _, h', hR => by
    cases hR with
    | inst hνs =>
      subst hA
      refine NestRel.dataProp_inv hd h hI hκ h' fun _ _ E' hE' hA₀' S' hS' _ hb' hm' => ?_
      exact fun _ _ => DataType.blockTruth_iff hE.isPer hE'.isPer hm hm' hb hb'
        (fun X hX hX' T hT c hc A hA₁ hA₂ ts us => by
          obtain ⟨ls', hI', as', rfl⟩ := hE.inst hI hA₁
          exact TelRel.congr hd ih (hS X hX T hT c hc ls' hI' as' hA₁) _ _ _
            (hS' X hX' T hT c hc ls' hI' as' hA₂)
            (Telescope.nestInAt_rel₃ (Nest.marks_rel₃ _ fun _ _ _ _ => .rfl)
              (Nesting.ofArgs_rel₃ hνs) _) ts us) hA₀ hA₀'
termination_by structural h _ _ _ _ _ => h

theorem NestRel.trans_of {sig : Signature} {ι : Interpretation} {n : Nat} (hd : sig.Distinct)
    (ih : ∀ m, m < n → (levelRel sig ι m).IsPer) {s₁ : Quality} {τ₁ : Nest NestLeaf}
    {A : Term 0 []} {F₁ : TermRel} :
    NestRel sig ι n (fun m _ => levelRel sig ι m) s₁ τ₁ A F₁ →
      ∀ (s₂ : Quality) (τ₂ : Nest NestLeaf) (F₂ : TermRel),
        NestRel sig ι n (fun m _ => levelRel sig ι m) s₂ τ₂ A F₂ →
      ∀ (s₃ : Quality) (τ₃ : Nest NestLeaf) (F₃ : TermRel),
        NestRel sig ι n (fun m _ => levelRel sig ι m) s₃ τ₃ A F₃ →
        Nest.Rel₃
          (fun x y z => (∀ A t u w, x A t u → y A u w → z A t w) ∧ ∀ A t u, x A t u → z A t u)
          τ₁ τ₂ τ₃ →
        ∀ t u w, F₁ t u → F₂ u w → F₃ t w
  | .plain hA hF, _, _, _, h', _, _, _, h'', hR => by
    cases hR
    cases h' with
    | plain hA' hF' =>
      cases h'' with
      | plain hA'' hF'' =>
        cases Computesι.det hd hA hA'
        cases Computesι.det hd hA hA''
        have hFF' := FieldRel.unique hd ih hF _ _ hF'
        have hFF'' := FieldRel.unique hd ih hF _ _ hF''
        have hFp := FieldRel.isPer hd ih hF
        exact fun t u w h₁ h₂ => (hFF'' t w).1 (hFp.trans h₁ ((hFF' u w).2 h₂))
  | .direct (Y := Y) _, _, _, _, h', _, _, _, h'', hR => by
    cases hR with
    | direct hr =>
      cases h' with
      | direct _ =>
        cases h'' with
        | direct _ => exact hr.1 _
  | .codata h hI hA _ _ hκ _ E hE hA₀ S hS _ _ hm, _, _, _, h', _, _, _, h'', hR => by
    cases hR with
    | inst hνs =>
      subst hA
      refine NestRel.codata_inv hd h hI hκ h' fun _ _ _ E' hE' hA₀' S' hS' _ _ hm' => ?_
      refine NestRel.codata_inv hd h hI hκ h'' fun _ _ _ E'' hE'' hA₀'' S'' hS'' _ hb'' hm'' => ?_
      refine fun _ _ _ => TermRel.computed_trans hd fun _ _ _ h₁ h₂ => ?_
      exact CodataType.blockRel_trans_of hE.isPer hE'.isPer hE''.isPer hm hm' hm'' hb''
        (TypeDeclaration.codataTypes_nodup (hd.nodup h.1))
        (fun X Z hX hZ hXZ T hT A hA₁ hA₃ o₁ o₂ => by
          obtain ⟨ls', hI', as', rfl⟩ := hE.inst hI hA₁
          exact NestDesRel.mono hd ih (hS X hX T hT ls' hI' as' hA₁) _ _ _ _
            (hS'' Z hZ T hT ls' hI' as' hA₃)
            (Nest.marks_rel₃ _ fun D _ _ _ hx A' hA' =>
              TermRel.computed_mono (fun v w => hXZ D A' (v, w)) (hx A' hA'))
            (Nesting.ofArgs_rel₃ (hνs.outer fun _ _ _ hr => hr.2)) o₁ o₂)
        (fun X Y Z hX hY hZ hXYZ hXZ T hT A hA₁ hA₂ hA₃ o₁ o₂ o₃ => by
          obtain ⟨ls', hI', as', rfl⟩ := hE.inst hI hA₁
          exact NestDesRel.trans_of hd ih (hS X hX T hT ls' hI' as' hA₁) _ _ _ _
            (hS' Y hY T hT ls' hI' as' hA₂) _ _ _ _
            (hS'' Z hZ T hT ls' hI' as' hA₃)
            (Nest.marks_rel₃ _ fun D =>
              ⟨fun _ _ _ _ hx hy A' hA' => TermRel.computed_trans hd
                  (fun v w x => hXYZ D A' v w x) (hx A' hA') (hy A' hA'),
                fun _ _ _ hx A' hA' =>
                  TermRel.computed_mono (fun v w => hXZ D A' v w) (hx A' hA')⟩)
            (Nesting.ofArgs_rel₃ hνs) o₁ o₂ o₃)
        hA₀ hA₀' h₁ h₂
  | .codataProp h hI hA _ hκ _ E hE hA₀ S hS _ _ hm, _, _, _, _, _, _, _, h'', hR => by
    cases hR with
    | inst hνs =>
      subst hA
      refine NestRel.codataProp_inv hd h hI hκ h'' fun _ _ E'' hE'' hA₀'' S'' hS'' _ hb'' _ => ?_
      exact fun _ _ _ h₁ _ => CodataType.blockTruth_mono_of hE.isPer hE''.isPer hm hb''
        (fun X Z hX hZ hXZ T hT A hA₁ hA₃ o => by
          obtain ⟨ls', hI', as', rfl⟩ := hE.inst hI hA₁
          exact NestDesRel.mono hd ih (hS X hX T hT ls' hI' as' hA₁) _ _ _ _
            (hS'' Z hZ T hT ls' hI' as' hA₃)
            (Nest.marks_rel₃ _ fun D _ _ _ hx A' hA' => hXZ D A' () (hx A' hA'))
            (Nesting.ofArgs_rel₃ (hνs.outer fun _ _ _ hr => hr.2)) o o) hA₀ h₁
  | .data h hI hA _ _ hκ _ E hE _ S hS _ hb hm, _, _, _, h', _, _, _, h'', hR => by
    cases hR with
    | inst hνs =>
      subst hA
      refine NestRel.data_inv hd h hI hκ h' fun _ _ _ E' hE' _ S' hS' _ hb' hm' => ?_
      refine NestRel.data_inv hd h hI hκ h'' fun _ _ _ E'' hE'' hA₀'' S'' hS'' _ _ hm'' => ?_
      refine fun _ _ _ => TermRel.computed_trans hd fun _ _ _ h₁ h₂ => ?_
      exact DataType.blockRel_trans_of hE.isPer hE'.isPer hE''.isPer hm hb hm' hb' hm''
          (TypeDeclaration.dataTypes_nodup (hd.nodup h.1))
          (fun _ hT => hd.constructors_nodup ⟨h.1, hT, rfl⟩)
          (fun X Z hX hZ hXZ T hT c hc A hA₁ hA₃ ts us => by
            obtain ⟨ls', hI', as', rfl⟩ := hE.inst hI hA₁
            exact TelRel.mono hd ih (hS X hX T hT c hc ls' hI' as' hA₁) _ _ _
              (hS'' Z hZ T hT c hc ls' hI' as' hA₃)
              (Telescope.nestInAt_rel₃ (Nest.marks_rel₃ _ fun D _ _ _ hx A' hA' =>
                TermRel.computed_mono (fun v w => hXZ D A' (v, w)) (hx A' hA'))
                (Nesting.ofArgs_rel₃ (hνs.outer fun _ _ _ hr => hr.2)) _) ts us)
          (fun X Y Z hX hY hZ hXYZ hXZ T hT c hc A hA₁ hA₂ hA₃ ts us vs => by
            obtain ⟨ls', hI', as', rfl⟩ := hE.inst hI hA₁
            exact TelRel.trans_of hd ih (hS X hX T hT c hc ls' hI' as' hA₁) _ _ _
              (hS' Y hY T hT c hc ls' hI' as' hA₂) _ _ _
              (hS'' Z hZ T hT c hc ls' hI' as' hA₃)
              (Telescope.nestInAt_rel₃ (Nest.marks_rel₃ _ fun D =>
                ⟨fun _ _ _ _ hx hy A' hA' => TermRel.computed_trans hd
                    (fun v w x => hXYZ D A' v w x) (hx A' hA') (hy A' hA'),
                  fun _ _ _ hx A' hA' =>
                    TermRel.computed_mono (fun v w => hXZ D A' v w) (hx A' hA')⟩)
                (Nesting.ofArgs_rel₃ hνs) _) ts us vs)
          hA₀'' h₁ h₂
  | .dataProp h hI hA _ hκ _ E hE _ S hS _ hb hm, _, _, _, _, _, _, _, h'', hR => by
    cases hR with
    | inst hνs =>
      subst hA
      refine NestRel.dataProp_inv hd h hI hκ h'' fun _ _ E'' hE'' hA₀'' S'' hS'' _ _ hm'' => ?_
      exact fun _ _ _ h₁ _ => DataType.blockTruth_mono_of hE.isPer hE''.isPer hb hm''
        (fun X Z hX hZ hXZ T hT c hc A hA₁ hA₃ ts => by
          obtain ⟨ls', hI', as', rfl⟩ := hE.inst hI hA₁
          exact TelRel.mono hd ih (hS X hX T hT c hc ls' hI' as' hA₁) _ _ _
            (hS'' Z hZ T hT c hc ls' hI' as' hA₃)
            (Telescope.nestInAt_rel₃ (Nest.marks_rel₃ _ fun D _ _ _ hx A' hA' =>
              hXZ D A' () (hx A' hA'))
              (Nesting.ofArgs_rel₃ (hνs.outer fun _ _ _ hr => hr.2)) _) ts ts) hA₀'' h₁
termination_by structural h _ _ _ _ _ _ _ _ _ => h

theorem NestDesRel.mono {sig : Signature} {ι : Interpretation} {n : Nat} (hd : sig.Distinct)
    (ih : ∀ m, m < n → (levelRel sig ι m).IsPer) {s₁ : Quality} {Γ : Scope}
    {m₁ : Name → Option NestLeaf}
    {ν₁ : Nesting NestLeaf Γ} {ns : List Name} {ds : Destructors 0 Γ ns} {θ : Subst 0 [] Γ}
    {S₁ : ObsRel} :
    NestDesRel sig ι n (fun m _ => levelRel sig ι m) s₁ m₁ @ν₁ ds @θ S₁ →
      ∀ (s₂ : Quality) (m₂ : Name → Option NestLeaf) (ν₂ : Nesting NestLeaf Γ) (S₂ : ObsRel),
        NestDesRel sig ι n (fun m _ => levelRel sig ι m) s₂ m₂ @ν₂ ds @θ S₂ →
        Nest.MarksRel₃ (fun x y _ => ∀ A t u, x A t u → y A t u) m₁ m₂ m₂ →
        Nesting.Rel (fun x y => ∀ A t u, x A t u → y A t u) @ν₁ @ν₂ →
        ∀ o₁ o₂, S₁ o₁ o₂ → S₂ o₁ o₂
  | .nil, _, _, _, _, h', _, _ => by cases h'; exact fun _ _ _ => trivial
  | .cons (ps := ps) (B := B) (SΘ := SΘ) hν hΘ F hF _ hBresp _ hG _ _, _, _, _, _, h', hm, hR => by
    have hSΘp := TelRel.isPer_of_chains hΘ (TelRel.symm_of hd ih hΘ) (TelRel.trans_of hd ih hΘ)
    have hFp : ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms → IsPer (F ts.terms) := fun ts hts =>
      NestRel.isPer_of_chains (hF ts hts) (NestRel.symm_of hd ih (hF ts hts))
        (NestRel.trans_of hd ih (hF ts hts))
    have hEp := AbstractionRel.isPer hSΘp hFp hBresp
    have hB := Term.nest_marks_rel₃ hm (Nesting.liftN_rel₃ ps.length hR) B
    refine NestDesRel.cons_inv h' (hB.eq_plain.1.2 hν) fun _ hΘ' F' hF' _ _ _ hG' hresp' _ => ?_
    have hSS := TelRel.congr hd ih hΘ _ _ _ hΘ' (fun _ => .plain)
    have hFF : ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms → ∀ t u,
        F ts.terms t u ↔ F' ts.terms t u := fun ts hts =>
      NestRel.congr hd ih (hF ts hts) _ _ _ (hF' ts ((hSS _ _).1 hts)) .plain
    have hEE := AbstractionRel.congr hSΘp hSS hFF
    exact fun o₁ o₂ ⟨h₁, h₂⟩ =>
      have hf := hEp.left h₁
      ⟨(hEE _ _).1 h₁, NestDesRel.mono hd ih (hG _ hf) _ _ _ _ (hG' _ ((hEE _ _).1 hf))
          hm (Nesting.lift_rel₃ hR) _ _ h₂⟩
  | .nested (ps := ps) (B := B) (SΘ := SΘ) hν hΘ F hF _ hBresp _ hG _, _, _, _, _, h', hm, hR => by
    have hSΘp := TelRel.isPer_of_chains hΘ (TelRel.symm_of hd ih hΘ) (TelRel.trans_of hd ih hΘ)
    have hB := Term.nest_marks_rel₃ hm (Nesting.liftN_rel₃ ps.length hR) B
    refine NestDesRel.nested_inv h' (mt hB.eq_plain.1.1 hν) fun _ hΘ' F' hF' _ hBresp' _ hG' _ => ?_
    have hSS := TelRel.congr hd ih hΘ _ _ _ hΘ' (fun _ => .plain)
    exact fun o₁ o₂ ⟨h₁, h₂⟩ =>
      ⟨fun ts us hts =>
        have hts' := (hSS _ _).2 hts
        have htt := hSΘp.left hts'
        NestRel.mono hd ih (hF ts htt) _ _ _ (hF' ts ((hSS _ _).1 htt)) hB _ _ (h₁ ts us hts'),
        NestDesRel.mono hd ih (hG (.sort ⟨.type, .zero⟩)) _ _ _ _ (hG' (.sort ⟨.type, .zero⟩))
          hm (Nesting.lift_rel₃ hR) _ _ h₂⟩
termination_by structural h _ _ _ _ _ => h

theorem NestDesRel.symm_of {sig : Signature} {ι : Interpretation} {n : Nat} (hd : sig.Distinct)
    (ih : ∀ m, m < n → (levelRel sig ι m).IsPer) {s₁ : Quality} {Γ : Scope}
    {m₁ : Name → Option NestLeaf}
    {ν₁ : Nesting NestLeaf Γ} {ns : List Name} {ds : Destructors 0 Γ ns} {θ : Subst 0 [] Γ}
    {S₁ : ObsRel} :
    NestDesRel sig ι n (fun m _ => levelRel sig ι m) s₁ m₁ @ν₁ ds @θ S₁ →
      ∀ (s₂ : Quality) (m₂ : Name → Option NestLeaf) (ν₂ : Nesting NestLeaf Γ) (S₂ : ObsRel),
        NestDesRel sig ι n (fun m _ => levelRel sig ι m) s₂ m₂ @ν₂ ds @θ S₂ →
        Nest.MarksRel₃ (fun x y _ => ∀ A t u, x A t u → y A u t) m₁ m₂ m₂ →
        Nesting.Rel (fun x y => ∀ A t u, x A t u → y A u t) @ν₁ @ν₂ →
        ∀ o₁ o₂, S₁ o₁ o₂ → S₂ o₂ o₁
  | .nil, _, _, _, _, h', _, _ => by cases h'; exact fun _ _ _ => trivial
  | .cons (ps := ps) (B := B) (SΘ := SΘ) hν hΘ F hF _ hBresp _ hG _ _, _, _, _, _, h', hm, hR => by
    have hSΘp := TelRel.isPer_of_chains hΘ (TelRel.symm_of hd ih hΘ) (TelRel.trans_of hd ih hΘ)
    have hFp : ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms → IsPer (F ts.terms) := fun ts hts =>
      NestRel.isPer_of_chains (hF ts hts) (NestRel.symm_of hd ih (hF ts hts))
        (NestRel.trans_of hd ih (hF ts hts))
    have hEp := AbstractionRel.isPer hSΘp hFp hBresp
    have hB := Term.nest_marks_rel₃ hm (Nesting.liftN_rel₃ ps.length hR) B
    refine NestDesRel.cons_inv h' (hB.eq_plain.1.2 hν) fun _ hΘ' F' hF' _ _ _ hG' hresp' _ => ?_
    have hSS := TelRel.congr hd ih hΘ _ _ _ hΘ' (fun _ => .plain)
    have hFF : ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms → ∀ t u,
        F ts.terms t u ↔ F' ts.terms t u := fun ts hts =>
      NestRel.congr hd ih (hF ts hts) _ _ _ (hF' ts ((hSS _ _).1 hts)) .plain
    have hEE := AbstractionRel.congr hSΘp hSS hFF
    exact fun o₁ o₂ ⟨h₁, h₂⟩ =>
      have hf := hEp.left h₁
      ⟨(hEE _ _).1 (hEp.symm h₁), (hresp' _ _ ((hEE _ _).1 h₁) _ _).1
        (NestDesRel.symm_of hd ih (hG _ hf) _ _ _ _ (hG' _ ((hEE _ _).1 hf))
          hm (Nesting.lift_rel₃ hR) _ _ h₂)⟩
  | .nested (ps := ps) (B := B) (SΘ := SΘ) hν hΘ F hF _ hBresp _ hG _, _, _, _, _, h', hm, hR => by
    have hSΘp := TelRel.isPer_of_chains hΘ (TelRel.symm_of hd ih hΘ) (TelRel.trans_of hd ih hΘ)
    have hB := Term.nest_marks_rel₃ hm (Nesting.liftN_rel₃ ps.length hR) B
    refine NestDesRel.nested_inv h' (mt hB.eq_plain.1.1 hν) fun _ hΘ' F' hF' _ hBresp' _ hG' _ => ?_
    have hSS := TelRel.congr hd ih hΘ _ _ _ hΘ' (fun _ => .plain)
    exact fun o₁ o₂ ⟨h₁, h₂⟩ =>
      ⟨fun ts us hts =>
        have hts' := (hSS _ _).2 hts
        have hst := hSΘp.symm hts'
        have huu := hSΘp.trans hst hts'
        (hBresp' _ _ ((hSS _ _).1 hst) _ _).1
          (NestRel.symm_of hd ih (hF us huu) _ _ _ (hF' us ((hSS _ _).1 huu)) hB _ _
            (h₁ us ts hst)),
        NestDesRel.symm_of hd ih (hG (.sort ⟨.type, .zero⟩)) _ _ _ _ (hG' (.sort ⟨.type, .zero⟩))
          hm (Nesting.lift_rel₃ hR) _ _ h₂⟩
termination_by structural h _ _ _ _ _ => h

theorem NestDesRel.congr {sig : Signature} {ι : Interpretation} {n : Nat} (hd : sig.Distinct)
    (ih : ∀ m, m < n → (levelRel sig ι m).IsPer) {s₁ : Quality} {Γ : Scope}
    {m₁ : Name → Option NestLeaf}
    {ν₁ : Nesting NestLeaf Γ} {ns : List Name} {ds : Destructors 0 Γ ns} {θ : Subst 0 [] Γ}
    {S₁ : ObsRel} :
    NestDesRel sig ι n (fun m _ => levelRel sig ι m) s₁ m₁ @ν₁ ds @θ S₁ →
      ∀ (s₂ : Quality) (m₂ : Name → Option NestLeaf) (ν₂ : Nesting NestLeaf Γ) (S₂ : ObsRel),
        NestDesRel sig ι n (fun m _ => levelRel sig ι m) s₂ m₂ @ν₂ ds @θ S₂ →
        Nest.MarksRel₃ (fun x y _ => ∀ A t u, x A t u ↔ y A t u) m₁ m₂ m₂ →
        Nesting.Rel (fun x y => ∀ A t u, x A t u ↔ y A t u) @ν₁ @ν₂ →
        ∀ o₁ o₂, S₁ o₁ o₂ ↔ S₂ o₁ o₂
  | .nil, _, _, _, _, h', _, _ => by cases h'; exact fun _ _ => .rfl
  | .cons (ps := ps) (B := B) (SΘ := SΘ) hν hΘ F hF _ hBresp _ hG _ _, _, _, _, _, h', hm, hR => by
    have hSΘp := TelRel.isPer_of_chains hΘ (TelRel.symm_of hd ih hΘ) (TelRel.trans_of hd ih hΘ)
    have hFp : ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms → IsPer (F ts.terms) := fun ts hts =>
      NestRel.isPer_of_chains (hF ts hts) (NestRel.symm_of hd ih (hF ts hts))
        (NestRel.trans_of hd ih (hF ts hts))
    have hEp := AbstractionRel.isPer hSΘp hFp hBresp
    have hB := Term.nest_marks_rel₃ hm (Nesting.liftN_rel₃ ps.length hR) B
    refine NestDesRel.cons_inv h' (hB.eq_plain.1.2 hν) fun _ hΘ' F' hF' _ _ _ hG' hresp' _ => ?_
    have hSS := TelRel.congr hd ih hΘ _ _ _ hΘ' (fun _ => .plain)
    have hFF : ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms → ∀ t u,
        F ts.terms t u ↔ F' ts.terms t u := fun ts hts =>
      NestRel.congr hd ih (hF ts hts) _ _ _ (hF' ts ((hSS _ _).1 hts)) .plain
    have hEE := AbstractionRel.congr hSΘp hSS hFF
    exact ObsRel.cons_congr hEp hEE fun f hf =>
      NestDesRel.congr hd ih (hG f hf) _ _ _ _ (hG' f ((hEE f f).1 hf))
          hm (Nesting.lift_rel₃ hR)
  | .nested (ps := ps) (B := B) (SΘ := SΘ) hν hΘ F hF _ hBresp _ hG _, _, _, _, _, h', hm, hR => by
    have hSΘp := TelRel.isPer_of_chains hΘ (TelRel.symm_of hd ih hΘ) (TelRel.trans_of hd ih hΘ)
    have hB := Term.nest_marks_rel₃ hm (Nesting.liftN_rel₃ ps.length hR) B
    refine NestDesRel.nested_inv h' (mt hB.eq_plain.1.1 hν) fun _ hΘ' F' hF' _ hBresp' _ hG' _ => ?_
    have hSS := TelRel.congr hd ih hΘ _ _ _ hΘ' (fun _ => .plain)
    exact fun o₁ o₂ => and_congr
      (AbstractionRel.congr hSΘp hSS (fun ts hts =>
        NestRel.congr hd ih (hF ts hts) _ _ _ (hF' ts ((hSS _ _).1 hts)) hB) _ _)
      (NestDesRel.congr hd ih (hG (.sort ⟨.type, .zero⟩)) _ _ _ _ (hG' (.sort ⟨.type, .zero⟩))
          hm (Nesting.lift_rel₃ hR) o₁ o₂)
termination_by structural h _ _ _ _ _ => h

theorem NestDesRel.trans_of {sig : Signature} {ι : Interpretation} {n : Nat} (hd : sig.Distinct)
    (ih : ∀ m, m < n → (levelRel sig ι m).IsPer) {s₁ : Quality} {Γ : Scope}
    {m₁ : Name → Option NestLeaf}
    {ν₁ : Nesting NestLeaf Γ} {ns : List Name} {ds : Destructors 0 Γ ns} {θ : Subst 0 [] Γ}
    {S₁ : ObsRel} :
    NestDesRel sig ι n (fun m _ => levelRel sig ι m) s₁ m₁ @ν₁ ds @θ S₁ →
      ∀ (s₂ : Quality) (m₂ : Name → Option NestLeaf) (ν₂ : Nesting NestLeaf Γ) (S₂ : ObsRel),
        NestDesRel sig ι n (fun m _ => levelRel sig ι m) s₂ m₂ @ν₂ ds @θ S₂ →
      ∀ (s₃ : Quality) (m₃ : Name → Option NestLeaf) (ν₃ : Nesting NestLeaf Γ) (S₃ : ObsRel),
        NestDesRel sig ι n (fun m _ => levelRel sig ι m) s₃ m₃ @ν₃ ds @θ S₃ →
        Nest.MarksRel₃
          (fun x y z => (∀ A t u w, x A t u → y A u w → z A t w) ∧ ∀ A t u, x A t u → z A t u)
          m₁ m₂ m₃ →
        Nesting.Rel₃
          (fun x y z => (∀ A t u w, x A t u → y A u w → z A t w) ∧ ∀ A t u, x A t u → z A t u)
          @ν₁ @ν₂ @ν₃ →
        ∀ o₁ o₂ o₃, S₁ o₁ o₂ → S₂ o₂ o₃ → S₃ o₁ o₃
  | .nil, _, _, _, _, h', _, _, _, _, h'', _, _ => by
    cases h'; cases h''; exact fun _ _ _ _ _ => trivial
  | .cons (ps := ps) (B := B) (SΘ := SΘ) hν hΘ F hF _ hBresp _ hG _ _, _, _, _, _, h', _, _, _, _,
      h'', hm, hR => by
    have hSΘp := TelRel.isPer_of_chains hΘ (TelRel.symm_of hd ih hΘ) (TelRel.trans_of hd ih hΘ)
    have hFp : ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms → IsPer (F ts.terms) := fun ts hts =>
      NestRel.isPer_of_chains (hF ts hts) (NestRel.symm_of hd ih (hF ts hts))
        (NestRel.trans_of hd ih (hF ts hts))
    have hEp := AbstractionRel.isPer hSΘp hFp hBresp
    have hB := Term.nest_marks_rel₃ hm (Nesting.liftN_rel₃ ps.length hR) B
    refine NestDesRel.cons_inv h' (hB.eq_plain.1.2 hν) fun _ hΘ' F' hF' _ _ _ hG' hresp' _ => ?_
    refine NestDesRel.cons_inv h'' (hB.eq_plain.2.2 hν) fun _ hΘ'' F'' hF'' _ _ _ hG'' _ _ => ?_
    have hSS' := TelRel.congr hd ih hΘ _ _ _ hΘ' (fun _ => .plain)
    have hSS'' := TelRel.congr hd ih hΘ _ _ _ hΘ'' (fun _ => .plain)
    have hFF' : ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms → ∀ t u,
        F ts.terms t u ↔ F' ts.terms t u := fun ts hts =>
      NestRel.congr hd ih (hF ts hts) _ _ _ (hF' ts ((hSS' _ _).1 hts)) .plain
    have hFF'' : ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms → ∀ t u,
        F ts.terms t u ↔ F'' ts.terms t u := fun ts hts =>
      NestRel.congr hd ih (hF ts hts) _ _ _ (hF'' ts ((hSS'' _ _).1 hts)) .plain
    have hEE' := AbstractionRel.congr hSΘp hSS' hFF'
    have hEE'' := AbstractionRel.congr hSΘp hSS'' hFF''
    exact fun o₁ o₂ o₃ ⟨h₁, h₂⟩ ⟨h₁', h₂'⟩ =>
      have hf := hEp.left h₁
      ⟨(hEE'' _ _).1 (hEp.trans h₁ ((hEE' _ _).2 h₁')),
        NestDesRel.trans_of hd ih (hG _ hf) _ _ _ _ (hG' _ ((hEE' _ _).1 hf)) _ _ _ _
          (hG'' _ ((hEE'' _ _).1 hf)) hm (Nesting.lift_rel₃ hR) _ _ _ h₂
          ((hresp' _ _ ((hEE' _ _).1 h₁) _ _).2 h₂')⟩
  | .nested (ps := ps) (B := B) (SΘ := SΘ) hν hΘ F hF _ hBresp _ hG _, _, _, _, _, h', _, _, _, _,
      h'', hm, hR => by
    have hSΘp := TelRel.isPer_of_chains hΘ (TelRel.symm_of hd ih hΘ) (TelRel.trans_of hd ih hΘ)
    have hB := Term.nest_marks_rel₃ hm (Nesting.liftN_rel₃ ps.length hR) B
    refine NestDesRel.nested_inv h' (mt hB.eq_plain.1.1 hν) fun _ hΘ' F' hF' _ hBresp' _ hG' _ => ?_
    refine NestDesRel.nested_inv h'' (mt hB.eq_plain.2.1 hν) fun _ hΘ'' F'' hF'' _ _ _ hG'' _ => ?_
    have hSS' := TelRel.congr hd ih hΘ _ _ _ hΘ' (fun _ => .plain)
    have hSS'' := TelRel.congr hd ih hΘ _ _ _ hΘ'' (fun _ => .plain)
    exact fun o₁ o₂ o₃ ⟨h₁, h₂⟩ ⟨h₁', h₂'⟩ =>
      ⟨fun ts us hts =>
        have hts' := (hSS'' _ _).2 hts
        have htt := hSΘp.left hts'
        have huu := hSΘp.right hts'
        NestRel.trans_of hd ih (hF ts htt) _ _ _ (hF' ts ((hSS' _ _).1 htt)) _ _ _
          (hF'' ts ((hSS'' _ _).1 htt)) hB _ _ _ (h₁ ts us hts')
          ((hBresp' _ _ ((hSS' _ _).1 hts') _ _).2 (h₁' us us ((hSS' _ _).1 huu))),
        NestDesRel.trans_of hd ih (hG (.sort ⟨.type, .zero⟩)) _ _ _ _
          (hG' (.sort ⟨.type, .zero⟩)) _ _ _ _ (hG'' (.sort ⟨.type, .zero⟩))
          hm (Nesting.lift_rel₃ hR) _ _ _ h₂ h₂'⟩
termination_by structural h _ _ _ _ _ _ _ _ _ => h

end

theorem TelRel.isPer {sig : Signature} {ι : Interpretation} {n : Nat} (hd : sig.Distinct)
    (ih : ∀ m, m < n → (levelRel sig ι m).IsPer) {s : Quality}
    {rs : Nat → Nest NestLeaf} (hrs : ∀ i, Nest.All (fun x => ∀ A, IsPer (x A)) (rs i))
    {ps : List Parameter} {Θ : Telescope 0 [] ps} {S : FieldsRel}
    (h : TelRel sig ι n (fun m _ => levelRel sig ι m) s rs Θ S) : IsPer S where
  symm h' := TelRel.symm_of hd ih h _ _ _ h
    (fun i => Nest.All.rel₃ (fun _ hx A _ _ => (hx A).symm) (hrs i)) _ _ h'
  trans h₁ h₂ := TelRel.trans_of hd ih h _ _ _ h _ _ _ h
    (fun i => Nest.All.rel₃ (fun _ hx => ⟨fun A _ _ _ => (hx A).trans, fun _ _ _ h => h⟩) (hrs i))
    _ _ _ h₁ h₂

theorem TelRel.unique {sig : Signature} {ι : Interpretation} {n : Nat} (hd : sig.Distinct)
    (ih : ∀ m, m < n → (levelRel sig ι m).IsPer) {s : Quality}
    {rs : Nat → Nest NestLeaf} {ps : List Parameter} {Θ : Telescope 0 [] ps}
    {S : FieldsRel} (h : TelRel sig ι n (fun m _ => levelRel sig ι m) s rs Θ S) (s' : Quality)
    (S' : FieldsRel) (h' : TelRel sig ι n (fun m _ => levelRel sig ι m) s' rs Θ S') :
    ∀ ts us, S ts us ↔ S' ts us :=
  TelRel.congr hd ih h _ _ _ h' fun _ => Nest.rel₃_refl (fun _ _ _ _ => .rfl) _

theorem AbstractionRel.unique_of_agree {sig : Signature} {ι : Interpretation} {n : Nat}
    (hd : sig.Distinct) (ih : ∀ m, m < n → (levelRel sig ι m).IsPer) {ps : List Parameter}
    {Θ : Telescope 0 [] ps} {SΘ SΘ' : FieldsRel} {F F' : Terms 0 [] → TermRel}
    (hΘ : TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain) Θ SΘ)
    (hΘ' : TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain) Θ SΘ')
    (hF : ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms → SΘ' ts.terms ts.terms →
      ∀ t u, F ts.terms t u ↔ F' ts.terms t u) :
    ∀ f₁ f₂, AbstractionRel (ps := ps) SΘ F f₁ f₂ ↔ AbstractionRel SΘ' F' f₁ f₂ :=
  have hSS := TelRel.unique hd ih hΘ _ _ hΘ'
  AbstractionRel.congr (TelRel.isPer hd ih (fun _ => .plain) hΘ) hSS fun ts hts =>
    hF ts hts ((hSS _ _).1 hts)

theorem AbstractionRel.unique_of_fieldRel {sig : Signature} {ι : Interpretation} {n : Nat}
    (hd : sig.Distinct) (ih : ∀ m, m < n → (levelRel sig ι m).IsPer) {ps : List Parameter}
    {Θ : Telescope 0 [] ps} {A : Args 0 [] ps → Term 0 []} {s s' : Quality} {SΘ SΘ' : FieldsRel}
    {F F' : Terms 0 [] → TermRel}
    (hΘ : TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain) Θ SΘ)
    (hB : ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms → ∃ v, Computesι sig ι (A ts) v)
    (hF : ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms → ∀ v, Computesι sig ι (A ts) v →
      FieldRel sig ι n (fun m _ => levelRel sig ι m) s v (F ts.terms))
    (hΘ' : TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain) Θ SΘ')
    (hF' : ∀ ts : Args 0 [] ps, SΘ' ts.terms ts.terms → ∀ v, Computesι sig ι (A ts) v →
      FieldRel sig ι n (fun m _ => levelRel sig ι m) s' v (F' ts.terms)) :
    ∀ f₁ f₂, AbstractionRel (ps := ps) SΘ F f₁ f₂ ↔ AbstractionRel SΘ' F' f₁ f₂ :=
  AbstractionRel.unique_of_agree hd ih hΘ hΘ' fun ts hts hts' =>
    have ⟨_, hv⟩ := hB ts hts
    FieldRel.unique hd ih (hF ts hts _ hv) _ _ (hF' ts hts' _ hv)

theorem DesRel.isPer {sig : Signature} {ι : Interpretation} {n : Nat} (hd : sig.Distinct)
    (ih : ∀ m, m < n → (levelRel sig ι m).IsPer) {s : Quality}
    {rs : Nat → Nest NestLeaf} (hrs : ∀ i, Nest.All (fun x => ∀ A, IsPer (x A)) (rs i))
    {Γ : Scope} {ns : List Name} {ds : Destructors 0 Γ ns} {θ : Subst 0 [] Γ} {S : ObsRel}
    (h : DesRel sig ι n (fun m _ => levelRel sig ι m) s rs ds @θ S) : IsPer S where
  symm h' := DesRel.symm_of hd ih h _ _ _ h
    (fun i => Nest.All.rel₃ (fun _ hx A _ _ => (hx A).symm) (hrs i)) _ _ h'
  trans h₁ h₂ := DesRel.trans_of hd ih h _ _ _ h _ _ _ h
    (fun i => Nest.All.rel₃ (fun _ hx => ⟨fun A _ _ _ => (hx A).trans, fun _ _ _ h => h⟩) (hrs i))
    _ _ _ h₁ h₂

theorem DesRel.unique {sig : Signature} {ι : Interpretation} {n : Nat} (hd : sig.Distinct)
    (ih : ∀ m, m < n → (levelRel sig ι m).IsPer) {s : Quality} {rs : Nat → Nest NestLeaf}
    {Γ : Scope} {ns : List Name} {ds : Destructors 0 Γ ns} {θ : Subst 0 [] Γ} {S : ObsRel}
    (h : DesRel sig ι n (fun m _ => levelRel sig ι m) s rs ds @θ S) (s' : Quality) (S' : ObsRel)
    (h' : DesRel sig ι n (fun m _ => levelRel sig ι m) s' rs ds @θ S') :
    ∀ o₁ o₂, S o₁ o₂ ↔ S' o₁ o₂ :=
  DesRel.congr hd ih h _ _ _ h' fun _ => Nest.rel₃_refl (fun _ _ _ _ => .rfl) _

theorem NestRel.isPer {sig : Signature} {ι : Interpretation} {n : Nat} (hd : sig.Distinct)
    (ih : ∀ m, m < n → (levelRel sig ι m).IsPer) {s : Quality} {τ : Nest NestLeaf}
    (hτ : Nest.All (fun x => ∀ A, IsPer (x A)) τ) {A : Term 0 []} {F : TermRel}
    (h : NestRel sig ι n (fun m _ => levelRel sig ι m) s τ A F) : IsPer F where
  symm h' := NestRel.symm_of hd ih h _ _ _ h (hτ.rel₃ fun _ hx A _ _ => (hx A).symm) _ _ h'
  trans h₁ h₂ := NestRel.trans_of hd ih h _ _ _ h _ _ _ h
    (hτ.rel₃ fun _ hx => ⟨fun A _ _ _ => (hx A).trans, fun _ _ _ h => h⟩) _ _ _ h₁ h₂

theorem NestRel.unique {sig : Signature} {ι : Interpretation} {n : Nat} (hd : sig.Distinct)
    (ih : ∀ m, m < n → (levelRel sig ι m).IsPer) {s : Quality} {τ : Nest NestLeaf}
    {A : Term 0 []} {F : TermRel}
    (h : NestRel sig ι n (fun m _ => levelRel sig ι m) s τ A F) (s' : Quality) (F' : TermRel)
    (h' : NestRel sig ι n (fun m _ => levelRel sig ι m) s' τ A F') : ∀ t u, F t u ↔ F' t u :=
  NestRel.congr hd ih h _ _ _ h' (Nest.rel₃_refl (fun _ _ _ _ => .rfl) τ)

/-- The equality of the terms of the types `A t̄` at the arguments `t̄` of a telescope, by the graph
of a sort, indexed by the terms of the arguments. -/
def FieldRel.atArgs (sig : Signature) (ι : Interpretation) (n : Nat) (s : Quality)
    {ps : List Parameter} (A : Args 0 [] ps → Term 0 []) : Terms 0 [] → TermRel :=
  Math.Rel₂.ofGraph fun tms F => ∃ ts : Args 0 [] ps, ts.terms = tms ∧
    ∃ w, Computesι sig ι (A ts) w ∧ FieldRel sig ι n (fun m _ => levelRel sig ι m) s w F

theorem FieldRel.atArgs_eq {sig : Signature} {ι : Interpretation} {n : Nat} (hd : sig.Distinct)
    (ih : ∀ m, m < n → (levelRel sig ι m).IsPer) {s : Quality} {ps : List Parameter}
    {A : Args 0 [] ps → Term 0 []} {ts : Args 0 [] ps} {w : Term 0 []} {F : TermRel}
    (hw : Computesι sig ι (A ts) w) (hF : FieldRel sig ι n (fun m _ => levelRel sig ι m) s w F) :
    FieldRel.atArgs sig ι n s A ts.terms = F :=
  Math.Rel₂.ofGraph_eq ⟨ts, rfl, w, hw, hF⟩ fun _ ⟨_, hts', w', hw', hF'⟩ => by
    cases Args.terms_inj hts'
    cases Computesι.det hd hw hw'
    exact FieldRel.unique hd ih hF' _ _ hF

/-- The equality of the terms of the types `A t̄` at the arguments `t̄` of a telescope, by the graph
of the nestings at the nesting `λ`, indexed by the terms of the arguments.
The binder `τ` stands for `λ`. -/
def NestRel.atArgs (sig : Signature) (ι : Interpretation) (n : Nat) (s : Quality)
    (τ : Nest NestLeaf) {ps : List Parameter} (A : Args 0 [] ps → Term 0 []) :
    Terms 0 [] → TermRel :=
  Math.Rel₂.ofGraph fun tms F => ∃ ts : Args 0 [] ps, ts.terms = tms ∧
    NestRel sig ι n (fun m _ => levelRel sig ι m) s τ (A ts) F

theorem NestRel.atArgs_eq {sig : Signature} {ι : Interpretation} {n : Nat} (hd : sig.Distinct)
    (ih : ∀ m, m < n → (levelRel sig ι m).IsPer) {s : Quality} {τ : Nest NestLeaf}
    {ps : List Parameter} {A : Args 0 [] ps → Term 0 []} {ts : Args 0 [] ps} {F : TermRel}
    (hF : NestRel sig ι n (fun m _ => levelRel sig ι m) s τ (A ts) F) :
    NestRel.atArgs sig ι n s τ A ts.terms = F :=
  Math.Rel₂.ofGraph_eq ⟨ts, rfl, hF⟩ fun _ ⟨_, hts', hF'⟩ => by
    cases Args.terms_inj hts'
    exact NestRel.unique hd ih hF' _ _ hF

theorem AbstractionRel.unique_of_nestRel {sig : Signature} {ι : Interpretation} {n : Nat}
    (hd : sig.Distinct) (ih : ∀ m, m < n → (levelRel sig ι m).IsPer) {ps : List Parameter}
    {Θ : Telescope 0 [] ps} {A : Args 0 [] ps → Term 0 []} {s s' : Quality}
    {SΘ SΘ' : FieldsRel} {F F' : Terms 0 [] → TermRel}
    (hΘ : TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain) Θ SΘ)
    (hF : ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms →
      NestRel sig ι n (fun m _ => levelRel sig ι m) s .plain (A ts) (F ts.terms))
    (hΘ' : TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain) Θ SΘ')
    (hF' : ∀ ts : Args 0 [] ps, SΘ' ts.terms ts.terms →
      NestRel sig ι n (fun m _ => levelRel sig ι m) s' .plain (A ts) (F' ts.terms)) :
    ∀ f₁ f₂, AbstractionRel (ps := ps) SΘ F f₁ f₂ ↔ AbstractionRel SΘ' F' f₁ f₂ :=
  AbstractionRel.unique_of_agree hd ih hΘ hΘ' fun ts hts hts' =>
    NestRel.unique hd ih (hF ts hts) _ _ (hF' ts hts')

theorem NestDesRel.isPer {sig : Signature} {ι : Interpretation} {n : Nat} (hd : sig.Distinct)
    (ih : ∀ m, m < n → (levelRel sig ι m).IsPer) {s : Quality} {Γ : Scope}
    {mark : Name → Option NestLeaf} (hm : Nest.MarksAll (fun x => ∀ A, IsPer (x A)) mark)
    {ν : Nesting NestLeaf Γ} (hν : Nesting.All (fun x => ∀ A, IsPer (x A)) @ν) {ns : List Name}
    {ds : Destructors 0 Γ ns} {θ : Subst 0 [] Γ} {S : ObsRel}
    (h : NestDesRel sig ι n (fun m _ => levelRel sig ι m) s mark @ν ds @θ S) : IsPer S where
  symm h' := NestDesRel.symm_of hd ih h _ _ _ _ h
    (hm.rel₃ fun _ hx A _ _ => (hx A).symm)
    (fun e x => Nest.All.rel₃ (fun _ hx A _ _ => (hx A).symm) (hν e x)) _ _ h'
  trans h₁ h₂ := NestDesRel.trans_of hd ih h _ _ _ _ h _ _ _ _ h
    (hm.rel₃ fun _ hx => ⟨fun A _ _ _ => (hx A).trans, fun _ _ _ h => h⟩)
    (fun e x =>
      Nest.All.rel₃ (fun _ hx => ⟨fun A _ _ _ => (hx A).trans, fun _ _ _ h => h⟩) (hν e x))
    _ _ _ h₁ h₂

theorem NestDesRel.unique {sig : Signature} {ι : Interpretation} {n : Nat} (hd : sig.Distinct)
    (ih : ∀ m, m < n → (levelRel sig ι m).IsPer) {s : Quality} {Γ : Scope}
    {mark : Name → Option NestLeaf} {ν : Nesting NestLeaf Γ} {ns : List Name}
    {ds : Destructors 0 Γ ns} {θ : Subst 0 [] Γ}
    {S : ObsRel} (h : NestDesRel sig ι n (fun m _ => levelRel sig ι m) s mark @ν ds @θ S)
    (s' : Quality) (S' : ObsRel)
    (h' : NestDesRel sig ι n (fun m _ => levelRel sig ι m) s' mark @ν ds @θ S') :
    ∀ o₁ o₂, S o₁ o₂ ↔ S' o₁ o₂ :=
  NestDesRel.congr hd ih h _ _ _ _ h' (Nest.marksRel₃_refl (fun _ _ _ _ => .rfl) mark)
    fun _ x => Nest.rel₃_refl (fun _ _ _ _ => .rfl) (ν x)

/-- The monotonicity premise of `(ty_D)` and `(ty_DΩ)`, from their telescopes, for the relations and
the truths alike, whose leaves `leaf X D` grow with the family `X`. -/
theorem DataType.BlockMono.of_telRel {sig : Signature} {ι : Interpretation} {n : Nat}
    (hd : sig.Distinct) (ih : ∀ m, m < n → (levelRel sig ι m).IsPer) {decl : TypeDeclaration}
    {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hI : decl.AsMany qs ls ps)
    {E : IndexRel (Term 0 [])} (hE : decl.IndexData qs ls ps E) {s : Quality} {α : Type}
    {leaf : Family (Term 0 []) α → Name → NestLeaf}
    (hleaf : ∀ X Y : Family (Term 0 []) α, (∀ D b a, X D b a → Y D b a) →
      ∀ D A t u, leaf X D A t u → leaf Y D A t u)
    {S : Family (Term 0 []) α → Constructor decl.sorts decl.grades decl.levels decl.scope →
      Term 0 [] → FieldsRel}
    (hS : ∀ X : Family (Term 0 []) α, X.Respects E → ∀ T' ∈ decl.dataTypes,
      ∀ c ∈ T'.constructors, ∀ (ls' : List (Level 0)) (hI' : decl.AsMany qs ls' ps)
        (as' : InstanceArgs 0 [] decl.scope),
      E T'.name (.inst T'.name qs ls' ps as') (.inst T'.name qs ls' ps as') →
      TelRel sig ι n (fun m _ => levelRel sig ι m) s
        (fun i => ((c.fields hI.inst).nestAt decl.names i).map (leaf X))
        (c.fieldsAt hI.inst hI'.levelSubst as') (S X c (.inst T'.name qs ls' ps as')))
    (hr : DataType.BlockRestricts decl.dataTypes E S) : DataType.BlockMono decl.dataTypes E S :=
  DataType.BlockMono.of_restrict hE.isPer hr fun X Y hX hY hXY T hT c hc A hA ts us hs => by
    obtain ⟨ls', hI', as', rfl⟩ := hE.inst hI hA
    exact TelRel.mono hd ih (hS X hX T hT c hc ls' hI' as' hA) _ _ _
      (hS Y hY T hT c hc ls' hI' as' hA) (fun _ => Nest.map_rel₃ (hleaf X Y hXY) _) ts us hs

/-- The monotonicity premise of `(ty_d)` and `(ty_dΩ)`, from their destructors, for the relations
and the truths alike, whose leaves `leaf X D` grow with the family `X`. -/
theorem CodataType.BlockMono.of_desRel {sig : Signature} {ι : Interpretation} {n : Nat}
    (hd : sig.Distinct) (ih : ∀ m, m < n → (levelRel sig ι m).IsPer) {decl : TypeDeclaration}
    {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hI : decl.AsMany qs ls ps)
    {E : IndexRel (Term 0 [])} (hE : decl.IndexData qs ls ps E) {s : Quality} {α : Type}
    {leaf : Family (Term 0 []) α → Name → NestLeaf}
    (hleaf : ∀ X Y : Family (Term 0 []) α, (∀ D b a, X D b a → Y D b a) →
      ∀ D A t u, leaf X D A t u → leaf Y D A t u)
    {S : Family (Term 0 []) α → CodataType decl.sorts decl.grades decl.levels decl.scope →
      Term 0 [] → ObsRel}
    (hS : ∀ X : Family (Term 0 []) α, X.Respects E → ∀ T' ∈ decl.codataTypes,
      ∀ (ls' : List (Level 0)) (hI' : decl.AsMany qs ls' ps)
        (as' : InstanceArgs 0 [] decl.scope),
      E T'.name (.inst T'.name qs ls' ps as') (.inst T'.name qs ls' ps as') →
      DesRel sig ι n (fun m _ => levelRel sig ι m) s
        (fun i => ((T'.body hI.inst).nestAt decl.names i).map (leaf X))
        ((T'.body hI.inst).substLevels hI'.levelSubst) as'.toSubst
        (S X T' (.inst T'.name qs ls' ps as')))
    (hr : CodataType.BlockRestricts decl.codataTypes E S) :
    CodataType.BlockMono decl.codataTypes E S :=
  CodataType.BlockMono.of_restrict hE.isPer hr fun X Y hX hY hXY T hT A hA o₁ o₂ hs => by
    obtain ⟨ls', hI', as', rfl⟩ := hE.inst hI hA
    exact DesRel.mono hd ih (hS X hX T hT ls' hI' as' hA) _ _ _
      (hS Y hY T hT ls' hI' as' hA) (fun _ => Nest.map_rel₃ (hleaf X Y hXY) _) o₁ o₂ hs

/-! ### Level of the Types of the Universes

A type of a universe of the relations of a level has one level and is not a proposition, in a
signature whose names are distinct. -/

theorem HasEq.univ_not_prop {sig : Signature} {ι : Interpretation} {v : Term 0 []} {n k : Nat}
    {R : TermRel} {b : Prop} (hd : sig.Distinct) (h : (levelRel sig ι n).univ v R)
    (h' : (levelRel sig ι k).prop v b) : False :=
  UnivRel.not_prop hd (levelRel_univ_iff.1 h) (levelRel_prop_iff.1 h')

theorem HasEq.univ_level {sig : Signature} {ι : Interpretation} {v : Term 0 []} {n n' : Nat}
    {R R' : TermRel} (hd : sig.Distinct) (h : (levelRel sig ι n).univ v R)
    (h' : (levelRel sig ι n').univ v R') : n = n' :=
  UnivRel.level hd (levelRel_univ_iff.1 h) (levelRel_univ_iff.1 h')

end Sic.Core
