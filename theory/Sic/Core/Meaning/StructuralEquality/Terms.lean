module

public import Sic.Core.Meaning.Equality.NestedPropositions
public import Sic.Core.Meaning.Equality.Nesting
public import Sic.Core.Meaning.StructuralEquality.Graph
import Sic.Core.Meaning.Levels.Results
import Sic.Core.Meaning.StructuralEquality.Unfolding
import Sic.Core.Substitution.Nesting
import Sic.Core.Syntax.Signature

/-!
# Terms of the Structurally Equal Types

This module proves that two structurally equal types of the graph of a level have the same terms,
equal by the same equality, `(struct.eq)` of annex 21 of RFC 36.

The proof is a recursion on the derivations of the first type in the graph, for all those of the
second one.
An instance of a declared type compares fixed points: the types of its block at two structurally
equal instances satisfy the same equations, so that their greatest, or least, fixed points are
compared by a coinduction, or an induction, on the pairs of structurally equal instances.
The relations at the positions of the block are then the families of these fixed points, which one
proof can only compare one way, so that the recursion compares the relations of the graph one way,
the other or both: at each position, the relation of the smaller side is contained in the equalities
of the graph, which the telescopes and destructors after a position need to be read at terms equal
in the graph, and the relation of the larger one holds of the terms that compute at each
proposition, whose truth is all that its proofs have in common.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading
open Sic.Math (IsPer)

/-! ## Relations at the Positions -/

section Positions

variable (sig : Signature) (ι : Interpretation) (n : Nat)

/-- The relation `Y` at a position is contained in the equality that the graph of the level `n`
gives each of its types. -/
def NestLeaf.WithinGraph (Y : NestLeaf) : Prop :=
  ∀ A, InGraph sig ι n A → ∀ t u, Y A t u → GraphEq sig ι n A t u

/-- The relation `x` at a position is contained in the relation `y` at structurally equal types,
where `x` is contained in the equalities of the graph and `y` holds of the terms that compute at
each proposition. -/
def NestLeaf.StructLe (x y : NestLeaf) : Prop :=
  (∀ A₁ A₂, StructType sig ι n A₁ A₂ → ∀ t u, x A₁ t u → y A₂ t u) ∧
    x.WithinGraph sig ι n ∧ y.HoldsOfProps sig ι

/-- The relations `x` and `y` at two positions compare at structurally equal types, one way when `p`
holds and the other way when `q` does. -/
def NestLeaf.StructDirected (p q : Prop) (x y : NestLeaf) : Prop :=
  (p → x.StructLe sig ι n y) ∧ (q → y.StructLe sig ι n x)

end Positions

variable {sig : Signature} {ι : Interpretation} {n : Nat}

theorem NestLeaf.StructDirected.imp {p q p' q' : Prop} {x y : NestLeaf} (hp : p' → p) (hq : q' → q)
    (h : NestLeaf.StructDirected sig ι n p q x y) : NestLeaf.StructDirected sig ι n p' q' x y :=
  ⟨fun h' => h.1 (hp h'), fun h' => h.2 (hq h')⟩

/-- A comparison may assume that it compares at least one way. -/
theorem Directed.of_or {p q a b : Prop} (h : p ∨ q → Directed p q a b) : Directed p q a b :=
  ⟨fun hp => (h (.inl hp)).1 hp, fun hq => (h (.inr hq)).2 hq⟩

theorem Nest.Rel₃.withinGraph_left {p q : Prop} {τ₁ τ₂ : Nest NestLeaf}
    (h : Nest.Rel (NestLeaf.StructDirected sig ι n p q) τ₁ τ₂) (hp : p) :
    Nest.All (NestLeaf.WithinGraph sig ι n) τ₁ :=
  h.first fun _ _ _ h => (h.1 hp).2.1

theorem Nest.Rel₃.withinGraph_right {p q : Prop} {τ₁ τ₂ : Nest NestLeaf}
    (h : Nest.Rel (NestLeaf.StructDirected sig ι n p q) τ₁ τ₂) (hq : q) :
    Nest.All (NestLeaf.WithinGraph sig ι n) τ₂ :=
  h.second fun _ _ _ h => (h.2 hq).2.1

theorem Nest.Rel₃.holdsOfProps_left {p q : Prop} {τ₁ τ₂ : Nest NestLeaf}
    (h : Nest.Rel (NestLeaf.StructDirected sig ι n p q) τ₁ τ₂) (hq : q) :
    Nest.All (NestLeaf.HoldsOfProps sig ι) τ₁ :=
  h.first fun _ _ _ h => (h.2 hq).2.2

theorem Nest.Rel₃.holdsOfProps_right {p q : Prop} {τ₁ τ₂ : Nest NestLeaf}
    (h : Nest.Rel (NestLeaf.StructDirected sig ι n p q) τ₁ τ₂) (hp : p) :
    Nest.All (NestLeaf.HoldsOfProps sig ι) τ₂ :=
  h.second fun _ _ _ h => (h.1 hp).2.2

theorem computesι_inst {D : Name} {Δ : Scope} {qs : List Quality} {ls : List (Level 0)}
    {ps : List Grade} {as : InstanceArgs 0 [] Δ} :
    Computesι sig ι (.inst D qs ls ps as) (.inst D qs ls ps as) :=
  (Whnf.inst D qs ls ps as).computes

/-- The graph of the nestings gives a type of the graph a relation contained in its equality, when
the relations at its positions are so. -/
theorem NestRel.graphEq (hd : sig.Distinct) (hP : ∀ m, m < n → (levelRel sig ι m).IsPer)
    {s : Quality} {τ : Nest NestLeaf} {A : Term 0 []} {F : TermRel}
    (h : NestRel sig ι n (fun m _ => levelRel sig ι m) s τ A F)
    (hτ : Nest.All (NestLeaf.WithinGraph sig ι n) τ) (hA : InGraph sig ι n A) {t u : Term 0 []}
    (ht : F t u) : GraphEq sig ι n A t u := by
  obtain ⟨s', F', h'⟩ := hA
  refine ⟨s', F', h', (NestRel.agree_directed hd hP h (p := True) (q := False)
    (.plain (hτ.imp fun Y _ _ hY A s' F' hF t u => ⟨fun _ ht => ?_, False.elim⟩)) _ _ h' t u).1
    trivial ht⟩
  exact (GraphEq.iff_nest hd hP hF _ _).1 (hY A ⟨_, _, hF⟩ t u ht)

/-! ## Propositions with the Same Truth -/

theorem NestRel.sort_quality {s : Quality} {τ : Nest NestLeaf} {A : Term 0 []} {F : TermRel}
    (hd : sig.Distinct) (h : NestRel sig ι n (fun m _ => levelRel sig ι m) s τ A F)
    {νs : List (Nest NestLeaf)} (hτ : τ = .inst νs) {k : Nat} (hA : A.IsTypeOfSort sig .prop k) :
    NestRel sig ι n (fun m _ => levelRel sig ι m) .prop τ A F ∧
      ∀ t u t' u', F t u → F t' u' := by
  cases h with
  | plain | direct => cases hτ
  | codata h hI hA' _ _ hκ =>
    subst hA'
    exact nomatch hκ.symm.trans ((Term.IsTypeOfSort.inst h.1
      (h.2.2 ▸ TypeDeclaration.codata_name_mem_names h.2.1) hI rfl).unique hd hA).1
  | data h hI hA' _ _ hκ =>
    subst hA'
    exact nomatch hκ.symm.trans ((Term.IsTypeOfSort.inst h.1
      (h.2.2 ▸ TypeDeclaration.name_mem_names h.2.1) hI rfl).unique hd hA).1
  | codataProp h hI hA hadm hκ hn E hE hA₀ S hS hr hb hm =>
    exact ⟨.codataProp h hI hA hadm hκ hn E hE hA₀ S hS hr hb hm, fun _ _ _ _ h => h⟩
  | dataProp h hI hA hadm hκ hn E hE hA₀ S hS hr hb hm =>
    exact ⟨.dataProp h hI hA hadm hκ hn E hE hA₀ S hS hr hb hm, fun _ _ _ _ h => h⟩

/-- Two propositions with the same truth are true together at the nestings of their arguments. -/
theorem NestRel.sameTruth (hd : sig.Distinct) (hP : ∀ m, m < n → (levelRel sig ι m).IsPer)
    {s₁ s₂ : Quality} {νs₁ νs₂ : List (Nest NestLeaf)} {A₁ A₂ : Term 0 []} {F₁ F₂ : TermRel}
    (h₁ : NestRel sig ι n (fun m _ => levelRel sig ι m) s₁ (.inst νs₁) A₁ F₁)
    (h₂ : NestRel sig ι n (fun m _ => levelRel sig ι m) s₂ (.inst νs₂) A₂ F₂)
    (hc₁ : Computesι sig ι A₁ A₁) (hc₂ : Computesι sig ι A₂ A₂) (h : SameTruth sig ι n A₁ A₂)
    (hν₁ : Nest.All (NestLeaf.WithinGraph sig ι n) (.inst νs₁))
    (hν₂ : Nest.All (NestLeaf.HoldsOfProps sig ι) (.inst νs₂)) {t u : Term 0 []} (ht : F₁ t u) :
    F₂ t u := by
  have hA := StructType.inGraph ⟨_, _, hc₁, hc₂, .inr h⟩
  obtain ⟨m, m', b, b', hm, hm', hb, hb', hbb⟩ := h
  have ht := (GraphEq.iff hd hP hc₁
    ((FieldRel.prop (s := .type) (levelRel_prop_iff.1 hb)).levelLe hm) _ _).1
    (h₁.graphEq hd hP hν₁ hA ht)
  have hb' := levelRel_prop_iff.1 hb'
  obtain ⟨h₂, hF⟩ := h₂.sort_quality hd rfl hb'.isTypeOfSort
  exact hF _ _ _ _ (NestRel.provable hd hP h₂ rfl (.plain hν₂) .type _
    (.plain hc₂ ((FieldRel.prop hb').levelLe hm')) t u (hbb.1 ht) _ _ _ _
    (computesι_sort (κ := ⟨.type, .zero⟩)) (computesι_sort (κ := ⟨.type, .zero⟩)))

theorem NestRel.inst_computes {s : Quality} {νs : List (Nest NestLeaf)} {A : Term 0 []}
    {F : TermRel} (h : NestRel sig ι n (fun m _ => levelRel sig ι m) s (.inst νs) A F) :
    Computesι sig ι A A := by
  cases h with
  | codata _ _ hA | codataProp _ _ hA | data _ _ hA | dataProp _ _ hA =>
    subst hA
    exact computesι_inst

/-- `NestRel.sameTruth` one way, the other or both. -/
theorem NestRel.struct_prop (hd : sig.Distinct) (hP : ∀ m, m < n → (levelRel sig ι m).IsPer)
    {p q : Prop} {s₁ s₂ : Quality} {νs₁ : List (Nest NestLeaf)} {τ₂ : Nest NestLeaf}
    {A₁ A₂ : Term 0 []} {F₁ F₂ : TermRel}
    (h₁ : NestRel sig ι n (fun m _ => levelRel sig ι m) s₁ (.inst νs₁) A₁ F₁)
    (h₂ : NestRel sig ι n (fun m _ => levelRel sig ι m) s₂ τ₂ A₂ F₂)
    (hτ : Nest.Rel (NestLeaf.StructDirected sig ι n p q) (.inst νs₁) τ₂)
    (hs : StructType sig ι n A₁ A₂) {k : Nat} (hk : A₁.IsTypeOfSort sig .prop k)
    (t u : Term 0 []) : Directed p q (F₁ t u) (F₂ t u) := by
  cases hτ with
  | inst hν =>
    have hc₁ := h₁.inst_computes
    have hc₂ := h₂.inst_computes
    have hs := (hs.canonical hd hc₁ hc₂).of_prop hd hk
    exact ⟨fun hp => h₁.sameTruth hd hP h₂ hc₁ hc₂ hs ((Nest.Rel₃.inst hν).withinGraph_left hp)
        ((Nest.Rel₃.inst hν).holdsOfProps_right hp),
      fun hq => h₂.sameTruth hd hP h₁ hc₂ hc₁ hs.symm ((Nest.Rel₃.inst hν).withinGraph_right hq)
        ((Nest.Rel₃.inst hν).holdsOfProps_left hq)⟩

/-! ## Blocks of Types

The families of the types of a block at two instances are compared one way by a coinduction, or an
induction, on the pairs of structurally equal instances of the block. -/

section Block

theorem Family.restrict_imp {α : Type} {Y : Family (Term 0 []) α} {E : IndexRel (Term 0 [])} :
    Family.restrict (fun D b a => E D b b → Y D b a) E = Y.restrict E :=
  funext fun _ => funext fun _ => funext fun _ => propext
    ⟨fun h => ⟨h.1, h.2 h.1⟩, fun h => ⟨h.1, fun _ => h.2⟩⟩

theorem Family.Respects.imp {α : Type} {Y : Family (Term 0 []) α} {E : IndexRel (Term 0 [])}
    (hE : ∀ D, IsPer (E D)) (hY : Y.Respects E) :
    Family.Respects E (fun D b a => E D b b → Y D b a) := fun D b b' hb a =>
  ⟨fun h _ => (hY D b b' hb a).1 (h ((hE D).left hb)),
    fun h _ => (hY D b b' hb a).2 (h ((hE D).right hb))⟩

variable {decl : TypeDeclaration} {qs : List Quality} {ls₁ ls₂ : List (Level 0)} {ps : List Grade}
  {E₁ E₂ : IndexRel (Term 0 [])}

theorem TypeDeclaration.IndexData.isTypeOfSort (hdecl : .typeDeclaration decl ∈ sig) {D : Name}
    (hD : D ∈ decl.names) (hI : decl.AsMany qs ls₁ ps) (hκ : hI.sort.quality = .type)
    (hE : decl.IndexData qs ls₁ ps E₁) {A : Term 0 []} (hA : E₁ D A A) :
    ∃ k, A.IsTypeOfSort sig .type k := by
  obtain ⟨l, hI', a, rfl⟩ := hE.inst hI hA
  have hκ' : hI'.sort.quality = .type := hκ
  have h := Term.IsTypeOfSort.inst (as := a) hdecl hD hI' rfl
  rw [hκ'] at h
  exact ⟨_, h⟩

/-- A type of a block is structurally equal, as a type of a universe, to each type of the block at
other levels that is the same, up to the values of its levels, as one structurally equal to it. -/
theorem StructType.upTo_of_block (hd : sig.Distinct)
    (hP : ∀ m, m < n → (levelRel sig ι m).IsPer) (hdecl : .typeDeclaration decl ∈ sig)
    {D : Name} (hD : D ∈ decl.names) (hI₁ : decl.AsMany qs ls₁ ps) (hI₂ : decl.AsMany qs ls₂ ps)
    (hκ : hI₁.sort.quality = .type) (hE₁ : decl.IndexData qs ls₁ ps E₁)
    (hE₂ : decl.IndexData qs ls₂ ps E₂) {A₁ A₂ B : Term 0 []} (hA : StructType sig ι n A₁ A₂)
    (hB : Term.LevelEquiv A₂ B) (h₁ : E₁ D A₁ A₁) (h₂ : E₂ D B B) : StructUpTo sig ι n A₁ B := by
  obtain ⟨k, hk⟩ := hE₁.isTypeOfSort hdecl hD hI₁ hκ h₁
  obtain ⟨l, _, a, rfl⟩ := hE₁.inst hI₁ h₁
  obtain ⟨l', _, a', rfl⟩ := hE₂.inst hI₂ h₂
  obtain ⟨l₂, a₂, rfl⟩ : ∃ (l₂ : List (Level 0)) (a₂ : InstanceArgs 0 [] decl.scope),
      A₂ = .inst D qs l₂ ps a₂ := by
    cases hB with
    | inst => exact ⟨_, _, rfl⟩
  exact ((hA.canonical hd computesι_inst computesι_inst).of_type hd hk).levelEquiv hd hP
    (.refl _) hB

/-- Two families of a block of types, the first of which is contained in the graph on its support
and in the second one at structurally equal instances, are so as relations at the positions. -/
theorem BlockFamily.leaf_structLe (hd : sig.Distinct)
    (hP : ∀ m, m < n → (levelRel sig ι m).IsPer) (hdecl : .typeDeclaration decl ∈ sig)
    {D : Name} (hD : D ∈ decl.names) (hI₁ : decl.AsMany qs ls₁ ps) (hI₂ : decl.AsMany qs ls₂ ps)
    (hκ : hI₁.sort.quality = .type) (hE₁ : decl.IndexData qs ls₁ ps E₁)
    (hE₂ : decl.IndexData qs ls₂ ps E₂) {X Y : BlockFamily} (hX : ∀ b a, X D b a → E₁ D b b)
    (hG : ∀ b, E₁ D b b → InGraph sig ι n b → ∀ t u,
      TermRel.computed sig ι (fun v w => X D b (v, w)) t u → GraphEq sig ι n b t u)
    (hXY : ∀ b c, E₁ D b b → E₂ D c c → StructUpTo sig ι n b c → ∀ a, X D b a → Y D c a) :
    NestLeaf.StructLe sig ι n (X.leaf sig ι D)
      (BlockFamily.leaf sig ι (fun D b a => E₂ D b b → Y D b a) D) := by
  refine ⟨fun A₁ A₂ hA t u h B hB => ?_, fun A hA t u h => ?_, fun A k hA t u v w ht hu B hB => ?_⟩
  · obtain ⟨v, w, ht, hu, hx⟩ := h A₁ (.refl _)
    exact ⟨v, w, ht, hu, fun hE => hXY _ _ (hX _ _ hx) hE
      (hA.upTo_of_block hd hP hdecl hD hI₁ hI₂ hκ hE₁ hE₂ hB (hX _ _ hx) hE) _ hx⟩
  · obtain ⟨v, w, ht, hu, hx⟩ := h A (.refl _)
    exact hG A (hX _ _ hx) hA t u ⟨v, w, ht, hu, hx⟩
  · refine ⟨v, w, ht, hu, fun hE => ?_⟩
    obtain ⟨k', hk⟩ := hE₂.isTypeOfSort hdecl hD hI₂ hκ hE
    exact nomatch (hk.unique hd (hA.levelEquiv hB)).1

/-- The equality of the terms of a codata type of a block, at an instance of the support of the
equal instances, is the one that the graph gives this instance, when it is so at the names of the
codata types of the block. -/
theorem CodataType.blockRel_graphEq (hdecl : .typeDeclaration decl ∈ sig)
    (hI : decl.AsMany qs ls₁ ps) (hE : decl.IndexData qs ls₁ ps E₁)
    {S : BlockFamily → CodataType decl.sorts decl.grades decl.levels decl.scope → Term 0 [] →
      ObsRel}
    (h : ∀ {D : Name} {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
      {ls : List (Level 0)} {as : InstanceArgs 0 [] decl.scope}, sig.HasCodataType D decl T →
      ∀ hI' : decl.AsMany qs ls ps, hI'.sort.level.closedValue = hI.sort.level.closedValue →
      decl.IndexData qs ls ps E₁ → E₁ D (.inst D qs ls ps as) (.inst D qs ls ps as) →
      InGraph sig ι n (.inst D qs ls ps as) → ∀ t u,
      (CodataType.blockRel sig decl.codataTypes E₁ S D (.inst D qs ls ps as)).computed sig ι t u →
        GraphEq sig ι n (.inst D qs ls ps as) t u)
    {D : Name} {A : Term 0 []} (hA : E₁ D A A) (hG : InGraph sig ι n A) {t u : Term 0 []}
    (hx : (CodataType.blockRel sig decl.codataTypes E₁ S D A).computed sig ι t u) :
    GraphEq sig ι n A t u := by
  obtain ⟨l, hI', a, rfl⟩ := hE.inst hI hA
  obtain ⟨l₀, a₀, hl₀, he⟩ := hE.support _ _ hA
  cases he
  obtain ⟨T, hT⟩ : ∃ T, sig.HasCodataType D decl T := by
    obtain ⟨v, w, -, -, X, hX, hc, hx⟩ := hx
    obtain ⟨T, hT, hTD, -⟩ := hc _ _ hA _ hx
    exact ⟨T, hdecl, hT, hTD⟩
  exact h hT hI' (Level.equal_closed_iff.1
    (TypeDeclaration.AsMany.sort_levelEquiv hI' hI rfl hl₀).2) (hE.ofListEquiv hl₀.symm) hA hG _
    _ hx

/-- `CodataType.blockRel_graphEq` for the data types. -/
theorem DataType.blockRel_graphEq (hdecl : .typeDeclaration decl ∈ sig)
    (hI : decl.AsMany qs ls₁ ps) (hE : decl.IndexData qs ls₁ ps E₁)
    {S : BlockFamily → Constructor decl.sorts decl.grades decl.levels decl.scope → Term 0 [] →
      FieldsRel}
    (hm : Family.Mono E₁ (DataType.blockStep decl.dataTypes S))
    (hb : DataType.BlockBisim decl.dataTypes E₁ S)
    (h : ∀ {D : Name} {T : DataType decl.sorts decl.grades decl.levels decl.scope}
      {ls : List (Level 0)} {as : InstanceArgs 0 [] decl.scope}, sig.HasDataType D decl T →
      ∀ hI' : decl.AsMany qs ls ps, hI'.sort.level.closedValue = hI.sort.level.closedValue →
      decl.IndexData qs ls ps E₁ → E₁ D (.inst D qs ls ps as) (.inst D qs ls ps as) →
      InGraph sig ι n (.inst D qs ls ps as) → ∀ t u,
      (DataType.blockRel decl.dataTypes E₁ S D (.inst D qs ls ps as)).computed sig ι t u →
        GraphEq sig ι n (.inst D qs ls ps as) t u)
    {D : Name} {A : Term 0 []} (hA : E₁ D A A) (hG : InGraph sig ι n A) {t u : Term 0 []}
    (hx : (DataType.blockRel decl.dataTypes E₁ S D A).computed sig ι t u) :
    GraphEq sig ι n A t u := by
  obtain ⟨l, hI', a, rfl⟩ := hE.inst hI hA
  obtain ⟨l₀, a₀, hl₀, he⟩ := hE.support _ _ hA
  cases he
  obtain ⟨T, hT⟩ : ∃ T, sig.HasDataType D decl T := by
    obtain ⟨v, w, -, -, hx⟩ := hx
    obtain ⟨T, hT, hTD, -⟩ := Family.lfp_inv hE.isPer hm (DataType.BlockBisim.step hb) hA hx
    exact ⟨T, hdecl, hT, hTD⟩
  exact h hT hI' (Level.equal_closed_iff.1
    (TypeDeclaration.AsMany.sort_levelEquiv hI' hI rfl hl₀).2) (hE.ofListEquiv hl₀.symm) hA hG _
    _ hx

/-- The equality of the terms of a codata type of a block at an instance is contained in the one at
a structurally equal instance, when the relations of the destructors are so at relations of the
recursive destructors that are so. -/
theorem CodataType.blockRel_struct (hd : sig.Distinct)
    (hP : ∀ m, m < n → (levelRel sig ι m).IsPer) (hdecl : .typeDeclaration decl ∈ sig)
    (hI₁ : decl.AsMany qs ls₁ ps) (hI₂ : decl.AsMany qs ls₂ ps) (hκ : hI₁.sort.quality = .type)
    (hE₁ : decl.IndexData qs ls₁ ps E₁) (hE₂ : decl.IndexData qs ls₂ ps E₂)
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
      (∀ D ∈ decl.names, NestLeaf.StructLe sig ι n (X.leaf sig ι D) (Y.leaf sig ι D)) →
      ∀ T ∈ decl.codataTypes, ∀ (l₁ l₂ : List (Level 0)) (h₁ : decl.AsMany qs l₁ ps)
        (h₂ : decl.AsMany qs l₂ ps) (a₁ a₂ : InstanceArgs 0 [] decl.scope),
      E₁ T.name (.inst T.name qs l₁ ps a₁) (.inst T.name qs l₁ ps a₁) →
      E₂ T.name (.inst T.name qs l₂ ps a₂) (.inst T.name qs l₂ ps a₂) →
      StructDes sig ι n ((T.body h₁.inst).substLevels h₁.levelSubst)
        ((T.body h₁.inst).substLevels h₂.levelSubst) a₁.toSubst a₂.toSubst →
      ∀ o₁ o₂, S₁ X T (.inst T.name qs l₁ ps a₁) o₁ o₂ → S₂ Y T (.inst T.name qs l₂ ps a₂) o₁ o₂)
    {D : Name} {A₁ A₂ : Term 0 []} (hA₁ : E₁ D A₁ A₁) (hA₂ : E₂ D A₂ A₂)
    (hs : StructUpTo sig ι n A₁ A₂) {v w : Term 0 []}
    (h : CodataType.blockRel sig decl.codataTypes E₁ S₁ D A₁ v w) :
    CodataType.blockRel sig decl.codataTypes E₂ S₂ D A₂ v w := by
  refine Family.gfp_rel_within (fun _ b c a a' => StructUpTo sig ι n b c ∧ a = a') hE₂.isPer hm₁
    hb₂.step (fun X Y hX hY hle hXY D b c hb hc a a' h₀ hρ => ?_) hA₁ hA₂ h ⟨hs, rfl⟩
  obtain ⟨hs, rfl⟩ := hρ
  obtain ⟨T, hT, rfl, o₁, o₂, h₁, h₂, ho⟩ := h₀
  refine ⟨T, hT, rfl, o₁, o₂, h₁, h₂, ?_⟩
  obtain ⟨l₁, hl₁, a₁, rfl⟩ := hE₁.inst hI₁ hb
  obtain ⟨l₂, hl₂, a₂, rfl, hdes⟩ := hs.codata hd ⟨hdecl, hT, rfl⟩ hl₁
  rw [hr₁ X hX T hT _ hb] at ho
  rw [hr₂ Y hY T hT _ hc, ← Family.restrict_imp, ← hr₂ _ (hY.imp hE₂.isPer) T hT _ hc]
  refine step _ _ (hX.restrict hE₁.isPer) (hY.imp hE₂.isPer) (fun D hD => ?_) T hT l₁ l₂ hl₁ hl₂
    a₁ a₂ hb hc hdes o₁ o₂ ho
  exact BlockFamily.leaf_structLe hd hP hdecl hD hI₁ hI₂ hκ hE₁ hE₂ (fun _ _ h => h.1)
    (fun b hb hb' t u ⟨v, w, ht, hu, hx⟩ => hG D b hb hb' t u ⟨v, w, ht, hu, hle _ _ _ hx.2⟩)
    fun b c hb hc hs a h => hXY D b c _ _ hb hc h.2 ⟨hs, rfl⟩

/-- `CodataType.blockRel_struct` for the data types. -/
theorem DataType.blockRel_struct (hd : sig.Distinct)
    (hP : ∀ m, m < n → (levelRel sig ι m).IsPer) (hdecl : .typeDeclaration decl ∈ sig)
    (hI₁ : decl.AsMany qs ls₁ ps) (hI₂ : decl.AsMany qs ls₂ ps) (hκ : hI₁.sort.quality = .type)
    (hE₁ : decl.IndexData qs ls₁ ps E₁) (hE₂ : decl.IndexData qs ls₂ ps E₂)
    {S₁ S₂ : BlockFamily → Constructor decl.sorts decl.grades decl.levels decl.scope → Term 0 [] →
      FieldsRel}
    (hr₁ : DataType.BlockRestricts decl.dataTypes E₁ S₁)
    (hr₂ : DataType.BlockRestricts decl.dataTypes E₂ S₂)
    (hm₁ : Family.Mono E₁ (DataType.blockStep decl.dataTypes S₁))
    (hm₂ : Family.Mono E₂ (DataType.blockStep decl.dataTypes S₂))
    (hb₁ : DataType.BlockBisim decl.dataTypes E₁ S₁)
    (hG : ∀ D b, E₁ D b b → InGraph sig ι n b → ∀ t u,
      (DataType.blockRel decl.dataTypes E₁ S₁ D b).computed sig ι t u → GraphEq sig ι n b t u)
    (step : ∀ X Y : BlockFamily, X.Respects E₁ → Y.Respects E₂ →
      (∀ D ∈ decl.names, NestLeaf.StructLe sig ι n (X.leaf sig ι D) (Y.leaf sig ι D)) →
      ∀ T ∈ decl.dataTypes, ∀ c ∈ T.constructors, ∀ (l₁ l₂ : List (Level 0))
        (h₁ : decl.AsMany qs l₁ ps) (h₂ : decl.AsMany qs l₂ ps)
        (a₁ a₂ : InstanceArgs 0 [] decl.scope),
      E₁ T.name (.inst T.name qs l₁ ps a₁) (.inst T.name qs l₁ ps a₁) →
      E₂ T.name (.inst T.name qs l₂ ps a₂) (.inst T.name qs l₂ ps a₂) →
      StructTel sig ι n (c.fieldsAt h₁.inst h₁.levelSubst a₁)
        (c.fieldsAt h₁.inst h₂.levelSubst a₂) →
      ∀ ts us, S₁ X c (.inst T.name qs l₁ ps a₁) ts us → S₂ Y c (.inst T.name qs l₂ ps a₂) ts us)
    {D : Name} {A₁ A₂ : Term 0 []} (hA₂ : E₂ D A₂ A₂) (hs : StructUpTo sig ι n A₁ A₂)
    {v w : Term 0 []} (h : DataType.blockRel decl.dataTypes E₁ S₁ D A₁ v w) :
    DataType.blockRel decl.dataTypes E₂ S₂ D A₂ v w := by
  refine Family.lfp_rel_within (fun _ b c a a' => StructUpTo sig ι n b c ∧ a = a') hE₁.isPer hm₁
    hb₁.step hm₂ (fun X Y hX hY hle hXY D b c hb hc a a' h₀ hρ => ?_) hA₂ h ⟨hs, rfl⟩
  obtain ⟨hs, rfl⟩ := hρ
  obtain ⟨T, hT, rfl, c, hct, ts, us, h₁, h₂, ho⟩ := h₀
  refine ⟨T, hT, rfl, c, hct, ts, us, h₁, h₂, ?_⟩
  obtain ⟨l₁, hl₁, a₁, rfl⟩ := hE₁.inst hI₁ hb
  obtain ⟨l₂, hl₂, a₂, rfl, htel⟩ := hs.data hd ⟨hdecl, hT, rfl⟩ hl₁
  rw [hr₁ X hX T hT c hct _ hb] at ho
  rw [hr₂ Y hY T hT c hct _ hc, ← Family.restrict_imp, ← hr₂ _ (hY.imp hE₂.isPer) T hT c hct _ hc]
  refine step _ _ (hX.restrict hE₁.isPer) (hY.imp hE₂.isPer) (fun D hD => ?_) T hT c hct l₁ l₂
    hl₁ hl₂ a₁ a₂ hb hc (htel c hct) ts us ho
  exact BlockFamily.leaf_structLe hd hP hdecl hD hI₁ hI₂ hκ hE₁ hE₂ (fun _ _ h => h.1)
    (fun b hb hb' t u ⟨v, w, ht, hu, hx⟩ => hG D b hb hb' t u ⟨v, w, ht, hu, hle _ _ _ hx.2⟩)
    fun b c hb hc hs a h => hXY D b c _ _ hb hc h.2 ⟨hs, rfl⟩

/-- `CodataType.blockRel_struct` one way, the other or both. -/
theorem CodataType.blockRel_structDirected (hd : sig.Distinct)
    (hP : ∀ m, m < n → (levelRel sig ι m).IsPer) {p q : Prop}
    (hdecl : .typeDeclaration decl ∈ sig)
    (hI₁ : decl.AsMany qs ls₁ ps) (hI₂ : decl.AsMany qs ls₂ ps) (hκ : hI₁.sort.quality = .type)
    (hE₁ : decl.IndexData qs ls₁ ps E₁) (hE₂ : decl.IndexData qs ls₂ ps E₂)
    {S₁ S₂ : BlockFamily → CodataType decl.sorts decl.grades decl.levels decl.scope → Term 0 [] →
      ObsRel}
    (hr₁ : CodataType.BlockRestricts decl.codataTypes E₁ S₁)
    (hr₂ : CodataType.BlockRestricts decl.codataTypes E₂ S₂)
    (hm₁ : Family.Mono E₁ (CodataType.blockStep sig decl.codataTypes S₁))
    (hm₂ : Family.Mono E₂ (CodataType.blockStep sig decl.codataTypes S₂))
    (hb₁ : CodataType.BlockBisim decl.codataTypes E₁ S₁)
    (hb₂ : CodataType.BlockBisim decl.codataTypes E₂ S₂)
    (hG₁ : p → ∀ D b, E₁ D b b → InGraph sig ι n b → ∀ t u,
      (CodataType.blockRel sig decl.codataTypes E₁ S₁ D b).computed sig ι t u →
        GraphEq sig ι n b t u)
    (hG₂ : q → ∀ D b, E₂ D b b → InGraph sig ι n b → ∀ t u,
      (CodataType.blockRel sig decl.codataTypes E₂ S₂ D b).computed sig ι t u →
        GraphEq sig ι n b t u)
    (step : ∀ p' q' : Prop, (p' → p) → (q' → q) → ∀ X Y : BlockFamily, X.Respects E₁ →
      Y.Respects E₂ →
      (∀ D ∈ decl.names, NestLeaf.StructDirected sig ι n p' q' (X.leaf sig ι D) (Y.leaf sig ι D)) →
      ∀ T ∈ decl.codataTypes, ∀ (l₁ l₂ : List (Level 0)) (h₁ : decl.AsMany qs l₁ ps)
        (h₂ : decl.AsMany qs l₂ ps) (a₁ a₂ : InstanceArgs 0 [] decl.scope),
      E₁ T.name (.inst T.name qs l₁ ps a₁) (.inst T.name qs l₁ ps a₁) →
      E₂ T.name (.inst T.name qs l₂ ps a₂) (.inst T.name qs l₂ ps a₂) →
      (p' → StructDes sig ι n ((T.body h₁.inst).substLevels h₁.levelSubst)
        ((T.body h₁.inst).substLevels h₂.levelSubst) a₁.toSubst a₂.toSubst) →
      (q' → StructDes sig ι n ((T.body h₁.inst).substLevels h₂.levelSubst)
        ((T.body h₁.inst).substLevels h₁.levelSubst) a₂.toSubst a₁.toSubst) →
      ∀ o₁ o₂, Directed p' q' (S₁ X T (.inst T.name qs l₁ ps a₁) o₁ o₂)
        (S₂ Y T (.inst T.name qs l₂ ps a₂) o₁ o₂))
    {D : Name} {A₁ A₂ : Term 0 []} (hA₁ : E₁ D A₁ A₁) (hA₂ : E₂ D A₂ A₂)
    (hs : StructUpTo sig ι n A₁ A₂) (v w : Term 0 []) :
    Directed p q (CodataType.blockRel sig decl.codataTypes E₁ S₁ D A₁ v w)
      (CodataType.blockRel sig decl.codataTypes E₂ S₂ D A₂ v w) :=
  ⟨fun hp => CodataType.blockRel_struct hd hP hdecl hI₁ hI₂ hκ hE₁ hE₂ hr₁ hr₂ hm₁ hb₂ (hG₁ hp)
      (fun X Y hX hY hle T hT l₁ l₂ h₁ h₂ a₁ a₂ e₁ e₂ hds o₁ o₂ =>
        (step True False (fun _ => hp) False.elim X Y hX hY
          (fun D hD => ⟨fun _ => hle D hD, False.elim⟩) T hT l₁ l₂ h₁ h₂ a₁ a₂ e₁ e₂ (fun _ => hds)
          False.elim o₁ o₂).1 trivial) hA₁ hA₂ hs,
    fun hq => CodataType.blockRel_struct hd hP hdecl hI₂ hI₁ hκ hE₂ hE₁ hr₂ hr₁ hm₂ hb₁ (hG₂ hq)
      (fun X Y hX hY hle T hT l₁ l₂ h₁ h₂ a₁ a₂ e₁ e₂ hds o₁ o₂ =>
        (step False True False.elim (fun _ => hq) Y X hY hX
          (fun D hD => ⟨False.elim, fun _ => hle D hD⟩) T hT l₂ l₁ h₂ h₁ a₂ a₁ e₂ e₁ False.elim
          (fun _ => hds) o₁ o₂).2 trivial) hA₂ hA₁ hs.symm⟩

/-- `DataType.blockRel_struct` one way, the other or both. -/
theorem DataType.blockRel_structDirected (hd : sig.Distinct)
    (hP : ∀ m, m < n → (levelRel sig ι m).IsPer) {p q : Prop}
    (hdecl : .typeDeclaration decl ∈ sig)
    (hI₁ : decl.AsMany qs ls₁ ps) (hI₂ : decl.AsMany qs ls₂ ps) (hκ : hI₁.sort.quality = .type)
    (hE₁ : decl.IndexData qs ls₁ ps E₁) (hE₂ : decl.IndexData qs ls₂ ps E₂)
    {S₁ S₂ : BlockFamily → Constructor decl.sorts decl.grades decl.levels decl.scope → Term 0 [] →
      FieldsRel}
    (hr₁ : DataType.BlockRestricts decl.dataTypes E₁ S₁)
    (hr₂ : DataType.BlockRestricts decl.dataTypes E₂ S₂)
    (hm₁ : Family.Mono E₁ (DataType.blockStep decl.dataTypes S₁))
    (hm₂ : Family.Mono E₂ (DataType.blockStep decl.dataTypes S₂))
    (hb₁ : DataType.BlockBisim decl.dataTypes E₁ S₁)
    (hb₂ : DataType.BlockBisim decl.dataTypes E₂ S₂)
    (hG₁ : p → ∀ D b, E₁ D b b → InGraph sig ι n b → ∀ t u,
      (DataType.blockRel decl.dataTypes E₁ S₁ D b).computed sig ι t u → GraphEq sig ι n b t u)
    (hG₂ : q → ∀ D b, E₂ D b b → InGraph sig ι n b → ∀ t u,
      (DataType.blockRel decl.dataTypes E₂ S₂ D b).computed sig ι t u → GraphEq sig ι n b t u)
    (step : ∀ p' q' : Prop, (p' → p) → (q' → q) → ∀ X Y : BlockFamily, X.Respects E₁ →
      Y.Respects E₂ →
      (∀ D ∈ decl.names, NestLeaf.StructDirected sig ι n p' q' (X.leaf sig ι D) (Y.leaf sig ι D)) →
      ∀ T ∈ decl.dataTypes, ∀ c ∈ T.constructors, ∀ (l₁ l₂ : List (Level 0))
        (h₁ : decl.AsMany qs l₁ ps) (h₂ : decl.AsMany qs l₂ ps)
        (a₁ a₂ : InstanceArgs 0 [] decl.scope),
      E₁ T.name (.inst T.name qs l₁ ps a₁) (.inst T.name qs l₁ ps a₁) →
      E₂ T.name (.inst T.name qs l₂ ps a₂) (.inst T.name qs l₂ ps a₂) →
      (p' → StructTel sig ι n (c.fieldsAt h₁.inst h₁.levelSubst a₁)
        (c.fieldsAt h₁.inst h₂.levelSubst a₂)) →
      (q' → StructTel sig ι n (c.fieldsAt h₁.inst h₂.levelSubst a₂)
        (c.fieldsAt h₁.inst h₁.levelSubst a₁)) →
      ∀ ts us, Directed p' q' (S₁ X c (.inst T.name qs l₁ ps a₁) ts us)
        (S₂ Y c (.inst T.name qs l₂ ps a₂) ts us))
    {D : Name} {A₁ A₂ : Term 0 []} (hA₁ : E₁ D A₁ A₁) (hA₂ : E₂ D A₂ A₂)
    (hs : StructUpTo sig ι n A₁ A₂) (v w : Term 0 []) :
    Directed p q (DataType.blockRel decl.dataTypes E₁ S₁ D A₁ v w)
      (DataType.blockRel decl.dataTypes E₂ S₂ D A₂ v w) :=
  ⟨fun hp => DataType.blockRel_struct hd hP hdecl hI₁ hI₂ hκ hE₁ hE₂ hr₁ hr₂ hm₁ hm₂ hb₁ (hG₁ hp)
      (fun X Y hX hY hle T hT c hc l₁ l₂ h₁ h₂ a₁ a₂ e₁ e₂ hds ts us =>
        (step True False (fun _ => hp) False.elim X Y hX hY
          (fun D hD => ⟨fun _ => hle D hD, False.elim⟩) T hT c hc l₁ l₂ h₁ h₂ a₁ a₂ e₁ e₂
          (fun _ => hds) False.elim ts us).1 trivial) hA₂ hs,
    fun hq => DataType.blockRel_struct hd hP hdecl hI₂ hI₁ hκ hE₂ hE₁ hr₂ hr₁ hm₂ hm₁ hb₂ (hG₂ hq)
      (fun X Y hX hY hle T hT c hc l₁ l₂ h₁ h₂ a₁ a₂ e₁ e₂ hds ts us =>
        (step False True False.elim (fun _ => hq) Y X hY hX
          (fun D hD => ⟨False.elim, fun _ => hle D hD⟩) T hT c hc l₂ l₁ h₂ h₁ a₂ a₁ e₂ e₁
          False.elim (fun _ => hds) ts us).2 trivial) hA₁ hs.symm⟩

end Block

/-! ## Destructors after a Destructor -/

/-- Two structurally equal destructors have the same parameters, grades and ownerships, whichever
way they are compared. -/
theorem StructDes.grades_or {Γ : Scope} {d : Name} {ns : List Name}
    {ps₁ ps₂ : List Parameter} {p₁ q₁ ς₁ p₂ q₂ ς₂ : Grade} {Θ₁ : Telescope 0 Γ ps₁}
    {Θ₂ : Telescope 0 Γ ps₂} {κs₁ κs₂ : List (Universe 0)} {B₁ : Term 0 (Γ.extend ps₁.length)}
    {B₂ : Term 0 (Γ.extend ps₂.length)} {κ₁ κ₂ : Universe 0}
    {ψ₁ : ResultOwnership Grade ps₁.length} {ψ₂ : ResultOwnership Grade ps₂.length}
    {ds₁ : Destructors 0 (.secondOrder ps₁ ψ₁ :: Γ) ns}
    {ds₂ : Destructors 0 (.secondOrder ps₂ ψ₂ :: Γ) ns} {θ₁ θ₂ : Subst 0 [] Γ} {p q : Prop}
    (h₁ : p → StructDes sig ι n (.cons (d := d) p₁ q₁ ς₁ Θ₁ κs₁ B₁ κ₁ ψ₁ ds₁)
      (.cons (d := d) p₂ q₂ ς₂ Θ₂ κs₂ B₂ κ₂ ψ₂ ds₂) @θ₁ @θ₂)
    (h₂ : q → StructDes sig ι n (.cons (d := d) p₂ q₂ ς₂ Θ₂ κs₂ B₂ κ₂ ψ₂ ds₂)
      (.cons (d := d) p₁ q₁ ς₁ Θ₁ κs₁ B₁ κ₁ ψ₁ ds₁) @θ₂ @θ₁) (h : p ∨ q) :
    ps₁ = ps₂ ∧ p₁ = p₂ ∧ q₁ = q₂ ∧ ς₁ = ς₂ ∧ ψ₁ ≍ ψ₂ := by
  have h := h.imp h₁ h₂
  clear h₁ h₂
  rcases h with h | h <;> cases h <;> exact ⟨rfl, rfl, rfl, rfl, .rfl⟩

/-- The abstraction on the first side of two that the relation of a destructor relates is equal to
itself in the graph, when the relations of the results are contained in the graph. -/
theorem AbstractionRel.graphEq_left (hd : sig.Distinct)
    (hP : ∀ m, m < n → (levelRel sig ι m).IsPer) {ps : List Parameter} {Θ : Telescope 0 [] ps}
    {B : Args 0 [] ps → Term 0 []} {SΘ : FieldsRel} {F : Terms 0 [] → TermRel}
    (hΘ : TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain) Θ SΘ)
    (hF : ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms → ∀ t u, F ts.terms t u →
      GraphEq sig ι n (B ts) t u)
    (hBresp : ∀ ts us, SΘ ts us → ∀ t u, F ts t u ↔ F us t u)
    {f g : Term 0 (Scope.extend [] ps.length)} (h : AbstractionRel (ps := ps) SΘ F f g)
    (ts us : Args 0 [] ps) (hts : GraphEqTel sig ι n Θ ts.terms us.terms) :
    GraphEq sig ι n (B ts) (f.subst ts.toSubst) (f.subst us.toSubst) := by
  have hSp := TelRel.isPer hd hP (fun _ => .plain) hΘ
  have hts := (GraphEqTel.iff hd hP hΘ _ _).1 hts
  have hl := hSp.left hts
  exact (GraphEq.isPer hd hP _).trans (hF ts hl _ _ (h ts us hts))
    ((GraphEq.isPer hd hP _).symm (hF ts hl _ _ ((hBresp _ _ hts _ _).2 (h us us (hSp.right hts)))))

section Destructors

variable {Γ : Scope} {d : Name} {ns : List Name} {ps : List Parameter} {p₁ q₁ ς₁ p₂ q₂ ς₂ : Grade}
  {Θ₁ Θ₂ : Telescope 0 Γ ps} {κs₁ κs₂ : List (Universe 0)} {B₁ B₂ : Term 0 (Γ.extend ps.length)}
  {κ₁ κ₂ : Universe 0} {ψ : ResultOwnership Grade ps.length}
  {ds₁ ds₂ : Destructors 0 (.secondOrder ps ψ :: Γ) ns} {θ₁ θ₂ : Subst 0 [] Γ} {SΘ₁ SΘ₂ : FieldsRel}

/-- The destructors after two structurally equal ones are so at the first of two abstractions that
the relation of the first destructor relates. -/
theorem StructDes.rest (hd : sig.Distinct) (hP : ∀ m, m < n → (levelRel sig ι m).IsPer)
    (h : StructDes sig ι n (.cons (d := d) p₁ q₁ ς₁ Θ₁ κs₁ B₁ κ₁ ψ ds₁)
      (.cons (d := d) p₂ q₂ ς₂ Θ₂ κs₂ B₂ κ₂ ψ ds₂) @θ₁ @θ₂)
    (hΘ : TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain) (Θ₁.subst θ₁) SΘ₁)
    {F : Terms 0 [] → TermRel}
    (hF : ∀ ts : Args 0 [] ps, SΘ₁ ts.terms ts.terms → ∀ t u, F ts.terms t u →
      GraphEq sig ι n (B₁.subst (Subst.append θ₁ ts.toSubst)) t u)
    (hBresp : ∀ ts us, SΘ₁ ts us → ∀ t u, F ts t u ↔ F us t u)
    {f g : Term 0 (Scope.extend [] ps.length)} (hfg : AbstractionRel (ps := ps) SΘ₁ F f g) :
    StructDes sig ι n ds₁ ds₂ (Subst.snoc (e := .secondOrder ps ψ) θ₁ f)
      (Subst.snoc (e := .secondOrder ps ψ) θ₂ f) :=
  (h.cons_inv hd hP).2.2 f f (hfg.graphEq_left hd hP hΘ hF hBresp)

/-- The results of two structurally equal destructors at equal arguments, whichever way they are
compared. -/
theorem StructDes.result_or (hd : sig.Distinct) (hP : ∀ m, m < n → (levelRel sig ι m).IsPer)
    {p q : Prop}
    (h₁ : p → StructDes sig ι n (.cons (d := d) p₁ q₁ ς₁ Θ₁ κs₁ B₁ κ₁ ψ ds₁)
      (.cons (d := d) p₂ q₂ ς₂ Θ₂ κs₂ B₂ κ₂ ψ ds₂) @θ₁ @θ₂)
    (h₂ : q → StructDes sig ι n (.cons (d := d) p₂ q₂ ς₂ Θ₂ κs₂ B₂ κ₂ ψ ds₂)
      (.cons (d := d) p₁ q₁ ς₁ Θ₁ κs₁ B₁ κ₁ ψ ds₁) @θ₂ @θ₁) (h : p ∨ q)
    (hΘ₁ : TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain) (Θ₁.subst θ₁) SΘ₁)
    (hΘ₂ : TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain) (Θ₂.subst θ₂) SΘ₂)
    (hS : ∀ ts us, SΘ₁ ts us ↔ SΘ₂ ts us) (ts : Args 0 [] ps) (hts : SΘ₁ ts.terms ts.terms) :
    StructType sig ι n (B₁.subst (Subst.append θ₁ ts.toSubst))
      (B₂.subst (Subst.append θ₂ ts.toSubst)) :=
  h.elim (fun hp => ((h₁ hp).cons_inv hd hP).2.1 ts ts ((GraphEqTel.iff hd hP hΘ₁ _ _).2 hts))
    fun hq => (((h₂ hq).cons_inv hd hP).2.1 ts ts
      ((GraphEqTel.iff hd hP hΘ₂ _ _).2 ((hS _ _).1 hts))).symm

end Destructors

theorem StructTel.cons_or (hd : sig.Distinct) (hP : ∀ m, m < n → (levelRel sig ι m).IsPer)
    {q₁ q₂ : Grade} {r : Parameter} {ps : List Parameter} {A₁ A₂ : Term 0 []}
    {Θ₁ Θ₂ : Telescope 0 [.var] ps} {p q : Prop}
    (h₁ : p → StructTel sig ι n (.cons q₁ r A₁ Θ₁) (.cons q₂ r A₂ Θ₂))
    (h₂ : q → StructTel sig ι n (.cons q₂ r A₂ Θ₂) (.cons q₁ r A₁ Θ₁)) (h : p ∨ q) :
    StructType sig ι n A₁ A₂ :=
  h.elim (fun hp => ((h₁ hp).cons_inv hd hP).1) fun hq => ((h₂ hq).cons_inv hd hP).1.symm

/-- Two propositions with the same truth have the same proofs. -/
theorem SameTruth.fieldRel (hd : sig.Distinct) (hP : ∀ m, m < n → (levelRel sig ι m).IsPer)
    {s s' : Quality} {v w : Term 0 []} {F F' : TermRel} (h : SameTruth sig ι n v w)
    (hF : FieldRel sig ι n (fun m _ => levelRel sig ι m) s v F)
    (hF' : FieldRel sig ι n (fun m _ => levelRel sig ι m) s' w F') (t u : Term 0 []) :
    F t u ↔ F' t u := by
  obtain ⟨m, m', b, b', hm, hm', hb, hb', hbb⟩ := h
  exact (FieldRel.unique hd hP hF .type _ ((FieldRel.prop (levelRel_prop_iff.1 hb)).levelLe hm)
    t u).trans (hbb.trans (FieldRel.unique hd hP hF' .type _
      ((FieldRel.prop (levelRel_prop_iff.1 hb')).levelLe hm') t u).symm)

/-! ## Terms -/

/-- `(struct.eq)` at the levels below `n`. -/
def StructEqBelow (sig : Signature) (ι : Interpretation) (n : Nat) : Prop :=
  ∀ m, m < n → ∀ {v w : Term 0 []} {R R' : TermRel},
    UnivRel sig ι m (fun k _ => levelRel sig ι k) v R →
    UnivRel sig ι m (fun k _ => levelRel sig ι k) w R' →
    (levelRel sig ι m).struct v w → ∀ t u, R t u ↔ R' t u

mutual

theorem UnivRel.struct (hd : sig.Distinct) (hP : ∀ m, m < n → (levelRel sig ι m).IsPer)
    (ih : StructEqBelow sig ι n) {v : Term 0 []} {R : TermRel} :
    UnivRel sig ι n (fun m _ => levelRel sig ι m) v R → ∀ {w : Term 0 []} {R' : TermRel},
      UnivRel sig ι n (fun m _ => levelRel sig ι m) w R' → StructUpTo sig ι n v w →
      ∀ t u, R t u ↔ R' t u
  | .univ hl hk, _, _, h', hs => by
    subst hk
    obtain ⟨l', rfl, he⟩ := hs.sort
    cases h' with
    | univ hl' _ => cases hl.symm.trans (he.trans hl'); exact fun _ _ => .rfl
    | data _ _ hv | codata _ _ hv => cases hv
  | .prop hl hk, _, _, h', hs => by
    subst hk
    obtain ⟨l', rfl, he⟩ := hs.sort
    cases h' with
    | prop hl' _ => cases hl.symm.trans (he.trans hl'); exact fun _ _ => .rfl
    | data _ _ hv | codata _ _ hv => cases hv
  | .codata h hI hv hadm hκ hn E hE hv₀ S hS hr hb hm, _, _, h', hs => by
    subst hv
    obtain ⟨ls', hI', as', rfl, -⟩ := hs.codata hd h hI
    cases h' with
    | data h' _ hv' => exact (hd.inst_data_codata h' h hv'.symm).elim
    | codata h' hI₂ hv' hadm₂ hκ₂ hn₂ E₂ hE₂ hv₂ S₂ hS₂ hr₂ hb₂ hm₂ =>
      obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.codataInst_unique h h' hv'
      exact fun t u => (CodataType.blockRel_structDirected hd hP (p := True) (q := True) h.1 hI hI₂
        hκ hE hE₂ hr hr₂ hm hm₂ hb hb₂
        (fun _ D b hbb hin t u => CodataType.blockRel_graphEq h.1 hI hE
          (fun hT hI'' hl hE' hbb _ t u hx => ⟨.type, _, .plain computesι_inst (.univ rfl
            (.codata hT hI'' rfl hadm hκ (hl.trans hn) E hE' hbb S hS hr hb hm)), hx⟩) hbb hin)
        (fun _ D b hbb hin t u => CodataType.blockRel_graphEq h.1 hI₂ hE₂
          (fun hT hI'' hl hE' hbb _ t u hx => ⟨.type, _, .plain computesι_inst (.univ rfl
            (.codata hT hI'' rfl hadm₂ hκ₂ (hl.trans hn₂) E₂ hE' hbb S₂ hS₂ hr₂ hb₂ hm₂)), hx⟩)
          hbb hin)
        (fun p' q' _ _ X Y hX hY hXY T hT l₁ l₂ h₁ h₂ a₁ a₂ e₁ e₂ =>
          DesRel.struct hd hP ih (hS X hX T hT l₁ h₁ a₁ e₁) (hS₂ Y hY T hT l₂ h₂ a₂ e₂)
            fun i => Nest.All.map_rel₃ (r := fun x y _ => NestLeaf.StructDirected sig ι n p' q' x y)
              hXY (Destructors.nestAt_all _ _ i)) hv₀ hv₂ hs t u).iff
  | .data h hI hv hadm hκ hn E hE hv₀ S hS hr hb hm, _, _, h', hs => by
    subst hv
    obtain ⟨ls', hI', as', rfl, -⟩ := hs.data hd h hI
    cases h' with
    | codata h' _ hv' => exact (hd.inst_data_codata h h' hv').elim
    | data h' hI₂ hv' hadm₂ hκ₂ hn₂ E₂ hE₂ hv₂ S₂ hS₂ hr₂ hb₂ hm₂ =>
      obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.dataInst_unique h h' hv'
      exact fun t u => (DataType.blockRel_structDirected hd hP (p := True) (q := True) h.1 hI hI₂ hκ
        hE hE₂ hr hr₂ hm hm₂ hb hb₂
        (fun _ D b hbb hin t u => DataType.blockRel_graphEq h.1 hI hE hm hb
          (fun hT hI'' hl hE' hbb _ t u hx => ⟨.type, _, .plain computesι_inst (.univ rfl
            (.data hT hI'' rfl hadm hκ (hl.trans hn) E hE' hbb S hS hr hb hm)), hx⟩) hbb hin)
        (fun _ D b hbb hin t u => DataType.blockRel_graphEq h.1 hI₂ hE₂ hm₂ hb₂
          (fun hT hI'' hl hE' hbb _ t u hx => ⟨.type, _, .plain computesι_inst (.univ rfl
            (.data hT hI'' rfl hadm₂ hκ₂ (hl.trans hn₂) E₂ hE' hbb S₂ hS₂ hr₂ hb₂ hm₂)), hx⟩)
          hbb hin)
        (fun p' q' _ _ X Y hX hY hXY T hT c hc l₁ l₂ h₁ h₂ a₁ a₂ e₁ e₂ =>
          TelRel.struct hd hP ih (hS X hX T hT c hc l₁ h₁ a₁ e₁) (hS₂ Y hY T hT c hc l₂ h₂ a₂ e₂)
            fun i => Nest.All.map_rel₃ (r := fun x y _ => NestLeaf.StructDirected sig ι n p' q' x y)
              hXY (Telescope.nestAt_all _ _ i)) hv₀ hv₂ hs t u).iff
termination_by structural h => h

theorem FieldRel.struct (hd : sig.Distinct) (hP : ∀ m, m < n → (levelRel sig ι m).IsPer)
    (ih : StructEqBelow sig ι n) {s : Quality} {v : Term 0 []} {F : TermRel} :
    FieldRel sig ι n (fun m _ => levelRel sig ι m) s v F →
    ∀ {s' : Quality} {w : Term 0 []} {F' : TermRel},
      FieldRel sig ι n (fun m _ => levelRel sig ι m) s' w F' → StructCanonical sig ι n v w →
      ∀ t u, F t u ↔ F' t u
  | .univ hs h, _, _, _, h', hvw => by
    obtain ⟨m, hm, hst⟩ := hvw.of_type hd h.isTypeOfSort
    obtain ⟨_, hR₁⟩ := (levelRel_struct_iff.1 hst).left
    obtain ⟨_, hR₂⟩ := (levelRel_struct_iff.1 hst).symm.left
    cases UnivRel.level hd h hR₁
    exact fun t u => (TermRel.computed_congr (UnivRel.struct hd hP ih h hR₂ ⟨_, hm, hst⟩) t u).trans
      (FieldRel.unique hd hP (.univ (s := .type) rfl hR₂) _ _ h' t u)
  | .univBelow hs m hm h, _, _, _, h', hvw => by
    have h := levelRel_univ_iff.1 h
    obtain ⟨m', _, hst⟩ := hvw.of_type hd h.isTypeOfSort
    obtain ⟨_, hR₁⟩ := (levelRel_struct_iff.1 hst).left
    obtain ⟨_, hR₂⟩ := (levelRel_struct_iff.1 hst).symm.left
    cases UnivRel.level hd h hR₁
    exact fun t u => (TermRel.computed_congr (ih m hm h hR₂ hst) t u).trans
      (FieldRel.unique hd hP (.univBelow (s := .type) rfl m hm (levelRel_univ_iff.2 hR₂)) _ _ h'
        t u)
  | .prop h, _, _, _, h', hvw =>
    (hvw.of_prop hd h.isTypeOfSort).fieldRel hd hP (.prop (s := s) h) h'
  | .propBelow m hm h, _, _, _, h', hvw =>
    (hvw.of_prop hd (levelRel_prop_iff.1 h).isTypeOfSort).fieldRel hd hP
      (.propBelow (s := s) m hm h) h'
termination_by structural h => h

theorem NestRel.struct (hd : sig.Distinct) (hP : ∀ m, m < n → (levelRel sig ι m).IsPer)
    (ih : StructEqBelow sig ι n) {s₁ : Quality} {τ₁ : Nest NestLeaf} {A₁ : Term 0 []}
    {F₁ : TermRel} :
    NestRel sig ι n (fun m _ => levelRel sig ι m) s₁ τ₁ A₁ F₁ →
    ∀ {s₂ : Quality} {τ₂ : Nest NestLeaf} {A₂ : Term 0 []} {F₂ : TermRel} {p q : Prop},
      NestRel sig ι n (fun m _ => levelRel sig ι m) s₂ τ₂ A₂ F₂ →
      Nest.Rel (NestLeaf.StructDirected sig ι n p q) τ₁ τ₂ → StructType sig ι n A₁ A₂ →
      ∀ t u, Directed p q (F₁ t u) (F₂ t u)
  | .plain hA hF, _, _, _, _, _, _, h', hτ, hs => by
    cases hτ
    cases h' with
    | plain hA' hF' =>
      exact fun t u => .of_iff (FieldRel.struct hd hP ih hF hF' (hs.canonical hd hA hA') t u)
  | .direct (Y := Y) _, _, _, _, _, _, _, h', hτ, hs => by
    cases hτ with
    | direct hle =>
      cases h' with
      | direct _ => exact fun t u => ⟨fun hp => (hle.1 hp).1 _ _ hs t u,
          fun hq => (hle.2 hq).1 _ _ hs.symm t u⟩
  | .codata (as := as) h hI hA hadm hs hκ hn E hE hA₀ S hS hr hb hm, _, _, _, _, p, q, h', hτ,
      hA₁₂ => by
    subst hA hs
    cases hτ with
    | inst hν =>
      have hk := Term.IsTypeOfSort.inst (as := as) h.1
        (h.2.2 ▸ TypeDeclaration.codata_name_mem_names h.2.1) hI rfl
      have hs := (hA₁₂.canonical hd computesι_inst h'.inst_computes).of_type hd (hκ ▸ hk)
      obtain ⟨ls', hI', as', rfl, -⟩ := hs.codata hd h hI
      refine NestRel.codata_inv hd h hI' hκ h' fun hadm₂ _ hn₂ E₂ hE₂ hv₂ S₂ hS₂ hr₂ hb₂ hm₂ => ?_
      exact TermRel.computed_directed fun v w => CodataType.blockRel_structDirected hd hP h.1 hI hI'
        hκ hE hE₂ hr hr₂ hm hm₂ hb hb₂
        (fun hp D b hbb hin t u => CodataType.blockRel_graphEq h.1 hI hE
          (fun hT hI'' hl hE' hbb hin t u => NestRel.graphEq hd hP
            (.codata hT hI'' rfl hadm rfl hκ (hl ▸ hn) E hE' hbb S hS hr hb hm)
            ((Nest.Rel₃.inst hν).withinGraph_left hp) hin) hbb hin)
        (fun hq D b hbb hin t u => CodataType.blockRel_graphEq h.1 hI' hE₂
          (fun hT hI'' hl hE' hbb hin t u => NestRel.graphEq hd hP
            (.codata hT hI'' rfl hadm₂ rfl hκ (hl ▸ hn₂) E₂ hE' hbb S₂ hS₂ hr₂ hb₂ hm₂)
            ((Nest.Rel₃.inst hν).withinGraph_right hq) hin) hbb hin)
        (fun p' q' hp hq X Y hX hY hXY T hT l₁ l₂ h₁ h₂ a₁ a₂ e₁ e₂ =>
          NestDesRel.struct hd hP ih (hS X hX T hT l₁ h₁ a₁ e₁) (hS₂ Y hY T hT l₂ h₂ a₂ e₂)
            fun i => by
              rw [Destructors.nestInAt_substLevels, Destructors.nestInAt_substLevels]
              exact Destructors.nestInAt_rel₃ (Nest.marks_rel₃_of_mem
                (r := fun x y _ => NestLeaf.StructDirected sig ι n p' q' x y) hXY)
                (Nesting.ofArgs_rel₃ (hν.imp fun _ _ _ h => h.imp hp hq)) _ i) hA₀ hv₂ hs v w
  | .data (as := as) h hI hA hadm hs hκ hn E hE hA₀ S hS hr hb hm, _, _, _, _, p, q, h', hτ,
      hA₁₂ => by
    subst hA hs
    cases hτ with
    | inst hν =>
      have hk := Term.IsTypeOfSort.inst (as := as) h.1
        (h.2.2 ▸ TypeDeclaration.name_mem_names h.2.1) hI rfl
      have hs := (hA₁₂.canonical hd computesι_inst h'.inst_computes).of_type hd (hκ ▸ hk)
      obtain ⟨ls', hI', as', rfl, -⟩ := hs.data hd h hI
      refine NestRel.data_inv hd h hI' hκ h' fun hadm₂ _ hn₂ E₂ hE₂ hv₂ S₂ hS₂ hr₂ hb₂ hm₂ => ?_
      exact TermRel.computed_directed fun v w => DataType.blockRel_structDirected hd hP h.1 hI hI'
        hκ hE hE₂ hr hr₂ hm hm₂ hb hb₂
        (fun hp D b hbb hin t u => DataType.blockRel_graphEq h.1 hI hE hm hb
          (fun hT hI'' hl hE' hbb hin t u => NestRel.graphEq hd hP
            (.data hT hI'' rfl hadm rfl hκ (hl ▸ hn) E hE' hbb S hS hr hb hm)
            ((Nest.Rel₃.inst hν).withinGraph_left hp) hin) hbb hin)
        (fun hq D b hbb hin t u => DataType.blockRel_graphEq h.1 hI' hE₂ hm₂ hb₂
          (fun hT hI'' hl hE' hbb hin t u => NestRel.graphEq hd hP
            (.data hT hI'' rfl hadm₂ rfl hκ (hl ▸ hn₂) E₂ hE' hbb S₂ hS₂ hr₂ hb₂ hm₂)
            ((Nest.Rel₃.inst hν).withinGraph_right hq) hin) hbb hin)
        (fun p' q' hp hq X Y hX hY hXY T hT c hc l₁ l₂ h₁ h₂ a₁ a₂ e₁ e₂ =>
          TelRel.struct hd hP ih (hS X hX T hT c hc l₁ h₁ a₁ e₁) (hS₂ Y hY T hT c hc l₂ h₂ a₂ e₂)
            fun i => Telescope.nestInAt_rel₃ (Nest.marks_rel₃_of_mem
                (r := fun x y _ => NestLeaf.StructDirected sig ι n p' q' x y) hXY)
              (Nesting.ofArgs_rel₃ (hν.imp fun _ _ _ h => h.imp hp hq)) _ i) hA₀ hv₂ hs v w
  | .codataProp (as := as) h hI hA hadm hκ hn E hE hA₀ S hS hr hb hm, _, _, _, _, _, _, h', hτ,
      hs =>
    NestRel.struct_prop hd hP
      (.codataProp (s := .prop) h hI hA hadm hκ hn E hE hA₀ S hS hr hb hm) h' hτ hs
      (hκ ▸ hA ▸ Term.IsTypeOfSort.inst (as := as) h.1
        (h.2.2 ▸ TypeDeclaration.codata_name_mem_names h.2.1) hI rfl)
  | .dataProp (as := as) h hI hA hadm hκ hn E hE hA₀ S hS hr hb hm, _, _, _, _, _, _, h', hτ,
      hs =>
    NestRel.struct_prop hd hP
      (.dataProp (s := .prop) h hI hA hadm hκ hn E hE hA₀ S hS hr hb hm) h' hτ hs
      (hκ ▸ hA ▸ Term.IsTypeOfSort.inst (as := as) h.1
        (h.2.2 ▸ TypeDeclaration.name_mem_names h.2.1) hI rfl)
termination_by structural h => h

theorem TelRel.struct (hd : sig.Distinct) (hP : ∀ m, m < n → (levelRel sig ι m).IsPer)
    (ih : StructEqBelow sig ι n) {s₁ : Quality} {rs₁ : Nat → Nest NestLeaf} {ps : List Parameter}
    {Θ₁ : Telescope 0 [] ps} {S₁ : FieldsRel} :
    TelRel sig ι n (fun m _ => levelRel sig ι m) s₁ rs₁ Θ₁ S₁ →
    ∀ {s₂ : Quality} {rs₂ : Nat → Nest NestLeaf} {Θ₂ : Telescope 0 [] ps} {S₂ : FieldsRel}
      {p q : Prop}, TelRel sig ι n (fun m _ => levelRel sig ι m) s₂ rs₂ Θ₂ S₂ →
      (∀ i, Nest.Rel (NestLeaf.StructDirected sig ι n p q) (rs₁ i) (rs₂ i)) →
      (p → StructTel sig ι n Θ₁ Θ₂) → (q → StructTel sig ι n Θ₂ Θ₁) →
      ∀ ts us, Directed p q (S₁ ts us) (S₂ ts us)
  | .nil, _, _, _, _, _, _, h', _, _, _ => by cases h'; exact fun _ _ => .of_iff .rfl
  | .cons hA hF G hG hresp hrs, _, _, _, _, p, q, h', hR, h₁, h₂ => by
    refine fun ts us => .of_or fun hpq => ?_
    cases h' with
    | nested hrs' => exact (hrs' ((hR 0).eq_plain.1.2 hrs)).elim
    | cons hA' hF' G' hG' hresp' hrs' =>
      have hs := StructTel.cons_or hd hP h₁ h₂ hpq
      have hFF := FieldRel.struct hd hP ih hF hF' (hs.canonical hd hA hA')
      refine FieldsRel.cons_directed (fun t u => .of_iff (hFF t u)) (fun t _ h h' => ?_) ts us
      have ht := (FieldRel.isPer hd hP hF).left h
      have ht' := (FieldRel.isPer hd hP hF').left h'
      exact TelRel.struct hd hP ih (hG t ht) (hG' t ht') (fun i => hR (i + 1))
        (fun hp => ((h₁ hp).cons_inv hd hP).2 _ _ ((GraphEq.iff hd hP hA hF _ _).2 ht))
        (fun hq => ((h₂ hq).cons_inv hd hP).2 _ _ ((GraphEq.iff hd hP hA' hF' _ _).2 ht'))
  | .nested hrs hF G hG, _, _, _, _, p, q, h', hR, h₁, h₂ => by
    refine fun ts us => .of_or fun hpq => ?_
    cases h' with
    | cons _ _ _ _ _ hrs' => exact (hrs ((hR 0).eq_plain.1.1 hrs')).elim
    | nested hrs' hF' G' hG' =>
      have hs := StructTel.cons_or hd hP h₁ h₂ hpq
      refine FieldsRel.cons_directed (NestRel.struct hd hP ih hF hF' (hR 0) hs)
        (fun t _ h h' => TelRel.struct hd hP ih (hG t) (hG' t) (fun i => hR (i + 1))
          (fun hp => ((h₁ hp).cons_inv hd hP).2 _ _ ((GraphEq.isPer hd hP _).left
            (hF.graphEq hd hP ((hR 0).withinGraph_left hp) hs.inGraph h)))
          (fun hq => ((h₂ hq).cons_inv hd hP).2 _ _ ((GraphEq.isPer hd hP _).left
            (hF'.graphEq hd hP ((hR 0).withinGraph_right hq) hs.symm.inGraph h')))) ts us
termination_by structural h => h

/-- The telescopes without position, which either comparison of them compares both ways. -/
theorem TelRel.struct_iff (hd : sig.Distinct) (hP : ∀ m, m < n → (levelRel sig ι m).IsPer)
    (ih : StructEqBelow sig ι n) {s₁ : Quality} {rs₁ : Nat → Nest NestLeaf} {ps : List Parameter}
    {Θ₁ : Telescope 0 [] ps} {S₁ : FieldsRel} :
    TelRel sig ι n (fun m _ => levelRel sig ι m) s₁ rs₁ Θ₁ S₁ → (∀ i, rs₁ i = .plain) →
    ∀ {s₂ : Quality} {Θ₂ : Telescope 0 [] ps} {S₂ : FieldsRel},
      TelRel sig ι n (fun m _ => levelRel sig ι m) s₂ (fun _ => .plain) Θ₂ S₂ →
      StructTel sig ι n Θ₁ Θ₂ ∨ StructTel sig ι n Θ₂ Θ₁ → ∀ ts us, S₁ ts us ↔ S₂ ts us
  | .nil, _, _, _, _, h', _ => by cases h'; exact fun _ _ => .rfl
  | .nested hrs _ _ _, hR, _, _, _, _, _ => (hrs (hR 0)).elim
  | .cons hA hF G hG hresp hrs, hR, _, _, _, h', h₁₂ => by
    cases h' with
    | nested hrs' => exact (hrs' rfl).elim
    | cons hA' hF' G' hG' hresp' hrs' =>
      have hs := StructTel.cons_or hd hP (p := StructTel sig ι n _ _) id id h₁₂
      have hFF := FieldRel.struct hd hP ih hF hF' (hs.canonical hd hA hA')
      refine fun ts us => (FieldsRel.cons_directed (p := True) (q := True)
        (fun t u => .of_iff (hFF t u)) (fun t _ h h' ts us => .of_iff ?_) ts us).iff
      have ht := (FieldRel.isPer hd hP hF).left h
      have ht' := (FieldRel.isPer hd hP hF').left h'
      exact TelRel.struct_iff hd hP ih (hG t ht) (fun i => hR (i + 1)) (hG' t ht')
        (h₁₂.imp (fun h => (h.cons_inv hd hP).2 _ _ ((GraphEq.iff hd hP hA hF _ _).2 ht))
          fun h => (h.cons_inv hd hP).2 _ _ ((GraphEq.iff hd hP hA' hF' _ _).2 ht')) ts us
termination_by structural h => h

theorem DesRel.struct (hd : sig.Distinct) (hP : ∀ m, m < n → (levelRel sig ι m).IsPer)
    (ih : StructEqBelow sig ι n) {s₁ : Quality} {rs₁ : Nat → Nest NestLeaf} {Γ : Scope}
    {ns : List Name} {ds₁ : Destructors 0 Γ ns} {θ₁ : Subst 0 [] Γ} {S₁ : ObsRel} :
    DesRel sig ι n (fun m _ => levelRel sig ι m) s₁ rs₁ ds₁ @θ₁ S₁ →
    ∀ {s₂ : Quality} {rs₂ : Nat → Nest NestLeaf} {ds₂ : Destructors 0 Γ ns} {θ₂ : Subst 0 [] Γ}
      {S₂ : ObsRel} {p q : Prop}, DesRel sig ι n (fun m _ => levelRel sig ι m) s₂ rs₂ ds₂ @θ₂ S₂ →
      (∀ i, Nest.Rel (NestLeaf.StructDirected sig ι n p q) (rs₁ i) (rs₂ i)) →
      (p → StructDes sig ι n ds₁ ds₂ @θ₁ @θ₂) → (q → StructDes sig ι n ds₂ ds₁ @θ₂ @θ₁) →
      ∀ o₁ o₂, Directed p q (S₁ o₁ o₂) (S₂ o₁ o₂)
  | .nil, _, _, _, _, _, _, _, h', _, _, _ => by cases h'; exact fun _ _ => .of_iff .rfl
  | .cons hΘ F hB hF _ hBresp G hG _ hrs _, _, _, _, θ₂, _, p, q, h', hR, h₁, h₂ => by
    refine fun o₁ o₂ => .of_or fun hpq => ?_
    cases h' with
    | recursive hrs' | nested hrs' => exact nomatch hrs'.symm.trans ((hR 0).eq_plain.1.2 hrs)
    | cons hΘ' F' hB' hF' _ hBresp' G' hG' _ hrs' _ =>
      obtain ⟨rfl, -, -, -, hψ⟩ := StructDes.grades_or h₁ h₂ hpq
      cases hψ
      have hSS := TelRel.struct_iff hd hP ih hΘ (fun _ => rfl) hΘ'
        (hpq.imp (fun hp => ((h₁ hp).cons_inv hd hP).1) fun hq => ((h₂ hq).cons_inv hd hP).1)
      have hBB := StructDes.result_or hd hP h₁ h₂ hpq hΘ hΘ' hSS
      have hSp := TelRel.isPer hd hP (fun _ => .plain) hΘ
      have hSp' := TelRel.isPer hd hP (fun _ => .plain) hΘ'
      have hEp := AbstractionRel.isPer hSp (fun ts hts =>
        have ⟨_, hv⟩ := hB ts hts; FieldRel.isPer hd hP (hF ts hts _ hv)) hBresp
      have hEp' := AbstractionRel.isPer hSp' (fun ts hts =>
        have ⟨_, hv⟩ := hB' ts hts; FieldRel.isPer hd hP (hF' ts hts _ hv)) hBresp'
      refine ObsRel.cons_directed (AbstractionRel.directed hSp hSS fun ts hts hts' t u =>
        have ⟨_, hv⟩ := hB ts hts
        have ⟨_, hv'⟩ := hB' ts hts'
        .of_iff (FieldRel.struct hd hP ih (hF ts hts _ hv) (hF' ts hts' _ hv')
          ((hBB ts hts).canonical hd hv hv') t u)) (fun f g h h' => ?_) o₁ o₂
      exact DesRel.struct hd hP ih (hG f (hEp.left h)) (hG' f (hEp'.left h')) (fun i => hR (i + 1))
        (fun hp => (h₁ hp).rest hd hP hΘ (fun ts hts _ _ h =>
          have ⟨_, hv⟩ := hB ts hts; ⟨_, _, .plain hv (hF ts hts _ hv), h⟩) hBresp h)
        fun hq => (h₂ hq).rest hd hP hΘ' (fun ts hts _ _ h =>
          have ⟨_, hv⟩ := hB' ts hts; ⟨_, _, .plain hv (hF' ts hts _ hv), h⟩) hBresp' h'
  | .recursive hrs hΘ F hF hBresp G hG, _, _, _, θ₂, _, p, q, h', hR, h₁, h₂ => by
    refine fun o₁ o₂ => .of_or fun hpq => ?_
    have hle := hR 0
    rw [hrs] at hle
    cases h' with
    | cons _ _ _ _ _ _ _ _ _ hrs' _ | nested hrs' => rw [hrs'] at hle; cases hle
    | recursive hrs' hΘ' F' hF' hBresp' G' hG' =>
      rw [hrs'] at hle
      cases hle with | direct hle => ?_
      obtain ⟨rfl, -, -, -, hψ⟩ := StructDes.grades_or h₁ h₂ hpq
      cases hψ
      have hSS := TelRel.struct_iff hd hP ih hΘ (fun _ => rfl) hΘ'
        (hpq.imp (fun hp => ((h₁ hp).cons_inv hd hP).1) fun hq => ((h₂ hq).cons_inv hd hP).1)
      have hBB := StructDes.result_or hd hP h₁ h₂ hpq hΘ hΘ' hSS
      have hSp := TelRel.isPer hd hP (fun _ => .plain) hΘ
      have hSp' := TelRel.isPer hd hP (fun _ => .plain) hΘ'
      refine ObsRel.cons_directed (G := fun _ => G) (G' := fun _ => G')
        (AbstractionRel.directed hSp hSS fun ts hts hts' t u =>
        ⟨fun hp h => (hF' ts hts' _ _).2 ((hle.1 hp).1 _ _ (hBB ts hts) _ _ ((hF ts hts _ _).1 h)),
          fun hq h => (hF ts hts _ _).2
            ((hle.2 hq).1 _ _ (hBB ts hts).symm _ _ ((hF' ts hts' _ _).1 h))⟩)
        (fun f g h h' => ?_) o₁ o₂
      exact DesRel.struct hd hP ih (hG f) (hG' f) (fun i => hR (i + 1))
        (fun hp => (h₁ hp).rest hd hP hΘ (fun ts hts _ _ h =>
          (hle.1 hp).2.1 _ (hBB ts hts).inGraph _ _ ((hF ts hts _ _).1 h)) hBresp h)
        fun hq => (h₂ hq).rest hd hP hΘ' (fun ts hts _ _ h =>
          (hle.2 hq).2.1 _ (hBB ts ((hSS _ _).2 hts)).symm.inGraph _ _ ((hF' ts hts _ _).1 h))
          hBresp' h'
  | .nested hrs hΘ F hF hBresp G hG, _, _, _, θ₂, _, p, q, h', hR, h₁, h₂ => by
    refine fun o₁ o₂ => .of_or fun hpq => ?_
    cases h' with
    | cons _ _ _ _ _ _ _ _ _ hrs' _ => exact nomatch hrs.symm.trans ((hR 0).eq_plain.1.1 hrs')
    | recursive hrs' =>
      have hle := hR 0
      rw [hrs, hrs'] at hle
      cases hle
    | nested hrs' hΘ' F' hF' hBresp' G' hG' =>
      obtain ⟨rfl, -, -, -, hψ⟩ := StructDes.grades_or h₁ h₂ hpq
      cases hψ
      have hSS := TelRel.struct_iff hd hP ih hΘ (fun _ => rfl) hΘ'
        (hpq.imp (fun hp => ((h₁ hp).cons_inv hd hP).1) fun hq => ((h₂ hq).cons_inv hd hP).1)
      have hBB := StructDes.result_or hd hP h₁ h₂ hpq hΘ hΘ' hSS
      have hSp := TelRel.isPer hd hP (fun _ => .plain) hΘ
      have hSp' := TelRel.isPer hd hP (fun _ => .plain) hΘ'
      refine ObsRel.cons_directed (G := fun _ => G) (G' := fun _ => G')
        (AbstractionRel.directed hSp hSS fun ts hts hts' =>
        NestRel.struct hd hP ih (hF ts hts) (hF' ts hts') (hR 0) (hBB ts hts))
        (fun f g h h' => ?_) o₁ o₂
      exact DesRel.struct hd hP ih (hG f) (hG' f) (fun i => hR (i + 1))
        (fun hp => (h₁ hp).rest hd hP hΘ (fun ts hts _ _ => (hF ts hts).graphEq hd hP
          ((hR 0).withinGraph_left hp) (hBB ts hts).inGraph) hBresp h)
        fun hq => (h₂ hq).rest hd hP hΘ' (fun ts hts _ _ => (hF' ts hts).graphEq hd hP
          ((hR 0).withinGraph_right hq) (hBB ts ((hSS _ _).2 hts)).symm.inGraph) hBresp' h'
termination_by structural h => h

theorem NestDesRel.struct (hd : sig.Distinct) (hP : ∀ m, m < n → (levelRel sig ι m).IsPer)
    (ih : StructEqBelow sig ι n) {s₁ : Quality} {m₁ : Name → Option NestLeaf} {Γ : Scope}
    {ν₁ : Nesting NestLeaf Γ} {ns : List Name} {ds₁ : Destructors 0 Γ ns} {θ₁ : Subst 0 [] Γ}
    {S₁ : ObsRel} :
    NestDesRel sig ι n (fun m _ => levelRel sig ι m) s₁ m₁ @ν₁ ds₁ @θ₁ S₁ →
    ∀ {s₂ : Quality} {m₂ : Name → Option NestLeaf} {ν₂ : Nesting NestLeaf Γ}
      {ds₂ : Destructors 0 Γ ns} {θ₂ : Subst 0 [] Γ} {S₂ : ObsRel} {p q : Prop},
      NestDesRel sig ι n (fun m _ => levelRel sig ι m) s₂ m₂ @ν₂ ds₂ @θ₂ S₂ →
      (∀ i, Nest.Rel (NestLeaf.StructDirected sig ι n p q) (ds₁.nestInAt m₁ @ν₁ i)
        (ds₂.nestInAt m₂ @ν₂ i)) →
      (p → StructDes sig ι n ds₁ ds₂ @θ₁ @θ₂) → (q → StructDes sig ι n ds₂ ds₁ @θ₂ @θ₁) →
      ∀ o₁ o₂, Directed p q (S₁ o₁ o₂) (S₂ o₁ o₂)
  | .nil, _, _, _, _, _, _, _, _, h', _, _, _ => by cases h'; exact fun _ _ => .of_iff .rfl
  | .cons hν hΘ F hF _ hBresp G hG _ _, _, _, _, _, θ₂, _, p, q, h', hR, h₁, h₂ => by
    refine fun o₁ o₂ => .of_or fun hpq => ?_
    cases h' with
    | nested hν' => exact (hν' ((hR 0).eq_plain.1.2 hν)).elim
    | cons hν' hΘ' F' hF' _ hBresp' G' hG' _ _ =>
      obtain ⟨rfl, -, -, -, hψ⟩ := StructDes.grades_or h₁ h₂ hpq
      cases hψ
      have hSS := TelRel.struct_iff hd hP ih hΘ (fun _ => rfl) hΘ'
        (hpq.imp (fun hp => ((h₁ hp).cons_inv hd hP).1) fun hq => ((h₂ hq).cons_inv hd hP).1)
      have hBB := StructDes.result_or hd hP h₁ h₂ hpq hΘ hΘ' hSS
      have hSp := TelRel.isPer hd hP (fun _ => .plain) hΘ
      have hSp' := TelRel.isPer hd hP (fun _ => .plain) hΘ'
      have hEp := AbstractionRel.isPer hSp (fun ts hts => NestRel.isPer hd hP .plain (hF ts hts))
        hBresp
      have hEp' := AbstractionRel.isPer hSp'
        (fun ts hts => NestRel.isPer hd hP .plain (hF' ts hts)) hBresp'
      refine ObsRel.cons_directed (AbstractionRel.directed hSp hSS fun ts hts hts' =>
        NestRel.struct hd hP ih (hF ts hts) (hF' ts hts') .plain (hBB ts hts))
        (fun f g h h' => ?_) o₁ o₂
      exact NestDesRel.struct hd hP ih (hG f (hEp.left h)) (hG' f (hEp'.left h'))
        (fun i => hR (i + 1))
        (fun hp => (h₁ hp).rest hd hP hΘ (fun ts hts _ _ h => ⟨_, _, hF ts hts, h⟩) hBresp h)
        fun hq => (h₂ hq).rest hd hP hΘ' (fun ts hts _ _ h => ⟨_, _, hF' ts hts, h⟩) hBresp' h'
  | .nested hν hΘ F hF _ hBresp G hG _, _, _, _, _, θ₂, _, p, q, h', hR, h₁, h₂ => by
    refine fun o₁ o₂ => .of_or fun hpq => ?_
    cases h' with
    | cons hν' => exact (hν ((hR 0).eq_plain.1.1 hν')).elim
    | nested hν' hΘ' F' hF' _ hBresp' G' hG' _ =>
      obtain ⟨rfl, -, -, -, hψ⟩ := StructDes.grades_or h₁ h₂ hpq
      cases hψ
      have hSS := TelRel.struct_iff hd hP ih hΘ (fun _ => rfl) hΘ'
        (hpq.imp (fun hp => ((h₁ hp).cons_inv hd hP).1) fun hq => ((h₂ hq).cons_inv hd hP).1)
      have hBB := StructDes.result_or hd hP h₁ h₂ hpq hΘ hΘ' hSS
      have hSp := TelRel.isPer hd hP (fun _ => .plain) hΘ
      have hSp' := TelRel.isPer hd hP (fun _ => .plain) hΘ'
      refine ObsRel.cons_directed (G := fun _ => G) (G' := fun _ => G')
        (AbstractionRel.directed hSp hSS fun ts hts hts' =>
        NestRel.struct hd hP ih (hF ts hts) (hF' ts hts') (hR 0) (hBB ts hts))
        (fun f g h h' => ?_) o₁ o₂
      exact NestDesRel.struct hd hP ih (hG f) (hG' f) (fun i => hR (i + 1))
        (fun hp => (h₁ hp).rest hd hP hΘ (fun ts hts _ _ => (hF ts hts).graphEq hd hP
          ((hR 0).withinGraph_left hp) (hBB ts hts).inGraph) hBresp h)
        fun hq => (h₂ hq).rest hd hP hΘ' (fun ts hts _ _ => (hF' ts hts).graphEq hd hP
          ((hR 0).withinGraph_right hq) (hBB ts ((hSS _ _).2 hts)).symm.inGraph) hBresp' h'
termination_by structural h => h

end

/-- Two structurally equal types of a level that the graph of the level `n` holds have the same
terms, equal by the same equality. -/
theorem structEqBelow (hd : sig.Distinct) :
    ∀ n, (∀ m, m < n → (levelRel sig ι m).IsPer) → StructEqBelow sig ι n
  | 0, _ => fun _ hm => absurd hm (Nat.not_lt_zero _)
  | n + 1, hP => fun m hm _ _ _ _ h h' hs => by
    have ih := structEqBelow hd n fun k hk => hP k (Nat.lt_succ_of_lt hk)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hlt | rfl
    · exact ih m hlt h h' hs
    · exact UnivRel.struct hd (fun k hk => hP k (Nat.lt_succ_of_lt hk)) ih h h'
        ⟨_, Nat.le_refl _, hs⟩

/-- `(struct.eq)` at the types of the level `n`, given the partial equivalence relations of the
levels below it. -/
theorem UnivRel.struct_iff (hd : sig.Distinct) (hP : ∀ m, m < n → (levelRel sig ι m).IsPer)
    {v w : Term 0 []} {R R' : TermRel} (h : UnivRel sig ι n (fun m _ => levelRel sig ι m) v R)
    (h' : UnivRel sig ι n (fun m _ => levelRel sig ι m) w R')
    (hs : (levelRel sig ι n).struct v w) (t u : Term 0 []) : R t u ↔ R' t u :=
  UnivRel.struct hd hP (structEqBelow hd n hP) h h' ⟨_, Nat.le_refl _, hs⟩ t u

/-- Two structurally equal types have the same terms, equal by the same equality, in the graph. -/
theorem StructType.graphEq_iff (hd : sig.Distinct) (hP : ∀ m, m < n → (levelRel sig ι m).IsPer)
    {A₁ A₂ : Term 0 []} (h : StructType sig ι n A₁ A₂) (t u : Term 0 []) :
    GraphEq sig ι n A₁ t u ↔ GraphEq sig ι n A₂ t u := by
  obtain ⟨_, _, h₁⟩ := h.inGraph
  obtain ⟨_, _, h₂⟩ := h.symm.inGraph
  exact (GraphEq.iff_nest hd hP h₁ _ _).trans ((NestRel.struct hd hP (structEqBelow hd n hP)
    (p := True) (q := True) h₁ h₂ .plain h t u).iff.trans (GraphEq.iff_nest hd hP h₂ _ _).symm)

end Sic.Core
