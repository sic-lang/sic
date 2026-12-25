module

public import Sic.Core.Meaning.Equality
public import Sic.Core.Nesting.Relation
import Sic.Core.Meaning.Equality.Properties

/-!
# Common Relations of the Nested Types

This module gives the types that `held` relates the relations that their positions have in common,
and the types of a block, that a family of pairs relates, the relations that the graphs give them in
common.
A position either holds no relation, and its types have a common relation in the graph of the types,
or holds a relation on each side, which are the same at the types of the position.
The clauses of the graphs take a partial equivalence relation between the instances of a block,
which the pairs of the family generate, and the relations of the fields or of the observations of
two instances that a chain of pairs relates are the same when those of each pair are.

ADE have no declared types, and no nesting.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

/-! ## Relations of the Positions

The relations given at the positions of the nestings of two types are relations of a graph, which
read a closed type of a position by its levels only up to their values. -/

/-- A position `a` where `p` holds has no relation, and `C` relates the types that `E` relates at
it, and the relations `L₁` and `L₂` of the two sides, that `r` relates at a position, do not depend
on how the levels of a type are written, and are the same at the types that `E` relates at it, the
first of which satisfies `G`. -/
structure Nest.CommonRelations {α ρ : Type} (C : Term 0 [] → Term 0 [] → Prop)
    (G : Term 0 [] → Prop) (E : α → Term 0 [] → Term 0 [] → Prop) (p : α → Prop)
    (r : α → (Term 0 [] → ρ) → (Term 0 [] → ρ) → Prop) : Prop where
  /-- The relations do not depend on how the levels of a type are written. -/
  levelInvariant : ∀ a L₁ L₂, r a L₁ L₂ → Term.LevelInvariant L₁ ∧ Term.LevelInvariant L₂
  /-- The types of a position without relation are related. -/
  common : ∀ a, p a → ∀ B₁ B₂, E a B₁ B₂ → C B₁ B₂
  /-- The relations of the two sides are the same at the types of a position. -/
  same : ∀ a L₁ L₂, r a L₁ L₂ → ∀ B₁ B₂, E a B₁ B₂ →
    L₁ B₁ = L₂ B₂ ∧ L₁ B₁ = L₁ B₂ ∧ L₂ B₁ = L₂ B₂
  /-- The first type of a position with relations satisfies `G`. -/
  first : ∀ a L₁ L₂, r a L₁ L₂ → ∀ B₁ B₂, E a B₁ B₂ → G B₁

section

variable {α ρ : Type} {C : Term 0 [] → Term 0 [] → Prop} {G : Term 0 [] → Prop}
  {E : α → Term 0 [] → Term 0 [] → Prop}
  {p : α → Prop} {r : α → (Term 0 [] → ρ) → (Term 0 [] → ρ) → Prop}

/-- The relations of the first side are common to both sides. -/
theorem Nest.CommonRelations.left (h : Nest.CommonRelations C G E p r) :
    Nest.CommonRelations C G E p fun a L L' => L = L' ∧ ∃ L₂, r a L L₂ where
  levelInvariant := fun a _ _ ⟨e, _, hr⟩ =>
    e ▸ ⟨(h.levelInvariant a _ _ hr).1, (h.levelInvariant a _ _ hr).1⟩
  common := h.common
  same := fun a _ _ ⟨e, _, hr⟩ B₁ B₂ hE =>
    have := (h.same a _ _ hr B₁ B₂ hE).2.1
    e ▸ ⟨this, this, this⟩
  first := fun a _ _ ⟨_, _, hr⟩ => h.first a _ _ hr

/-- The relations of the second side are common to both sides. -/
theorem Nest.CommonRelations.right (h : Nest.CommonRelations C G E p r) :
    Nest.CommonRelations C G E p fun a L L' => L = L' ∧ ∃ L₁, r a L₁ L where
  levelInvariant := fun a _ _ ⟨e, _, hr⟩ =>
    e ▸ ⟨(h.levelInvariant a _ _ hr).2, (h.levelInvariant a _ _ hr).2⟩
  common := h.common
  same := fun a _ _ ⟨e, _, hr⟩ B₁ B₂ hE =>
    have := (h.same a _ _ hr B₁ B₂ hE).2.2
    e ▸ ⟨this, this, this⟩
  first := fun a _ _ ⟨_, _, hr⟩ => h.first a _ _ hr

/-- The relations are common when the first type of each position with relations satisfies less. -/
theorem Nest.CommonRelations.mono {G' : Term 0 [] → Prop} (h : Nest.CommonRelations C G E p r)
    (hG : ∀ B, G B → G' B) : Nest.CommonRelations C G' E p r :=
  { h with first := fun a L₁ L₂ hr B₁ B₂ hE => hG B₁ (h.first a L₁ L₂ hr B₁ B₂ hE) }

variable {νs : List (Nest α)} {v₁ v₂ : List (Nest (Term 0 [] → ρ))}

/-- The nestings `v₁` and `v₂` of the arguments of an instance are the nestings `νs` at common
relations of their positions. -/
def Nest.CommonArgs (C : Term 0 [] → Term 0 [] → Prop) (G : Term 0 [] → Prop)
    (E : α → Term 0 [] → Term 0 [] → Prop) (νs : List (Nest α))
    (v₁ v₂ : List (Nest (Term 0 [] → ρ))) : Prop :=
  ∃ p r, Nest.CommonRelations C G E p r ∧ Nest.ListDrop₃ p r νs v₁ v₂

theorem Nest.CommonArgs.left : Nest.CommonArgs C G E νs v₁ v₂ → Nest.CommonArgs C G E νs v₁ v₁ :=
  fun ⟨_, _, h, hν⟩ => ⟨_, _, h.left, hν.double_left fun _ _ _ hr => ⟨rfl, _, hr⟩⟩

theorem Nest.CommonArgs.right : Nest.CommonArgs C G E νs v₁ v₂ → Nest.CommonArgs C G E νs v₂ v₂ :=
  fun ⟨_, _, h, hν⟩ => ⟨_, _, h.right, hν.double_last fun _ _ _ hr => ⟨rfl, _, hr⟩⟩

theorem Nest.CommonArgs.levelInvariant :
    Nest.CommonArgs C G E νs v₁ v₂ →
      Nest.ListRel₃ (fun a _ _ => Term.LevelInvariant a) v₁ v₁ v₁ :=
  fun ⟨_, _, h, hν⟩ => hν.all_left (q := Term.LevelInvariant)
    fun a L₁ L₂ hr => (h.levelInvariant a L₁ L₂ hr).1

theorem Nest.marks_levelInvariant {names : List Name} {f : Name → Term 0 [] → ρ}
    (hf : ∀ D, Term.LevelInvariant (f D)) :
    ∀ D Y, Nest.marks names f D = some Y → Term.LevelInvariant Y := fun D Y h => by
  unfold Nest.marks at h
  split at h
  · cases h
    exact hf D
  · cases h

end

/-! ## Relations of the Instances of a Block

The clauses of the graphs for the instances of a block take a relation between the instances and a
family of the relations at the positions of the block. -/

/-- The relation between the types of a block that the pairs of `P` generate, up to the values of
the levels of the types. -/
def IndexRel.generated (P : Name → Term 0 [] → Term 0 [] → Prop) : IndexRel (Term 0 []) :=
  let E : IndexRel (Term 0 []) := fun D B₁ B₂ =>
    ∃ C₁ C₂, P D C₁ C₂ ∧ Term.LevelEquiv C₁ B₁ ∧ Term.LevelEquiv C₂ B₂
  IndexRel.Join E E

section

variable {P : Name → Term 0 [] → Term 0 [] → Prop}

theorem IndexRel.generated.of_pair {D : Name} {C₁ C₂ B₁ B₂ : Term 0 []} (h : P D C₁ C₂)
    (h₁ : Term.LevelEquiv C₁ B₁) (h₂ : Term.LevelEquiv C₂ B₂) :
    IndexRel.generated P D B₁ B₂ :=
  .left ⟨C₁, C₂, h, h₁, h₂⟩

/-- A property of the pairs of types of a block that is symmetric and transitive, and that the pairs
of `P` satisfy up to the values of the levels, is one of the pairs that they generate. -/
theorem IndexRel.generated.rec' {Q : IndexRel (Term 0 [])}
    (hP : ∀ D C₁ C₂ B₁ B₂, P D C₁ C₂ → Term.LevelEquiv C₁ B₁ → Term.LevelEquiv C₂ B₂ → Q D B₁ B₂)
    (hs : ∀ D B₁ B₂, Q D B₁ B₂ → Q D B₂ B₁)
    (ht : ∀ D B₁ B₂ B₃, Q D B₁ B₂ → Q D B₂ B₃ → Q D B₁ B₃) {D : Name} {B₁ B₂ : Term 0 []}
    (h : IndexRel.generated P D B₁ B₂) : Q D B₁ B₂ := by
  induction h with
  | left h | right h =>
    obtain ⟨C₁, C₂, h, h₁, h₂⟩ := h
    exact hP _ C₁ C₂ _ _ h h₁ h₂
  | symm _ ih => exact hs _ _ _ ih
  | trans _ _ ih ih' => exact ht _ _ _ _ ih ih'

theorem IndexRel.generated.levelEquiv {D : Name} {B₁ B₂ : Term 0 []}
    (h : IndexRel.generated P D B₁ B₂) : ∀ B, Term.LevelEquiv B₂ B →
      IndexRel.generated P D B₁ B :=
  (IndexRel.generated.rec' (Q := fun D B₁ B₂ =>
      (∀ B, Term.LevelEquiv B₁ B → IndexRel.generated P D B B₂) ∧
        ∀ B, Term.LevelEquiv B₂ B → IndexRel.generated P D B₁ B)
    (fun _ _ _ _ _ h h₁ h₂ =>
      ⟨fun _ e => .of_pair h (h₁.trans e) h₂, fun _ e => .of_pair h h₁ (h₂.trans e)⟩)
    (fun _ _ _ ih => ⟨fun B e => .symm (ih.2 B e), fun B e => .symm (ih.1 B e)⟩)
    (fun _ _ B₂ _ ih ih' =>
      ⟨fun B e => .trans (ih.1 B e) (ih'.1 B₂ (.refl _)),
        fun B e => .trans (ih.2 B₂ (.refl _)) (ih'.2 B e)⟩) h).2

/-- The relation that pairs of instances of the types of a block generate is a datum of the block,
when the instances are at the sorts and the grades of the block and at levels of the values of its
levels. -/
theorem IndexRel.generated.indexData {decl : TypeDeclaration} {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade}
    (hP : ∀ D B₁ B₂, P D B₁ B₂ → ∃ (l₁ l₂ : List (Level 0)) (a₁ a₂ : InstanceArgs 0 [] decl.scope),
      Level.ListEquiv l₁ ls ∧ Level.ListEquiv l₂ ls ∧ B₁ = .inst D qs l₁ ps a₁ ∧
        B₂ = .inst D qs l₂ ps a₂) : decl.IndexData qs ls ps (IndexRel.generated P) where
  isPer _ := ⟨.symm, .trans⟩
  support D A h := (IndexRel.generated.rec'
    (Q := fun D B₁ B₂ =>
      (∃ (l : List (Level 0)) (a : InstanceArgs 0 [] decl.scope), Level.ListEquiv l ls ∧
        B₁ = .inst D qs l ps a) ∧
      ∃ (l : List (Level 0)) (a : InstanceArgs 0 [] decl.scope), Level.ListEquiv l ls ∧
        B₂ = .inst D qs l ps a)
    (fun D C₁ C₂ _ _ h h₁ h₂ => by
      obtain ⟨l₁, l₂, a₁, a₂, e₁, e₂, rfl, rfl⟩ := hP D C₁ C₂ h
      cases h₁ with
      | inst _ _ _ hl₁ _ =>
      cases h₂ with
      | inst _ _ _ hl₂ _ =>
        exact ⟨⟨_, _, hl₁.symm.trans e₁, rfl⟩, ⟨_, _, hl₂.symm.trans e₂, rfl⟩⟩)
    (fun _ _ _ ih => ⟨ih.2, ih.1⟩) (fun _ _ _ _ ih ih' => ⟨ih.1, ih'.2⟩) h).1
  levelEquiv _ _ _ B' h e := h.levelEquiv B' e

/-! ### Relations at the Positions of a Block -/

/-- The relations `leaf X D` that a family `X` gives the types of a block named `D` do not depend on
how the levels of an instance are written, and those of two families are the same at two instances
when the families are at the instances equal to them up to the values of their levels. -/
structure Family.CommonLeaves {β ρ : Type}
    (leaf : Family (Term 0 []) β → Name → Term 0 [] → ρ) : Prop where
  /-- The relations do not depend on how the levels of an instance are written. -/
  levelInvariant : ∀ X D, Term.LevelInvariant (leaf X D)
  /-- The relations of two families are the same at two instances where the families are. -/
  congr : ∀ (X₁ X₂ : Family (Term 0 []) β) (D : Name) (B₁ B₂ : Term 0 []),
    (∀ B₁' B₂', Term.LevelEquiv B₁ B₁' → Term.LevelEquiv B₂ B₂' → ∀ a,
      X₁ D B₁' a ↔ X₂ D B₂' a) → leaf X₁ D B₁ = leaf X₂ D B₂

theorem BlockFamily.commonLeaves {sig : Signature} {ι : Interpretation} :
    Family.CommonLeaves (BlockFamily.leaf sig ι) where
  levelInvariant X D _ _ h := BlockFamily.leaf_levelEquiv X D h
  congr _ _ _ B₁ B₂ h := funext fun t => funext fun u => propext
    ⟨fun hx B₂' e₂ => (TermRel.computed_congr
        (fun v w => h B₁ B₂' (Term.LevelEquiv.refl _) e₂ (v, w)) t u).1
      (hx B₁ (Term.LevelEquiv.refl _)),
    fun hx B₁' e₁ => (TermRel.computed_congr
        (fun v w => h B₁' B₂ e₁ (Term.LevelEquiv.refl _) (v, w)) t u).2
      (hx B₂ (Term.LevelEquiv.refl _))⟩

theorem BlockTruths.commonLeaves : Family.CommonLeaves BlockTruths.leaf where
  levelInvariant X D _ _ h := BlockTruths.leaf_levelEquiv X D h
  congr _ _ _ B₁ B₂ h := funext fun _ => funext fun _ => propext
    ⟨fun hx B₂' e₂ => (h B₁ B₂' (Term.LevelEquiv.refl _) e₂ ()).1 (hx B₁ (Term.LevelEquiv.refl _)),
    fun hx B₁' e₁ => (h B₁' B₂ e₁ (Term.LevelEquiv.refl _) ()).2 (hx B₂ (Term.LevelEquiv.refl _))⟩

section

variable {α β ρ : Type} {C : Term 0 [] → Term 0 [] → Prop} {G : Term 0 [] → Prop}
  {E : α → Term 0 [] → Term 0 [] → Prop} {p : α → Prop}
  {r : α → (Term 0 [] → ρ) → (Term 0 [] → ρ) → Prop}
  {leaf : Family (Term 0 []) β → Name → Term 0 [] → ρ}

/-- Two families that respect the relation that `P` generates, and that are the same on its support,
give common relations at the positions of the types `names` of the block, beside those of the
positions of the arguments. -/
theorem Nest.CommonRelations.block (hc : Nest.CommonRelations C G E p r)
    {names : List Name} (hP : ∀ D ∈ names, ∀ B₁ B₂, P D B₁ B₂ → G B₁)
    (hleaf : Family.CommonLeaves leaf) {X₁ X₂ : Family (Term 0 []) β}
    (h₁ : X₁.Respects (IndexRel.generated P)) (h₂ : X₂.Respects (IndexRel.generated P))
    (h : ∀ D b, IndexRel.generated P D b b → ∀ a, X₁ D b a ↔ X₂ D b a) :
    Nest.CommonRelations C G (Sum.elim E P) (Sum.elim p fun _ => False)
      (Sum.elim r fun D L₁ L₂ => D ∈ names ∧ L₁ = leaf X₁ D ∧ L₂ = leaf X₂ D) where
  levelInvariant := by
    rintro (a | D) L₁ L₂ hL
    · exact hc.levelInvariant a L₁ L₂ hL
    · obtain ⟨-, rfl, rfl⟩ := hL
      exact ⟨hleaf.levelInvariant X₁ D, hleaf.levelInvariant X₂ D⟩
  common := by
    rintro (a | D) hp B₁ B₂ hE
    · exact hc.common a hp B₁ B₂ hE
    · exact hp.elim
  same := by
    rintro (a | D) L₁ L₂ hL B₁ B₂ hE
    · exact hc.same a L₁ L₂ hL B₁ B₂ hE
    · obtain ⟨-, rfl, rfl⟩ := hL
      have hg : ∀ B₁' B₂', Term.LevelEquiv B₁ B₁' → Term.LevelEquiv B₂ B₂' →
          IndexRel.generated P D B₁' B₂' := fun B₁' B₂' e₁ e₂ => .of_pair hE e₁ e₂
      exact ⟨hleaf.congr X₁ X₂ D _ _ fun B₁' B₂' e₁ e₂ a => (h₁ D _ _ (hg _ _ e₁ e₂) a).trans
          (h D _ (.trans (.symm (hg _ _ e₁ e₂)) (hg _ _ e₁ e₂)) a),
        hleaf.congr X₁ X₁ D _ _ fun B₁' B₂' e₁ e₂ a => h₁ D _ _ (hg _ _ e₁ e₂) a,
        hleaf.congr X₂ X₂ D _ _ fun B₁' B₂' e₁ e₂ a => h₂ D _ _ (hg _ _ e₁ e₂) a⟩
  first := by
    rintro (a | D) L₁ L₂ hL B₁ B₂ hE
    · exact hc.first a L₁ L₂ hL B₁ B₂ hE
    · exact hP D hL.1 B₁ B₂ hE

end

/-! ### Relations of the Parts of a Block

A graph reads the parts of the types of a block, the fields of a constructor or the destructors of a
codata type, at an instance, given the relations at the positions of the arguments, on each side,
and the family at those of the block. -/

section

variable {V β I σ : Type} {R : V → Family (Term 0 []) β → I → Term 0 [] → σ → Prop}
  {valid : Name → I → Prop} {C : V → V → Prop}

/-- The graph `R` gives a part of a type of a block the same relation at two instances that the
pairs of `P` generate, on both sides, when it does at the pairs of `P`. -/
theorem IndexRel.generated.reads (huniq : ∀ v X i B S S', R v X i B S → R v X i B S' → S = S')
    (hleft : ∀ v₁ v₂, C v₁ v₂ → C v₁ v₁) (hright : ∀ v₁ v₂, C v₁ v₂ → C v₂ v₂)
    (hpair : ∀ v₁ v₂, C v₁ v₂ → ∀ X₁ X₂ : Family (Term 0 []) β,
      X₁.Respects (IndexRel.generated P) → X₂.Respects (IndexRel.generated P) →
      (∀ D b, IndexRel.generated P D b b → ∀ a, X₁ D b a ↔ X₂ D b a) →
      ∀ D i, valid D i → ∀ C₁ C₂ B₁ B₂, P D C₁ C₂ → Term.LevelEquiv C₁ B₁ →
        Term.LevelEquiv C₂ B₂ → ∃ S, R v₁ X₁ i B₁ S ∧ R v₂ X₂ i B₂ S)
    {v₁ v₂ : V} (hv : C v₁ v₂) {X₁ X₂ : Family (Term 0 []) β}
    (h₁ : X₁.Respects (IndexRel.generated P)) (h₂ : X₂.Respects (IndexRel.generated P))
    (h : ∀ D b, IndexRel.generated P D b b → ∀ a, X₁ D b a ↔ X₂ D b a) {D : Name} {i : I}
    (hi : valid D i) {B₁ B₂ : Term 0 []} (hB : IndexRel.generated P D B₁ B₂) :
    ∃ S, R v₁ X₁ i B₁ S ∧ R v₁ X₁ i B₂ S ∧ R v₂ X₂ i B₁ S ∧ R v₂ X₂ i B₂ S := by
  refine IndexRel.generated.rec' (Q := fun D B₁ B₂ => valid D i →
    ∃ S, R v₁ X₁ i B₁ S ∧ R v₁ X₁ i B₂ S ∧ R v₂ X₂ i B₁ S ∧ R v₂ X₂ i B₂ S)
    (fun D C₁ C₂ B₁ B₂ hP e₁ e₂ hi => ?_)
    (fun _ _ _ ih hi => let ⟨S, a, b, c, d⟩ := ih hi; ⟨S, b, a, d, c⟩)
    (fun _ _ _ _ ih ih' hi => ?_) hB hi
  · obtain ⟨S, a, b⟩ := hpair _ _ hv X₁ X₂ h₁ h₂ h D i hi C₁ C₂ B₁ B₂ hP e₁ e₂
    obtain ⟨S', a', b'⟩ := hpair _ _ (hleft _ _ hv) X₁ X₁ h₁ h₁ (fun _ _ _ _ => .rfl) D i hi
      C₁ C₂ B₁ B₂ hP e₁ e₂
    obtain ⟨S'', a'', b''⟩ := hpair _ _ (hright _ _ hv) X₂ X₂ h₂ h₂ (fun _ _ _ _ => .rfl) D i hi
      C₁ C₂ B₁ B₂ hP e₁ e₂
    cases huniq _ _ _ _ _ _ a a'
    cases huniq _ _ _ _ _ _ b b''
    exact ⟨S, a, b', a'', b⟩
  · obtain ⟨S, a, b, c, d⟩ := ih hi
    obtain ⟨S', a', b', c', d'⟩ := ih' hi
    cases huniq _ _ _ _ _ _ b a'
    exact ⟨S, a, b', c, d'⟩

/-- The premises of the clauses of the graphs for the instances of a block: the relation of each of
its parts at the instances that the pairs of `P` generate, which is the same on both sides, reads
the family on the support only, and is the same at two instances that the pairs generate, when the
graph `R` gives the parts the same relation at the pairs of `P`. -/
theorem IndexRel.generated.premises {pick : (σ → Prop) → σ}
    (hpick : ∀ (Q : σ → Prop) S, Q S → (∀ S', Q S' → S' = S) → pick Q = S)
    (huniq : ∀ v X i B S S', R v X i B S → R v X i B S' → S = S')
    (hleft : ∀ v₁ v₂, C v₁ v₂ → C v₁ v₁) (hright : ∀ v₁ v₂, C v₁ v₂ → C v₂ v₂)
    (hpair : ∀ v₁ v₂, C v₁ v₂ → ∀ X₁ X₂ : Family (Term 0 []) β,
      X₁.Respects (IndexRel.generated P) → X₂.Respects (IndexRel.generated P) →
      (∀ D b, IndexRel.generated P D b b → ∀ a, X₁ D b a ↔ X₂ D b a) →
      ∀ D i, valid D i → ∀ C₁ C₂ B₁ B₂, P D C₁ C₂ → Term.LevelEquiv C₁ B₁ →
        Term.LevelEquiv C₂ B₂ → ∃ S, R v₁ X₁ i B₁ S ∧ R v₂ X₂ i B₂ S)
    {v₁ v₂ : V} (hv : C v₁ v₂) :
    ∃ S : Family (Term 0 []) β → I → Term 0 [] → σ,
      (∀ v, v = v₁ ∨ v = v₂ → ∀ X, X.Respects (IndexRel.generated P) → ∀ D i, valid D i →
        ∀ A, IndexRel.generated P D A A → R v X i A (S X i A)) ∧
      (∀ X, X.Respects (IndexRel.generated P) → ∀ D i, valid D i → ∀ A,
        IndexRel.generated P D A A → S X i A = S (X.restrict (IndexRel.generated P)) i A) ∧
      ∀ X, X.Respects (IndexRel.generated P) → ∀ D i, valid D i → ∀ A A',
        IndexRel.generated P D A A' → S X i A = S X i A' := by
  let S : Family (Term 0 []) β → I → Term 0 [] → σ := fun X i A => pick (R v₁ X i A)
  have hS : ∀ X i A S', R v₁ X i A S' → S X i A = S' := fun X i A S' h =>
    hpick _ _ h fun _ h' => huniq _ _ _ _ _ _ h' h
  have hp : ∀ D, Math.IsPer (IndexRel.generated P D) := fun _ => ⟨.symm, .trans⟩
  refine ⟨S, fun v hvv X hX D i hi A hA => ?_, fun X hX D i hi A hA => ?_,
    fun X hX D i hi A A' hA => ?_⟩
  · obtain ⟨S', a, -, b, -⟩ :=
      hA.reads huniq hleft hright hpair hv hX hX (fun _ _ _ _ => .rfl) hi
    rw [hS _ _ _ _ a]
    rcases hvv with rfl | rfl
    · exact a
    · exact b
  · obtain ⟨S', a, -, b, -⟩ := hA.reads huniq hleft hright hpair (hleft _ _ hv) hX (hX.restrict hp)
      (fun D b hb a => ⟨fun h => ⟨hb, h⟩, fun h => h.2⟩) hi
    rw [hS _ _ _ _ a, hS _ _ _ _ b]
  · obtain ⟨S', a, b, -, -⟩ :=
      hA.reads huniq hleft hright hpair hv hX hX (fun _ _ _ _ => .rfl) hi
    rw [hS _ _ _ _ a, hS _ _ _ _ b]

end

end

end Sic.Core
