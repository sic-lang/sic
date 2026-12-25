module

public import Sic.Core.Meaning.StructuralEquality.SelfEquality
import Sic.Core.Meaning.RunTime.Properties
import Sic.Core.Meaning.StructuralEquality.Unfolding
import Sic.Core.Substitution.Nesting
import Sic.Core.Syntax.Signature

/-!
# Run Time of the Structurally Equal Types

This module proves that two structurally equal types of the graph of a level have the same relation
of run time, `(struct.ⓡ)` of annex 21 of RFC 36.

The proof follows the one of the equality of their terms, in
`Sic/Core/Meaning/StructuralEquality/Terms.lean`: a recursion on the derivations of the first type
in the graph of run time, for all those of the second one, which compares the fixed points of two
instances of a block one way by a coinduction, or an induction, on the pairs of structurally equal
instances, and the relations of the graph one way, the other or both.
The relations of run time are compared on the terms equal to themselves only: the types after a
field, or after a destructor, are structurally equal at equal terms, and the relation of a position
says nothing of the equality of the term that it relates.
The relation of an instance holds of no other term, and
`Sic/Core/Meaning/StructuralEquality/SelfEquality.lean` gives the equality with themselves of the
fields and of the observations of the terms of an instance.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {sig : Signature} {ι : Interpretation} {P : Program} {n : Nat}

/-! ## Relations at the Positions -/

section Definitions

variable (sig : Signature) (ι : Interpretation) (n : Nat)

/-- The relation of run time `x` at a position is contained in `y` at structurally equal types, on
the terms that the first type gives equal to themselves. -/
def RunNestLeaf.StructLe (x y : RunNestLeaf) : Prop :=
  ∀ A₁ A₂, StructType sig ι n A₁ A₂ → ∀ H t a, GraphEq sig ι n A₁ t t → x A₁ H t a → y A₂ H t a

/-- `RunNestLeaf.StructLe` one way when `p` holds and the other way when `q` does. -/
def RunNestLeaf.StructDirected (p q : Prop) (x y : RunNestLeaf) : Prop :=
  (p → x.StructLe sig ι n y) ∧ (q → y.StructLe sig ι n x)

end Definitions

theorem RunNestLeaf.StructDirected.imp {p q p' q' : Prop} {x y : RunNestLeaf} (hp : p' → p)
    (hq : q' → q) (h : RunNestLeaf.StructDirected sig ι n p q x y) :
    RunNestLeaf.StructDirected sig ι n p' q' x y :=
  ⟨fun h' => h.1 (hp h'), fun h' => h.2 (hq h')⟩

/-! ## Blocks of Types -/

section Block

variable {decl : TypeDeclaration} {qs : List Quality} {ls₁ ls₂ : List (Level 0)} {ps : List Grade}
  {E₁ E₂ : IndexRel (Term 0 [])}

/-- Two families of run time of a block, the first of which is contained in the second one at
structurally equal instances, on the terms equal to themselves, are so as relations at the
positions. -/
theorem RunBlockFamily.leaf_structLe (hd : sig.Distinct)
    (hP : ∀ m, m < n → (levelRel sig ι m).IsPer) (hdecl : .typeDeclaration decl ∈ sig)
    {D : Name} (hD : D ∈ decl.names) (hI₁ : decl.AsMany qs ls₁ ps) (hI₂ : decl.AsMany qs ls₂ ps)
    (hκ : hI₁.sort.quality = .type) (hE₁ : decl.IndexData qs ls₁ ps E₁)
    (hE₂ : decl.IndexData qs ls₂ ps E₂) {X Y : RunBlockFamily} (hX : ∀ b x, X D b x → E₁ D b b)
    (hXY : ∀ b c, E₁ D b b → E₂ D c c → StructUpTo sig ι n b c → ∀ H v a, GraphEq sig ι n b v v →
      X D b (H, v, a) → Y D c (H, v, a)) :
    RunNestLeaf.StructLe sig ι n (X.leaf sig ι D)
      (RunBlockFamily.leaf sig ι (fun D b x => E₂ D b b → Y D b x) D) := by
  intro A₁ A₂ hA H t a ht h B hB
  obtain ⟨v, hv, hx⟩ := h A₁ (.refl _)
  exact ⟨v, hv, fun hE => hXY _ _ (hX _ _ hx) hE
    (hA.upTo_of_block hd hP hdecl hD hI₁ hI₂ hκ hE₁ hE₂ hB (hX _ _ hx) hE) _ _ _ (ht.computes hd hv)
    hx⟩

/-- The relation of run time of a codata type of a block at an instance is contained in the one at a
structurally equal instance, on the terms equal to themselves, when the relations of the
destructors are so at relations of the recursive destructors that are so. -/
theorem CodataType.runBlockRel_struct (hd : sig.Distinct)
    (hP : ∀ m, m < n → (levelRel sig ι m).IsPer) (hdecl : .typeDeclaration decl ∈ sig)
    (hI₁ : decl.AsMany qs ls₁ ps) (hI₂ : decl.AsMany qs ls₂ ps) (hκ : hI₁.sort.quality = .type)
    (hE₁ : decl.IndexData qs ls₁ ps E₁) (hE₂ : decl.IndexData qs ls₂ ps E₂)
    {S₁ S₂ : RunBlockFamily → CodataType decl.sorts decl.grades decl.levels decl.scope →
      Term 0 [] → RunObsRel}
    (hr₁ : ∀ X : RunBlockFamily, X.Respects E₁ → ∀ T ∈ decl.codataTypes, ∀ A, E₁ T.name A A →
      ∀ H o a, S₁ X T A H o a ↔ S₁ (X.restrict E₁) T A H o a)
    (hr₂ : ∀ X : RunBlockFamily, X.Respects E₂ → ∀ T ∈ decl.codataTypes, ∀ A, E₂ T.name A A →
      ∀ H o a, S₂ X T A H o a ↔ S₂ (X.restrict E₂) T A H o a)
    (hm₁ : Family.Mono E₁ (CodataType.runBlockStep decl.codataTypes S₁))
    (hb₂ : ∀ X : RunBlockFamily, X.Respects E₂ → ∀ T ∈ decl.codataTypes, ∀ A A', E₂ T.name A A' →
      ∀ H o a, S₂ X T A H o a ↔ S₂ X T A' H o a)
    (step : ∀ X Y : RunBlockFamily, X.Respects E₁ → Y.Respects E₂ →
      (∀ D ∈ decl.names, RunNestLeaf.StructLe sig ι n (X.leaf sig ι D) (Y.leaf sig ι D)) →
      ∀ T ∈ decl.codataTypes, ∀ (l₁ l₂ : List (Level 0)) (h₁ : decl.AsMany qs l₁ ps)
        (h₂ : decl.AsMany qs l₂ ps) (a₁ a₂ : InstanceArgs 0 [] decl.scope),
      E₁ T.name (.inst T.name qs l₁ ps a₁) (.inst T.name qs l₁ ps a₁) →
      E₂ T.name (.inst T.name qs l₂ ps a₂) (.inst T.name qs l₂ ps a₂) →
      StructDes sig ι n ((T.body h₁.inst).substLevels h₁.levelSubst)
        ((T.body h₁.inst).substLevels h₂.levelSubst) a₁.toSubst a₂.toSubst →
      ∀ H o a, SelfDes sig ι n ((T.body h₁.inst).substLevels h₁.levelSubst) a₁.toSubst o →
        S₁ X T (.inst T.name qs l₁ ps a₁) H o a → S₂ Y T (.inst T.name qs l₂ ps a₂) H o a)
    {D : Name} {A₁ A₂ : Term 0 []} (hA₁ : E₁ D A₁ A₁) (hA₂ : E₂ D A₂ A₂)
    (hs : StructUpTo sig ι n A₁ A₂) {H : Heap} {v : Term 0 []} {a : Nat}
    (hv : GraphEq sig ι n A₁ v v) (h : CodataType.runBlockRel decl.codataTypes E₁ S₁ D A₁ H v a) :
    CodataType.runBlockRel decl.codataTypes E₂ S₂ D A₂ H v a := by
  refine Family.gfp_rel_within
    (fun _ b c x x' => StructUpTo sig ι n b c ∧ GraphEq sig ι n b x.2.1 x.2.1 ∧ x = x')
    hE₂.isPer hm₁
    (fun X hX D A A' hA => CodataType.runBlockStep_congr (D := D) fun T hT hD =>
      hb₂ X hX T hT A A' (hD ▸ hA))
    (fun X Y hX hY hle hXY D b c hb hc x x' h₀ hρ => ?_) hA₁ hA₂ h ⟨hs, hv, rfl⟩
  obtain ⟨hs, hv, rfl⟩ := hρ
  obtain ⟨T, hT, rfl, o, ho, hS⟩ := h₀
  refine ⟨T, hT, rfl, o, ho, ?_⟩
  obtain ⟨l₁, hl₁, a₁, rfl⟩ := hE₁.inst hI₁ hb
  have hself := hv.selfDes hd hP ⟨hdecl, hT, rfl⟩ hl₁ hκ hs ho
  obtain ⟨l₂, hl₂, a₂, rfl, hdes⟩ := hs.codata hd ⟨hdecl, hT, rfl⟩ hl₁
  rw [hr₁ X hX T hT _ hb] at hS
  rw [hr₂ Y hY T hT _ hc, ← Family.restrict_imp, ← hr₂ _ (hY.imp hE₂.isPer) T hT _ hc]
  refine step _ _ (hX.restrict hE₁.isPer) (hY.imp hE₂.isPer) (fun D hD => ?_) T hT l₁ l₂ hl₁ hl₂
    a₁ a₂ hb hc hdes _ o _ hself hS
  exact RunBlockFamily.leaf_structLe hd hP hdecl hD hI₁ hI₂ hκ hE₁ hE₂ (fun _ _ h => h.1)
    fun b c hb hc hs H v a hv h => hXY D b c _ _ hb hc h.2 ⟨hs, hv, rfl⟩

/-- `CodataType.runBlockRel_struct` for the data types. -/
theorem DataType.runBlockRel_struct (hd : sig.Distinct)
    (hP : ∀ m, m < n → (levelRel sig ι m).IsPer) (hdecl : .typeDeclaration decl ∈ sig)
    (hI₁ : decl.AsMany qs ls₁ ps) (hI₂ : decl.AsMany qs ls₂ ps) (hκ : hI₁.sort.quality = .type)
    (hE₁ : decl.IndexData qs ls₁ ps E₁) (hE₂ : decl.IndexData qs ls₂ ps E₂)
    {S₁ S₂ : RunBlockFamily → Constructor decl.sorts decl.grades decl.levels decl.scope →
      Term 0 [] → RunFieldsRel}
    (hr₁ : ∀ X : RunBlockFamily, X.Respects E₁ → ∀ T ∈ decl.dataTypes, ∀ c ∈ T.constructors,
      ∀ A, E₁ T.name A A → ∀ H ts as, S₁ X c A H ts as ↔ S₁ (X.restrict E₁) c A H ts as)
    (hr₂ : ∀ X : RunBlockFamily, X.Respects E₂ → ∀ T ∈ decl.dataTypes, ∀ c ∈ T.constructors,
      ∀ A, E₂ T.name A A → ∀ H ts as, S₂ X c A H ts as ↔ S₂ (X.restrict E₂) c A H ts as)
    (hm₁ : Family.Mono E₁ (DataType.runBlockStep sig hI₁.inst decl.dataTypes S₁))
    (hm₂ : Family.Mono E₂ (DataType.runBlockStep sig hI₂.inst decl.dataTypes S₂))
    (hb₁ : ∀ X : RunBlockFamily, X.Respects E₁ → ∀ T ∈ decl.dataTypes, ∀ c ∈ T.constructors,
      ∀ A A', E₁ T.name A A' → ∀ H ts as, S₁ X c A H ts as ↔ S₁ X c A' H ts as)
    (step : ∀ X Y : RunBlockFamily, X.Respects E₁ → Y.Respects E₂ →
      (∀ D ∈ decl.names, RunNestLeaf.StructLe sig ι n (X.leaf sig ι D) (Y.leaf sig ι D)) →
      ∀ T ∈ decl.dataTypes, ∀ c ∈ T.constructors, ∀ (l₁ l₂ : List (Level 0))
        (h₁ : decl.AsMany qs l₁ ps) (h₂ : decl.AsMany qs l₂ ps)
        (a₁ a₂ : InstanceArgs 0 [] decl.scope),
      E₁ T.name (.inst T.name qs l₁ ps a₁) (.inst T.name qs l₁ ps a₁) →
      E₂ T.name (.inst T.name qs l₂ ps a₂) (.inst T.name qs l₂ ps a₂) →
      StructTel sig ι n (c.fieldsAt h₁.inst h₁.levelSubst a₁)
        (c.fieldsAt h₁.inst h₂.levelSubst a₂) →
      ∀ H ts as, SelfTel sig ι n (c.fieldsAt h₁.inst h₁.levelSubst a₁) ts →
        S₁ X c (.inst T.name qs l₁ ps a₁) H ts as → S₂ Y c (.inst T.name qs l₂ ps a₂) H ts as)
    {D : Name} {A₁ A₂ : Term 0 []} (hA₂ : E₂ D A₂ A₂) (hs : StructUpTo sig ι n A₁ A₂) {H : Heap}
    {v : Term 0 []} {a : Nat} (hv : GraphEq sig ι n A₁ v v)
    (h : DataType.runBlockRel sig hI₁.inst decl.dataTypes E₁ S₁ D A₁ H v a) :
    DataType.runBlockRel sig hI₂.inst decl.dataTypes E₂ S₂ D A₂ H v a := by
  refine Family.lfp_rel_within
    (fun _ b c x x' => StructUpTo sig ι n b c ∧ GraphEq sig ι n b x.2.1 x.2.1 ∧ x = x')
    hE₁.isPer hm₁
    (fun X hX _ _ _ hA => DataType.runBlockStep_congr fun T hT hD c hc =>
      hb₁ X hX T hT c hc _ _ (hD ▸ hA)) hm₂
    (fun X Y hX hY hle hXY D b c hb hc x x' h₀ hρ => ?_) hA₂ h ⟨hs, hv, rfl⟩
  obtain ⟨hs, hv, rfl⟩ := hρ
  obtain ⟨T, hT, rfl, c, hct, i, ts, as, ho, hi, ha, hS⟩ := h₀
  refine ⟨T, hT, rfl, c, hct, i, ts, as, ho, hi, ha, ?_⟩
  obtain ⟨l₁, hl₁, a₁, rfl⟩ := hE₁.inst hI₁ hb
  have hself := hv.selfTel hd hP ⟨hdecl, hT, rfl⟩ hl₁ hκ hs hct ho
  obtain ⟨l₂, hl₂, a₂, rfl, htel⟩ := hs.data hd ⟨hdecl, hT, rfl⟩ hl₁
  rw [hr₁ X hX T hT c hct _ hb] at hS
  rw [hr₂ Y hY T hT c hct _ hc, ← Family.restrict_imp, ← hr₂ _ (hY.imp hE₂.isPer) T hT c hct _ hc]
  refine step _ _ (hX.restrict hE₁.isPer) (hY.imp hE₂.isPer) (fun D hD => ?_) T hT c hct l₁ l₂
    hl₁ hl₂ a₁ a₂ hb hc (htel c hct) _ ts as hself hS
  exact RunBlockFamily.leaf_structLe hd hP hdecl hD hI₁ hI₂ hκ hE₁ hE₂ (fun _ _ h => h.1)
    fun b c hb hc hs H v a hv h => hXY D b c _ _ hb hc h.2 ⟨hs, hv, rfl⟩

/-- `CodataType.runBlockRel_struct` one way, the other or both. -/
theorem CodataType.runBlockRel_structDirected (hd : sig.Distinct)
    (hP : ∀ m, m < n → (levelRel sig ι m).IsPer) {p q : Prop}
    (hdecl : .typeDeclaration decl ∈ sig)
    (hI₁ : decl.AsMany qs ls₁ ps) (hI₂ : decl.AsMany qs ls₂ ps) (hκ : hI₁.sort.quality = .type)
    (hE₁ : decl.IndexData qs ls₁ ps E₁) (hE₂ : decl.IndexData qs ls₂ ps E₂)
    {S₁ S₂ : RunBlockFamily → CodataType decl.sorts decl.grades decl.levels decl.scope →
      Term 0 [] → RunObsRel}
    (hr₁ : ∀ X : RunBlockFamily, X.Respects E₁ → ∀ T ∈ decl.codataTypes, ∀ A, E₁ T.name A A →
      ∀ H o a, S₁ X T A H o a ↔ S₁ (X.restrict E₁) T A H o a)
    (hr₂ : ∀ X : RunBlockFamily, X.Respects E₂ → ∀ T ∈ decl.codataTypes, ∀ A, E₂ T.name A A →
      ∀ H o a, S₂ X T A H o a ↔ S₂ (X.restrict E₂) T A H o a)
    (hm₁ : Family.Mono E₁ (CodataType.runBlockStep decl.codataTypes S₁))
    (hm₂ : Family.Mono E₂ (CodataType.runBlockStep decl.codataTypes S₂))
    (hb₁ : ∀ X : RunBlockFamily, X.Respects E₁ → ∀ T ∈ decl.codataTypes, ∀ A A', E₁ T.name A A' →
      ∀ H o a, S₁ X T A H o a ↔ S₁ X T A' H o a)
    (hb₂ : ∀ X : RunBlockFamily, X.Respects E₂ → ∀ T ∈ decl.codataTypes, ∀ A A', E₂ T.name A A' →
      ∀ H o a, S₂ X T A H o a ↔ S₂ X T A' H o a)
    (step : ∀ p' q' : Prop, (p' → p) → (q' → q) → ∀ X Y : RunBlockFamily, X.Respects E₁ →
      Y.Respects E₂ →
      (∀ D ∈ decl.names,
        RunNestLeaf.StructDirected sig ι n p' q' (X.leaf sig ι D) (Y.leaf sig ι D)) →
      ∀ T ∈ decl.codataTypes, ∀ (l₁ l₂ : List (Level 0)) (h₁ : decl.AsMany qs l₁ ps)
        (h₂ : decl.AsMany qs l₂ ps) (a₁ a₂ : InstanceArgs 0 [] decl.scope),
      E₁ T.name (.inst T.name qs l₁ ps a₁) (.inst T.name qs l₁ ps a₁) →
      E₂ T.name (.inst T.name qs l₂ ps a₂) (.inst T.name qs l₂ ps a₂) →
      (p' → StructDes sig ι n ((T.body h₁.inst).substLevels h₁.levelSubst)
        ((T.body h₁.inst).substLevels h₂.levelSubst) a₁.toSubst a₂.toSubst) →
      (q' → StructDes sig ι n ((T.body h₁.inst).substLevels h₂.levelSubst)
        ((T.body h₁.inst).substLevels h₁.levelSubst) a₂.toSubst a₁.toSubst) →
      ∀ H o a, (p' → SelfDes sig ι n ((T.body h₁.inst).substLevels h₁.levelSubst) a₁.toSubst o) →
        (q' → SelfDes sig ι n ((T.body h₁.inst).substLevels h₂.levelSubst) a₂.toSubst o) →
        Directed p' q' (S₁ X T (.inst T.name qs l₁ ps a₁) H o a)
          (S₂ Y T (.inst T.name qs l₂ ps a₂) H o a))
    {D : Name} {A₁ A₂ : Term 0 []} (hA₁ : E₁ D A₁ A₁) (hA₂ : E₂ D A₂ A₂)
    (hs : StructUpTo sig ι n A₁ A₂) {H : Heap} {v : Term 0 []} {a : Nat}
    (hv₁ : GraphEq sig ι n A₁ v v) (hv₂ : GraphEq sig ι n A₂ v v) :
    Directed p q (CodataType.runBlockRel decl.codataTypes E₁ S₁ D A₁ H v a)
      (CodataType.runBlockRel decl.codataTypes E₂ S₂ D A₂ H v a) :=
  ⟨fun hp => CodataType.runBlockRel_struct hd hP hdecl hI₁ hI₂ hκ hE₁ hE₂ hr₁ hr₂ hm₁ hb₂
      (fun X Y hX hY hle T hT l₁ l₂ h₁ h₂ a₁ a₂ e₁ e₂ hds H o a ho =>
        (step True False (fun _ => hp) False.elim X Y hX hY
          (fun D hD => ⟨fun _ => hle D hD, False.elim⟩) T hT l₁ l₂ h₁ h₂ a₁ a₂ e₁ e₂ (fun _ => hds)
          False.elim H o a (fun _ => ho) False.elim).1 trivial) hA₁ hA₂ hs hv₁,
    fun hq => CodataType.runBlockRel_struct hd hP hdecl hI₂ hI₁ hκ hE₂ hE₁ hr₂ hr₁ hm₂ hb₁
      (fun X Y hX hY hle T hT l₁ l₂ h₁ h₂ a₁ a₂ e₁ e₂ hds H o a ho =>
        (step False True False.elim (fun _ => hq) Y X hY hX
          (fun D hD => ⟨False.elim, fun _ => hle D hD⟩) T hT l₂ l₁ h₂ h₁ a₂ a₁ e₂ e₁ False.elim
          (fun _ => hds) H o a False.elim (fun _ => ho)).2 trivial) hA₂ hA₁ hs.symm hv₂⟩

/-- `DataType.runBlockRel_struct` one way, the other or both. -/
theorem DataType.runBlockRel_structDirected (hd : sig.Distinct)
    (hP : ∀ m, m < n → (levelRel sig ι m).IsPer) {p q : Prop}
    (hdecl : .typeDeclaration decl ∈ sig)
    (hI₁ : decl.AsMany qs ls₁ ps) (hI₂ : decl.AsMany qs ls₂ ps) (hκ : hI₁.sort.quality = .type)
    (hE₁ : decl.IndexData qs ls₁ ps E₁) (hE₂ : decl.IndexData qs ls₂ ps E₂)
    {S₁ S₂ : RunBlockFamily → Constructor decl.sorts decl.grades decl.levels decl.scope →
      Term 0 [] → RunFieldsRel}
    (hr₁ : ∀ X : RunBlockFamily, X.Respects E₁ → ∀ T ∈ decl.dataTypes, ∀ c ∈ T.constructors,
      ∀ A, E₁ T.name A A → ∀ H ts as, S₁ X c A H ts as ↔ S₁ (X.restrict E₁) c A H ts as)
    (hr₂ : ∀ X : RunBlockFamily, X.Respects E₂ → ∀ T ∈ decl.dataTypes, ∀ c ∈ T.constructors,
      ∀ A, E₂ T.name A A → ∀ H ts as, S₂ X c A H ts as ↔ S₂ (X.restrict E₂) c A H ts as)
    (hm₁ : Family.Mono E₁ (DataType.runBlockStep sig hI₁.inst decl.dataTypes S₁))
    (hm₂ : Family.Mono E₂ (DataType.runBlockStep sig hI₂.inst decl.dataTypes S₂))
    (hb₁ : ∀ X : RunBlockFamily, X.Respects E₁ → ∀ T ∈ decl.dataTypes, ∀ c ∈ T.constructors,
      ∀ A A', E₁ T.name A A' → ∀ H ts as, S₁ X c A H ts as ↔ S₁ X c A' H ts as)
    (hb₂ : ∀ X : RunBlockFamily, X.Respects E₂ → ∀ T ∈ decl.dataTypes, ∀ c ∈ T.constructors,
      ∀ A A', E₂ T.name A A' → ∀ H ts as, S₂ X c A H ts as ↔ S₂ X c A' H ts as)
    (step : ∀ p' q' : Prop, (p' → p) → (q' → q) → ∀ X Y : RunBlockFamily, X.Respects E₁ →
      Y.Respects E₂ →
      (∀ D ∈ decl.names,
        RunNestLeaf.StructDirected sig ι n p' q' (X.leaf sig ι D) (Y.leaf sig ι D)) →
      ∀ T ∈ decl.dataTypes, ∀ c ∈ T.constructors, ∀ (l₁ l₂ : List (Level 0))
        (h₁ : decl.AsMany qs l₁ ps) (h₂ : decl.AsMany qs l₂ ps)
        (a₁ a₂ : InstanceArgs 0 [] decl.scope),
      E₁ T.name (.inst T.name qs l₁ ps a₁) (.inst T.name qs l₁ ps a₁) →
      E₂ T.name (.inst T.name qs l₂ ps a₂) (.inst T.name qs l₂ ps a₂) →
      (p' → StructTel sig ι n (c.fieldsAt h₁.inst h₁.levelSubst a₁)
        (c.fieldsAt h₁.inst h₂.levelSubst a₂)) →
      (q' → StructTel sig ι n (c.fieldsAt h₁.inst h₂.levelSubst a₂)
        (c.fieldsAt h₁.inst h₁.levelSubst a₁)) →
      ∀ H ts as, (p' → SelfTel sig ι n (c.fieldsAt h₁.inst h₁.levelSubst a₁) ts) →
        (q' → SelfTel sig ι n (c.fieldsAt h₁.inst h₂.levelSubst a₂) ts) →
        Directed p' q' (S₁ X c (.inst T.name qs l₁ ps a₁) H ts as)
          (S₂ Y c (.inst T.name qs l₂ ps a₂) H ts as))
    {D : Name} {A₁ A₂ : Term 0 []} (hA₁ : E₁ D A₁ A₁) (hA₂ : E₂ D A₂ A₂)
    (hs : StructUpTo sig ι n A₁ A₂) {H : Heap} {v : Term 0 []} {a : Nat}
    (hv₁ : GraphEq sig ι n A₁ v v) (hv₂ : GraphEq sig ι n A₂ v v) :
    Directed p q (DataType.runBlockRel sig hI₁.inst decl.dataTypes E₁ S₁ D A₁ H v a)
      (DataType.runBlockRel sig hI₂.inst decl.dataTypes E₂ S₂ D A₂ H v a) :=
  ⟨fun hp => DataType.runBlockRel_struct hd hP hdecl hI₁ hI₂ hκ hE₁ hE₂ hr₁ hr₂ hm₁ hm₂ hb₁
      (fun X Y hX hY hle T hT c hc l₁ l₂ h₁ h₂ a₁ a₂ e₁ e₂ hds H ts as ho =>
        (step True False (fun _ => hp) False.elim X Y hX hY
          (fun D hD => ⟨fun _ => hle D hD, False.elim⟩) T hT c hc l₁ l₂ h₁ h₂ a₁ a₂ e₁ e₂
          (fun _ => hds) False.elim H ts as (fun _ => ho) False.elim).1 trivial) hA₂ hs hv₁,
    fun hq => DataType.runBlockRel_struct hd hP hdecl hI₂ hI₁ hκ hE₂ hE₁ hr₂ hr₁ hm₂ hm₁ hb₂
      (fun X Y hX hY hle T hT c hc l₁ l₂ h₁ h₂ a₁ a₂ e₁ e₂ hds H ts as ho =>
        (step False True False.elim (fun _ => hq) Y X hY hX
          (fun D hD => ⟨False.elim, fun _ => hle D hD⟩) T hT c hc l₂ l₁ h₂ h₁ a₂ a₁ e₂ e₁
          False.elim (fun _ => hds) H ts as False.elim (fun _ => ho)).2 trivial) hA₁ hs.symm hv₂⟩

end Block

/-! ## Observations of the Structurally Equal Destructors -/

section Destructors

variable {Γ : Scope} {d : Name} {ns : List Name} {ps : List Parameter} {p₁ q₁ ς₁ p₂ q₂ ς₂ : Grade}
  {Θ₁ Θ₂ : Telescope 0 Γ ps} {κs₁ κs₂ : List (Universe 0)} {B₁ B₂ : Term 0 (Γ.extend ps.length)}
  {κ₁ κ₂ : Universe 0} {ψ : ResultOwnership Grade ps.length}
  {ds₁ ds₂ : Destructors 0 (.secondOrder ps ψ :: Γ) ns} {θ₁ θ₂ : Subst 0 [] Γ} {o : Observations}

/-- The graph gives an equality to the arguments of the first of two structurally equal
destructors. -/
theorem StructDes.telescope
    (h : StructDes sig ι n (.cons (d := d) p₁ q₁ ς₁ Θ₁ κs₁ B₁ κ₁ ψ ds₁)
      (.cons (d := d) p₂ q₂ ς₂ Θ₂ κs₂ B₂ κ₂ ψ ds₂) @θ₁ @θ₂) :
    ∃ S, TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain) (Θ₁.subst θ₁) S := by
  cases h with
  | cons _ hG => exact ⟨_, hG⟩

/-- At arguments that run time relates, the results of two structurally equal destructors are
structurally equal types, and an observation equal to itself gives a term equal to itself. -/
theorem StructDes.result (hd : sig.Distinct) (hP : ∀ m, m < n → (levelRel sig ι m).IsPer)
    (h : StructDes sig ι n (.cons (d := d) p₁ q₁ ς₁ Θ₁ κs₁ B₁ κ₁ ψ ds₁)
      (.cons (d := d) p₂ q₂ ς₂ Θ₂ κs₂ B₂ κ₂ ψ ds₂) @θ₁ @θ₂)
    (ho : SelfDes sig ι n (.cons (d := d) p₁ q₁ ς₁ Θ₁ κs₁ B₁ κ₁ ψ ds₁) @θ₁ o) {J : RunFieldsRel}
    (hJ : RunTelRel sig ι P n (fun m _ => levelRel sig ι m) (fun _ => .plain) (Θ₁.subst θ₁) J)
    {H : Heap} {ts : Args 0 [] ps} {bs : List Nat} (hts : J H ts.terms bs) :
    StructType sig ι n (B₁.subst (Subst.append θ₁ ts.toSubst))
      (B₂.subst (Subst.append θ₂ ts.toSubst)) ∧
      GraphEq sig ι n (B₁.subst (Subst.append θ₁ ts.toSubst)) ((o d ps).subst ts.toSubst)
        ((o d ps).subst ts.toSubst) := by
  obtain ⟨S, hS⟩ := h.telescope
  have hts := (GraphEqTel.iff hd hP hS _ _).2
    (RunTelRel.fieldsRel hd hP hJ (fun _ => rfl) _ S hS (fun _ => rfl) H _ bs hts)
  exact ⟨(h.cons_inv hd hP).2.1 ts ts hts, ho.1 ts ts hts⟩

variable {p q : Prop}
  (hd : sig.Distinct) (hP : ∀ m, m < n → (levelRel sig ι m).IsPer)
  (h₁ : p → StructDes sig ι n (.cons (d := d) p₁ q₁ ς₁ Θ₁ κs₁ B₁ κ₁ ψ ds₁)
    (.cons (d := d) p₂ q₂ ς₂ Θ₂ κs₂ B₂ κ₂ ψ ds₂) @θ₁ @θ₂)
  (h₂ : q → StructDes sig ι n (.cons (d := d) p₂ q₂ ς₂ Θ₂ κs₂ B₂ κ₂ ψ ds₂)
    (.cons (d := d) p₁ q₁ ς₁ Θ₁ κs₁ B₁ κ₁ ψ ds₁) @θ₂ @θ₁)
  (s₁ : p → SelfDes sig ι n (.cons (d := d) p₁ q₁ ς₁ Θ₁ κs₁ B₁ κ₁ ψ ds₁) @θ₁ o)
  (s₂ : q → SelfDes sig ι n (.cons (d := d) p₂ q₂ ς₂ Θ₂ κs₂ B₂ κ₂ ψ ds₂) @θ₂ o)
include hd hP h₁ h₂ s₁ s₂

/-- The relations of run time of an observation by two structurally equal destructors compare as
those of its results do, at the arguments that run time relates. -/
theorem RunAbstractionRel.struct_directed {J₁ J₂ : RunFieldsRel}
    (hJ₁ : RunTelRel sig ι P n (fun m _ => levelRel sig ι m) (fun _ => .plain) (Θ₁.subst θ₁) J₁)
    (hJ₂ : RunTelRel sig ι P n (fun m _ => levelRel sig ι m) (fun _ => .plain) (Θ₂.subst θ₂) J₂)
    (hJ : ∀ H ts bs, J₁ H ts bs ↔ J₂ H ts bs) {Q₁ Q₂ : Terms 0 [] → RunRel} {i : Nat} {ς : Grade}
    (hQ : ∀ H (ts : Args 0 [] ps) bs, J₁ H ts.terms bs →
      StructType sig ι n (B₁.subst (Subst.append θ₁ ts.toSubst))
        (B₂.subst (Subst.append θ₂ ts.toSubst)) →
      ∀ H' t a, GraphEq sig ι n (B₁.subst (Subst.append θ₁ ts.toSubst)) t t →
        Directed p q (Q₁ ts.terms H' t a) (Q₂ ts.terms H' t a)) (H : Heap) (a : Nat) :
    Directed p q (RunAbstractionRel P i ψ ς J₁ Q₁ (o d ps) H a)
      (RunAbstractionRel P i ψ ς J₂ Q₂ (o d ps) H a) :=
  ⟨fun hp h H' hH ts bs hts ϖ =>
      have hts₁ := (hJ H' ts.terms bs).2 hts
      have ⟨w, H'', R, he, hr⟩ := h H' hH ts bs hts₁ ϖ
      have ⟨hB, hf⟩ := (h₁ hp).result hd hP (s₁ hp) hJ₁ hts₁
      ⟨w, H'', R, he, (hQ H' ts bs hts₁ hB _ _ _ hf).1 hp hr⟩,
    fun hq h H' hH ts bs hts ϖ =>
      have hts₂ := (hJ H' ts.terms bs).1 hts
      have ⟨w, H'', R, he, hr⟩ := h H' hH ts bs hts₂ ϖ
      have ⟨hB, hf⟩ := (h₂ hq).result hd hP (s₂ hq) hJ₂ hts₂
      ⟨w, H'', R, he, (hQ H' ts bs hts hB.symm _ _ _ ((hB.graphEq_iff hd hP _ _).1 hf)).2 hq hr⟩⟩

/-- An observation equal to itself for one of two structurally equal destructors is related to
itself by the relations of both. -/
theorem StructDes.abstractionRel (hpq : p ∨ q) {SΘ₁ SΘ₂ : FieldsRel}
    (hΘ₁ : TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain) (Θ₁.subst θ₁) SΘ₁)
    (hΘ₂ : TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain) (Θ₂.subst θ₂) SΘ₂)
    {F₁ F₂ : Terms 0 [] → TermRel}
    (hF₁ : ∀ ts : Args 0 [] ps, SΘ₁ ts.terms ts.terms → ∃ s, NestRel sig ι n
      (fun m _ => levelRel sig ι m) s .plain (B₁.subst (Subst.append θ₁ ts.toSubst)) (F₁ ts.terms))
    (hF₂ : ∀ ts : Args 0 [] ps, SΘ₂ ts.terms ts.terms → ∃ s, NestRel sig ι n
      (fun m _ => levelRel sig ι m) s .plain (B₂.subst (Subst.append θ₂ ts.toSubst))
      (F₂ ts.terms)) :
    AbstractionRel SΘ₁ F₁ (o d ps) (o d ps) ∧ AbstractionRel SΘ₂ F₂ (o d ps) (o d ps) := by
  have hS := TelRel.struct_iff hd hP (structEqBelow hd n hP) hΘ₁ (fun _ => rfl) hΘ₂
    (hpq.imp (fun hp => ((h₁ hp).cons_inv hd hP).1) fun hq => ((h₂ hq).cons_inv hd hP).1)
  have hB := StructDes.result_or hd hP h₁ h₂ hpq hΘ₁ hΘ₂ hS
  have hSp := TelRel.isPer hd hP (fun _ => .plain) hΘ₁
  have h := AbstractionRel.directed (p := True) (q := True) hSp hS (F := F₁) (F' := F₂)
    (fun ts hts hts' t u =>
      have ⟨_, hF⟩ := hF₁ ts hts
      have ⟨_, hF'⟩ := hF₂ ts hts'
      .of_iff ((GraphEq.iff_nest hd hP hF _ _).symm.trans
        (((hB ts hts).graphEq_iff hd hP _ _).trans (GraphEq.iff_nest hd hP hF' _ _))))
    (o d ps) (o d ps)
  rcases hpq with hp | hq
  · have h' : AbstractionRel SΘ₁ F₁ (o d ps) (o d ps) := fun ts us hts =>
      have ⟨_, hF⟩ := hF₁ ts (hSp.left hts)
      (GraphEq.iff_nest hd hP hF _ _).1
        ((s₁ hp).1 ts us ((GraphEqTel.iff hd hP hΘ₁ _ _).2 hts))
    exact ⟨h', h.iff.1 h'⟩
  · have h' : AbstractionRel SΘ₂ F₂ (o d ps) (o d ps) := fun ts us hts =>
      have ⟨_, hF⟩ := hF₂ ts ((hS _ _).1 (hSp.left ((hS _ _).2 hts)))
      (GraphEq.iff_nest hd hP hF _ _).1
        ((s₂ hq).1 ts us ((GraphEqTel.iff hd hP hΘ₂ _ _).2 hts))
    exact ⟨h.iff.2 h', h'⟩

end Destructors

/-! ## Relations of Run Time -/

/-- `(struct.ⓡ)` at the levels below `n`. -/
def RunStructBelow (sig : Signature) (ι : Interpretation) (P : Program) (n : Nat) : Prop :=
  ∀ m, m < n → ∀ {v w : Term 0 []} {R R' : RunRel},
    RunUnivRel sig ι P m (fun k _ => levelRel sig ι k) v R →
    RunUnivRel sig ι P m (fun k _ => levelRel sig ι k) w R' →
    (levelRel sig ι m).struct v w → ∀ H t a, R H t a ↔ R' H t a

/-- The relation of run time of a type of a universe is the one of the level of this universe. -/
theorem RunFieldRel.of_type (hd : sig.Distinct) {w : Term 0 []} {R : RunRel} {m : Nat}
    (hw : w.IsTypeOfSort sig .type m)
    (h : RunFieldRel sig ι P n (fun m _ => levelRel sig ι m) w R) :
    ∃ Q, RunUnivRel sig ι P m (fun k _ => levelRel sig ι k) w Q ∧ R = Q.computed sig ι := by
  cases h with
  | univ h => cases (hw.unique hd h.isTypeOfSort).2; exact ⟨_, h, rfl⟩
  | univBelow m' _ h =>
    have h := levelRel_run_iff.1 h
    cases (hw.unique hd h.isTypeOfSort).2
    exact ⟨_, h, rfl⟩
  | prop h => exact nomatch (hw.unique hd h.isTypeOfSort).1
  | propBelow _ _ h => exact nomatch (hw.unique hd (levelRel_prop_iff.1 h).isTypeOfSort).1

/-- The relation of run time of a proposition relates every term to every address. -/
theorem RunFieldRel.of_prop (hd : sig.Distinct) {w : Term 0 []} {R : RunRel} {m : Nat}
    (hw : w.IsTypeOfSort sig .prop m)
    (h : RunFieldRel sig ι P n (fun m _ => levelRel sig ι m) w R) (H : Heap) (t : Term 0 [])
    (a : Nat) : R H t a := by
  cases h with
  | univ h => exact nomatch (hw.unique hd h.isTypeOfSort).1
  | univBelow m' _ h => exact nomatch (hw.unique hd (levelRel_run_iff.1 h).isTypeOfSort).1
  | prop h => trivial
  | propBelow _ _ h => trivial

/-- `RunFieldRel.of_prop` at the nestings of the arguments of an instance. -/
theorem RunNestRel.of_prop (hd : sig.Distinct) {νs : List (Nest RunNestLeaf)} {A : Term 0 []}
    {R : RunRel} {m : Nat} (hA : A.IsTypeOfSort sig .prop m)
    (h : RunNestRel sig ι P n (fun m _ => levelRel sig ι m) (.inst νs) A R) (H : Heap)
    (t : Term 0 []) (a : Nat) : R H t a := by
  cases h with
  | codataProp | dataProp => trivial
  | codata h hI hA' _ hκ =>
    subst hA'
    exact nomatch hκ.symm.trans ((Term.IsTypeOfSort.inst h.1
      (h.2.2 ▸ TypeDeclaration.codata_name_mem_names h.2.1) hI rfl).unique hd hA).1
  | data h hI hA' _ hκ =>
    subst hA'
    exact nomatch hκ.symm.trans ((Term.IsTypeOfSort.inst h.1
      (h.2.2 ▸ TypeDeclaration.name_mem_names h.2.1) hI rfl).unique hd hA).1

theorem RunNestRel.inst_computes {νs : List (Nest RunNestLeaf)} {A : Term 0 []} {R : RunRel}
    (h : RunNestRel sig ι P n (fun m _ => levelRel sig ι m) (.inst νs) A R) :
    Computesι sig ι A A := by
  cases h with
  | codata _ _ hA | codataProp _ _ hA | data _ _ hA | dataProp _ _ hA =>
    subst hA
    exact computesι_inst

/-- Two propositions with the same truth relate every term to every address at the nestings of their
arguments. -/
theorem RunNestRel.struct_prop (hd : sig.Distinct) {p q : Prop} {νs₁ : List (Nest RunNestLeaf)}
    {τ₂ : Nest RunNestLeaf} {A₁ A₂ : Term 0 []} {R₂ : RunRel} (hA₁ : Computesι sig ι A₁ A₁)
    (h₂ : RunNestRel sig ι P n (fun m _ => levelRel sig ι m) τ₂ A₂ R₂)
    (hτ : Nest.Rel (RunNestLeaf.StructDirected sig ι n p q) (.inst νs₁) τ₂)
    (hs : StructType sig ι n A₁ A₂) {k : Nat} (hk : A₁.IsTypeOfSort sig .prop k) (H : Heap)
    (t : Term 0 []) (a : Nat) : Directed p q True (R₂ H t a) := by
  cases hτ with
  | inst hν =>
    obtain ⟨_, _, _, _, _, _, _, h, _⟩ := (hs.canonical hd hA₁ h₂.inst_computes).of_prop hd hk
    exact ⟨fun _ _ => h₂.of_prop hd (levelRel_prop_iff.1 h).isTypeOfSort H t a, fun _ _ => trivial⟩

theorem RunRel.computed_directed {p q : Prop} {R R' : RunRel} {H : Heap} {t : Term 0 []} {a : Nat}
    (h : ∀ v, Computesι sig ι t v → Directed p q (R H v a) (R' H v a)) :
    Directed p q (R.computed sig ι H t a) (R'.computed sig ι H t a) :=
  ⟨fun hp ⟨v, hv, hr⟩ => ⟨v, hv, (h v hv).1 hp hr⟩, fun hq ⟨v, hv, hr⟩ => ⟨v, hv, (h v hv).2 hq hr⟩⟩

/-- Two conjunctions are equivalent when their first members are, and their second ones are under
both first members. -/
theorem Directed.and_iff {a a' b b' : Prop} (h : a ↔ a')
    (hb : a → a' → Directed True True b b') : a ∧ b ↔ a' ∧ b' :=
  ⟨fun ⟨h₁, h₂⟩ => ⟨h.1 h₁, (hb h₁ (h.1 h₁)).iff.1 h₂⟩,
    fun ⟨h₁, h₂⟩ => ⟨h.2 h₁, (hb (h.2 h₁) h₁).iff.2 h₂⟩⟩

mutual

theorem RunUnivRel.struct (hd : sig.Distinct) (hP : ∀ m, m < n → (levelRel sig ι m).IsPer)
    (ih : RunStructBelow sig ι P n) {v : Term 0 []} {R : RunRel} :
    RunUnivRel sig ι P n (fun m _ => levelRel sig ι m) v R → ∀ {w : Term 0 []} {R' : RunRel},
      RunUnivRel sig ι P n (fun m _ => levelRel sig ι m) w R' → StructUpTo sig ι n v w →
      ∀ H t a, R H t a ↔ R' H t a
  | .univ _ _, _, _, h', hs => by
    obtain ⟨l', rfl, he⟩ := hs.sort
    cases h' with
    | univ => exact fun _ _ _ => .rfl
    | data _ _ hv | codata _ _ hv => cases hv
  | .prop _ _, _, _, h', hs => by
    obtain ⟨l', rfl, he⟩ := hs.sort
    cases h' with
    | prop => exact fun _ _ _ => .rfl
    | data _ _ hv | codata _ _ hv => cases hv
  | .codata h hI hv _ hκ hn E hE hv₀ S hS hr hb hm hF, _, _, h', hs => by
    subst hv
    obtain ⟨ls', hI', as', rfl, -⟩ := hs.codata hd h hI
    cases h' with
    | data h' _ hv' => exact (hd.inst_data_codata h' h hv'.symm).elim
    | codata h' hI₂ hv' _ hκ₂ hn₂ E₂ hE₂ hv₂ S₂ hS₂ hr₂ hb₂ hm₂ hF₂ =>
      obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.codataInst_unique h h' hv'
      refine fun H t a => Directed.and_iff
        (UnivRel.struct hd hP (structEqBelow hd n hP) hF hF₂ hs t t) fun ht ht₂ => ?_
      exact CodataType.runBlockRel_structDirected hd hP h.1 hI hI₂ hκ
        hE hE₂ hr hr₂ hm hm₂ hb hb₂
        (fun p' q' _ _ X Y hX hY hXY T hT l₁ l₂ h₁ h₂ a₁ a₂ e₁ e₂ =>
          RunDesRel.struct hd hP ih (hS X hX T hT l₁ h₁ a₁ e₁) (hS₂ Y hY T hT l₂ h₂ a₂ e₂)
            fun i => Nest.All.map_rel₃
              (r := fun x y _ => RunNestLeaf.StructDirected sig ι n p' q' x y)
              hXY (Destructors.nestAt_all _ _ i)) hv₀ hv₂ hs
        (hF.graphEq_inst ht) (hF₂.graphEq_inst ht₂)
  | .data h hI hv _ hκ hn E hE hv₀ S hS hr hb hm hF, _, _, h', hs => by
    subst hv
    obtain ⟨ls', hI', as', rfl, -⟩ := hs.data hd h hI
    cases h' with
    | codata h' _ hv' => exact (hd.inst_data_codata h h' hv').elim
    | data h' hI₂ hv' _ hκ₂ hn₂ E₂ hE₂ hv₂ S₂ hS₂ hr₂ hb₂ hm₂ hF₂ =>
      obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.dataInst_unique h h' hv'
      refine fun H t a => Directed.and_iff
        (UnivRel.struct hd hP (structEqBelow hd n hP) hF hF₂ hs t t) fun ht ht₂ => ?_
      exact DataType.runBlockRel_structDirected hd hP h.1 hI hI₂ hκ
        hE hE₂ hr hr₂ hm hm₂ hb hb₂
        (fun p' q' _ _ X Y hX hY hXY T hT c hc l₁ l₂ h₁ h₂ a₁ a₂ e₁ e₂ =>
          RunTelRel.struct hd hP ih (hS X hX T hT c hc l₁ h₁ a₁ e₁)
            (hS₂ Y hY T hT c hc l₂ h₂ a₂ e₂)
            fun i => Nest.All.map_rel₃
              (r := fun x y _ => RunNestLeaf.StructDirected sig ι n p' q' x y)
              hXY (Telescope.nestAt_all _ _ i)) hv₀ hv₂ hs
        (hF.graphEq_inst ht) (hF₂.graphEq_inst ht₂)
termination_by structural h => h

theorem RunFieldRel.struct (hd : sig.Distinct) (hP : ∀ m, m < n → (levelRel sig ι m).IsPer)
    (ih : RunStructBelow sig ι P n) {v : Term 0 []} {Q : RunRel} :
    RunFieldRel sig ι P n (fun m _ => levelRel sig ι m) v Q →
    ∀ {w : Term 0 []} {Q' : RunRel}, RunFieldRel sig ι P n (fun m _ => levelRel sig ι m) w Q' →
      StructCanonical sig ι n v w → ∀ H t a, Q H t a ↔ Q' H t a
  | .univ h, _, _, h', hvw => by
    obtain ⟨m, hm, hst⟩ := hvw.of_type hd h.isTypeOfSort
    obtain ⟨_, hR₁⟩ := (levelRel_struct_iff.1 hst).left
    obtain ⟨_, hR₂⟩ := (levelRel_struct_iff.1 hst).symm.left
    cases (h.isTypeOfSort.unique hd hR₁.isTypeOfSort).2
    obtain ⟨_, hw, rfl⟩ := h'.of_type hd hR₂.isTypeOfSort
    exact RunRel.computed_congr fun H t a =>
      RunUnivRel.struct hd hP ih h hw ⟨_, hm, hst⟩ H t a
  | .univBelow m hm h, _, _, h', hvw => by
    have h := levelRel_run_iff.1 h
    obtain ⟨m', _, hst⟩ := hvw.of_type hd h.isTypeOfSort
    obtain ⟨_, hR₁⟩ := (levelRel_struct_iff.1 hst).left
    obtain ⟨_, hR₂⟩ := (levelRel_struct_iff.1 hst).symm.left
    cases (h.isTypeOfSort.unique hd hR₁.isTypeOfSort).2
    obtain ⟨_, hw, rfl⟩ := h'.of_type hd hR₂.isTypeOfSort
    exact RunRel.computed_congr (ih m hm h hw hst)
  | .prop h, _, _, h', hvw => by
    obtain ⟨_, _, _, _, _, _, _, hw, _⟩ := hvw.of_prop hd h.isTypeOfSort
    exact fun H t a => ⟨fun _ => h'.of_prop hd (levelRel_prop_iff.1 hw).isTypeOfSort H t a,
      fun _ => trivial⟩
  | .propBelow m hm h, _, _, h', hvw => by
    obtain ⟨_, _, _, _, _, _, _, hw, _⟩ := hvw.of_prop hd (levelRel_prop_iff.1 h).isTypeOfSort
    exact fun H t a => ⟨fun _ => h'.of_prop hd (levelRel_prop_iff.1 hw).isTypeOfSort H t a,
      fun _ => trivial⟩
termination_by structural h => h

theorem RunNestRel.struct (hd : sig.Distinct) (hP : ∀ m, m < n → (levelRel sig ι m).IsPer)
    (ih : RunStructBelow sig ι P n) {τ₁ : Nest RunNestLeaf} {A₁ : Term 0 []} {Q₁ : RunRel} :
    RunNestRel sig ι P n (fun m _ => levelRel sig ι m) τ₁ A₁ Q₁ →
    ∀ {τ₂ : Nest RunNestLeaf} {A₂ : Term 0 []} {Q₂ : RunRel} {p q : Prop},
      RunNestRel sig ι P n (fun m _ => levelRel sig ι m) τ₂ A₂ Q₂ →
      Nest.Rel (RunNestLeaf.StructDirected sig ι n p q) τ₁ τ₂ → StructType sig ι n A₁ A₂ →
      ∀ H t a, GraphEq sig ι n A₁ t t → Directed p q (Q₁ H t a) (Q₂ H t a)
  | .plain hA hR, _, _, _, _, _, h', hτ, hs => by
    cases hτ
    cases h' with
    | plain hA' hR' =>
      exact fun H t a _ =>
        .of_iff (RunFieldRel.struct hd hP ih hR hR' (hs.canonical hd hA hA') H t a)
  | .direct (Y := Y), _, _, _, _, _, h', hτ, hs => by
    cases hτ with
    | direct hle =>
      cases h' with
      | direct => exact fun H t a ht => ⟨fun hp => hle.1 hp _ _ hs H t a ht,
          fun hq => hle.2 hq _ _ hs.symm H t a ((hs.graphEq_iff hd hP _ _).1 ht)⟩
  | .codata (as := as) h hI hA hadm hκ hn E hE hA₀ S hS hr hb hm, _, _, _, p, q, h', hτ,
      hA₁₂ => by
    subst hA
    cases hτ with
    | inst hν =>
      have hk := Term.IsTypeOfSort.inst (as := as) h.1
        (h.2.2 ▸ TypeDeclaration.codata_name_mem_names h.2.1) hI rfl
      have hs := (hA₁₂.canonical hd computesι_inst h'.inst_computes).of_type hd (hκ ▸ hk)
      obtain ⟨ls', hI', as', rfl, -⟩ := hs.codata hd h hI
      refine RunNestRel.codata_inv hd h hI' hκ h'
        fun hadm₂ hn₂ E₂ hE₂ hv₂ S₂ hS₂ hr₂ hb₂ hm₂ => ?_
      refine fun H t a ht => RunRel.computed_directed fun v hv => ?_
      have ht₁ := ht.computes hd hv
      exact CodataType.runBlockRel_structDirected hd hP h.1 hI hI' hκ
        hE hE₂ hr hr₂ hm hm₂ hb hb₂
        (fun p' q' hp hq X Y hX hY hXY T hT l₁ l₂ h₁ h₂ a₁ a₂ e₁ e₂ =>
          RunNestDesRel.struct hd hP ih (hS X hX T hT l₁ h₁ a₁ e₁) (hS₂ Y hY T hT l₂ h₂ a₂ e₂)
            fun i => by
              rw [Destructors.nestInAt_substLevels, Destructors.nestInAt_substLevels]
              exact Destructors.nestInAt_rel₃ (Nest.marks_rel₃_of_mem
                (r := fun x y _ => RunNestLeaf.StructDirected sig ι n p' q' x y) hXY)
                (Nesting.ofArgs_rel₃ (hν.imp fun _ _ _ h => h.imp hp hq)) _ i) hA₀ hv₂ hs
        ht₁ ((hA₁₂.graphEq_iff hd hP _ _).1 ht₁)
  | .data (as := as) h hI hA hadm hκ hn E hE hA₀ S hS hr hb hm, _, _, _, p, q, h', hτ,
      hA₁₂ => by
    subst hA
    cases hτ with
    | inst hν =>
      have hk := Term.IsTypeOfSort.inst (as := as) h.1
        (h.2.2 ▸ TypeDeclaration.name_mem_names h.2.1) hI rfl
      have hs := (hA₁₂.canonical hd computesι_inst h'.inst_computes).of_type hd (hκ ▸ hk)
      obtain ⟨ls', hI', as', rfl, -⟩ := hs.data hd h hI
      refine RunNestRel.data_inv hd h hI' hκ h'
        fun hadm₂ hn₂ E₂ hE₂ hv₂ S₂ hS₂ hr₂ hb₂ hm₂ => ?_
      refine fun H t a ht => RunRel.computed_directed fun v hv => ?_
      have ht₁ := ht.computes hd hv
      exact DataType.runBlockRel_structDirected hd hP h.1 hI hI' hκ
        hE hE₂ hr hr₂ hm hm₂ hb hb₂
        (fun p' q' hp hq X Y hX hY hXY T hT c hc l₁ l₂ h₁ h₂ a₁ a₂ e₁ e₂ =>
          RunTelRel.struct hd hP ih (hS X hX T hT c hc l₁ h₁ a₁ e₁)
            (hS₂ Y hY T hT c hc l₂ h₂ a₂ e₂)
            fun i => Telescope.nestInAt_rel₃ (Nest.marks_rel₃_of_mem
                (r := fun x y _ => RunNestLeaf.StructDirected sig ι n p' q' x y) hXY)
              (Nesting.ofArgs_rel₃ (hν.imp fun _ _ _ h => h.imp hp hq)) _ i) hA₀ hv₂ hs
        ht₁ ((hA₁₂.graphEq_iff hd hP _ _).1 ht₁)
  | .codataProp (as := as) h hI hA hadm hκ hn, _, _, _, _, _, h', hτ, hs =>
    fun H t a _ => RunNestRel.struct_prop hd (hA ▸ computesι_inst) h' hτ hs
      (hκ ▸ hA ▸ Term.IsTypeOfSort.inst (as := as) h.1
        (h.2.2 ▸ TypeDeclaration.codata_name_mem_names h.2.1) hI rfl) H t a
  | .dataProp (as := as) h hI hA hadm hκ hn, _, _, _, _, _, h', hτ, hs =>
    fun H t a _ => RunNestRel.struct_prop hd (hA ▸ computesι_inst) h' hτ hs
      (hκ ▸ hA ▸ Term.IsTypeOfSort.inst (as := as) h.1
        (h.2.2 ▸ TypeDeclaration.name_mem_names h.2.1) hI rfl) H t a
termination_by structural h => h

theorem RunTelRel.struct (hd : sig.Distinct) (hP : ∀ m, m < n → (levelRel sig ι m).IsPer)
    (ih : RunStructBelow sig ι P n) {rs₁ : Nat → Nest RunNestLeaf} {ps : List Parameter}
    {Θ₁ : Telescope 0 [] ps} {J₁ : RunFieldsRel} :
    RunTelRel sig ι P n (fun m _ => levelRel sig ι m) rs₁ Θ₁ J₁ →
    ∀ {rs₂ : Nat → Nest RunNestLeaf} {Θ₂ : Telescope 0 [] ps} {J₂ : RunFieldsRel} {p q : Prop},
      RunTelRel sig ι P n (fun m _ => levelRel sig ι m) rs₂ Θ₂ J₂ →
      (∀ i, Nest.Rel (RunNestLeaf.StructDirected sig ι n p q) (rs₁ i) (rs₂ i)) →
      (p → StructTel sig ι n Θ₁ Θ₂) → (q → StructTel sig ι n Θ₂ Θ₁) →
      ∀ H ts as, (p → SelfTel sig ι n Θ₁ ts) → (q → SelfTel sig ι n Θ₂ ts) →
        Directed p q (J₁ H ts as) (J₂ H ts as)
  | .nil, _, _, _, _, _, h', _, _, _ => by cases h'; exact fun _ _ _ _ _ => .of_iff .rfl
  | .cons hA hF hR G hG hrs _, _, _, _, p, q, h', hr, h₁, h₂ => by
    refine fun H ts as s₁ s₂ => .of_or fun hpq => ?_
    cases h' with
    | nested hrs' => exact (hrs' ((hr 0).eq_plain.1.2 hrs)).elim
    | cons hA' hF' hR' G' hG' hrs' =>
      match ts, as with
      | .nil, _ | .cons _ _, [] => exact .of_iff .rfl
      | .cons t ts, a :: as =>
        have hs := StructTel.cons_or hd hP h₁ h₂ hpq
        have ht := hpq.elim (fun hp => (s₁ hp).1) fun hq => (hs.graphEq_iff hd hP _ _).2 (s₂ hq).1
        have ht' := (hs.graphEq_iff hd hP _ _).1 ht
        have htF := (GraphEq.iff hd hP hA hF _ _).1 ht
        have htF' := (GraphEq.iff hd hP hA' hF' _ _).1 ht'
        have hRR := RunFieldRel.struct hd hP ih hR hR' (hs.canonical hd hA hA') H t a
        have hrest := RunTelRel.struct hd hP ih (hG t htF) (hG' t htF') (fun i => hr (i + 1))
          (fun hp => ((h₁ hp).cons_inv hd hP).2 _ _ ht)
          (fun hq => ((h₂ hq).cons_inv hd hP).2 _ _ ht') H ts as (fun hp => (s₁ hp).2)
          fun hq => (s₂ hq).2
        exact ⟨fun hp ⟨⟨_, h⟩, h'⟩ => ⟨⟨htF', fun e => hRR.1 (h e)⟩, hrest.1 hp h'⟩,
          fun hq ⟨⟨_, h⟩, h'⟩ => ⟨⟨htF, fun e => hRR.2 (h e)⟩, hrest.2 hq h'⟩⟩
  | .nested hrs hR G hG _, _, _, _, p, q, h', hr, h₁, h₂ => by
    refine fun H ts as s₁ s₂ => .of_or fun hpq => ?_
    cases h' with
    | cons _ _ _ _ _ hrs' => exact (hrs ((hr 0).eq_plain.1.1 hrs')).elim
    | nested hrs' hR' G' hG' =>
      match ts, as with
      | .nil, _ | .cons _ _, [] => exact .of_iff .rfl
      | .cons t ts, a :: as =>
        have hs := StructTel.cons_or hd hP h₁ h₂ hpq
        have ht := hpq.elim (fun hp => (s₁ hp).1) fun hq => (hs.graphEq_iff hd hP _ _).2 (s₂ hq).1
        have ht' := (hs.graphEq_iff hd hP _ _).1 ht
        have hRR := RunNestRel.struct hd hP ih hR hR' (hr 0) hs H t a ht
        have hrest := RunTelRel.struct hd hP ih (hG t) (hG' t) (fun i => hr (i + 1))
          (fun hp => ((h₁ hp).cons_inv hd hP).2 _ _ ht)
          (fun hq => ((h₂ hq).cons_inv hd hP).2 _ _ ht') H ts as (fun hp => (s₁ hp).2)
          fun hq => (s₂ hq).2
        exact ⟨fun hp ⟨h, h'⟩ => ⟨fun e => hRR.1 hp (h e), hrest.1 hp h'⟩,
          fun hq ⟨h, h'⟩ => ⟨fun e => hRR.2 hq (h e), hrest.2 hq h'⟩⟩
termination_by structural h => h

/-- The telescopes without position, which either comparison of them compares both ways, at every
term, since their relations only hold of terms equal to themselves. -/
theorem RunTelRel.struct_iff (hd : sig.Distinct) (hP : ∀ m, m < n → (levelRel sig ι m).IsPer)
    (ih : RunStructBelow sig ι P n) {rs₁ : Nat → Nest RunNestLeaf} {ps : List Parameter}
    {Θ₁ : Telescope 0 [] ps} {J₁ : RunFieldsRel} :
    RunTelRel sig ι P n (fun m _ => levelRel sig ι m) rs₁ Θ₁ J₁ → (∀ i, rs₁ i = .plain) →
    ∀ {Θ₂ : Telescope 0 [] ps} {J₂ : RunFieldsRel},
      RunTelRel sig ι P n (fun m _ => levelRel sig ι m) (fun _ => .plain) Θ₂ J₂ →
      StructTel sig ι n Θ₁ Θ₂ ∨ StructTel sig ι n Θ₂ Θ₁ → ∀ H ts as, J₁ H ts as ↔ J₂ H ts as
  | .nil, _, _, _, h', _ => by cases h'; exact fun _ _ _ => .rfl
  | .nested hrs _ _ _ _, hr, _, _, _, _ => (hrs (hr 0)).elim
  | .cons hA hF hR G hG hrs _, hr, _, _, h', h₁₂ => by
    cases h' with
    | nested hrs' => exact (hrs' rfl).elim
    | cons hA' hF' hR' G' hG' hrs' =>
      have hs := StructTel.cons_or hd hP (p := StructTel sig ι n _ _) id id h₁₂
      refine fun H ts as => ?_
      match ts, as with
      | .nil, _ | .cons _ _, [] => exact .rfl
      | .cons t ts, a :: as =>
        have hFF := FieldRel.struct hd hP (structEqBelow hd n hP) hF hF'
          (hs.canonical hd hA hA') t t
        have hRR := RunFieldRel.struct hd hP ih hR hR' (hs.canonical hd hA hA') H t a
        refine Directed.and_iff (a := _ ∧ _) (a' := _ ∧ _)
          ⟨fun ⟨h, h'⟩ => ⟨hFF.1 h, fun e => hRR.1 (h' e)⟩,
            fun ⟨h, h'⟩ => ⟨hFF.2 h, fun e => hRR.2 (h' e)⟩⟩
          fun ⟨ht, _⟩ ⟨ht', _⟩ => .of_iff ?_
        exact RunTelRel.struct_iff hd hP ih (hG t ht) (fun i => hr (i + 1)) (hG' t ht')
          (h₁₂.imp (fun h => (h.cons_inv hd hP).2 _ _ ((GraphEq.iff hd hP hA hF _ _).2 ht))
            fun h => (h.cons_inv hd hP).2 _ _ ((GraphEq.iff hd hP hA' hF' _ _).2 ht')) H ts as
termination_by structural h => h

theorem RunDesRel.struct (hd : sig.Distinct) (hP : ∀ m, m < n → (levelRel sig ι m).IsPer)
    (ih : RunStructBelow sig ι P n) {D : Name} {rs₁ : Nat → Nest RunNestLeaf} {Γ : Scope}
    {ns : List Name} {ds₁ : Destructors 0 Γ ns} {θ₁ : Subst 0 [] Γ} {S₁ : RunObsRel} :
    RunDesRel sig ι P n (fun m _ => levelRel sig ι m) D rs₁ ds₁ @θ₁ S₁ →
    ∀ {rs₂ : Nat → Nest RunNestLeaf} {ds₂ : Destructors 0 Γ ns} {θ₂ : Subst 0 [] Γ}
      {S₂ : RunObsRel} {p q : Prop},
      RunDesRel sig ι P n (fun m _ => levelRel sig ι m) D rs₂ ds₂ @θ₂ S₂ →
      (∀ i, Nest.Rel (RunNestLeaf.StructDirected sig ι n p q) (rs₁ i) (rs₂ i)) →
      (p → StructDes sig ι n ds₁ ds₂ @θ₁ @θ₂) → (q → StructDes sig ι n ds₂ ds₁ @θ₂ @θ₁) →
      ∀ H o a, (p → SelfDes sig ι n ds₁ @θ₁ o) → (q → SelfDes sig ι n ds₂ @θ₂ o) →
        Directed p q (S₁ H o a) (S₂ H o a)
  | .nil, _, _, _, _, _, _, h', _, _, _ => by cases h'; exact fun _ _ _ _ _ => .of_iff .rfl
  | .cons (i := i) (ς := ς) hi hΘ hJ F R hB hF hR G hG _ hrs _, _, _, _, _, p, q, h', hr, h₁,
      h₂ => by
    refine fun H o a s₁ s₂ => .of_or fun hpq => ?_
    cases h' with
    | recursive _ hrs' | nested _ hrs' => exact nomatch hrs'.symm.trans ((hr 0).eq_plain.1.2 hrs)
    | cons hi' hΘ' hJ' F' R' hB' hF' hR' G' hG' _ hrs' _ =>
      obtain ⟨rfl, rfl, -, rfl, hψ⟩ := StructDes.grades_or h₁ h₂ hpq
      cases hψ
      cases hi.symm.trans hi'
      have hJJ := RunTelRel.struct_iff hd hP ih hJ (fun _ => rfl) hJ'
        (hpq.imp (fun hp => ((h₁ hp).cons_inv hd hP).1) fun hq => ((h₂ hq).cons_inv hd hP).1)
      obtain ⟨hf, hf'⟩ := StructDes.abstractionRel hd hP h₁ h₂ s₁ s₂ hpq hΘ hΘ'
        (fun ts hts => have ⟨_, hv⟩ := hB ts hts; ⟨_, .plain hv (hF ts hts _ hv)⟩)
        (fun ts hts => have ⟨_, hv⟩ := hB' ts hts; ⟨_, .plain hv (hF' ts hts _ hv)⟩)
      have habs := RunAbstractionRel.struct_directed (i := i) (ς := ς) hd hP h₁ h₂ s₁ s₂ hJ hJ' hJJ
        (Q₁ := R) (Q₂ := R') (fun H ts bs hts hs H' t a _ => by
          have hts₁ := RunTelRel.fieldsRel hd hP hJ (fun _ => rfl) _ _ hΘ (fun _ => rfl) H _ bs hts
          have hts₂ := RunTelRel.fieldsRel hd hP hJ' (fun _ => rfl) _ _ hΘ' (fun _ => rfl) H _ bs
            ((hJJ _ _ _).1 hts)
          obtain ⟨_, hv⟩ := hB ts hts₁
          obtain ⟨_, hv'⟩ := hB' ts hts₂
          exact .of_iff (RunFieldRel.struct hd hP ih (hR ts hts₁ _ hv) (hR' ts hts₂ _ hv')
            (hs.canonical hd hv hv') H' t a)) H a
      have hrest := RunDesRel.struct hd hP ih (hG _ hf) (hG' _ hf') (fun i => hr (i + 1))
        (fun hp => ((h₁ hp).cons_inv hd hP).2.2 _ _ (s₁ hp).1)
        (fun hq => ((h₂ hq).cons_inv hd hP).2.2 _ _ (s₂ hq).1) H o a (fun hp => (s₁ hp).2)
        fun hq => (s₂ hq).2
      exact ⟨fun hp ⟨_, h, h'⟩ => ⟨hf', fun e => habs.1 hp (h e), hrest.1 hp h'⟩,
        fun hq ⟨_, h, h'⟩ => ⟨hf, fun e => habs.2 hq (h e), hrest.2 hq h'⟩⟩
  | .recursive (i := i) (ς := ς) hi hrs hJ R hR G hG, _, _, _, _, p, q, h', hr, h₁, h₂ => by
    refine fun H o a s₁ s₂ => .of_or fun hpq => ?_
    have hle := hr 0
    rw [hrs] at hle
    cases h' with
    | cons _ _ _ _ _ _ _ _ _ _ _ hrs' _ | nested _ hrs' => rw [hrs'] at hle; cases hle
    | recursive hi' hrs' hJ' R' hR' G' hG' =>
      rw [hrs'] at hle
      cases hle with | direct hle => ?_
      obtain ⟨rfl, rfl, -, rfl, hψ⟩ := StructDes.grades_or h₁ h₂ hpq
      cases hψ
      cases hi.symm.trans hi'
      have hJJ := RunTelRel.struct_iff hd hP ih hJ (fun _ => rfl) hJ'
        (hpq.imp (fun hp => ((h₁ hp).cons_inv hd hP).1) fun hq => ((h₂ hq).cons_inv hd hP).1)
      have habs := RunAbstractionRel.struct_directed (i := i) (ς := ς) hd hP h₁ h₂ s₁ s₂ hJ hJ' hJJ
        (Q₁ := R) (Q₂ := R') (fun H ts bs hts hs H' t a ht =>
          ⟨fun hp h => (hR' ts H bs ((hJJ _ _ _).1 hts) _ _ _).2
            (hle.1 hp _ _ hs _ _ _ ht ((hR ts H bs hts _ _ _).1 h)),
          fun hq h => (hR ts H bs hts _ _ _).2 (hle.2 hq _ _ hs.symm _ _ _
            ((hs.graphEq_iff hd hP _ _).1 ht) ((hR' ts H bs ((hJJ _ _ _).1 hts) _ _ _).1 h))⟩) H a
      have hrest := RunDesRel.struct hd hP ih (hG (o _ _)) (hG' (o _ _)) (fun i => hr (i + 1))
        (fun hp => ((h₁ hp).cons_inv hd hP).2.2 _ _ (s₁ hp).1)
        (fun hq => ((h₂ hq).cons_inv hd hP).2.2 _ _ (s₂ hq).1) H o a (fun hp => (s₁ hp).2)
        fun hq => (s₂ hq).2
      exact ⟨fun hp ⟨h, h'⟩ => ⟨fun e => habs.1 hp (h e), hrest.1 hp h'⟩,
        fun hq ⟨h, h'⟩ => ⟨fun e => habs.2 hq (h e), hrest.2 hq h'⟩⟩
  | .nested (i := i) (ς := ς) hi hrs hJ R hR G hG, _, _, _, _, p, q, h', hr, h₁, h₂ => by
    refine fun H o a s₁ s₂ => .of_or fun hpq => ?_
    cases h' with
    | cons _ _ _ _ _ _ _ _ _ _ _ hrs' _ => exact nomatch hrs.symm.trans ((hr 0).eq_plain.1.1 hrs')
    | recursive _ hrs' =>
      have hle := hr 0
      rw [hrs, hrs'] at hle
      cases hle
    | nested hi' hrs' hJ' R' hR' G' hG' =>
      obtain ⟨rfl, rfl, -, rfl, hψ⟩ := StructDes.grades_or h₁ h₂ hpq
      cases hψ
      cases hi.symm.trans hi'
      have hJJ := RunTelRel.struct_iff hd hP ih hJ (fun _ => rfl) hJ'
        (hpq.imp (fun hp => ((h₁ hp).cons_inv hd hP).1) fun hq => ((h₂ hq).cons_inv hd hP).1)
      have habs := RunAbstractionRel.struct_directed (i := i) (ς := ς) hd hP h₁ h₂ s₁ s₂ hJ hJ' hJJ
        (Q₁ := R) (Q₂ := R') (fun H ts bs hts hs =>
          RunNestRel.struct hd hP ih (hR ts H bs hts) (hR' ts H bs ((hJJ _ _ _).1 hts)) (hr 0) hs)
        H a
      have hrest := RunDesRel.struct hd hP ih (hG (o _ _)) (hG' (o _ _)) (fun i => hr (i + 1))
        (fun hp => ((h₁ hp).cons_inv hd hP).2.2 _ _ (s₁ hp).1)
        (fun hq => ((h₂ hq).cons_inv hd hP).2.2 _ _ (s₂ hq).1) H o a (fun hp => (s₁ hp).2)
        fun hq => (s₂ hq).2
      exact ⟨fun hp ⟨h, h'⟩ => ⟨fun e => habs.1 hp (h e), hrest.1 hp h'⟩,
        fun hq ⟨h, h'⟩ => ⟨fun e => habs.2 hq (h e), hrest.2 hq h'⟩⟩
termination_by structural h => h

theorem RunNestDesRel.struct (hd : sig.Distinct) (hP : ∀ m, m < n → (levelRel sig ι m).IsPer)
    (ih : RunStructBelow sig ι P n) {D : Name} {m₁ : Name → Option RunNestLeaf} {Γ : Scope}
    {ν₁ : Nesting RunNestLeaf Γ} {ns : List Name} {ds₁ : Destructors 0 Γ ns} {θ₁ : Subst 0 [] Γ}
    {S₁ : RunObsRel} :
    RunNestDesRel sig ι P n (fun m _ => levelRel sig ι m) D m₁ @ν₁ ds₁ @θ₁ S₁ →
    ∀ {m₂ : Name → Option RunNestLeaf} {ν₂ : Nesting RunNestLeaf Γ}
      {ds₂ : Destructors 0 Γ ns} {θ₂ : Subst 0 [] Γ} {S₂ : RunObsRel} {p q : Prop},
      RunNestDesRel sig ι P n (fun m _ => levelRel sig ι m) D m₂ @ν₂ ds₂ @θ₂ S₂ →
      (∀ i, Nest.Rel (RunNestLeaf.StructDirected sig ι n p q) (ds₁.nestInAt m₁ @ν₁ i)
        (ds₂.nestInAt m₂ @ν₂ i)) →
      (p → StructDes sig ι n ds₁ ds₂ @θ₁ @θ₂) → (q → StructDes sig ι n ds₂ ds₁ @θ₂ @θ₁) →
      ∀ H o a, (p → SelfDes sig ι n ds₁ @θ₁ o) → (q → SelfDes sig ι n ds₂ @θ₂ o) →
        Directed p q (S₁ H o a) (S₂ H o a)
  | .nil, _, _, _, _, _, _, _, h', _, _, _ => by cases h'; exact fun _ _ _ _ _ => .of_iff .rfl
  | .cons (i := i) (ς := ς) hi hν hΘ hJ F R hF hR G hG _ _, _, _, _, _, _, p, q, h', hr, h₁,
      h₂ => by
    refine fun H o a s₁ s₂ => .of_or fun hpq => ?_
    cases h' with
    | nested _ hν' => exact (hν' ((hr 0).eq_plain.1.2 hν)).elim
    | cons hi' hν' hΘ' hJ' F' R' hF' hR' G' hG' _ _ =>
      obtain ⟨rfl, rfl, -, rfl, hψ⟩ := StructDes.grades_or h₁ h₂ hpq
      cases hψ
      cases hi.symm.trans hi'
      have hJJ := RunTelRel.struct_iff hd hP ih hJ (fun _ => rfl) hJ'
        (hpq.imp (fun hp => ((h₁ hp).cons_inv hd hP).1) fun hq => ((h₂ hq).cons_inv hd hP).1)
      obtain ⟨hf, hf'⟩ := StructDes.abstractionRel hd hP h₁ h₂ s₁ s₂ hpq hΘ hΘ'
        (fun ts hts => ⟨_, hF ts hts⟩) (fun ts hts => ⟨_, hF' ts hts⟩)
      have habs := RunAbstractionRel.struct_directed (i := i) (ς := ς) hd hP h₁ h₂ s₁ s₂ hJ hJ' hJJ
        (Q₁ := R) (Q₂ := R') (fun H ts bs hts hs =>
          RunNestRel.struct hd hP ih
            (hR ts (RunTelRel.fieldsRel hd hP hJ (fun _ => rfl) _ _ hΘ (fun _ => rfl) H _ bs hts))
            (hR' ts (RunTelRel.fieldsRel hd hP hJ' (fun _ => rfl) _ _ hΘ' (fun _ => rfl) H _ bs
              ((hJJ _ _ _).1 hts))) .plain hs) H a
      have hrest := RunNestDesRel.struct hd hP ih (hG _ hf) (hG' _ hf') (fun i => hr (i + 1))
        (fun hp => ((h₁ hp).cons_inv hd hP).2.2 _ _ (s₁ hp).1)
        (fun hq => ((h₂ hq).cons_inv hd hP).2.2 _ _ (s₂ hq).1) H o a (fun hp => (s₁ hp).2)
        fun hq => (s₂ hq).2
      exact ⟨fun hp ⟨_, h, h'⟩ => ⟨hf', fun e => habs.1 hp (h e), hrest.1 hp h'⟩,
        fun hq ⟨_, h, h'⟩ => ⟨hf, fun e => habs.2 hq (h e), hrest.2 hq h'⟩⟩
  | .nested (i := i) (ς := ς) hi hν hΘ hJ R hR G hG _, _, _, _, _, _, p, q, h', hr, h₁, h₂ => by
    refine fun H o a s₁ s₂ => .of_or fun hpq => ?_
    cases h' with
    | cons _ hν' => exact (hν ((hr 0).eq_plain.1.1 hν')).elim
    | nested hi' hν' hΘ' hJ' R' hR' G' hG' _ =>
      obtain ⟨rfl, rfl, -, rfl, hψ⟩ := StructDes.grades_or h₁ h₂ hpq
      cases hψ
      cases hi.symm.trans hi'
      have hJJ := RunTelRel.struct_iff hd hP ih hJ (fun _ => rfl) hJ'
        (hpq.imp (fun hp => ((h₁ hp).cons_inv hd hP).1) fun hq => ((h₂ hq).cons_inv hd hP).1)
      have habs := RunAbstractionRel.struct_directed (i := i) (ς := ς) hd hP h₁ h₂ s₁ s₂ hJ hJ' hJJ
        (Q₁ := R) (Q₂ := R') (fun H ts bs hts hs =>
          RunNestRel.struct hd hP ih
            (hR ts (RunTelRel.fieldsRel hd hP hJ (fun _ => rfl) _ _ hΘ (fun _ => rfl) H _ bs hts))
            (hR' ts (RunTelRel.fieldsRel hd hP hJ' (fun _ => rfl) _ _ hΘ' (fun _ => rfl) H _ bs
              ((hJJ _ _ _).1 hts))) (hr 0) hs) H a
      have hrest := RunNestDesRel.struct hd hP ih (hG (o _ _)) (hG' (o _ _)) (fun i => hr (i + 1))
        (fun hp => ((h₁ hp).cons_inv hd hP).2.2 _ _ (s₁ hp).1)
        (fun hq => ((h₂ hq).cons_inv hd hP).2.2 _ _ (s₂ hq).1) H o a (fun hp => (s₁ hp).2)
        fun hq => (s₂ hq).2
      exact ⟨fun hp ⟨h, h'⟩ => ⟨fun e => habs.1 hp (h e), hrest.1 hp h'⟩,
        fun hq ⟨h, h'⟩ => ⟨fun e => habs.2 hq (h e), hrest.2 hq h'⟩⟩
termination_by structural h => h

end

/-- `(struct.ⓡ)` at the levels below `n`, given the partial equivalence relations of these
levels. -/
theorem runStructBelow (hd : sig.Distinct) :
    ∀ n, (∀ m, m < n → (levelRel sig ι m).IsPer) → RunStructBelow sig ι P n
  | 0, _ => fun _ hm => absurd hm (Nat.not_lt_zero _)
  | n + 1, hP => fun m hm _ _ _ _ h h' hs => by
    have ih := runStructBelow hd n fun k hk => hP k (Nat.lt_succ_of_lt hk)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hlt | rfl
    · exact ih m hlt h h' hs
    · exact RunUnivRel.struct hd (fun k hk => hP k (Nat.lt_succ_of_lt hk)) ih h h'
        ⟨_, Nat.le_refl _, hs⟩

/-- `(struct.ⓡ)` at the types of the level `n`, given the partial equivalence relations of the
levels below it. -/
theorem RunUnivRel.struct_iff (hd : sig.Distinct) (hP : ∀ m, m < n → (levelRel sig ι m).IsPer)
    {v w : Term 0 []} {R R' : RunRel} (h : RunUnivRel sig ι P n (fun m _ => levelRel sig ι m) v R)
    (h' : RunUnivRel sig ι P n (fun m _ => levelRel sig ι m) w R')
    (hs : (levelRel sig ι n).struct v w) (H : Heap) (t : Term 0 []) (a : Nat) :
    R H t a ↔ R' H t a :=
  RunUnivRel.struct hd hP (runStructBelow hd n hP) h h' ⟨_, Nat.le_refl _, hs⟩ H t a

end Sic.Core
