module

/-!
# Relations

This module holds the properties of the relations that Lean does not provide.

ADE have no counterpart of the property of the accessible elements: the standard library of Agda
gives it in two steps, the accessibility for the transitive closure (`accessible`, in
`Relation/Binary/Construct/Closure/Transitive.agda`) and the asymmetry of the relation at an
accessible element (`acc⇒asym`, in `Induction/WellFounded.agda`, which ADE import), but ADE do not
state it.
-/

@[expose] public section

/-! ## Accessibility

No path down from an element accessible for a relation comes back to it. -/

theorem Acc.not_transGen_self {α : Sort _} {r : α → α → Prop} {a : α} (h : Acc r a) :
    ¬ Relation.TransGen r a a := by
  have h' := h.transGen
  clear h
  induction h' with
  | intro x _ ih => exact fun hx => ih x hx hx

/-! ## Graphs

A graph, a property of an element and of a relation, gives each element the relation that it holds
of it, which is the relation of the graph when the graph holds of one relation at most, up to the
equivalence of relations, since two relations that relate the same elements are equal. -/

namespace Sic.Math

theorem Rel₂.ext_of_iff {α β : Type} {S S' : α → β → Prop} (h : ∀ a b, S a b ↔ S' a b) :
    S = S' :=
  funext fun a => funext fun b => propext (h a b)

theorem Rel₃.ext_of_iff {α β γ : Type} {S S' : α → β → γ → Prop}
    (h : ∀ a b c, S a b c ↔ S' a b c) : S = S' :=
  funext fun a => funext fun b => funext fun c => propext (h a b c)

/-- The relation that the graph `P` gives `x`. -/
def Rel₂.ofGraph {X α β : Type} (P : X → (α → β → Prop) → Prop) : X → α → β → Prop :=
  fun x a b => ∃ S, P x S ∧ S a b

theorem Rel₂.ofGraph_eq {X α β : Type} {P : X → (α → β → Prop) → Prop} {x : X}
    {S : α → β → Prop} (h : P x S) (hP : ∀ S', P x S' → ∀ a b, S' a b ↔ S a b) :
    Rel₂.ofGraph P x = S :=
  Rel₂.ext_of_iff fun a b => ⟨fun ⟨_, h', hs⟩ => (hP _ h' a b).1 hs, fun hs => ⟨S, h, hs⟩⟩

/-- The relation between three elements that the graph `P` gives `x`. -/
def Rel₃.ofGraph {X α β γ : Type} (P : X → (α → β → γ → Prop) → Prop) :
    X → α → β → γ → Prop :=
  fun x a b c => ∃ S, P x S ∧ S a b c

theorem Rel₃.ofGraph_eq {X α β γ : Type} {P : X → (α → β → γ → Prop) → Prop} {x : X}
    {S : α → β → γ → Prop} (h : P x S) (hP : ∀ S', P x S' → ∀ a b c, S' a b c ↔ S a b c) :
    Rel₃.ofGraph P x = S :=
  Rel₃.ext_of_iff fun a b c => ⟨fun ⟨_, h', hs⟩ => (hP _ h' a b c).1 hs, fun hs => ⟨S, h, hs⟩⟩

/-! ## Partial Equivalence Relations

A partial equivalence relation is symmetric and transitive, and its elements are those that it
relates to themselves. -/

/-- `R` is a partial equivalence relation. -/
structure IsPer {α : Type} (R : α → α → Prop) : Prop where
  /-- `R` is symmetric. -/
  symm {t u : α} : R t u → R u t
  /-- `R` is transitive. -/
  trans {t u w : α} : R t u → R u w → R t w

theorem IsPer.left {α : Type} {R : α → α → Prop} (h : IsPer R) {t u : α} (htu : R t u) : R t t :=
  h.trans htu (h.symm htu)

theorem IsPer.right {α : Type} {R : α → α → Prop} (h : IsPer R) {t u : α} (htu : R t u) :
    R u u :=
  h.trans (h.symm htu) htu

/-- Of two elements that are the same or related, the first is related to itself exactly when the
second is by the same relation. -/
theorem IsPer.self_iff {α : Type} {R R' : α → α → Prop} (h : IsPer R)
    (hR : ∀ t u, R t u ↔ R' t u) {t u : α} (htu : t = u ∨ R t u) : R t t ↔ R' u u := by
  rcases htu with rfl | htu
  · exact hR _ _
  · exact iff_of_true (h.left htu) ((hR _ _).1 (h.right htu))

end Sic.Math
