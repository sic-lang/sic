module

/-!
# Choice Over Finite Types

This module proves, without the axiom of choice, that a relation that gives each element of a finite
type a value has a function that gives them one: the values are chosen one after the other.

ADE have no such choice, since the relations of theirs that give a value are functions of Agda.
-/

@[expose] public section

namespace Sic.Math

/-- The type `α` is finite in this sense: a relation that gives each of its elements a value has a
function that gives them one. -/
def FiniteChoice (α : Type) : Prop :=
  ∀ {β : Type} (P : α → β → Prop), (∀ a, ∃ b, P a b) → ∃ f : α → β, ∀ a, P a (f a)

/-- A type whose elements are those of a list has such functions. -/
theorem FiniteChoice.of_mem {α : Type} [DecidableEq α] (l : List α) (hl : ∀ a, a ∈ l) :
    FiniteChoice α := fun {β} P h => by
  have go : ∀ l : List α, ∃ f : (a : α) → a ∈ l → β, ∀ a ha, P a (f a ha) := fun l => by
    induction l with
    | nil => exact ⟨nofun, nofun⟩
    | cons a l ih =>
      obtain ⟨f, hf⟩ := ih
      obtain ⟨b, hb⟩ := h a
      refine ⟨fun a' ha' => if e : a' = a then b else f a' ((List.mem_cons.1 ha').resolve_left e),
        fun a' ha' => ?_⟩
      dsimp only
      split
      · next e => exact e ▸ hb
      · exact hf _ _
  obtain ⟨f, hf⟩ := go l
  exact ⟨fun a => f a (hl a), fun a => hf a _⟩

/-- The functions from the numbers below `n` to such a type are such a type. -/
theorem FiniteChoice.pi {α : Type} (h : FiniteChoice α) : (n : Nat) → FiniteChoice (Fin n → α)
  | 0, _, _, hP =>
    let ⟨b, hb⟩ := hP nofun
    ⟨fun _ => b, fun a => by rw [show a = nofun from funext fun i => i.elim0]; exact hb⟩
  | n + 1, β, P, hP => by
    let cons (a : α) (g : Fin n → α) : Fin (n + 1) → α := fun i => Fin.cases a g i
    obtain ⟨F, hF⟩ := h (fun a (G : (Fin n → α) → β) => ∀ g, P (cons a g) (G g))
      fun a => FiniteChoice.pi h n (fun g b => P (cons a g) b) fun g => hP _
    refine ⟨fun g => F (g 0) fun i => g i.succ, fun g => ?_⟩
    have : g = cons (g 0) fun i => g i.succ := funext fun i => by
      cases i using Fin.cases <;> rfl
    conv => arg 1; rw [this]
    exact hF _ _

end Sic.Math
