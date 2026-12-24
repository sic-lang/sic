module

public import Sic.Core.Lifting.Nesting.Lifted
public import Sic.Core.Shape.Results
public import Sic.Core.Substitution.Fits
import Sic.Core.Shape.Results.Factor

/-!
# Shapes Read From the Block

This module states what the shape of a type lifted reads of the shapes of the types of the block:
those of the types that its nesting holds, and whether one of them is open.
It is open exactly when the nesting has a position at a type of an open shape.

ADE have no nested fields.
-/

@[expose] public section

namespace Sic.Core

variable {k : Nat} {β : Type}

theorem Nest.holds_of_tail {ns : List (Nest β)} {a : β} : (∃ ν ∈ ns.tail, ν.Holds a) →
    ∃ ν ∈ ns, ν.Holds a :=
  fun ⟨_, hν, h⟩ => ⟨_, List.mem_of_mem_tail hν, h⟩

theorem Nest.holds_of_headD {ns : List (Nest β)} {a : β} (h : (ns.headD .plain).Holds a) :
    ∃ ν ∈ ns, ν.Holds a := by
  cases ns with
  | nil => exact nomatch h
  | cons => exact ⟨_, .head _, h⟩

mutual

/-- Two blocks that give the same shapes to the types that the nesting holds give the same shape to
a type of this nesting. -/
theorem Term.shape_agree {v : Lifting.Variables} {lookup : Shape.Lookup}
    {block block' : Name → Option Shape.Motive} :
    {Γ : Scope} → {ν : Nesting Shape.Motive Γ} → {n : Nest Name} →
      (∀ E, n.Holds E → block E = block' E) → (A : Term k Γ) →
        A.shape v lookup block @ν n = A.shape v lookup block' @ν n
  | _, _, n, h, .inst _ _ _ _ as => by
    cases n with
    | direct E => exact h E .direct
    | plain =>
      simp only [Term.shape, Nest.args]
      rw [InstanceArgs.shapes_agree (fun _ h => by simp at h) as]
    | inst ns =>
      simp only [Term.shape, Nest.args]
      rw [InstanceArgs.shapes_agree (fun E ⟨_, hν, hE⟩ => h E (.inst hν hE)) as]
  | _, _, _, _, .var .. | _, _, _, _, .sort _ | _, _, _, _, .const .. | _, _, _, _, .ctor ..
  | _, _, _, _, .recursor .. | _, _, _, _, .obs .. | _, _, _, _, .corec ..
  | _, _, _, _, .equality .. | _, _, _, _, .refl .. | _, _, _, _, .transp ..
  | _, _, _, _, .propExt .. | _, _, _, _, .coind .. => rfl

theorem InstanceArgs.shapes_agree {v : Lifting.Variables} {lookup : Shape.Lookup}
    {block block' : Name → Option Shape.Motive} :
    {Γ Δ : Scope} → {ν : Nesting Shape.Motive Γ} → {ns : List (Nest Name)} →
      (∀ E, (∃ n ∈ ns, n.Holds E) → block E = block' E) → (as : InstanceArgs k Γ Δ) →
        as.shapes v lookup block @ν ns = as.shapes v lookup block' @ν ns
  | _, _, _, _, _, .nil => rfl
  | _, _, _, _, h, .snoc as B => by
    rw [InstanceArgs.shapes, InstanceArgs.shapes,
      InstanceArgs.shapes_agree (fun E hE => h E (Nest.holds_of_tail hE)) as,
      Term.shape_agree (fun E hE => h E (Nest.holds_of_headD hE)) B]

end

theorem Shape.isOpen_lifting_of_mem {ms : List (Nat × Shape.Motive)} {x : Nat × Shape.Motive}
    (hx : x ∈ ms) (h : x.2.next.isOpen = true) {σ : Shape} :
    (Shape.Next.lifting (Shape.motivesTop ms) σ).isOpen = true := by
  have : Shape.motivesTop ms = false := Bool.eq_false_iff.2 fun h' =>
    nomatch h.symm.trans (Shape.motivesTop_iff.1 h' x hx)
  rw [this]
  rfl

mutual

/-- The shape of a type whose nesting holds a type of the block of an open shape is open. -/
theorem Term.shape_isOpen_of_holds {v : Lifting.Variables} {lookup : Shape.Lookup}
    {block : Name → Option Shape.Motive} {E : Name} {m₀ : Shape.Motive} (hE : block E = some m₀)
    (ho : m₀.next.isOpen = true) :
    {Γ : Scope} → {ν : Nesting Shape.Motive Γ} → (n : Nest Name) → n.Holds E → (A : Term k Γ) →
      A.Fits n → ∀ m, A.shape v lookup block @ν n = some m → m.next.isOpen = true
  | _, _, .plain, h, _, _, _, _ => nomatch h
  | _, _, .direct _, h, A, hf, m, hm => by
    cases h
    cases A with
    | inst =>
      cases hE.symm.trans hm
      exact ho
    | _ => exact hf.elim
  | _, _, .inst ns, h, _, hf, m, hm => by
    obtain ⟨_, _, _, _, _, as, rfl, hf⟩ := hf
    cases h with
    | inst hν h =>
      simp only [Term.shape, Nest.args] at hm
      split at hm
      · next hs =>
        obtain ⟨σ, -, rfl⟩ := Option.map_eq_some_iff.1 hm
        obtain ⟨x, hx, hxo⟩ :=
          InstanceArgs.shapes_isOpen_of_holds hE ho ns ⟨_, hν, h⟩ as hf _ hs
        exact Shape.isOpen_lifting_of_mem hx hxo
      · cases hm
termination_by _ _ n => sizeOf n

theorem InstanceArgs.shapes_isOpen_of_holds {v : Lifting.Variables} {lookup : Shape.Lookup}
    {block : Name → Option Shape.Motive} {E : Name} {m₀ : Shape.Motive} (hE : block E = some m₀)
    (ho : m₀.next.isOpen = true) :
    {Γ Δ : Scope} → {ν : Nesting Shape.Motive Γ} → (ns : List (Nest Name)) →
      (∃ n ∈ ns, n.Holds E) → (as : InstanceArgs k Γ Δ) → as.Fits ns →
        ∀ ms, as.shapes v lookup block @ν ns = some ms → ∃ x ∈ ms, x.2.next.isOpen = true
  | _, _, _, [], h, _, _, _, _ => by simp at h
  | _, _, _, n :: ns, h, .snoc as B, hf, ms, hm => by
    rw [InstanceArgs.shapes] at hm
    obtain ⟨n', hn, h⟩ := h
    split at hm
    · next l m hl hB =>
      cases hm
      rcases List.mem_cons.1 hn with hn | hn
      · exact ⟨_, List.mem_append_right _ (.head _),
          Term.shape_isOpen_of_holds hE ho n (hn ▸ h) B hf.1 m hB⟩
      · obtain ⟨x, hx, hxo⟩ := InstanceArgs.shapes_isOpen_of_holds hE ho ns ⟨n', hn, h⟩ as hf.2 _
          hl
        exact ⟨x, List.mem_append_left _ hx, hxo⟩
    · next l hl hB =>
      split at hm
      · next hp =>
        cases hm
        rcases List.mem_cons.1 hn with rfl | hn
        · cases (Nest.isPlain_iff.1 hp : n' = .plain)
          exact nomatch h
        · exact InstanceArgs.shapes_isOpen_of_holds hE ho ns ⟨n', hn, h⟩ as hf.2 _ hl
      · cases hm
    · cases hm
termination_by _ _ _ ns => sizeOf ns

end

/-- The shapes that `block` gives the types of a block are open at the types that `f` keeps, and at
these types alone. -/
structure Shape.OpenAt (f : Name → Option β) (block : Name → Option Shape.Motive) : Prop where
  /-- A type that `f` keeps has an open shape. -/
  kept : ∀ D, f D ≠ none → ∃ m, block D = some m ∧ m.next.isOpen = true
  /-- A type that `f` does not keep has no open shape. -/
  other : ∀ D, f D = none → ∀ m, block D = some m → m.next.isOpen = false

theorem Shape.OpenAt.map {γ : Type} {f : Name → Option β} {block : Name → Option Shape.Motive}
    (h : Shape.OpenAt f block) (g : β → γ) : Shape.OpenAt (fun D => (f D).map g) block :=
  ⟨fun D hD => h.kept D fun h' => hD (h' ▸ rfl),
    fun D hD => h.other D (Option.map_eq_none_iff.1 hD)⟩

/-- The shape of a type is open exactly when its nesting has a position once lifted. -/
theorem Shape.OpenAt.shape {f : Name → Option β} {block : Name → Option Shape.Motive}
    (h : Shape.OpenAt f block) {v : Lifting.Variables} {lookup : Shape.Lookup} {Γ : Scope}
    {n : Nest Name} {A : Term k Γ} (hf : A.Fits n) {m : Shape.Motive}
    (hm : A.shape v lookup block Nesting.plain n = some m) :
    (n.lifted f = .plain → m.next.isOpen = false) ∧
      (n.lifted f ≠ .plain → m.next.isOpen = true) := by
  refine ⟨fun hn => ?_, fun hn => ?_⟩
  · let block' : Name → Option Shape.Motive := fun D => if (f D).isSome then none else block D
    rw [Term.shape_agree (block' := block') fun E hE => by
      show _ = if (f E).isSome then none else block E
      rw [hE.of_lifted hn]; rfl] at hm
    refine Term.shape_isOpen (fun D m hD => ?_) Nesting.motives_plain hm
    have hD : (if (f D).isSome then none else block D) = some m := hD
    split at hD
    · cases hD
    · next hs => exact h.other D (Option.not_isSome_iff_eq_none.1 hs) m hD
  · obtain ⟨E, hE, hfE⟩ := Nest.exists_of_lifted f n hn
    obtain ⟨m₀, hb, ho⟩ := h.kept E hfE
    exact Term.shape_isOpen_of_holds hb ho n hE A hf m hm

end Sic.Core
