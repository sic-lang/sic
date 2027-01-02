module

public import Sic.Core.SameRun.Correspondence

/-!
# Related Heaps

This module defines the relation of the heaps of two runs at a point of them, and how it grows: the
two runs allocate related values, or one of them allocates values without use at run time.
The relation of the addresses only grows, as the heaps do.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading Sic.Math

/-- The number of the cells that a closure or a resumed value captures, and `0` for the other
values. -/
def Skeletal.Value.captured : Skeletal.Value → Nat
  | .corec _ C _ _ _ _ | .resumed _ C _ _ _ _ => C.length
  | _ => 0

/-- The number of the cells that a closure or a resumed value captures, and `0` for the other
values. -/
def Value.captured : Value → Nat
  | .corec _ C _ _ _ _ | .resumed _ C _ _ _ _ => C.length
  | _ => 0

/-- The heaps `H` and `H'` of two runs are related by `β`, which relates each address to one address
at most: the values at related addresses correspond and capture environments of the same length, and
the other values have no use at run time. -/
structure RelatedHeaps (sig : Signature) (E : ErasedRecursors) (β : Nat → Nat → Prop)
    (H : Skeletal.Heap) (H' : Heap) : Prop where
  /-- Each address of `H` is related to one address of `H'` at most. -/
  right_unique : ∀ b b' c', β b b' → β b c' → b' = c'
  /-- Each address of `H'` is related to one address of `H` at most. -/
  left_unique : ∀ b c b', β b b' → β c b' → b = c
  /-- The values at related addresses correspond. -/
  values : ∀ b b', β b b' → ∃ v v', H[b]? = some v ∧ H'[b']? = some v' ∧
    Value.Corresponds sig E β v v' ∧ v.captured = v'.captured
  /-- The value of `H` at an address that is not related has no use at run time. -/
  left_unused : ∀ b v, H[b]? = some v → (∃ b', β b b') ∨ v.Unused
  /-- The value of `H'` at an address that is not related has no use at run time. -/
  right_unused : ∀ b' v', H'[b']? = some v' → (∃ b, β b b') ∨ v'.Unused

/-- The relation `β` of the heaps `H` and `H'` grows to the relation `β₁` of the heaps `H₁` and
`H₁'`, which extend them. -/
structure Grows (sig : Signature) (E : ErasedRecursors) (β : Nat → Nat → Prop) (H : Skeletal.Heap)
    (H' : Heap) (β₁ : Nat → Nat → Prop) (H₁ : Skeletal.Heap) (H₁' : Heap) : Prop where
  /-- The addresses stay related. -/
  le : ∀ b b', β b b' → β₁ b b'
  /-- The heap of the first run extends. -/
  left : H <+: H₁
  /-- The heap of the second run extends. -/
  right : H' <+: H₁'
  /-- The heaps are related. -/
  heaps : RelatedHeaps sig E β₁ H₁ H₁'

theorem RelatedHeaps.refl {sig : Signature} {E : ErasedRecursors} {β : Nat → Nat → Prop}
    {H : Skeletal.Heap} {H' : Heap} (h : RelatedHeaps sig E β H H') :
    Grows sig E β H H' β H H' :=
  ⟨fun _ _ h => h, List.prefix_refl _, List.prefix_refl _, h⟩

theorem Grows.trans {sig : Signature} {E : ErasedRecursors} {β β₁ β₂ : Nat → Nat → Prop}
    {H H₁ H₂ : Skeletal.Heap} {H' H₁' H₂' : Heap} (h : Grows sig E β H H' β₁ H₁ H₁')
    (h' : Grows sig E β₁ H₁ H₁' β₂ H₂ H₂') : Grows sig E β H H' β₂ H₂ H₂' :=
  ⟨fun _ _ hb => h'.le _ _ (h.le _ _ hb), h.left.trans h'.left, h.right.trans h'.right, h'.heaps⟩

/-- The address of a value of a list stays that of this value when the list extends. -/
theorem getElem?_of_prefix {α : Type} {as bs : List α} {i : Nat}
    {a : α} (h : as <+: bs) (ha : as[i]? = some a) : bs[i]? = some a := by
  obtain ⟨_, rfl⟩ := h
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 ha).1, ha]

/-- The value at an address of the second run that is related to the address of a value of the first
one. -/
theorem RelatedHeaps.value {sig : Signature} {E : ErasedRecursors} {β : Nat → Nat → Prop}
    {H : Skeletal.Heap} {H' : Heap} (h : RelatedHeaps sig E β H H') {b b' : Nat} (hb : β b b')
    {v : Skeletal.Value} (hv : H[b]? = some v) :
    ∃ v', H'[b']? = some v' ∧ Value.Corresponds sig E β v v' ∧ v.captured = v'.captured := by
  obtain ⟨w, w', hw, hw', hww⟩ := h.values b b' hb
  cases hv.symm.trans hw
  exact ⟨w', hw', hww⟩

/-- The value at an address of the first run that is related to the address of a value of the second
one. -/
theorem RelatedHeaps.value' {sig : Signature} {E : ErasedRecursors} {β : Nat → Nat → Prop}
    {H : Skeletal.Heap} {H' : Heap} (h : RelatedHeaps sig E β H H') {b b' : Nat} (hb : β b b')
    {v' : Value} (hv : H'[b']? = some v') :
    ∃ v, H[b]? = some v ∧ Value.Corresponds sig E β v v' ∧ v.captured = v'.captured := by
  obtain ⟨w, w', hw, hw', hww⟩ := h.values b b' hb
  cases hv.symm.trans hw'
  exact ⟨w, hw, hww⟩

/-! ## Growth of the Relation -/

theorem RelatedCells.mono {β β₁ : Nat → Nat → Prop} (hβ : ∀ b b', β b b' → β₁ b b') {n : Nat}
    {X Y : Set (Fin n)} (hX : ∀ x, x ∈ Y → x ∈ X) {C C' : List Nat}
    (h : RelatedCells β X C C') : RelatedCells β₁ Y C C' := fun x hx =>
  let ⟨c, c', hc, hc', hb⟩ := h x (hX x hx)
  ⟨c, c', hc, hc', hβ _ _ hb⟩

theorem Value.Corresponds.grow {sig : Signature} {E : ErasedRecursors} {β β₁ : Nat → Nat → Prop}
    (hβ : ∀ b b', β b b' → β₁ b b') {v : Skeletal.Value} {v' : Value} :
    Value.Corresponds sig E β v v' → Value.Corresponds sig E β₁ v v'
  | .erased => .erased
  | .ctor hs => .ctor (hs.imp hβ)
  | .corec h hC hs => .corec h (hC.mono hβ fun _ h => h) (hs.imp hβ)
  | .cell h => .cell (hβ _ _ h)
  | .resumed h hC ha => .resumed h (hC.mono hβ fun _ h => h) (hβ _ _ ha)

theorem RelatedHeaps.lt {sig : Signature} {E : ErasedRecursors} {β : Nat → Nat → Prop}
    {H : Skeletal.Heap} {H' : Heap} (h : RelatedHeaps sig E β H H') {b b' : Nat} (hb : β b b') :
    b < H.length ∧ b' < H'.length :=
  let ⟨_, _, hv, hv', _⟩ := h.values b b' hb
  ⟨(List.getElem?_eq_some_iff.1 hv).1, (List.getElem?_eq_some_iff.1 hv').1⟩

/-- The value at an address of a list with one more element. -/
theorem getElem?_push_eq_some {α : Type} {as : List α} {a b : α} {i : Nat}
    (h : (as ++ [a])[i]? = some b) : as[i]? = some b ∨ (i = as.length ∧ b = a) := by
  rcases Nat.lt_trichotomy i as.length with hi | rfl | hi
  · rw [List.getElem?_append_left hi] at h
    exact .inl h
  · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at h
    cases h
    exact .inr ⟨rfl, rfl⟩
  · rw [List.getElem?_append_right (Nat.le_of_lt hi)] at h
    obtain ⟨k, hk⟩ : ∃ k, i - as.length = k + 1 := ⟨i - as.length - 1, by omega⟩
    rw [hk] at h
    exact nomatch h

theorem getElem?_push {α : Type} (as : List α) (a : α) : (as ++ [a])[as.length]? = some a := by
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

/-- The two runs allocate values that correspond, at related addresses. -/
theorem RelatedHeaps.push {sig : Signature} {E : ErasedRecursors} {β : Nat → Nat → Prop}
    {H : Skeletal.Heap} {H' : Heap} (h : RelatedHeaps sig E β H H') {v : Skeletal.Value}
    {v' : Value} (hv : Value.Corresponds sig E β v v') (hc : v.captured = v'.captured) :
    ∃ β₁, Grows sig E β H H' β₁ (H ++ [v]) (H' ++ [v']) ∧ β₁ H.length H'.length := by
  have hβ : ∀ b b', β b b' → β b b' ∨ (b = H.length ∧ b' = H'.length) := fun _ _ => .inl
  refine ⟨fun b b' => β b b' ∨ (b = H.length ∧ b' = H'.length),
    ⟨hβ, List.prefix_append _ _, List.prefix_append _ _, ?_, ?_, ?_, ?_, ?_⟩, .inr ⟨rfl, rfl⟩⟩
  · rintro b b' c' (h₁ | ⟨rfl, rfl⟩) (h₂ | ⟨h₂, rfl⟩)
    · exact h.right_unique _ _ _ h₁ h₂
    · exact absurd (h.lt h₁).1 (by omega)
    · exact absurd (h.lt h₂).1 (by omega)
    · rfl
  · rintro b c b' (h₁ | ⟨rfl, rfl⟩) (h₂ | ⟨rfl, h₂⟩)
    · exact h.left_unique _ _ _ h₁ h₂
    · exact absurd (h.lt h₁).2 (by omega)
    · exact absurd (h.lt h₂).2 (by omega)
    · rfl
  · rintro b b' (h₁ | ⟨rfl, rfl⟩)
    · obtain ⟨w, w', hw, hw', hww, hcc⟩ := h.values _ _ h₁
      exact ⟨w, w', getElem?_of_prefix (List.prefix_append _ _) hw,
        getElem?_of_prefix (List.prefix_append _ _) hw', hww.grow hβ, hcc⟩
    · exact ⟨v, v', getElem?_push _ _, getElem?_push _ _, hv.grow hβ, hc⟩
  · intro b w hw
    rcases getElem?_push_eq_some hw with hw | ⟨rfl, -⟩
    · exact (h.left_unused _ _ hw).imp (fun ⟨b', hb⟩ => ⟨b', .inl hb⟩) id
    · exact .inl ⟨_, .inr ⟨rfl, rfl⟩⟩
  · intro b w hw
    rcases getElem?_push_eq_some hw with hw | ⟨rfl, -⟩
    · exact (h.right_unused _ _ hw).imp (fun ⟨b', hb⟩ => ⟨b', .inl hb⟩) id
    · exact .inl ⟨_, .inr ⟨rfl, rfl⟩⟩

/-- The first run allocates values without use at run time. -/
theorem RelatedHeaps.left {sig : Signature} {E : ErasedRecursors} {β : Nat → Nat → Prop}
    {H : Skeletal.Heap} {H' : Heap} (h : RelatedHeaps sig E β H H') {L : Skeletal.Heap}
    (hL : ∀ v ∈ L, v.Unused) : Grows sig E β H H' β (H ++ L) H' := by
  refine ⟨fun _ _ h => h, List.prefix_append _ _, List.prefix_refl _, h.right_unique,
    h.left_unique, fun b b' hb => ?_, fun b v hv => ?_, h.right_unused⟩
  · obtain ⟨w, w', hw, hw'⟩ := h.values _ _ hb
    exact ⟨w, w', getElem?_of_prefix (List.prefix_append _ _) hw, hw'⟩
  · rcases Nat.lt_or_ge b H.length with hl | hl
    · rw [List.getElem?_append_left hl] at hv
      exact h.left_unused _ _ hv
    · rw [List.getElem?_append_right hl] at hv
      exact .inr (hL _ (List.mem_of_getElem? hv))

/-- The second run allocates values without use at run time. -/
theorem RelatedHeaps.right {sig : Signature} {E : ErasedRecursors} {β : Nat → Nat → Prop}
    {H : Skeletal.Heap} {H' : Heap} (h : RelatedHeaps sig E β H H') {L : Heap}
    (hL : ∀ v ∈ L, v.Unused) : Grows sig E β H H' β H (H' ++ L) := by
  refine ⟨fun _ _ h => h, List.prefix_refl _, List.prefix_append _ _, h.right_unique,
    h.left_unique, fun b b' hb => ?_, h.left_unused, fun b v hv => ?_⟩
  · obtain ⟨w, w', hw, hw', hww⟩ := h.values _ _ hb
    exact ⟨w, w', hw, getElem?_of_prefix (List.prefix_append _ _) hw', hww⟩
  · rcases Nat.lt_or_ge b H'.length with hl | hl
    · rw [List.getElem?_append_left hl] at hv
      exact h.right_unused _ _ hv
    · rw [List.getElem?_append_right hl] at hv
      exact .inr (hL _ (List.mem_of_getElem? hv))

/-- The two runs allocate the cells of related addresses. -/
theorem RelatedHeaps.bind {sig : Signature} {E : ErasedRecursors} {β : Nat → Nat → Prop}
    {H : Skeletal.Heap} {H' : Heap} (h : RelatedHeaps sig E β H H') {as as' : List Nat}
    (has : List.Pointwise β as as') (πs : List Multiplicity) :
    ∃ β₁, Grows sig E β H H' β₁ (H.bind πs as) (H'.bind πs as') ∧
      ∀ i, i < πs.length → i < as.length → β₁ (H.length + i) (H'.length + i) :=
  match has, πs with
  | .nil, πs => by
    refine ⟨β, ?_, fun _ _ hi => absurd hi (Nat.not_lt_zero _)⟩
    simpa only [Skeletal.Heap.bind, Heap.bind, List.zipWith_nil_right, List.append_nil]
      using h.refl
  | .cons .., [] => by
    refine ⟨β, ?_, fun _ hi _ => absurd hi (Nat.not_lt_zero _)⟩
    simpa only [Skeletal.Heap.bind, Heap.bind, List.zipWith_nil_left, List.append_nil]
      using h.refl
  | .cons ha has, π :: πs => by
    obtain ⟨β₁, h₁, hβ₁⟩ := h.push (.cell (π := π) ha) rfl
    obtain ⟨β₂, h₂, hβ₂⟩ := h₁.heaps.bind (has.imp h₁.le) πs
    refine ⟨β₂, ?_, fun i hi hi' => ?_⟩
    · have h := h₁.trans h₂
      simpa only [Skeletal.Heap.bind, Heap.bind, List.zipWith_cons_cons, List.append_assoc,
        List.singleton_append] using h
    · cases i with
      | zero => exact h₂.le _ _ hβ₁
      | succ i =>
        have h := hβ₂ i (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hi')
        simp only [List.length_append, List.length_singleton] at h
        rwa [Nat.add_assoc, Nat.add_assoc, Nat.add_comm 1 i] at h

/-- A cell of a list of cells of the multiplicity `0` has no use at run time. -/
theorem Skeletal.Value.unused_of_mem_cells {πs : List Multiplicity} (hπ : ∀ π ∈ πs, π = .zero)
    {as : List Nat} {v : Skeletal.Value} (hv : v ∈ List.zipWith Skeletal.Value.cell πs as) :
    v.Unused := by
  induction πs generalizing as with
  | nil => exact nomatch hv
  | cons π πs ih =>
    cases as with
    | nil => exact nomatch hv
    | cons a as =>
      rcases List.mem_cons.1 hv with rfl | hv
      · exact hπ π List.mem_cons_self
      · exact ih (fun π h => hπ π (List.mem_cons_of_mem _ h)) hv

/-- A cell of a list of cells of the multiplicity `0` has no use at run time. -/
theorem Value.unused_of_mem_cells {πs : List Multiplicity} (hπ : ∀ π ∈ πs, π = .zero)
    {as : List Nat} {v : Value} (hv : v ∈ List.zipWith Value.cell πs as) : v.Unused := by
  induction πs generalizing as with
  | nil => exact nomatch hv
  | cons π πs ih =>
    cases as with
    | nil => exact nomatch hv
    | cons a as =>
      rcases List.mem_cons.1 hv with rfl | hv
      · exact hπ π List.mem_cons_self
      · exact ih (fun π h => hπ π (List.mem_cons_of_mem _ h)) hv

/-- The two runs allocate cells of the multiplicity `0`, of any addresses, then the cells of related
addresses. -/
theorem RelatedHeaps.bindUnused {sig : Signature} {E : ErasedRecursors} {β : Nat → Nat → Prop}
    {H : Skeletal.Heap} {H' : Heap} (h : RelatedHeaps sig E β H H') {πs πs' : List Multiplicity}
    (hπ : ∀ π ∈ πs, π = .zero) {as as' rs rs' : List Nat} (ha : as.length = πs.length)
    (ha' : as'.length = πs.length) (hr : List.Pointwise β rs rs') :
    ∃ β₁, Grows sig E β H H' β₁ (H.bind (πs ++ πs') (as ++ rs)) (H'.bind (πs ++ πs') (as' ++ rs')) ∧
      ∀ i, i < πs'.length → i < rs.length →
        β₁ (H.length + (πs.length + i)) (H'.length + (πs.length + i)) := by
  have h₁ := h.left (L := List.zipWith Skeletal.Value.cell πs as)
    fun _ => Skeletal.Value.unused_of_mem_cells hπ
  have h₂ := h₁.trans (h₁.heaps.right (L := List.zipWith Value.cell πs as')
    fun _ => Value.unused_of_mem_cells hπ)
  obtain ⟨β₁, h₃, hβ⟩ := h₂.heaps.bind hr πs'
  refine ⟨β₁, ?_, fun i hi hi' => ?_⟩
  · have h := h₂.trans h₃
    simpa only [Skeletal.Heap.bind, Heap.bind, List.append_assoc, List.zipWith_append ha.symm,
      List.zipWith_append ha'.symm] using h
  · have h := hβ i hi hi'
    simpa only [List.length_append, List.length_zipWith, ha, ha', Nat.min_self, Nat.add_assoc]
      using h

/-! ## Environments -/

/-- The environments `C` and `C'` have the same length and give each variable of the set `X` related
cells. -/
structure RelatedEnvs (β : Nat → Nat → Prop) {n : Nat} (X : Set (Fin n)) (C C' : List Nat) :
    Prop where
  /-- The environments have the same length. -/
  length : C.length = C'.length
  /-- The cells of the variables of the set are related. -/
  cells : RelatedCells β X C C'

theorem RelatedEnvs.mono {β β₁ : Nat → Nat → Prop} (hβ : ∀ b b', β b b' → β₁ b b') {n : Nat}
    {X Y : Set (Fin n)} (hX : ∀ x, x ∈ Y → x ∈ X) {C C' : List Nat}
    (h : RelatedEnvs β X C C') : RelatedEnvs β₁ Y C C' :=
  ⟨h.length, h.cells.mono hβ hX⟩

/-- The environments under `k` new variables, whose cells stand at the addresses from `s` and from
`s'`, the last variable first. -/
theorem RelatedEnvs.extend {β : Nat → Nat → Prop} {n k : Nat} {X : Set (Fin n)}
    {Y : Set (Fin (n + k))} {C C' : List Nat} (h : RelatedEnvs β X C C') {s s' : Nat}
    (hY : ∀ x : Fin n, x.addNat k ∈ Y → x ∈ X)
    (hs : ∀ y : Fin (n + k), y ∈ Y → (y : Nat) < k → β (s + (k - 1 - y)) (s' + (k - 1 - y))) :
    RelatedEnvs β Y ((List.range' s k).reverse ++ C) ((List.range' s' k).reverse ++ C') := by
  refine ⟨by simp only [List.length_append, List.length_reverse, List.length_range', h.length],
    fun y hy => ?_⟩
  rcases Nat.lt_or_ge (y : Nat) k with hl | hl
  · have hg : ∀ (s : Nat) (C : List Nat),
        ((List.range' s k).reverse ++ C)[(y : Nat)]? = some (s + (k - 1 - y)) := fun s C => by
      rw [List.getElem?_append_left (by simpa only [List.length_reverse, List.length_range']),
        List.getElem?_reverse (by simpa only [List.length_range']), List.length_range',
        List.getElem?_range' (by omega), Nat.one_mul]
    exact ⟨_, _, hg s C, hg s' C', hs y hy hl⟩
  · have he : (⟨y - k, by omega⟩ : Fin n).addNat k = y := Fin.ext (by
      simp only [Fin.val_addNat]
      omega)
    obtain ⟨c, c', hc, hc', hb⟩ := h.cells ⟨y - k, by omega⟩ (hY _ (he ▸ hy))
    refine ⟨c, c', ?_, ?_, hb⟩
    · rw [← List.getElem?_reverse_range'_append_right s k] at hc
      rwa [Nat.sub_add_cancel hl] at hc
    · rw [← List.getElem?_reverse_range'_append_right s' k] at hc'
      rwa [Nat.sub_add_cancel hl] at hc'

/-! ## Runs -/

/-- Values that correspond correspond for a relation of the recursors whose term is erased that the
first one implies. -/
theorem Value.Corresponds.mono {sig : Signature} {E F : ErasedRecursors} (hEF : E.Implies F)
    {β : Nat → Nat → Prop} {v : Skeletal.Value} {v' : Value} :
    Value.Corresponds sig E β v v' → Value.Corresponds sig F β v v'
  | .erased => .erased
  | .ctor hs => .ctor hs
  | .corec h hC hs => .corec (h.mono hEF) hC hs
  | .cell h => .cell h
  | .resumed h hC ha => .resumed (h.mono hEF) hC ha

/-- Runs whose heaps, values and cells read are related are the same, when `E` relates only the
recursors whose term is erased of the same type. -/
theorem RelatedHeaps.sameRun {sig : Signature} {E : ErasedRecursors}
    (hE : E.Implies fun _ _ _ Z ı ϱ => SameRecursion sig Z ı ϱ) {β : Nat → Nat → Prop}
    {H : Skeletal.Heap} {H' : Heap} (h : RelatedHeaps sig E β H H') {a a' : Nat} (ha : β a a') {R R' : List Nat}
    (hR : List.Pointwise β R R') : SameRun sig β a H R a' H' R' where
  right_unique := h.right_unique
  left_unique := h.left_unique
  value := ha
  reads := hR
  values b b' hb := by
    obtain ⟨v, v', hv, hv', hvv, -⟩ := h.values b b' hb
    exact ⟨v, v', hv, hv', hvv.mono hE⟩
  left_unused := h.left_unused
  right_unused := h.right_unused

/-- The empty heaps of two runs are related. -/
theorem RelatedHeaps.empty {sig : Signature} {E : ErasedRecursors} :
    RelatedHeaps sig E (fun _ _ => False) [] [] where
  right_unique _ _ _ h := h.elim
  left_unique _ _ _ h := h.elim
  values _ _ h := h.elim
  left_unused _ _ h := nomatch h
  right_unused _ _ h := nomatch h

/-- The empty environments of two runs are related. -/
theorem RelatedEnvs.empty {β : Nat → Nat → Prop} {X : Set (Fin 0)} : RelatedEnvs β X [] [] :=
  ⟨rfl, fun x => x.elim0⟩

end Sic.Core
