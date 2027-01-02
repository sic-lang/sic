module

public import Sic.Core.SameRun.Block
public import Sic.Core.SameRun.Heap

/-!
# Eliminations of the Two Runs

This module defines when the recursors of the two runs eliminate the same value: related values when
they keep their term, and the value of a skeleton and `↯` when their term is erased.
It gives the heaps and the environments in which the two runs evaluate the branch that they choose,
and reads the two rules of a recursor whose term is erased as one.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading Sic.Math

/-- The recursors of the multiplicity `ρ`, of the requirements `ϱ` and `ϱ'` and of the branches `Ns`
and `Ns'` eliminate the same value at the addresses `a` and `a'`: the addresses are related when the
recursors keep their term, and otherwise hold the value of a skeleton of a type of a block and `↯`.
The depth of the skeleton is enough for the recursions when `W` holds, which the comparison of a run
with the only cases to a run with the skeletons asks. -/
inductive Eliminates (sig : Signature) (W : Prop) (β : Nat → Nat → Prop) (H : Skeletal.Heap)
    (H' : Heap) {n : Nat} (Ns : Skeletal.TargetBranches n) (Ns' : TargetBranches n)
    (ρ ϱ ϱ' : Multiplicity) (ı : Option Nat) (a a' : Nat) : Prop where
  /-- The recursors keep their term. -/
  | kept (hρ : ρ ≠ .zero) (hϱ : ϱ = ϱ') (h : β a a')
  /-- The term of the recursors is erased. -/
  | erased {B : Block} {d : Nat} {D : Name} (hρ : ρ = .zero) (hϱ : ϱ = .omega)
      (hı : ı = B.onlyCase D) (hB : ∀ Z ı, B.Relates Z ı → SameRecursion sig Z ı ϱ')
      (hN : B.Erases Ns Ns') (hD : D ∈ B.names) (h : (B.skeleton d D).At H a)
      (h' : H'[a']? = some .erased) (hW : W → B.Enough Ns' d D)

/-- The recursors of the multiplicity `ρ`, of the requirements `ϱ` and `ϱ'` and of the branches `Ns`
and `Ns'` eliminate the same values at the addresses `as` and `as'` of the fields on which the
results `ks'` recurse. -/
structure EliminatesFields (sig : Signature) (W : Prop) (β : Nat → Nat → Prop) (H : Skeletal.Heap)
    (H' : Heap) {n : Nat} (Ns : Skeletal.TargetBranches n) (Ns' : TargetBranches n)
    (P : Skeletal.Skeleton → Option Nat → Prop) (ρ ϱ ϱ' : Multiplicity)
    (ks' : List RecursiveResult) (as as' : List Nat) : Prop where
  /-- The recursors correspond, on the skeletons and the only cases that `P` relates. -/
  recursors : Recursors (Erasable sig) ρ ϱ ϱ' Ns Ns' P
  /-- The fields are as many. -/
  length : as.length = as'.length
  /-- The fields are related when the recursors keep their term. -/
  related : ρ ≠ .zero → List.Pointwise β as as'
  /-- The recursors eliminate the same value at each field on which a result recurses. -/
  fields : ∀ l ı, .field l ı ∈ ks' → ∀ a a', as[l]? = some a → as'[l]? = some a' →
    Eliminates sig W β H H' Ns Ns' ρ ϱ ϱ' ı a a'

theorem Eliminates.grow {sig : Signature} {W : Prop} {E : ErasedRecursors}
    {β β₁ : Nat → Nat → Prop} {H H₁ : Skeletal.Heap} {H' H₁' : Heap} {n : Nat}
    {Ns : Skeletal.TargetBranches n} {Ns' : TargetBranches n} {ρ ϱ ϱ' : Multiplicity}
    {ı : Option Nat} {a a' : Nat} (hg : Grows sig E β H H' β₁ H₁ H₁') :
    Eliminates sig W β H H' Ns Ns' ρ ϱ ϱ' ı a a' → Eliminates sig W β₁ H₁ H₁' Ns Ns' ρ ϱ ϱ' ı a a'
  | .kept hρ hϱ h => .kept hρ hϱ (hg.le _ _ h)
  | .erased hρ hϱ hı hB hN hD h h' hW =>
    .erased hρ hϱ hı hB hN hD (h.mono hg.left) (List.getElem?_of_prefix hg.right h') hW

theorem EliminatesFields.grow {sig : Signature} {W : Prop} {E : ErasedRecursors}
    {β β₁ : Nat → Nat → Prop} {H H₁ : Skeletal.Heap} {H' H₁' : Heap} {n : Nat}
    {Ns : Skeletal.TargetBranches n} {Ns' : TargetBranches n}
    {P : Skeletal.Skeleton → Option Nat → Prop} {ρ ϱ ϱ' : Multiplicity} {k : RecursiveResult}
    {ks' : List RecursiveResult} {as as' : List Nat} (hg : Grows sig E β H H' β₁ H₁ H₁')
    (h : EliminatesFields sig W β H H' Ns Ns' P ρ ϱ ϱ' (k :: ks') as as') :
    EliminatesFields sig W β₁ H₁ H₁' Ns Ns' P ρ ϱ ϱ' ks' as as' :=
  ⟨h.recursors, h.length, fun hρ => (h.related hρ).imp hg.le, fun l ı hl a a' ha ha' =>
    (h.fields l ı (List.mem_cons_of_mem _ hl) a a' ha ha').grow hg⟩

/-- The fields of related constructors, for recursors that keep their term. -/
theorem EliminatesFields.kept {sig : Signature} {W : Prop} {β : Nat → Nat → Prop}
    {H : Skeletal.Heap} {H' : Heap} {n : Nat} {Ns : Skeletal.TargetBranches n}
    {Ns' : TargetBranches n} {ρ ϱ : Multiplicity} {ks' : List RecursiveResult} {as as' : List Nat}
    (hρ : ρ ≠ .zero) (h : List.Pointwise β as as') :
    EliminatesFields sig W β H H' Ns Ns' (SameType sig) ρ ϱ ϱ ks' as as' where
  recursors := .inl ⟨hρ, rfl⟩
  length := h.length
  related _ := h
  fields l ı _ a a' ha ha' := by
    obtain ⟨b, hb, hab⟩ := h.getElem? ha
    cases hb.symm.trans ha'
    exact .kept hρ rfl hab

/-! ## Erased Recursors at a Branch -/

/-- The first run evaluates the term of a skeleton where the second one allocates `↯`. -/
theorem RelatedHeaps.erase {sig : Signature} {E : ErasedRecursors} {β : Nat → Nat → Prop}
    {H H₁ : Skeletal.Heap} {H' : Heap} (h : RelatedHeaps sig E β H H')
    (hL : ∃ L, H₁ = H ++ L ∧ ∀ v ∈ L, v.Unused) :
    Grows sig E β H H' β H₁ (H' ++ [.erased]) := by
  obtain ⟨L, rfl, hL⟩ := hL
  have hg := h.left hL
  refine hg.trans (hg.heaps.right fun v hv => ?_)
  cases List.mem_singleton.1 hv
  exact trivial

/-- The case of the constructor of a skeleton is the only case of its type. -/
theorem Block.onlyCase_of_at {B : Block} {d : Nat} {D : Name} {H : Skeletal.Heap} {a i : Nat}
    {πs ϱs : List Multiplicity} {as : List Nat} (h : (B.skeleton (d + 1) D).At H a)
    (ha : H[a]? = some (.ctor i πs ϱs as)) : B.onlyCase D = some i := by
  cases hi : B.onlyCase D with
  | none =>
    simp only [Block.skeleton, hi, Skeletal.Skeleton.At] at h
    exact nomatch ha.symm.trans h
  | some i' =>
    simp only [Block.skeleton, hi] at h
    obtain ⟨_, h, -⟩ := h
    injection Option.some.inj (h.symm.trans ha) with hi'
    exact congrArg some hi'

/-- What a recursor whose term is erased gives its branch `⟨a, b, πs, κs, πs', ks, N⟩` and the
corresponding one: the fields of the skeleton at the addresses `as` of the first run. -/
structure ErasedBranch (sig : Signature) (W : Prop) (H : Skeletal.Heap) (H' : Heap) {n : Nat}
    (Ns : Skeletal.TargetBranches n) (Ns' : TargetBranches n) (ρ ϱ ϱ' : Multiplicity)
    (x a' i a b : Nat) (κs : Fin a → Multiplicity) (ks : Fin b → Skeletal.RecursiveResult)
    (ks' : Fin b → RecursiveResult) (N' : Target (n + (a + b)))
    (P : Skeletal.Skeleton → Option Nat → Prop) (as : List Nat) : Prop where
  /-- The value of the skeleton is a constructor of the case of the branch. -/
  value : H[x]? = some (.ctor i (List.replicate a .zero) (List.replicate a .omega) as)
  /-- The constructor has the fields of the branch. -/
  length : as.length = a
  /-- The branch requires no ownership of the fields. -/
  coefficients : ∀ l, κs l ≤ .zero
  /-- The recursive results correspond. -/
  results : ∀ j, RecursiveResult.Corresponds P (ks j) (ks' j)
  /-- The results recurse on fields of the constructor. -/
  positions : ∀ j l, ks j = .field l → l < a
  /-- The branch uses none of its fields. -/
  occurs : ∀ y : Fin (n + (a + b)), b ≤ (y : Nat) → (y : Nat) < a + b → ¬ N'.Occurs y
  /-- The recursors eliminate the same value at each field on which a result recurses. -/
  fields : ∀ β, EliminatesFields sig W β H H' Ns Ns' P ρ ϱ ϱ' (List.ofFn ks') as
    (List.replicate a a')

/-- The branch of a recursor whose term is erased, at the value of a skeleton that is enough for
its recursions or that is a constructor. -/
theorem Block.Erases.branch {sig : Signature} {W : Prop} {H : Skeletal.Heap} {H' : Heap} {n : Nat}
    {Ns : Skeletal.TargetBranches n} {Ns' : TargetBranches n} {ρ ϱ ϱ' : Multiplicity}
    (hρ : ρ = .zero) (hϱ : ϱ = .omega) {B : Block} {d : Nat} {D : Name}
    (hB : ∀ Z ı, B.Relates Z ı → SameRecursion sig Z ı ϱ')
    (hN : B.Erases Ns Ns') (hD : D ∈ B.names) {x a' : Nat} (h : (B.skeleton (d + 1) D).At H x)
    (h' : H'[a']? = some .erased) (hW : W → B.Enough Ns' (d + 1) D) {i a b : Nat}
    {πs κs : Fin a → Multiplicity} {πs' : Fin b → Multiplicity}
    {ks : Fin b → Skeletal.RecursiveResult} {ks' : Fin b → RecursiveResult}
    {N : Skeletal.Target (n + (a + b))} {N' : Target (n + (a + b))} (hi : B.onlyCase D = some i)
    (hg : Ns.get i = some ⟨a, b, πs, κs, πs', ks, N⟩)
    (hg' : Ns'.get i = some ⟨a, b, πs, κs, πs', ks', N'⟩) :
    ∃ as, ErasedBranch sig W H H' Ns Ns' ρ ϱ ϱ' x a' i a b κs ks ks' N' B.Relates as := by
  subst hρ
  subst hϱ
  obtain ⟨rfl, hκ, hk, hf, ho⟩ := hN D i hD hi _ _ _ _ _ _ _ _ _ hg hg'
  simp only [Block.skeleton, hi] at h
  obtain ⟨as, hx, has⟩ := h
  rw [List.length_map] at hx
  have hl := has.length
  rw [List.length_map] at hl
  refine ⟨as, hx, hl, hκ, hk, fun j l hj => ?_, ho, fun β => ⟨.inr ⟨rfl, rfl, fun Z ı hZ =>
    ⟨B, hB, hZ, hN⟩⟩, hl.trans List.length_replicate.symm, fun hρ => absurd rfl hρ,
    fun l ı hl a₀ a₀' ha ha' => ?_⟩⟩
  · have h := hk j
    rw [hj] at h
    obtain ⟨ı, hj'⟩ : ∃ ı, ks' j = .field l ı := by
      cases hw : ks' j with
      | field l' ı =>
        rw [hw] at h
        cases h
        exact ⟨ı, rfl⟩
      | erased | nested _ _ =>
        rw [hw] at h
        exact nomatch h
    obtain ⟨D', -, hl, -⟩ := hf j l ı hj'
    exact (List.getElem?_eq_some_iff.1 hl).1
  · obtain ⟨j, hj⟩ := List.mem_ofFn.1 hl
    obtain ⟨D', hD', hl', rfl⟩ := hf j l ı hj
    have hZ := has.getElem? (l := l) (Z := B.skeleton d D') (by
      rw [List.getElem?_map, hl']
      rfl) ha
    cases (List.mem_replicate.1 (List.mem_of_getElem? ha')).2
    exact .erased rfl rfl rfl hB hN hD' hZ h' fun w =>
      hW w D' ⟨i, _, _, _, _, _, _, _, j, l, hi, hg', hj, hl'⟩

/-! ## Branches

The runs evaluate the branches in heaps with the cells of the fields and of the recursive
results. -/

/-- The two runs allocate the cells of the variables of a branch: related cells for the variables
that occur in it. -/
theorem RelatedHeaps.bindBranch {sig : Signature} {E : ErasedRecursors} {β : Nat → Nat → Prop}
    {H : Skeletal.Heap} {H' : Heap} (h : RelatedHeaps sig E β H H') {n a b : Nat}
    {X : Set (Fin n)} {C C' : List Nat} (hC : RelatedEnvs β X C C') {N' : Target (n + (a + b))}
    (hX : ∀ x : Fin n, N'.Occurs (x.addNat (a + b)) → x ∈ X) {πs : Fin a → Multiplicity}
    {πs' : Fin b → Multiplicity} {as as' rs rs' : List Nat} (ha : as.length = a)
    (ha' : as'.length = a) (hb : rs.length = b) (hr : List.Pointwise β rs rs')
    (has : List.Pointwise β as as' ∨ ((∀ l, πs l = .zero) ∧
      ∀ x : Fin (n + (a + b)), b ≤ (x : Nat) → (x : Nat) < a + b → ¬ N'.Occurs x))
    (ϖ : Multiplicity) :
    ∃ β₁, Grows sig E β H H' β₁
        (H.bind ((List.ofFn πs ++ List.ofFn πs').map (ϖ * ·)) (as ++ rs))
        (H'.bind ((List.ofFn πs ++ List.ofFn πs').map (ϖ * ·)) (as' ++ rs')) ∧
      RelatedEnvs β₁ { x | N'.Occurs x }
        ((List.range' H.length (as ++ rs).length).reverse ++ C)
        ((List.range' H'.length (as' ++ rs').length).reverse ++ C') := by
  have hl : (as ++ rs).length = a + b := by rw [List.length_append, ha, hb]
  have hl' : (as' ++ rs').length = a + b := by rw [List.length_append, ha', ← hr.length, hb]
  rw [hl, hl']
  rcases has with has | ⟨hπ, ho⟩
  · obtain ⟨β₁, hg, hβ⟩ := h.bind (has.append hr) ((List.ofFn πs ++ List.ofFn πs').map (ϖ * ·))
    refine ⟨β₁, hg, (hC.mono hg.le fun _ h => h).extend hX fun y _ hy => hβ _ ?_ ?_⟩
    · simp only [List.length_map, List.length_append, List.length_ofFn]
      exact Nat.sub_one_sub_lt_of_lt hy
    · rw [hl]
      exact Nat.sub_one_sub_lt_of_lt hy
  · obtain ⟨β₁, hg, hβ⟩ := h.bindUnused (πs := (List.ofFn πs).map (ϖ * ·))
      (πs' := (List.ofFn πs').map (ϖ * ·)) (fun π h => by
        obtain ⟨π₀, h₀, rfl⟩ := List.mem_map.1 h
        obtain ⟨l, rfl⟩ := List.mem_ofFn.1 h₀
        rw [hπ l]
        exact Multiplicity.modality.semiring.mul_zero ϖ) (as := as) (as' := as')
      (by rw [ha, List.length_map, List.length_ofFn])
      (by rw [ha', List.length_map, List.length_ofFn]) hr
    rw [← List.map_append] at hg
    refine ⟨β₁, hg, (hC.mono hg.le fun _ h => h).extend hX fun y hy hyl => ?_⟩
    have hyb : (y : Nat) < b := Nat.lt_of_not_le fun h => ho y h hyl hy
    have h := hβ (b - 1 - y)
      (by
        rw [List.length_map, List.length_ofFn]
        exact Nat.sub_one_sub_lt_of_lt hyb)
      (by
        rw [hb]
        exact Nat.sub_one_sub_lt_of_lt hyb)
    have he : a + (b - 1 - (y : Nat)) = a + b - 1 - y := by
      clear hβ h
      omega
    rwa [List.length_map, List.length_ofFn, he] at h

/-- The two runs allocate the cell of a nested field, which the corecursor of its result reads only
when the recursor keeps its term. -/
theorem EliminatesFields.nested {sig : Signature} {W : Prop} {E : ErasedRecursors}
    {β : Nat → Nat → Prop} {H : Skeletal.Heap} {H' : Heap} {n : Nat}
    {Ns : Skeletal.TargetBranches n} {Ns' : TargetBranches n}
    {P : Skeletal.Skeleton → Option Nat → Prop} {ρ ϱ ϱ' : Multiplicity}
    {ks' : List RecursiveResult} {as as' : List Nat}
    (h : EliminatesFields sig W β H H' Ns Ns' P ρ ϱ ϱ' ks' as as')
    (hH : RelatedHeaps sig E β H H') {C C' : List Nat}
    (hC : RelatedEnvs β { x | Ns'.Occurs x } C C') {l a a' : Nat} (ha : as[l]? = some a)
    (ha' : as'[l]? = some a') (ϖ π : Multiplicity) (Ξ' : Shape) :
    ∃ β₁, Grows sig E β H H' β₁ (H ++ [.cell (ϖ * (π * ρ)) a]) (H' ++ [.cell (ϖ * (π * ρ)) a']) ∧
      RelatedEnvs β₁ { x | (Target.nested ρ ϱ' Ξ' Ns').Occurs x } (H.length :: C)
        (H'.length :: C') := by
  by_cases hρ : ρ = .zero
  · have hπ : ϖ * (π * ρ) = .zero := by
      rw [hρ, Multiplicity.modality.semiring.mul_zero, Multiplicity.modality.semiring.mul_zero]
    have h₁ := hH.left (L := [.cell (ϖ * (π * ρ)) a]) fun v hv => by
      cases List.mem_singleton.1 hv
      exact hπ
    have h₂ := h₁.trans (h₁.heaps.right (L := [.cell (ϖ * (π * ρ)) a']) fun v hv => by
      cases List.mem_singleton.1 hv
      exact hπ)
    refine ⟨β, h₂, congrArg (· + 1) hC.length, fun x hx => ?_⟩
    rcases Target.occurs_nested hx with ⟨y, hy, ho⟩ | ⟨hρ', _⟩
    · rw [hy]
      exact hC.cells y ho
    · exact absurd hρ hρ'
  · obtain ⟨b, hb, hab⟩ := (h.related hρ).getElem? ha
    cases hb.symm.trans ha'
    obtain ⟨β₁, hg, hβ⟩ := hH.push (.cell (π := ϖ * (π * ρ)) hab) rfl
    refine ⟨β₁, hg, congrArg (· + 1) hC.length, fun x hx => ?_⟩
    rcases Target.occurs_nested hx with ⟨y, hy, ho⟩ | ⟨_, hx⟩
    · rw [hy]
      exact (hC.cells.mono hg.le fun _ h => h) y ho
    · rw [hx]
      exact ⟨_, _, rfl, rfl, hβ⟩

end Sic.Core
