module

public import Sic.Core.SameRun.Correspondence
public import Sic.Core.SameRun.Recursions
import Sic.Core.SameRun.Heap
import Sic.Math.Relation

/-!
# Erased Recursors

This module defines what the proof of the comparison asks of a recursor whose term is erased, with
its branches in the two languages: its skeleton is that of a type of a block, built along the only
cases of the types of this block, and the branch of each only case recurses on the fields on which
the constructor recurses, and uses none of its fields.
It also proves that the term of a skeleton evaluates without reading a cell, and allocates only
values without use at run time.

The depth of a skeleton is the number of the types of the block.
It is enough for a recursor that runs on `↯`: along a path of its recursions, a type that comes back
below itself would give this recursor an infinite run.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading Sic.Math

/-! ## Skeletons at Run Time -/

mutual

/-- The value at the address `a` of the heap `H` is that of the term of the skeleton. -/
def Skeletal.Skeleton.At (H : Skeletal.Heap) : Skeletal.Skeleton → Nat → Prop
  | .empty, a => H[a]? = some .erased
  | .ctor i Zs, a => ∃ as, H[a]? = some (.ctor i (List.replicate Zs.length .zero)
      (List.replicate Zs.length .omega) as) ∧ Skeletal.Skeleton.AllAt H Zs as

/-- The values at the addresses `as` of the heap `H` are those of the terms of the skeletons. -/
def Skeletal.Skeleton.AllAt (H : Skeletal.Heap) : List Skeletal.Skeleton → List Nat → Prop
  | [], as => as = []
  | Z :: Zs, as => ∃ a as', as = a :: as' ∧ Z.At H a ∧ Skeletal.Skeleton.AllAt H Zs as'

end

mutual

theorem Skeletal.Skeleton.At.mono {H H' : Skeletal.Heap} (hH : H <+: H') :
    {Z : Skeletal.Skeleton} → {a : Nat} → Z.At H a → Z.At H' a
  | .empty, _, h => List.getElem?_of_prefix hH h
  | .ctor _ _, _, ⟨as, h, hs⟩ =>
    ⟨as, List.getElem?_of_prefix hH h, Skeletal.Skeleton.AllAt.mono hH hs⟩

theorem Skeletal.Skeleton.AllAt.mono {H H' : Skeletal.Heap} (hH : H <+: H') :
    {Zs : List Skeletal.Skeleton} → {as : List Nat} → Skeletal.Skeleton.AllAt H Zs as →
      Skeletal.Skeleton.AllAt H' Zs as
  | [], _, h => h
  | _ :: _, _, ⟨a, as, he, h, hs⟩ =>
    ⟨a, as, he, Skeletal.Skeleton.At.mono hH h, Skeletal.Skeleton.AllAt.mono hH hs⟩

end

theorem Skeletal.Skeleton.AllAt.length {H : Skeletal.Heap} : {Zs : List Skeletal.Skeleton} →
    {as : List Nat} → Skeletal.Skeleton.AllAt H Zs as → as.length = Zs.length
  | [], _, h => by
    cases h
    rfl
  | _ :: _, _, ⟨_, _, he, _, hs⟩ => by
    subst he
    exact congrArg (· + 1) (Skeletal.Skeleton.AllAt.length hs)

theorem Skeletal.Skeleton.AllAt.getElem? {H : Skeletal.Heap} : {Zs : List Skeletal.Skeleton} →
    {as : List Nat} → Skeletal.Skeleton.AllAt H Zs as → {l a : Nat} → {Z : Skeletal.Skeleton} →
      Zs[l]? = some Z → as[l]? = some a → Z.At H a
  | [], _, _, _, _, _, h, _ => nomatch h
  | _ :: _, _, ⟨_, _, he, h, _⟩, 0, _, _, hZ, ha => by
    subst he
    cases hZ
    cases ha
    exact h
  | _ :: _, _, ⟨_, _, he, _, hs⟩, _ + 1, _, _, hZ, ha => by
    subst he
    exact Skeletal.Skeleton.AllAt.getElem? hs hZ ha

theorem Skeletal.Skeleton.multiplicities_targets {n : Nat} : (Zs : List Skeletal.Skeleton) →
    (Skeletal.Skeleton.targets Zs : Skeletal.Targets n).multiplicities =
      List.replicate Zs.length .zero
  | [] => rfl
  | _ :: Zs => congrArg (_ :: ·) (Skeletal.Skeleton.multiplicities_targets Zs)

theorem Skeletal.Skeleton.requirements_targets {n : Nat} : (Zs : List Skeletal.Skeleton) →
    (Skeletal.Skeleton.targets Zs : Skeletal.Targets n).requirements =
      List.replicate Zs.length .omega
  | [] => rfl
  | _ :: Zs => congrArg (_ :: ·) (Skeletal.Skeleton.requirements_targets Zs)

theorem Skeletal.Value.unused_append {L L' : Skeletal.Heap} (h : ∀ v ∈ L, v.Unused)
    (h' : ∀ v ∈ L', v.Unused) : ∀ v ∈ L ++ L', v.Unused := fun v hv =>
  (List.mem_append.1 hv).elim (h v) (h' v)

mutual

/-- A run of the term of a skeleton reads no cell, allocates only values without use at run time,
and gives the value of this term. -/
theorem Skeletal.Skeleton.at_of_eval {P : Skeletal.Program} {ϖ : Multiplicity} {n : Nat}
    {H H₁ : Skeletal.Heap} {C : List Nat} {a : Nat} {R : List Nat} : (Z : Skeletal.Skeleton) →
    Skeletal.Eval P ϖ H C (Z.target : Skeletal.Target n) a H₁ R →
      R = [] ∧ (∃ L, H₁ = H ++ L ∧ ∀ v ∈ L, v.Unused) ∧ Z.At H₁ a
  | .empty, h => by
    cases h
    refine ⟨rfl, ⟨_, rfl, fun v hv => ?_⟩, List.getElem?_concat_length⟩
    cases List.mem_singleton.1 hv
    exact trivial
  | .ctor i Zs, h => by
    rw [Skeletal.Skeleton.target] at h
    cases h with
    | ctor hs =>
      obtain ⟨rfl, ⟨L, rfl, hL⟩, ha⟩ := Skeletal.Skeleton.allAt_of_evalAll Zs hs
      refine ⟨rfl, ⟨_, List.append_assoc _ _ _, Skeletal.Value.unused_append hL fun v hv => ?_⟩,
        _, ?_, ha.mono (List.prefix_append _ _)⟩
      · cases List.mem_singleton.1 hv
        rw [Skeletal.Skeleton.multiplicities_targets]
        exact fun π hπ => (List.mem_replicate.1 hπ).2
      · rw [List.getElem?_concat_length, Skeletal.Skeleton.multiplicities_targets,
          Skeletal.Skeleton.requirements_targets]

/-- A run of the terms of skeletons reads no cell, allocates only values without use at run time,
and gives the values of these terms. -/
theorem Skeletal.Skeleton.allAt_of_evalAll {P : Skeletal.Program} {ϖ : Multiplicity} {n : Nat}
    {H H₁ : Skeletal.Heap} {C : List Nat} {as : List Nat} {R : List Nat} :
    (Zs : List Skeletal.Skeleton) →
    Skeletal.EvalAll P ϖ H C (Skeletal.Skeleton.targets Zs : Skeletal.Targets n) as H₁ R →
      R = [] ∧ (∃ L, H₁ = H ++ L ∧ ∀ v ∈ L, v.Unused) ∧ Skeletal.Skeleton.AllAt H₁ Zs as
  | [], h => by
    cases h
    exact ⟨rfl, ⟨[], (List.append_nil _).symm, fun _ h => nomatch h⟩, rfl⟩
  | Z :: Zs, h => by
    rw [Skeletal.Skeleton.targets] at h
    cases h with
    | cons h hs =>
      obtain ⟨rfl, ⟨L, rfl, hL⟩, ha⟩ := Skeletal.Skeleton.at_of_eval Z h
      obtain ⟨rfl, ⟨L', rfl, hL'⟩, has⟩ := Skeletal.Skeleton.allAt_of_evalAll Zs hs
      exact ⟨rfl, ⟨_, List.append_assoc _ _ _, Skeletal.Value.unused_append hL hL'⟩, _, _, rfl,
        ha.mono (List.prefix_append _ _), has⟩

end

mutual

/-- The term of a skeleton evaluates in every heap and every environment. -/
theorem Skeletal.Skeleton.exists_eval (P : Skeletal.Program) (ϖ : Multiplicity) {n : Nat}
    (H : Skeletal.Heap) (C : List Nat) : (Z : Skeletal.Skeleton) →
      ∃ a H₁, Skeletal.Eval P ϖ H C (Z.target : Skeletal.Target n) a H₁ []
  | .empty => ⟨_, _, .erased⟩
  | .ctor i Zs => by
    obtain ⟨as, H₁, hs⟩ := Skeletal.Skeleton.exists_evalAll P ϖ (n := n) H C Zs
    rw [Skeletal.Skeleton.target]
    exact ⟨_, _, .ctor hs⟩

/-- The terms of skeletons evaluate in every heap and every environment. -/
theorem Skeletal.Skeleton.exists_evalAll (P : Skeletal.Program) (ϖ : Multiplicity) {n : Nat}
    (H : Skeletal.Heap) (C : List Nat) : (Zs : List Skeletal.Skeleton) →
      ∃ as H₁, Skeletal.EvalAll P ϖ H C (Skeletal.Skeleton.targets Zs : Skeletal.Targets n) as H₁ []
  | [] => ⟨_, _, .nil⟩
  | Z :: Zs => by
    obtain ⟨a, H₁, h⟩ := Skeletal.Skeleton.exists_eval P (ϖ * .zero) (n := n) H C Z
    obtain ⟨as, H₂, hs⟩ := Skeletal.Skeleton.exists_evalAll P ϖ (n := n) H₁ C Zs
    rw [Skeletal.Skeleton.targets]
    exact ⟨_, _, .cons h hs⟩

end

/-! ## Blocks -/

/-- A renaming under new variables keeps the index of each of these variables. -/
theorem TargetRen.val_of_lift_eq_some {n m k : Nat} {α : TargetRen n m} {y : Fin (m + k)}
    {x : Fin (n + k)} (h : α.lift k y = some x) (hx : (x : Nat) < k) : (y : Nat) = x := by
  unfold TargetRen.lift at h
  split at h
  · exact congrArg Fin.val (Option.some.inj h)
  · obtain ⟨z, -, hz⟩ := Option.map_eq_some_iff.1 h
    exact absurd (hz ▸ hx) (Nat.not_lt_of_le (Nat.le_add_left _ _))

/-- What a block of data types gives its skeletons and its erased recursors. -/
structure Block where
  /-- The names of its types. -/
  names : List Name
  /-- The only case of a type. -/
  onlyCase : Name → Option Nat
  /-- The type on which each field of the constructor of a case recurses, if any. -/
  fields : Nat → List (Option Name)

/-- The skeleton of a type of the block, within a depth. -/
def Block.skeleton (B : Block) : Nat → Name → Skeletal.Skeleton
  | 0, _ => .empty
  | d + 1, D =>
    match B.onlyCase D with
    | some i => .ctor i ((B.fields i).map fun
        | some D' => B.skeleton d D'
        | none => .empty)
    | none => .empty

/-- The skeleton and the only case are those of a type of the block. -/
def Block.Relates (B : Block) (Z : Skeletal.Skeleton) (ı : Option Nat) : Prop :=
  ∃ D, D ∈ B.names ∧ Z = B.skeleton B.names.length D ∧ ı = B.onlyCase D

/-- The branches `Ns` and `Ns'` at the only cases of the types of the block are those of a recursor
of this block whose term is erased. -/
def Block.Erases (B : Block) {n : Nat} (Ns : Skeletal.TargetBranches n) (Ns' : TargetBranches n) :
    Prop :=
  ∀ D i, D ∈ B.names → B.onlyCase D = some i →
    ∀ (a b : Nat) (πs κs : Fin a → Multiplicity) (πs' : Fin b → Multiplicity)
      (ks : Fin b → Skeletal.RecursiveResult) (N : Skeletal.Target (n + (a + b)))
      (ks' : Fin b → RecursiveResult) (N' : Target (n + (a + b))),
      Ns.get i = some ⟨a, b, πs, κs, πs', ks, N⟩ → Ns'.get i = some ⟨a, b, πs, κs, πs', ks', N'⟩ →
        (B.fields i).length = a ∧ (∀ l, κs l ≤ .zero) ∧
        (∀ j, RecursiveResult.Corresponds B.Relates (ks j) (ks' j)) ∧
        (∀ j l ı, ks' j = .field l ı →
          ∃ D', D' ∈ B.names ∧ (B.fields i)[l]? = some (some D') ∧ ı = B.onlyCase D') ∧
        ∀ x : Fin (n + (a + b)), b ≤ (x : Nat) → (x : Nat) < a + b → ¬ N'.Occurs x

/-- What the proof asks of a recursor whose term is erased: its skeleton and its only case are those
of a type of a block of the signature, whose recursor has these branches, and whose types all have
its requirement. -/
def Erasable (sig : Signature) : ErasedRecursors := fun _ Ns Ns' Z ı ϱ =>
  ∃ B : Block, (∀ Z ı, B.Relates Z ı → SameRecursion sig Z ı ϱ) ∧ B.Relates Z ı ∧ B.Erases Ns Ns'

theorem Erasable.sameRecursion (sig : Signature) :
    (Erasable sig).Implies fun _ _ _ Z ı ϱ => SameRecursion sig Z ı ϱ :=
  fun _ _ _ _ _ _ ⟨_, h, hZ, _⟩ => h _ _ hZ

theorem Block.Erases.rename {B : Block} {n m : Nat} (α : TargetRen n m)
    {Ns : Skeletal.TargetBranches m} {Ns' : TargetBranches m} (h : B.Erases Ns Ns') :
    B.Erases (Ns.rename α) (Ns'.rename α) := by
  intro D i hD hi a b πs κs πs' ks N ks' N' hN hN'
  rw [Skeletal.TargetBranches.get_rename] at hN
  rw [TargetBranches.get_rename] at hN'
  cases hg : Ns.get i with
  | none =>
    rw [hg] at hN
    exact nomatch hN
  | some x =>
    cases hg' : Ns'.get i with
    | none =>
      rw [hg'] at hN'
      exact nomatch hN'
    | some x' =>
      obtain ⟨a₀, b₀, πs₀, κs₀, πs₀', ks₀, N₀⟩ := x
      obtain ⟨a₁, b₁, πs₁, κs₁, πs₁', ks₁, N₁⟩ := x'
      rw [hg] at hN
      rw [hg'] at hN'
      cases hN
      cases hN'
      obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h D i hD hi _ _ _ _ _ _ _ _ _ hg hg'
      refine ⟨h₁, h₂, h₃, h₄, fun x hx hx' ho => ?_⟩
      obtain ⟨y, hy, ho⟩ := Target.occurs_rename _ ho
      have hxy : (y : Nat) = x := TargetRen.val_of_lift_eq_some hy hx'
      exact h₅ y (hxy ▸ hx) (hxy ▸ hx') ho

theorem Erasable.renames (sig : Signature) : (Erasable sig).Renames :=
  fun _ _ α _ _ _ _ _ ⟨B, h, hZ, hN⟩ => ⟨B, h, hZ, hN.rename α⟩

/-! ## Depth -/

/-- A recursor of the branches `Ns`, on a type of the block, recurses on another one: the branch of
the only case of the type `D` keeps the result of a field of the type `D'`. -/
def Block.Recurses (B : Block) {n : Nat} (Ns : TargetBranches n) (D' D : Name) : Prop :=
  ∃ i a b πs κs πs' ks N j l, B.onlyCase D = some i ∧
    Ns.get i = some ⟨a, b, πs, κs, πs', ks, N⟩ ∧ ks j = .field l (B.onlyCase D') ∧
    (B.fields i)[l]? = some (some D')

/-- The depth is enough for the recursions of a recursor of the branches `Ns` on the type `D`. -/
def Block.Enough (B : Block) {n : Nat} (Ns : TargetBranches n) : Nat → Name → Prop
  | 0, _ => False
  | d + 1, D => ∀ D', B.Recurses Ns D' D → B.Enough Ns d D'

/-- The recursions of a recursor that unfolds its branches along finite paths have no infinite
chain. -/
theorem Block.acc_of_unfolds {B : Block} {n : Nat} {Ns : TargetBranches n} {ı : Option Nat}
    (h : Ns.Unfolds ı) : ∀ D, B.onlyCase D = ı → Acc (B.Recurses Ns) D := by
  induction h with
  | intro hN _ ih =>
    intro D hD
    refine .intro _ fun D' ⟨i, a, b, πs, κs, πs', ks, N, j, l, hi, hN', hk, _⟩ => ?_
    cases hD.symm.trans hi
    cases hN.symm.trans hN'
    exact ih j l _ hk D' rfl

/-- The depth that the types of the block other than the types `As` above `D` count is enough for
the recursions on `D`. -/
theorem Block.enough_of_acc {B : Block} {n : Nat} {Ns : TargetBranches n}
    (hB : ∀ D' D, B.Recurses Ns D' D → D ∈ B.names → D' ∈ B.names) {D : Name}
    (h : Acc (B.Recurses Ns) D) :
    ∀ (As : List Name) (d : Nat), D ∈ B.names → As.Nodup → (∀ A ∈ As, A ∈ B.names) →
      (∀ A ∈ As, Relation.TransGen (B.Recurses Ns) D A) → B.names.length = As.length + d →
        B.Enough Ns d D := by
  induction h with
  | intro D hacc ih =>
    intro As d hD hn hA hT hd
    have hDA : D ∉ As := fun h => Acc.not_transGen_self (.intro D hacc) (hT D h)
    have hn' : (D :: As).Nodup := List.nodup_cons.2 ⟨hDA, hn⟩
    have hs : ∀ A ∈ D :: As, A ∈ B.names := fun A h =>
      (List.mem_cons.1 h).elim (fun h => h ▸ hD) (hA A)
    have hl := List.length_le_of_nodup_subset hn' hs
    cases d with
    | zero => exact absurd hl (by rw [hd, List.length_cons]; exact Nat.not_succ_le_self _)
    | succ d =>
      intro D' hD'
      refine ih D' hD' (D :: As) d (hB _ _ hD' hD) hn' hs (fun A h => ?_) (by
        rw [hd, List.length_cons, Nat.add_right_comm]
        rfl)
      rcases List.mem_cons.1 h with rfl | h
      · exact .single hD'
      · exact .trans (.single hD') (hT A h)

/-- The depth of the skeletons of the block is enough for a recursor on `↯` that unfolds its
branches along finite paths. -/
theorem Block.enough_of_unfolds {B : Block} {n : Nat} {Ns : TargetBranches n} {D : Name}
    (hD : D ∈ B.names) (hB : ∀ D' D, B.Recurses Ns D' D → D ∈ B.names → D' ∈ B.names)
    (h : Ns.Unfolds (B.onlyCase D)) : B.Enough Ns B.names.length D :=
  Block.enough_of_acc hB (Block.acc_of_unfolds h D rfl) [] _ hD .nil (fun _ h => nomatch h)
    (fun _ h => nomatch h) (Nat.zero_add _).symm

end Sic.Core
