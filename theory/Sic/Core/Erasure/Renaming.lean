module

public import Sic.Core.Erasure

/-!
# Renaming of the Target Language

This module states the laws of the renamings of the variables of the terms of the target language
of annex 19 of RFC 36, which `Sic.Core.Erasure` defines and which the representation of its
variables by de Bruijn indices needs: the RFC names its variables, so that a term placed under new
binders keeps its variables, while here their indices are shifted.
A renaming `α : TargetRen n m` gives each of the `m` variables of a term a variable of the `n`
variables of the renamed term, or drops it, and a binder of `k` new variables lifts it, `α.lift k`,
the new variables keeping their indices, below those of the scope.

ADE rename the terms of their target language by [`wk`][ADE], in `Graded/Erasure/Target.agda`, along
the weakenings [`Wk`][ADE], a data type of the identity, of a new variable and of a lift by one
variable, while a renaming here is any function on the indices, lifted by several variables at once,
the number of the new variables of a branch.
-/

@[expose] public section

namespace Sic.Core

/-! ## Lifts

A lifted renaming keeps the new variables and renames the others as the renaming does, above
them. -/

theorem TargetRen.lift_of_lt {n m : Nat} (α : TargetRen n m) (k : Nat) (i : Fin (m + k))
    (h : (i : Nat) < k) : α.lift k i = some ⟨i, by omega⟩ := by
  simp only [TargetRen.lift, h, ↓reduceDIte]

theorem TargetRen.lift_of_ge {n m : Nat} (α : TargetRen n m) (k : Nat) (i : Fin (m + k))
    (h : ¬ (i : Nat) < k) :
    α.lift k i = (α ⟨i - k, by omega⟩).map fun y => ⟨y + k, by have := y.isLt; omega⟩ := by
  simp only [TargetRen.lift, h, ↓reduceDIte]

/-- A renaming that keeps, from the environment `E` to `E'`, the cell of each variable that `u`
holds, lifted under `k` new variables whose cells `L` both environments put first, keeps the cell of
each new variable and of each variable that `u'` holds, when `u'` holds, above the new variables,
only variables that `u` holds. -/
theorem TargetRen.getElem?_lift {n m : Nat} {α : TargetRen n m} {E E' : List Nat}
    {u : Fin m → Prop}
    (hα : ∀ x, u x → ∃ y : Fin n, α x = some y ∧ E'[(y : Nat)]? = E[(x : Nat)]?)
    (L : List Nat) {k : Nat} (hL : L.length = k) {u' : Fin (m + k) → Prop}
    (hu : ∀ x : Fin m, u' (x.addNat k) → u x) (x : Fin (m + k)) (hx : u' x) :
    ∃ y : Fin (n + k), α.lift k x = some y ∧ (L ++ E')[(y : Nat)]? = (L ++ E)[(x : Nat)]? := by
  rcases Nat.lt_or_ge (x : Nat) k with h | h
  · refine ⟨⟨x, by omega⟩, TargetRen.lift_of_lt α k x h, ?_⟩
    dsimp only
    rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
  · have e : x = (⟨x - k, by omega⟩ : Fin m).addNat k :=
      Fin.ext (by simp only [Fin.val_addNat]; omega)
    obtain ⟨y', hy', he⟩ := hα _ (hu _ (e ▸ hx))
    refine ⟨⟨y' + k, by have := y'.isLt; omega⟩, ?_, ?_⟩
    · rw [TargetRen.lift_of_ge α k x (Nat.not_lt.2 h), hy']
      rfl
    · dsimp only
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hL,
        Nat.add_sub_cancel]
      exact he

/-- The variables of the `v` parameters that vary, dropped by `TargetRen.drop`, before a renaming
`β` that keeps, from the environment `E` to `E'`, the cell of each variable that `u` holds: the
composite keeps, from `L ++ E`, where `L` holds the cells of the dropped variables, the cell of each
variable that `u'` holds, when `u'` holds no dropped variable and, above them, only variables that
`u` holds. -/
theorem TargetRen.getElem?_drop_bind {n : Nat} {Γ : Scope} {v : Nat} {β : TargetRen n Γ.length}
    {E E' : List Nat} {u : Fin Γ.length → Prop}
    (hβ : ∀ x, u x → ∃ y : Fin n, β x = some y ∧ E'[(y : Nat)]? = E[(x : Nat)]?)
    (L : List Nat) (hL : L.length = v) {u' : Fin (Γ.extend v).length → Prop}
    (hlt : ∀ x : Fin (Γ.extend v).length, u' x → v ≤ (x : Nat))
    (hu : ∀ x : Fin Γ.length, u' ((x.addNat v).cast (Scope.length_extend Γ v).symm) → u x)
    (x : Fin (Γ.extend v).length) (hx : u' x) :
    ∃ y : Fin n, (TargetRen.drop Γ v x).bind β = some y ∧
      E'[(y : Nat)]? = (L ++ E)[(x : Nat)]? := by
  have h := hlt x hx
  have hlen := Scope.length_extend Γ v
  have e : x = ((⟨x - v, by have := x.isLt; omega⟩ : Fin Γ.length).addNat v).cast hlen.symm :=
    Fin.ext (by simp only [Fin.val_cast, Fin.val_addNat]; omega)
  obtain ⟨y, hy, he⟩ := hβ _ (hu _ (e ▸ hx))
  refine ⟨y, ?_, ?_⟩
  · simp only [TargetRen.drop, Nat.not_lt.2 h, ↓reduceDIte, Option.bind_some]
    exact hy
  · rw [he, List.getElem?_append_right (by omega), hL]

/-! ## Validation

The renamings act on the terms as the identity and the composition of the functions on the indices
do. -/

theorem TargetRen.lift_id {n : Nat} (k : Nat) : TargetRen.lift (n := n) (m := n) some k = some := by
  funext i
  simp only [TargetRen.lift]
  split
  · rfl
  · simp only [Option.map_some, Option.some.injEq]
    apply Fin.ext
    simp only
    omega

theorem TargetRen.lift_comp {n m l : Nat} (α : TargetRen n m) (β : TargetRen m l) (k : Nat) :
    (fun i => (β.lift k i).bind (α.lift k)) = TargetRen.lift (fun i => (β i).bind α) k := by
  funext i
  by_cases h : (i : Nat) < k
  · simp only [TargetRen.lift_of_lt _ k i h, Option.bind_some]
    exact TargetRen.lift_of_lt α k ⟨i, by omega⟩ h
  · rw [TargetRen.lift_of_ge _ k i h, TargetRen.lift_of_ge _ k i h]
    cases hb : β ⟨i - k, by omega⟩ with
    | none => rfl
    | some y =>
      simp only [Option.map_some, Option.bind_some]
      rw [TargetRen.lift_of_ge _ k _ (by simp only; omega)]
      simp only [Nat.add_sub_cancel]

mutual

/-- ADE: [`wk-id`][ADE], in `Graded/Erasure/Target/Properties/Weakening.agda`. -/
theorem Target.rename_id {n : Nat} : (M : Target n) → M.rename some = M
  | .var _ | .const .. | .erased => rfl
  | .ctor _ Ms => by rw [Target.rename, Targets.rename_id Ms]
  | .recursor _ _ M Ns => by rw [Target.rename, Target.rename_id M, TargetBranches.rename_id Ns]
  | .obs M _ _ _ Ms => by rw [Target.rename, Target.rename_id M, Targets.rename_id Ms]
  | .corec Ms Ps => by rw [Target.rename, Targets.rename_id Ms, TargetCorecBranches.rename_id Ps]

theorem Targets.rename_id {n : Nat} : (Ms : Targets n) → Ms.rename some = Ms
  | .nil => rfl
  | .cons _ _ M Ms => by rw [Targets.rename, Target.rename_id M, Targets.rename_id Ms]

theorem TargetBranches.rename_id {n : Nat} : (Ns : TargetBranches n) → Ns.rename some = Ns
  | .nil => rfl
  | .cons _ _ _ _ _ _ N Ns => by
    rw [TargetBranches.rename, TargetRen.lift_id, Target.rename_id N, TargetBranches.rename_id Ns]

theorem TargetCorecBranches.rename_id {n : Nat} :
    (Ps : TargetCorecBranches n) → Ps.rename some = Ps
  | .nil => rfl
  | .cons _ _ _ _ _ _ _ _ _ P Ps => by
    rw [TargetCorecBranches.rename, TargetRen.lift_id, Target.rename_id P,
      TargetCorecBranches.rename_id Ps]

end

mutual

/-- ADE: [`wk-comp`][ADE], in `Graded/Erasure/Target/Properties/Weakening.agda`. -/
theorem Target.rename_rename {n m l : Nat} (α : TargetRen n m) (β : TargetRen m l) :
    (M : Target l) → (M.rename β).rename α = M.rename fun x => (β x).bind α
  | .var x => by
    simp only [Target.rename]
    cases β x with
    | none => rfl
    | some y => rfl
  | .const .. | .erased => rfl
  | .ctor _ Ms => by rw [Target.rename, Target.rename, Target.rename, Targets.rename_rename α β Ms]
  | .recursor _ _ M Ns => by
    rw [Target.rename, Target.rename, Target.rename, Target.rename_rename α β M,
      TargetBranches.rename_rename α β Ns]
  | .obs M _ _ _ Ms => by
    rw [Target.rename, Target.rename, Target.rename, Target.rename_rename α β M,
      Targets.rename_rename α β Ms]
  | .corec Ms Ps => by
    rw [Target.rename, Target.rename, Target.rename, Targets.rename_rename α β Ms,
      TargetCorecBranches.rename_rename α β Ps]

theorem Targets.rename_rename {n m l : Nat} (α : TargetRen n m) (β : TargetRen m l) :
    (Ms : Targets l) → (Ms.rename β).rename α = Ms.rename fun x => (β x).bind α
  | .nil => rfl
  | .cons _ _ M Ms => by
    rw [Targets.rename, Targets.rename, Targets.rename, Target.rename_rename α β M,
      Targets.rename_rename α β Ms]

theorem TargetBranches.rename_rename {n m l : Nat} (α : TargetRen n m) (β : TargetRen m l) :
    (Ns : TargetBranches l) → (Ns.rename β).rename α = Ns.rename fun x => (β x).bind α
  | .nil => rfl
  | .cons _ _ _ _ _ _ N Ns => by
    rw [TargetBranches.rename, TargetBranches.rename, TargetBranches.rename,
      Target.rename_rename, TargetRen.lift_comp, TargetBranches.rename_rename α β Ns]

theorem TargetCorecBranches.rename_rename {n m l : Nat} (α : TargetRen n m) (β : TargetRen m l) :
    (Ps : TargetCorecBranches l) →
      (Ps.rename β).rename α = Ps.rename fun x => (β x).bind α
  | .nil => rfl
  | .cons _ _ _ _ _ _ _ _ _ P Ps => by
    rw [TargetCorecBranches.rename, TargetCorecBranches.rename, TargetCorecBranches.rename,
      Target.rename_rename, TargetRen.lift_comp, TargetCorecBranches.rename_rename α β Ps]

end

/-! ## Occurrences

A variable that occurs in a term occurs in the renamed term as the variable that the renaming gives
it. -/

theorem TargetRen.lift_addNat {n m : Nat} {α : TargetRen n m} {x : Fin m} {y : Fin n}
    (h : α x = some y) (k : Nat) : α.lift k (x.addNat k) = some (y.addNat k) := by
  rw [TargetRen.lift_of_ge α k _ (by simp only [Fin.val_addNat]; omega)]
  simp only [Fin.val_addNat, Nat.add_sub_cancel, h, Option.map_some]
  rfl

mutual

theorem Target.Occurs.rename {n m : Nat} {α : TargetRen n m} {x : Fin m} {y : Fin n}
    (hx : α x = some y) : {M : Target m} → M.Occurs x → (M.rename α).Occurs y
  | .var _, .var => by
    simp only [Target.rename, hx]
    exact .var
  | .ctor _ _, .ctor h => .ctor (Targets.Occurs.rename hx h)
  | .recursor _ _ _ _, .recursor h => .recursor (Target.Occurs.rename hx h)
  | .recursor _ _ _ _, .branch h => .branch (TargetBranches.Occurs.rename hx h)
  | .obs _ _ _ _ _, .obs h => .obs (Target.Occurs.rename hx h)
  | .obs _ _ _ _ _, .arg h => .arg (Targets.Occurs.rename hx h)
  | .corec _ _, .corec h => .corec (Targets.Occurs.rename hx h)
  | .corec _ _, .cobranch h => .cobranch (TargetCorecBranches.Occurs.rename hx h)

theorem Targets.Occurs.rename {n m : Nat} {α : TargetRen n m} {x : Fin m} {y : Fin n}
    (hx : α x = some y) : {Ms : Targets m} → Ms.Occurs x → (Ms.rename α).Occurs y
  | .cons _ _ _ _, .head h => .head (Target.Occurs.rename hx h)
  | .cons _ _ _ _, .tail h => .tail (Targets.Occurs.rename hx h)

theorem TargetBranches.Occurs.rename {n m : Nat} {α : TargetRen n m} {x : Fin m} {y : Fin n}
    (hx : α x = some y) : {Ns : TargetBranches m} → Ns.Occurs x → (Ns.rename α).Occurs y
  | .cons .., .head h => .head (Target.Occurs.rename (TargetRen.lift_addNat hx _) h)
  | .cons .., .tail h => .tail (TargetBranches.Occurs.rename hx h)

theorem TargetCorecBranches.Occurs.rename {n m : Nat} {α : TargetRen n m} {x : Fin m} {y : Fin n}
    (hx : α x = some y) : {Ps : TargetCorecBranches m} → Ps.Occurs x → (Ps.rename α).Occurs y
  | .cons .., .head h => .head (Target.Occurs.rename (TargetRen.lift_addNat hx _) h)
  | .cons .., .tail h => .tail (TargetCorecBranches.Occurs.rename hx h)

end

/-! ## Casts

A renaming commutes with a cast of the number of variables. -/

theorem Target.rename_cast {n m m' : Nat} (h : m = m') (α : TargetRen n m') (M : Target m) :
    (h ▸ M).rename α = M.rename fun x => α (Fin.cast h x) := by
  subst h
  rfl

/-! ## Multiplicities and Requirements

A renaming keeps the multiplicities and the requirements of the positions. -/

theorem Targets.multiplicities_rename {n m : Nat} (α : TargetRen n m) :
    (Ms : Targets m) → (Ms.rename α).multiplicities = Ms.multiplicities
  | .nil => rfl
  | .cons _ _ _ Ms => by
    simp only [Targets.rename, Targets.multiplicities, Targets.multiplicities_rename α Ms]

theorem Targets.requirements_rename {n m : Nat} (α : TargetRen n m) :
    (Ms : Targets m) → (Ms.rename α).requirements = Ms.requirements
  | .nil => rfl
  | .cons _ _ _ Ms => by
    simp only [Targets.rename, Targets.requirements, Targets.requirements_rename α Ms]

/-! ## Skeletons

A renaming keeps the terms of the skeletons, which have no variables. -/

mutual

theorem Skeleton.target_rename {n m : Nat} (α : TargetRen n m) :
    (K : Skeleton) → (K.target : Target m).rename α = K.target
  | .empty => rfl
  | .ctor _ ks => by
    simp only [Skeleton.target, Target.rename, Skeleton.targets_rename α ks]

theorem Skeleton.targets_rename {n m : Nat} (α : TargetRen n m) :
    (ks : List Skeleton) → (Skeleton.targets ks : Targets m).rename α = Skeleton.targets ks
  | [] => rfl
  | k :: ks => by
    simp only [Skeleton.targets, Targets.rename, Skeleton.target_rename α k,
      Skeleton.targets_rename α ks]

end

end Sic.Core
