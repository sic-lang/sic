module

public import Sic.Core.Erasure
import Sic.Core.Erasure.Renaming

/-!
# Occurrences in the Erasure of the Branches

This module proves which variables of the scope occur in the erasure of the branches of a recursor
and of a corecursor of annex 19 of RFC 36: those that occur in the erasure of the body of one of
these branches, of a destructor whose grade is not erased for a corecursor.
The erasure of a branch drops the variables of the parameters that vary and casts the number of its
variables, so that the proofs read the laws of the renamings of the target language.

ADE have no declared types, and so no parameters that vary.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading Sic.Math

/-! ## Body of a Branch

The erasure of a branch drops the variables of the parameters that vary from that of its body, and
keeps the variables of the scope. -/

theorem Target.occurs_cast {n n' : Nat} (h : n = n') (M : Target n) (y : Fin n') :
    (h ▸ M).Occurs y → M.Occurs (y.cast h.symm) := by
  subst h
  exact id

/-- A variable that occurs in the erasure of a branch, once the variables of the parameters that
vary are dropped, occurs in the erasure of its body above these variables. -/
theorem Target.occurs_drop {Γ : Scope} {v a b : Nat}
    {M : Target (((Γ.extend v).extend a).extend b).length} {x : Fin Γ.length}
    (h : ((Scope.length_extend_extend (Γ.extend v) a b ▸ M).rename
      ((TargetRen.drop Γ v).lift (a + b))).Occurs (x.addNat (a + b))) :
    M.Occurs ((x.addNat (v + a + b)).cast (Scope.length_extend_extend_extend Γ v a b).symm) := by
  obtain ⟨x', hx', ho⟩ := Target.occurs_rename _ h
  obtain ⟨x'', hx'', rfl⟩ := TargetRen.lift_eq_some_addNat hx'
  have hv := TargetRen.drop_eq_some hx''
  have ho' := Target.occurs_cast _ _ _ ho
  have he : ((x''.addNat (a + b)).cast (Scope.length_extend_extend (Γ.extend v) a b).symm :
      Fin (((Γ.extend v).extend a).extend b).length) =
      (x.addNat (v + a + b)).cast (Scope.length_extend_extend_extend Γ v a b).symm :=
    Fin.ext (by simp only [Fin.val_cast, Fin.val_addNat]; omega)
  rw [he] at ho'
  exact ho'

/-- A variable above the parameters that vary, which occurs in the erasure of the body of a branch,
occurs in the erasure of the branch, which drops these parameters. -/
theorem Target.Occurs.drop {Γ : Scope} {v a b : Nat}
    {M : Target (((Γ.extend v).extend a).extend b).length} {x : Fin Γ.length}
    {y : Fin (((Γ.extend v).extend a).extend b).length} (hy : (y : Nat) = x + (v + a + b))
    (h : M.Occurs y) :
    ((Scope.length_extend_extend (Γ.extend v) a b ▸ M).rename
      ((TargetRen.drop Γ v).lift (a + b))).Occurs (x.addNat (a + b)) := by
  rw [Target.rename_cast]
  refine Target.Occurs.rename ?_ h
  have hv : v + (x : Nat) < (Γ.extend v).length := by
    have := Scope.length_extend Γ v
    omega
  have hd : TargetRen.drop Γ v ⟨v + x, hv⟩ = some x := by
    simp only [TargetRen.drop, Nat.not_lt.2 (Nat.le_add_right v x), ↓reduceDIte,
      Nat.add_sub_cancel_left]
  rw [← TargetRen.lift_addNat hd]
  exact congrArg _ (Fin.ext (by simp only [Fin.val_cast, Fin.val_addNat]; omega))

/-! ## Branches

A variable of the scope occurs in the erasure of the branches exactly when it occurs in the erasure
of the body of one of those that the erasure keeps. -/

theorem Branches.occurs_erase {sig : Signature} {S : Set Grade} [DecidablePred (· ∈ S)] {k : Nat}
    {Γ : Scope} (hΓ : Γ.FirstOrder) {x : Fin Γ.length} (r : Grade) : (us : Branches k Γ) →
      (ws : List (List RecursiveResult)) → (fs : List (List Parameter)) →
        (us.erase sig S hΓ r ws fs).Occurs x →
          ∃ i v a b u, us.get i = some ⟨v, a, b, u⟩ ∧
            (u.erase sig S (((hΓ.extend v).extend a).extend b)).Occurs
              ((x.addNat (v + a + b)).cast (Scope.length_extend_extend_extend Γ v a b).symm)
  | .nil, _, _, h => nomatch h
  | .cons v a b _ u us, ws, fs, h => by
    cases h with
    | head h => exact ⟨0, v, a, b, u, rfl, Target.occurs_drop h⟩
    | tail h =>
      obtain ⟨i, v', a', b', u', hu, ho⟩ := Branches.occurs_erase hΓ r us ws.tail fs.tail h
      exact ⟨i + 1, v', a', b', u', hu, ho⟩

/-- A variable of the scope occurs in the erasure of the branches of a recursor when it occurs in
the erasure of the body of one, the converse of `Branches.occurs_erase`. -/
theorem Branches.erase_occurs {sig : Signature} {S : Set Grade} [DecidablePred (· ∈ S)] {k : Nat}
    {Γ : Scope} (hΓ : Γ.FirstOrder) {x : Fin Γ.length} (r : Grade) : (us : Branches k Γ) →
      (ws : List (List RecursiveResult)) → (fs : List (List Parameter)) → {i v a b : Nat} →
        {u : Term k (((Γ.extend v).extend a).extend b)} → us.get i = some ⟨v, a, b, u⟩ →
          {y : Fin (((Γ.extend v).extend a).extend b).length} → (y : Nat) = x + (v + a + b) →
            (u.erase sig S (((hΓ.extend v).extend a).extend b)).Occurs y →
              (us.erase sig S hΓ r ws fs).Occurs x
  | .nil, _, _, _, _, _, _, _, hu, _, _, _ => nomatch hu
  | .cons _ _ _ _ _ _, _, _, 0, _, _, _, _, hu, _, hy, h => by
    cases hu
    exact .head (Target.Occurs.drop hy h)
  | .cons _ _ _ _ _ us, ws, fs, _ + 1, _, _, _, _, hu, _, hy, h =>
    .tail (Branches.erase_occurs hΓ r us ws.tail fs.tail hu hy h)

theorem DestructorBranches.occurs_erase {sig : Signature} {S : Set Grade} [DecidablePred (· ∈ S)]
    {k : Nat} {Γ : Scope} (hΓ : Γ.FirstOrder) {x : Fin Γ.length} :
    (vs : DestructorBranches k Γ) → (ps : List Grade) → (ks : List Resumption) →
      (pss : List (List Parameter ×
        Σ ps : List Parameter, ResultOwnership Grade ps.length × Grade)) →
      (vs.erase sig S hΓ ps ks pss).Occurs x →
        ∃ i nv b c v p, vs.get i = some ⟨nv, b, c, v⟩ ∧ ps[i]? = some p ∧ p ∉ S ∧
          (v.erase sig S (((hΓ.extend nv).extend b).extend c)).Occurs
            ((x.addNat (nv + b + c)).cast (Scope.length_extend_extend_extend Γ nv b c).symm)
  | .nil, _, _, _, h => nomatch h
  | .cons nv b c v vs, p :: ps, ks, pss, h => by
    simp only [DestructorBranches.erase] at h
    cases h with
    | head h =>
      by_cases hp : p ∈ S
      · simp only [hp, ↓reduceIte] at h
        exact nomatch h
      · simp only [hp, ↓reduceIte] at h
        exact ⟨0, nv, b, c, v, p, rfl, rfl, hp, Target.occurs_drop h⟩
    | tail h =>
      obtain ⟨i, nv', b', c', v', p', hv, hp, hpS, ho⟩ :=
        DestructorBranches.occurs_erase hΓ vs ps ks.tail pss.tail h
      exact ⟨i + 1, nv', b', c', v', p', hv, hp, hpS, ho⟩
  | .cons _ _ _ _ vs, [], ks, pss, h => by
    simp only [DestructorBranches.erase] at h
    cases h with
    | head h => exact nomatch h
    | tail h =>
      obtain ⟨_, _, _, _, _, _, _, hp, _⟩ := DestructorBranches.occurs_erase hΓ vs [] ks.tail
          pss.tail h
      simp at hp

/-- A variable of the scope occurs in the erasure of the branches of a corecursor when it occurs in
the erasure of the body of one whose grade is not erased, the converse of
`DestructorBranches.occurs_erase`. -/
theorem DestructorBranches.erase_occurs {sig : Signature} {S : Set Grade}
    [DecidablePred (· ∈ S)] {k : Nat} {Γ : Scope} (hΓ : Γ.FirstOrder) {x : Fin Γ.length} :
    (vs : DestructorBranches k Γ) → (ps : List Grade) → (ks : List Resumption) →
      (pss : List (List Parameter ×
        Σ ps : List Parameter, ResultOwnership Grade ps.length × Grade)) →
      {i v b c : Nat} → {g : Term k (((Γ.extend v).extend b).extend c)} → {p : Grade} →
        vs.get i = some ⟨v, b, c, g⟩ → ps[i]? = some p → p ∉ S →
          {y : Fin (((Γ.extend v).extend b).extend c).length} → (y : Nat) = x + (v + b + c) →
            (g.erase sig S (((hΓ.extend v).extend b).extend c)).Occurs y →
              (vs.erase sig S hΓ ps ks pss).Occurs x
  | .nil, _, _, _, _, _, _, _, _, _, hg, _, _, _, _, _ => nomatch hg
  | .cons .., [], _, _, _, _, _, _, _, _, _, hp, _, _, _, _ => by simp at hp
  | .cons _ _ _ _ _, _ :: _, _, _, 0, _, _, _, _, _, hg, hp, hpS, _, hy, h => by
    cases hg
    cases hp
    simp only [DestructorBranches.erase, hpS, ↓reduceIte]
    exact .head (Target.Occurs.drop hy h)
  | .cons _ _ _ _ vs, _ :: ps, ks, pss, _ + 1, _, _, _, _, _, hg, hp, hpS, _, hy, h =>
    .tail (DestructorBranches.erase_occurs hΓ vs ps ks.tail pss.tail hg hp hpS hy h)

end Sic.Core
