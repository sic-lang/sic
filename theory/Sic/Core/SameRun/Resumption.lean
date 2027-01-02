module

public import Sic.Core.SameRun.Heap

/-!
# Resumptions of the Two Runs

This module proves that two runs on related heaps unpack the same states and resume related values
into related values: a resumption of one run gives one of the other.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading Sic.Math

/-- The environments of the branches of a nested result whose field is bound to a new cell. -/
theorem RelatedEnvs.rebind {β β₁ : Nat → Nat → Prop} (hβ : ∀ b b', β b b' → β₁ b b') {n : Nat}
    {X : Set (Fin n)} {c₀ c₀' c c' : Nat} {C C' : List Nat}
    (h : RelatedEnvs β X (c₀ :: C) (c₀' :: C')) (hc : β₁ c c') :
    RelatedEnvs β₁ X (c :: C) (c' :: C') := by
  refine ⟨h.length, fun x hx => ?_⟩
  obtain ⟨d, d', hd, hd', hb⟩ := h.cells x hx
  cases hx' : (x : Nat) with
  | zero => exact ⟨c, c', rfl, rfl, hc⟩
  | succ y =>
    rw [hx'] at hd hd'
    exact ⟨d, d', hd, hd', hβ _ _ hb⟩

/-! ## From the Run with the Skeletons -/

/-- The entries of a state that the first run unpacks are related to those that the second one
unpacks. -/
theorem Unpack.of_skeletal {sig : Signature} {E : ErasedRecursors} {β : Nat → Nat → Prop}
    {H : Skeletal.Heap} {H' : Heap} (hH : RelatedHeaps sig E β H H') {k x x' : Nat}
    {πs ϱs : List Multiplicity} {ss : List Nat} (h : Skeletal.Unpack H k x πs ϱs ss)
    (hx : β x x') : ∃ ss', Unpack H' k x' πs ϱs ss' ∧ List.Pointwise β ss ss' :=
  match h with
  | .zero h => by
    obtain ⟨_, hv', hv, -⟩ := hH.value hx h
    cases hv with
    | ctor hs =>
      cases hs
      exact ⟨_, .zero hv', .nil⟩
  | .pair h hs => by
    obtain ⟨_, hv', hv, -⟩ := hH.value hx h
    cases hv with
    | ctor has =>
      rcases has with _ | ⟨hy, _ | ⟨hz, _ | _⟩⟩
      obtain ⟨ss', hs', hss⟩ := Unpack.of_skeletal hH hs hz
      exact ⟨_, .pair hv' hs', .cons hy hss⟩
termination_by structural h

mutual

/-- The second run resumes a value as the first one does. -/
theorem EvalResume.of_skeletal {sig : Signature} {E : ErasedRecursors}
    {β : Nat → Nat → Prop} {H H₁ : Skeletal.Heap} {H' : Heap} {n : Nat} {C C' : List Nat}
    {Ps : Skeletal.TargetCorecBranches n} {Ps' : TargetCorecBranches n} {o : Resumption} {c : Nat}
    {ψ : ResultOwnership Multiplicity c} {w w' v : Nat}
    (h : Skeletal.EvalResume H n C Ps o ψ w v H₁) (hH : RelatedHeaps sig E β H H')
    (hP : TargetCorecBranches.Corresponds sig E Ps Ps')
    (hC : RelatedEnvs β { x | Ps'.Occurs x } C C') (hw : β w w') :
    ∃ β₁ v' H₁', Grows sig E β H H' β₁ H₁ H₁' ∧ β₁ v v' ∧
      EvalResume H' n C' Ps' o ψ w' v' H₁' :=
  match h with
  | .none => ⟨_, _, _, hH.refl, hw, .none⟩
  | .next h hs => by
    obtain ⟨_, hv', hv, -⟩ := hH.value hw h
    cases hv with
    | ctor has =>
      rcases has with _ | ⟨hl, _ | _⟩
      obtain ⟨ss', hs', hss⟩ := Unpack.of_skeletal hH hs hl
      obtain ⟨β₁, hg, hb⟩ := hH.push (.corec hP hC.cells hss) hC.length
      exact ⟨_, _, _, hg, hb, .next hv' hs'⟩
  | .erased (k := k) h => by
    obtain ⟨_, hv', hv, -⟩ := hH.value hw h
    cases hv with
    | ctor has =>
      rcases has with _ | ⟨hl, _ | _⟩
      obtain ⟨β₁, hg, hb⟩ := hH.push (.corec hP hC.cells (.replicate hl k)) hC.length
      exact ⟨_, _, _, hg, hb, .erased hv'⟩
  | .done ho h hπ hϱ => by
    obtain ⟨_, hv', hv, -⟩ := hH.value hw h
    cases hv with
    | ctor has =>
      rcases has with _ | ⟨hl, _ | _⟩
      exact ⟨_, _, _, hH.refl, hl, .done ho hv' hπ hϱ⟩
  | .codata => by
    obtain ⟨β₁, hg, hb⟩ := hH.push (.resumed hP hC.cells hw) hC.length
    exact ⟨_, _, _, hg, hb, .codata⟩
  | .data h hi hs => by
    obtain ⟨_, hv', hv, -⟩ := hH.value hw h
    cases hv with
    | ctor has =>
      obtain ⟨β₁, as', H₁', hg, has', hs'⟩ := EvalResumeFields.of_skeletal hs hH hP hC has
      obtain ⟨β₂, hg', hb⟩ := hg.heaps.push (.ctor has') rfl
      exact ⟨_, _, _, hg.trans hg', hb, .data hv' hi hs'⟩
  | .dataErased h => by
    obtain ⟨_, hv', hv, -⟩ := hH.value hw h
    cases hv
    exact ⟨_, _, _, hH.refl, hw, .dataErased hv'⟩
  | .rebind hE hl₀ => by
    subst hE
    obtain ⟨_, hv', hv, -⟩ := hH.value hw hl₀
    cases hv with
    | ctor has =>
      rcases has with _ | ⟨hl, _ | _⟩
      cases C' with
      | nil => exact nomatch hC.length
      | cons c₀' C₀' =>
        obtain ⟨β₁, hg, hb⟩ := hH.push (.cell (π := .omega) hl) rfl
        obtain ⟨β₂, hg', hb'⟩ := hg.heaps.push
          (.corec (πs := []) (ϱs := []) hP (hC.rebind hg.le hb).cells .nil) hC.length
        have hg := hg.trans hg'
        simp only [List.append_assoc, List.singleton_append] at hg
        simp only [List.length_append, List.length_singleton] at hb'
        exact ⟨_, _, _, hg, hb', .rebind rfl hv'⟩
termination_by structural h

/-- The second run resumes the fields of a value as the first one does. -/
theorem EvalResumeFields.of_skeletal {sig : Signature} {E : ErasedRecursors}
    {β : Nat → Nat → Prop} {H H₁ : Skeletal.Heap} {H' : Heap} {n : Nat} {C C' : List Nat}
    {Ps : Skeletal.TargetCorecBranches n} {Ps' : TargetCorecBranches n} {ks : ResumptionCtors}
    {fs : ResumptionFields} {as bs as' : List Nat}
    (h : Skeletal.EvalResumeFields H n C Ps ks fs as bs H₁) (hH : RelatedHeaps sig E β H H')
    (hP : TargetCorecBranches.Corresponds sig E Ps Ps')
    (hC : RelatedEnvs β { x | Ps'.Occurs x } C C') (has : List.Pointwise β as as') :
    ∃ β₁ bs' H₁', Grows sig E β H H' β₁ H₁ H₁' ∧ List.Pointwise β₁ bs bs' ∧
      EvalResumeFields H' n C' Ps' ks fs as' bs' H₁' :=
  match h with
  | .nil => by
    cases has
    exact ⟨_, _, _, hH.refl, .nil, .nil⟩
  | .cons h hs => by
    rcases has with _ | ⟨ha, has⟩
    obtain ⟨β₁, v', H₁', hg, hv, h'⟩ := EvalResume.of_skeletal h hH hP hC ha
    obtain ⟨β₂, vs', H₂', hg', hvs, hs'⟩ := EvalResumeFields.of_skeletal hs hg.heaps hP
      (hC.mono hg.le fun _ h => h) (has.imp hg.le)
    exact ⟨_, _, _, hg.trans hg', .cons (hg'.le _ _ hv) hvs, .cons h' hs'⟩
termination_by structural h

end

/-! ## From the Run with the Only Cases -/

/-- The entries of a state that the second run unpacks are related to those that the first one
unpacks. -/
theorem Unpack.to_skeletal {sig : Signature} {E : ErasedRecursors} {β : Nat → Nat → Prop}
    {H : Skeletal.Heap} {H' : Heap} (hH : RelatedHeaps sig E β H H') {k x x' : Nat}
    {πs ϱs : List Multiplicity} {ss' : List Nat} (h : Unpack H' k x' πs ϱs ss')
    (hx : β x x') : ∃ ss, Skeletal.Unpack H k x πs ϱs ss ∧ List.Pointwise β ss ss' :=
  match h with
  | .zero h => by
    obtain ⟨_, hv', hv, -⟩ := hH.value' hx h
    cases hv with
    | ctor hs =>
      cases hs
      exact ⟨_, .zero hv', .nil⟩
  | .pair h hs => by
    obtain ⟨_, hv', hv, -⟩ := hH.value' hx h
    cases hv with
    | ctor has =>
      rcases has with _ | ⟨hy, _ | ⟨hz, _ | _⟩⟩
      obtain ⟨ss', hs', hss⟩ := Unpack.to_skeletal hH hs hz
      exact ⟨_, .pair hv' hs', .cons hy hss⟩
termination_by structural h

mutual

/-- The first run resumes a value as the second one does. -/
theorem EvalResume.to_skeletal {sig : Signature} {E : ErasedRecursors}
    {β : Nat → Nat → Prop} {H : Skeletal.Heap} {H' H₁' : Heap} {n : Nat} {C C' : List Nat}
    {Ps : Skeletal.TargetCorecBranches n} {Ps' : TargetCorecBranches n} {o : Resumption} {c : Nat}
    {ψ : ResultOwnership Multiplicity c} {w w' v' : Nat}
    (h : EvalResume H' n C' Ps' o ψ w' v' H₁') (hH : RelatedHeaps sig E β H H')
    (hP : TargetCorecBranches.Corresponds sig E Ps Ps')
    (hC : RelatedEnvs β { x | Ps'.Occurs x } C C') (hw : β w w') :
    ∃ β₁ v H₁, Grows sig E β H H' β₁ H₁ H₁' ∧ β₁ v v' ∧
      Skeletal.EvalResume H n C Ps o ψ w v H₁ :=
  match h with
  | .none => ⟨_, _, _, hH.refl, hw, .none⟩
  | .next h hs => by
    obtain ⟨_, hv', hv, -⟩ := hH.value' hw h
    cases hv with
    | ctor has =>
      rcases has with _ | ⟨hl, _ | _⟩
      obtain ⟨ss', hs', hss⟩ := Unpack.to_skeletal hH hs hl
      obtain ⟨β₁, hg, hb⟩ := hH.push (.corec hP hC.cells hss) hC.length
      exact ⟨_, _, _, hg, hb, .next hv' hs'⟩
  | .erased (k := k) h => by
    obtain ⟨_, hv', hv, -⟩ := hH.value' hw h
    cases hv with
    | ctor has =>
      rcases has with _ | ⟨hl, _ | _⟩
      obtain ⟨β₁, hg, hb⟩ := hH.push (.corec hP hC.cells (.replicate hl k)) hC.length
      exact ⟨_, _, _, hg, hb, .erased hv'⟩
  | .done ho h hπ hϱ => by
    obtain ⟨_, hv', hv, -⟩ := hH.value' hw h
    cases hv with
    | ctor has =>
      rcases has with _ | ⟨hl, _ | _⟩
      exact ⟨_, _, _, hH.refl, hl, .done ho hv' hπ hϱ⟩
  | .codata => by
    obtain ⟨β₁, hg, hb⟩ := hH.push (.resumed hP hC.cells hw) hC.length
    exact ⟨_, _, _, hg, hb, .codata⟩
  | .data h hi hs => by
    obtain ⟨_, hv', hv, -⟩ := hH.value' hw h
    cases hv with
    | ctor has =>
      obtain ⟨β₁, as', H₁', hg, has', hs'⟩ := EvalResumeFields.to_skeletal hs hH hP hC has
      obtain ⟨β₂, hg', hb⟩ := hg.heaps.push (.ctor has') rfl
      exact ⟨_, _, _, hg.trans hg', hb, .data hv' hi hs'⟩
  | .dataErased h => by
    obtain ⟨_, hv', hv, -⟩ := hH.value' hw h
    cases hv
    exact ⟨_, _, _, hH.refl, hw, .dataErased hv'⟩
  | .rebind hE hl₀ => by
    subst hE
    obtain ⟨_, hv', hv, -⟩ := hH.value' hw hl₀
    cases hv with
    | ctor has =>
      rcases has with _ | ⟨hl, _ | _⟩
      cases C with
      | nil => exact nomatch hC.length
      | cons c₀' C₀' =>
        obtain ⟨β₁, hg, hb⟩ := hH.push (.cell (π := .omega) hl) rfl
        obtain ⟨β₂, hg', hb'⟩ := hg.heaps.push
          (.corec (πs := []) (ϱs := []) hP (hC.rebind hg.le hb).cells .nil) hC.length
        have hg := hg.trans hg'
        simp only [List.append_assoc, List.singleton_append] at hg
        simp only [List.length_append, List.length_singleton] at hb'
        exact ⟨_, _, _, hg, hb', .rebind rfl hv'⟩
termination_by structural h

/-- The first run resumes the fields of a value as the second one does. -/
theorem EvalResumeFields.to_skeletal {sig : Signature} {E : ErasedRecursors}
    {β : Nat → Nat → Prop} {H : Skeletal.Heap} {H' H₁' : Heap} {n : Nat} {C C' : List Nat}
    {Ps : Skeletal.TargetCorecBranches n} {Ps' : TargetCorecBranches n} {ks : ResumptionCtors}
    {fs : ResumptionFields} {as as' bs' : List Nat}
    (h : EvalResumeFields H' n C' Ps' ks fs as' bs' H₁') (hH : RelatedHeaps sig E β H H')
    (hP : TargetCorecBranches.Corresponds sig E Ps Ps')
    (hC : RelatedEnvs β { x | Ps'.Occurs x } C C') (has : List.Pointwise β as as') :
    ∃ β₁ bs H₁, Grows sig E β H H' β₁ H₁ H₁' ∧ List.Pointwise β₁ bs bs' ∧
      Skeletal.EvalResumeFields H n C Ps ks fs as bs H₁ :=
  match h with
  | .nil => by
    cases has
    exact ⟨_, _, _, hH.refl, .nil, .nil⟩
  | .cons h hs => by
    rcases has with _ | ⟨ha, has⟩
    obtain ⟨β₁, v', H₁', hg, hv, h'⟩ := EvalResume.to_skeletal h hH hP hC ha
    obtain ⟨β₂, vs', H₂', hg', hvs, hs'⟩ := EvalResumeFields.to_skeletal hs hg.heaps hP
      (hC.mono hg.le fun _ h => h) (has.imp hg.le)
    exact ⟨_, _, _, hg.trans hg', .cons (hg'.le _ _ hv) hvs, .cons h' hs'⟩
termination_by structural h

end

end Sic.Core
