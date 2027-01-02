module

public import Sic.Core.SameRun.Eliminations
import Sic.Core.SameRun.Resumption

/-!
# Simulation of the Runs with the Skeletons

This module proves that each run with the skeletons gives a run with the only cases, on related
heaps, for terms that correspond: the second run follows the rules of the first one, and replaces
the run of the term of a skeleton and the eliminations of the constructors that it gives by `↯` and
by the eliminations of `↯`.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading Sic.Math

/-- The second program defines each constant that the first one defines, by a term that corresponds.
-/
def Program.Covers (sig : Signature) (P : Skeletal.Program) (P' : Program) : Prop :=
  ∀ f qs ps M, P f qs ps = some M →
    ∃ M', P' f qs ps = some M' ∧ Target.Corresponds sig (Erasable sig) M M'

/-- A multiplicity that the field of a skeleton bounds is `0`. -/
theorem Multiplicity.eq_zero_of_mul_le : ∀ π x : Multiplicity,
    (.zero * .zero : Multiplicity) ≤ π + .zero * x → π = .zero := by
  decide

/-- The branch of a recursor whose term is erased gives its fields the multiplicity `0`. -/
theorem Multiplicity.eq_zero_of_field {a : Nat} {πs : Fin a → Multiplicity}
    {πs₀ : List Multiplicity} {ρ : Multiplicity} {xs : Fin a → Multiplicity} (hρ : ρ = .zero)
    (hπ₀ : πs₀ = List.replicate a .zero)
    (h : ∀ l : Fin a, ∃ π₀, πs₀[(l : Nat)]? = some π₀ ∧ ρ * π₀ ≤ πs l + ρ * xs l) (l : Fin a) :
    πs l = .zero := by
  obtain ⟨π₀, hl, h⟩ := h l
  rw [hπ₀] at hl
  rw [hρ, (List.mem_replicate.1 (List.mem_of_getElem? hl)).2] at h
  exact Multiplicity.eq_zero_of_mul_le _ _ h

/-- The result of the second language that corresponds to the recursor on a field. -/
theorem RecursiveResult.Corresponds.eq_field {P : Skeletal.Skeleton → Option Nat → Prop}
    {w : Skeletal.RecursiveResult} {l : Nat} {ı : Option Nat}
    (h : RecursiveResult.Corresponds P w (.field l ı)) : w = .field l := by
  cases h
  rfl

mutual

/-- The second run evaluates a term that corresponds as the first one does. -/
theorem Eval.of_skeletal {sig : Signature} {P : Skeletal.Program} {P' : Program}
    (hp : Program.Covers sig P P') {β : Nat → Nat → Prop} {ϖ : Multiplicity} {n : Nat}
    {H H₁ : Skeletal.Heap} {H' : Heap} {C C' : List Nat} {M : Skeletal.Target n} {M' : Target n}
    {a : Nat} {R : List Nat} (h : Skeletal.Eval P ϖ H C M a H₁ R)
    (hM : Target.Corresponds sig (Erasable sig) M M')
    (hH : RelatedHeaps sig (Erasable sig) β H H')
    (hC : RelatedEnvs β { x | M'.Occurs x } C C') :
    ∃ β₁ a' H₁' R', Grows sig (Erasable sig) β H H' β₁ H₁ H₁' ∧ β₁ a a' ∧
      List.Pointwise β₁ R R' ∧ Eval P' ϖ H' C' M' a' H₁' R' :=
  match h with
  | .var h hc => by
    cases hM
    obtain ⟨c, c', hc₁, hc₁', hb⟩ := hC.cells _ .var
    cases h.symm.trans hc₁
    obtain ⟨_, hv', hv, -⟩ := hH.value hb hc
    cases hv with
    | cell ha => exact ⟨_, _, _, _, hH.refl, ha, .cons hb .nil, .var hc₁' hv'⟩
  | .const h hM₀ => by
    cases hM
    obtain ⟨M', h', hM⟩ := hp _ _ _ _ h
    obtain ⟨β₁, a', H₁', R', hg, ha, hR, h₁⟩ := Eval.of_skeletal hp hM₀ hM hH
      (C' := []) ⟨rfl, fun x => x.elim0⟩
    exact ⟨_, _, _, _, hg, ha, hR, .const h' h₁⟩
  | .erased => by
    cases hM
    obtain ⟨β₁, hg, hb⟩ := hH.push .erased rfl
    exact ⟨_, _, _, _, hg, hb, .nil, .erased⟩
  | .ctor hs => by
    cases hM with
    | ctor hMs =>
      obtain ⟨β₁, as', H₁', R', hg, has, hR, h₁⟩ := EvalAll.of_skeletal hp hs hMs hH
        (hC.mono (fun _ _ h => h) fun _ h => .ctor h)
      obtain ⟨β₂, hg', hb⟩ := hg.heaps.push (.ctor has) rfl
      rw [hMs.multiplicities, hMs.requirements]
      exact ⟨_, _, _, _, hg.trans hg', hb, hR.imp hg'.le, .ctor h₁⟩
  | .recursor h hr => by
    obtain ⟨ı, ϱ', M', Ns', rfl, hN, ⟨hρ, hϱ, hM⟩ | ⟨hρ, hϱ, Z, hZ₀, rfl, hE⟩⟩ := hM.recursor_left
    · obtain ⟨β₁, a', H₁', R₁', hg, ha, hR, h₁⟩ := Eval.of_skeletal hp h hM hH
        (hC.mono (fun _ _ h => h) fun _ h => .recursor h)
      obtain ⟨β₂, v', H₂', R₂', hg', hv, hR', h₂⟩ := EvalRec.of_skeletal hp hr hN hg.heaps
        (hC.mono hg.le fun _ h => .branch h) (.kept hρ hϱ ha)
      exact ⟨_, _, _, _, hg.trans hg', hv, (hR.imp hg'.le).append hR', .recursor h₁ h₂⟩
    · obtain ⟨hR, hL, hZ⟩ := Skeletal.Skeleton.at_of_eval Z (hZ₀ ▸ h)
      obtain ⟨B, hB, ⟨D, hD, rfl, hı⟩, hBN⟩ := hE
      have hg := hH.erase hL
      obtain ⟨β₂, v', H₂', R₂', hg', hv, hR', h₂⟩ := EvalRec.of_skeletal hp hr hN hg.heaps
        (hC.mono hg.le fun _ h => .branch h)
        (.erased hρ hϱ hı hB hBN hD hZ List.getElem?_concat_length False.elim)
      rw [hR]
      exact ⟨_, _, _, _, hg.trans hg', hv, hR', .recursor .erased h₂⟩
  | .obs h hs ho => by
    cases hM with
    | obs hM hMs =>
      obtain ⟨β₁, a', H₁', R₁', hg, ha, hR, h₁⟩ := Eval.of_skeletal hp h hM hH
        (hC.mono (fun _ _ h => h) fun _ h => .obs h)
      obtain ⟨β₂, bs', H₂', R₂', hg', hbs, hR', h₂⟩ := EvalAll.of_skeletal hp hs hMs hg.heaps
        (hC.mono hg.le fun _ h => .arg h)
      obtain ⟨β₃, v', H₃', R₃', hg'', hv, hR'', h₃⟩ := EvalObs.of_skeletal hp ho hg'.heaps
        (hg'.le _ _ ha) hbs
      rw [hMs.multiplicities, hMs.requirements] at h₃
      exact ⟨_, _, _, _, hg.trans (hg'.trans hg''), hv,
        (hR.imp fun _ _ h => hg''.le _ _ (hg'.le _ _ h)).append ((hR'.imp hg''.le).append hR''),
        .obs h₁ h₂ h₃⟩
  | .corec hs => by
    cases hM with
    | corec hMs hP =>
      obtain ⟨β₁, as', H₁', R', hg, has, hR, h₁⟩ := EvalAll.of_skeletal hp hs hMs hH
        (hC.mono (fun _ _ h => h) fun _ h => .corec h)
      have hC' := hC.mono (Y := { x | TargetCorecBranches.Occurs x _ }) hg.le
        fun _ h => .cobranch h
      obtain ⟨β₂, hg', hb⟩ := hg.heaps.push (.corec hP hC'.cells has) hC'.length
      rw [hMs.multiplicities, hMs.requirements]
      exact ⟨_, _, _, _, hg.trans hg', hb, hR.imp hg'.le, .corec h₁⟩
termination_by structural h

/-- The second run evaluates the terms that correspond as the first one does. -/
theorem EvalAll.of_skeletal {sig : Signature} {P : Skeletal.Program} {P' : Program}
    (hp : Program.Covers sig P P') {β : Nat → Nat → Prop} {ϖ : Multiplicity} {n : Nat}
    {H H₁ : Skeletal.Heap} {H' : Heap} {C C' : List Nat} {Ms : Skeletal.Targets n}
    {Ms' : Targets n} {as : List Nat} {R : List Nat} (h : Skeletal.EvalAll P ϖ H C Ms as H₁ R)
    (hM : Targets.Corresponds sig (Erasable sig) Ms Ms')
    (hH : RelatedHeaps sig (Erasable sig) β H H')
    (hC : RelatedEnvs β { x | Ms'.Occurs x } C C') :
    ∃ β₁ as' H₁' R', Grows sig (Erasable sig) β H H' β₁ H₁ H₁' ∧ List.Pointwise β₁ as as' ∧
      List.Pointwise β₁ R R' ∧ EvalAll P' ϖ H' C' Ms' as' H₁' R' :=
  match h with
  | .nil => by
    cases hM
    exact ⟨_, _, _, _, hH.refl, .nil, .nil, .nil⟩
  | .cons h hs => by
    cases hM with
    | cons hM hMs =>
      obtain ⟨β₁, a', H₁', R₁', hg, ha, hR, h₁⟩ := Eval.of_skeletal hp h hM hH
        (hC.mono (fun _ _ h => h) fun _ h => .head h)
      obtain ⟨β₂, as', H₂', R₂', hg', has, hR', h₂⟩ := EvalAll.of_skeletal hp hs hMs hg.heaps
        (hC.mono hg.le fun _ h => .tail h)
      exact ⟨_, _, _, _, hg.trans hg', .cons (hg'.le _ _ ha) has, (hR.imp hg'.le).append hR',
        .cons h₁ h₂⟩
termination_by structural h

/-- The second run eliminates the same value as the first one does. -/
theorem EvalRec.of_skeletal {sig : Signature} {P : Skeletal.Program} {P' : Program}
    (hp : Program.Covers sig P P') {β : Nat → Nat → Prop} {ϖ : Multiplicity} {n : Nat}
    {H H₁ : Skeletal.Heap} {H' : Heap} {C C' : List Nat} {ρ ϱ ϱ' : Multiplicity} {ı : Option Nat}
    {Ns : Skeletal.TargetBranches n} {Ns' : TargetBranches n} {a a' v : Nat} {R : List Nat}
    (h : Skeletal.EvalRec P ϖ H C ρ ϱ Ns a v H₁ R)
    (hN : TargetBranches.Corresponds sig (Erasable sig) Ns Ns')
    (hH : RelatedHeaps sig (Erasable sig) β H H')
    (hC : RelatedEnvs β { x | Ns'.Occurs x } C C')
    (ha : Eliminates sig False β H H' Ns Ns' ρ ϱ ϱ' ı a a') :
    ∃ β₁ v' H₁' R', Grows sig (Erasable sig) β H H' β₁ H₁ H₁' ∧ β₁ v v' ∧
      List.Pointwise β₁ R R' ∧ EvalRec P' ϖ H' C' ı ρ ϱ' Ns' a' v' H₁' R' :=
  match h with
  | .iota h₀ hg hl hπ hκ hϱ hr hv => by
    obtain ⟨ks', N', hg', hk, hN'⟩ := hN.get hg
    cases ha with
    | kept hρ hϱ' ha =>
      subst hϱ'
      obtain ⟨_, hv', hvv, -⟩ := hH.value ha h₀
      cases hvv with
      | ctor has =>
        obtain ⟨β₁, rs', H₁', R₁', hG, hrs, hR, h₁⟩ := EvalResults.of_skeletal hp hr hN
          (.ofFn hk) hH hC (.kept hρ has)
        have hb := hrs.length.trans (h₁.length.1.trans List.length_ofFn)
        obtain ⟨β₂, hG', hC'⟩ := hG.heaps.bindBranch (hC.mono hG.le fun _ h => h)
          (fun _ h => TargetBranches.occurs_of_get hg' h) hl (has.length.symm.trans hl) hb hrs
          (.inl (has.imp hG.le)) _
        obtain ⟨β₃, v', H₃', R₃', hG'', hvv, hR', h₃⟩ := Eval.of_skeletal hp hv hN' hG'.heaps hC'
        refine ⟨_, _, _, _, hG.trans (hG'.trans hG''), hvv,
          (hR.imp fun _ _ h => hG''.le _ _ (hG'.le _ _ h)).append hR',
          .iota hv' hg' (has.length.symm.trans hl) ?_ hκ ?_ h₁ h₃⟩
        · intro l
          rw [← recursionsAt_eq (.ofFn hk)]
          exact hπ l
        · intro j l ı' hj
          exact hϱ j l (RecursiveResult.Corresponds.eq_field (hj ▸ hk j))
    | @erased B d D hρ hϱ' hı hB hBN hD ha ha' hW =>
      cases d with
      | zero => exact nomatch h₀.symm.trans ha
      | succ d =>
        have hi := Block.onlyCase_of_at ha h₀
        obtain ⟨as₁, hE⟩ := hBN.branch (W := False) (ϱ' := ϱ') hρ hϱ' hB hD ha ha' False.elim hi
          hg hg'
        injection Option.some.inj (h₀.symm.trans hE.value) with _ hπs _ has
        subst has
        obtain ⟨β₁, rs', H₁', R₁', hG, hrs, hR, h₁⟩ := EvalResults.of_skeletal hp hr hN
          (.ofFn hE.results) hH hC (hE.fields β)
        have hb := hrs.length.trans (h₁.length.1.trans List.length_ofFn)
        have hπ₀ := Multiplicity.eq_zero_of_field hρ hπs hπ
        obtain ⟨β₂, hG', hC'⟩ := hG.heaps.bindBranch (hC.mono hG.le fun _ h => h)
          (fun _ h => TargetBranches.occurs_of_get hg' h) hl (List.length_replicate (a := a')) hb
          hrs (.inr ⟨hπ₀, hE.occurs⟩) _
        obtain ⟨β₃, v', H₃', R₃', hG'', hvv, hR', h₃⟩ :=
          Eval.of_skeletal hp hv hN' hG'.heaps hC'
        refine ⟨_, _, _, _, hG.trans (hG'.trans hG''), hvv,
          (hR.imp fun _ _ h => hG''.le _ _ (hG'.le _ _ h)).append hR', ?_⟩
        rw [hı, hi]
        subst hρ
        exact .iotaErased ha' hg' hπ₀ h₁ h₃
termination_by structural h

/-- The second run computes the recursive results that correspond as the first one does. -/
theorem EvalResults.of_skeletal {sig : Signature} {P : Skeletal.Program} {P' : Program}
    (hp : Program.Covers sig P P') {β : Nat → Nat → Prop} {ϖ : Multiplicity} {n : Nat}
    {H H₁ : Skeletal.Heap} {H' : Heap} {C C' : List Nat} {ρ ϱ ϱ' : Multiplicity}
    {Ns : Skeletal.TargetBranches n} {Ns' : TargetBranches n}
    {Q : Skeletal.Skeleton → Option Nat → Prop} {as as' : List Nat}
    {ks : List Skeletal.RecursiveResult} {ks' : List RecursiveResult} {πs : List Multiplicity}
    {rs : List Nat} {R : List Nat} (h : Skeletal.EvalResults P ϖ H C ρ ϱ Ns as ks πs rs H₁ R)
    (hN : TargetBranches.Corresponds sig (Erasable sig) Ns Ns')
    (hk : List.Pointwise (RecursiveResult.Corresponds Q) ks ks')
    (hH : RelatedHeaps sig (Erasable sig) β H H')
    (hC : RelatedEnvs β { x | Ns'.Occurs x } C C')
    (ha : EliminatesFields sig False β H H' Ns Ns' Q ρ ϱ ϱ' ks' as as') :
    ∃ β₁ rs' H₁' R', Grows sig (Erasable sig) β H H' β₁ H₁ H₁' ∧ List.Pointwise β₁ rs rs' ∧
      List.Pointwise β₁ R R' ∧ EvalResults P' ϖ H' C' ρ ϱ' Ns' as' ks' πs rs' H₁' R' :=
  match h with
  | .nil => by
    cases hk
    exact ⟨_, _, _, _, hH.refl, .nil, .nil, .nil⟩
  | .erased hs => by
    rcases hk with _ | ⟨⟨⟩, hk⟩
    obtain ⟨β₁, hg, hb⟩ := hH.push .erased rfl
    obtain ⟨β₂, rs', H₂', R', hg', hrs, hR, h₁⟩ := EvalResults.of_skeletal hp hs hN hk hg.heaps
      (hC.mono hg.le fun _ h => h) (ha.grow hg)
    exact ⟨_, _, _, _, hg.trans hg', .cons (hg'.le _ _ hb) hrs, hR, .erased h₁⟩
  | .recursor hl h hs => by
    rcases hk with _ | ⟨⟨⟩, hk⟩
    obtain ⟨a', hl'⟩ : ∃ a', as'[_]? = some a' :=
      ⟨_, List.getElem?_eq_getElem (ha.length ▸ (List.getElem?_eq_some_iff.1 hl).1)⟩
    obtain ⟨β₁, v', H₁', R₁', hg, hv, hR, h₁⟩ := EvalRec.of_skeletal hp h hN hH hC
      (ha.fields _ _ List.mem_cons_self _ _ hl hl')
    obtain ⟨β₂, rs', H₂', R₂', hg', hrs, hR', h₂⟩ := EvalResults.of_skeletal hp hs hN hk hg.heaps
      (hC.mono hg.le fun _ h => h) (ha.grow hg)
    exact ⟨_, _, _, _, hg.trans hg', .cons (hg'.le _ _ hv) hrs, (hR.imp hg'.le).append hR',
      .recursor hl' h₁ h₂⟩
  | .nested hl h hs => by
    rcases hk with _ | ⟨hk₀, hk⟩
    cases hk₀ with
    | nested hΞ =>
      obtain ⟨a', hl'⟩ : ∃ a', as'[_]? = some a' :=
        ⟨_, List.getElem?_eq_getElem (ha.length ▸ (List.getElem?_eq_some_iff.1 hl).1)⟩
      obtain ⟨β₁, hg, hC'⟩ := ha.nested hH hC hl hl' _ _ _
      obtain ⟨β₂, v', H₁', R₁', hg', hv, hR, h₁⟩ := Eval.of_skeletal hp h
        (.nested (Erasable.renames sig) hΞ ha.recursors hN) hg.heaps hC'
      obtain ⟨β₃, rs', H₂', R₂', hg'', hrs, hR', h₂⟩ := EvalResults.of_skeletal hp hs hN hk
        hg'.heaps (hC.mono (fun _ _ h => hg'.le _ _ (hg.le _ _ h)) fun _ h => h)
        (ha.grow (hg.trans hg'))
      rw [hΞ.factor] at h₁
      exact ⟨_, _, _, _, hg.trans (hg'.trans hg''), .cons (hg''.le _ _ hv) hrs,
        (hR.imp hg''.le).append hR', .nested hl' h₁ h₂⟩
termination_by structural h

/-- The second run observes a related value as the first one does. -/
theorem EvalObs.of_skeletal {sig : Signature} {P : Skeletal.Program} {P' : Program}
    (hp : Program.Covers sig P P') {β : Nat → Nat → Prop} {ϖ : Multiplicity}
    {H H₁ : Skeletal.Heap} {H' : Heap} {a a' i c : Nat} {ψ : ResultOwnership Multiplicity c}
    {ς : Multiplicity} {πs ϱs : List Multiplicity} {bs bs' : List Nat} {v : Nat} {R : List Nat}
    (h : Skeletal.EvalObs P ϖ H a i ψ ς πs ϱs bs v H₁ R)
    (hH : RelatedHeaps sig (Erasable sig) β H H') (ha : β a a') (hbs : List.Pointwise β bs bs') :
    ∃ β₁ v' H₁' R', Grows sig (Erasable sig) β H H' β₁ H₁ H₁' ∧ β₁ v v' ∧
      List.Pointwise β₁ R R' ∧ EvalObs P' ϖ H' a' i ψ ς πs ϱs bs' v' H₁' R' :=
  match h with
  | .beta h hP hb hc hπ₁ hπ₂ hϱ₁ hϱ₂ hψ hς hw hr => by
    obtain ⟨_, hv', hv, hcc⟩ := hH.value ha h
    cases hv with
    | corec hPs hC hs =>
      have hC := RelatedEnvs.mk hcc hC
      obtain ⟨N', hP', hN⟩ := hPs.get hP
      obtain ⟨β₁, hg, hC'⟩ := hH.bindBranch hC
        (fun _ h => TargetCorecBranches.occurs_of_get hP' h) hb (hs.length.symm.trans hb) hc hbs
        (.inl hs) _
      obtain ⟨β₂, w', H₂', R', hg', hw', hR, h₁⟩ := Eval.of_skeletal hp hw hN hg.heaps hC'
      have hg := hg.trans hg'
      obtain ⟨β₃, v', H₃', hg'', hv, h₂⟩ := EvalResume.of_skeletal hr hg.heaps hPs
        (hC.mono hg.le fun _ h => h) hw'
      exact ⟨_, _, _, _, hg.trans hg'', hv, hR.imp hg''.le,
        .beta hv' hP' (hs.length.symm.trans hb) (hbs.length.symm.trans hc) hπ₁ hπ₂ hϱ₁ hϱ₂ hψ hς
          h₁ h₂⟩
  | .resumed h hk ho hr => by
    obtain ⟨_, hv', hv, hcc⟩ := hH.value ha h
    cases hv with
    | resumed hPs hC hl =>
      have hC := RelatedEnvs.mk hcc hC
      obtain ⟨β₁, w', H₁', R', hg, hw, hR, h₁⟩ := EvalObs.of_skeletal hp ho hH hl hbs
      obtain ⟨β₂, v', H₂', hg', hv, h₂⟩ := EvalResume.of_skeletal hr hg.heaps hPs
        (hC.mono hg.le fun _ h => h) hw
      exact ⟨_, _, _, _, hg.trans hg', hv, hR.imp hg'.le, .resumed hv' hk h₁ h₂⟩
termination_by structural h

end

end Sic.Core
