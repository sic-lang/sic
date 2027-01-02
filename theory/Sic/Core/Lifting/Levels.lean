module

public import Sic.Core.Lifting.Uniformity
import Sic.Core.Lifting.Existence
import Sic.Core.Lifting.MotivePositions
import Sic.Core.Lifting.Positivity
import Sic.Core.Syntax.Signature
import Sic.Core.Syntax.Terms

/-!
# Levels of the Liftings

This module proves that the lifting of a codata type satisfies the condition on the levels of the
declared types that its destructors go through, which its own lifting asks.
The result of a destructor of the lifting goes down to a motive only through instances of other
liftings, whose sorts have the levels of the results lifted, which the formation of the lifting
bounds by its own level.
The parts of the type that the lifting keeps hold no motive, since it renames their variables to
the parameters of the lifting that are no motives.

ADE have no declared types, and no liftings.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {k : Nat} {sig : Signature} {decl : TypeDeclaration} {F : Name} {S : List Nat}
  {ns : List Name}

/-! ## Variables Kept off the Motives -/

/-- The lifting `ρ` renames each variable to a level that does not satisfy `q`, where `q` holds at
levels of its target only: those of the motives of some parameters. -/
structure Lifting.Off {Γ' Γ : Scope} (ρ : Lifting k Γ' Γ) (q : Nat → Bool) : Prop where
  /-- The levels of the variables renamed do not satisfy `q`. -/
  ren : ∃ g, Ren.Relabels ρ.ren g ∧ ∀ l l', g l = some l' → q l' = false
  /-- The levels of the variables bound after the target do not satisfy `q`. -/
  bound : ∀ l, Γ'.length ≤ l → q l = false

theorem Lifting.Off.liftN {Γ' Γ : Scope} {ρ : Lifting k Γ' Γ} {q : Nat → Bool}
    (h : ρ.Off q) (m : Nat) : (ρ.liftN m).Off q where
  ren := by
    obtain ⟨g, hg, hq⟩ := h.ren
    exact ⟨g, by rw [Lifting.liftN_ren]; exact hg.liftN m, hq⟩
  bound := fun l hl => h.bound l (by rw [Scope.length_extend] at hl; omega)

theorem Lifting.Off.weaken {Γ' Γ : Scope} {e : Scope.Entry} {ρ : Lifting k Γ' Γ}
    {q : Nat → Bool} (h : ρ.Off q) : (ρ.weaken (e := e)).Off q where
  ren := by
    obtain ⟨g, hg, hq⟩ := h.ren
    refine ⟨_, hg.weaken, fun l l' hl => ?_⟩
    unfold Outline.shift at hl
    split at hl
    · exact hq l l' hl
    · cases hl
      exact h.bound _ (by omega)
  bound := fun l hl => h.bound l (by rw [List.length_cons] at hl; omega)

theorem Lifting.Off.rename {Γ' Γ : Scope} {ρ : Lifting k Γ' Γ} {q : Nat → Bool}
    (h : ρ.Off q) {names : List Name} {A : Term k Γ}
    (hA : A.outline.isPlain names (fun _ => false) = true) :
    (A.rename ρ.ren).outline.isPlain names q = true := by
  obtain ⟨g, hg, hq⟩ := h.ren
  rw [Term.outline_rename hg]
  exact Outline.isPlain_relabel hq _ hA

theorem Lifting.Off.renameArgs {Γ' Γ : Scope} {ρ : Lifting k Γ' Γ} {q : Nat → Bool}
    (h : ρ.Off q) {names : List Name} {ps : List Parameter} {ts : Args k Γ ps}
    (hA : Outline.allPlain names (fun _ => false) ts.outline = true) :
    Outline.allPlain names q (ts.rename ρ.ren).outline = true := by
  obtain ⟨g, hg, hq⟩ := h.ren
  rw [Args.outline_rename hg]
  exact Outline.allPlain_relabel hq _ hA

/-! ## Levels of the Declared Types Lifted -/

theorem InstanceArgs.LevelsBelow.withVarying {names : List Name} {p : Nat → Bool}
    {l : Level k} {Γ : Scope} : {n : Nat} → {Δ : Scope} → {as : InstanceArgs k Γ Δ} →
    {bs : Args k Γ (List.replicate n ⟨.zero, .zero⟩)} → as.LevelsBelow sig names p l →
    Outline.allPlain names p bs.outline = true → (as.withVarying bs).LevelsBelow sig names p l
  | 0, _, _, .nil, h, _ => h
  | n + 1, Δ, as, .cons B bs, h, hb => by
    simp only [Args.outline, Outline.allPlain, Bool.and_eq_true] at hb
    exact InstanceArgs.LevelsBelow.withVarying (n := n) (Δ := .var :: Δ)
      (as := .snoc (e := .var) as B) (by
        simp only [InstanceArgs.LevelsBelow]
        exact ⟨Term.LevelsBelow.of_plain B hb.1, h⟩) hb.2

theorem Term.LevelsBelow.cast {names : List Name} {p : Nat → Bool} {l : Level k} {Γ₁ Γ₂ : Scope}
    (h : Γ₁ = Γ₂) {B : Term k Γ₁} (hB : B.LevelsBelow sig names p l) :
    (h ▸ B : Term k Γ₂).LevelsBelow sig names p l := by
  subst h
  exact hB

theorem Term.LevelsBelow.cast_extend {names : List Name} {p : Nat → Bool} {l : Level k} {Γ : Scope}
    {n m : Nat} (h : n = m) {B : Term k (Γ.extend n)} (hB : B.LevelsBelow sig names p l) :
    (h ▸ B : Term k (Γ.extend m)).LevelsBelow sig names p l := by
  subst h
  exact hB

/-- The level of the sort of an instance of a lifting is that of the result of the type lifted. -/
theorem TypeDeclaration.lifting_level (hd : sig.Distinct) {d : TypeDeclaration} {D : Name}
    {S' : List Nat} {ns' : List Name} {body : d.LiftingBody S' ns'}
    (hL : .typeDeclaration (d.lifting D S' ns' body) ∈ sig)
    {qs : List Quality} {ls : List (Level k)} {ps : List Grade} (hI : d.AsMany qs ls ps)
    {ms : List (Lifting.Result k)} (hm : ms.length = S'.length) (v : Lifting.Variables)
    {d' : TypeDeclaration} (hd' : .typeDeclaration d' ∈ sig) (hn : Lifting.name D S' ∈ d'.names)
    (hI' : d'.AsMany (qs ++ [v.quality]) (ls ++ ms.map (·.level)) (v.grades ps ms)) :
    hI'.sort.level = ((d.sort hI.inst).level.subst hI.levelSubst).joins (ms.map (·.level)) := by
  cases hd.entry_unique hL hd' (n := Lifting.name D S') List.mem_cons_self hn
  exact congrArg Universe.level (d.liftingSort_substLevels S' hI
    (by rw [List.length_map, hm]) hI'.toAsMany hI'.levels)

variable {I : Instance (decl.sorts + 1) (decl.liftingGrades S)} {v : Lifting.Variables}
  {q : Nat → Bool} {L : Level (decl.levels + S.length)}

mutual

/-- Each declared type that the lifting of a type goes through down to a motive has a sort of a
level at most that of the result of this lifting. -/
theorem Term.Lifts.levelsBelow (hd : sig.Distinct) :
    {Γ' Γ : Scope} → {ρ : Lifting (decl.levels + S.length) Γ' Γ} → ρ.OwnBlock decl F S I → ρ.Off q →
      {n : Nest Name} → {u : Term (decl.levels + S.length) Γ'} →
      {A : Term (decl.levels + S.length) Γ} → {A' : Term (decl.levels + S.length) Γ'} →
      {m : Lifting.Result (decl.levels + S.length)} → Term.Lifts sig v ρ n u A A' m →
      A.outline.isPlain [Lifting.name F S] (fun _ => false) = true →
      u.outline.isPlain [Lifting.name F S] q = true → m.level ≤ L →
        A'.LevelsBelow sig [Lifting.name F S] q L
  | _, _, _, _, _, _, _, _, _, _, .var _ _, _, _, _ => by simp only [Term.LevelsBelow]
  | _, _, _, ho, _, _, _, _, _, _, .block hb, _, _, _ =>
    .of_mem (ho.outline_motiveAt hb _ _).2 (.head _)
  | _, _, _, ho, hq, _, _, _, _, _,
      .inst h₁ hD₁ hn hI hνs hasu has hv hvn hS hqu hL hπ, hA, hu, hm => by
    have hrec := fun h₁ h₂ => InstanceArgs.Lifts.levelsBelow hd ho hq has h₁ h₂
    have hlen := has.length_eq
    simp only [Term.outline, Outline.isPlain, Bool.and_eq_true] at hA
    have hA := hA.2
    rw [InstanceArgs.outline_uniform _ _, Outline.allPlain_append, Bool.and_eq_true] at hA
    simp only [Term.LevelsBelow]
    refine fun _ => ⟨fun _ d' hd' hn' hI' => ?_, .withVarying (hrec (hasu ▸ hA.2) ?_) ?_⟩
    · rw [TypeDeclaration.lifting_level hd hL hI hlen v hd' hn' hI']
      exact hm
    · exact fun m' hm' => fun r =>
        Nat.le_trans (Level.mem_le_joins _ _ (List.mem_map.2 ⟨m', hm', rfl⟩) r) (hm r)
    · rw [Args.outline_snocVarying, Outline.allPlain_append, Bool.and_eq_true]
      refine ⟨hq.renameArgs ?_, by simp only [Outline.allPlain, hu, Bool.and_self]⟩
      exact (Outline.allPlain_reverse ..).symm.trans hA.1
termination_by structural _ _ _ _ _ _ _ _ _ _ h => h

theorem InstanceArgs.Lifts.levelsBelow (hd : sig.Distinct) :
    {Γ' Γ : Scope} → {ρ : Lifting (decl.levels + S.length) Γ' Γ} → ρ.OwnBlock decl F S I → ρ.Off q →
      {νs : List (Nest Name)} → {Δ : Scope} → {as : InstanceArgs (decl.levels + S.length) Γ Δ} →
      {S' : List Nat} → {ms : List (Lifting.Result (decl.levels + S.length))} → {Δ' : Scope} →
      {as' : InstanceArgs (decl.levels + S.length) Γ' Δ'} →
      InstanceArgs.Lifts sig v ρ νs as S' ms as' →
      Outline.allPlain [Lifting.name F S] (fun _ => false) as.outline = true →
      (∀ m ∈ ms, m.level ≤ L) → as'.LevelsBelow sig [Lifting.name F S] q L
  | _, _, _, _, _, _, _, _, _, _, _, _, .nil, _, _ => by simp only [InstanceArgs.LevelsBelow]
  | _, _, _, ho, hq, _, _, _, _, _, _, _, .lifted (a := a) has hB, hA, hm => by
    simp only [InstanceArgs.outline, Outline.allPlain, Bool.and_eq_true] at hA
    have hqn := hq.liftN a.params.length
    have h₁ := InstanceArgs.Lifts.levelsBelow hd ho hq has hA.2 fun m h =>
      hm m (List.mem_append_left _ h)
    have h₂ := Term.Lifts.levelsBelow hd (ho.liftN a.params.length).weaken hqn.weaken hB hA.1 (by
      simp only [Term.outline, Outline.isPlain]
      exact congrArg (!·) (hqn.bound _ (Nat.le_refl _))) (hm _ (List.mem_append_right _ (.head _)))
    have hr := hqn.rename hA.1
    rw [Lifting.liftN_ren] at hr
    simp only [InstanceArgs.LevelsBelow]
    exact ⟨.cast _ h₂, .of_plain _ hr, h₁⟩
  | _, _, _, ho, hq, _, _, _, _, _, _, _, .absent (a := a) has hB _, hA, hm => by
    simp only [InstanceArgs.outline, Outline.allPlain, Bool.and_eq_true] at hA
    have h₁ := InstanceArgs.Lifts.levelsBelow hd ho hq has hA.2 hm
    have hr := (hq.liftN a.params.length).rename hA.1
    rw [Lifting.liftN_ren] at hr
    simp only [InstanceArgs.LevelsBelow]
    exact ⟨.of_plain _ hr, h₁⟩
termination_by structural _ _ _ _ _ _ _ _ _ _ _ _ h => h

end

/-! ## Levels of the Lifting of a Declared Type -/

theorem Destructors.Lifts.levelsBelow (hd : sig.Distinct) {Γ₀ : Scope} {names : List Name}
    {κ : Universe (decl.levels + S.length)} (hκL : κ.level ≤ L)
    {o : Name → (ps : List Parameter) → Term (decl.levels + S.length) (Γ₀.extend ps.length)}
    (ho : ∀ d ps, (o d ps).IsObservation)
    {Γ' : Scope} {ρ : Lifting (decl.levels + S.length) Γ' Γ₀} {Ξ : Scope}
    {θ : Subst (decl.levels + S.length) Γ₀ Ξ} {ns : List Name}
    {ds : Destructors (decl.levels + S.length) Ξ ns} {ns' : List Name}
    {ds' : Destructors (decl.levels + S.length) Γ' ns'} {g : Nat → Option Nat}
    (hρ : ρ.OwnBlock decl F S I) (hq : ρ.Off q) (hθ : θ.Relabels g)
    (h : Destructors.Lifts sig v κ names o ρ θ ds ds')
    (hds : Outline.allPlain [Lifting.name F S] (fun _ => false) ds.outline = true) :
    ds'.LevelsBelow sig [Lifting.name F S] q L := by
  cases h with
  | nil => trivial
  | lifted hB hκ hds' =>
    rename_i d ns ns' ps p q' ς κs κ_B ψ m B' ds' Θ B ds
    simp only [Destructors.outline, Outline.allPlain, Bool.and_eq_true] at hds
    refine ⟨.cast_extend _ (Term.Lifts.levelsBelow hd (hρ.liftN _) (hq.liftN _) hB ?_ ?_ ?_),
      Destructors.Lifts.levelsBelow hd hκL ho hρ.weaken hq.weaken
        (hθ.snocObs (e := .secondOrder ps ψ) (ho d ps)) hds' hds.2⟩
    · rw [Term.outline_subst (hθ.liftN _)]
      exact Outline.isPlain_relabel (fun _ _ _ => rfl) _ hds.1
    · rw [((ho d ps).rename _).outline]
      rfl
    · exact fun r => Nat.le_trans (hκ.2 r) (hκL r)
  | absent hB hn hds' =>
    rename_i d ns ps p q' ς κs κ_B ψ Θ B ds
    simp only [Destructors.outline, Outline.allPlain, Bool.and_eq_true] at hds
    exact Destructors.Lifts.levelsBelow hd hκL ho hρ hq
      (hθ.snocObs (e := .secondOrder ps ψ) (ho d ps)) hds' hds.2
termination_by ns.length

/-- The lifting of the scope of a type keeps the variables off the motives in which the lifting of
the type is strictly positive, when the type is strictly positive in uniform parameters only. -/
theorem TypeDeclaration.liftingScope_off {body : decl.LiftingBody S ns}
    (hT : ∀ i < decl.scope.length, (∃ T ∈ decl.codataTypes, T.name = F ∧ T.positive i = true) →
      i + decl.varying < decl.scope.length) :
    (decl.liftingScope F S I).Off fun l => (decl.liftingType F S body).positive l &&
      decide (l < (decl.lifting F S ns body).scope.length) where
  ren := by
    refine ⟨_, ((Lifting.Relabels.base S (decl.liftingMotive S I)
      decl.uniformScope).liftN (decl.varying + 1)).ren, fun l l' hl => ?_⟩
    cases hp : ((decl.liftingType F S body).positive l' &&
      decide (l' < (decl.lifting F S ns body).scope.length)) with
    | false => rfl
    | true =>
      rw [Bool.and_eq_true, decide_eq_true_eq] at hp
      obtain ⟨hp, hlt⟩ := hp
      obtain ⟨i, hi, rfl, hT'⟩ := TypeDeclaration.liftingType_positive_iff.1 hp
      unfold Outline.shift at hl
      split at hl
      · exact absurd (Option.some.inj hl) (Lifting.position_ne_motivePosition hi)
      · have hl := Option.some.inj hl
        have hlen := Scope.length_extend decl.uniformScope decl.varying
        have hlenL : (decl.lifting F S ns body).scope.length = _ :=
          Scope.length_extend (decl.uniformScope.lifted S) (decl.varying + 1)
        have hlS := Scope.length_lifted S decl.uniformScope
        have hiU : i < decl.uniformScope.length := by
          refine Decidable.byContradiction fun h => ?_
          have := Lifting.motivesBefore_mono S (Nat.not_lt.1 h)
          have hm : Lifting.motivePosition S i = i + Lifting.motivesBefore S i + 1 := rfl
          have := hT i (show i < (decl.uniformScope.extend decl.varying).length by omega) hT'
          have : i + decl.varying < (decl.uniformScope.extend decl.varying).length := this
          omega
        have := Lifting.motivePosition_lt hi hiU
        omega
  bound := fun l hl => Bool.and_eq_false_iff.2 (.inr (decide_eq_false (Nat.not_lt.2 hl)))

/-- The lifting of a codata type satisfies `TypeDeclaration.LevelsBelow`, when the results of the
destructors of the type hold no instance of this lifting and the type is strictly positive in
uniform parameters only. -/
theorem TypeDeclaration.Lifts.levelsBelow (hd : sig.Distinct) {body : decl.LiftingBody S ns}
    (hl : decl.Lifts sig F S body)
    (hp : ∀ T ∈ decl.codataTypes, ∀ i < decl.scope.length, T.positive i →
      i + decl.varying < decl.scope.length)
    (hN : ∀ T ∈ decl.codataTypes, T.name = F → ∀ I,
      Outline.allPlain [Lifting.name F S] (fun _ => false) (T.body I).outline = true) :
    (decl.lifting F S ns body).LevelsBelow sig := by
  obtain ⟨T, hT, hn, hl⟩ := hl
  intro T' hT' I
  cases List.mem_singleton.1 hT'
  refine Destructors.Lifts.levelsBelow hd (fun _ => Nat.le_refl _)
    (decl.isObservation_liftedObservation F _ _) (decl.liftingScope_ownBlock F S I)
    (TypeDeclaration.liftingScope_off fun i hi ⟨T', hT', _, hp'⟩ => hp T' hT' i hi hp')
    (Subst.Relabels.identityTop _ _) (hl I) ?_
  rw [Destructors.outline_substLevels]
  exact hN T hT hn _

end Sic.Core
