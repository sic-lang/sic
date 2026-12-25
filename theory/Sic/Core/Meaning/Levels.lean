module

public import Sic.Core.Meaning.Levels.Graph
public import Sic.Core.Meaning.Levels.Positions
public import Sic.Core.Meaning.Levels.Substitution
import Sic.Core.Meaning.Equality.Properties
import Sic.Core.Meaning.Levels.Results
import Sic.Core.Meaning.StructuralEquality.Unfolding
import Sic.Core.Meaning.Uniqueness.Per
import Sic.Math.Nat

/-!
# Levels by Their Values

This module states that the relations of every level of `Sic/Core/Meaning.lean`, and the closed
judgments with them, read the levels of the closed terms by their values.

The meaning reads the levels of a closed term by their values, while the reduction copies them as
they are written: an instance `f.{0 ⊔ 0}` of a definition unfolds to its body at `0 ⊔ 0`, which is
not the body at the value `0` that the meaning of the signature makes meaningful, and the rule
`(f_≡)` relates two instances of a constant whose levels are written differently.
No closed judgment tells apart two terms that differ only by levels of the same values, since the
graphs of each level do not, which `Sic/Core/Meaning/Levels/Graph.lean` proves given the levels
below it.
The case of every level follows, once the relations of every level are partial equivalence
relations.

ADE have levels as terms, which their rules of equality and their logical relation compare as terms.
The levels of Sic are not terms, and no counterpart is needed there.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

/-! ## Relations of the Levels

The relations of every level are partial equivalence relations, so that they read the levels by
their values. -/

theorem levelRel_levelInvariant {sig : Signature} {ι : Interpretation} (hd : sig.Distinct)
    (n : Nat) : (levelRel sig ι n).LevelInvariant :=
  levelRel_levelInvariant_of_isPer hd (n + 1) (levelRel_isPer_lt hd _) n (Nat.lt_succ_self n)

/-- The hypothesis that the laws of the graphs of the level `n` take. -/
theorem levelRel_levelInvariant_lt {sig : Signature} {ι : Interpretation} (hd : sig.Distinct)
    (n : Nat) : ∀ m, m < n → (levelRel sig ι m).LevelInvariant :=
  Nat.forall_lt (levelRel_levelInvariant hd) n

theorem levelRel_struct_levelEquiv {sig : Signature} {ι : Interpretation} (hd : sig.Distinct)
    (n : Nat) {v v' w w' : Term 0 []} (h : (levelRel sig ι n).struct v w)
    (hv : Term.LevelEquiv v v') (hw : Term.LevelEquiv w w') : (levelRel sig ι n).struct v' w' :=
  (levelRel_levelInvariant hd n).struct h hv hw

/-- The destructors at their levels are related as at the values of their levels, when they have
no recursive result. -/
theorem DesRel.atClosedValues {sig : Signature} {ι : Interpretation} {n : Nat} (hd : sig.Distinct)
    {s : Quality} {Γ : Scope} {ns : List Name} {k : Nat} {ls : Fin k → Level 0}
    {ds : Destructors k Γ ns} {θ : Subst 0 [] Γ} {S : ObsRel}
    (h : DesRel sig ι n (fun m _ => levelRel sig ι m) s (fun _ => .plain) (ds.substLevels ls) @θ
      S) :
    DesRel sig ι n (fun m _ => levelRel sig ι m) s (fun _ => .plain)
      (ds.atLevels fun i => (ls i).closedValue) @θ S :=
  h.levelEquiv hd (levelRel_levelInvariant_lt hd _)
    (Destructors.substLevels_levelEquiv
      (fun _ => Level.equivalence.symm (Level.ofNat_closedValue _))
      _)
    (Subst.LevelEquiv.refl _) fun _ => .plain

/-- `DesRel.atClosedValues` at run time. -/
theorem RunDesRel.atClosedValues {sig : Signature} {ι : Interpretation} {P : Program} {n : Nat}
    (hd : sig.Distinct) {D : Name} {Γ : Scope} {ns : List Name} {k : Nat} {ls : Fin k → Level 0}
    {ds : Destructors k Γ ns} {θ : Subst 0 [] Γ} {S : RunObsRel}
    (h : RunDesRel sig ι P n (fun m _ => levelRel sig ι m) D (fun _ => .plain)
      (ds.substLevels ls) @θ S) :
    RunDesRel sig ι P n (fun m _ => levelRel sig ι m) D (fun _ => .plain)
      (ds.atLevels fun i => (ls i).closedValue) @θ S :=
  h.levelEquiv hd (levelRel_levelInvariant_lt hd _)
    (Destructors.substLevels_levelEquiv
      (fun _ => Level.equivalence.symm (Level.ofNat_closedValue _))
      _)
    (Subst.LevelEquiv.refl _) fun _ => .plain

theorem HasEq.levelEquiv {sig : Signature} {ι : Interpretation} {v v' : Term 0 []} {R : TermRel}
    (hd : sig.Distinct) (hA : HasEq sig ι v R) (h : Term.LevelEquiv v v') : HasEq sig ι v' R :=
  match hA with
  | .univ n hn => .univ n ((levelRel_levelInvariant hd n).univ hn h)
  | .prop n b hn hR => .prop n b ((levelRel_levelInvariant hd n).prop hn h) hR

theorem HasRun.levelEquiv {sig : Signature} {ι : Interpretation} {P : Program} {v v' : Term 0 []}
    {R : RunRel} (hd : sig.Distinct) (hA : HasRun sig ι P v R) (h : Term.LevelEquiv v v') :
    HasRun sig ι P v' R :=
  match hA with
  | .univ n hn => .univ n ((levelRel_levelInvariant hd n).run hn h)
  | .prop n b hn hR => .prop n b ((levelRel_levelInvariant hd n).prop hn h) hR

theorem HasStruct.levelEquiv {sig : Signature} {ι : Interpretation} {v v' w w' : Term 0 []}
    (hd : sig.Distinct) (hv : Term.LevelEquiv v v') (hw : Term.LevelEquiv w w') :
    HasStruct sig ι v w → HasStruct sig ι v' w'
  | .univ n h => .univ n ((levelRel_levelInvariant hd n).struct h hv hw)
  | .prop n ⟨b₁, b₂, h₁, h₂, hb⟩ =>
    .prop n ⟨b₁, b₂, (levelRel_levelInvariant hd n).prop h₁ hv,
      (levelRel_levelInvariant hd n).prop h₂ hw, hb⟩

theorem HasEq.rel_levelEquiv {sig : Signature} {ι : Interpretation} {v : Term 0 []} {R : TermRel}
    {t u t' u' : Term 0 []} (hd : sig.Distinct) (hA : HasEq sig ι v R) (htu : R t u)
    (ht : Term.LevelEquiv t t') (hu : Term.LevelEquiv u u') : R t' u' :=
  match hA with
  | .univ n hn => (levelRel_levelInvariant hd n).rel hn htu ht hu
  | .prop _ _ _ hR => (hR t' u').2 ((hR t u).1 htu)

theorem IsProp.levelEquiv {sig : Signature} {ι : Interpretation} {v v' : Term 0 []}
    (hd : sig.Distinct) (hA : IsProp sig ι v) (h : Term.LevelEquiv v v') : IsProp sig ι v' :=
  let ⟨n, b, hn⟩ := hA
  ⟨n, b, (levelRel_levelInvariant hd n).prop hn h⟩

/-! ## Closed Judgments

No closed judgment tells apart two terms whose levels change for equal ones. -/

theorem ComputesToProp.levelEquiv {sig : Signature} {ι : Interpretation} {A A' : Term 0 []}
    (hd : sig.Distinct) (hA : ComputesToProp sig ι A) (h : Term.LevelEquiv A A') :
    ComputesToProp sig ι A' :=
  let ⟨_, hc, hp⟩ := hA
  let ⟨_, hc', h₀⟩ := hc.levelEquiv hd.interpret h
  ⟨_, hc', hp.levelEquiv hd h₀⟩

theorem ComputesToTypeOfSort.levelEquiv {sig : Signature} {ι : Interpretation} {A A' : Term 0 []}
    (hd : sig.Distinct) (hA : ComputesToTypeOfSort sig ι A) (h : Term.LevelEquiv A A') :
    ComputesToTypeOfSort sig ι A' :=
  let ⟨_, R, hc, hR⟩ := hA
  let ⟨_, hc', h₀⟩ := hc.levelEquiv hd.interpret h
  ⟨_, R, hc', hR.levelEquiv hd h₀⟩

theorem EqTypeClause.levelEquiv {sig : Signature} {ι : Interpretation} {A B A' B' : Term 0 []}
    (hd : sig.Distinct) (hAB : EqTypeClause sig ι A B) (hA : Term.LevelEquiv A A')
    (hB : Term.LevelEquiv B B') : EqTypeClause sig ι A' B' :=
  let ⟨_, _, hcA, hcB, h⟩ := hAB
  let ⟨_, hcA', hA₀⟩ := hcA.levelEquiv hd.interpret hA
  let ⟨_, hcB', hB₀⟩ := hcB.levelEquiv hd.interpret hB
  ⟨_, _, hcA', hcB', h.levelEquiv hd hA₀ hB₀⟩

theorem EqTermClause.levelEquiv {sig : Signature} {ι : Interpretation} {t u A t' u' A' : Term 0 []}
    (hd : sig.Distinct) (htu : EqTermClause sig ι t u A) (ht : Term.LevelEquiv t t')
    (hu : Term.LevelEquiv u u') (hA : Term.LevelEquiv A A') : EqTermClause sig ι t' u' A' := by
  refine ⟨fun hP' => ?_, fun hP' => ?_⟩
  · obtain ⟨_, _, _, R, hcA, hct, hcu, hR, hvw⟩ :=
      htu.1 fun hP => hP' (hP.levelEquiv hd hA)
    obtain ⟨_, hcA', hA₀⟩ := hcA.levelEquiv hd.interpret hA
    obtain ⟨_, hct', hv⟩ := hct.levelEquiv hd.interpret ht
    obtain ⟨_, hcu', hw⟩ := hcu.levelEquiv hd.interpret hu
    exact ⟨_, _, _, R, hcA', hct', hcu', hR.levelEquiv hd hA₀, hR.rel_levelEquiv hd hvw hv hw⟩
  · obtain ⟨_, R, hcA, hR, htu'⟩ := htu.2 (hP'.levelEquiv hd hA.symm)
    obtain ⟨_, hcA', hA₀⟩ := hcA.levelEquiv hd.interpret hA
    exact ⟨_, R, hcA', hR.levelEquiv hd hA₀, hR.rel_levelEquiv hd htu' ht hu⟩

theorem ValidEqType₀.levelEquiv {sig : Signature} {ι : Interpretation} {A B A' B' : Term 0 []}
    (hAB : ValidEqType₀ sig ι A B) (hA : Term.LevelEquiv A A') (hB : Term.LevelEquiv B B') :
    ValidEqType₀ sig ι A' B' :=
  ⟨hAB.1, hAB.2.levelEquiv hAB.1 hA hB⟩

theorem ValidEqTerm₀.levelEquiv {sig : Signature} {ι : Interpretation} {t u A t' u' A' : Term 0 []}
    (htu : ValidEqTerm₀ sig ι t u A) (ht : Term.LevelEquiv t t') (hu : Term.LevelEquiv u u')
    (hA : Term.LevelEquiv A A') : ValidEqTerm₀ sig ι t' u' A' :=
  ⟨⟨htu.1.1, htu.1.2.levelEquiv htu.1.1 hA⟩, htu.2.levelEquiv htu.1.1 ht hu hA⟩

/-! ## Contexts and Telescopes

The meaning of a type declaration gives the fields of its constructors in the context of its
parameters at the values of its levels, while an instance gives them at its own levels: two equal
substitutions of a context are equal substitutions of the context at levels of the same values, and
two closed telescopes equal in a sort stay so when their levels and that of the sort change for
equal ones. -/

/-- Two contexts whose types are equal up to their levels. -/
inductive Context.LevelEquiv {k : Nat} : {Γ : Scope} → Context k Γ → Context k Γ → Prop where
  /-- `ε`. -/
  | empty : Context.LevelEquiv .empty .empty
  /-- `Γ, x : A`. -/
  | var {Γ : Scope} {ctx₁ ctx₂ : Context k Γ} {A₁ A₂ : Term k Γ} (h : Context.LevelEquiv ctx₁ ctx₂)
      (hA : Term.LevelEquiv A₁ A₂) : Context.LevelEquiv (ctx₁.var A₁) (ctx₂.var A₂)
  /-- `Γ, X : (Θ ⊢ A ◀ ψ)`. -/
  | secondOrder {Γ : Scope} {ps : List Parameter} {ctx₁ ctx₂ : Context k Γ}
      {Θ₁ Θ₂ : Telescope k Γ ps} {A₁ A₂ : Term k (Γ.extend ps.length)}
      (ψ : ResultOwnership Grade ps.length)
      (h : Context.LevelEquiv ctx₁ ctx₂) (hΘ : Telescope.LevelEquiv Θ₁ Θ₂)
      (hA : Term.LevelEquiv A₁ A₂) :
      Context.LevelEquiv (ctx₁.secondOrder Θ₁ A₁ ψ) (ctx₂.secondOrder Θ₂ A₂ ψ)

theorem Context.substLevels_levelEquiv {k k' : Nat} {ls₁ ls₂ : Fin k → Level k'}
    (h : ∀ i, ls₁ i ≈ ls₂ i) : {Γ : Scope} → (ctx : Context k Γ) →
      Context.LevelEquiv (ctx.substLevels ls₁) (ctx.substLevels ls₂)
  | _, .empty => .empty
  | _, .var ctx A => .var (Context.substLevels_levelEquiv h ctx) (Term.substLevels_levelEquiv h A)
  | _, .secondOrder ctx Θ A ψ => .secondOrder ψ (Context.substLevels_levelEquiv h ctx)
      (Telescope.substLevels_levelEquiv h Θ) (Term.substLevels_levelEquiv h A)

theorem Context.LevelEquiv.symm {k : Nat} {Γ : Scope} {ctx₁ ctx₂ : Context k Γ} :
    Context.LevelEquiv ctx₁ ctx₂ → Context.LevelEquiv ctx₂ ctx₁
  | .empty => .empty
  | .var h hA => .var h.symm hA.symm
  | .secondOrder ψ h hΘ hA => .secondOrder ψ h.symm hΘ.symm hA.symm

theorem Context.LevelEquiv.append {k : Nat} : {Γ : Scope} → {ps : List Parameter} →
    {ctx₁ ctx₂ : Context k Γ} → {Θ₁ Θ₂ : Telescope k Γ ps} → Context.LevelEquiv ctx₁ ctx₂ →
      Telescope.LevelEquiv Θ₁ Θ₂ → Context.LevelEquiv (ctx₁.append Θ₁) (ctx₂.append Θ₂)
  | _, _, _, _, _, _, h, .nil => h
  | _, _, _, _, _, _, h, .cons _ _ hA hΘ => Context.LevelEquiv.append (Γ := .var :: _) (h.var hA) hΘ

theorem ValidEqTelescope₀.levelEquiv {sig : Signature} {ι : Interpretation} {κ κ' : Universe 0}
    (hq : κ.quality = κ'.quality) (hl : κ.level ≈ κ'.level) :
    {ps : List Parameter} → {Θ₁ Θ₂ Θ₁' Θ₂' : Telescope 0 [] ps} →
      ValidEqTelescope₀ sig ι κ Θ₁ Θ₂ → Telescope.LevelEquiv Θ₁ Θ₁' →
        Telescope.LevelEquiv Θ₂ Θ₂' → ValidEqTelescope₀ sig ι κ' Θ₁' Θ₂'
  | [], .nil, .nil, .nil, .nil, h, _, _ => by rw [ValidEqTelescope₀] at h ⊢; exact h
  | _ :: _, .cons .., .cons .., .cons .., .cons .., h, .cons _ _ hA₁ hΘ₁, .cons _ _ hA₂ hΘ₂ => by
    rw [ValidEqTelescope₀] at h ⊢
    obtain ⟨⟨κ₁, hκ, hA, hu⟩, hΘ⟩ := h
    refine ⟨⟨κ₁, ⟨hq ▸ hκ.1, fun ρ => (hl ρ) ▸ hκ.2 ρ⟩,
      hA.levelEquiv hA₁ hA₂ (Term.LevelEquiv.refl _), hu⟩, fun v₁ v₂ hv => ?_⟩
    exact ValidEqTelescope₀.levelEquiv hq hl
      (hΘ v₁ v₂ (hv.levelEquiv (Term.LevelEquiv.refl _) (Term.LevelEquiv.refl _) hA₁.symm))
      (hΘ₁.subst₀ (Subst₀.LevelEquiv.single (Term.LevelEquiv.refl _)))
      (hΘ₂.subst₀ (Subst₀.LevelEquiv.single (Term.LevelEquiv.refl _)))

theorem ValidEqTelescopeSorts₀.levelEquiv {sig : Signature} {ι : Interpretation}
    {κ κ' : Universe 0} (hκ : Universe.LevelEquiv κ κ') :
    {ps : List Parameter} → {Θ₁ Θ₂ Θ₁' Θ₂' : Telescope 0 [] ps} → {κs κs' : List (Universe 0)} →
      ValidEqTelescopeSorts₀ sig ι κ Θ₁ Θ₂ κs → Telescope.LevelEquiv Θ₁ Θ₁' →
        Telescope.LevelEquiv Θ₂ Θ₂' → Universe.ListEquiv κs κs' →
          ValidEqTelescopeSorts₀ sig ι κ' Θ₁' Θ₂' κs'
  | [], .nil, .nil, .nil, .nil, _, _, h, _, _, .nil => by
    rw [ValidEqTelescopeSorts₀] at h ⊢
    exact h
  | [], .nil, .nil, .nil, .nil, _, _, h, _, _, .cons _ _ _ => by
    rw [ValidEqTelescopeSorts₀] at h
    exact h.elim
  | _ :: _, .cons _ _ _ _, .cons _ _ _ _, .cons _ _ _ _, .cons _ _ _ _, _, _, h, _, _, .nil => by
    rw [ValidEqTelescopeSorts₀] at h
    exact h.elim
  | _ :: _, .cons _ _ _ _, .cons _ _ _ _, .cons _ _ _ _, .cons _ _ _ _, _, _, h, .cons _ _ hA₁ hΘ₁,
      .cons _ _ hA₂ hΘ₂, .cons _ hl hκs => by
    rw [ValidEqTelescopeSorts₀] at h ⊢
    obtain ⟨h₁, hA, hp, hΘ⟩ := h
    refine ⟨(Universe.LevelEquiv.of_level _ hl).bounded hκ h₁,
      hA.levelEquiv hA₁ hA₂ (.sort _ hl), hp, fun v₁ v₂ hv => ?_⟩
    exact ValidEqTelescopeSorts₀.levelEquiv hκ
      (hΘ v₁ v₂ (hv.levelEquiv (Term.LevelEquiv.refl _) (Term.LevelEquiv.refl _) hA₁.symm))
      (hΘ₁.subst₀ (Subst₀.LevelEquiv.single (Term.LevelEquiv.refl _)))
      (hΘ₂.subst₀ (Subst₀.LevelEquiv.single (Term.LevelEquiv.refl _))) hκs

end Sic.Core
