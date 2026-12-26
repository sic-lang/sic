module

public import Sic.Core.Usage
import Sic.Core.Results.Substitution
import Sic.Core.Substitution.Levels

/-!
# Instantiation of the Levels of the Usage

This module proves that the judgments of usage of annex 17 of RFC 36 are stable under the
instantiation of the levels: the usage reads no level, so that a term whose level variables are
replaced by levels uses the variables of its scope as before.
The proof is by mutual structural recursion on the derivations, in the clause `where` of the
theorem.

ADE have levels as terms of the type theory, which their substitutions replace as the others.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

/-- The judgments of usage are stable under the instantiation of the levels. -/
structure UsageStableUnderLevels : Prop where
  /-- A term, its level variables replaced, uses the variables as it did. -/
  usage : ∀ {sig : Signature} {k k' : Nat} {Γ : Scope} {γ : GradeVector Γ.length} {m : Mode}
    {t : Term k Γ} (ls' : Fin k → Level k'), Usage sig γ m t → Usage sig γ m (t.substLevels ls')
  /-- Arguments of a telescope, their level variables replaced, use the variables as they did. -/
  usageArgs : ∀ {sig : Signature} {k k' : Nat} {Γ : Scope} {ps : List Parameter}
    {γ : GradeVector Γ.length} {m : Mode} {ts : Args k Γ ps} (ls' : Fin k → Level k'),
    UsageArgs sig γ m ts → UsageArgs sig γ m (ts.substLevels ls')
  /-- Arguments of an instance, their level variables replaced, use the variables as they did. -/
  usageInstanceArgs : ∀ {sig : Signature} {k k' : Nat} {Γ Δ : Scope} {γ : GradeVector Γ.length}
    {m : Mode} {as : InstanceArgs k Γ Δ} (ls' : Fin k → Level k'),
    UsageInstanceArgs sig γ m as → UsageInstanceArgs sig γ m (as.substLevels ls')
  /-- A telescope, its level variables replaced, uses the variables as it did. -/
  usageTelescope : ∀ {sig : Signature} {k k' : Nat} {Γ : Scope} {ps : List Parameter}
    {γ : GradeVector Γ.length} {m : Mode} {Θ : Telescope k Γ ps} (ls' : Fin k → Level k'),
    UsageTelescope sig γ m Θ → UsageTelescope sig γ m (Θ.substLevels ls')

/-- The judgments of usage are stable under the instantiation of the levels. -/
theorem usageStableUnderLevels : UsageStableUnderLevels :=
  ⟨usage, usageArgs, fun ls' h => usageInstanceArgs ls' h, usageTelescope⟩
where
  usage {sig : Signature} {k k' : Nat} {Γ : Scope} {γ : GradeVector Γ.length} {m : Mode}
      {t : Term k Γ} (ls' : Fin k → Level k') :
      Usage sig γ m t → Usage sig γ m (t.substLevels ls')
    | .var hts => .var (usageArgs ls' hts)
    | .const h hm => .const h hm
    | .sort => .sort
    | .inst h has => .inst h (usageInstanceArgs ls' has)
    | .ctor h hc hqp hts => by
      rw [Term.ctor_substLevels]
      exact .ctor h hc hqp (usageArgs ls' hts)
    | .recursor (δs := δs) (gs := gs) (us := us) h hI hC ht hul hus hR hu hg hχ hδm hr hprop => by
      refine .recursor (δs := δs) (gs := gs) h (hI.substLevels ls') ?_ (usage ls' ht)
        ((Branches.length_substLevels _ us).trans hul) ?_ (fun c => ?_) ?_
        (by simp only [Branches.grades_substLevels]; exact hg)
        (by simp only [Branches.grades_substLevels]; exact hχ) hδm hr hprop
      · intro j n C hC'
        obtain ⟨C₀, hC₀, rfl⟩ := Motives.get_substLevels _ hC'
        exact usage ls' (hC j n C₀ hC₀)
      · intro c
        obtain ⟨u, hu'⟩ := hus c
        exact ⟨_, Branches.get_substLevels_of _ hu'⟩
      · obtain ⟨R, hR'⟩ := hR c
        exact ⟨_, hR'.substLevels_motivesLifting (fun _ h => h) ls'⟩
      · intro c u hu'
        obtain ⟨u₀, hu₀, rfl⟩ := Branches.get_substLevels _ hu'
        rw [Branches.grades_substLevels]
        exact usage ls' (hu c u₀ hu₀)
    | .obs h hqp hd ht hbs hm => by
      rw [Term.obs_substLevels]
      exact .obs h hqp hd (usage ls' ht) (usageArgs ls' hbs) hm
    | .corec (Ss := Ss) (gs := gs) (δs := δs) h hqp hh hS hSu hss hgl hSl hSs hgs hgu hδ hδr
        hδm => by
      rw [Term.corec_substLevels]
      refine .corec (δs := δs) h hqp hh (States.get_substLevels_of _ hS) ?_ (usageArgs ls' hss)
        ((DestructorBranches.length_substLevels _ gs).trans hgl)
        ((States.length_substLevels _ Ss).trans hSl) ?_ ?_ ?_ hδ hδr hδm
      · intro j n ps'' S' hS'
        obtain ⟨S₀, hS₀, rfl⟩ := States.get_substLevels _ hS'
        exact usageTelescope ls' (hSu j n ps'' S₀ hS₀)
      · intro j T' hj
        obtain ⟨ps'', S', hS'⟩ := hSs j T' hj
        exact ⟨ps'', _, States.get_substLevels_of _ hS'⟩
      · intro c ps'' S' hS'
        obtain ⟨S₀, hS₀, rfl⟩ := States.get_substLevels _ hS'
        obtain ⟨g, hg⟩ := hgs c ps'' S₀ hS₀
        exact ⟨_, DestructorBranches.get_substLevels_of _ hg⟩
      · intro c ps'' S' g hS' hg
        obtain ⟨S₀, hS₀, rfl⟩ := States.get_substLevels _ hS'
        obtain ⟨g₀, hg₀, rfl⟩ := DestructorBranches.get_substLevels _ hg
        exact usage ls' (hgu c ps'' S₀ g₀ hS₀ hg₀)
    | .equality hA ht hu => .equality (usage ls' hA) (usage ls' ht) (usage ls' hu)
    | .reflProof hA ht => .reflProof (usage ls' hA) (usage ls' ht)
    | .transp hA ht₁ ht₂ hC ht hu =>
      .transp (usage ls' hA) (usage ls' ht₁) (usage ls' ht₂) (usage ls' hC) (usage ls' ht)
        (usage ls' hu)
    | .propExt hA hB ht hu =>
      .propExt (usage ls' hA) (usage ls' hB) (usage ls' ht) (usage ls' hu)
    | .proj hT₁ hT₂ ht hts => by
      refine .proj (usage ls' hT₁) (usage ls' hT₂) (usage ls' ht) fun j u hu => ?_
      obtain ⟨u₀, hu₀, rfl⟩ := Terms.get_substLevels _ hu
      exact usage ls' (hts j u₀ hu₀)
    | .coind has ht₁ ht₂ hAs ht hgs => by
      refine .coind (usageInstanceArgs ls' has) (usage ls' ht₁) (usage ls' ht₂) (fun j A hA' => ?_)
        (usage ls' ht) (fun i n m' a g hg => ?_)
      · obtain ⟨A₀, hA₀, rfl⟩ := Terms.get_substLevels _ hA'
        exact usage ls' (hAs j A₀ hA₀)
      · obtain ⟨g₀, hg₀, rfl⟩ := DestructorBranches.get_substLevels _ hg
        exact usage ls' (hgs i n m' a g₀ hg₀)
    | .sub h hle => .sub (usage ls' h) hle
  usageArgs {sig : Signature} {k k' : Nat} {Γ : Scope} {ps : List Parameter}
      {γ : GradeVector Γ.length} {m : Mode} {ts : Args k Γ ps} (ls' : Fin k → Level k') :
      UsageArgs sig γ m ts → UsageArgs sig γ m (ts.substLevels ls')
    | .nil => .nil
    | .cons ht hts => .cons (usage ls' ht) (usageArgs ls' hts)
  usageInstanceArgs {sig : Signature} {k k' : Nat} {Γ : Scope} {γ : GradeVector Γ.length}
      {m : Mode} (ls' : Fin k → Level k') {Δ : Scope} {as : InstanceArgs k Γ Δ} :
      UsageInstanceArgs sig γ m as → UsageInstanceArgs sig γ m (as.substLevels ls')
    | .nil => .nil
    | .var has ha => .var (usageInstanceArgs ls' has) (usage ls' ha)
    | .secondOrder has hB => .secondOrder (usageInstanceArgs ls' has) (usage ls' hB)
  usageTelescope {sig : Signature} {k k' : Nat} {Γ : Scope} {ps : List Parameter}
      {γ : GradeVector Γ.length} {m : Mode} {Θ : Telescope k Γ ps} (ls' : Fin k → Level k') :
      UsageTelescope sig γ m Θ → UsageTelescope sig γ m (Θ.substLevels ls')
    | .nil => .nil
    | .cons hA hΘ => .cons (usage ls' hA) (usageTelescope ls' hΘ)
    | .sub h hle => .sub (usageTelescope ls' h) hle

end Sic.Core
