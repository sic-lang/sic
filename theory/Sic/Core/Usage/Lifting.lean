module

public import Sic.Core.Usage
import Sic.Core.Syntax.Signature
import Sic.Core.Usage.Erased
import Sic.Core.Usage.Inversion
import Sic.Core.Usage.Renaming

/-!
# Usage of the Liftings

This module proves that the lifting of a type or of the destructors of a codata type checked in the
mode `00ᵐ` is checked in this mode, when the motives and the observations that it is made of are.
The judgment `⊢ Σ ▶` of annex 17 of RFC 36 does not check the destructors of a lifting, whose
observations replace variables that the usage of the type lifted checks against other grades, but
the mode `00ᵐ` counts no use, so that it checks them as it does the destructors lifted.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {k : Nat} {sig : Signature} {v : Lifting.Variables}

/-- The motives that a lifting gives the types of the block are checked in the mode `00ᵐ`. -/
def Lifting.BlocksUsed (sig : Signature) {Γ' Γ : Scope} (ρ : Lifting k Γ' Γ) : Prop :=
  ∀ E b, ρ.block E = some b → Usage sig 𝟘ᶜ .zeroZero b.motive

theorem Lifting.BlocksUsed.lift {Γ' Γ : Scope} {e : Scope.Entry} {ρ : Lifting k Γ' Γ}
    (h : ρ.BlocksUsed sig) : (ρ.lift (e := e)).BlocksUsed sig := fun E b hE => by
  obtain ⟨b₀, hb₀, rfl⟩ := Option.map_eq_some_iff.1 hE
  exact (h E b₀ hb₀).zeroZero_rename _

theorem Lifting.BlocksUsed.liftN : (n : Nat) → {Γ' Γ : Scope} → {ρ : Lifting k Γ' Γ} →
    ρ.BlocksUsed sig → (ρ.liftN n).BlocksUsed sig
  | 0, _, _, _, h => h
  | n + 1, _, _, _, h => Lifting.BlocksUsed.liftN n h.lift

theorem Lifting.BlocksUsed.weaken {Γ' Γ : Scope} {e : Scope.Entry} {ρ : Lifting k Γ' Γ}
    (h : ρ.BlocksUsed sig) : (ρ.weaken (e := e)).BlocksUsed sig := fun E b hE => by
  obtain ⟨b₀, hb₀, rfl⟩ := Option.map_eq_some_iff.1 hE
  exact (h E b₀ hb₀).zeroZero_rename _

theorem UsageArgs.snoc {Γ : Scope} {p : Parameter} : {ps : List Parameter} → {ts : Args k Γ ps} →
    {t : Term k Γ} → UsageArgs sig 𝟘ᶜ .zeroZero ts → Usage sig 𝟘ᶜ .zeroZero t →
      UsageArgs sig 𝟘ᶜ .zeroZero (ts.snoc (p := p) t)
  | [], .nil, _, _, ht => .zeroZero_cons ht .nil
  | _ :: _, .cons _ _, _, hts, ht =>
    .zeroZero_cons (hts.get (j := 0) rfl)
      (UsageArgs.snoc (.of_get fun {_ _} h => hts.get (j := _ + 1) h) ht)

private theorem Usage.zeroZero_cast {Γ Γ' : Scope} (h : Γ = Γ') {t : Term k Γ}
    (ht : Usage sig 𝟘ᶜ .zeroZero t) : Usage sig 𝟘ᶜ .zeroZero (h ▸ t : Term k Γ') := by
  cases h
  exact ht

private theorem Usage.zeroZero_cast_extend {Γ : Scope} {n n' : Nat} (h : n = n')
    {t : Term k (Γ.extend n)} (ht : Usage sig 𝟘ᶜ .zeroZero t) :
    Usage sig 𝟘ᶜ .zeroZero (h ▸ t : Term k (Γ.extend n')) := by
  cases h
  exact ht

mutual

theorem Term.Lifts.zeroZero : {Γ' Γ : Scope} → {ρ : Lifting k Γ' Γ} → {n : Nest Name} →
    {u : Term k Γ'} → {A : Term k Γ} → {A' : Term k Γ'} → {m : Lifting.Result k} →
      Term.Lifts sig v ρ n u A A' m → ρ.BlocksUsed sig → Usage sig 𝟘ᶜ .zeroZero u →
        Usage sig 𝟘ᶜ .zeroZero A → Usage sig 𝟘ᶜ .zeroZero A'
  | _, _, _, _, _, _, _, _, .var _ _, _, hu, hA =>
    have ⟨_, _, hts⟩ := Usage.inv_var hA rfl
    (Usage.var ((hts.zeroZero.zeroZero_rename _).snoc hu)).zeroZero
  | _, _, _, _, _, _, _, _, .block (b := b) hE, hρ, hu, hA =>
    ((hρ _ _ hE).zeroZero_subst₀ (hu.zeroZero_rename _)).zeroZero_instantiate
      (((Usage.inv_inst hA rfl).split b.varying).2.zeroZero_rename _)
  | _, _, _, _, _, _, _, _, .inst (decl := decl) _ _ _ _ _ hasu has _ _ _ _ hL _, hρ, hu, hA => by
    have ⟨hasu', hasv⟩ := (Usage.inv_inst hA rfl).split decl.varying
    have has' := has.zeroZero hρ (hasu ▸ hasu')
    obtain rfl := has.scope_lifted
    exact .inst (Signature.hasCodataType_lifting hL).hasDeclaredType
      (has'.withVarying ((hasv.zeroZero_rename _).snocVarying hu))

theorem InstanceArgs.Lifts.zeroZero : {Γ' Γ : Scope} → {ρ : Lifting k Γ' Γ} →
    {ns : List (Nest Name)} → {Δ : Scope} → {as : InstanceArgs k Γ Δ} → {S : List Nat} →
      {ms : List (Lifting.Result k)} → {Δ' : Scope} → {as' : InstanceArgs k Γ' Δ'} →
        InstanceArgs.Lifts sig v ρ ns as S ms as' → ρ.BlocksUsed sig →
          UsageInstanceArgs sig 𝟘ᶜ .zeroZero as → UsageInstanceArgs sig 𝟘ᶜ .zeroZero as'
  | _, _, _, _, _, _, _, _, _, _, .nil, _, _ => .nil
  | _, _, _, _, _, _, _, _, _, _, .lifted has' hB, hρ, has =>
    have hB₀ := has.toSubst .zero
    .zeroZero_snoc (.zeroZero_snoc
      (has'.zeroZero hρ (.of_toSubst fun x => has.toSubst (.succ x))) (hB₀.zeroZero_rename _))
      (Usage.zeroZero_cast _
        (hB.zeroZero (hρ.liftN _).weaken (Usage.var (m := .zeroZero) .nil).zeroZero hB₀))
  | _, _, _, _, _, _, _, _, _, _, .absent has' _ _, hρ, has =>
    .zeroZero_snoc (has'.zeroZero hρ (.of_toSubst fun x => has.toSubst (.succ x)))
      ((has.toSubst .zero).zeroZero_rename _)

end

theorem UsageTelescope.zeroZero_scale (r : Grade) : {Γ : Scope} → {ps : List Parameter} →
    {Θ : Telescope k Γ ps} → UsageTelescope sig 𝟘ᶜ .zeroZero Θ →
      UsageTelescope sig 𝟘ᶜ .zeroZero (Θ.scale r)
  | _, _, .nil, _ => .nil
  | _, _, .cons .., h => .zeroZero_cons h.entries.1 (UsageTelescope.zeroZero_scale r h.entries.2)

/-- The destructors of a lifting are checked in the mode `00ᵐ` when those that it lifts are, as well
as the motives of the types of the block, the substitution of their scope and the observation `o d`
of the term lifted by each of them. -/
theorem Destructors.Lifts.zeroZero {Γ₀ : Scope} {κ : Universe k} {names : List Name}
    {o : Name → (ps : List Parameter) → Term k (Γ₀.extend ps.length)} :
    {Γ' : Scope} → {ρ : Lifting k Γ' Γ₀} → {Ξ : Scope} → {θ : Subst k Γ₀ Ξ} → {ns : List Name} →
      {ds : Destructors k Ξ ns} → {ns' : List Name} → {ds' : Destructors k Γ' ns'} →
      Destructors.Lifts sig v κ names o ρ @θ ds ds' → ρ.BlocksUsed sig →
      (∀ {e : Scope.Entry} (x : Var Ξ e), Usage sig 𝟘ᶜ .zeroZero (θ x)) →
      (∀ {d : Name} {p q ς : Grade} {ps : List Parameter} {Ξ' : Scope} {Θ : Telescope k Ξ' ps}
        {B : Term k (Ξ'.extend ps.length)} {ψ : ResultOwnership Grade ps.length},
        Destructors.Pos d p q ς ds Ξ' Θ B ψ →
          Usage sig 𝟘ᶜ .zeroZero (o d ps) ∧ UsageTelescope sig 𝟘ᶜ .zeroZero Θ ∧
            Usage sig 𝟘ᶜ .zeroZero B) →
      UsageDestructors sig 𝟘ᶜ .zeroZero ds'
  | _, _, _, _, _, _, _, _, .nil, _, _, _ => .nil
  | _, _, _, _, _, _, _, _, .lifted hB _ hds, hρ, hθ, hds₀ =>
    have ⟨ho, hΘ, hB₀⟩ := hds₀ .here
    .zeroZero_cons
      (.zeroZero_scale _
        (usageStableUnderRenaming.usageTelescope _ (hΘ.zeroZero_subst hθ)).zeroZero)
      (Usage.zeroZero_cast_extend _ (hB.zeroZero (hρ.liftN _) (ho.zeroZero_rename _)
        (hB₀.zeroZero_subst (Usage.zeroZero_liftN _ hθ))))
      (Destructors.Lifts.zeroZero hds hρ.weaken (fun
        | .zero => ho
        | .succ x => hθ x) fun h => hds₀ (.there h))
  | _, _, _, _, _, _, _, _, .absent _ _ hds, hρ, hθ, hds₀ =>
    Destructors.Lifts.zeroZero hds hρ (fun
      | .zero => (hds₀ .here).1
      | .succ x => hθ x) fun h => hds₀ (.there h)

end Sic.Core
