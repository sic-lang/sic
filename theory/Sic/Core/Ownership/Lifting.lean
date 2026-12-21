module

public import Sic.Core.Ownership
import Sic.Core.Lifting.Substitution

/-!
# Ownership of the Liftings

This module proves the ownership of the liftings of annex 13 of RFC 36, which annex 18 states: the
judgment `⊢ Σ ◀` holds of a signature followed by the lifting of a codata type.
The result of each destructor of a lifting has a constant ownership, the ownership of the recursive
result that it is the type of.
A result that is an instance of a declared type is the motive of the type lifted, which is the
lifting itself, or the lifting of another type, and both are of the ownership `11ᵖ` of a new value,
a corecursor.

ADE have no declared types, and no liftings.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {k : Nat} {sig : Signature} {v : Lifting.Variables}

theorem Term.blockName_cast {Γ : Scope} (names : List Name) {n m : Nat} (h : n = m)
    (B : Term k (Γ.extend n)) : (h ▸ B).blockName names = B.blockName names := by
  subst h
  rfl

/-- A type lifted that is an instance of a declared type is the type of a recursive result of the
ownership `11ᵖ`, when the motives of the types of the block are. -/
theorem Term.Lifts.ownership_of_blockName {Γ' Γ : Scope} {ρ : Lifting k Γ' Γ}
    (hb : ∀ E b, ρ.block E = some b → b.ownership = .linearLinear) {n : Nest Name}
    {u : Term k Γ'} {A : Term k Γ} {A' : Term k Γ'} {m : Lifting.Result k} {names : List Name}
    (h : Term.Lifts sig v ρ n u A A' m) (hA : A'.blockName names ≠ none) :
    m.ownership = .linearLinear := by
  cases h with
  | var => exact absurd rfl hA
  | block hD => exact hb _ _ hD
  | inst => rfl

/-- The result of each destructor of a lifting has a constant ownership, `11ᵖ` when it is an
instance of a declared type, when the motives of the types of the block are of this ownership. -/
theorem Destructors.Lifts.pos_ownership {Γ₀ : Scope} {κ : Universe k} {names : List Name}
    {o : Name → (ps : List Parameter) → Term k (Γ₀.extend ps.length)} (names' : List Name) :
    {Γ' : Scope} → {ρ : Lifting k Γ' Γ₀} → {Ξ₀ : Scope} → {θ : Subst k Γ₀ Ξ₀} → {ns : List Name} →
      {ds : Destructors k Ξ₀ ns} → {ns' : List Name} → {ds' : Destructors k Γ' ns'} →
      Destructors.Lifts sig v κ names o ρ @θ ds ds' →
      (∀ E b, ρ.block E = some b → b.ownership = .linearLinear) →
      ∀ {d : Name} {p q ς : Grade} {ps : List Parameter} {Ξ : Scope} {Θ : Telescope k Ξ ps}
        {B : Term k (Ξ.extend ps.length)} {ψ : ResultOwnership Grade ps.length},
        Destructors.Pos d p q ς ds' Ξ Θ B ψ →
        ∃ χ, ψ = ⟨some χ, fun _ => none⟩ ∧ (B.blockName names' ≠ none → χ = .linearLinear)
  | _, _, _, _, _, _, _, _, .nil, _ => fun hpos => nomatch hpos
  | _, ρ, _, _, _, _, _, _, .lifted (B' := B') (m := m) hB _ hds, hb => fun hpos => by
    cases hpos with
    | here =>
      refine ⟨m.ownership, rfl, fun hn => hB.ownership_of_blockName (names := names')
        (fun E b hE => ?_) (by rwa [Term.blockName_cast] at hn)⟩
      rw [Lifting.liftN_block] at hE
      obtain ⟨b₀, hb₀, rfl⟩ := Option.map_eq_some_iff.1 hE
      exact hb E b₀ hb₀
    | there hpos =>
      exact Destructors.Lifts.pos_ownership names' hds (fun E b hE => by
        obtain ⟨b₀, hb₀, rfl⟩ := Option.map_eq_some_iff.1 hE
        exact hb E b₀ hb₀) hpos
  | _, _, _, _, _, _, _, _, .absent _ _ hds, hb => Destructors.Lifts.pos_ownership names' hds hb

/-- The ownership of the lifting of a codata type.
RFC: `\mathsf{lift}_{◀}` -/
theorem OwnershipSig.lifting (hs : OwnershipSig sig) {decl : TypeDeclaration} {F : Name}
    {S : List Nat} {ns : List Name} {body : decl.LiftingBody S ns} (hl : decl.Lifts sig F S body) :
    OwnershipSig (.typeDeclaration (decl.lifting F S ns body) :: sig) := by
  refine .codata hs rfl fun ι T hT d p q ς ps Ξ Θ B ψ hpos hB => ?_
  cases List.mem_singleton.1 hT
  obtain ⟨_, -, -, hbody⟩ := hl
  obtain ⟨χ, hψ, hχ⟩ := (hbody ι).pos_ownership _ (fun E b hE => by
    simp only [TypeDeclaration.liftingScope] at hE
    split at hE
    · cases hE
      rfl
    · exact nomatch hE) hpos
  exact ⟨χ, hψ, fun _ => (hχ hB).symm ▸ rfl⟩

end Sic.Core
