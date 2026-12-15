module

public import Sic.Core.Resumption

/-!
# Resumption Along the Signatures

This module states that the resumption holds in every signature that has the type declarations of
its own: it reads its signature only by the declaration of the codata type of an instance.

ADE have no declared types, and no corecursor.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {k : Nat} {sig sig' : Signature}

mutual

/-- The resumption holds in every signature that has the type declarations of the first. -/
theorem Term.Resumed.ofTypeDeclarations
    (hs : ∀ decl, Entry.typeDeclaration decl ∈ sig → Entry.typeDeclaration decl ∈ sig')
    {names : List Name} {r : Grade} {qs : List Quality} {ls : List (Level k)} {ps : List Grade}
    {κ : Universe k} {χ : Grade} {Γ : Scope} {Ss : States k Γ} {gs : DestructorBranches k Γ}
    {ν : Nest Name} {T t w : Term k Γ} :
    Term.Resumed sig names r qs ls ps κ χ Ss gs ν T t w →
      Term.Resumed sig' names r qs ls ps κ χ Ss gs ν T t w
  | .plain => .plain
  | .block hT => .block hT
  | .codata h hqp hl has hpos hgl hgo hgs hgt =>
    .codata ⟨hs _ h.1, h.2⟩ hqp hl has hpos hgl hgo hgs
      fun i j d p q ς ps₁ Ξ Θ B ψ g hi hd hg =>
        Term.Resumed.ofTypeDeclarations hs (hgt i j d p q ς ps₁ Ξ Θ B ψ g hi hd hg)
  | .data h hqp hl has hpos hCl hC hul hus hut =>
    .data ⟨hs _ h.1, h.2⟩ hqp hl has hpos hCl hC hul hus
      fun i j T' con ws hi hu => Terms.Resumed.ofTypeDeclarations hs (hut i j T' con ws hi hu)

/-- The terms that rebuild a constructor hold in every signature that has the type declarations of
the first. -/
theorem Terms.Resumed.ofTypeDeclarations
    (hs : ∀ decl, Entry.typeDeclaration decl ∈ sig → Entry.typeDeclaration decl ∈ sig')
    {names : List Name} {r : Grade} {qs : List Quality} {ls : List (Level k)} {ps : List Grade}
    {κ : Universe k} {nv : Nat} {μ : Nest Name} {Γ : Scope} {Ss : States k Γ}
    {gs : DestructorBranches k Γ}
    {ns νs : List (Nest Name)} {As ts ys ws : Terms k Γ} :
    Terms.Resumed sig names r qs ls ps κ nv μ Ss gs ns νs As ts ys ws →
      Terms.Resumed sig' names r qs ls ps κ nv μ Ss gs ns νs As ts ys ws
  | .nil => .nil
  | .plain h => .plain (Terms.Resumed.ofTypeDeclarations hs h)
  | .positioned hν hw h =>
    .positioned hν (Term.Resumed.ofTypeDeclarations hs hw) (Terms.Resumed.ofTypeDeclarations hs h)
  | .recursive hΔ h => .recursive hΔ (Terms.Resumed.ofTypeDeclarations hs h)

end

end Sic.Core
