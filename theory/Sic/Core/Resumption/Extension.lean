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
    {ν : Nest Position} {T t w : Term k Γ} :
    Term.Resumed sig names r qs ls ps κ χ Ss gs ν T t w →
      Term.Resumed sig' names r qs ls ps κ χ Ss gs ν T t w
  | .plain => .plain
  | .block hT => .block hT
  | .next hI has => .next hI has
  | .codata h hI has hdir hpos hind hnest hgl hgs hgo hgt =>
    .codata ⟨hs _ h.1, h.2⟩ hI has hdir hpos hind hnest hgl hgs hgo
      fun c g hT hg => Term.Resumed.ofTypeDeclarations hs (hgt c g hT hg)
  | .data h hI has hpos hCl hC hul hus hut =>
    .data ⟨hs _ h.1, h.2⟩ hI has hpos hCl hC hul hus
      fun c ws hu => Terms.Resumed.ofTypeDeclarations hs (hut c ws hu)

/-- The terms that rebuild a constructor hold in every signature that has the type declarations of
the first. -/
theorem Terms.Resumed.ofTypeDeclarations
    (hs : ∀ decl, Entry.typeDeclaration decl ∈ sig → Entry.typeDeclaration decl ∈ sig')
    {names : List Name} {r : Grade} {qs : List Quality} {ls : List (Level k)} {ps : List Grade}
    {κ : Universe k} {nv : Nat} {μ : Nest Position} {Γ : Scope} {Ss : States k Γ}
    {gs : DestructorBranches k Γ}
    {ns : List (Nest Name)} {νs : List (Nest Position)} {As ts ys ws : Terms k Γ} :
    Terms.Resumed sig names r qs ls ps κ nv μ Ss gs ns νs As ts ys ws →
      Terms.Resumed sig' names r qs ls ps κ nv μ Ss gs ns νs As ts ys ws
  | .nil => .nil
  | .plain h => .plain (Terms.Resumed.ofTypeDeclarations hs h)
  | .positioned hν hw h =>
    .positioned hν (Term.Resumed.ofTypeDeclarations hs hw) (Terms.Resumed.ofTypeDeclarations hs h)
  | .recursive hΔ h => .recursive hΔ (Terms.Resumed.ofTypeDeclarations hs h)

end

end Sic.Core
