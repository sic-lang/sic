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

/-- The resumption holds in every signature that has the type declarations of the first. -/
theorem Term.Resumed.ofTypeDeclarations
    (hs : ∀ decl, Entry.typeDeclaration decl ∈ sig → Entry.typeDeclaration decl ∈ sig')
    {names : List Name} {r : Grade} {qs : List Quality} {ls : List (Level k)} {ps : List Grade}
    {κ : Universe k} {χ : Grade} {Γ : Scope} {Ss : States k Γ} {gs : DestructorBranches k Γ}
    {ν : Nest Name} {T t w : Term k Γ} (h : Term.Resumed sig names r qs ls ps κ χ Ss gs ν T t w) :
    Term.Resumed sig' names r qs ls ps κ χ Ss gs ν T t w := by
  induction h with
  | plain => exact .plain
  | block hT => exact .block hT
  | codata h hqp hl has hpos hgl hgo hgs _ ih =>
    exact .codata ⟨hs _ h.1, h.2⟩ hqp hl has hpos hgl hgo hgs ih

end Sic.Core
