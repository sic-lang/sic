module

public import Sic.Core.Ownership
import Sic.Core.Shape.Results.Extension
import Sic.Core.Syntax.Signature

/-!
# Ownership in a Signature With More Entries

This module proves that the judgments of ownership of annex 18 of RFC 36 hold in every signature
that has more entries before theirs, all of distinct names: the ownership reads its signature by the
entries that it has, the constants, the data types and the codata types, and by the shapes of the
nested fields, which the requirement `r̂` of the recursion of a recursor reads, so that such a
signature gives the same premises.

The judgment `⊢ Σ ◀` checks the body of each constant definition in the signature before it, while
the program of a signature erases it in the whole signature, which has more entries.
The proof is by mutual structural recursion on the derivations, in the clause `where` of the
theorem.

ADE have no signatures, and no ownership.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

/-- The judgments of ownership hold in every signature that has more entries before theirs, all of
distinct names. -/
structure OwnershipStableUnderExtension : Prop where
  /-- The value of a term has the same ownership in a signature that has more entries before theirs,
  all of distinct names.
  RFC: `\mathsf{ext}_{◀}.t` -/
  ownership : ∀ {sig pre : Signature} {k : Nat} {Γ : Scope} {φ : Var Γ .var → Grade} {m : Mode}
    {p : Grade} {t : Term k Γ}, (pre ++ sig).Distinct → Ownership sig φ m p t →
      Ownership (pre ++ sig) φ m p t
  /-- Arguments of a telescope have the same ownerships in a signature that has more entries before
  theirs, all of distinct names.
  RFC: `\mathsf{ext}_{◀}.\bar t` -/
  ownershipArgs : ∀ {sig pre : Signature} {k : Nat} {Γ : Scope} {ps : List Parameter}
    {φ : Var Γ .var → Grade} {m : Mode} {ts : Args k Γ ps} {os : List Grade},
    (pre ++ sig).Distinct → OwnershipArgs sig φ m ts os → OwnershipArgs (pre ++ sig) φ m ts os

/-- The judgments of ownership hold in every signature that has more entries before theirs, all of
distinct names.
RFC: `\mathsf{ext}_{◀}.t`
RFC: `\mathsf{ext}_{◀}.\bar t` -/
theorem ownershipStableUnderExtension : OwnershipStableUnderExtension :=
  ⟨ownership, ownershipArgs⟩
where
  ownership {sig pre : Signature} {k : Nat} {Γ : Scope} {φ : Var Γ .var → Grade} {m : Mode}
      {p : Grade} {t : Term k Γ} (hds : (pre ++ sig).Distinct) :
      Ownership sig φ m p t → Ownership (pre ++ sig) φ m p t
    | .var => .var
    | .secondOrder hts hp hf => .secondOrder (ownershipArgs hds hts) hp hf
    | .const h => .const (h.mono fun _ h => List.mem_append_right pre h)
    | .sort => .sort
    | .inst => .inst
    | .ctor h hc hqp hts =>
      .ctor ⟨List.mem_append_right pre h.1, h.2⟩ hc hqp (ownershipArgs hds hts)
    | .recursor h hqp ht hns hul hus hu hu' hmeets =>
      .recursor ⟨List.mem_append_right pre h.1, h.2⟩ hqp (ownership hds ht)
        (hns.append hds h.1) hul hus
        (fun c u hget => by
          rw [TypeDeclaration.recursionRequirement_append hds h.1 hns]
          exact ownership hds (hu c u hget))
        (fun hN c u hget => by
          rw [TypeDeclaration.recursionRequirement_append hds h.1 hns]
          exact ownership hds (hu' hN c u hget))
        (fun c ax hxs l σ hσ => by
          rw [TypeDeclaration.recursionRequirement_append hds h.1 hns]
          rw [Constructor.nestedShapes_append hds h.1 _ _ _ (hns c ax hxs)] at hσ
          exact hmeets c ax hxs l σ hσ)
    | .obs h hqp hd ht hbs hv hf hς =>
      .obs ⟨List.mem_append_right pre h.1, h.2⟩ hqp hd (ownership hds ht) (ownershipArgs hds hbs)
        hv hf hς
    | .corec h hqp hh hS hss hSl hSs hgl hgs hgo hgr =>
      .corec ⟨List.mem_append_right pre h.1, h.2⟩ hqp hh hS (ownershipArgs hds hss) hSl hSs hgl
        hgs
        (fun c ps'' S' g hS' hg hB os' v hA hv =>
          ownership hds (hgo c ps'' S' g hS' hg hB os' v hA hv))
        (fun c ps'' S' g hS' hg hB os' hA => ownership hds (hgr c ps'' S' g hS' hg hB os' hA))
    | .equality => .equality
    | .reflProof => .reflProof
    | .transp hu => .transp (ownership hds hu)
    | .propExt => .propExt
    | .proj => .proj
    | .coind => .coind
    | .sub h hle => .sub (ownership hds h) hle
  ownershipArgs {sig pre : Signature} {k : Nat} {Γ : Scope} {ps : List Parameter}
      {φ : Var Γ .var → Grade} {m : Mode} {ts : Args k Γ ps} {os : List Grade}
      (hds : (pre ++ sig).Distinct) :
      OwnershipArgs sig φ m ts os → OwnershipArgs (pre ++ sig) φ m ts os
    | .nil => .nil
    | .cons ht hr hts => .cons (ownership hds ht) hr (ownershipArgs hds hts)

theorem OwnershipSig.constantDefinition_ownership {sig : Signature} (hs : OwnershipSig sig)
    (hds : sig.Distinct) {d : ConstantDefinition} (hd : .constantDefinition d ∈ sig)
    (ι : Instance d.sorts d.grades) :
    Ownership sig (fun x : Var [] .var => nomatch x) d.mode d.ownership (d.body ι) := by
  induction hs with
  | empty => exact nomatch hd
  | constantDefinition _ ho ih =>
    rcases List.mem_cons.1 hd with he | hd'
    · cases he
      exact ownershipStableUnderExtension.ownership (pre := [_]) hds (ho ι)
    · exact ownershipStableUnderExtension.ownership (pre := [_]) hds (ih hds.1 hd')
  | constantDeclaration _ ih | data _ _ ih | codata _ _ _ ih =>
    rcases List.mem_cons.1 hd with he | hd'
    · exact nomatch he
    · exact ownershipStableUnderExtension.ownership (pre := [_]) hds (ih hds.1 hd')

end Sic.Core
