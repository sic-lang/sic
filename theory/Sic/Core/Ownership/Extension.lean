module

public import Sic.Core.Ownership
public import Sic.Core.Usage
import Sic.Core.Shape.Results.Extension
import Sic.Core.Syntax.Signature
import Sic.Core.Usage.Inversion
import Sic.Core.Usage.Signature

/-!
# Ownership in a Signature With More Entries

This module proves that the judgments of ownership of annex 18 of RFC 36 hold in every signature
that has more entries before theirs, all of distinct names, for the terms and the arguments that
have a usage in their own signature: the ownership reads its signature by the entries that it has,
the constants, the data types and the codata types, and by the shapes of the nested fields, which
the requirement `r̂` of the recursion of a recursor reads, so that such a signature gives the same
premises.
A signature with more entries may give a shape to a nested field that has none, whose lifting its
own signature does not declare, and the requirement of the recursion would then read more.
The usage excludes it: it asks that the fields of a recursor have recursive results, whose liftings
its signature declares.

The judgment `⊢ Σ ◀` checks the body of each constant definition in the signature before it, while
the program of a signature erases it in the whole signature, which has more entries.
The proof is by mutual structural recursion on the derivations of the ownership, in the clause
`where` of the theorem, and inverts the usage of each term.

ADE have no signatures, and no ownership.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

/-- The judgments of ownership hold in every signature that has more entries before theirs, all of
distinct names, for the terms and the arguments that have a usage in their own signature, in the
mode in which their ownership is checked. -/
structure OwnershipStableUnderExtension : Prop where
  /-- The value of a term that has a usage has the same ownership in a signature that has more
  entries before theirs, all of distinct names.
  RFC: `\mathsf{ext}_{◀}.t` -/
  ownership : ∀ {sig pre : Signature} {k : Nat} {Γ : Scope} {φ : Var Γ .var → Grade}
    {γ : GradeVector Γ.length} {m : Mode} {p : Grade} {t : Term k Γ}, (pre ++ sig).Distinct →
    Usage sig γ m t → Ownership sig φ m p t → Ownership (pre ++ sig) φ m p t
  /-- Arguments of a telescope that have a usage have the same ownerships in a signature that has
  more entries before theirs, all of distinct names.
  RFC: `\mathsf{ext}_{◀}.\bar t` -/
  ownershipArgs : ∀ {sig pre : Signature} {k : Nat} {Γ : Scope} {ps : List Parameter}
    {φ : Var Γ .var → Grade} {γ : GradeVector Γ.length} {m : Mode} {ts : Args k Γ ps}
    {os : List Grade}, (pre ++ sig).Distinct → UsageArgs sig γ m ts →
    OwnershipArgs sig φ m ts os → OwnershipArgs (pre ++ sig) φ m ts os

/-- The judgments of ownership hold in every signature that has more entries before theirs, all of
distinct names, for the terms and the arguments that have a usage in their own signature.
RFC: `\mathsf{ext}_{◀}.t`
RFC: `\mathsf{ext}_{◀}.\bar t` -/
theorem ownershipStableUnderExtension : OwnershipStableUnderExtension :=
  ⟨ownership, ownershipArgs⟩
where
  ownership {sig pre : Signature} {k : Nat} {Γ : Scope} {φ : Var Γ .var → Grade}
      {γ : GradeVector Γ.length} {m : Mode} {p : Grade} {t : Term k Γ}
      (hds : (pre ++ sig).Distinct) (hut : Usage sig γ m t) :
      Ownership sig φ m p t → Ownership (pre ++ sig) φ m p t
    | .var => .var
    | .secondOrder hts hp hf =>
      have ⟨_, _, huts⟩ := Usage.inv_var hut rfl
      .secondOrder (ownershipArgs hds huts hts) hp hf
    | .const h => .const (h.mono fun _ h => List.mem_append_right pre h)
    | .sort => .sort
    | .inst => .inst
    | .ctor h hc hqp hts =>
      have ⟨_, _, huts⟩ := Usage.inv_ctor (Signature.Distinct.suffix pre hds) h hc hqp hut rfl
      .ctor ⟨List.mem_append_right pre h.1, h.2⟩ hc hqp (ownershipArgs hds huts hts)
    | .recursor h hqp ht hul hus hu hu' hmeets => by
      obtain ⟨hI, _, _, _, _, _, -, -, hut, hR, huu, -⟩ :=
        Usage.inv_recursor (Signature.Distinct.suffix pre hds) h hut rfl
      have hshapes := fun c (ax : Grade → Multiplicity) =>
        (hR c).elim fun _ hRc => hRc.nestedShapes_append (md := m) (ax := ax) hds h.1
      have hreq := TypeDeclaration.recursionRequirement_append hshapes
      refine .recursor ⟨List.mem_append_right pre h.1, h.2⟩ hqp (ownership hds hut ht) hul hus
        (fun c u hget => ?_) (fun hN c u hget => ?_) (fun c ax hxs l σ hσ => ?_)
      · rw [hreq]
        exact ownership hds (huu c u hget) (hu c u hget)
      · rw [hreq]
        exact ownership hds (huu c u hget) (hu' hN c u hget)
      · rw [hreq]
        rw [hshapes] at hσ
        exact hmeets c ax hxs l σ hσ
    | .obs h hqp hd ht hbs hv hf hς =>
      have ⟨_, _, _, hut, hubs, _⟩ :=
        Usage.inv_obs (Signature.Distinct.suffix pre hds) h hqp hd hut rfl
      .obs ⟨List.mem_append_right pre h.1, h.2⟩ hqp hd (ownership hds hut ht)
        (ownershipArgs hds hubs hbs) hv hf hς
    | .corec h hqp hh hS hss hSl hSs hgl hgs hgo hgr =>
      have ⟨_, _, _, _, _, huss, hugu, _, _⟩ :=
        Usage.inv_corec (Signature.Distinct.suffix pre hds) h hqp hh hS hut rfl
      .corec ⟨List.mem_append_right pre h.1, h.2⟩ hqp hh hS (ownershipArgs hds huss hss) hSl hSs
        hgl hgs
        (fun c ps'' S' g hS' hg hB os' v hA hv =>
          ownership hds (hugu c ps'' S' g hS' hg) (hgo c ps'' S' g hS' hg hB os' v hA hv))
        (fun c ps'' S' g hS' hg hB os' hA =>
          ownership hds (hugu c ps'' S' g hS' hg) (hgr c ps'' S' g hS' hg hB os' hA))
    | .equality => .equality
    | .reflProof => .reflProof
    | .transp hu =>
      have ⟨_, _, _, _, _, _, _, huu⟩ := Usage.inv_transp hut rfl
      .transp (ownership hds huu hu)
    | .propExt => .propExt
    | .proj => .proj
    | .coind => .coind
    | .sub h hle => .sub (ownership hds hut h) hle
  ownershipArgs {sig pre : Signature} {k : Nat} {Γ : Scope} {ps : List Parameter}
      {φ : Var Γ .var → Grade} {γ : GradeVector Γ.length} {m : Mode} {ts : Args k Γ ps}
      {os : List Grade} (hds : (pre ++ sig).Distinct) (hut : UsageArgs sig γ m ts) :
      OwnershipArgs sig φ m ts os → OwnershipArgs (pre ++ sig) φ m ts os
    | .nil => .nil
    | .cons ht hr hts =>
      match hut with
      | .cons hut huts => .cons (ownership hds hut ht) hr (ownershipArgs hds huts hts)

theorem OwnershipSig.constantDefinition_ownership {sig : Signature} (hs : OwnershipSig sig)
    (hu : UsageSig sig) (hds : sig.Distinct) {d : ConstantDefinition}
    (hd : .constantDefinition d ∈ sig) (ι : Instance d.sorts d.grades) :
    Ownership sig (fun x : Var [] .var => nomatch x) d.mode d.ownership (d.body ι) := by
  induction hs with
  | empty => exact nomatch hd
  | constantDefinition _ ho ih =>
    cases hu with
    | constantDefinition hu hb =>
      rcases List.mem_cons.1 hd with he | hd'
      · cases he
        exact ownershipStableUnderExtension.ownership (pre := [_]) hds (hb ι) (ho ι)
      · exact ownershipStableUnderExtension.ownership (pre := [_]) hds
          (hu.constantDefinition_usage hds.1 hd' ι) (ih hu hds.1 hd')
  | constantDeclaration _ ih | data _ _ ih | codata _ _ _ ih =>
    rcases List.mem_cons.1 hd with he | hd'
    · exact nomatch he
    · exact ownershipStableUnderExtension.ownership (pre := [_]) hds
        (hu.tail.constantDefinition_usage hds.1 hd' ι) (ih hu.tail hds.1 hd')

end Sic.Core
