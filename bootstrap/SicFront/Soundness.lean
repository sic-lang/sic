module

public import Sic.Core.Ownership
public import Sic.Core.Typing
public import Sic.Core.Usage
public import SicFront.Translation
public import SicFront.Typing
import SicFront.Soundness.Declaration
import SicFront.Soundness.Signature
import SicFront.Soundness.Term

/-!
# Soundness of the surface

This module proves that the core accepts the translation of every well-formed file: its signature is
well formed, well used and well owned when each item has the ownership `ωωᵖ`,
`File.WellFormed.core`.
The proof builds the derivations of the core item by item, from the typing rules of the surface.
-/

@[expose] public section

namespace SicFront

open Sic.Core Sic.Grading

/-- The entry of a well-formed item, at the ownership `ωωᵖ`, extends the signature of the
well-formed file above it into a signature that is well formed, well used and well owned. -/
theorem Item.WellFormed.core {pre : File} {os : List Grade} {item : Item}
    (hos : os.length = pre.length) (hpre : pre.WellFormed) (h : item.WellFormed pre)
    (hw : WfSig (pre.signature os)) (hu : UsageSig (pre.signature os))
    (ho : OwnershipSig (pre.signature os)) :
    WfSig (item.entry pre .unrestrictedUnrestricted :: pre.signature os) ∧
      UsageSig (item.entry pre .unrestrictedUnrestricted :: pre.signature os) ∧
      OwnershipSig (item.entry pre .unrestrictedUnrestricted :: pre.signature os) := by
  have hfresh := File.fresh hos fun hn =>
    h.1 item.name List.mem_cons_self (List.mem_append_right _ hn)
  by_cases hd : item.IsDeclaration
  · rw [Item.entry, ite_eq_left hd]
    refine Item.wellFormed_typeDeclaration_cons hw hu ho ?_ hfresh
    have hc : (item.constructors.map (·.name.bytes)).Nodup := by
      simpa [Item.names, Function.comp_def] using (List.nodup_cons.1 h.2.1).2
    rw [List.Nodup, List.pairwise_map] at hc ⊢
    exact hc.imp fun hne he => hne (congrArg Name.bytes (Name.toCore_injective he))
  · rw [Item.entry, ite_eq_right hd]
    obtain ⟨-, hA, ht⟩ := h.of_definition hd
    have ht' := ht.hasType_toCore hos hw hpre
    rw [← hA.toCore_eq] at ht'
    exact ⟨.constantDefinition (.intro (fun _ => hA.hasType_toCore hos hw) fun _ => ht') hfresh
        fun _ _ h => (nomatch h),
      .constantDefinition hu fun _ => ht.usage_toCore hos,
      .constantDefinition ho fun _ => ht.ownership_toCore hos⟩

/-- The signature of a well-formed file whose items have the ownership `ωωᵖ` is well formed, well
used and well owned. -/
theorem File.WellFormed.core {file : File} (h : file.WellFormed) :
    WfSig (file.signature (file.map fun _ => .unrestrictedUnrestricted)) ∧
      UsageSig (file.signature (file.map fun _ => .unrestrictedUnrestricted)) ∧
      OwnershipSig (file.signature (file.map fun _ => .unrestrictedUnrestricted)) := by
  suffices ∀ n ≤ file.length,
      let sig := File.signature (file.take n) ((file.take n).map fun _ => .unrestrictedUnrestricted)
      WfSig sig ∧ UsageSig sig ∧ OwnershipSig sig by
    simpa using this _ (Nat.le_refl _)
  intro n hn
  induction n with
  | zero => exact ⟨.empty, .empty, .empty⟩
  | succ n ih =>
    obtain ⟨hw, hu, ho⟩ := ih (Nat.le_of_succ_le hn)
    rw [List.take_succ_eq_append_getElem hn, List.map_append, List.map_singleton,
      File.signature_append _ _ (List.length_map _)]
    exact (h n hn).core (List.length_map _) (h.take n) hw hu ho

end SicFront
