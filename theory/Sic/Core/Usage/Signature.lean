module

public import Sic.Core.Usage
import Sic.Core.Results.Extension
import Sic.Core.Syntax.Signature

/-!
# Usage Along the Signatures

This module proves that the judgments of usage of annex 17 of RFC 36 hold in every signature that
has more entries before theirs, all of distinct names.
The usage reads its signature by the entries that it has, the constants, the declared types, the
data types and the codata types, and by the resumed nestings of the results of a block, which the
last entry that declares the block gives, so that such a signature gives the same premises.

The judgment `⊢ Σ ▶` checks the body of each constant definition in the signature before it, while
the program of a signature erases it in the whole signature, which has more entries.
The proof is by mutual structural recursion on the derivations, in the clause `where` of the
theorem.

ADE have no signatures.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

/-- The judgments of usage hold in every signature that has more entries before theirs, all of
distinct names. -/
structure UsageStableUnderExtension : Prop where
  /-- A term uses its variables in the same way in a signature with more entries before theirs, all
  of distinct names.
  RFC: `\mathsf{ext}_{▶}.t` -/
  usage : ∀ {sig pre : Signature} {k : Nat} {Γ : Scope} {γ : GradeVector Γ.length} {m : Mode}
    {t : Term k Γ}, (pre ++ sig).Distinct → Usage sig γ m t → Usage (pre ++ sig) γ m t
  /-- Arguments of a telescope use their variables in the same way in a signature with more entries
  before theirs, all of distinct names.
  RFC: `\mathsf{ext}_{▶}.\bar t` -/
  usageArgs : ∀ {sig pre : Signature} {k : Nat} {Γ : Scope} {ps : List Parameter}
    {γ : GradeVector Γ.length} {m : Mode} {ts : Args k Γ ps},
    (pre ++ sig).Distinct → UsageArgs sig γ m ts → UsageArgs (pre ++ sig) γ m ts
  /-- Arguments of an instance use their variables in the same way in a signature with more entries
  before theirs, all of distinct names.
  RFC: `\mathsf{ext}_{▶}.\bar a` -/
  usageInstanceArgs : ∀ {sig pre : Signature} {k : Nat} {Γ Δ : Scope} {γ : GradeVector Γ.length}
    {m : Mode} {as : InstanceArgs k Γ Δ},
    (pre ++ sig).Distinct → UsageInstanceArgs sig γ m as → UsageInstanceArgs (pre ++ sig) γ m as
  /-- A telescope uses its variables in the same way in a signature with more entries before theirs,
  all of distinct names.
  RFC: `\mathsf{ext}_{▶}.\Theta` -/
  usageTelescope : ∀ {sig pre : Signature} {k : Nat} {Γ : Scope} {ps : List Parameter}
    {γ : GradeVector Γ.length} {m : Mode} {Θ : Telescope k Γ ps},
    (pre ++ sig).Distinct → UsageTelescope sig γ m Θ → UsageTelescope (pre ++ sig) γ m Θ

/-- The judgments of usage hold in every signature that has more entries before theirs, all of
distinct names.
RFC: `\mathsf{ext}_{▶}.t`
RFC: `\mathsf{ext}_{▶}.\bar t`
RFC: `\mathsf{ext}_{▶}.\bar a`
RFC: `\mathsf{ext}_{▶}.\Theta` -/
theorem usageStableUnderExtension : UsageStableUnderExtension :=
  ⟨usage, usageArgs, fun hs h => usageInstanceArgs hs h, usageTelescope⟩
where
  usage {sig pre : Signature} {k : Nat} {Γ : Scope} {γ : GradeVector Γ.length} {m : Mode}
      {t : Term k Γ} (hs : (pre ++ sig).Distinct) : Usage sig γ m t → Usage (pre ++ sig) γ m t
    | .var hts => .var (usageArgs hs hts)
    | .const h hm => .const (h.mono fun _ h => List.mem_append_right pre h) hm
    | .sort => .sort
    | .inst h has => .inst ⟨List.mem_append_right pre h.1, h.2⟩ (usageInstanceArgs hs has)
    | .ctor h hc hqp hts => .ctor ⟨List.mem_append_right pre h.1, h.2⟩ hc hqp (usageArgs hs hts)
    | .recursor h hqp hl hC ht hul hus hR hu hg hχ hδm hr hprop =>
      .recursor ⟨List.mem_append_right pre h.1, h.2⟩ hqp hl
        (fun j n C hC' => usage hs (hC j n C hC')) (usage hs ht) hul hus
        (fun i j T' con hi => (hR i j T' con hi).imp fun _ =>
          Terms.ResultTypes.ofTypeDeclarations (fun _ h => List.mem_append_right pre h))
        (fun i j T' con u hi hu' => usage hs (hu i j T' con u hi hu')) hg hχ hδm hr hprop
    | .obs h hqp hd ht hbs hm =>
      .obs ⟨List.mem_append_right pre h.1, h.2⟩ hqp hd (usage hs ht) (usageArgs hs hbs) hm
    | .corec h hqp hh hS hSu hss hgl hSl hSs hgs hgu hδ hδr hδm hdata =>
      .corec ⟨List.mem_append_right pre h.1, h.2⟩ hqp hh hS
        (fun j n ps'' S' hS' => usageTelescope hs (hSu j n ps'' S' hS'))
        (usageArgs hs hss) hgl hSl hSs hgs
        (fun i j T' d ps'' S' p q ς ps₁ Ξ Θ B ψ g hi hS' hd hg =>
          usage hs (hgu i j T' d ps'' S' p q ς ps₁ Ξ Θ B ψ g hi hS' hd hg)) hδ
        (fun i j T' d p q ς ps₁ Ξ Θ B ψ hi hd => by
          rw [hs.resumedNestAt_append h.1 (h.2.2 ▸ TypeDeclaration.codata_name_mem_names h.2.1)]
          exact hδr i j T' d p q ς ps₁ Ξ Θ B ψ hi hd) hδm
        (fun i j T' d p q ς ps₁ Ξ Θ B ψ hi hd => by
          rw [hs.resumedNestAt_append h.1 (h.2.2 ▸ TypeDeclaration.codata_name_mem_names h.2.1)]
          exact hdata i j T' d p q ς ps₁ Ξ Θ B ψ hi hd)
    | .equality hA ht hu => .equality (usage hs hA) (usage hs ht) (usage hs hu)
    | .reflProof hA ht => .reflProof (usage hs hA) (usage hs ht)
    | .transp hA ht₁ ht₂ hC ht hu =>
      .transp (usage hs hA) (usage hs ht₁) (usage hs ht₂) (usage hs hC) (usage hs ht) (usage hs hu)
    | .propExt hA hB ht hu => .propExt (usage hs hA) (usage hs hB) (usage hs ht) (usage hs hu)
    | .coind has ht₁ ht₂ hAs ht hgs =>
      .coind (usageInstanceArgs hs has) (usage hs ht₁) (usage hs ht₂)
        (fun j A hA => usage hs (hAs j A hA)) (usage hs ht)
        (fun i n m' a g hg => usage hs (hgs i n m' a g hg))
    | .sub h hle => .sub (usage hs h) hle
  usageArgs {sig pre : Signature} {k : Nat} {Γ : Scope} {ps : List Parameter}
      {γ : GradeVector Γ.length} {m : Mode} {ts : Args k Γ ps} (hs : (pre ++ sig).Distinct) :
      UsageArgs sig γ m ts → UsageArgs (pre ++ sig) γ m ts
    | .nil => .nil
    | .cons ht hts => .cons (usage hs ht) (usageArgs hs hts)
  usageInstanceArgs {sig pre : Signature} {k : Nat} {Γ : Scope} {γ : GradeVector Γ.length}
      {m : Mode} (hs : (pre ++ sig).Distinct) {Δ : Scope} {as : InstanceArgs k Γ Δ} :
      UsageInstanceArgs sig γ m as → UsageInstanceArgs (pre ++ sig) γ m as
    | .nil => .nil
    | .var has ha => .var (usageInstanceArgs hs has) (usage hs ha)
    | .secondOrder has hB =>
      .secondOrder (usageInstanceArgs hs has) (usage hs hB)
  usageTelescope {sig pre : Signature} {k : Nat} {Γ : Scope} {ps : List Parameter}
      {γ : GradeVector Γ.length} {m : Mode} {Θ : Telescope k Γ ps} (hs : (pre ++ sig).Distinct) :
      UsageTelescope sig γ m Θ → UsageTelescope (pre ++ sig) γ m Θ
    | .nil => .nil
    | .cons hA hΘ => .cons (usage hs hA) (usageTelescope hs hΘ)
    | .sub h hle => .sub (usageTelescope hs h) hle

theorem UsageSig.constantDefinition_usage {sig : Signature} (hu : UsageSig sig)
    (hds : sig.Distinct) {d : ConstantDefinition} (hd : .constantDefinition d ∈ sig)
    (ι : Instance d.sorts d.grades) : Usage sig 𝟘ᶜ d.mode (d.body ι) := by
  induction hu with
  | empty => exact nomatch hd
  | constantDefinition _ hb ih =>
    rcases List.mem_cons.1 hd with he | hd'
    · cases he
      exact usageStableUnderExtension.usage (pre := [_]) hds (hb ι)
    · exact usageStableUnderExtension.usage (pre := [_]) hds (ih hds.1 hd')
  | constantDeclaration _ ih | data _ _ _ ih | codata _ _ _ ih | lifting _ _ _ ih =>
    rcases List.mem_cons.1 hd with he | hd'
    · exact nomatch he
    · exact usageStableUnderExtension.usage (pre := [_]) hds (ih hds.1 hd')

end Sic.Core
