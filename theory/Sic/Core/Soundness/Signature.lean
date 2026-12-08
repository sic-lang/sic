module

public import Sic.Core.Meaning
import Sic.Core.Meaning.Judgments

/-!
# Entries of the Signature

This module defines when a signature `Σ'` gives the entries of a signature `Σ` their meaning, and
states that a meaningful signature gives its own entries theirs.
The soundness of the rules `(f)`, `(δ)`, `(f_≡)`, `(D)` and `(D_≡)` reads an entry of the signature
`Σ` of their typing, while their meaning is in a signature `Σ'` that holds the entries of `Σ`,
gives each of them its meaning and checks the type of each constant in the sort that its entry
records.
The judgments typed in `Σ` are proved meaningful in every such `Σ'`, so that each entry of a
well-formed signature, typed in the signature before it, is meaningful in the whole signature.

The meaning is not proved in the signature before the entry and then extended.
A type declaration quantifies over the closed terms of its fields, which a larger signature may add,
so that a type meaningful in a signature need not be in a larger one, while the typing ensures that
it is.

ADE extend the typed judgments and the typed reductions along a well-formed extension of their
context of definitions, [`» ∇′ ⊇ ∇`][ADE], on which their logical relation is defined.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

/-- The type of each constant of the entry is a type of the sort that the entry records, at each
instance of its sort and grade variables; a type declaration has no constant. -/
def Entry.ValidSort (sig : Signature) (ι : Interpretation) : Entry → Prop
  | .constantDefinition d => ∀ inst, ValidTerm sig ι .empty (d.type inst) (.sort (d.sort inst))
  | .constantDeclaration c => ∀ inst, ValidTerm sig ι .empty (c.type inst) (.sort (c.sort inst))
  | .typeDeclaration _ => True

/-- The signature `Σ` holds each entry of the signature `Σ_T`, gives it its meaning and checks the
type of each constant in the sort that its entry records, so that the judgments typed in `Σ_T` are
meaningful in `Σ`. -/
def Signature.ValidEntries (ι : Interpretation) (sig sigT : Signature) : Prop :=
  ∀ e ∈ sigT, e ∈ sig ∧ ValidEntry sig ι e ∧ e.ValidSort sig ι

theorem Signature.ValidEntries.hasConstant {ι : Interpretation} {sig sigT : Signature}
    (h : sig.ValidEntries ι sigT) {f : Name} {j k' g : Nat} {m : Mode} {p : Grade}
    {A : Instance j g → Term k' []} {κ : Instance j g → Universe k'} :
    sigT.HasConstant f j k' g m p A κ →
      ∃ b : Instance j g → Term k' [],
        (∀ (qs : List Quality) (ls : List (Level 0)) (ps : List Grade)
            (hqp : Instance.AsMany j g qs ps) (hl : ls.length = k'),
          Red (sig.interpret ι) (Term.const (Γ := []) f qs ls ps)
            (Signature.instanceType b hqp.inst (ls.getFin hl))) ∧
        ∀ inst ρ, ValidTerm₀ sig ι ((b inst).atLevels ρ) ((A inst).atLevels ρ)
  | .constantDefinition (d := d) hd =>
    have ⟨hmem, hv, _⟩ := h _ hd
    ⟨d.body, fun _ _ _ hqp hl =>
      .delta (List.mem_map_of_mem (f := Entry.interpret ι) hmem) hqp hl,
      ValidConstantDefinition.iff.1 hv⟩
  | .constantDeclaration (c := c) hc =>
    have ⟨hmem, hv, _⟩ := h _ hc
    ⟨ι c, fun _ _ _ hqp hl =>
      .delta (d := ⟨c.name, c.sorts, c.levels, c.grades, c.mode, c.ownership, c.type, c.sort, ι c⟩)
        (List.mem_map_of_mem (f := Entry.interpret ι) hmem) hqp hl,
      ValidConstantDeclaration.iff.1 hv⟩

theorem Signature.ValidEntries.hasDataType {ι : Interpretation} {sig sigT : Signature}
    (h : sig.ValidEntries ι sigT) {D : Name} {decl : TypeDeclaration}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} :
    sigT.HasDataType D decl T → sig.HasDataType D decl T ∧ ValidTypeDeclaration sig ι decl
  | ⟨hd, hT, hn⟩ => have ⟨hm, hv, _⟩ := h _ hd; ⟨⟨hm, hT, hn⟩, hv⟩

theorem Signature.ValidEntries.hasCodataType {ι : Interpretation} {sig sigT : Signature}
    (h : sig.ValidEntries ι sigT) {D : Name} {decl : TypeDeclaration}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} :
    sigT.HasCodataType D decl T → sig.HasCodataType D decl T ∧ ValidTypeDeclaration sig ι decl
  | ⟨hd, hT, hn⟩ => have ⟨hm, hv, _⟩ := h _ hd; ⟨⟨hm, hT, hn⟩, hv⟩

end Sic.Core
