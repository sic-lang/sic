module

public import Sic.Core.Usage
import Sic.Core.Lifting.Extension
import Sic.Core.Syntax.Signature
import Sic.Core.Usage.Erased
import Sic.Core.Usage.Levels
import Sic.Core.Usage.Lifting
import Sic.Core.Usage.Signature

/-!
# Usage of the Declared Types

This module proves that the types of the fields of the constructors, and those of the arguments and
of the results of the destructors, of a type declared by a signature that uses the variables as its
grades allow, are checked in the mode `00ᵐ`, at each instance that the constraint of its block
admits, in the whole signature.
The judgment `⊢ Σ ▶` of annex 17 of RFC 36 checks them in the mode `11ᵐ`, in the signature up to
their block, but the destructors of a lifting, which it leaves unchecked: these are checked in the
mode `00ᵐ` as the destructors that they lift are.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

theorem UsageConstructors.fields {sig : Signature} {j g k : Nat} {Δ : Scope} {ι : Instance j g} :
    {γ : GradeVector Δ.length} → {m : Mode} → {cs : List (Constructor j g k Δ)} →
      UsageConstructors sig ι γ m cs → ∀ c ∈ cs, UsageTelescope sig 𝟘ᶜ .zeroZero (c.fields ι)
  | _, _, _, .cons hΘ hcs, c, hc =>
    (List.mem_cons.1 hc).elim (fun h => h ▸ hΘ.zeroZero) (hcs.fields c)

/-- The fields of a constructor of the signature are checked in the mode `00ᵐ`, at each instance
that the constraint of its block admits. -/
theorem UsageSig.fields {sig : Signature} (hu : UsageSig sig) (hds : sig.Distinct) {D : Name}
    {decl : TypeDeclaration} {T : DataType decl.sorts decl.grades decl.levels decl.scope}
    (hT : sig.HasDataType D decl T) {ι : Instance decl.sorts decl.grades} (hι : decl.constraint ι)
    {c : Constructor decl.sorts decl.grades decl.levels decl.scope} (hc : c ∈ T.constructors) :
    UsageTelescope sig 𝟘ᶜ .zeroZero (c.fields ι) := by
  induction hu with
  | empty => exact nomatch hT.1
  | constantDefinition _ _ ih | constantDeclaration _ ih =>
    rcases List.mem_cons.1 hT.1 with he | hm
    · exact nomatch he
    · exact usageStableUnderExtension.usageTelescope (pre := [_]) hds (ih hds.1 ⟨hm, hT.2⟩)
  | data _ _ hb ih =>
    rcases List.mem_cons.1 hT.1 with he | hm
    · cases he
      obtain ⟨_, h⟩ := hb ι hι T hT.2.1
      exact h.fields c hc
    · exact usageStableUnderExtension.usageTelescope (pre := [_]) hds (ih hds.1 ⟨hm, hT.2⟩)
  | codata _ hb _ ih =>
    rcases List.mem_cons.1 hT.1 with he | hm
    · cases he
      have h := hT.2.1
      rw [TypeDeclaration.dataTypes, hb] at h
      exact nomatch h
    · exact usageStableUnderExtension.usageTelescope (pre := [_]) hds (ih hds.1 ⟨hm, hT.2⟩)
  | lifting _ _ _ ih =>
    rcases List.mem_cons.1 hT.1 with he | hm
    · cases he
      exact nomatch hT.2.1
    · exact usageStableUnderExtension.usageTelescope (pre := [_]) hds (ih hds.1 ⟨hm, hT.2⟩)

/-- The motive of the type that a lifting lifts, the lifting itself, is checked in the mode `00ᵐ`
in a signature that declares the lifting. -/
private theorem TypeDeclaration.liftingScope_blocksUsed {sig : Signature} {decl : TypeDeclaration}
    {F : Name} {S : List Nat} {ns : List Name} {body : decl.LiftingBody S ns}
    (h : .typeDeclaration (decl.lifting F S ns body) ∈ sig)
    (I : Instance (decl.sorts + 1) (decl.liftingGrades S)) :
    (decl.liftingScope F S I).BlocksUsed sig := fun E b hE => by
  simp only [TypeDeclaration.liftingScope] at hE
  split at hE
  · cases hE
    refine .inst (Signature.hasCodataType_lifting h).hasDeclaredType ?_
    have hid := UsageInstanceArgs.zeroZero_identity (sig := sig) (k := decl.levels + S.length)
      ((decl.uniformScope.lifted S).extend (decl.varying + 1))
    exact .withVarying ((hid.split _).1.zeroZero_rename _)
      (((UsageArgs.bound _).zeroZero_rename _).snocVarying
        (Usage.var (m := .zeroZero) .nil).zeroZero)
  · exact nomatch hE

/-- The arguments and the result of a destructor of the signature are checked in the mode `00ᵐ`, at
each instance that the constraint of its block admits. -/
theorem UsageSig.destructors {sig : Signature} (hu : UsageSig sig) (hds : sig.Distinct) {D : Name}
    {decl : TypeDeclaration} {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (hT : sig.HasCodataType D decl T) {ι : Instance decl.sorts decl.grades}
    (hι : decl.constraint ι) {d : Name} {p q ς : Grade} {ps : List Parameter} {Ξ : Scope}
    {Θ : Telescope decl.levels Ξ ps} {B : Term decl.levels (Ξ.extend ps.length)}
    {ψ : ResultOwnership Grade ps.length} (hpos : (T.body ι).Pos d p q ς Ξ Θ B ψ) :
    UsageTelescope sig 𝟘ᶜ .zeroZero Θ ∧ Usage sig 𝟘ᶜ .zeroZero B := by
  have ext {e : Entry} {sig : Signature} {k : Nat} {Ξ : Scope} {ps : List Parameter}
      {Θ : Telescope k Ξ ps} {B : Term k (Ξ.extend ps.length)}
      (hds : Signature.Distinct (e :: sig))
      (h : UsageTelescope sig 𝟘ᶜ .zeroZero Θ ∧ Usage sig 𝟘ᶜ .zeroZero B) :
      UsageTelescope (e :: sig) 𝟘ᶜ .zeroZero Θ ∧ Usage (e :: sig) 𝟘ᶜ .zeroZero B :=
    ⟨usageStableUnderExtension.usageTelescope (pre := [e]) hds h.1,
      usageStableUnderExtension.usage (pre := [e]) hds h.2⟩
  induction hu generalizing decl D d p q ς ps Ξ with
  | empty => exact nomatch hT.1
  | constantDefinition _ _ ih | constantDeclaration _ ih =>
    rcases List.mem_cons.1 hT.1 with he | hm
    · exact nomatch he
    · exact ext hds (ih hds.1 ⟨hm, hT.2⟩ hι hpos)
  | data _ hb _ ih =>
    rcases List.mem_cons.1 hT.1 with he | hm
    · cases he
      have h := hT.2.1
      rw [TypeDeclaration.codataTypes, hb] at h
      exact nomatch h
    · exact ext hds (ih hds.1 ⟨hm, hT.2⟩ hι hpos)
  | codata _ _ hb ih =>
    rcases List.mem_cons.1 hT.1 with he | hm
    · cases he
      obtain ⟨_, h⟩ := hb ι hι T hT.2.1
      exact h.pos hpos
    · exact ext hds (ih hds.1 ⟨hm, hT.2⟩ hι hpos)
  | @lifting sig decl₀ F S ns body _ hd hl ih =>
    rcases List.mem_cons.1 hT.1 with he | hm
    · cases he
      cases List.mem_singleton.1 hT.2.1
      obtain ⟨T₀, hT₀, hF, hbody⟩ := hl
      refine ((hbody ι).extend (List.subset_cons_self _ _)).zeroZero
        (TypeDeclaration.liftingScope_blocksUsed hT.1 ι)
        (UsageInstanceArgs.toSubst (.zeroZero_rename _ (.zeroZero_identity _)))
        (fun {d p q ς ps Ξ' Θ B ψ} hp => ?_) |>.pos hpos
      refine Destructors.Pos.substLevels_rec _ _
        (motive := fun Ξ' Θ B ψ _ => _ ∧ UsageTelescope _ 𝟘ᶜ .zeroZero Θ ∧ Usage _ 𝟘ᶜ .zeroZero B)
        (fun Ξ' Θ B ψ hp => ?_) _ _ _ _ hp
      have ⟨hΘ, hB⟩ := ext hds (ih hds.1 ⟨hd, hT₀, hF⟩ hι.1 hp)
      have hqp : Instance.AsMany decl₀.sorts decl₀.grades (List.ofFn ι.lifted.sorts)
          (List.ofFn ι.lifted.grades) := ⟨List.length_ofFn, List.length_ofFn⟩
      rw [← hqp.inst_ofFn] at hp
      exact ⟨.zeroZero_observation ⟨List.mem_cons_of_mem _ hd, hT₀, hF⟩ hqp hp
          (Usage.var (m := .zeroZero) .nil).zeroZero,
        usageStableUnderLevels.usageTelescope _ hΘ, usageStableUnderLevels.usage _ hB⟩
    · exact ext hds (ih hds.1 ⟨hm, hT.2⟩ hι hpos)

end Sic.Core
