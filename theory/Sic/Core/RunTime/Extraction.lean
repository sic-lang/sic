module

public import Sic.Core.DataType
public import Sic.Core.Evaluation.Demand
public import Sic.Core.RunTime.Signature
import Sic.Core.Erasure.Levels
import Sic.Core.RunTime.Relation.DataTypes
import Sic.Core.RunTime.Uses.Extraction
import Sic.Core.Soundness.Substitution
import Sic.Core.Typing.Lifting
import Sic.Core.Typing.Presuppositions

/-!
# Extraction

This module states the soundness of the extraction, of annex 22 of RFC 36: the erasure by `S^{11ᵐ}`
of a closed term typed and used in the mode `11ᵐ`, run in the empty heap, computes a value to which
the relation of run time of its type relates the term, `(sound_⌊⌋)`.
At an instance of a data type that is not a proposition, this value is the constructor of the case
of the constructor that the term computes, `(sound_c)`.

When the type of the term is a type of data, of `Sic/Core/DataType.lean`, at one value of its level
variables, the value of the run holds no closure, except below its fields of the multiplicity `0`,
so that the run reads each cell of the multiplicity `1` exactly once, and no cell of the
multiplicity `0`.
One value of the level variables is enough, since the erasure keeps no level.
A type without level variables is read as it is, and a signature without constant declaration needs
no interpretation.

ADE state the soundness of their extraction for the natural numbers and for the unit types, whose
closed terms and their erasures reduce to the same numeral or to the unit.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

/-! ## Soundness -/

/-- The soundness of the extraction.
RFC: `\mathsf{sound}_{\lfloor\rfloor}`

ADE: [`soundness-ℕ`][ADE], in `Graded/Erasure/Consequences/Soundness.agda`. -/
theorem extraction {ι : Interpretation} {P : Program} {sig : Signature} {k : Nat}
    {t A : Term k []} {γ : GradeVector ([] : Scope).length} (hι : ValidInterpretation ι sig)
    (hP : ValidProgram ι P sig) (hu : UsageSig sig) (h : HasType sig .empty t A)
    (hut : Usage sig γ .oneOne t) (ρ : Fin k → Nat) :
    ∃ a H R,
      Eval P .one [] [] ((t.atLevels ρ).erase sig Mode.oneOne.erased Scope.FirstOrder.nil) a H R ∧
      RunsAs sig ι P H (t.atLevels ρ) a (A.atLevels ρ) := by
  obtain ⟨a, H, R, he, -, hr⟩ :=
    fundamental.hasType (hΓ := Scope.FirstOrder.nil) hι hP hu h hut ρ .one (fun x => nomatch x) []
      [] [] ((EqSubst.empty_iff _ _).2 trivial) trivial rfl
  rw [Term.subst_empty, Term.subst_empty] at hr
  exact ⟨a, H, R, he, hr⟩

/-- The soundness of the extraction at a data type.
RFC: `\mathsf{sound}_c`

ADE: [`soundness-ℕ`][ADE], in `Graded/Erasure/Consequences/Soundness.agda`. -/
theorem extraction_ctor {ι : Interpretation} {P : Program} {sig : Signature} {k : Nat}
    {t A : Term k []} {γ : GradeVector ([] : Scope).length} {D : Name} {decl : TypeDeclaration}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} {as : InstanceArgs 0 [] decl.scope}
    (hι : ValidInterpretation ι sig) (hP : ValidProgram ι P sig) (hu : UsageSig sig)
    (h : HasType sig .empty t A) (hut : Usage sig γ .oneOne t) (ρ : Fin k → Nat)
    (hD : sig.HasDataType D decl T) (hA : Computesι sig ι (A.atLevels ρ) (.inst D qs ls ps as))
    (hp : ¬ IsProp sig ι (.inst D qs ls ps as)) :
    ∃ a H R v c ts i πs ϱs bs,
      Eval P .one [] [] ((t.atLevels ρ).erase sig Mode.oneOne.erased Scope.FirstOrder.nil) a H R ∧
        Computesι sig ι (t.atLevels ρ) v ∧ v.IsCtor D c ts ∧ sig.constructorCase D c = some i ∧
          H[a]? = some (.ctor i πs ϱs bs) := by
  have hd := (presuppositions.hasType h).distinct
  obtain ⟨a, H, R₀, he, v', hA', hr⟩ := extraction hι hP hu h hut ρ
  cases Computesι.det hd hA hA'
  obtain hr | ⟨R, hR, w, hw, hR'⟩ := hr
  · exact absurd hr hp
  cases hR with
  | prop n b hb _ => exact absurd ⟨n, b, hb⟩ hp
  | univ n hR =>
    rw [levelRel_run_iff] at hR
    cases hR with
    | codata h' _ hv => exact (hd.inst_data_codata hD h' hv).elim
    | data h' _ hv _ _ S _ =>
      obtain ⟨-, rfl, -, -, -, -⟩ := Term.inst.inj hv
      refine Family.lfp_least (X := fun D' _ x => ∃ c ts i πs ϱs bs, x.2.1.IsCtor D' c ts ∧
          sig.constructorCase D' c = some i ∧ x.1[x.2.2]? = some (.ctor i πs ϱs bs))
        (fun _ _ _ _ _ => Iff.rfl) ?_ hR'.2
          |>.elim fun c ⟨ts, i, πs, ϱs, bs, hc, hi, ha⟩ =>
            ⟨a, H, R₀, w, c, ts, i, πs, ϱs, bs, he, hw, hc, hi, ha⟩
      intro _ _ _ _ ⟨_, _, _, c, _, i, ts, bs, hc, hi, ha, _⟩
      exact ⟨c.name, ts, i, _, _, bs, hc, hi, ha⟩

/-! ## Types of Data

The extraction of a closed term of a type of data runs to a value that is data, and conserves the
bindings without a hypothesis on this value. -/

/-- The value of the extraction of a closed term is data when its type is a type of data at one
value `ρ` of the level variables. -/
theorem extraction_isData {ι : Interpretation} {P : Program} {sig : Signature} {k : Nat}
    {t A : Term k []} {γ : GradeVector ([] : Scope).length} (hι : ValidInterpretation ι sig)
    (hP : ValidProgram ι P sig) (hu : UsageSig sig) (ht : HasType sig .empty t A)
    (hut : Usage sig γ .oneOne t) (ρ : Fin k → Nat) (hA : (A.atLevels ρ).IsDataType sig)
    {a : Nat} {H : Heap} {R : List Nat}
    (h : Eval P .one [] [] (t.erase sig Mode.oneOne.erased Scope.FirstOrder.nil) a H R) :
    H.IsData a := by
  obtain ⟨a', H', R', h', hr⟩ := extraction hι hP hu ht hut ρ
  rw [Term.atLevels, Term.erase_substLevels] at h'
  obtain ⟨rfl, rfl, -⟩ := h.det h'
  exact hr.isData (presuppositions.hasType ht).distinct hA

/-- The extraction of a closed term whose type is a type of data at one value `ρ` of the level
variables reads each cell of the multiplicity `1` exactly once, and no cell of the multiplicity
`0`. -/
theorem extraction_conservation_type {ι : Interpretation} {sig : Signature} {k : Nat}
    {t A : Term k []} {γ : GradeVector ([] : Scope).length} (hι : ValidInterpretation ι sig)
    (hP : ValidProgram ι (sig.compile Mode.oneOne.erased) sig) (hu : UsageSig sig)
    (ht : HasType sig .empty t A) (hut : Usage sig γ .oneOne t) (ρ : Fin k → Nat)
    (hA : (A.atLevels ρ).IsDataType sig) {a : Nat} {H : Heap} {R : List Nat}
    (h : Eval (sig.compile Mode.oneOne.erased) .one [] []
      (t.erase sig Mode.oneOne.erased Scope.FirstOrder.nil) a H R) (c ℓ : Nat) :
    (H[c]? = some (.cell .one ℓ) → R.count c = 1) ∧
      (H[c]? = some (.cell .zero ℓ) → R.count c = 0) :=
  have hp := presuppositions.hasType ht
  extraction_conservation_data hp.distinct hp.liftsInOrder hu hut h
    (extraction_isData hι hP hu ht hut ρ hA h) c ℓ

/-! ### Types without Level Variables -/

/-- A term without level variables is itself at every value of them. -/
theorem Term.atLevels_closed {Γ : Scope} (t : Term 0 Γ) (ρ : Fin 0 → Nat) : t.atLevels ρ = t := by
  rw [Term.atLevels, show (fun i => Level.ofNat (ρ i)) = Level.var from funext fun i => i.elim0,
    Term.substLevels_var]

/-- `extraction_isData` at a type without level variables. -/
theorem extraction_isData_closed {ι : Interpretation} {P : Program} {sig : Signature}
    {t A : Term 0 []} {γ : GradeVector ([] : Scope).length} (hι : ValidInterpretation ι sig)
    (hP : ValidProgram ι P sig) (hu : UsageSig sig) (ht : HasType sig .empty t A)
    (hut : Usage sig γ .oneOne t) (hA : A.IsDataType sig) {a : Nat} {H : Heap} {R : List Nat}
    (h : Eval P .one [] [] (t.erase sig Mode.oneOne.erased Scope.FirstOrder.nil) a H R) :
    H.IsData a :=
  extraction_isData hι hP hu ht hut (fun i => i.elim0) ((A.atLevels_closed _).symm ▸ hA) h

/-- `extraction_conservation_type` at a type without level variables. -/
theorem extraction_conservation_type_closed {ι : Interpretation} {sig : Signature}
    {t A : Term 0 []} {γ : GradeVector ([] : Scope).length} (hι : ValidInterpretation ι sig)
    (hP : ValidProgram ι (sig.compile Mode.oneOne.erased) sig) (hu : UsageSig sig)
    (ht : HasType sig .empty t A) (hut : Usage sig γ .oneOne t) (hA : A.IsDataType sig)
    {a : Nat} {H : Heap} {R : List Nat}
    (h : Eval (sig.compile Mode.oneOne.erased) .one [] []
      (t.erase sig Mode.oneOne.erased Scope.FirstOrder.nil) a H R) (c ℓ : Nat) :
    (H[c]? = some (.cell .one ℓ) → R.count c = 1) ∧
      (H[c]? = some (.cell .zero ℓ) → R.count c = 0) :=
  extraction_conservation_type hι hP hu ht hut (fun i => i.elim0)
    ((A.atLevels_closed _).symm ▸ hA) h c ℓ

/-! ### Signatures without Constant Declaration

Every interpretation interprets a signature without constant declaration, and its erasure is a
program that realizes it. -/

/-- The erasure of a signature without constant declaration realizes it. -/
theorem ValidProgram.of_no_constantDeclaration {ι : Interpretation} {sig : Signature}
    (hsig : ∀ c, .constantDeclaration c ∉ sig) :
    ValidProgram ι (sig.compile Mode.oneOne.erased) sig :=
  ⟨fun _ _ _ _ h => h, fun c hc => (hsig c hc).elim⟩

/-- `extraction_isData` in a signature without constant declaration. -/
theorem extraction_isData_of_no_constantDeclaration {sig : Signature} {k : Nat} {t A : Term k []}
    {γ : GradeVector ([] : Scope).length} (hsig : ∀ c, .constantDeclaration c ∉ sig)
    (hu : UsageSig sig) (ht : HasType sig .empty t A) (hut : Usage sig γ .oneOne t)
    (ρ : Fin k → Nat) (hA : (A.atLevels ρ).IsDataType sig) {a : Nat} {H : Heap} {R : List Nat}
    (h : Eval (sig.compile Mode.oneOne.erased) .one [] []
      (t.erase sig Mode.oneOne.erased Scope.FirstOrder.nil) a H R) : H.IsData a :=
  extraction_isData (ι := fun _ _ => .sort ⟨.prop, .zero⟩) (fun c hc => (hsig c hc).elim)
    (.of_no_constantDeclaration hsig) hu ht hut ρ hA h

/-- `extraction_conservation_type` in a signature without constant declaration. -/
theorem extraction_conservation_type_of_no_constantDeclaration {sig : Signature} {k : Nat}
    {t A : Term k []} {γ : GradeVector ([] : Scope).length}
    (hsig : ∀ c, .constantDeclaration c ∉ sig) (hu : UsageSig sig) (ht : HasType sig .empty t A)
    (hut : Usage sig γ .oneOne t) (ρ : Fin k → Nat) (hA : (A.atLevels ρ).IsDataType sig)
    {a : Nat} {H : Heap} {R : List Nat}
    (h : Eval (sig.compile Mode.oneOne.erased) .one [] []
      (t.erase sig Mode.oneOne.erased Scope.FirstOrder.nil) a H R) (c ℓ : Nat) :
    (H[c]? = some (.cell .one ℓ) → R.count c = 1) ∧
      (H[c]? = some (.cell .zero ℓ) → R.count c = 0) :=
  extraction_conservation_type (ι := fun _ _ => .sort ⟨.prop, .zero⟩)
    (fun c hc => (hsig c hc).elim) (.of_no_constantDeclaration hsig) hu ht hut ρ hA h c ℓ

end Sic.Core
