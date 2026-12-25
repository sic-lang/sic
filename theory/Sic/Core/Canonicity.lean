module

public import Sic.Core.Soundness
import Sic.Core.Meaning.Exactness
import Sic.Core.Meaning.StructuralEquality.Unfolding
import Sic.Core.Soundness.Rules
import Sic.Core.Syntax.Signature
import Sic.Core.Typing.Presuppositions

/-!
# Canonicity

This module states the canonicity of the closed terms of annex 21 of RFC 36: under an
interpretation that interprets its signature, a term typed in the empty context computes, at every
assignment of its level variables, to a constructor of the data type of its type, at an instance of
this data type, when its type computes to an instance of a data type in a universe, `(canon_D)`,
and to no constructor when its type computes to a sort, `(canon_κ)`.

Both follow from the soundness of the typing: the term is then related to itself by the equality of
the terms of its type, which is not a proposition, since the computation of the type is unique and
a sort or an instance in a universe is a type of no universe of propositions.
The equality of the terms of an instance of a data type, `(eq_μ)`, relates only constructors of this
data type, since the pairs of such a constructor and any term are closed under `(eq_c)`, which
relates at each data type of its block only the constructors of that data type.
The equality of the terms of a sort relates only types and propositions, which are sorts, instances
and equalities.

ADE and Pujet state the canonicity of the closed terms of the natural numbers alone, as a
judgmental equality to a numeral, from their logical relation on the typed reduction, and have no
counterpart of `(canon_κ)`.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

/-- A typing in the empty context is meaningful as a closed judgment at every assignment of its
level variables. -/
theorem HasType.validTerm₀ {ι : Interpretation} {sig : Signature} {k : Nat} {t A : Term k []}
    (hι : ValidInterpretation ι sig) (ht : HasType sig .empty t A) (η : Fin k → Nat) :
    ValidTerm₀ sig ι (t.atLevels η) (A.atLevels η) :=
  ValidEqTermΓ.empty (soundness.hasType hι ht η)

/-- A closed type that computes to a type of a universe computes to no proposition. -/
theorem not_computesToProp_of_isTypeOfSort {ι : Interpretation} {sig : Signature}
    (hd : sig.Distinct) {A v : Term 0 []} {n : Nat} (hA : Computesι sig ι A v)
    (hv : v.IsTypeOfSort sig .type n) : ¬ ComputesToProp sig ι A := fun ⟨_, hA', _, _, hp⟩ => by
  cases Computesι.det hd hA hA'
  nomatch (hv.unique hd (levelRel_prop_iff.1 hp).isTypeOfSort).1

/-- No constructor is a type of a sort. -/
theorem Term.not_isTypeOfSort_ctor {sig : Signature} {Δ : Scope} {D : Name} {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} {as : InstanceArgs 0 [] Δ} {c : Name}
    {ts : Terms 0 []} {s : Quality} {n : Nat} :
    ¬ (Term.ctor D qs ls ps as c ts).IsTypeOfSort sig s n := fun h => by
  cases h with
  | univ _ _ hv | inst _ _ _ hv | equality _ hv => cases hv

/-- `(canon_D)`: a closed term of a type that computes to an instance of a data type in a universe
computes to a constructor of this data type, at an instance of it.
RFC: `\mathsf{canon}_D`

ADE: [`canonicity`][ADE], in `Definition/Typed/Consequences/Canonicity.agda`.

Pujet: [`canonicity`][Pujet], in `Definition/Typed/Consequences/Canonicity.agda`. -/
theorem HasType.computes_ctor {ι : Interpretation} {sig : Signature} {k : Nat} {t A : Term k []}
    {decl : TypeDeclaration} {D : Name} {T : DataType decl.sorts decl.grades decl.levels decl.scope}
    {η : Fin k → Nat} {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    {as : InstanceArgs 0 [] decl.scope} (hι : ValidInterpretation ι sig)
    (ht : HasType sig .empty t A) (hD : sig.HasDataType D decl T)
    (hA : Computesι sig ι (A.atLevels η) (.inst D qs ls ps as))
    (hI : decl.AsMany qs ls ps) (hs : hI.sort.quality = .type) :
    ∃ c ∈ T.constructors, ∃ (qs' : List Quality) (ls' : List (Level 0)) (ps' : List Grade)
      (Δ : Scope) (as' : InstanceArgs 0 [] Δ) (ts : Terms 0 []),
      Computesι sig ι (t.atLevels η) (.ctor D qs' ls' ps' as' c.name ts) := by
  have hd := (presuppositions.hasType ht).distinct
  have hv : (Term.inst D qs ls ps as).IsTypeOfSort sig .type hI.sort.level.closedValue :=
    hs ▸ .inst hD.1 (hD.2.2 ▸ TypeDeclaration.name_mem_names hD.2.1) hI rfl
  obtain ⟨_, w, _, R, hA', hw, -, hR, hww⟩ :=
    (ht.validTerm₀ hι η).2.1 (not_computesToProp_of_isTypeOfSort hd hA hv)
  cases Computesι.det hd hA hA'
  cases hR with
  | prop n b hb _ =>
    nomatch (hv.unique hd (levelRel_prop_iff.1 hb).isTypeOfSort).1
  | univ n hR =>
    revert hww
    cases levelRel_univ_iff.1 hR with
    | codata h' _ hv' => exact (hd.inst_data_codata hD h' hv').elim
    | data h' _ hv' =>
      obtain ⟨rfl, rfl, hT, -⟩ := hd.dataInst_unique hD h' hv'
      cases hT
      intro hww
      obtain ⟨T', hT', hn, c, hc, ts, qs', ls', ps', Δ, as', rfl⟩ :=
        Family.lfp_least
          (X := fun D' _ x => ∃ T' ∈ decl.dataTypes, T'.name = D' ∧
            ∃ c ∈ T'.constructors, ∃ ts, x.1.IsCtor D' c.name ts)
          (fun _ _ _ _ _ => Iff.rfl)
          (fun _ _ _ _ ⟨T', hT', hn, c, hc, ts, _, hv, _, _⟩ => ⟨T', hT', hn, c, hc, ts, hv⟩) hww
      cases eq_of_heq (hd.hasDataType_unique hD ⟨hD.1, hT', hn⟩).2
      exact ⟨c, hc, qs', ls', ps', Δ, as', ts, hw⟩

/-- `(canon_κ)`: a closed term of a type that computes to a sort computes to no constructor.
RFC: `\mathsf{canon}_\kappa` -/
theorem HasType.not_computes_ctor {ι : Interpretation} {sig : Signature} {k : Nat}
    {t A : Term k []} {η : Fin k → Nat} {κ : Universe 0} {D : Name} {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} {Δ : Scope} {as : InstanceArgs 0 [] Δ} {c : Name}
    {ts : Terms 0 []} (hι : ValidInterpretation ι sig) (ht : HasType sig .empty t A)
    (hA : Computesι sig ι (A.atLevels η) (.sort κ)) :
    ¬ Computesι sig ι (t.atLevels η) (.ctor D qs ls ps as c ts) := fun hc => by
  have hd := (presuppositions.hasType ht).distinct
  obtain ⟨_, w, _, R, hA', hw, -, hR, hww⟩ :=
    (ht.validTerm₀ hι η).2.1 fun ⟨_, hA', hp⟩ => by
      cases Computesι.det hd hA hA'
      exact not_isProp_sort hp
  cases Computesι.det hd hA hA'
  cases Computesι.det hd hc hw
  cases hR with
  | prop _ _ hb _ => exact not_isProp_sort ⟨_, _, hb⟩
  | univ n hR =>
    revert hww
    cases levelRel_univ_iff.1 hR with
    | univ =>
      rintro ⟨hw', -⟩
      have ⟨_, hw'⟩ := (levelRel_struct_iff.1 hw').left
      exact Term.not_isTypeOfSort_ctor hw'.isTypeOfSort
    | prop =>
      rintro ⟨_, _, hw', -, -⟩
      exact Term.not_isTypeOfSort_ctor (levelRel_prop_iff.1 hw').isTypeOfSort
    | data _ _ hv | codata _ _ hv => nomatch hv

end Sic.Core
