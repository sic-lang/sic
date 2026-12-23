module

public import Sic.Core.Resumption.Agreement
public import Sic.Core.Typing
import Sic.Core.Resumption.Shift
import Sic.Core.Typing.Agreement
import Sic.Core.Typing.Presuppositions
import Sic.Core.Typing.Signature

/-!
# Agreement of the Destructors of a Block

This module proves that the resumed nesting of the result of each destructor of a codata type of a
well-formed signature agrees with its nesting, `ResumedNest.Agreeable`, at any values of its levels
and any substitution of its variables, so that the erasure of a corecursor resumes its branch at
the nesting at which its observation does.

The result of a destructor satisfies `Term.InBlock`, so that `Term.agreeable_of` gives the
agreement, by the declarations before the block: its positions are the types of the block that it
holds.

ADE have no declared types, and no corecursor.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {sig : Signature}

/-- The resumed nesting of the result of each case of the block of a codata type of a well-formed
signature, at an admissible instance, names no map around it and agrees with the nesting of the
result of its destructor, at any values of its levels and any substitution of its variables. -/
theorem Signature.HasCodataType.agreeable (hsig : WfSig sig) {D : Name} {decl : TypeDeclaration}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} (h : sig.HasCodataType D decl T)
    {qs' : List Quality} {ps' : List Grade} (hqp : Instance.AsMany decl.sorts decl.grades qs' ps')
    (hadm : decl.constraint hqp.inst) : sig.ResumedNestsAgree D decl hqp := by
  intro ⟨i, j, T', d, p, q, ς, ps₁, Ξ, Θ, B, ψ, hc, hpos⟩
  obtain ⟨sig', hsuf, hdecl⟩ := hsig.wfTypeDeclaration h.1
  have hT' := (TypeDeclaration.mem_casesFrom (List.mem_of_getElem? hc)).1
  have hnd := hsig.distinct.destructors_nodup ⟨h.1, hT', rfl⟩
  have hres : sig.resumedNestAt D qs' ps' i =
      B.resumedNest (Signature.resumedMaps sig') (ResumedNest.positions decl.names)
        ResumedNesting.plain := by
    unfold Signature.resumedNestAt
    rw [← h.2.2, Signature.Distinct.resumedNests_of_suffix hsig.distinct hsuf h.2.1 hqp]
    simp only [Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_map, hc,
      Option.map_some, Option.getD_some]
    rw [hpos.resultResumedNest hnd]
    exact Term.resumedNest_congr (ResumedNesting.liftN_plain _
      (hpos.resumedNesting_plain fun _ => rfl)) B
  rw [hres]
  refine ⟨Term.shift_resumedNest (Signature.shifts_resumedMaps sig') (fun D => ?_) _ B,
    fun L Γ' φ => ?_⟩
  · by_cases hD : D ∈ decl.names <;> simp only [Nest.marks, hD, ↓reduceIte] <;> rfl
  cases hdecl with
  | data hb _ _ _ _ _ _ =>
    have hT := h.2.1
    simp [TypeDeclaration.codataTypes, hb] at hT
  | codata hb _ _ hds hp _ _ fresh _ =>
    have hsig' := hsig.of_suffix ((List.suffix_cons _ _).trans hsuf)
    obtain ⟨_, hB, -⟩ := ((hds _ hadm T' hT').inBlock fresh).pos hpos
    exact Term.agreeable_of (f := id) (Signature.instancesAgree sig' hsig'
        fun decl' h' => Signature.subset_of_cons_suffix hsuf h')
      (by rintro _ _ rfl; rfl) L B hB ResumedNesting.plain Nesting.plain φ (fun _ _ _ => rfl)
      (fun _ _ h => absurd rfl h) fun _ => ResumedNest.Agreeable.plain _

end Sic.Core
