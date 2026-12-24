module

public import Sic.Core.Lifting.Extension
public import Sic.Core.Soundness.Corecursors.NestedMaps.Resumed

/-!
# Premises of the Soundness of the Recursive Results

This module gathers what the soundness of the recursive results reads of a signature with liftings,
which the well-formedness of the signature gives.
The names and the order of its declarations tell of which type an instance is a lifting, and the
resumptions compute the recursive results at the nested destructors of the types lifted.

ADE have no declared types, no liftings and no resumptions.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

/-- What the soundness of the recursive results reads of a signature with liftings. -/
structure LiftingPremises (sig : Signature) (ι : Interpretation) : Prop where
  /-- The names of the signature are distinct. -/
  distinct : sig.Distinct
  /-- The signature declares each of its liftings after the type and the destructors that it
  lifts. -/
  order : sig.LiftsInOrder
  /-- Each map of a codata type has its second pass. -/
  second : (sig.interpret ι).SecondPasses
  /-- The branch of each destructor of an admissible instance of a codata type has a resumption. -/
  resumes : ∀ {D : Name} {decl : TypeDeclaration}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}, sig.HasCodataType D decl T →
    ∀ {qs : List Quality} {ls : List (Level 0)} {ps : List Grade} (hI : decl.AsMany qs ls ps),
      decl.constraint hI.inst → ∀ r, decl.Resumes (sig.interpret ι) hI r

end Sic.Core
