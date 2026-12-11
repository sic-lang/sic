module

public import Sic.Core.Meaning

/-!
# Meaning of the Premises of a Recursor

This module defines the meaning of the premises of `(rec)` on the motives and on the branches, which
the soundness of `(rec)`, `(rec_≡)` and `(ι)` and the run-time relation of the recursors use
together.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

/-- The premises `hCs`, `hCt` and `hus` of `(rec)`, `HasType.recursor`, in the meaning at levels
without variables.
The premises `hCl` and `hul` on the numbers of motives and of branches are absent, since the meaning
does not use them.
The premises `hRs` and `hut` are kept apart, since the soundness takes the types of the recursive
results that `hRs` gives at some grades of the fields, as `(rec)` states them, the run-time relation
takes them at the grades `π̄` of `(rec▶)`, and `hut` is stated at these types. -/
structure ValidRecursorPremises (sig : Signature) (ι : Interpretation) {Γ : Scope}
    (ctx : Context 0 Γ) (decl : TypeDeclaration) (qs : List Quality) (ls : List (Level 0))
    (ps : List Grade) (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (hl : ls.length = decl.levels) (as : InstanceArgs 0 Γ decl.scope) (Cs : Motives 0 Γ)
    (us : Branches 0 Γ) (κ : Universe 0) : Prop where
  /-- `hCs`: a motive for each type of the block, over its parameters that vary. -/
  motives : ∀ j T', decl.dataTypes[j]? = some T' →
    ∃ C', Cs.get j = some ⟨decl.varyingParams.length, C'⟩
  /-- `hCt`: the motive of a type of the block is a type of the sort `κ` over the parameters that
  vary and a term of the instance of this type at them. -/
  motives_valid : ∀ j T' C', decl.dataTypes[j]? = some T' →
    Cs.get j = some ⟨decl.varyingParams.length, C'⟩ →
    ValidTermΓ sig ι ((ctx.append (decl.varyingTelescope hqp.inst (ls.getFin hl) as)).var
      (.inst T'.name qs ls ps (as.boundVarying decl.varying))) C' (.sort κ)
  /-- `hus`: a branch for each case of the block, over the parameters that vary, the fields and the
  recursive results of its constructor. -/
  branches : ∀ i j T' con, decl.cases[i]? = some (j, T', con) →
    ∃ u, us.get i = some ⟨decl.varyingParams.length, (con.params hqp.inst).length,
      (con.nestResultParams hqp.inst decl.names).length, u⟩

end Sic.Core
