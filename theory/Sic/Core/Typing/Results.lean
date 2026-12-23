module

public import Sic.Core.Results.Existence
public import Sic.Core.Typing
import Sic.Core.Typing.Lifting
import Sic.Core.Typing.Presuppositions

/-!
# Recursive Results in a Well-Formed Signature

This module proves the existence of the recursive results of annex 14 of RFC 36, which annex 15
states: in a well-formed signature, the terms of the fields of a telescope whose recursive results
have types have recursive results.

A well-formed signature has distinct names and declares each of its liftings after the destructors
that it lifts, which is what the existence of the results asks of a signature.
The types of the block, which the positions of the fields hold, are not liftings: a corecursor of a
lifting marks the type that it lifts by the name of this lifting.

The RFC names the variables, so that the lifting of a recursor keeps each of them.
With de Bruijn indices, it is a lifting of a scope in itself that renames no variable, taken under
the fields for the types of their results.

ADE have no declared types, and no recursive results of this form.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

/-- The existence of the recursive results of the terms of the fields in a well-formed signature.
RFC: `\mathsf{exists}_{\mathsf{res}\Theta}` -/
theorem WfSig.exists_resultTerms {sig : Signature} (h : WfSig sig) {k : Nat}
    {v : Lifting.Variables} {Γ : Scope} {ρ : Lifting k Γ Γ}
    (hρ : ∀ {a} (x : Var Γ a), ρ.motive x = none) (hid : ∀ {a} (x : Var Γ a), ρ.ren x = x)
    {ns : List (Nest Name)} {ps ps' : List Parameter} {Θ : Telescope k Γ ps}
    {R : Telescope k (Γ.extend ps.length) ps'} {πs : List Grade}
    (hR : Terms.ResultTypes sig v (ρ.liftN ps.length) ns ps Θ.types
      (Args.bound (Γ := Γ) ps).terms R πs)
    (hN : ∀ μ ∈ ns, ∀ E, μ.Holds E → sig.NotLifting E) {nv : Nat} (hv : ρ.Varying nv)
    (φ : Name → Term k
      ((Γ.extend (List.replicate nv (⟨.zero, .zero⟩ : Parameter)).length).extend 1))
    (ts : Args k Γ ps) :
    ∃ rs : Args k Γ ps', Terms.ResultTerms sig v ρ φ ns ps (Θ.typesAt ts) ts.terms rs :=
  Telescope.exists_resultTerms h.distinct h.liftsInOrder hρ hid hR hN hv φ ts

end Sic.Core
