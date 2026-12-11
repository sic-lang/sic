module

public import Sic.Core.Meaning.RunTime.Monotonicity
public import Sic.Core.RunTime.Relation

/-!
# Monotonicity of the Relation of Run Time

This module states that the relation of run time of annex 22 of RFC 36 is monotone in the heap: a
term related to an address in a heap stays related to it in each heap that extends it, since the
relations of run time of the types are.

ADE have no heap in their target language, so that they have no monotonicity.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

/-! ## Monotonicity of the Relation of Run Time

The relation of run time of a type, and the relations of a term, of arguments and of a substitution
to addresses, are monotone in the heap. -/

theorem HasRun.mono {sig : Signature} {ι : Interpretation} {P : Program} {v : Term 0 []}
    {R : RunRel} (hd : sig.Distinct) : HasRun sig ι P v R → R.Monotone
  | .univ n h => levelRel_run_mono hd n h
  | .prop _ _ _ hR => fun _ {_ _} _ => hR _ _ _

/-- The monotonicity in the heap of the relation of run time.
RFC: `\mathsf{ext}_\circledR` -/
theorem RunsAs.mono {sig : Signature} {ι : Interpretation} {P : Program} {H H' : Heap}
    {t : Term 0 []} {a : Nat} {A : Term 0 []} (hd : sig.Distinct) (hH : H.Extends H') :
    RunsAs sig ι P H t a A → RunsAs sig ι P H' t a A
  | ⟨v, hA, .inl hp⟩ => ⟨v, hA, .inl hp⟩
  | ⟨v, hA, .inr ⟨R, hR, ht⟩⟩ =>
    ⟨v, hA, .inr ⟨R, hR, RunRel.computed_mono (fun _ _ hv => hR.mono hd hH hv) ht⟩⟩

theorem RunsAsSubst.mono {sig : Signature} {ι : Interpretation} {P : Program} {H H' : Heap}
    (hd : sig.Distinct) (hH : H.Extends H') :
    {Γ : Scope} → (ctx : Context 0 Γ) → {γ : GradeVector Γ.length} → {σ : Subst 0 [] Γ} →
    {E : List Nat} → RunsAsSubst sig ι P H ctx γ σ E → RunsAsSubst sig ι P H' ctx γ σ E
  | _, .empty, _, _, _, h => h
  | _, .var ctx _, _, _, _, h => by
    obtain ⟨a, E', hE, hs, hx⟩ := h
    exact ⟨a, E', hE, RunsAsSubst.mono hd hH ctx hs, fun hγ => (hx hγ).mono hd hH⟩
  | _, .secondOrder .., _, _, _, h => h

theorem RunsAsArgs.mono {sig : Signature} {ι : Interpretation} {P : Program} {H H' : Heap}
    (hd : sig.Distinct) (hH : H.Extends H') :
    {ps : List Parameter} → {g : Nat → Grade} → {ts : Args 0 [] ps} → {bs : List Nat} →
    {Θ : Telescope 0 [] ps} → RunsAsArgs sig ι P H g ts bs Θ → RunsAsArgs sig ι P H' g ts bs Θ
  | [], _, .nil, [], .nil, h => h
  | _ :: _, _, .cons _ _, _ :: _, .cons _ _ _ _, h => by
    obtain ⟨ht, hts⟩ := h
    exact ⟨fun hp => (ht hp).mono hd hH, RunsAsArgs.mono hd hH hts⟩

end Sic.Core
