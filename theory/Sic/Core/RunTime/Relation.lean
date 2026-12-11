module

public import Sic.Core.Meaning
import Sic.Core.Erasure.Renaming

/-!
# Relation of Run Time

This module defines the relation of run time of annex 22 of RFC 36, `t ®_H ℓ : A`, between a closed
term `t` of the source of a closed type `A` and the address `ℓ` of a value of the target language in
the heap `H`, and the validity at run time, which the fundamental lemma states.
The relation states that the value at `ℓ` is what the erasure by `S^{11ᵐ}` of `t` computes at run
time: the type computes to a proposition, whose proofs are related to every address, or to a
canonical type, whose relation of run time, which the meaning gives, relates the term to the
address.

ADE relate a term to the term of the target language that it extracts to, [`t ® v ∷ A / [A]`][ADE],
by recursion on the proof that `A` is reducible, in `Graded/Erasure/LogicalRelation.agda`.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

/-! ## Relations to Addresses

A closed term, the closed arguments of a telescope and a closed substitution are related to the
addresses of their values in a heap, each argument and each variable at its type, when the erasure
keeps it. -/

/-- `t ®_H ℓ : A`: the closed term `t` is related to the address `ℓ` in the heap `H` at the closed
type `A`.
A proof is related to every address, as `(rt_⇓)` relates the terms of a field, since it has no use
at run time and the meaning does not compute it.
RFC: `\circledR_A`

ADE: [`_®_∷_/_`][ADE], in `Graded/Erasure/LogicalRelation.agda`. -/
def RunsAs (sig : Signature) (ι : Interpretation) (P : Program) (H : Heap) (t : Term 0 [])
    (ℓ : Nat) (A : Term 0 []) : Prop :=
  ∃ v, Computesι sig ι A v ∧
    (IsProp sig ι v ∨ ∃ R, HasRun sig ι P v R ∧ R.computed sig ι H t ℓ)

/-- `t̄ ®_H^{p̄} ℓ̄ : Θ`: the closed arguments `t̄` of the closed telescope `Θ`, at the grades `p̄`,
the grade `p_b` of the argument at each position `b`, are related to the addresses `ℓ̄` of their
values in the heap `H`, the first one first.
Only an argument whose grade is not in `S^{11ᵐ}`, which the erasure keeps, is related to its
address.
The grades are those of the entries for the fields of a constructor, and those of the variables of a
branch for its fields and its recursive results.
RFC: `\circledR_{\bar t\varepsilon}`
RFC: `\circledR_{\bar t,}` -/
def RunsAsArgs (sig : Signature) (ι : Interpretation) (P : Program) (H : Heap) :
    {ps : List Parameter} → (Nat → Grade) → Args 0 [] ps → List Nat → Telescope 0 [] ps → Prop
  | [], _, .nil, [], .nil => True
  | _ :: _, g, .cons t ts, b :: bs, .cons _ _ A Θ =>
    (g 0 ∉ Mode.oneOne.erased → RunsAs sig ι P H t b A) ∧
      RunsAsArgs sig ι P H (fun l => g (l + 1)) ts bs (Θ.subst₀ (Subst₀.single t))
  | _, _, _, _, _ => False

/-- `(θ, ℓ̄) ∈ ®_H(Γ, γ)`: the addresses `ℓ̄` of the values of the variables of the context `Γ` in
the heap `H`, the last one first, which the cells of the environment bind, stand for the closed
substitution `θ` at the grades `γ`.
Only a variable whose grade in `γ` is not in `S^{11ᵐ}`, whose uses the erasure keeps, is related to
its address.
A second-order variable has no address, since the erasure keeps no abstraction.
RFC: `\circledR_\varepsilon`
RFC: `\circledR_x`

ADE: [`_®_∷[_]_◂_`][ADE], in `Graded/Erasure/LogicalRelation/Hidden.agda`. -/
def RunsAsSubst (sig : Signature) (ι : Interpretation) (P : Program) (H : Heap) :
    {Γ : Scope} → Context 0 Γ → GradeVector Γ.length → Subst 0 [] Γ → List Nat → Prop
  /- `(®_ε)`. -/
  | _, .empty, _, _, E => E = []
  /- `(®_x)`. -/
  | _, .var ctx A, γ, σ, E => ∃ a E', E = a :: E' ∧
      RunsAsSubst sig ι P H ctx (fun x => γ x.succ) (Subst.tail σ) E' ∧
      (γ 0 ∉ Mode.oneOne.erased → RunsAs sig ι P H (σ .zero) a (A.subst (Subst.tail σ)))
  | _, .secondOrder .., _, _, _ => False

/-! ## Validity at Run Time

A term, or the arguments of a telescope, are valid at run time with grades when their erasure
evaluates, from addresses that stand for a closed substitution at these grades, to values related to
them substituted. -/

/-- `Σ; γ; Γ ⊨® t : A`, at levels without variables: the erasure of `t` by `S^{11ᵐ}` evaluates, from
the addresses of the variables that `γ` counts at run time, to a value related to `t` substituted by
the closed terms that these addresses stand for.
RFC: `{\vDash}^{\circledR}`

ADE: [`_▸_⊩ʳ_∷[_]_`][ADE], in `Graded/Erasure/LogicalRelation/Hidden.agda`. -/
def RunValid (sig : Signature) (ι : Interpretation) (P : Program) {Γ : Scope} (hΓ : Γ.FirstOrder)
    (ctx : Context 0 Γ) (γ : GradeVector Γ.length) (t A : Term 0 Γ) : Prop :=
  ∀ ϖ σ H E V, EqSubst sig ι ctx σ σ → H.Binds E V → RunsAsSubst sig ι P H ctx γ σ V →
    ∃ a H' R, Eval P ϖ H E (t.erase sig Mode.oneOne.erased hΓ) a H' R ∧ H.Extends H' ∧
      RunsAs sig ι P H' (t.subst σ) a (A.subst σ)

/-- `Σ; γ; Γ ⊨® t̄ : Θ`, at levels without variables: the erasure of the arguments `t̄` evaluates,
from the addresses of the variables that `γ` counts at run time, to values related to the arguments
substituted by the closed terms that these addresses stand for.
RFC: `{\vDash}^{\circledR}_{\bar t}` -/
def RunValidArgs (sig : Signature) (ι : Interpretation) (P : Program) {Γ : Scope}
    (hΓ : Γ.FirstOrder) (ctx : Context 0 Γ) (γ : GradeVector Γ.length) {ps : List Parameter}
    (ts : Args 0 Γ ps) (Θ : Telescope 0 Γ ps) : Prop :=
  ∀ ϖ σ H E V, EqSubst sig ι ctx σ σ → H.Binds E V → RunsAsSubst sig ι P H ctx γ σ V →
    ∃ bs H' R,
      EvalAll P ϖ H E (ts.terms.erase sig Mode.oneOne.erased hΓ ps) bs H' R ∧
      H.Extends H' ∧ RunsAsArgs sig ι P H' (Parameter.grades ps) (ts.subst σ) bs (Θ.subst σ)

/-! ## Renamings of the Environment

The erasure of a nested result copies the branches of its recursor, renamed, under the arguments of
the branches that it builds, which evaluate them in an environment that extends that of the
recursor: the validity at run time of a branch is then needed of its erasure renamed, in such an
environment.
A closure stores the scope, the environment and the code of its branches, so that a renamed term
does not evaluate into the same heap as the term, and no lemma of the evaluation gives the renamed
run from the run of the term: the validity at run time is proved, by the fundamental lemma, in every
environment that binds the variables of the renamed erasure as the environment binds those of the
erasure, and gives back `RunValid` and `RunValidArgs` at the identity.
Only the variables that the grades count at run time need a cell: the erasure of a branch drops the
variables of the parameters that vary, which no cell of the closure of the branches binds. -/

/-- The cells of the environment `E` bind the addresses `V` of the variables that the grades `γ`
count at run time: each variable whose grade is not in `S^{11ᵐ}` has a cell that holds its
address. -/
def Heap.BindsAt (H : Heap) {n : Nat} (γ : GradeVector n) (E V : List Nat) : Prop :=
  ∀ x : Fin n, γ x ∉ Mode.oneOne.erased → ∀ {a : Nat}, V[(x : Nat)]? = some a →
    ∃ c π, E[(x : Nat)]? = some c ∧ H[c]? = some (.cell π a)

theorem Heap.Binds.bindsAt {H : Heap} {E V : List Nat} (h : H.Binds E V) {n : Nat}
    (γ : GradeVector n) : H.BindsAt γ E V :=
  fun _ _ _ ha => h.getElem? ha

theorem Heap.BindsAt.mono {H H' : Heap} (hH : H.Extends H') {n : Nat} {γ : GradeVector n}
    {E V : List Nat} (h : H.BindsAt γ E V) : H'.BindsAt γ E V := fun x hx _ ha =>
  have ⟨c, π, hc, hcell⟩ := h x hx ha
  ⟨c, π, hc, hH.getElem? hcell⟩

theorem Heap.BindsAt.of_counted {H : Heap} {n : Nat} {γ γ' : GradeVector n} {E V : List Nat}
    (hc : ∀ x, γ' x ∉ Mode.oneOne.erased → γ x ∉ Mode.oneOne.erased) (h : H.BindsAt γ E V) :
    H.BindsAt γ' E V :=
  fun x hx => h x (hc x hx)

theorem Heap.BindsAt.cons {H : Heap} {n : Nat} {γ : GradeVector n} {E V : List Nat}
    (h : H.BindsAt γ E V) {q : Grade} {c a : Nat}
    (hc : q ∉ Mode.oneOne.erased → ∃ π, H[c]? = some (.cell π a)) :
    H.BindsAt (γ ∙ q) (c :: E) (a :: V) := by
  intro x
  cases x using Fin.cases with
  | zero =>
    intro hq _ ha
    cases ha
    obtain ⟨π, hπ⟩ := hc hq
    exact ⟨c, π, rfl, hπ⟩
  | succ y => exact h y

/-- `RunValid` of `t` where its erasure, renamed by any `g`, evaluates in any environment `E'` that
binds each variable `g x` to the cell to which `E` binds `x`, for each variable `x` whose grade in
`γ` is not in `S^{11ᵐ}`: `g` may drop the others, which the erasure of the branches does to the
variables of the parameters that vary. -/
def RunValidRen (sig : Signature) (ι : Interpretation) (P : Program) {Γ : Scope}
    (hΓ : Γ.FirstOrder) (ctx : Context 0 Γ) (γ : GradeVector Γ.length) (t A : Term 0 Γ) : Prop :=
  ∀ ϖ σ H E V, EqSubst sig ι ctx σ σ → H.BindsAt γ E V → RunsAsSubst sig ι P H ctx γ σ V →
    ∀ {m : Nat} (g : TargetRen m Γ.length) (E' : List Nat),
      (∀ x : Fin Γ.length, γ x ∉ Mode.oneOne.erased →
        ∃ y : Fin m, g x = some y ∧ E'[(y : Nat)]? = E[(x : Nat)]?) →
      ∃ a H' R, Eval P ϖ H E' ((t.erase sig Mode.oneOne.erased hΓ).rename g) a H' R ∧
        H.Extends H' ∧ RunsAs sig ι P H' (t.subst σ) a (A.subst σ)

/-- `RunValidArgs` of `t̄` where its erasure is renamed and evaluated as `RunValidRen` does for a
term. -/
def RunValidArgsRen (sig : Signature) (ι : Interpretation) (P : Program) {Γ : Scope}
    (hΓ : Γ.FirstOrder) (ctx : Context 0 Γ) (γ : GradeVector Γ.length) {ps : List Parameter}
    (ts : Args 0 Γ ps) (Θ : Telescope 0 Γ ps) : Prop :=
  ∀ ϖ σ H E V, EqSubst sig ι ctx σ σ → H.BindsAt γ E V → RunsAsSubst sig ι P H ctx γ σ V →
    ∀ {m : Nat} (g : TargetRen m Γ.length) (E' : List Nat),
      (∀ x : Fin Γ.length, γ x ∉ Mode.oneOne.erased →
        ∃ y : Fin m, g x = some y ∧ E'[(y : Nat)]? = E[(x : Nat)]?) →
      ∃ bs H' R,
        EvalAll P ϖ H E' ((ts.terms.erase sig Mode.oneOne.erased hΓ ps).rename g) bs H' R ∧
        H.Extends H' ∧ RunsAsArgs sig ι P H' (Parameter.grades ps) (ts.subst σ) bs (Θ.subst σ)

theorem RunValidRen.runValid {sig : Signature} {ι : Interpretation} {P : Program} {Γ : Scope}
    {hΓ : Γ.FirstOrder} {ctx : Context 0 Γ} {γ : GradeVector Γ.length} {t A : Term 0 Γ}
    (h : RunValidRen sig ι P hΓ ctx γ t A) : RunValid sig ι P hΓ ctx γ t A := by
  intro ϖ σ H E V hσ hEV hE
  obtain ⟨a, H', R, hev, hH, hrun⟩ :=
      h ϖ σ H E V hσ (hEV.bindsAt γ) hE some E fun x _ => ⟨x, rfl, rfl⟩
  rw [Target.rename_id] at hev
  exact ⟨a, H', R, hev, hH, hrun⟩

theorem RunValidArgsRen.runValidArgs {sig : Signature} {ι : Interpretation} {P : Program}
    {Γ : Scope} {hΓ : Γ.FirstOrder} {ctx : Context 0 Γ} {γ : GradeVector Γ.length}
    {ps : List Parameter} {ts : Args 0 Γ ps} {Θ : Telescope 0 Γ ps}
    (h : RunValidArgsRen sig ι P hΓ ctx γ ts Θ) : RunValidArgs sig ι P hΓ ctx γ ts Θ := by
  intro ϖ σ H E V hσ hEV hE
  obtain ⟨bs, H', R, hev, hH, hrun⟩ :=
      h ϖ σ H E V hσ (hEV.bindsAt γ) hE some E fun x _ => ⟨x, rfl, rfl⟩
  rw [Targets.rename_id] at hev
  exact ⟨bs, H', R, hev, hH, hrun⟩

end Sic.Core
