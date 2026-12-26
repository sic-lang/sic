module

public import Sic.Core.RunTime.Relation
import Sic.Core.Meaning.Exactness
import Sic.Core.RunTime.Monotonicity
import Sic.Core.RunTime.Relation.Computation
import Sic.Core.RunTime.Subsumption
import Sic.Core.Soundness.Closed
import Sic.Core.Soundness.Recursors
import Sic.Core.Soundness.Substitution
import Sic.Core.Soundness.Transport

/-!
# Validity at Run Time of the Rules

This module states the cases of the fundamental lemma of annex 22 of RFC 36 that need no induction
on a declaration: each lemma states that a term of the form of a rule of the typing is valid at run
time, `Σ; γ; Γ ⊨^® t : A`, from the meaning of its premises and from the validity at run time of its
subterms, so that the fundamental lemma, which reads the judgments, only puts them together.

ADE prove these cases in `Graded/Erasure/LogicalRelation/Fundamental.agda` and in the modules of
`Graded/Erasure/LogicalRelation/Fundamental/`, by recursion on the typing, with the validity of the
logical relation of the typing as an argument.
The cases here are lemmas on the meaning, and the induction on the typing is in `Fundamental`, since
the relation of run time reads no judgment.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

/-! ## Sorts

A sort relates every term to every address, and a type of a sort that has a meaning computes to a
type that has a relation of run time.
A term of a sort, a type or a proposition, and a proof are erased, and related to every address, as
the meaning says. -/

theorem HasRun.sort {sig : Signature} {ι : Interpretation} {P : Program} (κ : Universe 0) :
    HasRun sig ι P (.sort κ) fun _ _ _ => True := by
  obtain ⟨q, l⟩ := κ
  cases q with
  | type => exact .univ (l.closedValue + 1) (levelRel_run_iff.2 (.univ rfl rfl))
  | prop => exact .univ (l.closedValue + 1) (levelRel_run_iff.2 (.prop rfl rfl))

/-- ADE: [`U/Levelᵣ`][ADE], in `Graded/Erasure/LogicalRelation.agda`. -/
theorem RunsAs.sort {sig : Signature} {ι : Interpretation} {P : Program} {H : Heap}
    {t v : Term 0 []} {a : Nat} (κ : Universe 0) (ht : Computesι sig ι t v) :
    RunsAs sig ι P H t a (.sort κ) :=
  ⟨_, (Whnf.sort κ).computes, .inr ⟨_, HasRun.sort κ, v, ht, trivial⟩⟩

/-- ADE: [`Uʳ`][ADE], in `Graded/Erasure/LogicalRelation/Fundamental/Universe.agda`. -/
theorem RunValidRen.erased {sig : Signature} {ι : Interpretation} {P : Program} {Γ : Scope}
    {hΓ : Γ.FirstOrder} {ctx : Context 0 Γ} {γ : GradeVector Γ.length} {t : Term 0 Γ}
    {κ : Universe 0} (ht : ValidTermΓ sig ι ctx t (.sort κ))
    (he : t.erase sig Mode.oneOne.erased hΓ = .erased) :
    RunValidRen sig ι P hΓ ctx γ t (.sort κ) := by
  intro _ σ H _ _ hσ _ _ _ _ _ _
  obtain ⟨-, hcl⟩ := ht.2 σ σ hσ
  obtain ⟨v, -, -, hv, -⟩ := hcl.sort_inv
  refine ⟨H.length, H ++ [.erased], [], he ▸ .erased, List.prefix_append _ _, RunsAs.sort κ hv⟩

/-- Its counterpart in ADE is for the reflexivity.

ADE: [`rflʳ`][ADE], in `Graded/Erasure/LogicalRelation/Fundamental/Identity.agda`. -/
theorem RunValidRen.proof {sig : Signature} {ι : Interpretation} {P : Program} {Γ : Scope}
    {hΓ : Γ.FirstOrder} {ctx : Context 0 Γ} {γ : GradeVector Γ.length} {t A : Term 0 Γ}
    {l : Level 0} (hA : ValidTermΓ sig ι ctx A (.sort ⟨.prop, l⟩))
    (he : t.erase sig Mode.oneOne.erased hΓ = .erased) :
    RunValidRen sig ι P hΓ ctx γ t A := by
  intro _ σ H _ _ hσ _ _ _ _ _ _
  obtain ⟨-, hcl⟩ := hA.2 σ σ hσ
  obtain ⟨v, w, R, hv, -, hR, hvw⟩ := hcl.sort_inv
  exact ⟨H.length, H ++ [.erased], [], he ▸ .erased, List.prefix_append _ _,
    ⟨v, hv, .inl (hR.prop_isProp hvw)⟩⟩

/-- A proof of an equality, which the erasure erases, is valid at run time as soon as it has a
meaning: its type is a proposition. -/
theorem RunValidRen.equalityProof {sig : Signature} {ι : Interpretation} {P : Program} {Γ : Scope}
    {hΓ : Γ.FirstOrder} {ctx : Context 0 Γ} {γ : GradeVector Γ.length} {s : Quality} {l : Level 0}
    {A t u e : Term 0 Γ} (h : ValidTermΓ sig ι ctx e (.equality s l A t u))
    (he : e.erase sig Mode.oneOne.erased hΓ = .erased) :
    RunValidRen sig ι P hΓ ctx γ e (.equality s l A t u) := by
  intro _ σ H _ _ hσ _ _ _ _ _ _
  obtain ⟨⟨-, v, R, hv, hR⟩, -⟩ := h.2 σ σ hσ
  refine ⟨H.length, H ++ [.erased], [], he ▸ .erased, List.prefix_append _ _, v, hv, .inl ?_⟩
  cases Computesι.det (h.2 σ σ hσ).1.1 hv (Whnf.equality ..).computes
  cases hR with
  | prop n b hb => exact ⟨n, b, hb⟩
  | univ n hn => nomatch levelRel_univ_iff.1 hn

/-! ## Variables

A variable is related to the address that the environment binds it to, at its type, when its grade
is used at run time. -/

/-- ADE: [`®∷→®∷◂`][ADE], in `Graded/Erasure/LogicalRelation/Hidden.agda`. -/
theorem RunsAsSubst.varIn {sig : Signature} {ι : Interpretation} {P : Program} {H : Heap}
    {Γ : Scope} {ctx : Context 0 Γ} {x : Var Γ .var} {A : Term 0 Γ} (hx : ctx.VarIn x A) :
    ∀ {γ : GradeVector Γ.length} {σ : Subst 0 [] Γ} {E : List Nat},
      RunsAsSubst sig ι P H ctx γ σ E → γ x.toFin ∉ Mode.oneOne.erased →
        ∃ a, E[(x.toFin : Nat)]? = some a ∧ RunsAs sig ι P H (σ x) a (A.subst σ) := by
  induction hx with
  | @zero _ ctx A =>
    intro γ σ E hE hγ
    obtain ⟨a, E', rfl, -, ha⟩ := hE
    rw [Term.subst_weaken]
    exact ⟨a, rfl, ha hγ⟩
  | @succVar _ ctx x A B _ ih =>
    intro γ σ E hE hγ
    obtain ⟨a, E', rfl, hE', -⟩ := hE
    rw [Term.subst_weaken]
    exact ih hE' hγ
  | succSecondOrder => intro _ _ _ hE; exact hE.elim

/-- The rule `(var)` at run time.

ADE: [`fundamental′`][ADE], in `Graded/Erasure/LogicalRelation/Fundamental.agda`. -/
theorem RunValidRen.var {sig : Signature} {ι : Interpretation} {P : Program} {Γ : Scope}
    {hΓ : Γ.FirstOrder} {ctx : Context 0 Γ} {γ : GradeVector Γ.length} {x : Var Γ .var}
    {A : Term 0 Γ} (hx : ctx.VarIn x A) (hγ : γ x.toFin ∉ Mode.oneOne.erased) :
    RunValidRen sig ι P hΓ ctx γ (.var₀ x) A := by
  intro _ σ H E V _ hEV hV _ g E' hg
  obtain ⟨a, ha, hrun⟩ := hV.varIn hx hγ
  obtain ⟨c, π, hc, hcell⟩ := hEV _ hγ ha
  obtain ⟨y, hy, he⟩ := hg _ hγ
  refine ⟨a, H, [c], ?_, List.prefix_refl H, hrun⟩
  simp only [Term.erase, Target.rename, hy]
  exact .var (he.trans hc) hcell

/-! ## Constants

A constant is evaluated in the program, without the addresses of the variables, as a closed term, so
that the program that realizes its closed instances realizes it in every context. -/

/-- ADE: [`fundamental′`][ADE], in `Graded/Erasure/LogicalRelation/Fundamental.agda`. -/
theorem RunValidRen.const {sig : Signature} {ι : Interpretation} {P : Program} {Γ : Scope}
    {hΓ : Γ.FirstOrder} {ctx : Context 0 Γ} {γ : GradeVector Γ.length} {f : Name}
    {qs : List Quality} {ls : List (Level 0)} {ps : List Grade} {γ₀ : GradeVector 0}
    {A : Term 0 []} (h : RunValid sig ι P .nil .empty γ₀ (.const f qs ls ps) A) :
    RunValidRen sig ι P hΓ ctx γ (.const f qs ls ps) A.weakenClosed := by
  intro w σ H _ _ _ _ _ _ _ _ _
  let σ₀ : Subst 0 [] [] := fun x => nomatch x
  have hσ₀ : ∀ t : Term 0 [], t.subst σ₀ = t := fun t => by
    have h := Term.subst_weakenClosed σ₀ t
    rwa [Term.weakenClosed_nil] at h
  obtain ⟨a, H', R, hev, hH, ht⟩ := h w σ₀ H [] [] (by rw [EqSubst]; trivial) trivial rfl
  rw [hσ₀, hσ₀] at ht
  cases hev with
  | const hP hM =>
    refine ⟨a, H', R, .const hP hM, hH, ?_⟩
    rw [Term.subst_weakenClosed]
    exact ht

/-! ## Arguments of a Telescope

The arguments of a telescope are evaluated in order, each in the heap that the one before it leaves:
an argument of a grade in `S^{11ᵐ}` is erased, `↯` being allocated in its place, and the others are
valid at run time with the grades that they use, which the grades of the arguments count. -/

/-- The rule `(tel_ε▶)` at run time. -/
theorem RunValidArgsRen.nil {sig : Signature} {ι : Interpretation} {P : Program} {Γ : Scope}
    {hΓ : Γ.FirstOrder} {ctx : Context 0 Γ} :
    RunValidArgsRen sig ι P hΓ ctx 𝟘ᶜ (.nil : Args 0 Γ []) .nil :=
  fun _ _ H _ _ _ _ _ _ _ _ _ => ⟨[], H, [], .nil, List.prefix_refl H, trivial⟩

/-- The rule `(tel_,▶)` at run time. -/
theorem RunValidArgsRen.cons {sig : Signature} {ι : Interpretation} {P : Program} {Γ : Scope}
    {hΓ : Γ.FirstOrder} {ctx : Context 0 Γ} {δ δ' : GradeVector Γ.length} {ps : List Parameter}
    {q : Grade} {p : Parameter} {t A : Term 0 Γ} {ts : Args 0 Γ ps}
    {Θ : Telescope 0 (.var :: Γ) ps} (hd : sig.Distinct)
    (ht : p.usage ∉ Mode.oneOne.erased → RunValidRen sig ι P hΓ ctx δ t A)
    (hts : RunValidArgsRen sig ι P hΓ ctx δ' ts (Θ.subst₀ (Subst₀.single t))) :
    RunValidArgsRen sig ι P hΓ ctx ((p.usage ·ᶜ δ) +ᶜ δ') (.cons t ts) (.cons q p A Θ) := by
  intro w σ H E V hσ hEV hE _ g E' hg
  have hS := Mode.erasesUncounted .oneOne
  have hc' : ∀ x, δ' x ∉ Mode.oneOne.erased → ((p.usage ·ᶜ δ) +ᶜ δ') x ∉ Mode.oneOne.erased :=
    fun x h h' => h (hS.add _ _ (by rw [Grade.modality.semiring.add_comm]; exact h'))
  have hE' : RunsAsSubst sig ι P H ctx δ' σ V := RunsAsSubst.of_counted ctx hc' hE
  have hg' : ∀ x, δ' x ∉ Mode.oneOne.erased → _ := fun x hx => hg x (hc' x hx)
  have hΘ := Telescope.subst_subst₀_of (Subst₀.Swaps.single t σ) Θ
  by_cases hp : p.usage ∈ Mode.oneOne.erased
  · obtain ⟨bs, H', R, hevs, hH', hruns⟩ := hts w σ (H ++ [.erased]) E V hσ
      ((hEV.of_counted hc').mono (List.prefix_append _ _)) (hE'.mono hd (List.prefix_append _ _))
      g E' hg'
    refine ⟨H.length :: bs, H', [] ++ R, ?_, (List.prefix_append _ _).trans hH',
      fun h => absurd hp h, ?_⟩
    · show EvalAll P w H E' (.cons _ _
        ((if p.usage ∈ Mode.oneOne.erased then (.erased : Target Γ.length) else _).rename g) _)
        _ _ _
      rw [ite_eq_left hp]
      exact .cons .erased hevs
    · rw [← hΘ]
      exact hruns
  · have hcδ : ∀ x, δ x ∉ Mode.oneOne.erased → ((p.usage ·ᶜ δ) +ᶜ δ') x ∉ Mode.oneOne.erased :=
      fun x h h' => h (hS.mul _ _ hp (hS.add _ _ h'))
    have hδ : RunsAsSubst sig ι P H ctx δ σ V := RunsAsSubst.of_counted ctx hcδ hE
    obtain ⟨a, H₁, R₁, hev, hH₁, hrun⟩ :=
      ht hp _ σ H E V hσ (hEV.of_counted hcδ) hδ g E' fun x hx => hg x (hcδ x hx)
    obtain ⟨bs, H', R₂, hevs, hH', hruns⟩ :=
      hts w σ H₁ E V hσ ((hEV.of_counted hc').mono hH₁) (hE'.mono hd hH₁) g E' hg'
    refine ⟨a :: bs, H', R₁ ++ R₂, ?_, hH₁.trans hH', fun _ => hrun.mono hd hH', ?_⟩
    · show EvalAll P w H E' (.cons _ _
        ((if p.usage ∈ Mode.oneOne.erased then (.erased : Target Γ.length) else _).rename g) _)
        _ _ _
      rw [ite_eq_right hp]
      exact .cons hev hevs
    · rw [← hΘ]
      exact hruns

/-! ## Conversion

A term valid at run time at a type is valid at every type of a sort equal to it: the two types have
the same relation of run time. -/

/-- A term valid at run time at a type is so at every type of a sort equal to it.

ADE: [`conv-▸⊩ʳ∷`][ADE], in `Graded/Erasure/LogicalRelation/Hidden.agda`. -/
theorem RunValidRen.conv {sig : Signature} {ι : Interpretation} {P : Program} {Γ : Scope}
    {hΓ : Γ.FirstOrder} {ctx : Context 0 Γ} {γ : GradeVector Γ.length} {t A B : Term 0 Γ}
    {κ : Universe 0} (hAB : ValidEqTypeΓ sig ι ctx A B) (hB : ValidTermΓ sig ι ctx B (.sort κ))
    (h : RunValidRen sig ι P hΓ ctx γ t A) : RunValidRen sig ι P hΓ ctx γ t B := by
  intro w σ H E V hσ hEV hE _ g E' hg
  obtain ⟨a, H', R, hev, hH, hrun⟩ := h w σ H E V hσ hEV hE g E' hg
  obtain ⟨hd, hAB'⟩ := hAB.2 σ σ hσ
  exact ⟨a, H', R, hev, hH, hrun.conv hd hAB' (hB.2 σ σ hσ)⟩

/-! ## Transports

A transport erases to the erasure of its term, which is valid at run time at the motive at the
second term of the equality.
A proof of the equality makes the motive at its two terms equal types, which have the same relations
of run time, and the transport is equal to its term in the second, by `(cast_⊨)` when the motive is
in a universe, so that both are related to the same addresses, by `(cong_®)`. -/

/-- A closed transport between two equal instances of its motive is related at the second to the
addresses to which its term is related at the first, whatever its proof. -/
theorem RunsAs.transp {sig : Signature} {ι : Interpretation} (hp : sig.Positions) {P : Program}
    {H : Heap} {a : Nat} {κ : Universe 0} {A t₁ t₂ : Term 0 []} {C : Term 0 (.var :: [])}
    (t : Term 0 []) {u : Term 0 []}
    (hC : ValidEqTerm₀ sig ι (C.subst₀ (Subst₀.single t₁)) (C.subst₀ (Subst₀.single t₂)) (.sort κ))
    (hu : ValidTerm₀ sig ι u (C.subst₀ (Subst₀.single t₁)))
    (h : RunsAs sig ι P H u a (C.subst₀ (Subst₀.single t₁))) :
    RunsAs sig ι P H (.transp A t₁ t₂ C κ t u) a (C.subst₀ (Subst₀.single t₂)) :=
  have hB := hC.symm.left
  .congr hB.sortType (ValidEqTerm₀.transp hp t hC hu) (h.conv hC.1.1 hC.sortType.2 hB)

/-- The cast of a term between two equal types is related at the second to the addresses to which
the term is related at the first, whatever its proof.
The cast is equal to the term in the second type, by `(cast_⊨)`, which reads the positions of the
signature and the meaning of the term in the first type, which the relation of run time does not
give.

RFC: `\circledR_{\mathsf{cast}}` -/
theorem RunsAs.cast {sig : Signature} {ι : Interpretation} (hp : sig.Positions) {P : Program}
    {H : Heap} {a : Nat} {κ : Universe 0} {A B : Term 0 []} (e : Term 0 []) {u : Term 0 []}
    (hT : ValidEqTerm₀ sig ι A B (.sort κ)) (hu : ValidTerm₀ sig ι u A)
    (h : RunsAs sig ι P H u a A) : RunsAs sig ι P H (.cast κ A B e u) a B :=
  .transp hp e hT hu h

/-- The transport of a term valid at run time at the motive at `t₁` is valid at run time at the
motive at `t₂`, with the grades of its term: its erasure is that of its term, and the truth clause
of the equality makes the motive at `t₁` and at `t₂` equal types. -/
theorem RunValidRen.transp {sig : Signature} {ι : Interpretation} (hp : sig.Positions)
    {P : Program} {Γ : Scope} {hΓ : Γ.FirstOrder} {ctx : Context 0 Γ}
    {γ : GradeVector Γ.length} {s : Quality}
    {l : Level 0} {κ : Universe 0} {A t₁ t₂ t u : Term 0 Γ} {C : Term 0 (.var :: Γ)}
    (hA : ValidTermΓ sig ι ctx A (.sort ⟨s, l⟩)) (ht₁ : ValidTermΓ sig ι ctx t₁ A)
    (ht₂ : ValidTermΓ sig ι ctx t₂ A) (hC : ValidTermΓ sig ι (ctx.var A) C (.sort κ))
    (ht : ValidTermΓ sig ι ctx t (.equality s l A t₁ t₂))
    (hu : ValidTermΓ sig ι ctx u (C.subst₀ (Subst₀.single t₁)))
    (h : RunValidRen sig ι P hΓ ctx γ u (C.subst₀ (Subst₀.single t₁))) :
    RunValidRen sig ι P hΓ ctx γ (.transp A t₁ t₂ C κ t u) (C.subst₀ (Subst₀.single t₂)) := by
  intro w σ H E V hσ hEV hE _ g E' hg
  obtain ⟨a, H', R, hev, hH, hrun⟩ := h w σ H E V hσ hEV hE g E' hg
  have hu' := hu.2 σ σ hσ
  rw [Term.subst_subst₀_of (Subst₀.Swaps.single _ _)] at hrun hu' ⊢
  exact ⟨a, H', R, hev, hH, .transp hp _
    (hC.motive_sort hσ (ValidTermΓ.equality_eq hA ht₁ ht₂ ht hσ)) hu' hrun⟩

end Sic.Core
