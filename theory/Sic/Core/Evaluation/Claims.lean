module

public import Sic.Core.Erasure.Ownership
public import Sic.Core.Evaluation.Paths

/-!
# Claims

This module defines the claims of the uniqueness at run time of annex 20 of RFC 36.
A value owned alone claims the addresses that it holds alone, `H; 𝒜 ⊢ ℓ ⊳ ℓ'`, itself, the fields
and the entries of the state that it stores at the requirement `1` and at a multiplicity other than
`0`, the cells of the variables of its scope that its closure owns alone and reads, as the
annotation `𝒜` of the heap gives the ownership and the usage of its scope, and what the value bound
by each cell that it claims claims.
A value whose positions are resumed claims what the value that it wraps claims, since it is a new
value that holds it alone, and what the cells of the scope of its closure that its closure owns
alone and that the resumption reads claim.
The uniqueness at run time compares the claims of the values owned alone with the references that
the reaches of `Sic/Core/Evaluation/Paths.lean` count: an address claimed is referred to at most
once.
A claim follows a reference that the reach of the value counts, so that what a value claims is in
its reach: the claims of a closure read the usage of its scope in the annotation, which its reach
reads too.

The annotation is valid for a heap, `⊢_φ_Σ H ◀ 𝒜`, when the branches of each closure have their
ownership under the ownership of its scope, and their usage under the usage of its scope, which the
evaluation gives each closure that it builds, from the corecursor that builds it, and likewise for
the closure of each value whose positions are resumed, with the usage of its resumption.
The heap shares the scopes of its closures that resume, `H shares 𝒜`, when none of them owns alone a
variable of its scope that it uses, since the values that a resumption builds have the scope of the
closure that it resumes.
A run keeps both properties of the annotation, its invariant.
The program has its ownership, `⊢ 𝒫 ◀ φ_Σ`, when each of its bodies has the ownership that `φ_Σ`
gives its constant.

ADE have no ownership, and no claims.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading Sic.Math

/-- `H; 𝒜 ⊢ ℓ ⊳ ℓ'`: the value at the address `ℓ` of the heap `H`, annotated by `𝒜`, claims the
address `ℓ'`, which it holds alone when it is owned alone. -/
inductive Heap.Claims (H : Heap) (𝒜 : Heap.Annotation) : Nat → Nat → Prop where
  /-- A value claims itself.
  RFC: `\mathsf{claim}.\mathsf{self}` -/
  | self (ℓ : Nat) : Heap.Claims H 𝒜 ℓ ℓ
  /-- A constructor claims what each field that it stores at the requirement `1` and at a
  multiplicity other than `0` claims.
  RFC: `\mathsf{claim}.c` -/
  | ctor {ℓ i k a b : Nat} {πs ϱs : List Multiplicity} {as : List Nat} {π : Multiplicity}
      (h : H[ℓ]? = some (.ctor i πs ϱs as)) (ha : as[k]? = some a) (hπ : πs[k]? = some π)
      (hπ₀ : π ≠ .zero) (hϱ : ϱs[k]? = some .one) (hb : Heap.Claims H 𝒜 a b) :
      Heap.Claims H 𝒜 ℓ b
  /-- A closure claims what each entry of its state that it stores at the requirement `1` and at a
  multiplicity other than `0` claims.
  RFC: `\mathsf{claim}.\mathsf{state}` -/
  | state {ℓ n k a b : Nat} {E : List Nat} {Ps : TargetCorecBranches n}
      {πs ϱs : List Multiplicity} {as : List Nat} {π : Multiplicity}
      (h : H[ℓ]? = some (.corec n E Ps πs ϱs as)) (ha : as[k]? = some a) (hπ : πs[k]? = some π)
      (hπ₀ : π ≠ .zero) (hϱ : ϱs[k]? = some .one) (hb : Heap.Claims H 𝒜 a b) :
      Heap.Claims H 𝒜 ℓ b
  /-- A closure claims what the cell of each variable of its scope that it owns alone and reads, as
  the annotation gives the ownership and the usage of its scope, claims.
  RFC: `\mathsf{claim}.\mathsf{scope}` -/
  | scope {ℓ n c b : Nat} {E : List Nat} {Ps : TargetCorecBranches n}
      {πs ϱs : List Multiplicity} {as : List Nat} (x : Fin n)
      (h : H[ℓ]? = some (.corec n E Ps πs ϱs as)) (hc : E[(x : Nat)]? = some c)
      (hδ : 𝒜.usage ℓ n x ≠ .zero) (hφ : 𝒜.ownership ℓ n x = .one) (hb : Heap.Claims H 𝒜 c b) :
      Heap.Claims H 𝒜 ℓ b
  /-- A cell claims what the value that it binds claims.
  RFC: `\mathsf{claim}.\mathsf{bind}` -/
  | cell {c a b : Nat} {π : Multiplicity} (h : H[c]? = some (.cell π a))
      (hb : Heap.Claims H 𝒜 a b) : Heap.Claims H 𝒜 c b
  /-- A value whose positions are resumed claims what the value that it wraps claims.
  RFC: `\mathsf{claim}.\varkappa` -/
  | wrapped {ℓ n j a b : Nat} {E : List Nat} {Ps : TargetCorecBranches n} {ks : ResumptionCases}
      (h : H[ℓ]? = some (.resumed n E Ps ks j a)) (hb : Heap.Claims H 𝒜 a b) :
      Heap.Claims H 𝒜 ℓ b
  /-- A value whose positions are resumed claims what the cell of each variable of the scope of its
  closure that the closure owns alone and that the resumption reads claims.
  RFC: `\mathsf{claim}.\varkappa\mathsf{scope}` -/
  | resumedScope {ℓ n a c b : Nat} {E : List Nat} {Ps : TargetCorecBranches n}
      {ks : ResumptionCases} {j : Nat} (x : Fin n) (h : H[ℓ]? = some (.resumed n E Ps ks j a))
      (hc : E[(x : Nat)]? = some c)
      (hδ : ((Resumption.codata ks j).factor ·ᶜ 𝒜.usage ℓ n) x ≠ .zero)
      (hφ : 𝒜.ownership ℓ n x = .one) (hb : Heap.Claims H 𝒜 c b) : Heap.Claims H 𝒜 ℓ b

/-- `H; 𝒜 ⊢ E ⊳_{φ;ν} ℓ`: a term that owns the variables of the environment `E` as `φ` gives and
reads them as `ν` allows claims the address `ℓ` through them.
RFC: `\mathsf{claim}_E` -/
def Heap.EnvClaims (H : Heap) (𝒜 : Heap.Annotation) {n : Nat} (E : List Nat)
    (φ ν : MultiplicityVector n) (ℓ : Nat) : Prop :=
  ∃ (x : Fin n) (c : Nat), E[(x : Nat)]? = some c ∧ φ x = .one ∧ ν x ≠ .zero ∧
    Heap.Claims H 𝒜 c ℓ

/-- `⊢_φ_Σ H ◀ 𝒜`: the annotation `𝒜` is valid for the heap `H`, given the ownership `φ_Σ` of each
constant.
The binder `Ω` stands for `φ_Σ`.
RFC: `\mathsf{valid}_{\mathcal{A}}` -/
def Heap.Annotation.Valid (Ω : Name → Multiplicity) (H : Heap) (𝒜 : Heap.Annotation) : Prop :=
  (∀ ℓ n E Ps πs ϱs as, H[ℓ]? = some (.corec n E Ps πs ϱs as) →
    TargetCorecBranches.Ownership Ω (𝒜.ownership ℓ n) Ps ∧
      TargetCorecBranches.Usage (𝒜.usage ℓ n) Ps) ∧
  ∀ ℓ n E Ps ks j a, H[ℓ]? = some (.resumed n E Ps ks j a) →
    TargetCorecBranches.Ownership Ω (𝒜.ownership ℓ n) Ps ∧
      TargetCorecBranches.ResumedUsage (𝒜.usage ℓ n) Ps ks j

/-- `P̄ shares φ; ν`: the branches `P̄` of a closure share their scope, owned as `φ` gives and read
as `ν` allows: when a branch resumes the closure, no variable of the scope that the closure uses is
owned alone.
The binder `Ps` stands for `P̄`.
RFC: `\mathsf{shared}_{\bar P}` -/
def TargetCorecBranches.ResumeShared {n : Nat} (φ ν : MultiplicityVector n)
    (Ps : TargetCorecBranches n) : Prop :=
  ∀ i k b, Ps.get i = some (k, b) → k.factor ≠ .zero → ∀ x, φ x = .one → ν x = .zero

/-- `H shares 𝒜`: the heap `H` annotated by `𝒜` shares the scopes of its closures that resume: none
of them owns alone a variable of its scope that it uses, as `𝒜` gives the ownership and the usage of
its scope, neither a corecursor one of whose branches resumes it, nor a value whose positions a
corecursor resumes, whose results then share the scope of this corecursor.
RFC: `\mathsf{shared}_{\mathcal{A}}` -/
def Heap.Annotation.ResumeShared (H : Heap) (𝒜 : Heap.Annotation) : Prop :=
  (∀ ℓ n E Ps πs ϱs as, H[ℓ]? = some (.corec n E Ps πs ϱs as) →
    TargetCorecBranches.ResumeShared (𝒜.ownership ℓ n) (𝒜.usage ℓ n) Ps) ∧
  ∀ ℓ n E Ps ks j a, H[ℓ]? = some (.resumed n E Ps ks j a) →
    TargetCorecBranches.ResumeShared (𝒜.ownership ℓ n) (𝒜.usage ℓ n) Ps ∧
      ((Resumption.codata ks j).factor ≠ .zero →
        ∀ x, 𝒜.ownership ℓ n x = .one → 𝒜.usage ℓ n x = .zero)

/-- What a run keeps of the annotation `𝒜` of the heap `H`: it is valid, given the ownership `φ_Σ`
of each constant, and no closure that resumes owns alone a variable of its scope that it uses.
The binder `Ω` stands for `φ_Σ`. -/
structure Heap.Annotation.Invariant (Ω : Name → Multiplicity) (H : Heap) (𝒜 : Heap.Annotation) :
    Prop where
  /-- The annotation is valid. -/
  valid : 𝒜.Valid Ω H
  /-- The closures that resume share their scope. -/
  shared : 𝒜.ResumeShared H

/-- `⊢ 𝒫 ◀ φ_Σ`: each body of the program, a closed term, has the ownership that `φ_Σ` gives its
constant.
The binder `Ω` stands for `φ_Σ`.
RFC: `\mathsf{own}_{\mathcal{P}}` -/
def Program.Ownership (𝒫 : Program) (Ω : Name → Multiplicity) : Prop :=
  ∀ f qs ps M, 𝒫 f qs ps = some M → Target.Ownership Ω (𝟘ᵛ : MultiplicityVector 0) (Ω f) M

/-! ## Inversions

A cell claims itself and what its value claims, and `↯` claims only itself. -/

theorem Heap.Claims.cell_inv {H : Heap} {g : Heap.Annotation} {c a b : Nat} {π : Multiplicity}
    (hc : H[c]? = some (.cell π a)) (h : Heap.Claims H g c b) : b = c ∨ Heap.Claims H g a b := by
  cases h with
  | self => exact .inl rfl
  | ctor h' | state h' | scope _ h' | wrapped h' | resumedScope _ h' => cases hc.symm.trans h'
  | cell h' hb =>
    cases hc.symm.trans h'
    exact .inr hb

theorem Heap.Claims.erased_inv {H : Heap} {g : Heap.Annotation} {ℓ b : Nat}
    (hℓ : H[ℓ]? = some .erased) (h : Heap.Claims H g ℓ b) : b = ℓ := by
  cases h with
  | self => rfl
  | ctor h' | state h' | scope _ h' | cell h' | wrapped h' | resumedScope _ h' =>
    cases hℓ.symm.trans h'

/-! ## Claims in the Reach

What a value or an environment claims is referred to by its reach. -/

/-- What a value claims is in its reach, and what a cell claims is the cell or in the reach of the
value that it binds.
RFC: `\mathsf{claim}.{⇝}`
RFC: `\mathsf{claim}.\mathsf{bind}_{⇝}` -/
theorem Heap.Claims.reach_ne_zero {H : Heap} {g : Heap.Annotation} {ℓ b : Nat}
    (h : Heap.Claims H g ℓ b) :
    (∀ U, Heap.ValueReach H g ℓ U → U b ≠ .zero) ∧
      ∀ π a U, H[ℓ]? = some (.cell π a) → Heap.ValueReach H g a U →
        (Demand.unit ℓ +ᶜ U) b ≠ .zero := by
  have hunit : ∀ ℓ : Nat, Demand.unit ℓ ℓ ≠ .zero := fun ℓ => by simp [Demand.unit] <;> decide
  induction h with
  | self ℓ =>
    refine ⟨fun U hU => ?_, fun π a U _ _ => Multiplicity.add_ne_zero_left _ _ (hunit ℓ)⟩
    cases hU with
    | erased => exact hunit ℓ
    | ctor | corec | resumed => exact Multiplicity.add_ne_zero_left _ _ (hunit ℓ)
  | ctor h ha hπ hπ₀ hϱ _ ih =>
    refine ⟨fun U hU => ?_, fun π a U hc _ => by cases h.symm.trans hc⟩
    cases hU with
    | erased h' | corec h' | resumed h' => cases h.symm.trans h'
    | ctor h' hs =>
      cases h.symm.trans h'
      exact Multiplicity.add_ne_zero_right _ _ (hs.ne_zero ha hπ hπ₀ ih.1)
  | state h ha hπ hπ₀ hϱ _ ih =>
    refine ⟨fun U hU => ?_, fun π a U hc _ => by cases h.symm.trans hc⟩
    cases hU with
    | erased h' | ctor h' | resumed h' => cases h.symm.trans h'
    | corec h' hE hs =>
      cases h.symm.trans h'
      exact Multiplicity.add_ne_zero_right _ _
        (Multiplicity.add_ne_zero_right _ _ (hs.ne_zero ha hπ hπ₀ ih.1))
  | scope x h hc hδ hφ _ ih =>
    refine ⟨fun U hU => ?_, fun π a U hc' _ => by cases h.symm.trans hc'⟩
    cases hU with
    | erased h' | ctor h' | resumed h' => cases h.symm.trans h'
    | corec h' hE hs =>
      cases h.symm.trans h'
      exact Multiplicity.add_ne_zero_right _ _
        (Multiplicity.add_ne_zero_left _ _ (hE.ne_zero x hc hδ ih.2))
  | cell h _ ih =>
    refine ⟨fun U hU => ?_, fun π a U hc hU => ?_⟩
    · cases hU with
      | erased h' | ctor h' | corec h' | resumed h' => cases h.symm.trans h'
    · cases h.symm.trans hc
      exact Multiplicity.add_ne_zero_right _ _ (ih.1 U hU)
  | wrapped h _ ih =>
    refine ⟨fun U hU => ?_, fun π a U hc _ => by cases h.symm.trans hc⟩
    cases hU with
    | erased h' | ctor h' | corec h' => cases h.symm.trans h'
    | resumed h' hE hw =>
      cases h.symm.trans h'
      exact Multiplicity.add_ne_zero_right _ _ (Multiplicity.add_ne_zero_right _ _ (ih.1 _ hw))
  | resumedScope x h hc hδ hφ _ ih =>
    refine ⟨fun U hU => ?_, fun π a U hc' _ => by cases h.symm.trans hc'⟩
    cases hU with
    | erased h' | ctor h' | corec h' => cases h.symm.trans h'
    | resumed h' hE hw =>
      cases h.symm.trans h'
      exact Multiplicity.add_ne_zero_right _ _
        (Multiplicity.add_ne_zero_left _ _ (hE.ne_zero x hc hδ ih.2))

/-- What a term claims through its environment is in the reach of the environment.
RFC: `\mathsf{claim}_E.{⇝}` -/
theorem Heap.EnvClaims.reach_ne_zero {H : Heap} {g : Heap.Annotation} {n : Nat} {E : List Nat}
    {φ ν : MultiplicityVector n} {b : Nat} (h : Heap.EnvClaims H g E φ ν b) {U : Demand}
    (hU : Heap.EnvReach H g E ν U) : U b ≠ .zero := by
  obtain ⟨x, c, hc, -, hν, hb⟩ := h
  exact hU.ne_zero x hc hν hb.reach_ne_zero.2

/-! ## Extension

The claims hold in each heap that extends their heap, under an annotation that extends theirs, and
back, for a value or an environment that the smaller heap reaches. -/

/-- The claims of a value hold in each heap that extends its heap.
RFC: `\mathsf{claim}.{\sqsubseteq}` -/
theorem Heap.Claims.mono {H H' : Heap} {g g' : Heap.Annotation} (hH : H.Extends H')
    (hg : Heap.Annotation.Extends H g g') {ℓ b : Nat} (h : Heap.Claims H g ℓ b) :
    Heap.Claims H' g' ℓ b := by
  induction h with
  | self ℓ => exact .self ℓ
  | ctor h ha hπ hπ₀ hϱ _ ih => exact .ctor (hH.getElem? h) ha hπ hπ₀ hϱ ih
  | state h ha hπ hπ₀ hϱ _ ih => exact .state (hH.getElem? h) ha hπ hπ₀ hϱ ih
  | scope x h hc hδ hφ _ ih =>
    have hℓ := (List.getElem?_eq_some_iff.1 h).1
    exact .scope x (hH.getElem? h) hc (by rw [(hg _ hℓ).2]; exact hδ)
      (by rw [(hg _ hℓ).1]; exact hφ) ih
  | cell h _ ih => exact .cell (hH.getElem? h) ih
  | wrapped h _ ih => exact .wrapped (hH.getElem? h) ih
  | resumedScope x h hc hδ hφ _ ih =>
    have hℓ := (List.getElem?_eq_some_iff.1 h).1
    exact .resumedScope x (hH.getElem? h) hc (by rw [(hg _ hℓ).2]; exact hδ)
      (by rw [(hg _ hℓ).1]; exact hφ) ih

/-- A value claims in a heap that extends its heap only what it claims in its heap.
RFC: `\mathsf{claim}.{\sqsupseteq}` -/
theorem Heap.Claims.of_extends {H H' : Heap} {g g' : Heap.Annotation} (hH : H.Extends H')
    (hg : Heap.Annotation.Extends H g g') {ℓ b : Nat} (h : Heap.Claims H' g' ℓ b) :
    ((∃ U, Heap.ValueReach H g ℓ U) ∨
      ∃ π a U, H[ℓ]? = some (.cell π a) ∧ Heap.ValueReach H g a U) → Heap.Claims H g ℓ b := by
  induction h with
  | self ℓ => exact fun _ => .self ℓ
  | ctor h' ha hπ hπ₀ hϱ _ ih =>
    rintro (⟨U, hU⟩ | ⟨π, a, U, hc, -⟩)
    · cases hU with
      | erased h | corec h | resumed h => cases (hH.getElem? h).symm.trans h'
      | ctor h hs =>
        cases (hH.getElem? h).symm.trans h'
        exact .ctor h ha hπ hπ₀ hϱ (ih (.inl (hs.get ha)))
    · cases (hH.getElem? hc).symm.trans h'
  | state h' ha hπ hπ₀ hϱ _ ih =>
    rintro (⟨U, hU⟩ | ⟨π, a, U, hc, -⟩)
    · cases hU with
      | erased h | ctor h | resumed h => cases (hH.getElem? h).symm.trans h'
      | corec h hE hs =>
        cases (hH.getElem? h).symm.trans h'
        exact .state h ha hπ hπ₀ hϱ (ih (.inl (hs.get ha)))
    · cases (hH.getElem? hc).symm.trans h'
  | scope x h' hc hδ hφ _ ih =>
    rintro (⟨U, hU⟩ | ⟨π, a, U, hc', -⟩)
    · cases hU with
      | erased h | ctor h | resumed h => cases (hH.getElem? h).symm.trans h'
      | corec h hE hs =>
        cases (hH.getElem? h).symm.trans h'
        have hℓ := (List.getElem?_eq_some_iff.1 h).1
        exact .scope x h hc (by rw [← (hg _ hℓ).2]; exact hδ) (by rw [← (hg _ hℓ).1]; exact hφ)
          (ih (.inr (hE.get x hc)))
    · cases (hH.getElem? hc').symm.trans h'
  | cell h' _ ih =>
    rintro (⟨U, hU⟩ | ⟨π, a, U, hc, hU⟩)
    · cases hU with
      | erased h | ctor h | corec h | resumed h => cases (hH.getElem? h).symm.trans h'
    · cases (hH.getElem? hc).symm.trans h'
      exact .cell hc (ih (.inl ⟨U, hU⟩))
  | wrapped h' _ ih =>
    rintro (⟨U, hU⟩ | ⟨π, a, U, hc, -⟩)
    · cases hU with
      | erased h | ctor h | corec h => cases (hH.getElem? h).symm.trans h'
      | resumed h hE hw =>
        cases (hH.getElem? h).symm.trans h'
        exact .wrapped h (ih (.inl ⟨_, hw⟩))
    · cases (hH.getElem? hc).symm.trans h'
  | resumedScope x h' hc hδ hφ _ ih =>
    rintro (⟨U, hU⟩ | ⟨π, a, U, hc', -⟩)
    · cases hU with
      | erased h | ctor h | corec h => cases (hH.getElem? h).symm.trans h'
      | resumed h hE hw =>
        cases (hH.getElem? h).symm.trans h'
        have hℓ := (List.getElem?_eq_some_iff.1 h).1
        exact .resumedScope x h hc (by rw [← (hg _ hℓ).2]; exact hδ)
          (by rw [← (hg _ hℓ).1]; exact hφ) (ih (.inr (hE.get x hc)))
    · cases (hH.getElem? hc').symm.trans h'

/-- A term claims through its environment in a heap that extends its heap only what it claims in its
heap.
RFC: `\mathsf{claim}_E.{\sqsupseteq}` -/
theorem Heap.EnvClaims.of_extends {H H' : Heap} {g g' : Heap.Annotation} (hH : H.Extends H')
    (hg : Heap.Annotation.Extends H g g') {n : Nat} {E : List Nat} {φ ν : MultiplicityVector n}
    {b : Nat} (h : Heap.EnvClaims H' g' E φ ν b) {U : Demand} (hU : Heap.EnvReach H g E ν U) :
    Heap.EnvClaims H g E φ ν b := by
  obtain ⟨x, c, hc, hφ, hν, hb⟩ := h
  exact ⟨x, c, hc, hφ, hν, hb.of_extends hH hg (.inr (hU.get x hc))⟩

/-! ## Usages

The claims of an environment depend only on the variables that its usage reads. -/

theorem Heap.EnvClaims.imp {H : Heap} {g : Heap.Annotation} {n : Nat} {E : List Nat}
    {φ ν ν' : MultiplicityVector n} {b : Nat} (h : Heap.EnvClaims H g E φ ν b)
    (hν : ∀ x, ν x ≠ .zero → ν' x ≠ .zero) : Heap.EnvClaims H g E φ ν' b := by
  obtain ⟨x, c, hc, hφ, hx, hb⟩ := h
  exact ⟨x, c, hc, hφ, hν x hx, hb⟩

end Sic.Core
