module

public import Sic.Grading.Mode
public import Sic.Math.Set

/-!
# Sets of Grades

This module defines the sets of grades of annex 11 of RFC 36: the greatest lower bound of a set of
grades, which the usage of the recursion of the data and codata types takes over all the shapes of a
term, and the sets of the grades of the positions that a term checked in a mode checks in a more
erased mode, which the erasure replaces.
It gives with them the multiplicity of a grade on the axis of a mode, `0` on these sets.

ADE define the greatest lower bound of a sequence of grades rather than of a set
([`Greatest-lower-bound`][ADE], in `Graded/Modality.agda`), and state that the multiplication
commutes with it as a field of [`Has-well-behaved-GLBs`][ADE], a property that a modality may have,
which this module proves of the grades.
ADE have no such sets of grades: their extraction erases a position when its grade is
[`𝟘`][ADE] ([`erase`][ADE], in `Graded/Erasure/Extraction.agda`).
-/

@[expose] public section

namespace Sic.Grading

open Sic.Math

/-! ## Greatest Lower Bounds

Every non-empty decidable set of grades has a greatest lower bound, its meet, which the usage of the
recursion of the data and codata types takes over all the shapes of a term. -/

namespace Grade

/-- `q` is the greatest lower bound of the set `S` of grades, written `⋀ S`.
RFC: `\textstyle\bigwedge_p`

ADE: [`Greatest-lower-bound`][ADE], in `Graded/Modality.agda`. -/
def IsGLB (S : Set Grade) (q : Grade) : Prop :=
  (∀ p, p ∈ S → q ≤ p) ∧ ∀ r, (∀ p, p ∈ S → r ≤ p) → r ≤ q

/-- The seven grades, in a list. -/
def all : List Grade :=
  [noneNone, noneLinear, noneUnrestricted, linearLinear, linearUnrestricted, affineLinear,
    unrestrictedUnrestricted]

theorem mem_all (p : Grade) : p ∈ all := by
  rcases cases p with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [all]

theorem isGLB_foldl (L : List Grade) : ∀ g : Grade,
    IsGLB { p | p = g ∨ p ∈ L } (L.foldl (· ⊓ ·) g) := by
  have meet_le : ∀ g x : Grade, g ⊓ x ≤ g ∧ g ⊓ x ≤ x := by decide
  induction L with
  | nil =>
    intro g
    refine ⟨?_, fun r h => h g (Or.inl rfl)⟩
    intro p hp
    rcases hp with hp | hp
    · rw [hp]
      exact le_refl g
    · cases hp
  | cons x xs ih =>
    intro g
    obtain ⟨h₁, h₂⟩ := ih (g ⊓ x)
    refine ⟨?_, ?_⟩
    · intro p hp
      rcases hp with hp | hp
      · rw [hp]
        exact le_trans _ _ _ (h₁ (g ⊓ x) (Or.inl rfl)) (meet_le g x).1
      · rcases List.mem_cons.1 hp with hp | hp
        · rw [hp]
          exact le_trans _ _ _ (h₁ (g ⊓ x) (Or.inl rfl)) (meet_le g x).2
        · exact h₁ p (Or.inr hp)
    · intro r h
      apply h₂
      intro p hp
      rcases hp with hp | hp
      · rw [hp]
        exact (modality.le_meet_iff g x r).1 ⟨h g (Or.inl rfl), h x (Or.inr List.mem_cons_self)⟩
      · exact h p (Or.inr (List.mem_cons_of_mem _ hp))

/-- Every non-empty decidable set of grades has a greatest lower bound.
RFC: `\textstyle\bigwedge_p`
The set is decidable, which the proof needs to compute the bound without the axiom of choice; the
sets of grades that a rule computes are. -/
theorem exists_isGLB (S : Set Grade) [DecidablePred (· ∈ S)] (h : ∃ p, p ∈ S) :
    ∃ g, IsGLB S g := by
  obtain ⟨p₀, h₀⟩ := h
  let L := all.filter (fun p => decide (p ∈ S))
  have mem : ∀ p, p ∈ S ↔ p ∈ L := by
    intro p
    simp only [L, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => ⟨mem_all p, h⟩, fun h => h.2⟩
  have hL : p₀ ∈ L := (mem p₀).1 h₀
  refine ⟨L.foldl (· ⊓ ·) p₀, ?_, ?_⟩
  · intro p hp
    exact (isGLB_foldl L p₀).1 p (Or.inr ((mem p).1 hp))
  · intro r hr
    apply (isGLB_foldl L p₀).2
    intro p hp
    rcases hp with hp | hp
    · rw [hp]; exact hr p₀ h₀
    · exact hr p ((mem p).2 hp)

/-- The set of the grades of a family. -/
def range {I : Type} (p : I → Grade) : Set Grade :=
  { x | ∃ i, p i = x }

/-- The greatest lower bound of a family is superadditive.
RFC: `\textstyle\bigwedge{+}_p` -/
theorem glb_add {I : Type} (p q : I → Grade) {g h k : Grade} (hg : IsGLB (range p) g)
    (hh : IsGLB (range q) h) (hk : IsGLB (range fun i => p i + q i) k) : g + h ≤ k :=
  hk.2 (g + h) fun _ ⟨i, hi⟩ => hi ▸ add_le_add _ _ _ _ (hg.1 (p i) ⟨i, rfl⟩) (hh.1 (q i) ⟨i, rfl⟩)

/-- The multiplication by a grade commutes with the greatest lower bound of a family indexed by a
non-empty set.
RFC: `\textstyle\bigwedge{\cdot}_p`

ADE: [`·-GLBˡ`][ADE], in `Graded/Modality.agda`. -/
theorem glb_mul {I : Type} (p : I → Grade) (i₀ : I) (r : Grade) {g : Grade}
    (hg : IsGLB (range p) g) : IsGLB (range fun i => r * p i) (r * g) := by
  refine ⟨fun _ ⟨i, hi⟩ => hi ▸ mul_le_mul_left r _ _ (hg.1 (p i) ⟨i, rfl⟩), ?_⟩
  intro l hl
  have filter_has_least : ∀ r l : Grade, (∃ p, l ≤ r * p) → ∃ f, ∀ p, l ≤ r * p ↔ f ≤ p := by
    decide
  obtain ⟨f, hf⟩ := filter_has_least r l ⟨p i₀, hl _ ⟨i₀, rfl⟩⟩
  exact (hf g).2 (hg.2 f fun x ⟨i, hi⟩ => hi ▸ (hf (p i)).1 (hl _ ⟨i, rfl⟩))

end Grade

/-! ## Grades of the Erased Positions

A term checked in a mode checks some of its positions in a more erased mode, by their grades, and
the erasure replaces these positions. -/

namespace Mode

/-- `S^m`: the grades of the positions that a term checked in the mode `m` checks in a more erased
mode.
RFC: `\mathsf{uncounted}_m` -/
def erased (m : Mode) : Set Grade := { p | m ⊙ p ≠ m }

instance (m : Mode) : DecidablePred (· ∈ m.erased) :=
  fun p => inferInstanceAs (Decidable (m ⊙ p ≠ m))

/-- The three sets `S^m`.
RFC: `\mathsf{values}_m` -/
theorem erased_values :
    (∀ p, p ∈ oneOne.erased ↔ p.run = .zero) ∧
    (∀ p, p ∈ zeroOne.erased ↔ p = Grade.zero) ∧
    (∀ p, p ∉ zeroZero.erased) := by
  decide

/-- A grade whose mode is not `1₁` is erased in the mode `1₁`. -/
theorem oneOne_erased_of_mode_ne {p : Grade} (h : p.mode ≠ .oneOne) : p ∈ oneOne.erased :=
  (by decide : ∀ p : Grade, p.mode ≠ .oneOne → p ∈ oneOne.erased) p h

/-- A grade whose mode is `1₁` is not erased in the mode `1₁`. -/
theorem oneOne_not_erased_of_mode_eq {p : Grade} (h : p.mode = .oneOne) : p ∉ oneOne.erased :=
  (by decide : ∀ p : Grade, p.mode = .oneOne → p ∉ oneOne.erased) p h

end Mode

/-- A set `S` of grades is erasable in the mode `m`: it has the laws that the absence of the erased
variables of a term checked in this mode reads. -/
structure ErasesUncounted (m : Mode) (S : Set Grade) : Prop where
  /-- The grade `⌜m⌝` is not erased.
  RFC: `\mathsf{uncounted}_S.\mathsf{grade}` -/
  grade : m.grade ∉ S
  /-- A grade above a grade of `S` is in `S`.
  RFC: `\mathsf{uncounted}_S.{\le}` -/
  le : ∀ p q : Grade, p ≤ q → p ∈ S → q ∈ S
  /-- The first part of a sum in `S` is in `S`.
  RFC: `\mathsf{uncounted}_S.{+}` -/
  add : ∀ p q : Grade, p + q ∈ S → p ∈ S
  /-- A product in `S` whose first factor is not in `S` has its second factor in `S`.
  RFC: `\mathsf{uncounted}_S.{\cdot}` -/
  mul : ∀ p q : Grade, p ∉ S → p * q ∈ S → q ∈ S
  /-- A product of which a factor is in `S` is in `S`.
  RFC: `\mathsf{uncounted}_S.\mathsf{factor}` -/
  factor : ∀ p q : Grade, p ∈ S ∨ q ∈ S → p * q ∈ S
  /-- A grade not in `S` keeps the mode `m`, in which the term of a field of this grade is checked.
  RFC: `\mathsf{uncounted}_S.{\odot}` -/
  mode : ∀ p : Grade, p ∉ S → m ⊙ p = m

/-- The set `S^m` is erasable in the mode `m`.
RFC: `\mathsf{erases}_m` -/
theorem Mode.erasesUncounted (m : Mode) : ErasesUncounted m m.erased where
  grade := by revert m; decide
  le := by revert m; decide
  add := by revert m; decide
  mul := by revert m; decide
  factor := by revert m; decide
  mode := fun _ h => Decidable.of_not_not h

theorem Mode.oneOne_odot_mul :
    ∀ r p : Grade, r * p ∉ Mode.oneOne.erased → (Mode.oneOne ⊙ r) ⊙ p = .oneOne := by
  decide

theorem Mode.grade_odot_of_not_erased :
    ∀ p : Grade, p ∉ Mode.oneOne.erased → (Mode.oneOne ⊙ p).grade = Grade.one := by
  decide

/-! ## Counted Uses

A mode chooses an axis of the uses of a grade, at run time or in total, on which one use of a sum or
of a product, neither fewer nor more, is one use of the parts of which it is made. -/

/-- `count_m(p)`: the multiplicity of the grade `p` on the axis of the mode `m`, the one at run time
in the mode `11ᵐ`, the total one in the mode `01ᵐ`, and `0` in the mode `00ᵐ`, which counts no use.
RFC: `\mathsf{count}_m` -/
def Mode.count : Mode → Grade → Multiplicity
  | .oneOne, p => p.run
  | .zeroOne, p => p.total
  | .zeroZero, _ => .zero

/-- The set `S^m` of a mode other than `00ᵐ` holds the grades without use on the axis of `m`. -/
theorem Mode.mem_erased_iff_count :
    ∀ m : Mode, m ≠ .zeroZero → ∀ p : Grade, p ∈ m.erased ↔ m.count p = .zero := by
  decide

/-- A grade that allows one use on the axis of a mode is not erased in this mode. -/
theorem Mode.not_mem_erased_of_count : ∀ (m : Mode) (p : Grade),
    m.count p = .one → p ∉ m.erased := by
  decide

/-- One use of a sum is a use of one of its parts, the other one having none. -/
theorem Mode.count_add_eq_one : ∀ (m : Mode) (p q : Grade), m.count (p + q) = .one →
    (m.count p = .one ∧ q ∈ m.erased) ∨ (p ∈ m.erased ∧ m.count q = .one) := by
  decide

/-- The factors of a product used once are used once. -/
theorem Mode.count_mul_eq_one : ∀ (m : Mode) (p q : Grade),
    m.count (p * q) = .one → m.count p = .one ∧ m.count q = .one := by
  decide

/-- A grade above a grade that allows one use, neither fewer nor more, allows one too. -/
theorem Mode.count_eq_one_of_le : ∀ (m : Mode) (p q : Grade),
    p ≤ q → m.count p = .one → m.count q = .one := by
  decide

theorem Mode.count_zero_ne_one : ∀ μ : Mode, μ.count Grade.zero ≠ .one := by
  decide

theorem Mode.odot_one : ∀ m : Mode, m ⊙ .one = m := by
  decide

/-- A product with no use, whose second factor counts one, has a first factor without use. -/
theorem Mode.mem_erased_of_mul {μ : Mode} {p q : Grade} (hq : q ∉ μ.erased)
    (h : p * q ∈ μ.erased) : p ∈ μ.erased :=
  (by decide : ∀ (μ : Mode) (p q : Grade), q ∉ μ.erased → p * q ∈ μ.erased → p ∈ μ.erased)
    μ p q hq h

theorem Mode.mem_erased_of_foldr {μ : Mode} : {es : List Grade} →
    es.foldr (· + ·) Grade.zero ∈ μ.erased → ∀ {j : Nat} {e : Grade}, es[j]? = some e →
      e ∈ μ.erased
  | _ :: _, h, 0, _, he => Option.some.inj he ▸ μ.erasesUncounted.add _ _ h
  | e :: es, h, _ + 1, _, he =>
    mem_erased_of_foldr (es := es) (μ.erasesUncounted.add _ e
      (Grade.modality.semiring.add_comm e _ ▸ h)) (List.getElem?_cons_succ ▸ he)

/-- One use of the sum of a list is one use of one of its grades, the others having none. -/
theorem Mode.exists_count_of_foldr {μ : Mode} : {es : List Grade} →
    μ.count (es.foldr (· + ·) Grade.zero) = .one →
      ∃ (j : Nat) (e : Grade), es[j]? = some e ∧ μ.count e = .one ∧
        ∀ (j' : Nat) (e' : Grade), j' ≠ j → es[j']? = some e' → e' ∈ μ.erased
  | [], h => absurd h (Mode.count_zero_ne_one μ)
  | e :: es, h => by
    rcases Mode.count_add_eq_one μ e _ h with ⟨h, h₀⟩ | ⟨h₀, h⟩
    · refine ⟨0, e, rfl, h, fun j' e' hj he => ?_⟩
      cases j' with
      | zero => exact absurd rfl hj
      | succ j' => exact Mode.mem_erased_of_foldr h₀ (List.getElem?_cons_succ ▸ he)
    · obtain ⟨j, e', he', h, hes⟩ := exists_count_of_foldr h
      refine ⟨j + 1, e', he', h, fun j' e₁ hj he => ?_⟩
      cases j' with
      | zero => exact Option.some.inj he ▸ h₀
      | succ j' => exact hes j' e₁ (fun h => hj (congrArg _ h)) (List.getElem?_cons_succ ▸ he)

end Sic.Grading
