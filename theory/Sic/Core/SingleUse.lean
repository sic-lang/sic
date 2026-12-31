module

public import Sic.Core.Once
public import Sic.Core.Usage
import Sic.Core.Absence.Modes
import Sic.Core.Results.Functionality
import Sic.Core.SingleUse.Sets
import Sic.Core.Usage.Inversion

/-!
# Single Use of the Permissions

This module proves the single use of annex 19 of RFC 36: a term uses once, as `Sic/Core/Once.lean`
defines it, each variable whose grade allows one use, neither fewer nor more, at run time or in
total, and a branch of a recursor uses once each field of which the recursor allows one use.

It also proves what the usage states of the two terms that take a use without an occurrence.
The usage gives the corecursor of a block without destructor at every bound in the image of the
mode, and a recursor each of whose branches uses a recursive result too when its branches use no
variable of the scope and the recursive results of each branch count the grade of the mode at least:
it then sees no difference between a use that they take and none.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading Sic.Math

/-! ## Single Use of the Permissions

A term uses once each variable of which its grades allow one use, on each axis that its mode counts,
and a branch of a recursor each field of which the recursor allows one use. -/

/-- A term checked in a mode that counts the uses that `μ` counts uses once, on the axis
of `μ`, each variable whose grade allows one use there.
The hypothesis `hx` holds of no variable in the mode `00ᵐ`, which counts no use, so that `μ` is
`01ᵐ`, in the modes `01ᵐ` and `11ᵐ`, or `11ᵐ`, in the mode `11ᵐ`.
RFC: `\mathsf{once}` -/
theorem Usage.once {sig : Signature} (hd : sig.Distinct) {k : Nat} {Γ : Scope}
    {γ : GradeVector Γ.length} {m μ : Mode} {t : Term k Γ} (hm : m ·ᵐ μ = μ) (hΓ : Γ.FirstOrder)
    {x : Fin Γ.length} (h : Usage sig γ m t) (hx : μ.count (γ x) = .one) :
    Term.Once sig μ hΓ { y | y = x } t :=
  Usage.once_in hd hm hΓ h ⟨x, rfl, hx, fun _ hy hne => absurd hy hne⟩

/-- A branch of a recursor uses once each field of which the recursor allows one
use, the field at the position `l` of the constructor, whose grade in the branch is `r` times that
of its parameter `p`.
The use is one of the variable of the field, or one of its recursive result, when it has one whose
factor counts a use, which stands for a use of the field.
RFC: `\mathsf{once}_{\mathsf{field}}` -/
theorem Usage.once_field {sig : Signature} (hd : sig.Distinct) {k : Nat} {Γ : Scope}
    {γ : GradeVector Γ.length} {m μ : Mode} (hm : m ·ᵐ μ = μ) (hΓ : Γ.FirstOrder)
    {decl : TypeDeclaration} {D : Name} {T : DataType decl.sorts decl.grades decl.levels decl.scope}
    {qs : List Quality} {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ decl.scope}
    {r ς χ : Grade} {κ : Universe k} {t : Term k Γ} {Cs : Motives k Γ} {us : Branches k Γ}
    (h : Usage sig γ m (.recursor r ς χ D qs ls ps as t κ Cs us))
    (hT : sig.HasDataType D decl T) (hI : decl.AsMany qs ls ps) (c : decl.DataCase)
    {R : Telescope k ((Γ.extend decl.varyingParams.length).extend (c.con.params hI.inst).length)
      (c.con.nestResultParams hI.inst decl.names)} {πs : List Grade}
    (hR : Constructor.ResultTypes sig ⟨κ.quality, r, ς⟩ c.con hI.inst decl.names hI.levelSubst
      (as.boundVarying decl.varying) (decl.motivesLifting hI as κ.level χ Cs) R πs)
    {l : Nat} {p : Parameter} (hp : (c.con.params hI.inst)[l]? = some p)
    (hl : μ.count (r * p.usage) = .one) {v a b : Nat}
    {u : Term k (((Γ.extend v).extend a).extend b)} (hu : us.get c.i = some ⟨v, a, b, u⟩) :
    Term.Once sig μ (((hΓ.extend v).extend a).extend b)
      ({ y | (y : Nat) + (l + 1) = a + b } ∪
        { y | ∃ j π, (Telescope.nestPositions ((c.con.fields hI.inst).nest decl.names) 0)[j]? =
          some l ∧ πs[j]? = some π ∧ π ∉ μ.erased ∧ (y : Nat) + (j + 1) = b }) u := by
  obtain ⟨hI', _, _, δs, gs, πs', -, -, -, hR', hub, hg, -, -, -, hus⟩ :=
    Usage.inv_recursor hd hT h rfl
  obtain ⟨u', hu'⟩ := hus c
  cases Option.some.inj (hu.symm.trans hu')
  obtain ⟨R', hR'⟩ := hR' c
  obtain ⟨-, hπ⟩ := Terms.ResultTypes.unique hd hR hR'
  subst hπ
  have hlt : l < (c.con.params hI.inst).length := (List.getElem?_eq_some_iff.1 hp).1
  have hns : ((c.con.fields hI.inst).nest decl.names).length = (c.con.params hI.inst).length :=
    Telescope.length_nest _ _
  have hπs : (πs' c.i).length = (c.con.nestResultParams hI.inst decl.names).length :=
    Terms.ResultTypes.length_factors hR
  have hes : ((us.grades c.i).map (m.grade * ·)).length =
      (c.con.nestResultParams hI.inst decl.names).length := by
    rw [List.length_map, Branches.length_grades hu']
  have hpos : (Telescope.nestPositions ((c.con.fields hI.inst).nest decl.names) 0).length =
      (c.con.nestResultParams hI.inst decl.names).length :=
    Telescope.length_nestPositions _ _ hns 0
  have hlen := Scope.length_extend_extend_extend Γ decl.varyingParams.length
    (c.con.params hI.inst).length (c.con.nestResultParams hI.inst decl.names).length
  refine Usage.once_in hd hm _ (hub c _ hu') ?_
  have hfield := fun (y : Fin _) (hy : (y : Nat) + (l + 1) = (c.con.params hI.inst).length +
      (c.con.nestResultParams hI.inst decl.names).length) => GradeVector.extendResults_field
    ((δs c.i).extendParams (m.grade * r) decl.varyingParams) (gs c.i)
    (Telescope.resultGrades ((c.con.fields hI.inst).nest decl.names)
      ((us.grades c.i).map (m.grade * ·))) ((c.con.fields hI.inst).nest decl.names)
    (c.con.params hI.inst) hlt (y := y) hy
  -- The grade of the result at the position `j` of the results, that of the field `l`, and what its
  -- uses count for the field.
  have hresult : ∀ {j : Nat} {π : Grade},
      (Telescope.nestPositions ((c.con.fields hI.inst).nest decl.names) 0)[j]? = some l →
      (πs' c.i)[j]? = some π → ∃ e, Telescope.resultGrades ((c.con.fields hI.inst).nest decl.names)
          (List.zipWith (· * ·) ((us.grades c.i).map (m.grade * ·)) (πs' c.i)) l = e * π ∧
        ∀ y : Fin _, (y : Nat) + (j + 1) = (c.con.nestResultParams hI.inst decl.names).length →
          ((((δs c.i).extendParams (m.grade * r) decl.varyingParams).extendGrades (gs c.i)
            (c.con.params hI.inst)).extendResults
              (Telescope.resultGrades ((c.con.fields hI.inst).nest decl.names)
                ((us.grades c.i).map (m.grade * ·))) ((c.con.fields hI.inst).nest decl.names)
              (c.con.params hI.inst)) y = e := fun {j π} hj hπ => by
    have hj' : j < ((us.grades c.i).map (m.grade * ·)).length := by
      have := (List.getElem?_eq_some_iff.1 hπ).1
      omega
    refine ⟨_, (Telescope.resultGrades_of_index hj (List.getElem?_eq_getElem hj') hπ).2,
      fun y hy => ?_⟩
    rw [GradeVector.extendResults_result _ _ _ _ hy, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hj']
    rfl
  have hc : ∀ μ m : Mode, ∀ q : Grade, m ·ᵐ μ = μ → μ.count q = .one →
      μ.count (m.grade * q) = .one := by decide
  have h₁ := Mode.count_eq_one_of_le μ _ _ (hg c l p hp)
    (Grade.modality.semiring.mul_assoc _ r _ ▸ hc μ m _ hm hl)
  have hr := Mode.not_mem_erased_of_count μ r (Mode.count_mul_eq_one μ _ _ hl).1
  rcases Mode.count_add_eq_one μ _ _ h₁ with ⟨h₁, h₀⟩ | ⟨h₀, h₁⟩
  · refine ⟨⟨(c.con.params hI.inst).length - (l + 1) +
      (c.con.nestResultParams hI.inst decl.names).length, by omega⟩,
      .inl (by simp only [Set.mem_ofPred]; omega), ?_, ?_⟩
    · rw [hfield _ (by
        show _ - (l + 1) + _ + (l + 1) = _
        omega)]
      exact h₁
    · rintro y (hy | ⟨j, π, hj, hπ, hπμ, hy⟩) hne
      · exact absurd (Fin.ext (by simp only [Set.mem_ofPred] at hy; dsimp only; omega)) hne
      · obtain ⟨e, he, hV⟩ := hresult hj hπ
        rw [hV y hy]
        exact Mode.mem_erased_of_mul hπμ (he ▸ Mode.mem_erased_of_mul hr h₀)
  · have h₁ := (Mode.count_mul_eq_one μ _ _ h₁).1
    by_cases hm : 0 + l ∈ Telescope.nestPositions ((c.con.fields hI.inst).nest decl.names) 0
    · rw [Nat.zero_add] at hm
      obtain ⟨j, hj⟩ := List.getElem?_of_mem hm
      have hjl := (List.getElem?_eq_some_iff.1 hj).1
      have hπ := List.getElem?_eq_getElem (show j < (πs' c.i).length by omega)
      obtain ⟨e, he, hV⟩ := hresult hj hπ
      rw [he] at h₁
      obtain ⟨h₁, hπ₁⟩ := Mode.count_mul_eq_one μ _ _ h₁
      refine ⟨⟨(c.con.nestResultParams hI.inst decl.names).length - (j + 1), by omega⟩,
        .inr ⟨j, _, hj, hπ, Mode.not_mem_erased_of_count μ _ hπ₁, by dsimp only; omega⟩, ?_, ?_⟩
      · rw [hV _ (by dsimp only; omega)]
        exact h₁
      · rintro y (hy | ⟨j', π, hj', -, -, hy⟩) hne
        · rw [hfield y hy]
          exact h₀
        · obtain rfl := Telescope.nestPositions_inj _ hj hj'
          exact absurd (Fin.ext (by dsimp only; omega)) hne
    · rw [Telescope.resultGrades_of_not_mem _ _ 0 l hm] at h₁
      exact absurd h₁ (Mode.count_zero_ne_one μ)

/-! ## Uses of the Two Terms

The corecursor of a block without destructor is used at every bound in the image of the mode, and so
is a recursor whose branches use no variable of the scope, when the recursive results of each branch
count the grade of the mode at least: their usage states nothing else of the bound.
None of these uses is an occurrence, since the same terms are used at the bound `𝟘ᶜ`. -/

/-- A recursor each of whose branches uses no variable of the scope, and whose
recursive results count the grade of the mode at least, is used at every bound in the image of the
mode.
Such a bound `δ` may hold a use of a variable of the scope, which the recursive results of each
branch stand for.
A recursor on a block without constructor has no branch, and satisfies the hypothesis `hπ` of the
branches.
RFC: `\mathsf{drop}_{\mathsf{rec}}` -/
theorem Usage.drop_rec {sig : Signature} {k : Nat} {Γ : Scope} {decl : TypeDeclaration} {D : Name}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
    {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ decl.scope} {r ς χ : Grade}
    {κ : Universe k} {t : Term k Γ} {Cs : Motives k Γ} {us : Branches k Γ} {m : Mode}
    {γ : GradeVector Γ.length} {gs : Nat → Nat → Grade} {πs : Nat → List Grade}
    (h : sig.HasDataType D decl T) (hI : decl.AsMany qs ls ps)
    (hC : ∀ j n (C : Term k ((Γ.extend n).extend 1)), Cs.get j = some ⟨n, C⟩ →
      Usage sig 𝟘ᶜ .zeroZero C)
    (ht : Usage sig γ (m ⊙ r) t) (hul : us.length = decl.cases.length)
    (hus : ∀ c : decl.DataCase,
      ∃ u, us.get c.i = some ⟨decl.varyingParams.length, (c.con.params hI.inst).length,
        (c.con.nestResultParams hI.inst decl.names).length, u⟩)
    (hR : ∀ c : decl.DataCase,
      ∃ R : Telescope k ((Γ.extend decl.varyingParams.length).extend (c.con.params hI.inst).length)
          (c.con.nestResultParams hI.inst decl.names),
        Constructor.ResultTypes sig ⟨κ.quality, r, ς⟩ c.con hI.inst decl.names hI.levelSubst
          (as.boundVarying decl.varying) (decl.motivesLifting hI as κ.level χ Cs) R (πs c.i))
    (hu : ∀ (c : decl.DataCase) u,
      us.get c.i = some ⟨decl.varyingParams.length, (c.con.params hI.inst).length,
        (c.con.nestResultParams hI.inst decl.names).length, u⟩ →
      Usage sig (((GradeVector.extendParams (Γ := Γ) 𝟘ᶜ (m.grade * r)
          decl.varyingParams).extendGrades (gs c.i) (c.con.params hI.inst)).extendResults
        (Telescope.resultGrades ((c.con.fields hI.inst).nest decl.names)
          ((us.grades c.i).map (m.grade * ·)))
        ((c.con.fields hI.inst).nest decl.names) (c.con.params hI.inst)) m u)
    (hg : ∀ (c : decl.DataCase) l (p : Parameter), (c.con.params hI.inst)[l]? = some p →
      m.grade * r * p.usage ≤ gs c.i l +
        (Telescope.resultGrades ((c.con.fields hI.inst).nest decl.names)
          (List.zipWith (· * ·) ((us.grades c.i).map (m.grade * ·)) (πs c.i)) l) * r)
    (hπ : ∀ c : decl.DataCase,
      m.grade ≤ Telescope.resultSum
        (Telescope.resultGrades ((c.con.fields hI.inst).nest decl.names)
          (List.zipWith (· * ·) ((us.grades c.i).map (m.grade * ·)) (πs c.i)))
        ((c.con.fields hI.inst).nest decl.names))
    (hr : m = .oneOne → (∃ T' ∈ decl.dataTypes, 2 ≤ T'.constructors.length) → r.mode = .oneOne)
    (hprop : (decl.sort hI.inst).quality = .prop → decl.cases ≠ [] → m ≠ .oneOne)
    {δ : GradeVector Γ.length} (hδ : δ ≤ᶜ m.grade ·ᶜ δ) :
    Usage sig ((r ·ᶜ γ) +ᶜ δ) m (.recursor r ς χ D qs ls ps as t κ Cs us) :=
  .recursor (δs := fun _ => 𝟘ᶜ) h hI hC ht hul hus hR hu hg (fun c x => by
    show δ x ≤ Grade.zero + _ * δ x
    rw [Grade.modality.semiring.zero_add]
    exact Grade.le_trans _ _ _ (hδ x) (mul_le _ _ _ (hπ c))) hδ hr hprop
where
  mul_le : ∀ p q r : Grade, p ≤ q → p * r ≤ q * r := by decide

/-- The corecursor of a block without destructor is used at every bound in the image
of the mode.
Such a bound `δ` may hold a use of a variable of the scope, which no observation reads.
RFC: `\mathsf{drop}_{\mathsf{corec}}` -/
theorem Usage.drop_corec {sig : Signature} {k : Nat} {Γ : Scope} {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
    {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ decl.scope} {r : Grade}
    {Ss : States k Γ} {h' : Nat} {ps' : List Parameter}
    {S : Telescope k (Γ.extend decl.varyingParams.length) ps'} {ss : Args k Γ ps'} {m : Mode}
    {γ : GradeVector Γ.length} (hcases : decl.codataCases = [])
    (h : sig.HasCodataType D decl T) (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (hh : decl.codataTypes[h']? = some T)
    (hS : Ss.get h' = some ⟨decl.varyingParams.length, ps', S⟩)
    (hSu : ∀ j n (ps'' : List Parameter) (S' : Telescope k (Γ.extend n) ps''),
      Ss.get j = some ⟨n, ps'', S'⟩ → UsageTelescope sig 𝟘ᶜ .zeroZero S')
    (hss : UsageArgs sig γ (m ⊙ r) ss) (hSl : Ss.length = decl.codataTypes.length)
    (hSs : ∀ j T', decl.codataTypes[j]? = some T' →
      ∃ (ps'' : List Parameter) (S' : Telescope k (Γ.extend decl.varyingParams.length) ps''),
        Ss.get j = some ⟨decl.varyingParams.length, ps'', S'⟩)
    {δ : GradeVector Γ.length} (hδ : δ ≤ᶜ m.grade ·ᶜ δ) :
    Usage sig ((r ·ᶜ γ) +ᶜ δ) m (.corec r D qs ls ps as ss.terms Ss .nil) :=
  have none : ∀ c : decl.CodataCase hqp.inst, False := fun c => by
    have := c.hi
    rw [hcases] at this
    exact nomatch this
  .corec (δs := fun _ => 𝟘ᶜ) h hqp hh hS hSu hss (hcases ▸ rfl) hSl hSs (fun c => (none c).elim)
    (fun c => (none c).elim) (fun c => (none c).elim) (fun c => (none c).elim) hδ

/-- A term used at every bound in the image of its mode has no occurrence for this bound: a variable
of which its other uses `ζ` count none does not occur in its erasure, whatever the bound holds.
RFC: `\mathsf{drop}_{\mathsf{absent}}` -/
theorem Usage.not_occurs_of_drop {sig : Signature} (hd : sig.Distinct) {k : Nat} {Γ : Scope}
    {ζ : GradeVector Γ.length} {m μ : Mode} {t : Term k Γ} (hm : m ·ᵐ μ = μ) (hΓ : Γ.FirstOrder)
    (h : ∀ δ : GradeVector Γ.length, δ ≤ᶜ m.grade ·ᶜ δ → Usage sig (ζ +ᶜ δ) m t)
    {x : Fin Γ.length} (hx : ζ x ∈ μ.erased) : ¬ (t.erase sig μ.erased hΓ).Occurs x :=
  Usage.absent_in hd μ.erasesUncounted μ.countNone hm hΓ
    (h 𝟘ᶜ fun _ => (by decide : ∀ m : Mode, Grade.zero ≤ m.grade * Grade.zero) m) (by
      show ζ x + Grade.zero ∈ μ.erased
      rw [Grade.modality.semiring.add_comm, Grade.modality.semiring.zero_add]
      exact hx)

end Sic.Core
