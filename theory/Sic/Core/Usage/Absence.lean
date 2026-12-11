module

public import Sic.Core.Erasure
public import Sic.Core.Usage
public import Sic.Grading.GradeSet
import Sic.Core.Syntax.Signature

/-!
# Absence of the Erased Variables

This module proves the absence of annex 19 of RFC 36: a variable whose grade is in a set of grades
`S` does not occur in the erasure by `S` of a term checked in a mode whose uses `S` does not erase,
and a variable of total multiplicity `0` does not occur in the erasure by `S^{01ᵐ}` of a term
checked in a mode other than `00ᵐ`.
The property is one of the usage, stated on the erasure, which reads no judgment: the erasure
follows the grades of the signature and of the terms alone, so that the property is with the usage,
and the erasure and the evaluation of its target language import no judgment.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading Sic.Math

theorem Target.occurs_cast {n n' : Nat} (h : n = n') (M : Target n) (y : Fin n') :
    (h ▸ M).Occurs y → M.Occurs (y.cast h.symm) := by
  subst h
  exact id

/-- A variable that occurs in the erasure of a branch, once the variables of the parameters that
vary are dropped, occurs in the erasure of its body above these variables. -/
theorem Target.occurs_drop {Γ : Scope} {v a b : Nat}
    {M : Target (((Γ.extend v).extend a).extend b).length} {x : Fin Γ.length}
    (h : ((Scope.length_extend_extend (Γ.extend v) a b ▸ M).rename
      ((TargetRen.drop Γ v).lift (a + b))).Occurs (x.addNat (a + b))) :
    M.Occurs ((x.addNat (v + a + b)).cast (Scope.length_extend_extend_extend Γ v a b).symm) := by
  obtain ⟨x', hx', ho⟩ := Target.occurs_rename _ h
  obtain ⟨x'', hx'', rfl⟩ := TargetRen.lift_eq_some_addNat hx'
  have hv := TargetRen.drop_eq_some hx''
  have ho' := Target.occurs_cast _ _ _ ho
  have he : ((x''.addNat (a + b)).cast (Scope.length_extend_extend (Γ.extend v) a b).symm :
      Fin (((Γ.extend v).extend a).extend b).length) =
      (x.addNat (v + a + b)).cast (Scope.length_extend_extend_extend Γ v a b).symm :=
    Fin.ext (by simp only [Fin.val_cast, Fin.val_addNat]; omega)
  rw [he] at ho'
  exact ho'

theorem Branches.occurs_erase {sig : Signature} {S : Set Grade} [DecidablePred (· ∈ S)] {k : Nat}
    {Γ : Scope} (hΓ : Γ.FirstOrder) {x : Fin Γ.length} (r : Grade) : (us : Branches k Γ) →
      (ws : List (List RecursiveResult)) → (fs : List (List Parameter)) →
        (us.erase sig S hΓ r ws fs).Occurs x →
          ∃ i v a b u, us.get i = some ⟨v, a, b, u⟩ ∧
            (u.erase sig S (((hΓ.extend v).extend a).extend b)).Occurs
              ((x.addNat (v + a + b)).cast (Scope.length_extend_extend_extend Γ v a b).symm)
  | .nil, _, _, h => nomatch h
  | .cons v a b _ u us, ws, fs, h => by
    cases h with
    | head h => exact ⟨0, v, a, b, u, rfl, Target.occurs_drop h⟩
    | tail h =>
      obtain ⟨i, v', a', b', u', hu, ho⟩ := Branches.occurs_erase hΓ r us ws.tail fs.tail h
      exact ⟨i + 1, v', a', b', u', hu, ho⟩

theorem _root_.Sic.Grading.GradeVector.extendParams_addNat {Γ : Scope} (γ : GradeVector Γ.length)
    (r : Grade) :
    (ps : List Parameter) → (x : Fin Γ.length) →
      γ.extendParams r ps ((x.addNat ps.length).cast (Scope.length_extend Γ ps.length).symm) =
        γ x
  | [], _ => rfl
  | p :: ps, x => by
    have h := extendParams_addNat (Γ := .var :: Γ) (γ ∙ (r * p.usage)) r ps x.succ
    have he : ((x.addNat (p :: ps).length).cast (Scope.length_extend Γ (p :: ps).length).symm :
        Fin (Γ.extend (p :: ps).length).length) =
        (x.succ.addNat ps.length).cast (Scope.length_extend (.var :: Γ) ps.length).symm :=
      Fin.ext (by simp only [Fin.val_cast, Fin.val_addNat, Fin.val_succ, List.length_cons]; omega)
    rw [he]
    exact h

theorem DestructorBranches.occurs_erase {sig : Signature} {S : Set Grade} [DecidablePred (· ∈ S)]
    {k : Nat} {Γ : Scope} (hΓ : Γ.FirstOrder) {x : Fin Γ.length} :
    (vs : DestructorBranches k Γ) → (ps : List Grade) → (ks : List Resumption) →
      (pss : List (List Parameter ×
        Σ ps : List Parameter, ResultOwnership Grade ps.length × Grade)) →
      (vs.erase sig S hΓ ps ks pss).Occurs x →
        ∃ i nv b c v p, vs.get i = some ⟨nv, b, c, v⟩ ∧ ps[i]? = some p ∧ p ∉ S ∧
          (v.erase sig S (((hΓ.extend nv).extend b).extend c)).Occurs
            ((x.addNat (nv + b + c)).cast (Scope.length_extend_extend_extend Γ nv b c).symm)
  | .nil, _, _, _, h => nomatch h
  | .cons nv b c v vs, p :: ps, ks, pss, h => by
    simp only [DestructorBranches.erase] at h
    cases h with
    | head h =>
      by_cases hp : p ∈ S
      · simp only [hp, ↓reduceIte] at h
        exact nomatch h
      · simp only [hp, ↓reduceIte] at h
        exact ⟨0, nv, b, c, v, p, rfl, rfl, hp, Target.occurs_drop h⟩
    | tail h =>
      obtain ⟨i, nv', b', c', v', p', hv, hp, hpS, ho⟩ :=
        DestructorBranches.occurs_erase hΓ vs ps ks.tail pss.tail h
      exact ⟨i + 1, nv', b', c', v', p', hv, hp, hpS, ho⟩
  | .cons _ _ _ _ vs, [], ks, pss, h => by
    simp only [DestructorBranches.erase] at h
    cases h with
    | head h => exact nomatch h
    | tail h =>
      obtain ⟨_, _, _, _, _, _, _, hp, _⟩ := DestructorBranches.occurs_erase hΓ vs [] ks.tail
          pss.tail h
      simp at hp

theorem DestructorBranches.lt_length_of_get {k : Nat} {Γ : Scope} :
    {vs : DestructorBranches k Γ} → {i : Nat} →
      {a : Σ n m a, Term k (((Γ.extend n).extend m).extend a)} → vs.get i = some a →
        i < vs.length
  | .nil, _, _, h => nomatch h
  | .cons .., 0, _, _ => Nat.zero_lt_succ _
  | .cons _ _ _ _ vs, _ + 1, _, h =>
    Nat.succ_lt_succ (DestructorBranches.lt_length_of_get (vs := vs) h)

theorem _root_.Sic.Grading.GradeVector.extendParams_extendParams_extendParams_addNat {Γ : Scope}
    (γ : GradeVector Γ.length) (r₀ r₁ r₂ : Grade) (ps₀ ps₁ ps₂ : List Parameter)
    (x : Fin Γ.length) :
    ((γ.extendParams r₀ ps₀).extendParams r₁ ps₁).extendParams r₂ ps₂
        ((x.addNat (ps₀.length + ps₁.length + ps₂.length)).cast
          (Scope.length_extend_extend_extend Γ _ _ _).symm) = γ x := by
  have he : ((x.addNat (ps₀.length + ps₁.length + ps₂.length)).cast
      (Scope.length_extend_extend_extend Γ _ _ _).symm :
        Fin (((Γ.extend ps₀.length).extend ps₁.length).extend ps₂.length).length) =
      ((((((x.addNat ps₀.length).cast (Scope.length_extend Γ _).symm).addNat
        ps₁.length).cast (Scope.length_extend _ _).symm).addNat ps₂.length).cast
          (Scope.length_extend _ _).symm) :=
    Fin.ext (by simp only [Fin.val_cast, Fin.val_addNat]; omega)
  rw [he, GradeVector.extendParams_addNat, GradeVector.extendParams_addNat,
    GradeVector.extendParams_addNat]

theorem _root_.Sic.Grading.GradeVector.extendGrades_addNat {Γ : Scope} (γ : GradeVector Γ.length)
    (g : Nat → Grade) :
    (ps : List Parameter) → (x : Fin Γ.length) →
      γ.extendGrades g ps ((x.addNat ps.length).cast (Scope.length_extend Γ ps.length).symm) =
        γ x
  | [], _ => rfl
  | p :: ps, x => by
    have h := extendGrades_addNat (Γ := .var :: Γ) (γ ∙ g 0) (fun l => g (l + 1)) ps
      x.succ
    have he : ((x.addNat (p :: ps).length).cast (Scope.length_extend Γ (p :: ps).length).symm :
        Fin (Γ.extend (p :: ps).length).length) =
        (x.succ.addNat ps.length).cast (Scope.length_extend (.var :: Γ) ps.length).symm :=
      Fin.ext (by simp only [Fin.val_cast, Fin.val_addNat, Fin.val_succ, List.length_cons]; omega)
    rw [he]
    exact h

theorem _root_.Sic.Grading.GradeVector.extendGrades_lt {Γ : Scope} (γ : GradeVector Γ.length)
    (g : Nat → Grade) : (ps : List Parameter) → (i : Fin (Γ.extend ps.length).length) →
      (i : Nat) < ps.length → γ.extendGrades g ps i = g (ps.length - 1 - i)
  | [], _, h => nomatch h
  | p :: ps, i, h => by
    rw [GradeVector.extendGrades]
    by_cases h₁ : (i : Nat) < ps.length
    · rw [extendGrades_lt (Γ := .var :: Γ) _ _ ps i h₁]
      congr 1
      simp only [List.length_cons]
      omega
    · have e : i = ((⟨0, Nat.zero_lt_succ _⟩ : Fin (Scope.Entry.var :: Γ).length).addNat
          ps.length).cast (Scope.length_extend (.var :: Γ) ps.length).symm :=
        Fin.ext (by simp only [Fin.val_cast, Fin.val_addNat, List.length_cons] at h ⊢; omega)
      have h₀ : (p :: ps).length - 1 - (i : Nat) = 0 := by
        simp only [List.length_cons] at h ⊢
        omega
      rw [h₀, e, GradeVector.extendGrades_addNat]
      rfl

theorem _root_.Sic.Grading.GradeVector.extendResults_addNat {Γ : Scope} (γ : GradeVector Γ.length)
    (e : Nat → Grade) : (ns : List (Nest Name)) → (ps : List Parameter) → (x : Fin Γ.length) →
      γ.extendResults e ns ps ((x.addNat (Telescope.nestResultParams ns ps).length).cast
        (Scope.length_extend Γ _).symm) = γ x
  | .direct _ :: ns, _ :: ps, x | .inst _ :: ns, _ :: ps, x => extendResults_addNat_cons
    (extendResults_addNat (Γ := .var :: Γ) (γ ∙ e 0) (fun l => e (l + 1)) ns ps ·.succ) x
  | .plain :: ns, _ :: ps, x => extendResults_addNat γ (fun l => e (l + 1)) ns ps x
  | [], _, _ | .direct _ :: _, [], _ | .inst _ :: _, [], _ | .plain :: _, [], _ => rfl
where
  extendResults_addNat_cons {Γ : Scope} {n : Nat} {δ : GradeVector (Γ.extend (n + 1)).length}
      {γ : GradeVector Γ.length}
      (h : ∀ x : Fin Γ.length, δ ((x.succ.addNat n).cast (Scope.length_extend (.var :: Γ) _).symm) =
        γ x) (x : Fin Γ.length) :
      δ ((x.addNat (n + 1)).cast (Scope.length_extend Γ _).symm) = γ x := by
    have he : ((x.addNat (n + 1)).cast (Scope.length_extend Γ _).symm :
          Fin (Γ.extend (n + 1)).length) =
        (x.succ.addNat n).cast (Scope.length_extend (.var :: Γ) _).symm :=
      Fin.ext (show x.val + (n + 1) = (x.val + 1) + n by omega)
    rw [he]
    exact h x

theorem _root_.Sic.Grading.GradeVector.extendGrades_extendResults_addNat {Γ : Scope}
    (γ : GradeVector Γ.length) (g e : Nat → Grade) (ns : List (Nest Name)) (ps : List Parameter)
    (x : Fin Γ.length) :
    (γ.extendGrades g ps).extendResults e ns ps
        ((x.addNat (ps.length + (Telescope.nestResultParams ns ps).length)).cast
          (Scope.length_extend_extend Γ _ _).symm) = γ x := by
  have he : ((x.addNat (ps.length + (Telescope.nestResultParams ns ps).length)).cast
      (Scope.length_extend_extend Γ _ _).symm :
        Fin ((Γ.extend ps.length).extend (Telescope.nestResultParams ns ps).length).length) =
      ((((x.addNat ps.length).cast (Scope.length_extend Γ ps.length).symm).addNat
        (Telescope.nestResultParams ns ps).length).cast (Scope.length_extend _ _).symm) :=
    Fin.ext (show x.val + (ps.length + (Telescope.nestResultParams ns ps).length) =
      (x.val + ps.length) + (Telescope.nestResultParams ns ps).length by omega)
  rw [he, GradeVector.extendResults_addNat, GradeVector.extendGrades_addNat]

theorem _root_.Sic.Grading.GradeVector.extendParams_extendGrades_extendResults_addNat {Γ : Scope}
    (γ : GradeVector Γ.length) (r : Grade) (vs : List Parameter) (g e : Nat → Grade)
    (ns : List (Nest Name)) (ps : List Parameter) (x : Fin Γ.length) :
    ((γ.extendParams r vs).extendGrades g ps).extendResults e ns ps
        ((x.addNat (vs.length + ps.length + (Telescope.nestResultParams ns ps).length)).cast
          (Scope.length_extend_extend_extend Γ _ _ _).symm) = γ x := by
  have he : ((x.addNat (vs.length + ps.length + (Telescope.nestResultParams ns ps).length)).cast
      (Scope.length_extend_extend_extend Γ _ _ _).symm :
        Fin (((Γ.extend vs.length).extend ps.length).extend
          (Telescope.nestResultParams ns ps).length).length) =
      ((((x.addNat vs.length).cast (Scope.length_extend Γ _).symm).addNat
        (ps.length + (Telescope.nestResultParams ns ps).length)).cast
          (Scope.length_extend_extend _ _ _).symm) :=
    Fin.ext (by simp only [Fin.val_cast, Fin.val_addNat]; omega)
  rw [he, GradeVector.extendGrades_extendResults_addNat, GradeVector.extendParams_addNat]

/-- A set `M` of modes that count no grade of a set `S` of grades: the grade of each mode of `M` is
not in `S`, and a term checked in a mode of `M` checks each position whose grade is not in `S` in a
mode of `M` again.
The absence holds in the modes of such a set, for the erasure by a set `S` whose laws a mode gives:
the set `{m}` for a set `S` that erases only what `m` does not count, and the modes other than `00ᵐ`
for `S^{01ᵐ}`. -/
structure ModesCountNone (M : Set Mode) (S : Set Grade) : Prop where
  /-- The grade of each mode of `M` is not in `S`. -/
  grade : ∀ m, m ∈ M → m.grade ∉ S
  /-- A position whose grade is not in `S` is checked in a mode of `M`. -/
  mode : ∀ m, m ∈ M → ∀ p : Grade, p ∉ S → m ⊙ p ∈ M

mutual

/-- The absence of the erased variables of a term checked in a mode of a set `M` of modes that count
no grade of `S`, the laws of `S` being those of a set that erases only what a mode `m₀` does not
count. -/
theorem Usage.absent_in {sig : Signature} (hd : sig.Distinct) {k : Nat} {Γ : Scope}
    {γ : GradeVector Γ.length} {m₀ m : Mode} {M : Set Mode} {t : Term k Γ} {S : Set Grade}
    [DecidablePred (· ∈ S)] (hS : ErasesUncounted m₀ S) (hM : ModesCountNone M S) (hm : m ∈ M)
    (hΓ : Γ.FirstOrder) {x : Fin Γ.length} :
    Usage sig γ m t → γ x ∈ S → ¬ (t.erase sig S hΓ).Occurs x
  | .var (e := .secondOrder ..) (x := y) _, _, _ => nomatch hΓ _ y.mem
  | .var (e := .var) (x := y) (δ := δ) _, hx, ho => by
    simp only [Term.erase] at ho
    cases ho
    have h : m.grade + δ y.toFin ∈ S := by
      simpa [GradeVector.add, GradeVector.update] using hx
    exact hM.grade m hm (hS.add _ _ h)
  | .const .., _, ho => nomatch ho
  | .sort, _, ho => nomatch ho
  | .ctor h hc hqp hts, hx, ho => by
    simp only [Term.erase, hd.fieldParams h hc hqp, Option.getD_some] at ho
    split at ho
    · cases ho with
      | ctor ho => exact UsageArgs.absent_in hd hS hM hm hΓ hts hx ho
    · exact nomatch ho
  | .recursor (γ := γ₁) (δ := χ) (δs := δs) (r := r) _ _ _ _ ht hul hus _ hu _ hχ _ _ _, hx,
      ho => by
    have hx' : r * γ₁ x + χ x ∈ S := by
      simpa [GradeVector.add, GradeVector.smul] using hx
    simp only [Term.erase] at ho
    cases ho with
    | recursor ho =>
      by_cases hr : r ∈ S
      · simp only [hr, ↓reduceIte] at ho
        exact (sig.skeleton _ _ _).target_isData.not_occurs ho
      · simp only [hr, ↓reduceIte] at ho
        exact Usage.absent_in hd hS hM (hM.mode m hm r hr) hΓ ht (hS.mul _ _ hr (hS.add _ _ hx'))
          ho
    | branch ho =>
      obtain ⟨i, v, a, b, u, hget, ho⟩ := Branches.occurs_erase hΓ _ _ _ _ ho
      have hi : i < _ := hul ▸ Branches.lt_length_of_get hget
      obtain ⟨⟨j, T', con⟩, hc⟩ : ∃ c, _ = some c := ⟨_, List.getElem?_eq_getElem hi⟩
      obtain ⟨u', hu'⟩ := hus i j T' con hc
      cases Option.some.inj (hget.symm.trans hu')
      have hχx : χ x ∈ S := hS.add _ _ (Grade.modality.semiring.add_comm _ _ ▸ hx')
      have hδ : δs i x ∈ S := by
        have h' := hS.le _ _ (hχ i j T' con hc x) hχx
        simp only [GradeVector.add, GradeVector.smul] at h'
        exact hS.add _ _ h'
      exact Usage.absent_in hd hS hM hm (((hΓ.extend _).extend _).extend _)
        (hu i j T' con u' hc hu')
        (by rw [GradeVector.extendParams_extendGrades_extendResults_addNat]; exact hδ) ho
  | .obs (γ := γ₁) (δ := δ) h hqp hpos ht hbs _, hx, ho => by
    have hx' : γ₁ x + δ x ∈ S := by
      simpa [GradeVector.add] using hx
    simp only [Term.erase, hd.argumentParams h hqp hpos, Option.getD_some] at ho
    split at ho
    · cases ho with
      | obs ho => exact Usage.absent_in hd hS hM hm hΓ ht (hS.add _ _ hx') ho
      | arg ho =>
        rw [Grade.modality.semiring.add_comm] at hx'
        exact UsageArgs.absent_in hd hS hM hm hΓ hbs (hS.add _ _ hx') ho
    · exact nomatch ho
  | .corec (decl := decl) (γ := γ₁) (δ := δ) (δs := δs) (r := r) (qs := qs) (ps := ps) h hqp hh
      hS₀ _ hss hgl _
      hSs hgs hgu hδ _ _, hx, ho => by
    have hx' : r * γ₁ x + δ x ∈ S := by
      simpa [GradeVector.add, GradeVector.smul] using hx
    simp only [Term.erase, hd.position h hh, Option.bind_some, hS₀, Option.elim] at ho
    cases ho with
    | corec ho => exact UsageArgs.absent_mul_in hd hS hM hm hΓ rfl hss (hS.add _ _ hx') ho
    | cobranch ho =>
      obtain ⟨i, nv, b, c, v, p', hget, hgi, hpS, ho⟩ :=
        DestructorBranches.occurs_erase hΓ _ _ _ _ ho
      obtain ⟨j, T', d, ps'', S', p, q, ς, ps₁, Ξ, Θ, B, ψ, g, hc, hSj, ⟨hpos⟩, hg, hpg, -, -⟩ :=
        hd.corecCase h hqp hSs hgl hgs (DestructorBranches.lt_length_of_get hget)
      rw [Option.some.inj (hgi.symm.trans hpg)] at hpS
      cases Option.some.inj (hget.symm.trans hg)
      have hδx : δ x ∈ S := hS.add _ _ (Grade.modality.semiring.add_comm _ _ ▸ hx')
      have hpδ : p * δs i x ∈ S := hS.le _ _ (hδ i j T' d p q ς ps₁ Ξ Θ B ψ hc hpos x) hδx
      exact Usage.absent_in hd hS hM (hM.mode m hm p hpS) _
        (hgu i j T' d ps'' S' p q ς ps₁ Ξ Θ B ψ g hc hSj hpos hg)
        ((GradeVector.extendParams_extendParams_extendParams_addNat (δs i) _ _ _
          decl.varyingParams ps'' ps₁ x).symm ▸
          hS.mul _ _ hpS hpδ) ho
  | .equality .., _, ho | .reflProof .., _, ho | .propExt .., _, ho | .coind .., _, ho =>
    nomatch ho
  | .transp _ _ _ _ _ hu, hx, ho => Usage.absent_in hd hS hM hm hΓ hu hx ho
  | .sub h hle, hx, ho => Usage.absent_in hd hS hM hm hΓ h (hS.le _ _ (hle x) hx) ho

theorem UsageArgs.absent_in {sig : Signature} (hd : sig.Distinct) {k : Nat} {Γ : Scope}
    {m₀ m : Mode} {M : Set Mode} {S : Set Grade} [DecidablePred (· ∈ S)]
    (hS : ErasesUncounted m₀ S) (hM : ModesCountNone M S) (hm : m ∈ M) (hΓ : Γ.FirstOrder)
    {x : Fin Γ.length} {ps : List Parameter} {γ : GradeVector Γ.length}
    {ts : Args k Γ ps} :
    UsageArgs sig γ m ts → γ x ∈ S → ¬ (ts.terms.erase sig S hΓ ps).Occurs x
  | .nil, _, ho => nomatch ho
  | .cons (p := p) (γ := γ₁) (δ := δ) ht hts, hx, ho => by
    have hx' : p.usage * γ₁ x + δ x ∈ S := by
      simpa [GradeVector.add, GradeVector.smul] using hx
    simp only [Args.terms, Terms.erase] at ho
    cases ho with
    | head ho =>
      by_cases hp : p.usage ∈ S
      · simp only [hp, ↓reduceIte] at ho
        exact nomatch ho
      · simp only [hp, ↓reduceIte] at ho
        exact Usage.absent_in hd hS hM (hM.mode m hm _ hp) hΓ ht
          (hS.mul _ _ hp (hS.add _ _ hx')) ho
    | tail ho =>
      rw [Grade.modality.semiring.add_comm] at hx'
      exact UsageArgs.absent_in hd hS hM hm hΓ hts (hS.add _ _ hx') ho

theorem UsageArgs.absent_mul_in {sig : Signature} (hd : sig.Distinct) {k : Nat} {Γ : Scope}
    {m₀ m m' : Mode} {M : Set Mode} {S : Set Grade} [DecidablePred (· ∈ S)]
    (hS : ErasesUncounted m₀ S) (hM : ModesCountNone M S) (hmM : m ∈ M) (hΓ : Γ.FirstOrder)
    {x : Fin Γ.length} {r : Grade} (hm : m ⊙ r = m') {ps : List Parameter}
    {γ : GradeVector Γ.length} {ts : Args k Γ ps} :
    UsageArgs sig γ m' ts → r * γ x ∈ S →
      ¬ (ts.terms.erase sig S hΓ (ps.map fun p => ⟨r * p.usage, p.requirement⟩)).Occurs x
  | .nil, _, ho => nomatch ho
  | .cons (p := p) (γ := γ₁) (δ := δ) ht hts, hx, ho => by
    have hx' : r * (p.usage * γ₁ x + δ x) ∈ S := by
      simpa [GradeVector.add, GradeVector.smul] using hx
    simp only [Args.terms, List.map_cons, Terms.erase] at ho
    cases ho with
    | head ho =>
      by_cases hp : r * p.usage ∈ S
      · simp only [hp, ↓reduceIte] at ho
        exact nomatch ho
      · simp only [hp, ↓reduceIte] at ho
        have hr : r ∉ S := fun hr => hp (hS.factor _ _ (.inl hr))
        have hpu : p.usage ∉ S := fun hpu => hp (hS.factor _ _ (.inr hpu))
        exact Usage.absent_in hd hS hM (hm ▸ hM.mode _ (hM.mode m hmM r hr) _ hpu) hΓ ht
          (hS.mul _ _ hpu (hS.add _ _ (hS.mul _ _ hr hx'))) ho
    | tail ho =>
      have hδ : r * δ x ∈ S := by
        by_cases hr : r ∈ S
        · exact hS.factor _ _ (.inl hr)
        · have h₁ := hS.mul _ _ hr hx'
          rw [Grade.modality.semiring.add_comm] at h₁
          exact hS.factor _ _ (.inr (hS.add _ _ h₁))
      exact UsageArgs.absent_mul_in hd hS hM hmM hΓ hm hts hδ ho

end

/-- The absence of the erased variables of a term.
The names of the signature are distinct, so that the usage and the erasure of a constructor read the
grades of its fields in the same declaration.
Its counterpart in ADE is for `S^{𝟙ᵐ}`.
RFC: `\mathsf{absent}_S`

ADE: [`erased-hasX`][ADE], in `Graded/Erasure/Extraction/Properties/Usage.agda`.
-/
theorem Usage.absent {sig : Signature} (hd : sig.Distinct) {k : Nat} {Γ : Scope}
    {γ : GradeVector Γ.length} {m : Mode} {t : Term k Γ} {S : Set Grade} [DecidablePred (· ∈ S)]
    (hS : ErasesUncounted m S) (hΓ : Γ.FirstOrder) {x : Fin Γ.length} :
    Usage sig γ m t → γ x ∈ S → ¬ (t.erase sig S hΓ).Occurs x :=
  Usage.absent_in hd hS (M := { m' | m' = m })
    ⟨fun _ h => h ▸ hS.grade, fun _ h p hp => by subst h; exact hS.mode p hp⟩ rfl hΓ

/-- The absence on the total axis: a variable of total multiplicity `0` does not occur in the
erasure by `S^{01ᵐ}` of a term checked in the mode `01ᵐ` or `11ᵐ`, in a signature whose names are
distinct.
In the mode `11ᵐ`, the absence by `S^{01ᵐ}` is not an instance of `Usage.absent`, since `S^{01ᵐ}`
keeps `01ᵖ`, which this mode checks in the mode `01ᵐ`; the modes other than `00ᵐ` count no grade of
`S^{01ᵐ}`, which is what the proof reads.
RFC: `\mathsf{absent}_{\mathsf{total}}` -/
theorem Usage.absent_total {sig : Signature} (hd : sig.Distinct) {k : Nat} {Γ : Scope}
    {γ : GradeVector Γ.length} {m : Mode} {t : Term k Γ} (hm : m ≠ .zeroZero) (hΓ : Γ.FirstOrder)
    {x : Fin Γ.length} :
    Usage sig γ m t → (γ x).total = .zero → ¬ (t.erase sig Mode.zeroOne.erased hΓ).Occurs x :=
  fun h hx => Usage.absent_in hd (Mode.erasesUncounted .zeroOne)
    (M := { m' | m' ≠ .zeroZero }) ⟨modes_grade, modes_mode⟩ hm hΓ h (total_zero _ hx)
where
  modes_grade : ∀ m : Mode, m ≠ .zeroZero → m.grade ∉ Mode.zeroOne.erased := by decide
  modes_mode : ∀ m : Mode, m ≠ .zeroZero → ∀ p : Grade, p ∉ Mode.zeroOne.erased →
      m ⊙ p ≠ .zeroZero := by decide
  total_zero : ∀ p : Grade, p.total = .zero → p ∈ Mode.zeroOne.erased := by decide

end Sic.Core
