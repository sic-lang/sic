module

public import Sic.Core.SameRun.Block
public import Sic.Core.SameRun.Results
public import Sic.Core.Usage
public import Sic.Grading.GradeSet
import Sic.Core.Absence
import Sic.Core.Erasure.Occurrences
import Sic.Core.Syntax.Signature

/-!
# Correspondence of the Two Erasures

This module proves that the two erasures of a term that the usage types correspond, and that the
programs of a signature define the same constants, by terms that correspond.
The usage gives the recursors whose term is erased what the proof of the comparison asks of them:
their branches use none of their fields, since the usage counts no use of a field at run time.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading Sic.Math

/-! ## Block of a Declaration -/

/-- The block of the type declaration `decl` at the instance `I`, in the signature `sig`. -/
def TypeDeclaration.block (decl : TypeDeclaration) (sig : Signature)
    (I : Instance decl.sorts decl.grades) : Block where
  names := decl.names
  onlyCase := sig.onlyCase
  fields i := ((decl.cases[i]?).map fun x => (x.2.2.fields I).recursion decl.names).getD []

/-- The only case of a type of a declared block is read from its declaration. -/
theorem Signature.Distinct.onlyCase_eq {sig : Signature} (hd : sig.Distinct)
    {decl : TypeDeclaration} (hm : .typeDeclaration decl ∈ sig) {D : Name} (hD : D ∈ decl.names) :
    sig.onlyCase D = (decl.dataTypes.find? (·.name == D)).bind fun T =>
      match T.constructors with
      | [con] => decl.cases.findIdx? fun x => x.2.1.name == D && x.2.2.name == con.name
      | _ => none := by
  refine (hd.findSome?_lookup hm hD).trans (congrArg _ (funext fun T => ?_))
  rcases T.constructors with _ | ⟨con, _ | _⟩
  · rfl
  · simp only [Entry.constructorCase, Entry.lookup_typeDeclaration hD]
  · rfl

/-- The constructor of the only case of a type is that of the type. -/
theorem TypeDeclaration.cases_of_findIdx? {decl : TypeDeclaration} (hn : decl.names.Nodup)
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} (hT : T ∈ decl.dataTypes)
    {con : Constructor decl.sorts decl.grades decl.levels decl.scope}
    (hc : T.constructors = [con]) {i : Nat}
    (hi : decl.cases.findIdx? (fun x => x.2.1.name == T.name && x.2.2.name == con.name) =
      some i) : ∃ j, decl.cases[i]? = some (j, T, con) := by
  obtain ⟨⟨j, T', con'⟩, hy, hx⟩ := List.getElem?_of_findIdx?_eq_some hi
  simp only [Bool.and_eq_true, beq_iff_eq] at hx
  have hm : (j, T', con') ∈ decl.cases := List.mem_of_getElem? hy
  obtain ⟨hT', hc'⟩ := TypeDeclaration.mem_casesFrom hm
  have h₁ := List.find?_of_nodup_map (TypeDeclaration.dataTypes_nodup hn) hT
  have h₂ := List.find?_of_nodup_map (TypeDeclaration.dataTypes_nodup hn) hT'
  simp only [hx.1] at h₂
  cases h₁.symm.trans h₂
  simp only [hc] at hc'
  cases List.mem_singleton.1 hc'
  exact ⟨j, hy⟩

theorem TypeDeclaration.skeleton_eq_block {sig : Signature} (hd : sig.Distinct)
    {decl : TypeDeclaration} (hm : .typeDeclaration decl ∈ sig)
    (I : Instance decl.sorts decl.grades) : (d : Nat) → {D : Name} → D ∈ decl.names →
      Skeletal.TypeDeclaration.skeleton decl I d D = (decl.block sig I).skeleton d D
  | 0, _, _ => rfl
  | d + 1, D, hD => by
    have hı : (decl.block sig I).onlyCase D = _ := hd.onlyCase_eq hm hD
    simp only [Skeletal.TypeDeclaration.skeleton, Block.skeleton, hı]
    cases hT : decl.dataTypes.find? (·.name == D) with
    | none => rfl
    | some T =>
      have hTm := List.mem_of_find?_eq_some hT
      have hTD : T.name = D := by simpa only [beq_iff_eq] using List.find?_some hT
      subst hTD
      simp only [Option.bind_some]
      match hc : T.constructors with
      | [] => rfl
      | _ :: _ :: _ => rfl
      | [con] =>
        simp only
        cases hi : decl.cases.findIdx? fun x => x.2.1.name == T.name && x.2.2.name == con.name with
        | none => rfl
        | some i =>
          obtain ⟨j, hj⟩ := TypeDeclaration.cases_of_findIdx? (hd.nodup hm) hTm hc hi
          have hf : (decl.block sig I).fields i = (con.fields I).recursion decl.names := by
            simp only [TypeDeclaration.block, hj, Option.map_some, Option.getD_some]
          simp only [hf]
          refine congrArg _ (List.map_congr_left fun r hr => ?_)
          cases r with
          | none => rfl
          | some D' =>
            exact TypeDeclaration.skeleton_eq_block hd hm I d (Telescope.mem_recursion hr)

/-- The skeleton and the only case of a type of a declared block are those of the block. -/
theorem BlockType.relates {sig : Signature} (hd : sig.Distinct) {decl : TypeDeclaration}
    (hm : .typeDeclaration decl ∈ sig) {qs : List Quality} {ps : List Grade}
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) {Z : Skeletal.Skeleton} {ı : Option Nat} :
    BlockType sig decl.names qs ps Z ı ↔ (decl.block sig hqp.inst).Relates Z ı := by
  refine exists_congr fun D => and_congr_right fun hD => ?_
  have h : Skeletal.Signature.skeleton sig D qs ps =
      (decl.block sig hqp.inst).skeleton decl.names.length D := by
    rw [← TypeDeclaration.skeleton_eq_block hd hm hqp.inst _ hD]
    unfold Skeletal.Signature.skeleton Skeletal.Entry.skeleton
    rw [hd.findSome?_lookup hm hD]
    simp only [hqp, ↓reduceDIte]
    cases hT : decl.dataTypes.find? (·.name == D) with
    | some T => rfl
    | none =>
      cases decl.names.length with
      | zero => rfl
      | succ d =>
        simp only [Skeletal.TypeDeclaration.skeleton, hT, Option.map_none, Option.getD_none]
  rw [h]
  rfl

/-! ## Branches of a Recursor -/

section Branches

variable {sig : Signature} {S : Set Grade} [DecidablePred (· ∈ S)] {k : Nat} {Γ : Scope}

/-- The heads of two lists of results that correspond. -/
theorem List.Pointwise.headD_corresponds {P : Skeletal.Skeleton → Option Nat → Prop}
    {ws : List (List Skeletal.RecursiveResult)} {ws' : List (List RecursiveResult)}
    (h : List.Pointwise (List.Pointwise (RecursiveResult.Corresponds P)) ws ws') :
    List.Pointwise (RecursiveResult.Corresponds P) (ws.headD []) (ws'.headD []) ∧
      List.Pointwise (List.Pointwise (RecursiveResult.Corresponds P)) ws.tail ws'.tail := by
  cases h with
  | nil => exact ⟨.nil, .nil⟩
  | cons h hs => exact ⟨h, hs⟩

/-- The result of a position of two lists of results that correspond, which the erasure reads as an
erased one at the positions whose grade is in `S` and after the results. -/
theorem RecursiveResult.corresponds_at {P : Skeletal.Skeleton → Option Nat → Prop}
    {ws : List Skeletal.RecursiveResult} {ws' : List RecursiveResult}
    (h : List.Pointwise (RecursiveResult.Corresponds P) ws ws') (p : Prop) [Decidable p]
    (j : Nat) :
    RecursiveResult.Corresponds P (if p then .erased else (ws[j]?).getD .erased)
      (if p then .erased else (ws'[j]?).getD .erased) := by
  split
  · exact .erased
  · cases hw : ws[j]? with
    | some w =>
      obtain ⟨w', hw', h⟩ := h.getElem? hw
      rw [hw']
      exact h
    | none =>
      have hw' : ws'[j]? = none := List.getElem?_eq_none (h.length ▸ List.getElem?_eq_none_iff.1 hw)
      rw [hw']
      exact .erased

/-- The erasures of branches whose bodies have erasures that correspond, with recursive results that
correspond. -/
theorem Branches.erase_corresponds (hΓ : Γ.FirstOrder) (r : Grade)
    {P : Skeletal.Skeleton → Option Nat → Prop} (hP : ∀ Z ı, P Z ı → SameType sig Z ı) :
    (us : Branches k Γ) → {ws : List (List Skeletal.RecursiveResult)} →
      {ws' : List (List RecursiveResult)} →
      List.Pointwise (List.Pointwise (RecursiveResult.Corresponds P)) ws ws' →
      (fs : List (List Parameter)) →
      (∀ i v a b u, us.get i = some ⟨v, a, b, u⟩ → Target.Corresponds sig (Erasable sig)
        (Skeletal.Term.erase sig S (((hΓ.extend v).extend a).extend b) u)
        (u.erase sig S (((hΓ.extend v).extend a).extend b))) →
      TargetBranches.Corresponds sig (Erasable sig) (Skeletal.Branches.erase sig S hΓ r us ws fs)
        (us.erase sig S hΓ r ws' fs)
  | .nil, _, _, _, _, _ => .nil
  | .cons v a b gs u us, ws, ws', hw, fs, h => by
    obtain ⟨hw₀, hws⟩ := List.Pointwise.headD_corresponds hw
    have hπ : (fun l : Fin a => Skeletal.Grade.fieldMultiplicity r
          (((fs.headD [])[(l : Nat)]?).map (·.usage))
          (((ws.headD []).zip gs.toList).find? fun x => x.1.fieldPosition == some (l : Nat))) =
        fun l : Fin a => r.fieldMultiplicity (((fs.headD [])[(l : Nat)]?).map (·.usage))
          (((ws'.headD []).zip gs.toList).find? fun x => x.1.fieldPosition == some (l : Nat)) :=
      funext fun l => Grade.fieldMultiplicity_eq r _ hw₀ l _
    rw [Skeletal.Branches.erase, Branches.erase, hπ]
    exact .cons (fun j => (RecursiveResult.corresponds_at hw₀ _ j).mono hP)
      (((h 0 v a b u rfl).cast _).rename (Erasable.renames sig) _)
      (Branches.erase_corresponds hΓ r hP us hws fs.tail fun i => h (i + 1))

/-- The branch at a position of the erasure of the branches is the erasure of the branch at this
position. -/
theorem Branches.of_get_erase (hΓ : Γ.FirstOrder) (r : Grade) :
    (us : Branches k Γ) → (ws : List (List RecursiveResult)) → (fs : List (List Parameter)) →
      {i a b : Nat} → {πs κs : Fin a → Multiplicity} → {πs' : Fin b → Multiplicity} →
      {ks : Fin b → RecursiveResult} → {N : Target (Γ.length + (a + b))} →
      (us.erase sig S hΓ r ws fs).get i = some ⟨a, b, πs, κs, πs', ks, N⟩ →
        ∃ v u, us.get i = some ⟨v, a, b, u⟩ ∧
          (κs = fun l : Fin a => r.fieldCoefficient (fs[i]?.getD [])[(l : Nat)]?) ∧
          (∀ j : Fin b, ks j = .erased ∨ ks j = ((ws[i]?.getD [])[(j : Nat)]?).getD .erased) ∧
          N = ((Scope.length_extend_extend (Γ.extend v) a b ▸
            u.erase sig S (((hΓ.extend v).extend a).extend b)).rename
              ((TargetRen.drop Γ v).lift (a + b)))
  | .nil, _, _, _, _, _, _, _, _, _, _, h => nomatch h
  | .cons v a b gs u us, ws, fs, 0, _, _, _, _, _, _, _, h => by
    rw [Branches.erase] at h
    cases h
    refine ⟨v, u, rfl, ?_, fun j => ?_, rfl⟩
    · cases fs <;> rfl
    · by_cases hg : gs[j] ∈ S
      · exact .inl (by simp only [hg, ↓reduceIte])
      · refine .inr ?_
        simp only [hg, ↓reduceIte]
        cases ws <;> rfl
  | .cons v a b gs u us, ws, fs, i + 1, _, _, _, _, _, _, _, h => by
    rw [Branches.erase] at h
    obtain ⟨v', u', hu, hκ, hk, hN⟩ := Branches.of_get_erase hΓ r us ws.tail fs.tail (i := i) h
    refine ⟨v', u', hu, ?_, ?_, hN⟩
    · cases fs <;> exact hκ
    · cases ws <;> exact hk

/-- The recursive results of the erasures of the branch at a position correspond. -/
theorem Branches.results_corresponds (hΓ : Γ.FirstOrder) (r : Grade)
    {P : Skeletal.Skeleton → Option Nat → Prop} :
    (us : Branches k Γ) → {ws : List (List Skeletal.RecursiveResult)} →
      {ws' : List (List RecursiveResult)} →
      List.Pointwise (List.Pointwise (RecursiveResult.Corresponds P)) ws ws' →
      (fs : List (List Parameter)) → {i a b : Nat} → {πs κs : Fin a → Multiplicity} →
      {πs' : Fin b → Multiplicity} → {ks : Fin b → Skeletal.RecursiveResult} →
      {ks' : Fin b → RecursiveResult} → {N : Skeletal.Target (Γ.length + (a + b))} →
      {N' : Target (Γ.length + (a + b))} →
      (Skeletal.Branches.erase sig S hΓ r us ws fs).get i = some ⟨a, b, πs, κs, πs', ks, N⟩ →
      (us.erase sig S hΓ r ws' fs).get i = some ⟨a, b, πs, κs, πs', ks', N'⟩ →
      ∀ j, RecursiveResult.Corresponds P (ks j) (ks' j)
  | .nil, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _ => nomatch h
  | .cons v a b gs u us, ws, ws', hw, fs, 0, _, _, _, _, _, _, _, _, _, h, h' => by
    rw [Skeletal.Branches.erase] at h
    rw [Branches.erase] at h'
    cases h
    simp only [TargetBranches.get, Option.some.injEq, Sigma.mk.injEq, heq_eq_eq, true_and,
      Prod.mk.injEq] at h'
    obtain ⟨-, rfl, -⟩ := h'
    exact fun j => RecursiveResult.corresponds_at (List.Pointwise.headD_corresponds hw).1 _ j
  | .cons v a b gs u us, ws, ws', hw, fs, i + 1, _, _, _, _, _, _, _, _, _, h, h' => by
    rw [Skeletal.Branches.erase] at h
    rw [Branches.erase] at h'
    exact Branches.results_corresponds hΓ r us (List.Pointwise.headD_corresponds hw).2 fs.tail
      (i := i) h h'

/-- The erasures of the branches of a corecursor whose bodies have erasures that correspond. -/
theorem DestructorBranches.erase_corresponds (hΓ : Γ.FirstOrder) :
    (vs : DestructorBranches k Γ) → (ps : List Grade) → (ks : List Resumption) →
      (pss : List (List Parameter ×
        Σ ps : List Parameter, ResultOwnership Grade ps.length × Grade)) →
      (∀ i nv b c v p, vs.get i = some ⟨nv, b, c, v⟩ → ps[i]? = some p → p ∉ S →
        Target.Corresponds sig (Erasable sig)
          (Skeletal.Term.erase sig S (((hΓ.extend nv).extend b).extend c) v)
          (v.erase sig S (((hΓ.extend nv).extend b).extend c))) →
      TargetCorecBranches.Corresponds sig (Erasable sig)
        (Skeletal.DestructorBranches.erase sig S hΓ vs ps ks pss) (vs.erase sig S hΓ ps ks pss)
  | .nil, _, _, _, _ => .nil
  | .cons nv b c v vs, p :: ps, ks, pss, h => by
    rw [Skeletal.DestructorBranches.erase, DestructorBranches.erase]
    refine .cons ?_
      (DestructorBranches.erase_corresponds hΓ vs ps ks.tail pss.tail fun i => h (i + 1))
    by_cases hp : p ∈ S
    · simp only [hp, ↓reduceIte]
      exact .erased
    · simp only [hp, ↓reduceIte]
      exact ((h 0 nv b c v p rfl rfl hp).cast _).rename (Erasable.renames sig) _
  | .cons _ _ _ _ vs, [], ks, pss, h => by
    rw [Skeletal.DestructorBranches.erase, DestructorBranches.erase]
    exact .cons .erased (DestructorBranches.erase_corresponds hΓ vs [] ks.tail pss.tail
      fun i _ _ _ _ _ _ hp => nomatch hp)

end Branches

/-! ## Recursors whose Term Is Erased -/

/-- The usage of the branches of a recursor whose term is erased gives its two erasures what the
proof of the comparison asks of them. -/
theorem TypeDeclaration.block_erases {sig : Signature} (hd : sig.Distinct) {k : Nat} {Γ : Scope}
    {S : Set Grade} [DecidablePred (· ∈ S)] (hS : ErasesUncounted .oneOne S)
    (hS₀ : ∀ p, p ∈ S ↔ p.run = .zero) (hΓ : Γ.FirstOrder) {decl : TypeDeclaration}
    (hm : .typeDeclaration decl ∈ sig) {qs : List Quality} {ps : List Grade}
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) {r : Grade} (hr : r ∈ S)
    {us : Branches k Γ} (v : Lifting.Variables) (χ : Grade) {es : decl.DataCase → Grade}
    {δs : decl.DataCase → GradeVector Γ.length} {gs fs : decl.DataCase → Nat → Grade}
    (hus : ∀ c : decl.DataCase,
      ∃ u, us.get c.i = some ⟨decl.varyingParams.length, (c.con.params hqp.inst).length,
        (c.con.nestResultParams hqp.inst decl.names).length, u⟩)
    (hu : ∀ (c : decl.DataCase) u,
      us.get c.i = some ⟨decl.varyingParams.length, (c.con.params hqp.inst).length,
        (c.con.nestResultParams hqp.inst decl.names).length, u⟩ →
      Usage sig ((((δs c).extendParams (es c) decl.varyingParams).extendGrades (gs c)
          (c.con.params hqp.inst)).extendResults (fs c)
        ((c.con.fields hqp.inst).nest decl.names) (c.con.params hqp.inst)) .oneOne u)
    (hg : ∀ (c : decl.DataCase) l (p : Parameter), (c.con.params hqp.inst)[l]? = some p →
      ∃ e, Mode.oneOne.grade * r * p.usage ≤ gs c l + e)
    {ws : List (List Skeletal.RecursiveResult)}
    (hw : List.Pointwise
      (List.Pointwise (RecursiveResult.Corresponds (BlockType sig decl.names qs ps))) ws
      (decl.recursiveResults sig v qs ps χ hqp.inst)) :
    (decl.block sig hqp.inst).Erases
      (Skeletal.Branches.erase sig S hΓ r us ws (decl.cases.map fun x => x.2.2.params hqp.inst))
      (us.erase sig S hΓ r (decl.recursiveResults sig v qs ps χ hqp.inst)
        (decl.cases.map fun x => x.2.2.params hqp.inst)) := by
  intro D i hD hi a b πs κs πs' ks N ks' N' hN hN'
  have hk := Branches.results_corresponds hΓ r us hw _ hN hN'
  obtain ⟨w, u, hget, hκ, hks, rfl⟩ := Branches.of_get_erase hΓ r us _ _ hN'
  obtain ⟨⟨j, T, con⟩, hc⟩ : ∃ x, decl.cases[i]? = some x := by
    have hı : (decl.block sig hqp.inst).onlyCase D = _ := hd.onlyCase_eq hm hD
    rw [hi] at hı
    obtain ⟨T, -, hT⟩ := Option.bind_eq_some_iff.1 hı.symm
    split at hT
    · obtain ⟨x, hx, -⟩ := List.getElem?_of_findIdx?_eq_some hT
      exact ⟨x, hx⟩
    · exact nomatch hT
  let c : decl.DataCase := ⟨i, j, T, con, hc⟩
  obtain ⟨u', hu'⟩ := hus c
  cases Option.some.inj (hget.symm.trans hu')
  have hf : (decl.block sig hqp.inst).fields i = (con.fields hqp.inst).recursion decl.names := by
    simp only [TypeDeclaration.block, hc, Option.map_some, Option.getD_some]
  have hp : (decl.cases.map fun x => x.2.2.params hqp.inst)[i]? = some (con.params hqp.inst) := by
    rw [List.getElem?_map, hc]
    rfl
  refine ⟨?_, fun l => ?_, fun j => (hk j).mono fun _ _ => (BlockType.relates hd hm hqp).1,
    fun j l ı hj => ?_, fun x hx hx' ho => ?_⟩
  · rw [hf]
    exact Telescope.length_recursion _ _
  · rw [hκ, hp]
    have hl : (con.params hqp.inst)[(l : Nat)]? = some ((con.params hqp.inst)[(l : Nat)]'l.isLt) :=
      List.getElem?_eq_getElem l.isLt
    simp only [Option.getD_some, hl, Grade.fieldCoefficient]
    rw [(hS₀ _).1 (hS.factor _ _ (.inr (hS.factor _ _ (.inl hr))))]
    exact (by decide : (.zero : Multiplicity) ≤ .zero)
  · have hw' : (decl.recursiveResults sig v qs ps χ hqp.inst)[i]? =
        some (con.recursiveResults sig v decl.names qs ps χ hqp.inst) := by
      rw [TypeDeclaration.recursiveResults, List.getElem?_map, hc]
      rfl
    rcases hks j with h | h
    · exact nomatch h.symm.trans hj
    · rw [hw', Option.getD_some, Constructor.getElem?_recursiveResults, hj] at h
      cases hl : (Telescope.nestPositions ((con.fields hqp.inst).nest decl.names) 0)[(j : Nat)]?
        with
      | none =>
        rw [hl] at h
        exact nomatch h
      | some l' =>
        rw [hl, Option.map_some, Option.getD_some] at h
        obtain ⟨rfl, D', hD', hı⟩ := RecursiveResult.ofField_eq_field.1 h.symm
        have hD' := Option.join_eq_some_iff.1 hD'
        exact ⟨D', Telescope.mem_recursion (List.mem_of_getElem? hD'), hf ▸ hD', hı⟩
  · obtain ⟨y, hy, ho⟩ := Target.occurs_rename _ ho
    have hyx := TargetRen.val_of_lift_eq_some hy hx'
    have hy' := Target.occurs_cast _ _ _ ho
    refine Usage.absent hd hS _ (hu c u' hu') ?_ hy'
    have hb : (con.nestResultParams hqp.inst decl.names).length ≤ (x : Nat) := hx
    have ha : (x : Nat) < (con.params hqp.inst).length +
      (con.nestResultParams hqp.inst decl.names).length := hx'
    have hla : (con.params hqp.inst).length - 1 -
        ((x : Nat) - (con.nestResultParams hqp.inst decl.names).length) <
        (con.params hqp.inst).length := by
      omega
    have hy₀ : (x : Nat) + ((con.params hqp.inst).length - 1 -
        ((x : Nat) - (con.nestResultParams hqp.inst decl.names).length) + 1) =
        (con.params hqp.inst).length + (con.nestResultParams hqp.inst decl.names).length := by
      omega
    refine Eq.subst (motive := (· ∈ S)) (GradeVector.extendResults_field
      ((δs c).extendParams (es c) decl.varyingParams) (gs c) (fs c)
      ((con.fields hqp.inst).nest decl.names) (con.params hqp.inst) hla ?_).symm ?_
    · exact (congrArg (· + _) hyx).trans hy₀
    · obtain ⟨_, hle⟩ := hg c _ _ (List.getElem?_eq_getElem hla)
      exact hS.add _ _ (hS.le _ _ hle
        (hS.factor _ _ (.inl (hS.factor _ _ (.inr hr)))))

/-! ## Terms -/

mutual

/-- The two erasures of a term that the usage types in the mode `11ᵐ` correspond. -/
theorem Usage.erase_corresponds {sig : Signature} (hd : sig.Distinct) {k : Nat} {Γ : Scope}
    {γ : GradeVector Γ.length} {m : Mode} {t : Term k Γ} {S : Set Grade} [DecidablePred (· ∈ S)]
    (hS : ErasesUncounted .oneOne S) (hS₀ : ∀ p, p ∈ S ↔ p.run = .zero) (hm : m = .oneOne)
    (hΓ : Γ.FirstOrder) : Usage sig γ m t →
      Target.Corresponds sig (Erasable sig) (Skeletal.Term.erase sig S hΓ t) (t.erase sig S hΓ)
  | .var (e := .secondOrder ..) (x := y) _ => nomatch hΓ _ y.mem
  | .var (e := .var) _ => .var
  | .const .. => .const
  | .sort => .erased
  | .inst .. => .erased
  | .ctor (D := D) (con := con) h hc hqp hts => by
    simp only [Skeletal.Term.erase, Term.erase, hd.fieldParams h hc hqp, Option.getD_some]
    cases sig.constructorCase D con.name with
    | some i => exact .ctor (UsageArgs.erase_corresponds hd hS hS₀ hm hΓ hts)
    | none => exact .erased
  | .recursor (decl := decl) (D := D) (us := us) (r := r) (κ := κ) (ς := ς) (χ' := χ) (qs := qs)
      (ps := ps) h hI _ ht hul hus _ hu hg _ _ _ _ => by
    have hw := hd.recursiveResults_corresponds h hI.toAsMany ⟨κ.quality, r, ς⟩ χ
    have hN := Branches.erase_corresponds hΓ r (fun _ _ => BlockType.sameType) _ hw
      ((sig.caseFieldParams D qs ps).getD []) fun i v a b u hget => by
        have hi : i < _ := hul ▸ Branches.lt_length_of_get hget
        obtain ⟨⟨j, T', con⟩, hc⟩ : ∃ c, _ = some c := ⟨_, List.getElem?_eq_getElem hi⟩
        obtain ⟨u', hu'⟩ := hus ⟨i, j, T', con, hc⟩
        cases Option.some.inj (hget.symm.trans hu')
        exact Usage.erase_corresponds hd hS hS₀ hm _ (hu ⟨i, j, T', con, hc⟩ u' hu')
    simp only [Skeletal.Term.erase, Term.erase, Signature.recursionRequirement_eq]
    by_cases hr : r ∈ S
    · simp only [hr, ↓reduceIte, (hS₀ r).1 hr]
      have hD := TypeDeclaration.name_mem_names h.2.1
      rw [h.2.2] at hD
      refine .recursorErased ⟨decl.block sig hI.inst, fun _ _ h' => ?_, ?_, ?_⟩ hN
      · obtain ⟨D', hD', hZ, hı⟩ := (BlockType.relates hd h.1 hI.toAsMany).2 h'
        exact ⟨D', qs, ps, ⟨κ.quality, r, ς⟩, χ, (hS₀ r).1 hr, hZ, hı, congrArg Grade.run
          (hd.recursionRequirement_block h hD' hI.toAsMany _ χ)⟩
      · exact (BlockType.relates hd h.1 hI.toAsMany).1 ⟨D, hD, rfl, rfl⟩
      · rw [hd.caseFieldParams h hI.toAsMany, hd.recursiveResults h hI.toAsMany]
        rw [hd.recursiveResults h hI.toAsMany] at hw
        exact TypeDeclaration.block_erases hd hS hS₀ hΓ h.1 hI.toAsMany hr _ χ hus
          (fun c u h' => hm ▸ hu c u h') (fun c l p h' => ⟨_, hm ▸ hg c l p h'⟩) hw
    · simp only [hr, ↓reduceIte]
      exact .recursor (fun h => hr ((hS₀ r).2 h))
        (Usage.erase_corresponds hd hS hS₀ (hm ▸ hS.mode r hr) hΓ ht) hN
  | .obs (D := D) (d := d) h hqp hpos ht hbs _ => by
    simp only [Skeletal.Term.erase, Term.erase, hd.argumentParams h hqp hpos, Option.getD_some]
    cases sig.destructorCase D d with
    | some i =>
      exact .obs (Usage.erase_corresponds hd hS hS₀ hm hΓ ht)
        (UsageArgs.erase_corresponds hd hS hS₀ hm hΓ hbs)
    | none => exact .erased
  | .corec (decl := decl) (r := r) h hqp hh hS₁ _ hss hgl _ hSs hgs hgu _ _ _ => by
    simp only [Skeletal.Term.erase, Term.erase, hd.position h hh, Option.bind_some, hS₁,
      Option.elim]
    refine .corec (UsageArgs.erase_corresponds_mul hd hS hS₀ hΓ (hm ▸ rfl) hss)
      (DestructorBranches.erase_corresponds hΓ _ _ _ _ fun i nv b c v p hget hgi hp => ?_)
    obtain ⟨c, ps'', S', g, rfl, hSj, hg, hpg, -⟩ :=
      hd.corecCase h hqp hSs hgl hgs (DestructorBranches.lt_length_of_get hget)
    cases Option.some.inj (hgi.symm.trans hpg)
    cases Option.some.inj (hget.symm.trans hg)
    exact Usage.erase_corresponds hd hS hS₀ (hm ▸ hS.mode c.p hp) _ (hgu c ps'' S' g hSj hg)
  | .equality .. | .reflProof .. | .propExt .. | .proj .. | .coind .. => .erased
  | .transp _ _ _ _ _ hu => by
    simp only [Skeletal.Term.erase, Term.erase]
    exact Usage.erase_corresponds hd hS hS₀ hm hΓ hu
  | .sub h _ => Usage.erase_corresponds hd hS hS₀ hm hΓ h

/-- The two erasures of the arguments of a telescope correspond. -/
theorem UsageArgs.erase_corresponds {sig : Signature} (hd : sig.Distinct) {k : Nat} {Γ : Scope}
    {m : Mode} {S : Set Grade} [DecidablePred (· ∈ S)] (hS : ErasesUncounted .oneOne S)
    (hS₀ : ∀ p, p ∈ S ↔ p.run = .zero) (hm : m = .oneOne) (hΓ : Γ.FirstOrder)
    {ps : List Parameter} {γ : GradeVector Γ.length} {ts : Args k Γ ps} : UsageArgs sig γ m ts →
      Targets.Corresponds sig (Erasable sig) (Skeletal.Terms.erase sig S hΓ ts.terms ps)
        (ts.terms.erase sig S hΓ ps)
  | .nil => .nil
  | .cons (p := p) ht hts => by
    simp only [Args.terms, Skeletal.Terms.erase, Terms.erase]
    refine .cons ?_ (UsageArgs.erase_corresponds hd hS hS₀ hm hΓ hts)
    by_cases hp : p.usage ∈ S
    · simp only [hp, ↓reduceIte]
      exact .erased
    · simp only [hp, ↓reduceIte]
      exact Usage.erase_corresponds hd hS hS₀ (hm ▸ hS.mode _ hp) hΓ ht

/-- The two erasures of the entries of a state, whose grades a grade scales, correspond. -/
theorem UsageArgs.erase_corresponds_mul {sig : Signature} (hd : sig.Distinct) {k : Nat}
    {Γ : Scope} {m' : Mode} {S : Set Grade} [DecidablePred (· ∈ S)]
    (hS : ErasesUncounted .oneOne S) (hS₀ : ∀ p, p ∈ S ↔ p.run = .zero) (hΓ : Γ.FirstOrder)
    {r : Grade} (hm : .oneOne ⊙ r = m') {ps : List Parameter} {γ : GradeVector Γ.length}
    {ts : Args k Γ ps} : UsageArgs sig γ m' ts →
      Targets.Corresponds sig (Erasable sig)
        (Skeletal.Terms.erase sig S hΓ ts.terms (ps.map fun p => ⟨r * p.usage, p.requirement⟩))
        (ts.terms.erase sig S hΓ (ps.map fun p => ⟨r * p.usage, p.requirement⟩))
  | .nil => .nil
  | .cons (p := p) ht hts => by
    simp only [Args.terms, List.map_cons, Skeletal.Terms.erase, Terms.erase]
    refine .cons ?_ (UsageArgs.erase_corresponds_mul hd hS hS₀ hΓ hm hts)
    by_cases hp : r * p.usage ∈ S
    · simp only [hp, ↓reduceIte]
      exact .erased
    · simp only [hp, ↓reduceIte]
      have hr : r ∉ S := fun hr => hp (hS.factor _ _ (.inl hr))
      have hpu : p.usage ∉ S := fun hpu => hp (hS.factor _ _ (.inr hpu))
      exact Usage.erase_corresponds hd hS hS₀ (by rw [← hm, hS.mode r hr, hS.mode _ hpu]) hΓ ht

end

end Sic.Core
