module

public import Sic.Core.ClosureFree
public import Sic.Core.Evaluation.Demand
public import Sic.Core.Nesting.Relation
public import Sic.Core.RunTime.Relation
import Sic.Core.Meaning.Equality.Properties
import Sic.Core.Meaning.RunTime.Properties
import Sic.Core.Soundness.Closed
import Sic.Core.Syntax.Signature

/-!
# Closure-Free Types at Run Time

This module states that the relation of run time relates the closed terms of a closure-free type, of
`Sic/Core/ClosureFree.lean`, to addresses of data only, `H ⊢ ℓ data`.
The graph of the relations of run time gives the relation of a type from those of its fields, and
the relation of a field that run time uses from the type of this field, which is closure-free.

ADE relate the terms of the natural numbers to numerals, without heap and without closure.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading
open Sic.Math (IsPer)

/-! ## Canonical Types -/

/-- The closed term `v` is an instance of a data type, in a universe of types, that is
closure-free. -/
def Term.IsClosureFreeInst (sig : Signature) (v : Term 0 []) : Prop :=
  v.IsClosureFree sig ∧ (∃ k, v.IsTypeOfSort sig .type k) ∧ ∃ (decl : TypeDeclaration) (D : Name)
      (T : DataType decl.sorts decl.grades decl.levels decl.scope) (qs : List Quality)
      (ls : List (Level 0)) (ps : List Grade) (as : InstanceArgs 0 [] decl.scope),
      v = .inst D qs ls ps as ∧ sig.HasDataType D decl T

theorem Term.IsClosureFree.computes {sig : Signature} {ι : Interpretation} {A v : Term 0 []}
    (hd : sig.Distinct) (hA : A.IsClosureFree sig) (hv : Computesι sig ι A v) :
    v.IsClosureFreeInst sig := by
  obtain ⟨decl, D, T, qs, ls, ps, as, hI, hr, hD, hs, hi⟩ := hA.exists_inst
  cases RedStar.det hd.interpret hr.interpret (Whnf.inst _ _ _ _ _) hv.1 hv.2
  exact ⟨hi, ⟨hI.sort.level.closedValue, hs ▸
    Term.IsTypeOfSort.inst hD.1 (hD.2.2 ▸ TypeDeclaration.name_mem_names hD.2.1) hI rfl⟩,
    decl, D, T, qs, ls, ps, as, rfl, hD⟩

/-! ## Relations of Data

A relation of run time is one of data when it relates terms to values that are data only. -/

/-- The relation `R` relates terms to addresses of data only. -/
def RunRel.IsData (R : RunRel) : Prop :=
  ∀ (H : Heap) (t : Term 0 []) (a : Nat), R H t a → H.IsData a

/-- What a position holds relates the terms of each closure-free type to addresses of data only. -/
def RunNestLeaf.IsData (sig : Signature) (Y : RunNestLeaf) : Prop :=
  ∀ A : Term 0 [], A.IsClosureFree sig → (Y A).IsData

theorem RunRel.IsData.computed {sig : Signature} {ι : Interpretation} {R : RunRel} (h : R.IsData) :
    (R.computed sig ι).IsData := fun H _ a ⟨v, _, hv⟩ => h H v a hv

/-- The relation `J` relates the terms of the entries of the parameters `ps` to addresses of which
each is data, when run time uses the grade of its entry. -/
def RunFieldsRel.IsData (ps : List Parameter) (J : RunFieldsRel) : Prop :=
  ∀ H ts as, J H ts as → ∀ (j a : Nat) (p : Parameter), ps[j]? = some p → as[j]? = some a →
    p.usage ∉ Mode.oneOne.erased → H.IsData a

theorem RunFieldsRel.IsData.cons {p : Parameter} {ps : List Parameter} {Q : RunRel}
    {G : Term 0 [] → RunFieldsRel} (hQ : p.usage ∉ Mode.oneOne.erased → Q.IsData)
    (hG : ∀ {H t a}, Q H t a → (G t).IsData ps) : (RunFieldsRel.cons Q G).IsData (p :: ps) :=
  fun H ts as h j => by
    cases ts with
    | nil => exact h.elim
    | cons t ts =>
      cases as with
      | nil => exact h.elim
      | cons b bs =>
        intro a p' hp ha hu
        cases j with
        | zero => cases hp; cases ha; exact hQ hu H t b h.1
        | succ j => exact hG h.1 H ts bs h.2 j a p' hp ha hu

/-! ## Blocks

The least fixed point of a block relates the terms of a closure-free type to data only, by the
family of the addresses that are data at the instances that `E` relates to a closure-free type. -/

/-- The family that relates, at the instance `A`, a term to an address when this address is one of
data as soon as `A` is closure-free or `E` relates `A` to a closure-free type. -/
def dataFamily (sig : Signature) (E : IndexRel (Term 0 [])) : RunBlockFamily :=
  fun D A x => ∀ A₀, A = A₀ ∨ E D A A₀ → A₀.IsClosureFree sig → x.1.IsData x.2.2

theorem dataFamily_respects {sig : Signature} {E : IndexRel (Term 0 [])} (hE : ∀ D, IsPer (E D)) :
    (dataFamily sig E).Respects E := by
  have h : ∀ D b b', E D b b' → ∀ x, dataFamily sig E D b x → dataFamily sig E D b' x := by
    intro D b b' hb x h A₀ hA
    refine h A₀ (.inr ?_)
    rcases hA with rfl | hA
    · exact hb
    · exact (hE D).trans hb hA
  exact fun D b b' hb x => ⟨h D b b' hb x, h D b' b ((hE D).symm hb) x⟩

theorem dataFamily_leaf {sig : Signature} {ι : Interpretation} {E : IndexRel (Term 0 [])}
    (D : Name) : RunNestLeaf.IsData sig ((dataFamily sig E).leaf sig ι D) :=
  fun A hA _ _ _ h =>
    have ⟨_, _, h⟩ := h A (.refl A)
    h A (.inl rfl) hA

theorem runBlockRel_isData {sig : Signature} {decl : TypeDeclaration} {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} (hI : decl.AsMany qs ls ps)
    {E : IndexRel (Term 0 [])} (hE : decl.IndexData qs ls ps E)
    (hdecl : .typeDeclaration decl ∈ sig)
    {S : RunBlockFamily → Constructor decl.sorts decl.grades decl.levels decl.scope →
        Term 0 [] → RunFieldsRel}
    (hS : ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors,
        ∀ (ls' : List (Level 0)) (hI' : decl.AsMany qs ls' ps)
          (as' : InstanceArgs 0 [] decl.scope),
        E T'.name (.inst T'.name qs ls' ps as') (.inst T'.name qs ls' ps as') →
        (∀ B, (c.fieldsAt hI.inst hI'.levelSubst as').UsedType B → B.IsClosureFree sig) →
        (S (dataFamily sig E) c (.inst T'.name qs ls' ps as')).IsData (c.params hI.inst))
    (hb : ∀ X : RunBlockFamily, X.Respects E → ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors,
        ∀ A A', E T'.name A A' → ∀ H ts as, S X c A H ts as ↔ S X c A' H ts as)
    {D : Name} {v : Term 0 []} (hv : v.IsClosureFree sig) :
    RunRel.IsData (DataType.runBlockRel sig hI.inst decl.dataTypes E S D v) := by
  intro H t a h
  refine Family.lfp_least (dataFamily_respects hE.isPer) ?_ h v (.inl rfl) hv
  intro D b hbb x ⟨T, hT, hD, c, hc, i, ts, as, _, _, ha, hs⟩ A₀ hA hA₀
  subst hD
  have hbA : E T.name b A₀ := by
    rcases hA with rfl | hA
    · exact hbb
    · exact hA
  have hs := (hb _ (dataFamily_respects hE.isPer) T hT c hc _ _ hbA _ _ _).1 hs
  have hAA := (hE.isPer _).right hbA
  obtain ⟨ls', as', hl, rfl⟩ := hE.support _ _ hAA
  have hI' : decl.AsMany qs ls' ps := hI.levelEquiv hl.symm
  have hs := hS T hT c hc ls' hI' as' hAA
    (hA₀.unfold.2 (.refl _) ⟨hdecl, hT, rfl⟩ hc hI') _ _ _ hs
  refine .ctor ha fun j a π hπ ha hπ0 => ?_
  rw [List.getElem?_map] at hπ
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hπ
  exact hs j a p hp ha fun h => hπ0 ((Mode.erased_values.1 _).1 h)

/-! ## Graph

The relations that the graph of run time gives to the closure-free types are relations of data, by
mutual induction on the graph and by induction on the level. -/

section

variable {sig : Signature} {ι : Interpretation} {P : Program} {n : Nat}

mutual

theorem RunUnivRel.isData (hd : sig.Distinct)
    (hb : ∀ m, m < n → ∀ v R, (levelRel sig ι m).run P v R → v.IsClosureFreeInst sig → R.IsData)
    {v : Term 0 []} {R : RunRel} : RunUnivRel sig ι P n (fun m _ => levelRel sig ι m) v R →
      v.IsClosureFreeInst sig → R.IsData
  | .univ .., hv => by
    obtain ⟨-, -, _, _, _, _, _, _, _, h, _⟩ := hv; cases h
  | .prop .., hv => by
    obtain ⟨-, -, _, _, _, _, _, _, _, h, _⟩ := hv; cases h
  | .data h hI _ _ _ _ E hE _ S hS _ hb' _ _, hv => fun H t a hr =>
    runBlockRel_isData hI hE h.1 (fun T' hT' c hc ls' hI' as' hA hB =>
      RunTelRel.isData hd hb (hS _ (dataFamily_respects hE.isPer) T' hT' c hc ls' hI' as' hA)
        (fun i => Nest.map_rel₃ (fun D => dataFamily_leaf D) _) hB) hb' hv.1 H t a hr.2
  | .codata h _ hv' .., hv => by
    obtain ⟨-, -, _, _, _, _, _, _, _, h', hD⟩ := hv
    exact (hd.inst_data_codata hD h (h'.symm.trans hv')).elim
termination_by structural h => h

theorem RunTelRel.isData (hd : sig.Distinct)
    (hb : ∀ m, m < n → ∀ v R, (levelRel sig ι m).run P v R → v.IsClosureFreeInst sig → R.IsData)
    {rs : Nat → Nest RunNestLeaf} {ps : List Parameter} {Θ : Telescope 0 [] ps} {J : RunFieldsRel} :
    RunTelRel sig ι P n (fun m _ => levelRel sig ι m) rs Θ J →
      (∀ i, Nest.All (RunNestLeaf.IsData sig) (rs i)) →
      (∀ B, Θ.UsedType B → B.IsClosureFree sig) → J.IsData ps
  | .nil, _, _ => fun _ _ _ _ _ _ _ hp => nomatch hp
  | .cons hA _ hR G hG _ _, hrs, hB => .cons
      (fun hu H t a h => RunFieldRel.isData hd hb hR ((hB _ (.head hu)).computes hd hA) H t a
        (h.2 hu))
      fun {_ t _} h => RunTelRel.isData hd hb (hG t h.1) (fun i => hrs (i + 1))
        fun B hB' => hB B (.tail t hB')
  | .nested _ hR G hG _, hrs, hB => .cons
      (fun hu H t a h => RunNestRel.isData hd hb hR (hrs 0) (hB _ (.head hu)) H t a (h hu))
      fun {_ t _} _ => RunTelRel.isData hd hb (hG t) (fun i => hrs (i + 1))
        fun B hB' => hB B (.tail t hB')
termination_by structural h => h

theorem RunFieldRel.isData (hd : sig.Distinct)
    (hb : ∀ m, m < n → ∀ v R, (levelRel sig ι m).run P v R → v.IsClosureFreeInst sig → R.IsData)
    {v : Term 0 []} {R : RunRel} : RunFieldRel sig ι P n (fun m _ => levelRel sig ι m) v R →
      v.IsClosureFreeInst sig → R.IsData
  | .univ h, hv => (RunUnivRel.isData hd hb h hv).computed
  | .univBelow m hm h, hv => (hb m hm _ _ h hv).computed
  | .prop h, ⟨_, ⟨_, hk⟩, _⟩ => nomatch (hk.unique hd h.isTypeOfSort).1
  | .propBelow _ _ h, ⟨_, ⟨_, hk⟩, _⟩ =>
    nomatch (hk.unique hd (levelRel_prop_iff.1 h).isTypeOfSort).1
termination_by structural h => h

theorem RunNestRel.isData (hd : sig.Distinct)
    (hb : ∀ m, m < n → ∀ v R, (levelRel sig ι m).run P v R → v.IsClosureFreeInst sig → R.IsData)
    {ν : Nest RunNestLeaf} {A : Term 0 []} {R : RunRel} :
    RunNestRel sig ι P n (fun m _ => levelRel sig ι m) ν A R →
      Nest.All (RunNestLeaf.IsData sig) ν → A.IsClosureFree sig → R.IsData
  | .plain hA hR, _, hv => RunFieldRel.isData hd hb hR (hv.computes hd hA)
  | .direct (Y := Y), hν, hv => by
    cases hν with
    | direct h => exact h _ hv
  | .codata h _ hA .., _, hv => by
    subst hA
    obtain ⟨_, _, _, _, _, _, _, _, hr, hD, _⟩ := hv.unfold.1
    exact (hd.inst_data_codata hD h hr.inst_inv).elim
  | .codataProp h _ hA .., _, hv => by
    subst hA
    obtain ⟨_, _, _, _, _, _, _, _, hr, hD, _⟩ := hv.unfold.1
    exact (hd.inst_data_codata hD h hr.inst_inv).elim
  | .data h hI _ _ _ _ E hE _ S hS _ hb' _, hν, hv =>
    (runBlockRel_isData hI hE h.1 (fun T' hT' c hc ls' hI' as' hA hB =>
      RunTelRel.isData hd hb (hS _ (dataFamily_respects hE.isPer) T' hT' c hc ls' hI' as' hA)
        (Telescope.nestInAt_rel₃ (Nest.marks_rel₃ _ fun D => dataFamily_leaf D)
          (Nesting.ofArgs_rel₃ (by cases hν with | inst h => exact h)) _) hB) hb' hv).computed
  | .dataProp h hI hA _ hκ _, _, hv => by
    subst hA
    obtain ⟨_, _, _, _, _, _, _, hI', hr, hD, hs⟩ := hv.unfold.1
    obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.dataInst_unique hD h hr.inst_inv
    exact nomatch hs.symm.trans hκ
termination_by structural h => h

end

theorem levelRel_run_isData (hd : sig.Distinct) (n : Nat) {v : Term 0 []} {R : RunRel}
    (h : (levelRel sig ι n).run P v R) (hv : v.IsClosureFreeInst sig) : R.IsData := by
  induction n using Nat.strongRecOn generalizing v R with
  | ind n ih =>
    exact RunUnivRel.isData hd (fun m hm _ _ h hv => ih m hm h hv) (levelRel_run_iff.1 h) hv

/-- A closed term of a closure-free type is related to addresses of data only. -/
theorem RunsAs.isData (hd : sig.Distinct) {H : Heap} {t A : Term 0 []} {a : Nat}
    (h : RunsAs sig ι P H t a A) (hA : A.IsClosureFree sig) : H.IsData a := by
  obtain ⟨v, hv, h⟩ := h
  have hv := hA.computes hd hv
  have hn : ¬ IsProp sig ι v := fun ⟨_, _, h⟩ =>
    have ⟨_, hk⟩ := hv.2.1
    nomatch (hk.unique hd (levelRel_prop_iff.1 h).isTypeOfSort).1
  obtain h | ⟨R, hR, h⟩ := h
  · exact (hn h).elim
  · cases hR with
    | univ n hR => exact (levelRel_run_isData hd n hR hv).computed H t a h
    | prop n b hb _ => exact (hn ⟨n, b, hb⟩).elim

end

end Sic.Core
