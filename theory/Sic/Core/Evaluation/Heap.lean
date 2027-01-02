module

public import Sic.Core.Evaluation

/-!
# Heap

This module defines the extension of the heaps of annex 20 of RFC 36.
The evaluation only allocates, at the end of the heap, and never changes a value, so that a heap at
a later point of a run extends the heap at an earlier point, `H ⊑ H'`, which keeps the value at each
address of `H`.
The relation of run time of the erasure relates a term to an address in a heap, and the values that
it reads at the addresses of `H` stay in each heap that extends `H`.

ADE run their target language by reduction, without heap, so that they have no extension.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

/-- `H ⊑ H'`: the heap `H'` extends the heap `H`, with the same value at each address of `H`.
RFC: `\sqsubseteq_H` -/
abbrev Heap.Extends (H H' : Heap) : Prop := H <+: H'

/-- A heap that extends `H` has the value of `H` at each address of `H`.
RFC: `\sqsubseteq_H.\mathsf{get}` -/
theorem Heap.Extends.getElem? {H H' : Heap} {a : Nat} {v : Value} (h : H.Extends H')
    (ha : H[a]? = some v) : H'[a]? = some v := by
  obtain ⟨_, rfl⟩ := h
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 ha).1, ha]

mutual

theorem EvalResume.extends {H H' : Heap} {n : Nat} {E : List Nat} {Ps : TargetCorecBranches n}
    {o : Resumption} {c : Nat} {ψ : ResultOwnership Multiplicity c} {w v : Nat} :
    EvalResume H n E Ps o ψ w v H' → H.Extends H'
  | .none | .done _ _ _ _ | .dataErased _ => List.prefix_refl _
  | .next _ _ | .erased _ | .codata | .rebind _ _ => List.prefix_append _ _
  | .data _ _ hs => hs.extends.trans (List.prefix_append _ _)

theorem EvalResumeFields.extends {H H' : Heap} {n : Nat} {E : List Nat}
    {Ps : TargetCorecBranches n} {ks : ResumptionCtors} {fs : ResumptionFields}
    {as as' : List Nat} : EvalResumeFields H n E Ps ks fs as as' H' → H.Extends H'
  | .nil => List.prefix_refl _
  | .cons h hs => h.extends.trans hs.extends

end

mutual

/-- The evaluation extends the heap.
RFC: `\mathsf{ext}_\Downarrow` -/
theorem Eval.extends {P : Program} {ϖ : Multiplicity} {n : Nat} {H H' : Heap} {E : List Nat}
    {M : Target n} {a : Nat} {R : List Nat} : Eval P ϖ H E M a H' R → H.Extends H'
  | .var _ _ => List.prefix_refl _
  | .const _ hM => hM.extends
  | .erased => List.prefix_append _ _
  | .ctor hs => hs.extends.trans (List.prefix_append _ _)
  | .recursor h hr => h.extends.trans hr.extends
  | .obs h hs ho => h.extends.trans (hs.extends.trans ho.extends)
  | .corec hs => hs.extends.trans (List.prefix_append _ _)

theorem EvalAll.extends {P : Program} {ϖ : Multiplicity} {n : Nat} {H H' : Heap} {E : List Nat}
    {Ms : Targets n} {as : List Nat} {R : List Nat} : EvalAll P ϖ H E Ms as H' R → H.Extends H'
  | .nil => List.prefix_refl _
  | .cons h hs => h.extends.trans hs.extends

theorem EvalRec.extends {P : Program} {ϖ : Multiplicity} {n : Nat} {H H' : Heap} {E : List Nat}
    {ı : Option Nat} {ρ ϱ : Multiplicity} {Ns : TargetBranches n} {a v : Nat} {R : List Nat} :
    EvalRec P ϖ H E ı ρ ϱ Ns a v H' R → H.Extends H'
  | .iota _ _ _ _ _ _ hr hv | .iotaErased _ _ _ hr hv =>
    hr.extends.trans ((List.prefix_append _ _).trans hv.extends)

theorem EvalResults.extends {P : Program} {ϖ : Multiplicity} {n : Nat} {H H' : Heap} {E : List Nat}
    {ρ ϱ : Multiplicity} {Ns : TargetBranches n} {as : List Nat} {ks : List RecursiveResult}
    {πs' : List Multiplicity} {rs : List Nat} {R : List Nat} :
    EvalResults P ϖ H E ρ ϱ Ns as ks πs' rs H' R → H.Extends H'
  | .nil => List.prefix_refl _
  | .erased hs => (List.prefix_append _ _).trans hs.extends
  | .recursor _ h hs => h.extends.trans hs.extends
  | .nested _ h hs => (List.prefix_append _ _).trans (h.extends.trans hs.extends)

theorem EvalObs.extends {P : Program} {ϖ : Multiplicity} {H H' : Heap} {a i c : Nat}
    {ψ : ResultOwnership Multiplicity c} {ς : Multiplicity} {πs ϱs : List Multiplicity}
    {bs : List Nat} {v : Nat} {R : List Nat} : EvalObs P ϖ H a i ψ ς πs ϱs bs v H' R → H.Extends H'
  | .beta _ _ _ _ _ _ _ _ _ _ hw hr => (List.prefix_append _ _).trans (hw.extends.trans hr.extends)
  | .resumed _ _ ho hr => ho.extends.trans hr.extends

end

/-! ## Cells

An environment binds a list of addresses when each of its cells holds the address at its index, as
the cells that a binding allocates do, in each heap that extends the heap where they are. -/

theorem Heap.Binds.mono {H H' : Heap} (hH : H.Extends H') :
    {E as : List Nat} → H.Binds E as → H'.Binds E as
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨⟨π, hc⟩, hE⟩ => ⟨⟨π, hH.getElem? hc⟩, Heap.Binds.mono hH hE⟩

theorem Heap.Binds.getElem? {H : Heap} :
    {E as : List Nat} → H.Binds E as → {i a : Nat} → as[i]? = some a →
      ∃ c π, E[i]? = some c ∧ H[c]? = some (.cell π a)
  | _ :: _, _ :: _, ⟨⟨π, hc⟩, _⟩, 0, _, ha => by
    cases ha
    exact ⟨_, π, rfl, hc⟩
  | _ :: _, _ :: _, ⟨_, hE⟩, _ + 1, _, ha => Heap.Binds.getElem? hE ha
  | [], [], _, _, _, ha => nomatch ha

theorem Heap.Binds.append {H : Heap} :
    {E₁ as₁ : List Nat} → {E₂ as₂ : List Nat} → H.Binds E₁ as₁ → H.Binds E₂ as₂ →
      H.Binds (E₁ ++ E₂) (as₁ ++ as₂)
  | [], [], _, _, _, h => h
  | _ :: _, _ :: _, _, _, ⟨hc, hE⟩, h => ⟨hc, Heap.Binds.append hE h⟩

theorem Heap.Binds.of_append {H : Heap} :
    {E₁ as₁ E₂ as₂ : List Nat} → E₁.length = as₁.length → H.Binds (E₁ ++ E₂) (as₁ ++ as₂) →
      H.Binds E₁ as₁ ∧ H.Binds E₂ as₂
  | [], [], _, _, _, h => ⟨trivial, h⟩
  | _ :: _, _ :: _, _, _, hl, ⟨hc, h⟩ =>
    have ih := Heap.Binds.of_append (Nat.succ.inj hl) h
    ⟨⟨hc, ih.1⟩, ih.2⟩

theorem Heap.Binds.reverse {H : Heap} :
    {E as : List Nat} → H.Binds E as → H.Binds E.reverse as.reverse
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨hc, hE⟩ => by
    rw [List.reverse_cons, List.reverse_cons]
    exact Heap.Binds.append (Heap.Binds.reverse hE) ⟨hc, trivial⟩

theorem Heap.binds_bind (H : Heap) {πs : List Multiplicity} {as : List Nat}
    (h : πs.length = as.length) :
    (H.bind πs as).Binds (List.range' H.length as.length) as := by
  induction as generalizing H πs with
  | nil => trivial
  | cons a as ih =>
    cases πs with
    | nil => cases h
    | cons π πs =>
      refine ⟨⟨π, ?_⟩, ?_⟩
      · simp [Heap.bind]
      · have ih' := ih (H ++ [.cell π a]) (πs := πs) (Nat.succ.inj h)
        simp only [Heap.bind, List.append_assoc, List.length_append, List.length_cons,
          List.length_nil] at ih' ⊢
        simpa [List.range'_succ] using ih'

end Sic.Core
