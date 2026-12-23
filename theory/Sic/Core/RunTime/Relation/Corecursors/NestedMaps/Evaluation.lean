module

public import Sic.Core.Resumption.Agreement
public import Sic.Core.RunTime.Relation.Corecursors.NestedMaps.Sources
public import Sic.Core.Soundness.Corecursors.NestedMaps.Placed
import Sic.Core.Erasure.Unfolding
import Sic.Core.Resumption.Shift
import Sic.Core.RunTime.Relation.Corecursors.NestedMaps.Agreement
import Sic.Core.Syntax.Signature

/-!
# Evaluation of the Resumptions

This module states that the resumption of a value evaluates, when that of each of its positions
does.
The statement is apart from the relation of the resumed value, since the instances that a source
reaches out of the support of its target have no relation.

ADE have no declared types, and no corecursor.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {sig : Signature} {ι : Interpretation} {P : Program}

/-- The ownership of the resumption of a field or of an observation: its value is owned. -/
abbrev resumedOwnership : ResultOwnership Multiplicity 0 := ⟨some .one, fun _ => none⟩

/-- A resumption that is not the state of a position evaluates alike at every ownership of its
result, which the corecursor of a state alone reads. -/
theorem EvalResume.ownership {H H' : Heap} {n : Nat} {E : List Nat} {Ps : TargetCorecBranches n}
    {o : Resumption} (ho : ¬o.IsLeaf) {c c' : Nat} {ψ : ResultOwnership Multiplicity c} {w v : Nat}
    (h : EvalResume H n E Ps o ψ w v H') (ψ' : ResultOwnership Multiplicity c') :
    EvalResume H n E Ps o ψ' w v H' := by
  cases h with
  | none => exact .none
  | next h hs => exact .next h hs
  | erased h => exact .erased h
  | done h => exact absurd h ho
  | codata => exact .codata
  | data h hi hs => exact .data h hi hs
  | dataErased h => exact .dataErased h
  | rebind h h' => exact .rebind h h'

/-- A resumed nesting that agrees with that of an instance is not the state of a position. -/
theorem ResumedNest.Agrees.not_isLeaf {leaf : Nat → Resumption} {β : Type}
    {G : β → ResumedNest → Prop} {ϰ : ResumedNest} {νs : List (Nest β)} {A : Term 0 []}
    (h : ϰ.Agrees sig G (.inst νs) A) : ¬(ϰ.erase leaf).IsLeaf := by
  cases h <;> exact nofun

section

variable (sig ι P) (names : List Name) (κ : Universe 0) (r : Grade) (Ss : States 0 [])
  {m : Nat} (E₀ : List Nat) (Ps : TargetCorecBranches m) (leaf : Nat → Resumption)

/-- The resumption of each position `b` evaluates: at a term `x` that `a b` resumes at a type in the
support `E b`, and that runs as the value at `c` by the relation `σ b`, in each heap that extends
`H₀`, the resumption of each resumed nesting that `G` gives this position evaluates from `c`. -/
def EvaluatesPositions {β : Type} (q : β → Nest Name) (σ : β → Nest RunNestLeaf)
    (a : ResumeAction β) (E : β → Term 0 [] → Prop) (G : β → ResumedNest → Prop) (H₀ : Heap) :
    Prop :=
  ∀ b ϰ A x y H c, G b ϰ → E b A → a b A x y → H₀.Extends H →
    RunNestAs sig ι P (σ b) (A.positionsIn names κ r Grade.one Ss (q b)) H x c →
    ∀ H₁, H.Extends H₁ → ∃ v H', EvalResume H₁ m E₀ Ps (ϰ.erase leaf) resumedOwnership c v H'

end

variable {names : List Name} {κ : Universe 0} {r : Grade} {Ss : States 0 []}
  {m : Nat} {E₀ : List Nat} {Ps : TargetCorecBranches m} {leaf : Nat → Resumption}

/-- An instance that computes to a type has a sort of types. -/
theorem Term.ComputesToType.inst_quality (hd : sig.Distinct) {decl : TypeDeclaration} {D : Name}
    (h : .typeDeclaration decl ∈ sig) (hD : D ∈ decl.names) {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} (hI : decl.AsMany qs ls ps)
    {as : InstanceArgs 0 [] decl.scope}
    (hA : (Term.inst D qs ls ps as).ComputesToType sig ι) : hI.sort.quality = .type :=
  have ⟨_, hk⟩ := hA _ (Whnf.inst ..).computes
  ((Term.IsTypeOfSort.inst h hD hI rfl).unique hd hk).1

set_option maxRecDepth 2000 in
mutual

/-- The resumption of a value evaluates, when that of each position does: the term `t` is resumed at
the nesting `ν` of the type `A`, whose resumed nesting `ϰ` agrees with it, and runs as the value at
`c`. -/
theorem Res.evaluates (hd : sig.Distinct) (hleaf : ∀ j, (leaf j).IsLeaf) {H₀ : Heap} {k : Prop}
    {β : Type} {q : β → Nest Name} {a : ResumeAction β} {ν : Nest β} {A t w : Term 0 []} :
    Res sig ι k false q a ν A t w → k → ∀ {σ : β → Nest RunNestLeaf} {G : β → ResumedNest → Prop}
      {E : β → Term 0 [] → Prop} {ϰ : ResumedNest},
      EvaluatesPositions sig ι P names κ r Ss E₀ Ps leaf q σ a E G H₀ →
      ResumedNest.Agrees sig G ϰ ν A → ϰ.ClosedAt 0 → Term.Placed sig ι q E ν A →
      ((∃ νs, ν = .inst νs) →
        (A.positionsIn names κ r Grade.one Ss (ν.bind q)).ComputesToType sig ι) →
      ∀ {H : Heap} {c : Nat}, H₀.Extends H →
      RunNestAs sig ι P (ν.bind σ) (A.positionsIn names κ r Grade.one Ss (ν.bind q)) H t c →
      ∀ H₁, H.Extends H₁ → ∃ v H', EvalResume H₁ m E₀ Ps (ϰ.erase leaf) resumedOwnership c v H'
  | .plain _, _, _, _, _, _, _, ha, _, _, _, _, c, _, _, H₁, _ => by
    cases ha
    exact ⟨c, H₁, .none⟩
  | .direct h, _, _, _, _, _, hG, ha, _, hp, _, _, _, hH, hs, H₁, hH₁ => by
    cases ha with
    | direct ha =>
    cases hp with
    | direct hp => exact hG _ _ _ _ _ _ _ ha hp h hH hs H₁ hH₁
  | .codata h hI hA .., _, _, _, _, _, _, ha, _, _, _, _, _, _, _, _, _
  | .codataProp h hI hA .., _, _, _, _, _, _, ha, _, _, _, _, _, _, _, _, _ => by
    subst hA
    obtain ⟨_, _, _, rfl, -⟩ := ha.codata_inv hd h hI
    exact ⟨_, _, .codata⟩
  | .dataProp (νs := νs) h hI hA hκ .., _, _, _, _, _, _, ha, _, _, hn, _, _, _, _, _, _ => by
    subst hA
    have hn := hn ⟨_, rfl⟩
    simp only [Nest.bind] at hn
    rw [Term.positionsIn_ofArgs_inst] at hn
    exact nomatch hκ.symm.trans (hn.inst_quality hd h.1
      (h.2.2 ▸ TypeDeclaration.name_mem_names h.2.1) hI)
  | .data (νs := νs) (decl := decl) (D := D) (qs := qs) (ps := ps) h hI hA hκ Z hZ hl hk hv step,
      hk', σ, G, E, ϰ, hG, ha, hcl, hp, hn, H, c, hH, hs, H₁, hH₁ => by
    subst hA
    obtain ⟨cs, rfl, hcs⟩ := ha.data_inv hd h hI
    simp only [Nest.bind] at hs
    rw [Term.positionsIn_ofArgs_inst] at hs
    obtain ⟨v, hv', hc⟩ := hs.data_inv hd h hI hκ
    cases hp with
    | codata h' _ hA' => exact (hd.inst_data_codata h h' hA').elim
    | data h' _ hA' _ Zp hZp hlp hip _ stp =>
    obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.dataInst_unique h h' hA'
    let p : Term 0 [] → Term 0 [] := fun b =>
      b.positionsIn names κ r Grade.one Ss (Nest.ofArgs (Nest.bindList q νs))
    let maps : Nat → ResumedNest := .data cs
    have hcs' : cs.shift 1 = cs := (ResumedNest.data.inj hcl).1
    have hm : ∀ j c, (maps j).ClosedAt c := fun j =>
      ResumedNest.ClosedAt.mono (congrArg (ResumedNest.data · j) hcs')
    let C : RunBlockFamily := fun D' b x => ∀ A, b = p A → ∀ t w, Computesι sig ι t x.2.1 →
      Z D' A t w → Zp D' A → H₀.Extends x.1 → ∀ H₁, x.1.Extends H₁ → ∃ v H',
        EvalResume H₁ m E₀ Ps (.data (cs.erase leaf) (decl.names.idxOf D')) resumedOwnership
          x.2.2 v H'
    refine hc C (fun X hX T' hT' con hcon ls' hI' as₀ H ts as v e i hvc hi hcell hs A hA₀ t w ht
      hz hzp hH H₁ hH₁ => ?_) _ (Term.positionsIn_ofArgs_inst ..).symm _ _ hv' hZ hZp hH H₁ hH₁
    obtain ⟨as', rfl, rfl⟩ := Term.positionsIn_ofArgs_inst_inv hA₀.symm
    obtain ⟨l, _, as₁, hA₁, hls, bs, has⟩ := hip _ _ hzp
    cases hA₁
    obtain ⟨fs, hfs, hag⟩ := hcs hI' hls has T' hT' con hcon hi
    obtain ⟨hpos, hin⟩ := hk hk' T' hT' ls' hI' as' _ _ hz
    have hs' := hs.sourceAt (ν := innerNesting νs) (m := Nest.marks decl.names .inr)
      (q := innerBase q νs) (σ := Sum.elim σ fun D => .direct (RunBlockFamily.leaf sig ι X D))
      (Nest.marksBind_marks _ fun _ => rfl) (innerNesting_bind _ νs) (hpos con hcon)
      (InstanceArgs.positionsOf_toSubst Ss _ as' hin)
    have hlen : ts.length = (con.params hI.inst).length := hs.length_eq
    obtain ⟨v', ws, hy, hws, -⟩ := hv T' hT' con hcon ls' hI' as' _ _ _ _ hz ht hvc hlen
    have hG' : EvaluatesPositions sig ι P names κ r Ss E₀ Ps leaf (innerBase q νs)
        (Sum.elim σ fun D => .direct (RunBlockFamily.leaf sig ι X D))
        (Sum.elim a Z) (Sum.elim E Zp)
        (ResumedNest.unfoldedLeaf G (fun _ => True) decl.names maps) H₀ := by
      rintro (b | D') ϰ A x y H c hϰ hE hxy hH hs H₁ hH₁
      · exact hG b ϰ A x y H c hϰ hE hxy hH hs H₁ hH₁
      · obtain ⟨-, rfl⟩ := hϰ
        obtain ⟨v, hv, hx⟩ := hs.direct_inv _ (.refl _)
        exact hX _ _ _ hx A rfl x y hv hxy hE hH H₁ hH₁
    have hfs' : fs.shift 1 = fs := cs.shift_of_get hcs' hfs
    obtain ⟨as', H', hev⟩ := ResFields.evaluates hd hleaf (ks := cs.erase leaf)
      (step T' hT' con hcon ls' hI' as' _ _ _ _ _ _ hz ht hy hvc hws hlen) hk' id hG'
      (hag.unfold hm) ((fs.shift_succ_unfold hm 0).symm.trans
        (congrArg (fun f => f.unfold maps 0) hfs'))
      (stp T' hT' con hcon ls' hI' as' hzp) (fs.erase_unfold (maps := maps) hleaf 0) hH hs' H₁ hH₁
    exact ⟨_, _, .data (hH₁.getElem? hcell) (by rw [ResumedNestCtors.get_erase, hfs]; rfl) hev⟩
termination_by structural h => h

/-- `Res.evaluates` of the fields of a constructor. -/
theorem ResFields.evaluates (hd : sig.Distinct) (hleaf : ∀ j, (leaf j).IsLeaf) {H₀ : Heap}
    {k s : Prop} {ks : ResumptionCtors} {β : Type} {q : β → Nest Name} {a : ResumeAction β}
    {mk : Name → Option β} {Γ : Scope} {ν : Nesting β Γ} {ps : List Parameter}
    {Θ : Telescope 0 Γ ps} {θ : Subst 0 [] Γ} {ts ws : Terms 0 []} :
    ResFields sig ι k false s q a mk @ν Θ @θ ts ws → k → ¬s →
      ∀ {σ : β → Nest RunNestLeaf} {G : β → ResumedNest → Prop}
      {E : β → Term 0 [] → Prop} {fs : ResumedNestFields} {fse : ResumptionFields},
      EvaluatesPositions sig ι P names κ r Ss E₀ Ps leaf q σ a E G H₀ →
      ResumedNestFields.Agrees sig G mk @ν Θ @θ fs → fs.shift 0 = fs →
      Telescope.Placed sig ι q E mk @ν Θ @θ →
      fse.unfold (.data ks) 0 = fs.erase leaf →
      ∀ {H : Heap} {as : List Nat}, H₀.Extends H →
      RunTelSourceAt sig ι P names κ r Ss q σ mk @ν Θ @θ H ts as →
      ∀ H₁, H.Extends H₁ → ∃ as' H', EvalResumeFields H₁ m E₀ Ps ks fse as as' H'
  | .nil, _, _, _, _, _, _, fse, _, ha, _, _, he, _, as, _, hs, H₁, _ => by
    cases ha
    cases as with
    | cons => exact hs.elim
    | nil =>
    cases fse with
    | nil => exact ⟨_, _, .nil⟩
    | cons => exact nomatch he
  | .cons (p := p) h heq hs, hk, hns, σ, G, E, fs, fse, hG, ha, hcl, hp, he, H, as, hH, hsr, H₁,
      hH₁ => by
    cases ha with
    | cons ha has =>
    cases hp with
    | cons hp hps =>
    cases as with
    | nil => exact hsr.elim
    | cons a as =>
    cases fse with
    | nil => exact nomatch he
    | cons ρ o fse =>
    simp only [ResumptionFields.unfold, ResumedNestFields.erase, ResumptionFields.cons.injEq] at he
    simp only [ResumedNestFields.shift, ResumedNestFields.cons.injEq] at hcl
    obtain ⟨hs₁, hs₂, hs₃⟩ := hsr
    have h₁ : ∃ a' H', EvalResume H₁ m E₀ Ps (o.unfold (.data ks)) resumedOwnership a a' H' := by
      rw [he.2.1]
      split
      · exact ⟨_, _, .none⟩
      · rename_i hz
        have hs₂ := hs₂ fun h => hz ((by decide : ∀ p ∈ Mode.oneOne.erased, p.run = .zero) _ h)
        exact Res.evaluates hd hleaf (h fun hs => absurd hs hns) hk hG ha hcl.2.1 hp
          (fun _ => hs₂.2) hH hs₂.1 H₁ hH₁
    obtain ⟨a', H', hev⟩ := h₁
    obtain ⟨as', H'', hevs⟩ := ResFields.evaluates hd hleaf (hs _ hs₁) hk hns hG (has _) hcl.2.2
      (hps _ _ hs₁) he.2.2 hH hs₃ H' (hH₁.trans hev.extends)
    exact ⟨_, _, .cons hev hevs⟩
termination_by structural h => h

end

end Sic.Core
