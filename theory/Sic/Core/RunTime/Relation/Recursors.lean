module

public import Sic.Core.RunTime.Relation.Recursors.Constructor
public import Sic.Core.RunTime.Relation.Recursors.Nested
public import Sic.Core.RunTime.Relation.Recursors.Skeleton
import Sic.Core.Erasure.Fields
import Sic.Core.Erasure.Renaming
import Sic.Core.Meaning.Judgments
import Sic.Core.Meaning.Uniqueness
import Sic.Core.RunTime.Monotonicity
import Sic.Core.RunTime.Relation.Data
import Sic.Core.RunTime.Relation.DeclaredTypes
import Sic.Core.RunTime.Relation.Recursors.Erasure
import Sic.Core.RunTime.Relation.Skeleton
import Sic.Core.RunTime.Subsumption
import Sic.Core.Shape.Results.Factor
import Sic.Core.Shape.Results.Fields
import Sic.Core.Soundness.Closed
import Sic.Core.Soundness.Recursors

/-!
# Run Time of the Recursors

This module states that the recursors are valid at run time, `(rec)`: the erasure of a recursor
evaluates its term, or the term of the skeleton of its instance when its grade is erased, then
eliminates the value of the case of its constructor by the branch of the case, with its fields and
its recursive results, each the recursor on its recursive field, the corecursor of the shape of the
type of its nested field, `RunsAs.nested`, or `↯` when its grade is erased.

When the grade of the recursor is used at run time, the term of the recursor is related to the
address of its value at its instance, by `(®_μ)`, the least relations closed under its clauses: the
relations of the canonical terms that `(®_μ)` relates and on whose addresses the recursor evaluates
to the address of a value related to the recursor at the motive are closed, since the recursor on a
constructor steps to its branch, at the terms of the fields and at the recursive results, which
these relations relate to the addresses of the fields and of the results, when its motives are in a
universe; when they are propositions, the motive at the term is a proposition, which relates every
term to every address.

When the grade of the recursor is erased, every type of the block has one constructor at most, and
every field of the branch is erased, so that the term of the skeleton of the instance stands for the
term: the term computes to a canonical term that `(eq_μ)` relates, and the relations of the
canonical terms that `(eq_μ)` relates, whose type is accessible for `≺`, and on the terms of whose
skeletons the recursor evaluates to the address of a value related to the recursor at the motive,
are closed, since the term of the skeleton of a type unfolds into its constructor, applied to the
terms of the skeletons of the types of its recursive fields, within a depth that their ancestors,
fewer than the types of the block, never reach.

Both cases eliminate a constructor in the same way, once its fields are related to their addresses
and its recursive results evaluated, which `RunsAs.recursor_ctor` states.

ADE prove the validity of their recursors at run time in the modules of
`Graded/Erasure/LogicalRelation/Fundamental/`, one module for each type.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {sig : Signature} {ι : Interpretation} {P : Program}

theorem Terms.NestedRel.exists_of_mem {n : Nat} {s : Quality} {L : Name → NestLeaf} {D : Name} :
    {ps : List Parameter} → (ns : List (Nest Name)) → (Θ : Telescope 0 [] ps) →
    (ts us : Args 0 [] ps) → ns.length = ps.length →
    Terms.NestedRel sig ι n s L ns Θ ts.terms us.terms → some D ∈ ns.map Nest.blockName →
    ∃ A t u, L D A t u
  | [], [], .nil, .nil, .nil, _, _, h => nomatch h
  | _ :: _, ν :: ns, .cons _ _ A Θ, .cons t ts, .cons u us, hl, hN, hm => by
    rcases List.mem_cons.1 hm with he | hm
    · cases ν with
      | direct D' =>
        cases he
        obtain ⟨F, hF, hFt⟩ := hN.1 (fun h => nomatch h)
        cases hF with
        | direct _ => exact ⟨A, t, u, hFt⟩
      | plain => cases he
      | inst _ => cases he
    · exact Terms.NestedRel.exists_of_mem ns _ ts us (Nat.succ.inj hl) hN.2 hm
  | [], _ :: _, _, _, _, hl, _, _ => nomatch hl
  | _ :: _, [], _, _, _, hl, _, _ => nomatch hl

/-! ## Recursors

A recursor whose branches are valid at run time is related, at its motive, to the address of the
value that its erasure computes, whether its grade is used at run time or erased. -/

section

variable {Γ : Scope} {hΓ : Γ.FirstOrder} {ctx : Context 0 Γ} {decl : TypeDeclaration} {D : Name}
  {T : DataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
  {ls : List (Level 0)} {ps : List Grade} {hqp : Instance.AsMany decl.sorts decl.grades qs ps}
  {hl : ls.length = decl.levels}
  {as : InstanceArgs 0 Γ decl.scope} {r ς χ' : Grade} {Cs : Motives 0 Γ} {us : Branches 0 Γ}
  {δ : GradeVector Γ.length} {δs : Nat → GradeVector Γ.length} {gs : Nat → Nat → Grade}
  {κ : Universe 0}
  {Rs : (con : Constructor decl.sorts decl.grades decl.levels decl.scope) →
    Telescope 0 ((Γ.extend decl.varyingParams.length).extend (con.params hqp.inst).length)
      (con.nestResultParams hqp.inst decl.names)} {πs : Nat → List Grade}

theorem RunsAs.recursor (hd : sig.Distinct) (hord : sig.LiftsInOrder)
    (h : sig.HasDataType D decl T)
    (hv : ValidTypeDeclaration sig ι decl) (hadm : decl.constraint hqp.inst)
    (has : ValidInstanceArgsΓ sig ι ctx as
      ((decl.params hqp.inst).substLevels (ls.getFin hl)))
    {h' : Nat} {C : Term 0 ((Γ.extend decl.varyingParams.length).extend 1)}
    (hh : decl.dataTypes[h']? = some T) (hC : Cs.get h' = some ⟨decl.varyingParams.length, C⟩)
    (hprem : ValidRecursorPremises sig ι ctx decl qs ls ps ⟨hqp, hl⟩ as Cs us κ)
    (hrp : RunRecursorPremises sig ι ctx decl qs ls ps hqp hl as r ς χ' κ Cs us δ δs gs Rs πs)
    (husr : RunValidBranches sig ι P hΓ ctx decl qs ls ps hqp hl as r Cs us δs gs Rs)
    (hprop : sig.ErasesPropDestructors)
    (hs : (decl.sort hqp.inst).quality = .type)
    (hr : r ∉ Mode.oneOne.erased) {σ : Subst 0 [] Γ} {H : Heap} {E V : List Nat}
    (hσ : EqSubst sig ι ctx σ σ) (hEV : H.BindsAt δ E V) (hE : RunsAsSubst sig ι P H ctx δ σ V)
    {m : Nat} (g : TargetRen m Γ.length) (E' : List Nat)
    (hgE : ∀ x : Fin Γ.length, δ x ∉ Mode.oneOne.erased →
      ∃ y : Fin m, g x = some y ∧ E'[(y : Nat)]? = E[(x : Nat)]?) {H₁ : Heap}
    (hH₁ : H.Extends H₁) (ϖ₀ : Multiplicity) {t : Term 0 []} {a : Nat}
    (htv : ValidTerm₀ sig ι t (.inst D qs ls ps (as.subst σ)))
    (ht : RunsAs sig ι P H₁ t a (.inst D qs ls ps (as.subst σ))) :
    ∃ b H₂ tr, EvalRec P ϖ₀ H₁ E' r.run
        (sig.recursionRequirement D qs ps ⟨κ.quality, r, ς⟩ χ').run
        ((us.erase sig Mode.oneOne.erased hΓ r (sig.recursiveResults D qs ps ⟨κ.quality, r, ς⟩ χ')
          ((sig.caseFieldParams D qs ps).getD [])).rename g) a b H₂ tr ∧
      H₁.Extends H₂ ∧
      RunsAs sig ι P H₂ (.recursor r ς χ' D qs ls ps (as.subst σ) t κ (Cs.subst σ) (us.subst σ)) b
        ((C.subst (Subst.lift (Subst.append σ ((as.subst σ).varying decl.varying).toSubst))).subst₀
          (Subst₀.single t)) := by
  obtain ⟨hdecl, hT, rfl⟩ := id h
  have hnd : decl.names.Nodup := hd.nodup hdecl
  have hidx : ∀ j T', decl.dataTypes[j]? = some T' → decl.names.idxOf T'.name = j :=
    fun _ _ hj => TypeDeclaration.idxOf_dataTypes hnd hj
  have hasσ := has.2 σ σ hσ
  have hctx₀ := hv.params hqp.inst hadm (fun i => (ls.getFin hl i).closedValue)
  have hE₀ := decl.instanceRel_indexData (sig := sig) (ι := ι) ⟨hqp, hl⟩ hctx₀
  have hm := hv.runBlockMono hd ⟨hqp, hl⟩ hadm hs P
  obtain ⟨hS, -, hb⟩ := hv.runFieldsRelAt_premises hd ⟨hqp, hl⟩ hadm hs P
  have hsplit := InstanceArgs.withVarying_split decl.varying (as.subst σ)
  have hA₀ : decl.instanceRel sig ι hqp.inst (fun i => (ls.getFin hl i).closedValue) T.name
      (.inst T.name qs ls ps (as.subst σ)) (.inst T.name qs ls ps (as.subst σ)) :=
    (hE₀.isPer _).left (decl.instanceRel_inst (sig := sig) (ι := ι) ⟨hqp, hl⟩ T.name hasσ)
  let Ns := us.erase sig Mode.oneOne.erased hΓ r
    (sig.recursiveResults T.name qs ps ⟨κ.quality, r, ς⟩ χ')
    ((sig.caseFieldParams T.name qs ps).getD [])
  let ϱ := (sig.recursionRequirement T.name qs ps ⟨κ.quality, r, ς⟩ χ').run
  have hρ : r.run ≠ .zero := fun h0 => hr ((Mode.erased_values.1 r).2 h0)
  -- The terms of the block related to addresses, on which the recursor evaluates, at each instance
  -- of the support at the uniform arguments of the recursor, to an address related to it.
  let X : RunBlockFamily := fun D' A x =>
    Family.lfp (decl.instanceRel sig ι hqp.inst fun i => (ls.getFin hl i).closedValue)
      (DataType.runBlockStep sig hqp.inst decl.dataTypes
        fun X => decl.runFieldsRelAt sig ι ⟨hqp, hl⟩ P (X.leaf sig ι)) D' A x ∧
    ∀ ϖ' H', x.1.Extends H' → H.Extends H' →
      ∀ {m' : Nat} (g' : TargetRen m' Γ.length) (E'' : List Nat),
      (∀ y : Fin Γ.length, δ y ∉ Mode.oneOne.erased →
        ∃ z : Fin m', g' y = some z ∧ E''[(z : Nat)]? = E[(y : Nat)]?) →
      ∀ (C' : Term 0 ((Γ.extend decl.varyingParams.length).extend 1))
        (bs : Args 0 [] decl.varyingParams),
      Cs.get (decl.names.idxOf D') = some ⟨decl.varyingParams.length, C'⟩ →
      decl.instanceRel sig ι hqp.inst (fun i => (ls.getFin hl i).closedValue) D' A
        (.inst D' qs ls ps (((as.subst σ).uniform decl.varying).withVarying bs)) →
      ValidTerm₀ sig ι x.2.1
        (.inst D' qs ls ps (((as.subst σ).uniform decl.varying).withVarying bs)) →
      ∃ b H₂ tr, EvalRec P ϖ' H' E'' r.run ϱ (Ns.rename g') x.2.2 b H₂ tr ∧ H'.Extends H₂ ∧
        RunsAs sig ι P H₂ (.recursor r ς χ' D' qs ls ps
          (((as.subst σ).uniform decl.varying).withVarying bs) x.2.1 κ (Cs.subst σ) (us.subst σ)) b
          ((C'.subst (Subst.lift (Subst.append σ bs.toSubst))).subst₀ (Subst₀.single x.2.1))
  have hX : X.Respects (decl.instanceRel sig ι hqp.inst fun i => (ls.getFin hl i).closedValue) :=
    fun D' A A' hA x =>
      ⟨fun ⟨h₁, h₂⟩ => ⟨(Family.lfp_respects D' A A' hA x).1 h₁,
          fun ϖ' H' h₃ h₄ {_} g' E'' hg' C' bs hC' e => h₂ ϖ' H' h₃ h₄ g' E'' hg' C' bs hC'
            ((hE₀.isPer D').trans hA e)⟩,
        fun ⟨h₁, h₂⟩ => ⟨(Family.lfp_respects D' A A' hA x).2 h₁,
          fun ϖ' H' h₃ h₄ {_} g' E'' hg' C' bs hC' e => h₂ ϖ' H' h₃ h₄ g' E'' hg' C' bs hC'
            ((hE₀.isPer D').trans ((hE₀.isPer D').symm hA) e)⟩⟩
  -- An instance at which the family relates a term is of the support, an instance of a type of the
  -- block in its universe.
  have hXinst : ∀ D' A x, X D' A x → ∃ T' ∈ decl.dataTypes, T'.name = D' ∧
      ∃ (ls' : List (Level 0)) (a' : InstanceArgs 0 [] decl.scope),
        Level.ListEquiv ls' ls ∧ A = .inst D' qs ls' ps a' ∧
        RunUnivRel sig ι P (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
          (fun m _ => levelRel sig ι m) A
          (DataType.runBlockRel sig hqp.inst decl.dataTypes
            (decl.instanceRel sig ι hqp.inst fun i => (ls.getFin hl i).closedValue)
            (fun X => decl.runFieldsRelAt sig ι ⟨hqp, hl⟩ P (X.leaf sig ι)) D' A) :=
      fun D' A x hx => by
    have hA := Family.lfp_support hE₀.isPer hx.1
    obtain ⟨T', hT', rfl, -⟩ := DataType.runBlockRel_inv (H := x.1) (v := x.2.1) (a := x.2.2)
      hE₀.isPer hm hb hA hx.1
    obtain ⟨ls', a', hls', rfl⟩ := hE₀.support _ _ hA
    exact ⟨T', hT', rfl, ls', a', hls', rfl,
      hv.runUnivRel_at hd hdecl ⟨hqp, hl⟩ hadm hs P hT' (hls'.length_eq.trans hl) hls'.symm hA⟩
  have hXmono : ∀ D' A, RunRel.Monotone (fun H v a => X D' A (H, v, a)) := by
    intro D' A H₀ H₀' hH₀ w c hx
    obtain ⟨_, _, _, _, _, _, _, hU⟩ := hXinst D' A _ hx
    exact ⟨RunUnivRel.mono hd (levelRel_run_mono_lt hd _) hU hH₀ hx.1,
      fun ϖ' H' hH' hHH' => hx.2 ϖ' H' (hH₀.trans hH') hHH'⟩
  -- The recursor at a term that the leaf of the family relates to an address, at an instance of
  -- the support at the uniform arguments of the recursor.
  have hcore : ∀ D' (A t : Term 0 []) (H₀ : Heap) (c : Nat), X.leaf sig ι D' A H₀ t c →
      ∀ (C' : Term 0 ((Γ.extend decl.varyingParams.length).extend 1))
        (bs : Args 0 [] decl.varyingParams),
      Cs.get (decl.names.idxOf D') = some ⟨decl.varyingParams.length, C'⟩ →
      decl.instanceRel sig ι hqp.inst (fun i => (ls.getFin hl i).closedValue) D' A
        (.inst D' qs ls ps (((as.subst σ).uniform decl.varying).withVarying bs)) →
      ValidTerm₀ sig ι t A →
      ∀ ϖ' H', H₀.Extends H' → H.Extends H' →
      ∀ {m' : Nat} (g' : TargetRen m' Γ.length) (E'' : List Nat),
      (∀ y : Fin Γ.length, δ y ∉ Mode.oneOne.erased →
        ∃ z : Fin m', g' y = some z ∧ E''[(z : Nat)]? = E[(y : Nat)]?) →
      ∃ b H₂ tr, EvalRec P ϖ' H' E'' r.run ϱ (Ns.rename g') c b H₂ tr ∧ H'.Extends H₂ ∧
        RunsAs sig ι P H₂ (.recursor r ς χ' D' qs ls ps
          (((as.subst σ).uniform decl.varying).withVarying bs) t κ (Cs.subst σ) (us.subst σ)) b
          ((C'.subst (Subst.lift (Subst.append σ bs.toSubst))).subst₀ (Subst₀.single t)) := by
    intro D' A t H₀ c hx C' bs hC' e hvt ϖ' H' hH' hHH' m' g' E'' hg'
    obtain ⟨v, hcv, hXv⟩ := hx A (Term.LevelEquiv.refl _)
    obtain ⟨T₃, hT₃, rfl, -⟩ := hXinst _ _ _ hXv
    obtain ⟨j₃, hj₃⟩ := List.mem_iff_getElem?.1 hT₃
    rw [hidx j₃ T₃ hj₃] at hC'
    have hvt' := hvt.conv (ValidEqType₀.of_instanceRel hd ⟨hdecl, hT₃, rfl⟩ hv ⟨hqp, hl⟩ hadm e)
    have hvv := (ValidEqTerm₀.redStar_iff hd hcv.1).1 hvt'
    obtain ⟨b, H₂, tr, hev, hH₂, hrun⟩ := hXv.2 ϖ' H' hH' hHH' g' E'' hg' C' bs
      ((hidx j₃ T₃ hj₃).symm ▸ hC') e (hvv.trans hvv.symm)
    exact ⟨b, H₂, tr, hev, hH₂, RunsAs.recursor_of_redStar hd hv hadm hprem hrp.recursor hσ hj₃
      hC' ((hE₀.isPer _).right e) hcv.1 hvt' hrun⟩
  -- The leaves of the family give the recursive results at a position of an instance of the support
  -- at the uniform arguments of the recursor.
  have hleaf : ∀ (a : InstanceArgs 0 [] decl.scope),
      a.uniform decl.varying = (as.subst σ).uniform decl.varying →
      ∀ {m₁ : Nat} (g₁ : TargetRen m₁ Γ.length) (E₁ : List Nat),
      (∀ y : Fin Γ.length, δ y ∉ Mode.oneOne.erased →
        ∃ z : Fin m₁, g₁ y = some z ∧ E₁[(z : Nat)]? = E[(y : Nat)]?) → ∀ D',
      RunResultLeaf sig ι P ⟨κ.quality, r, ς⟩
        (Lifting.ofMotives decl.names qs ls ps
          (decl.varyingTelescope hqp.inst (ls.getFin hl) (as.subst σ)) (as.subst σ) κ.level χ'
          (Cs.subst σ))
        (Term.recursorAt r ς χ' qs ls ps (as.subst σ) κ (Cs.subst σ) (us.subst σ))
        (sig.blockShapes decl.names qs ps χ') r.run ϱ (Ns.rename g₁) E₁ H
        (((decl.params hqp.inst).atLevels fun i => (ls.getFin hl i).closedValue).positionRel
          sig ι (fun D => (decl.blockInstance hqp.inst D (.identity decl.scope)).atLevels
            fun i => (ls.getFin hl i).closedValue) decl.varying a.toSubst a.toSubst)
        D' (X.leaf sig ι D') := by
    intro a ha m₁ g₁ E₁ hE₁ D' A hA t hvt e A' mr ms hres hL hsh _ _ m₂ g₂ E₂ hE₂ H₃ O hHH₃ hO ϖ
      H₄ hH₄
    obtain ⟨_, -, b₁, -, rfl, -, f₁, -⟩ := TypeDeclaration.positionRel_inv ⟨hqp, hl⟩ hctx₀ hA
    rw [ha] at f₁
    obtain ⟨_, _, _, _, _, hA₁, rfl⟩ := hres.inv_direct
    obtain ⟨hΔ, -, -, -, -, has₁⟩ := Term.inst.inj hA₁
    obtain rfl := Scope.extend_inj decl.varying hΔ
    cases has₁
    obtain ⟨_, _, _, _, _, _, hb', hA₂, rfl⟩ := hL.inv_direct
    obtain ⟨hD', C₀, hC₀, rfl⟩ := Lifting.ofMotives_block_inv hb'
    obtain ⟨hΔ', -, -, -, -, has₂⟩ := Term.inst.inj hA₂
    obtain rfl := Scope.extend_inj decl.varying hΔ'
    cases has₂
    simp only [Term.shape, Signature.blockShapes, hD', ↓reduceIte, Option.some.injEq] at hsh
    subst hsh
    obtain ⟨j₃, T₃, C₃, hj₃, rfl, hC₃, rfl⟩ :=
      Motives.get_subst_idxOf hT hnd hprem.motives σ hD' hC₀
    obtain ⟨c, H₅, tr₁, hevO, hH₅, hXc⟩ := hO hρ (by decide : Grade.linearLinear.run ≠ .zero)
      some E₂ (fun x => ⟨x, rfl, rfl⟩) (ϖ * r.run) H₄ hH₄
    rw [Target.rename_id] at hevO
    obtain ⟨b, H₆, tr₂, hev, hH₆, hrun⟩ := hcore _ _ t H₅ c hXc C₃ _
      ((hidx j₃ T₃ hj₃).symm ▸ hC₃) f₁ hvt ϖ H₅ (List.prefix_refl _)
      (hHH₃.trans (hH₄.trans hH₅)) (fun x => (g₁ x).bind g₂) E₂ (fun y hy => by
        obtain ⟨z, hz, h₁⟩ := hE₁ y hy
        obtain ⟨w, hw, h₂⟩ := hE₂ z
        exact ⟨w, by rw [hz]; exact hw, h₂.trans h₁⟩)
    refine ⟨b, H₆, tr₁ ++ tr₂, ?_, hH₅.trans hH₆, ?_⟩
    · show Eval P ϖ H₄ E₂ (.recursor r.run ϱ (if r.run = .zero then _ else O)
        ((Ns.rename g₁).rename g₂)) b H₆ _
      rw [ite_eq_right_of_eq_false _ _ (eq_false hρ), TargetBranches.rename_rename]
      exact .recursor hevO hev
    · have hid : (b₁.varying decl.varying).rename (Lifting.ofMotives decl.names qs ls ps
          (decl.varyingTelescope hqp.inst (ls.getFin hl) (as.subst σ)) (as.subst σ) κ.level χ'
          (Cs.subst σ)).ren = b₁.varying decl.varying :=
        Args.rename_id_of (fun _ => rfl) _
      dsimp only
      rw [Term.recursorAt_motiveAt, hid, Term.motiveAt_subst_closed]
      exact hrun
  -- The family is closed under `(®_c)` on the support.
  have hclosed : ∀ D' A,
      decl.instanceRel sig ι hqp.inst (fun i => (ls.getFin hl i).closedValue) D' A A → ∀ x,
      DataType.runBlockStep sig hqp.inst decl.dataTypes
        (fun X => decl.runFieldsRelAt sig ι ⟨hqp, hl⟩ P (X.leaf sig ι)) X D' A x → X D' A x := by
    intro D' A hA ⟨H₀, w, c₀⟩ hp
    have hpl := hm X _ hX Family.lfp_respects (fun _ _ _ _ h => h.1) D' A hA _ hp
    refine ⟨Family.lfp_closed hm D' A hA _ hpl,
      fun ϖ' H' hH' hHH' {_} g' E'' hg' C' bs hC' e hwv => ?_⟩
    obtain ⟨T', hT', rfl, con, hcon, i, fs, cs, hw, hi, hc₀, hSX⟩ := hp
    have he₁ := (hE₀.isPer _).right e
    have hSXa := (hb X hX T' hT' con hcon A _ e H₀ fs cs).1 hSX
    have hSL := hv.runFieldsRelAt_mono hd ⟨hqp, hl⟩ hadm hs P hX Family.lfp_respects
      (fun _ _ _ _ h => h.1) hT' hcon he₁ hSXa
    have ha : EqSubst sig ι ((decl.params hqp.inst).substLevels (ls.getFin hl))
        (((as.subst σ).uniform decl.varying).withVarying bs).toSubst
        (((as.subst σ).uniform decl.varying).withVarying bs).toSubst := by
      obtain ⟨_, _, _, _, e₁, e₂, -, -, h⟩ := decl.instanceRel_inv ⟨hqp, hl⟩ hctx₀ he₁
      cases e₁
      cases e₂
      exact h
    obtain ⟨j₀, hij⟩ := hd.cases_of_constructorCase ⟨hdecl, hT', rfl⟩ hcon hi
    obtain ⟨i', j, hi', hj⟩ := TypeDeclaration.exists_cases hT' hcon
    obtain rfl : i = i' := List.getElem?_inj_of_nodup_map (hd.cases_nodup hdecl) hij hi' rfl
    rw [hidx j T' hj] at hC'
    have hfac := Constructor.ResultTypes.factors_recursiveResults hd hord
      (hrp.results i j T' con hi')
    obtain ⟨u₁, hu₁⟩ := hprem.branches i j T' con hi'
    have hlg := Branches.length_grades hu₁
    have hused : ∀ l (p : Parameter) (j' : Nat) (w' : RecursiveResult),
        (con.params hqp.inst)[l]? = some p →
        (Telescope.nestPositions ((con.fields hqp.inst).nest decl.names) 0)[j']? = some l →
        (con.recursiveResults sig ⟨κ.quality, r, ς⟩ decl.names qs ps χ' hqp.inst)[j']? =
          some w' → w'.factor ≠ .zero →
        Telescope.resultGrades ((con.fields hqp.inst).nest decl.names) (us.grades i) l ∉
          Mode.oneOne.erased → p.usage ∉ Mode.oneOne.erased := by
      intro l p j' w' hl' hj' hw' hfw he
      obtain ⟨πT, hπT, hfπ⟩ := hfac j' w' hw'
      have hlt : j' < (us.grades i).length := by
        rw [hlg, ← Telescope.length_nestPositions _ _ (Telescope.length_nest _ _) 0]
        exact (List.getElem?_eq_some_iff.1 hj').1
      obtain ⟨e₀, he₀⟩ : ∃ e₀, (us.grades i)[j']? = some e₀ := ⟨_, List.getElem?_eq_getElem hlt⟩
      obtain ⟨hre, hrz⟩ := Telescope.resultGrades_of_index hj' he₀ hπT
      have hgl := hrp.grades i j T' con l p hi' hl'
      rw [hrz] at hgl
      rw [hre] at he
      exact Grade.used_of_result r p.usage (gs i l) e₀ πT hr hgl he (hfπ ▸ hfw)
    obtain ⟨v, H₃, tr, hev, hH₃, hrun⟩ := RunsAs.recursor_ctor (ϱ := ϱ) hd hord ⟨hdecl, hT, rfl⟩
      hv hadm hprem hrp husr hs hσ hEV hE g' E'' hg' hj hcon hi'
      (InstanceArgs.uniform_withVarying _ _) he₁ hw hwv hHH' ϖ' (hH'.getElem? hc₀)
      (fun l p hlp => ⟨_, by rw [List.getElem?_map, hlp]; rfl,
        Multiplicity.le_refl' _⟩)
      (fun l p hlp => ⟨_, _, by rw [List.getElem?_map, hlp]; rfl,
        by rw [List.getElem?_map, hlp]; rfl,
        (by decide : ∀ a r q : Grade, (a * (r * q)).run ≤ a.run * (r.run * q.run)) _ _ _⟩)
      (fun l D' hl => by
        obtain ⟨hmem, hlt⟩ := Telescope.mem_positions_of_recursionAt hl
        refine ⟨_, _, by rw [List.getElem?_map, List.getElem?_eq_getElem hlt]; rfl,
          by rw [List.getElem?_map, List.getElem?_eq_getElem hlt]; rfl, fun hne => ?_⟩
        show (sig.recursionRequirement T.name qs ps ⟨κ.quality, r, ς⟩ χ').run ≤ _
        rw [hd.recursionRequirement_eq ⟨hdecl, hT, rfl⟩ hqp]
        have h1 : Mode.oneOne.grade * r = r := Grade.modality.semiring.one_mul r
        have hle := TypeDeclaration.recursionRequirement_run_le (sig := sig)
          (v := ⟨κ.quality, r, ς⟩) (m := .oneOne) (χ := χ') (qs := qs) (ps := ps) hi' hmem
          (List.getElem?_eq_getElem hlt) (by rw [h1]; rwa [(Grade.run_op _ _).2.1])
        rw [h1] at hle
        rwa [(Grade.run_op _ _).2.1] at hle)
      (fun h0 => absurd h0 hρ)
      fun ts hfs hts => by
        subst hfs
        refine ⟨(RunsAsArgs.of_runFieldsRelAt hd hdecl hv hT' hcon hqp hl hadm ha hs hts (gs i)
          (fun l p hl' hgl => (by decide : ∀ r p g x : Grade, r ∉ Mode.oneOne.erased →
            r * p ≤ g + x * r → g ∉ Mode.oneOne.erased → p ∉ Mode.oneOne.erased) r p.usage
            (gs i l) _ hr (hrp.grades i j T' con l p hi' hl') hgl) hSL).mono hd hH', ?_⟩
        have hP := hv.positions ⟨hqp, hl⟩ hadm hl rfl hT' hcon ha ts ts hts
        refine RunTelRel.recAt (hS X hX T' hT' con hcon ls hl _ he₁) _
          (Telescope.length_nest _ _) _ ts (fun l D hD => ?_)
          (fun l ms hms => ⟨fun h0 => ?_, fun p A t R b hl' hA htA hRn hb' he => ?_⟩)
          (fun l D p hD hl' he => ?_) cs hSXa hts
        · have hr' : (con.fields hqp.inst).nestAt decl.names l = .direct D := by
            simp only [Telescope.nestAt, hD, Option.getD_some]
          refine ⟨X.leaf sig ι D, by rw [hr']; rfl,
            fun A t b hAt hx htA e A' mr hres hL ϖ'' H'' hH'' {_} g₂ E₂ hg₂ => ?_⟩
          have hPA := hP.get hD hAt hAt
          cases hPA with
          | direct hPR =>
          obtain ⟨_, -, b₁, -, rfl, -, f₁, -⟩ := TypeDeclaration.positionRel_inv ⟨hqp, hl⟩ hctx₀ hPR
          rw [InstanceArgs.uniform_withVarying] at f₁
          obtain ⟨_, _, _, _, _, hA₁, rfl⟩ := hres.inv_direct
          obtain ⟨hΔ, -, -, -, -, has₁⟩ := Term.inst.inj hA₁
          obtain rfl := Scope.extend_inj decl.varying hΔ
          cases has₁
          obtain ⟨_, _, _, _, _, _, hb₁, hA₂, rfl⟩ := hL.inv_direct
          obtain ⟨hD', C₀, hC₀, rfl⟩ := Lifting.ofMotives_block_inv hb₁
          obtain ⟨hΔ', -, -, -, -, has₂⟩ := Term.inst.inj hA₂
          obtain rfl := Scope.extend_inj decl.varying hΔ'
          cases has₂
          obtain ⟨j₃, T₃, C₃, hj₃, rfl, hC₃, rfl⟩ :=
            Motives.get_subst_idxOf hT hnd hprem.motives σ hD' hC₀
          obtain ⟨b', H₂, tr', hev', hH₂, hrun'⟩ := hcore _ _ t _ b hx C₃ _
            ((hidx j₃ T₃ hj₃).symm ▸ hC₃) f₁ htA ϖ'' H'' (hH'.trans hH'') (hHH'.trans hH'') g₂ E₂
            hg₂
          refine ⟨b', H₂, tr', hev', hH₂, ?_⟩
          have hid : (b₁.varying decl.varying).rename (Lifting.ofMotives decl.names qs ls ps
              (decl.varyingTelescope hqp.inst (ls.getFin hl) (as.subst σ)) (as.subst σ) κ.level χ'
              (Cs.subst σ)).ren = b₁.varying decl.varying :=
            Args.rename_id_of (fun _ => rfl) _
          dsimp only
          rw [Term.recursorAt_motiveAt, hid, Term.motiveAt_subst_closed]
          exact hrun'
        · have hn : (con.fields hqp.inst).nestAt decl.names l = .inst ms := by
            simp only [Telescope.nestAt, hms, Option.getD_some]
          rw [hn] at h0
          exact nomatch Nest.map_eq_plain.1 h0
        · have hn : (con.fields hqp.inst).nestAt decl.names l = .inst ms := by
            simp only [Telescope.nestAt, hms, Option.getD_some]
          rw [hn] at hRn
          intro σ' π χ'' e A' mr hsh hres hL hrun hval ϖ'' H'' c π' hH'' hcell _ g₂ E₂ hg₂
          obtain ⟨j', hj'⟩ := List.mem_iff_getElem?.1
            (Telescope.mem_nestPositions.2 ⟨_, hms, rfl⟩ : 0 + l ∈ _)
          rw [Nat.zero_add] at hj'
          have hσ' := (Constructor.nestedShapes_shape (ls.getFin hl) _ ts hA hms σ').2
            ⟨π, χ'', hsh⟩
          have hw : (con.recursiveResults sig ⟨κ.quality, r, ς⟩ decl.names qs ps χ'
              hqp.inst)[j']? = some (.nested l σ') :=
            (Constructor.recursiveResults_eq_nested hj' σ').2 ⟨by
              unfold Telescope.recursionAt
              rw [Telescope.recursion_eq_map_nest, List.getElem?_map, hms]
              rfl, hσ'⟩
          have hpu : π.run ≠ .zero → p.usage ∉ Mode.oneOne.erased := fun hπ =>
            hused l p j' _ hl' hj' hw (by
              show σ'.factor ≠ .zero
              rw [Shape.factor_eq_run hsh]
              exact hπ) he
          have hτm : Nest.All (fun Y => ∀ B, (Y B).Monotone)
              ((Nest.inst ms).map (X.leaf sig ι)) :=
            Nest.map_rel₃ (r := fun (Y _ _ : RunNestLeaf) => ∀ B, (Y B).Monotone)
              (fun D' B _ _ hH₀ _ _ hx A' hA' =>
                RunRel.computed_mono (fun _ _ h => hXmono D' A' hH₀ h) (hx A' hA')) _
          have hmR : R.Monotone := levelRel_runNest_mono hd hRn hτm
          exact RunsAs.nested hd hord hr Signature.blockShapes_of_block hprop hRn
            (Nest.map_rel₃ (r := fun (Y _ _ : RunNestLeaf) => ∀ B, RunLeafCongr sig ι (Y B))
              (fun D' B _ _ _ _ h => ⟨fun hx A' hA' => (RunRel.computed_leafCongr _ _ _ _ _ h).1
                (hx A' hA'), fun hx A' hA' => (RunRel.computed_leafCongr _ _ _ _ _ h).2
                (hx A' hA')⟩) _)
            (Nest.map_rel₃ (r := fun (Y _ _ : RunNestLeaf) => RunLeafOfTypes sig ι Y)
              (fun D' B _ _ _ hx => by
                intro w₀ hw₀
                obtain ⟨_, _, hXv⟩ := hx B (Term.LevelEquiv.refl _)
                obtain ⟨_, _, _, _, _, _, hB, hU⟩ := hXinst _ _ _ hXv
                subst hB
                cases Computesι.det hd (Whnf.inst ..).computes hw₀
                exact ⟨_, hU.isTypeOfSort⟩) _)
            hτm
            (Nest.map_rel₃ (r := fun (Y _ _ : RunNestLeaf) => Term.LevelInvariant Y)
              (fun D' _ _ h => RunBlockFamily.leaf_levelEquiv X D' h) _)
            (Nest.rel_map (fun D' => hleaf _ (InstanceArgs.uniform_withVarying _ _) g₂ E₂ hg₂ D') _)
            (hP.get hms hA hA) htA hres hL hsh hrun hval
            (hHH'.trans hH'') (fun hπ => ⟨π', b, hcell, hmR (hH'.trans hH'') (hb' (hpu hπ))⟩) ϖ''
            H'' (List.prefix_refl _)
        · obtain ⟨j', hj'⟩ := List.mem_iff_getElem?.1
            (Telescope.mem_nestPositions.2 ⟨_, hD, rfl⟩ : 0 + l ∈ _)
          rw [Nat.zero_add] at hj'
          have hw : (con.recursiveResults sig ⟨κ.quality, r, ς⟩ decl.names qs ps χ'
              hqp.inst)[j']? = some (.field l) := by
            rw [Constructor.getElem?_recursiveResults, hj', Option.map_some]
            congr 1
            have hrec' : (con.fields hqp.inst).recursionAt decl.names l = some D := by
              unfold Telescope.recursionAt
              rw [Telescope.recursion_eq_map_nest, List.getElem?_map, hD]
              rfl
            rw [hrec']
            rfl
          exact hused l p j' _ hl' hj' hw (by decide : Multiplicity.one ≠ .zero) he
    have hrun' := hrun C' hC'
    rw [InstanceArgs.varying_withVarying] at hrun'
    exact ⟨v, H₃, tr, hev, hH₃, hrun'⟩
  have hU₀ := hv.runUnivRel_at hd hdecl ⟨hqp, hl⟩ hadm hs P hT hl (Level.ListEquiv.refl _) hA₀
  have hI : Computesι sig ι (.inst T.name qs ls ps (as.subst σ))
      (.inst T.name qs ls ps (as.subst σ)) := (Whnf.inst ..).computes
  obtain ⟨v, hv₀, hp₀ | ⟨R, hR, w, htw, hRw⟩⟩ := ht
  · cases Computesι.det hd hv₀ hI
    obtain ⟨_, _, hp₁⟩ := hp₀
    exact (RunUnivRel.not_prop hd hU₀ (levelRel_prop_iff.1 hp₁)).elim
  · cases Computesι.det hd hv₀ hI
    rw [HasRun.eq hd hR (.univ _ (levelRel_run_iff.2 hU₀))] at hRw
    have hXw := Family.lfp_least hX hclosed hRw
    have hwv := (ValidEqTerm₀.redStar_iff hd htw.1).1 htv
    have hCT : Cs.get (decl.names.idxOf T.name) = some ⟨decl.varyingParams.length, C⟩ :=
      (hidx h' T hh).symm ▸ hC
    have hA₁ : decl.instanceRel sig ι hqp.inst (fun i => (ls.getFin hl i).closedValue) T.name
        (.inst T.name qs ls ps (as.subst σ))
        (.inst T.name qs ls ps (((as.subst σ).uniform decl.varying).withVarying
          ((as.subst σ).varying decl.varying))) := by
      rw [hsplit]
      exact hA₀
    have hwv' : ValidTerm₀ sig ι w (.inst T.name qs ls ps (((as.subst σ).uniform
        decl.varying).withVarying ((as.subst σ).varying decl.varying))) := by
      rw [hsplit]
      exact hwv.trans hwv.symm
    have htv' : ValidTerm₀ sig ι t (.inst T.name qs ls ps (((as.subst σ).uniform
        decl.varying).withVarying ((as.subst σ).varying decl.varying))) := by
      rw [hsplit]
      exact htv
    obtain ⟨b, H₂, tr, hev, hH₂, hrun⟩ :=
      hXw.2 ϖ₀ H₁ (List.prefix_refl _) hH₁ g E' hgE C _ hCT hA₁ hwv'
    have hrun' := RunsAs.recursor_of_redStar hd hv hadm hprem hrp.recursor hσ hh hC
      ((hE₀.isPer _).right hA₁) htw.1 htv' hrun
    rw [hsplit] at hrun'
    exact ⟨b, H₂, tr, hev, hH₂, hrun'⟩

theorem RunsAs.recursor_skeleton (hd : sig.Distinct) (hord : sig.LiftsInOrder)
    (h : sig.HasDataType D decl T)
    (hv : ValidTypeDeclaration sig ι decl) (hadm : decl.constraint hqp.inst)
    (has : ValidInstanceArgsΓ sig ι ctx as
      ((decl.params hqp.inst).substLevels (ls.getFin hl)))
    {h' : Nat} {C : Term 0 ((Γ.extend decl.varyingParams.length).extend 1)}
    (hh : decl.dataTypes[h']? = some T) (hC : Cs.get h' = some ⟨decl.varyingParams.length, C⟩)
    (hprem : ValidRecursorPremises sig ι ctx decl qs ls ps ⟨hqp, hl⟩ as Cs us κ)
    (hrp : RunRecursorPremises sig ι ctx decl qs ls ps hqp hl as r ς χ' κ Cs us δ δs gs Rs πs)
    (husr : RunValidBranches sig ι P hΓ ctx decl qs ls ps hqp hl as r Cs us δs gs Rs)
    (hs : (decl.sort hqp.inst).quality = .type)
    (hr : r ∈ Mode.oneOne.erased) (h1 : ∀ T' ∈ decl.dataTypes, T'.constructors.length ≤ 1)
    {σ : Subst 0 [] Γ} {H : Heap} {E V : List Nat}
    (hσ : EqSubst sig ι ctx σ σ) (hEV : H.BindsAt δ E V) (hE : RunsAsSubst sig ι P H ctx δ σ V)
    {m : Nat} (g : TargetRen m Γ.length) (E' : List Nat)
    (hgE : ∀ x : Fin Γ.length, δ x ∉ Mode.oneOne.erased →
      ∃ y : Fin m, g x = some y ∧ E'[(y : Nat)]? = E[(x : Nat)]?) {H₁ : Heap}
    (hH₁ : H.Extends H₁) (ϖ₀ : Multiplicity) {t : Term 0 []}
    (htv : ValidTerm₀ sig ι t (.inst D qs ls ps (as.subst σ))) :
    ∃ a H₂ b H₃ tr,
      Eval P (ϖ₀ * r.run) H₁ E' (((sig.skeleton D qs ps).target : Target Γ.length).rename g) a H₂
        [] ∧
      EvalRec P ϖ₀ H₂ E' r.run .omega ((us.erase sig Mode.oneOne.erased hΓ r
        (sig.recursiveResults D qs ps ⟨κ.quality, r, ς⟩ χ')
        ((sig.caseFieldParams D qs ps).getD [])).rename g) a b H₃ tr ∧ H₁.Extends H₃ ∧
      RunsAs sig ι P H₃ (.recursor r ς χ' D qs ls ps (as.subst σ) t κ (Cs.subst σ) (us.subst σ)) b
        ((C.subst (Subst.lift (Subst.append σ ((as.subst σ).varying decl.varying).toSubst))).subst₀
          (Subst₀.single t)) := by
  obtain ⟨hdecl, hT, rfl⟩ := id h
  have hnd : decl.names.Nodup := hd.nodup hdecl
  have hidx : ∀ j T', decl.dataTypes[j]? = some T' → decl.names.idxOf T'.name = j :=
    fun _ _ hj => TypeDeclaration.idxOf_dataTypes hnd hj
  have hasσ := has.2 σ σ hσ
  have hctx₀ := hv.params hqp.inst hadm (fun i => (ls.getFin hl i).closedValue)
  have hE₀ := decl.instanceRel_indexData (sig := sig) (ι := ι) ⟨hqp, hl⟩ hctx₀
  have hm := hv.blockMono hd hdecl ⟨hqp, hl⟩ hadm
  obtain ⟨hS, -, hb⟩ := hv.fieldsRelAt_premises hd hdecl ⟨hqp, hl⟩ hadm
    (leaf := fun X : BlockFamily => X.leaf sig ι)
    (fun P => TermRel.computed sig ι fun v w => P (v, w))
    (fun X D _ _ h => BlockFamily.leaf_levelEquiv X D h)
    (fun X hX D B hB => funext fun t => funext fun u =>
      propext (BlockFamily.leaf_iff hE₀.keepsSupport hX hB t u))
  have hsplit := InstanceArgs.withVarying_split decl.varying (as.subst σ)
  have hA₀ : decl.instanceRel sig ι hqp.inst (fun i => (ls.getFin hl i).closedValue) T.name
      (.inst T.name qs ls ps (as.subst σ)) (.inst T.name qs ls ps (as.subst σ)) :=
    (hE₀.isPer _).left (decl.instanceRel_inst (sig := sig) (ι := ι) ⟨hqp, hl⟩ T.name hasσ)
  -- The meaning of the block at an instance of the support, and the terms that it relates.
  have hU : ∀ {T'}, T' ∈ decl.dataTypes → ∀ {B}, decl.instanceRel sig ι hqp.inst
      (fun i => (ls.getFin hl i).closedValue) T'.name B B →
      UnivRel sig ι (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
        (fun m _ => levelRel sig ι m) B (DataType.blockRel decl.dataTypes
          (decl.instanceRel sig ι hqp.inst fun i => (ls.getFin hl i).closedValue)
          (fun X => decl.fieldsRelAt sig ι ⟨hqp, hl⟩ (X.leaf sig ι)) T'.name B) :=
      fun {T'} hT' {B} hB => by
    obtain ⟨ls', as', hls', rfl⟩ := hE₀.support _ _ hB
    exact hv.univRel_at hd hdecl ⟨hqp, hl⟩ hadm hs hT' (hls'.length_eq.trans hl) hls'.symm hB
  have hval : ∀ D' B, decl.instanceRel sig ι hqp.inst (fun i => (ls.getFin hl i).closedValue)
      D' B B → ∀ t u, TermRel.computed sig ι (fun v w => Family.lfp
        (decl.instanceRel sig ι hqp.inst fun i => (ls.getFin hl i).closedValue)
        (DataType.blockStep decl.dataTypes
          fun X => decl.fieldsRelAt sig ι ⟨hqp, hl⟩ (BlockFamily.leaf sig ι X)) D' B (v, w)) t u →
      ValidEqTerm₀ sig ι t u B := fun D' B hB t u htu => by
    obtain ⟨v, w, hv', hw', hl'⟩ := htu
    obtain ⟨T', hT', rfl, -⟩ := DataType.blockRel_inv hE₀.isPer hm hb hB hl'
    have hR := hU hT' hB
    obtain ⟨ls', as', -, rfl⟩ := hE₀.support _ _ hB
    exact FieldRel.validEqTerm hd (FieldRel.univ rfl hR) (Whnf.inst ..).computes
      ⟨v, w, hv', hw', hl'⟩
  let Ns := us.erase sig Mode.oneOne.erased hΓ r
    (sig.recursiveResults T.name qs ps ⟨κ.quality, r, ς⟩ χ')
    ((sig.caseFieldParams T.name qs ps).getD [])
  -- The recursor at an instance of the support at the uniform arguments of the recursor, on the
  -- terms of the instance `A`, evaluates on the address of the term of the skeleton, which mentions
  -- no variable, so that it evaluates in any scope and environment.
  let Pk : Name → Term 0 [] → Term 0 [] → Prop := fun D' A v =>
    ∀ (C' : Term 0 ((Γ.extend decl.varyingParams.length).extend 1))
      (bs : Args 0 [] decl.varyingParams),
    Cs.get (decl.names.idxOf D') = some ⟨decl.varyingParams.length, C'⟩ →
    decl.instanceRel sig ι hqp.inst (fun i => (ls.getFin hl i).closedValue) D' A
      (.inst D' qs ls ps (((as.subst σ).uniform decl.varying).withVarying bs)) →
    ValidTerm₀ sig ι v (.inst D' qs ls ps (((as.subst σ).uniform decl.varying).withVarying bs)) →
    ∀ (Seen : List Name) (d : Nat), Seen.Nodup →
    (∀ X ∈ Seen, X ∈ decl.names) → (∀ X ∈ Seen, Relation.TransGen (decl.Below hqp.inst) D' X) →
    d + Seen.length = decl.names.length → ∀ {n₁ : Nat} ϖ' (E₁ : List Nat) H₂ a H₃ tr₀,
    H.Extends H₂ → Eval P ϖ' H₂ E₁ ((decl.skeleton hqp.inst d D').target : Target n₁) a H₃ tr₀ →
    ∀ ϖ'' H', H₃.Extends H' →
    ∀ {m' : Nat} (g' : TargetRen m' Γ.length) (E'' : List Nat),
    (∀ y : Fin Γ.length, δ y ∉ Mode.oneOne.erased →
      ∃ z : Fin m', g' y = some z ∧ E''[(z : Nat)]? = E[(y : Nat)]?) →
    ∃ b H₄ tr, EvalRec P ϖ'' H' E'' r.run .omega (Ns.rename g') a b H₄ tr ∧ H'.Extends H₄ ∧
      RunsAs sig ι P H₄ (.recursor r ς χ' D' qs ls ps
        (((as.subst σ).uniform decl.varying).withVarying bs) v κ (Cs.subst σ) (us.subst σ)) b
        ((C'.subst (Subst.lift (Subst.append σ bs.toSubst))).subst₀ (Subst₀.single v))
  let X : BlockFamily := fun D' A p =>
    Family.lfp (decl.instanceRel sig ι hqp.inst fun i => (ls.getFin hl i).closedValue)
      (DataType.blockStep decl.dataTypes
        fun X => decl.fieldsRelAt sig ι ⟨hqp, hl⟩ (X.leaf sig ι)) D' A p ∧
    Acc (decl.Below hqp.inst) D' ∧ Pk D' A p.1
  have hX : X.Respects (decl.instanceRel sig ι hqp.inst fun i => (ls.getFin hl i).closedValue) :=
    fun D' A A' hA x =>
      ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨(Family.lfp_respects D' A A' hA x).1 h₁, h₂,
          fun C' bs hC' e => h₃ C' bs hC' ((hE₀.isPer D').trans hA e)⟩,
        fun ⟨h₁, h₂, h₃⟩ => ⟨(Family.lfp_respects D' A A' hA x).2 h₁, h₂,
          fun C' bs hC' e => h₃ C' bs hC' ((hE₀.isPer D').trans ((hE₀.isPer D').symm hA) e)⟩⟩
  have hXtype : ∀ D' A v w, X D' A (v, w) → ∃ k, A.IsTypeOfSort sig .type k :=
      fun D' A v w hx => by
    have hA' := Family.lfp_support hE₀.isPer hx.1
    obtain ⟨T', hT', rfl, -⟩ := DataType.blockRel_inv hE₀.isPer hm hb hA' hx.1
    exact ⟨_, (hU hT' hA').isTypeOfSort⟩
  have hr0 : r.run = .zero := (Mode.erased_values.1 r).1 hr
  -- The leaves of the family give the recursive results at a position of an instance of the support
  -- at the uniform arguments of the recursor.
  have hleaf : ∀ (a : InstanceArgs 0 [] decl.scope),
      a.uniform decl.varying = (as.subst σ).uniform decl.varying →
      ∀ {m₁ : Nat} (g₁ : TargetRen m₁ Γ.length) (E₁ : List Nat),
      (∀ y : Fin Γ.length, δ y ∉ Mode.oneOne.erased →
        ∃ z : Fin m₁, g₁ y = some z ∧ E₁[(z : Nat)]? = E[(y : Nat)]?) → ∀ D',
      SkeletonResultLeaf sig ι P ⟨κ.quality, r, ς⟩
        (Lifting.ofMotives decl.names qs ls ps
          (decl.varyingTelescope hqp.inst (ls.getFin hl) (as.subst σ)) (as.subst σ) κ.level χ'
          (Cs.subst σ))
        (Term.recursorAt r ς χ' qs ls ps (as.subst σ) κ (Cs.subst σ) (us.subst σ))
        (sig.blockShapes decl.names qs ps χ') .omega (Ns.rename g₁) E₁ H
        (((decl.params hqp.inst).atLevels fun i => (ls.getFin hl i).closedValue).positionRel
          sig ι (fun D => (decl.blockInstance hqp.inst D (.identity decl.scope)).atLevels
            fun i => (ls.getFin hl i).closedValue) decl.varying a.toSubst a.toSubst)
        D' (X.leaf sig ι D') := by
    intro a ha m₁ g₁ E₁ hE₁ D' A hA t t' hx R e A' mr ms hres hL hsh _ _ m₂ g₂ E₂ hE₂ H₃ O hHH₃
      _ ϖ H₄ hH₄
    obtain ⟨_, -, b₁, -, rfl, -, f₁, -⟩ := TypeDeclaration.positionRel_inv ⟨hqp, hl⟩ hctx₀ hA
    rw [ha] at f₁
    obtain ⟨v, w, hcv, hcw, hXv⟩ := hx _ (Term.LevelEquiv.refl _)
    obtain ⟨_, _, _, _, _, hA₁, rfl⟩ := hres.inv_direct
    obtain ⟨hΔ, -, -, -, -, has₁⟩ := Term.inst.inj hA₁
    obtain rfl := Scope.extend_inj decl.varying hΔ
    cases has₁
    obtain ⟨_, _, _, _, _, _, hb', hA₂, rfl⟩ := hL.inv_direct
    obtain ⟨hD', C₀, hC₀, rfl⟩ := Lifting.ofMotives_block_inv hb'
    obtain ⟨hΔ', -, -, -, -, has₂⟩ := Term.inst.inj hA₂
    obtain rfl := Scope.extend_inj decl.varying hΔ'
    cases has₂
    simp only [Term.shape, Signature.blockShapes, hD', ↓reduceIte, Option.some.injEq] at hsh
    subst hsh
    obtain ⟨j₃, T₃, C₃, hj₃, rfl, hC₃, rfl⟩ :=
      Motives.get_subst_idxOf hT hnd hprem.motives σ hD' hC₀
    have htu := hval _ _ ((hE₀.isPer _).left f₁) t t' ⟨v, w, hcv, hcw, hXv.1⟩
    have hvt := (htu.trans htu.symm).conv
      (ValidEqType₀.of_instanceRel hd ⟨hdecl, (List.mem_of_getElem? hj₃), rfl⟩ hv ⟨hqp, hl⟩ hadm f₁)
    have hvv := (ValidEqTerm₀.redStar_iff hd hcv.1).1 hvt
    obtain ⟨a', H₅, hev, hH₅⟩ :=
      (decl.skeleton hqp.inst decl.names.length T₃.name).target_isData.eval
      (n := m₂) P (ϖ * .zero) H₄ E₂
    obtain ⟨b', H₆, tr, hevr, hH₆, hrun⟩ := hXv.2.2 C₃ _ ((hidx j₃ T₃ hj₃).symm ▸ hC₃) f₁
      (hvv.trans hvv.symm) [] _ List.nodup_nil (fun _ h => nomatch h) (fun _ h => nomatch h) rfl _
      E₂ H₄ a' H₅ [] (hHH₃.trans hH₄) hev ϖ H₅ (List.prefix_refl _) (fun x => (g₁ x).bind g₂) E₂
      (fun y hy => by
        obtain ⟨z, hz, h₁⟩ := hE₁ y hy
        obtain ⟨w, hw, h₂⟩ := hE₂ z
        exact ⟨w, by rw [hz]; exact hw, h₂.trans h₁⟩)
    refine ⟨b', H₆, [] ++ tr, ?_, hH₅.trans hH₆, ?_⟩
    · show Eval P ϖ H₄ E₂ (.recursor .zero .omega
        (if (Multiplicity.zero : Multiplicity) = .zero then (sig.skeleton _ qs ps).target
          else O) ((Ns.rename g₁).rename g₂)) b' H₆ _
      rw [ite_eq_left rfl, TargetBranches.rename_rename,
        hd.skeleton ⟨hdecl, List.mem_of_getElem? hj₃, rfl⟩ hqp]
      rw [hr0] at hevr
      exact .recursor hev hevr
    · have hid : (b₁.varying decl.varying).rename (Lifting.ofMotives decl.names qs ls ps
          (decl.varyingTelescope hqp.inst (ls.getFin hl) (as.subst σ)) (as.subst σ) κ.level χ'
          (Cs.subst σ)).ren = b₁.varying decl.varying :=
        Args.rename_id_of (fun _ => rfl) _
      dsimp only
      rw [Term.recursorAt_motiveAt, hid, Term.motiveAt_subst_closed]
      exact RunsAs.recursor_of_redStar hd hv hadm hprem hrp.recursor hσ hj₃ hC₃
        ((hE₀.isPer _).right f₁) hcv.1 hvt hrun
  -- The family is closed under `(eq_c)` on the support.
  have hclosed : ∀ D' A,
      decl.instanceRel sig ι hqp.inst (fun i => (ls.getFin hl i).closedValue) D' A A → ∀ x,
      DataType.blockStep decl.dataTypes
        (fun X => decl.fieldsRelAt sig ι ⟨hqp, hl⟩ (X.leaf sig ι)) X D' A x → X D' A x := by
    intro D' A hA ⟨w, w₂⟩ hp
    have hpl := hm X _ hX Family.lfp_respects (fun _ _ _ _ h => h.1) D' A hA _ hp
    obtain ⟨T', hT', rfl, con, hcon, fs, fs₂, hw, -, hSX⟩ := hp
    have hcons : T'.constructors = [con] :=
      List.eq_singleton_of_mem_of_length_le_one hcon (h1 T' hT')
    obtain ⟨ls', as', hls', rfl⟩ := hE₀.support _ _ hA
    have hTel := hS X hX T' hT' con hcon ls' (hls'.length_eq.trans hl) as' hA
    obtain ⟨ts, us', rfl, rfl⟩ := TelRel.exists_args hd hTel _ _ hSX
    have hacc : Acc (decl.Below hqp.inst) T'.name :=
      Acc.intro _ fun D'' ⟨T₀, hT₀, hn₀, c₀, hc₀, hmem⟩ => by
        cases List.eq_of_nodup_map (TypeDeclaration.dataTypes_nodup hnd) hT₀ hT' hn₀
        rw [hcons] at hc₀
        cases hc₀
        rw [Telescope.recursion_eq_map_nest] at hmem
        obtain ⟨B, _, _, hx⟩ := Terms.NestedRel.exists_of_mem _ _ ts us'
          (Telescope.length_nest _ _)
          (TelRel.nestedRel hd hTel ((con.fields hqp.inst).nest decl.names) (fun _ => rfl) _ _ hSX)
          hmem
        obtain ⟨_, _, _, _, hX₁⟩ := hx B (Term.LevelEquiv.refl _)
        exact hX₁.2.1
    refine ⟨Family.lfp_closed hm _ _ hA _ hpl, hacc, ?_⟩
    intro C' bs hC' e hwv Seen d hSeen hAn hAD hdA n₁ _ E₁ H₂ a H₃ _ hH₂ hev ϖ'' H' hH' _ g' E''
      hg'
    have he₁ := (hE₀.isPer _).right e
    have hSXa := (hb X hX T' hT' con hcon _ _ e ts.terms us'.terms).1 hSX
    have ha : EqSubst sig ι ((decl.params hqp.inst).substLevels (ls.getFin hl))
        (((as.subst σ).uniform decl.varying).withVarying bs).toSubst
        (((as.subst σ).uniform decl.varying).withVarying bs).toSubst := by
      obtain ⟨_, _, _, _, e₁, e₂, -, -, h⟩ := decl.instanceRel_inv ⟨hqp, hl⟩ hctx₀ he₁
      cases e₁
      cases e₂
      exact h
    have hlt := TypeDeclaration.length_ancestors_lt hacc (TypeDeclaration.name_mem_names hT') hSeen
      hAn hAD
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    obtain ⟨i, j, hi, hj⟩ := TypeDeclaration.exists_cases hT' hcon
    rw [hidx j T' hj] at hC'
    rw [TypeDeclaration.skeleton_succ hnd hqp.inst hT' rfl hcons
      (Entry.constructorCase_of_cases (hd.cases_nodup hdecl) hi)] at hev
    cases hev with
    | @ctor _ _ _ H₂₀ _ _ _ bs' _ hall =>
    have hH₂₀ : H₂₀.Extends H' := (List.prefix_append H₂₀ _).trans hH'
    have hHH' : H.Extends H' := hH₂.trans (hall.extends.trans hH₂₀)
    have hbl : bs'.length = (con.params hqp.inst).length := by
      rw [EvalAll.length_ofList _ hall, List.length_map, Telescope.length_recursion]
    have hπv : ∀ (l : Nat) (p : Parameter), (con.params hqp.inst)[l]? = some p →
        ∃ π₀, (Targets.ofList (((con.fields hqp.inst).recursion decl.names).map fun
            | some D' => ((.zero : Multiplicity),
                ((decl.skeleton hqp.inst d' D').target : Target n₁))
            | none => (.zero, .erased))).multiplicities[l]? = some π₀ ∧
          r.run * π₀ ≤ r.run * p.usage.run := fun l p hlp => by
      have hl : l < ((con.fields hqp.inst).recursion decl.names).length := by
        rw [Telescope.length_recursion]
        exact (List.getElem?_eq_some_iff.1 hlp).1
      refine ⟨.zero, ?_, (by decide : ∀ (r : Grade) (π π' : Multiplicity),
        r ∈ Mode.oneOne.erased → r.run * π ≤ r.run * π') r _ _ hr⟩
      rw [Targets.multiplicities_ofList, List.map_map, List.getElem?_map,
        List.getElem?_eq_getElem hl, Option.map_some]
      congr 1
      simp only [Function.comp_apply]
      split <;> rfl
    have hκv : ∀ (l : Nat) (p : Parameter), (con.params hqp.inst)[l]? = some p →
        ∃ π₀ ϱ₀, (Targets.ofList (((con.fields hqp.inst).recursion decl.names).map fun
            | some D' => ((.zero : Multiplicity),
                ((decl.skeleton hqp.inst d' D').target : Target n₁))
            | none => (.zero, .erased))).multiplicities[l]? = some π₀ ∧
          (Targets.ofList (((con.fields hqp.inst).recursion decl.names).map fun
            | some D' => ((.zero : Multiplicity),
                ((decl.skeleton hqp.inst d' D').target : Target n₁))
            | none => (.zero, .erased))).requirements[l]? = some ϱ₀ ∧
          (p.requirement * (r * p.usage)).run ≤ ϱ₀ * (r.run * π₀) := fun l p hlp => by
      obtain ⟨π₀, hπ₀, -⟩ := hπv l p hlp
      have hl : l < ((con.fields hqp.inst).recursion decl.names).length := by
        rw [Telescope.length_recursion]
        exact (List.getElem?_eq_some_iff.1 hlp).1
      refine ⟨π₀, .omega, hπ₀, ?_, (by decide : ∀ (r a q : Grade) (π : Multiplicity),
        r ∈ Mode.oneOne.erased → (a * (r * q)).run ≤ .omega * (r.run * π)) r _ _ _ hr⟩
      rw [Targets.requirements_ofList, List.getElem?_map,
        List.getElem?_eq_getElem (by simpa using hl)]
      rfl
    obtain ⟨b, H₄, tr, hevr, hH₄, hrun⟩ := RunsAs.recursor_ctor hd hord ⟨hdecl, hT, rfl⟩ hv hadm
      hprem hrp husr hs hσ hEV hE g' E'' hg' hj hcon hi (InstanceArgs.uniform_withVarying _ _) he₁
      hw hwv hHH' ϖ'' (hH'.getElem? List.getElem?_concat_length) hπv hκv
      (fun l _ hl => by
        obtain ⟨-, hlt⟩ := Telescope.mem_positions_of_recursionAt hl
        obtain ⟨π₀, ϱ₀, hπ₀, hϱ₀, -⟩ := hκv l _ (List.getElem?_eq_getElem hlt)
        exact ⟨π₀, ϱ₀, hπ₀, hϱ₀, fun hne => absurd ((by decide : ∀ (g : Grade) (π : Multiplicity),
          g ∈ Mode.oneOne.erased → g.run * π = .zero) r π₀ hr) hne⟩)
      (fun _ => rfl)
      fun ts' hfs hts => by
        obtain rfl := Args.terms_inj hfs
        refine ⟨RunsAsArgs.of_erased ts' bs' _ (fun l p hl' => (by decide : ∀ r p g x : Grade,
          r ∈ Mode.oneOne.erased → r * p ≤ g + x * r → g ∈ Mode.oneOne.erased) r p.usage
          (gs i l) _ hr (hrp.grades i j T' con l p hi hl')) hbl, ?_⟩
        have hP := hv.positions ⟨hqp, hl⟩ hadm hl rfl hT' hcon ha ts' ts' hts
        have hN := TelRel.nestedRel hd (hS X hX T' hT' con hcon ls hl _ he₁)
          ((con.fields hqp.inst).nest decl.names) (fun _ => rfl) _ _ hSXa
        rw [Telescope.recursion_eq_map_nest] at hall
        refine EvalAll.recAt _ _ ts' us' (fun l D'' hD'' B t u hB hx ϖa Ha b' Hb Rb hHa hevb hHb =>
            ?_) (fun l ms B t u F b hms hB hF htu => ?_) (Telescope.length_nest _ _) _
          (List.prefix_refl _) hall hN
        · intro e A' mr hres hL ϖb H'' hH'' _ g₂ E₂ hg₂
          obtain ⟨v₁, w₁, hcv, hcw, hX₁⟩ := hx B (Term.LevelEquiv.refl _)
          have hPA := hP.get hD'' hB hB
          cases hPA with
          | direct hPR =>
          obtain ⟨_, -, b₁, -, rfl, -, f₁, -⟩ := TypeDeclaration.positionRel_inv ⟨hqp, hl⟩ hctx₀ hPR
          rw [InstanceArgs.uniform_withVarying] at f₁
          obtain ⟨_, _, _, _, _, hA₁, rfl⟩ := hres.inv_direct
          obtain ⟨hΔ, -, -, -, -, has₁⟩ := Term.inst.inj hA₁
          obtain rfl := Scope.extend_inj decl.varying hΔ
          cases has₁
          obtain ⟨_, _, _, _, _, _, hb₁, hA₂, rfl⟩ := hL.inv_direct
          obtain ⟨hD', C₀, hC₀, rfl⟩ := Lifting.ofMotives_block_inv hb₁
          obtain ⟨hΔ', -, -, -, -, has₂⟩ := Term.inst.inj hA₂
          obtain rfl := Scope.extend_inj decl.varying hΔ'
          cases has₂
          obtain ⟨j₃, T₃, C₃, hj₃, rfl, hC₃, rfl⟩ :=
            Motives.get_subst_idxOf hT hnd hprem.motives σ hD' hC₀
          have hb₀ : decl.Below hqp.inst T₃.name T'.name :=
            ⟨T', hT', rfl, con, hcons, by
              rw [Telescope.recursion_eq_map_nest]
              exact List.mem_map.2 ⟨_, List.mem_of_getElem? hD'', rfl⟩⟩
          have htu := hval _ _ ((hE₀.isPer _).left f₁) t u ⟨v₁, w₁, hcv, hcw, hX₁.1⟩
          have hvt := (htu.trans htu.symm).conv (ValidEqType₀.of_instanceRel hd
            ⟨hdecl, List.mem_of_getElem? hj₃, rfl⟩ hv ⟨hqp, hl⟩ hadm f₁)
          have hvv := (ValidEqTerm₀.redStar_iff hd hcv.1).1 hvt
          obtain ⟨b'', H₅, tr', hev', hH₅, hrun'⟩ := hX₁.2.2 C₃ _ ((hidx j₃ T₃ hj₃).symm ▸ hC₃)
            f₁ (hvv.trans hvv.symm) (T'.name :: Seen) d'
            (List.nodup_cons.2 ⟨fun hm => hacc.not_transGen_self (hAD _ hm), hSeen⟩)
            (fun X hX => by
              rcases List.mem_cons.1 hX with rfl | hX
              · exact TypeDeclaration.name_mem_names hT'
              · exact hAn X hX)
            (fun X hX => by
              rcases List.mem_cons.1 hX with rfl | hX
              · exact .single hb₀
              · exact .trans (.single hb₀) (hAD X hX))
            (by simp only [List.length_cons]; omega) ϖa _ Ha b' Hb Rb (hH₂.trans hHa) hevb
            ϖb H'' (hHb.trans (hH₂₀.trans hH'')) g₂ E₂ hg₂
          refine ⟨b'', H₅, tr', hev', hH₅, ?_⟩
          have hid : (b₁.varying decl.varying).rename (Lifting.ofMotives decl.names qs ls ps
              (decl.varyingTelescope hqp.inst (ls.getFin hl) (as.subst σ)) (as.subst σ) κ.level χ'
              (Cs.subst σ)).ren = b₁.varying decl.varying :=
            Args.rename_id_of (fun _ => rfl) _
          dsimp only
          rw [Term.recursorAt_motiveAt, hid, Term.motiveAt_subst_closed]
          exact RunsAs.recursor_of_redStar hd hv hadm hprem hrp.recursor hσ hj₃ hC₃
            ((hE₀.isPer _).right f₁) hcv.1 hvt hrun'
        · intro σ' π χ'' e A' mr hsh hres hL hrun hval' ϖb H'' c π' hH'' _ _ g₂ E₂ hg₂
          rw [hr0]
          exact RunsAs.nestedSkeleton hd hord Signature.blockShapes_of_block hF
            (Nest.map_rel₃ (r := fun (x _ _ : NestLeaf) => LeafCongr sig ι x)
              (fun D'' => LeafCongr.blockFamily hd hXtype D'') _)
            (Nest.rel_map (fun D'' => hleaf _ (InstanceArgs.uniform_withVarying _ _) g₂ E₂ hg₂ D'')
              _)
            (hP.get hms hB hB) htu hres hL hsh hrun hval' c H'' (hHH'.trans hH'') ϖb H''
            (List.prefix_refl _)
    have hrun' := hrun C' hC'
    rw [InstanceArgs.varying_withVarying] at hrun'
    exact ⟨b, H₄, tr, hevr, hH₄, hrun'⟩
  have hU₀ := levelRel_univ_iff.2 (hU hT hA₀)
  have hI : Computesι sig ι (.inst T.name qs ls ps (as.subst σ))
      (.inst T.name qs ls ps (as.subst σ)) := (Whnf.inst ..).computes
  obtain ⟨v', w₁, _, R', hv', hw₁, _, hR', hrel⟩ :=
    htv.2.1 (Computesι.not_computesToProp hd hI hU₀)
  cases Computesι.det hd hI hv'
  have hXw := Family.lfp_least hX hclosed ((HasEq.unique hd hR' (.univ _ hU₀) _ _).1 hrel)
  have hww := (ValidEqTerm₀.redStar_iff hd hw₁.1).1 htv
  have hCT : Cs.get (decl.names.idxOf T.name) = some ⟨decl.varyingParams.length, C⟩ :=
    (hidx h' T hh).symm ▸ hC
  have hA₁ : decl.instanceRel sig ι hqp.inst (fun i => (ls.getFin hl i).closedValue) T.name
      (.inst T.name qs ls ps (as.subst σ))
      (.inst T.name qs ls ps (((as.subst σ).uniform decl.varying).withVarying
        ((as.subst σ).varying decl.varying))) := by
    rw [hsplit]
    exact hA₀
  have hwv' : ValidTerm₀ sig ι w₁ (.inst T.name qs ls ps (((as.subst σ).uniform
      decl.varying).withVarying ((as.subst σ).varying decl.varying))) := by
    rw [hsplit]
    exact hww.trans hww.symm
  have htv' : ValidTerm₀ sig ι t (.inst T.name qs ls ps (((as.subst σ).uniform
      decl.varying).withVarying ((as.subst σ).varying decl.varying))) := by
    rw [hsplit]
    exact htv
  obtain ⟨a, H₂, hev, hH₂⟩ := (decl.skeleton hqp.inst decl.names.length T.name).target_isData.eval
    (n := m) P (ϖ₀ * r.run) H₁ E'
  obtain ⟨b, H₃, tr, hevr, hH₃, hrun⟩ := hXw.2.2 C _ hCT hA₁ hwv' [] _ List.nodup_nil
    (fun _ h => nomatch h) (fun _ h => nomatch h) rfl _ E' H₁ a H₂ [] hH₁ hev ϖ₀ H₂
    (List.prefix_refl _) g E' hgE
  have hrun' := RunsAs.recursor_of_redStar hd hv hadm hprem hrp.recursor hσ hh hC
    ((hE₀.isPer _).right hA₁) hw₁.1 htv' hrun
  rw [hsplit] at hrun'
  refine ⟨a, H₂, b, H₃, tr, ?_, hevr, hH₂.trans hH₃, hrun'⟩
  rw [Skeleton.target_rename, hd.skeleton ⟨hdecl, hT, rfl⟩ hqp]
  exact hev

/-- The rule `(rec)` at run time.

ADE: [`fundamental′`][ADE], in `Graded/Erasure/LogicalRelation/Fundamental.agda`. -/
theorem RunValidRen.recursor (hd : sig.Distinct) (hord : sig.LiftsInOrder)
    (h : sig.HasDataType D decl T)
    (hv : ValidTypeDeclaration sig ι decl) (hadm : decl.constraint hqp.inst)
    (has : ValidInstanceArgsΓ sig ι ctx as
      ((decl.params hqp.inst).substLevels (ls.getFin hl)))
    {γ : GradeVector Γ.length} {t : Term 0 Γ} {h' : Nat}
    {C : Term 0 ((Γ.extend decl.varyingParams.length).extend 1)}
    (hh : decl.dataTypes[h']? = some T) (hC : Cs.get h' = some ⟨decl.varyingParams.length, C⟩)
    (hprem : ValidRecursorPremises sig ι ctx decl qs ls ps ⟨hqp, hl⟩ as Cs us κ)
    (hrp : RunRecursorPremises sig ι ctx decl qs ls ps hqp hl as r ς χ' κ Cs us δ δs gs Rs πs)
    (ht : ValidTermΓ sig ι ctx t (.inst D qs ls ps as))
    (htr : r ∉ Mode.oneOne.erased → RunValidRen sig ι P hΓ ctx γ t (.inst D qs ls ps as))
    (husr : RunValidBranches sig ι P hΓ ctx decl qs ls ps hqp hl as r Cs us δs gs Rs)
    (hr : (∃ T' ∈ decl.dataTypes, 2 ≤ T'.constructors.length) → r.mode = .oneOne)
    (hempty : (decl.sort hqp.inst).quality = .prop → decl.cases = [])
    (hprop : sig.ErasesPropDestructors) :
    RunValidRen sig ι P hΓ ctx ((r ·ᶜ γ) +ᶜ δ) (.recursor r ς χ' D qs ls ps as t κ Cs us)
      (C.motiveAt (as.varying decl.varying) t) := by
  intro w σ H E V hσ hEV hE _ g E' hgE
  obtain ⟨hdecl, hT, rfl⟩ := id h
  have hS := Mode.erasesUncounted .oneOne
  have hcδ : ∀ x, δ x ∉ Mode.oneOne.erased → ((r ·ᶜ γ) +ᶜ δ) x ∉ Mode.oneOne.erased :=
    fun x h h' => h (hS.add _ _ (by rw [Grade.modality.semiring.add_comm]; exact h'))
  have hEδ : RunsAsSubst sig ι P H ctx δ σ V := RunsAsSubst.of_counted ctx hcδ hE
  have hEVδ := hEV.of_counted hcδ
  have hgδ : ∀ x : Fin Γ.length, δ x ∉ Mode.oneOne.erased →
      ∃ y, g x = some y ∧ E'[(y : Nat)]? = E[(x : Nat)]? := fun x hx => hgE x (hcδ x hx)
  have htσ : ValidTerm₀ sig ι (t.subst σ) (.inst T.name qs ls ps (as.subst σ)) := ht.2 σ σ hσ
  rw [Term.motiveAt_varying_subst]
  cases hs : (decl.sort hqp.inst).quality with
  | prop =>
    have hE₀ := decl.instanceRel_indexData (sig := sig) (ι := ι) ⟨hqp, hl⟩
      (hv.params hqp.inst hadm _)
    have hA₀ := (hE₀.isPer _).left
      (decl.instanceRel_inst (sig := sig) (ι := ι) ⟨hqp, hl⟩ T.name (has.2 σ σ hσ))
    have hP' := levelRel_prop_iff.2
      (hv.propRel_at hd hdecl ⟨hqp, hl⟩ hadm hs hT hl (Level.ListEquiv.refl _) hA₀)
    have hI : Computesι sig ι (.inst T.name qs ls ps (as.subst σ))
        (.inst T.name qs ls ps (as.subst σ)) := (Whnf.inst ..).computes
    obtain ⟨v', R', hv', hR', hrel⟩ := htσ.2.2 ⟨_, hI, _, _, hP'⟩
    cases Computesι.det hd hI hv'
    have htrue := (HasEq.unique hd hR' (.prop _ _ hP' fun _ _ => .rfl) _ _).1 hrel
    exact (Family.lfp_least (X := fun _ _ _ => False) (fun _ _ _ _ _ => Iff.rfl)
      (fun _ _ _ _ ⟨T₀, hT₀, _, con₀, hcon₀, _⟩ => by
        obtain ⟨i, j, hi, -⟩ := TypeDeclaration.exists_cases hT₀ hcon₀
        rw [hempty hs] at hi
        cases hi) htrue).elim
  | type =>
    by_cases hrS : r ∈ Mode.oneOne.erased
    · have at_most_one_constructor : ∀ T' ∈ decl.dataTypes, T'.constructors.length ≤ 1 :=
        fun T' hT' => by
          refine Nat.le_of_not_lt fun h2 => ?_
          exact (by decide : ∀ r : Grade, r ∈ Mode.oneOne.erased → r.mode ≠ .oneOne) r hrS
            (hr ⟨T', hT', h2⟩)
      obtain ⟨a, H₂, b, H₃, tr, hev, hevr, hH₃, hrun⟩ := RunsAs.recursor_skeleton hd hord h hv hadm
        has hh hC hprem hrp husr hs hrS at_most_one_constructor hσ hEVδ hEδ g E' hgδ
        (List.prefix_refl H) w htσ
      refine ⟨b, H₃, [] ++ tr, ?_, hH₃, hrun⟩
      show Eval P w H E' ((Target.recursor _ (if r ∈ Mode.oneOne.erased then _ else _)
        (if r ∈ Mode.oneOne.erased then _ else _) _).rename g) b H₃ _
      rw [ite_eq_left hrS, ite_eq_left hrS]
      exact .recursor hev hevr
    · have hcγ : ∀ x, γ x ∉ Mode.oneOne.erased → ((r ·ᶜ γ) +ᶜ δ) x ∉ Mode.oneOne.erased :=
        fun x h h' => h (hS.mul _ _ hrS (hS.add _ _ h'))
      obtain ⟨a, H₁, tr₁, hev, hH₁, hta⟩ := htr hrS (w * r.run) σ H E V hσ (hEV.of_counted hcγ)
        (RunsAsSubst.of_counted ctx hcγ hE) g E' fun x hx => hgE x (hcγ x hx)
      obtain ⟨b, H₂, tr₂, hevr, hH₂, hrun⟩ := RunsAs.recursor hd hord h hv hadm has hh hC hprem
        hrp husr hprop hs hrS hσ hEVδ hEδ g E' hgδ hH₁ w htσ hta
      refine ⟨b, H₂, tr₁ ++ tr₂, ?_, hH₁.trans hH₂, hrun⟩
      show Eval P w H E' ((Target.recursor _ (if r ∈ Mode.oneOne.erased then _ else _)
        (if r ∈ Mode.oneOne.erased then _ else _) _).rename g) b H₂ _
      rw [ite_eq_right hrS, ite_eq_right hrS]
      exact .recursor hev hevr

end

end Sic.Core
