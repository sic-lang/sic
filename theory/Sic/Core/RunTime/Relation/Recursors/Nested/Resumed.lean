module

public import Sic.Core.RunTime.Relation.Corecursors.NestedMaps.Evaluation
public import Sic.Core.RunTime.Relation.Recursors.Nested.Lifted
public import Sic.Core.Shape.Results.Block
public import Sic.Core.Soundness.Recursors.Nested.Resumed
import Sic.Core.Results.Agreement
import Sic.Core.RunTime.Relation.Computation
import Sic.Core.RunTime.Relation.DeclaredTypes
import Sic.Core.RunTime.Relation.Observations
import Sic.Core.RunTime.Relation.Recursors.Nested.Branches
import Sic.Core.Shape.Results.Lifting
import Sic.Core.Soundness.Closed
import Sic.Core.Soundness.Corecursors.CodataMaps
import Sic.Core.Soundness.Recursors.Nested.Observed
import Sic.Core.Soundness.Substitution
import Sic.Core.Substitution.Nesting
import Sic.Core.Syntax.Signature

/-!
# Recursive Results at Run Time That a Resumption Changes

This module states how run time builds the recursive result of a term whose type has positions that
a lifting around it resumes, and proves it at an instance of a plain codata type from the same
statement at each of its destructors.
The body of the shape of the type evaluates to the closure of a lifting below the top, whose
resumption wraps it with the closure of the lifting at the top, and the value wrapped is related to
each term that the resumption of the recursive result gives.
The wrapped value is observed by observing the closure, then by resuming the result, so that the
results at the destructors carry the resumptions of the positions of the instance as well as those
of the instance around them.

ADE have no declared types, no liftings and no resumptions.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

/-- The recursive result `e` of the closed term `t` of the type `A`, whose nesting is `λ`, at run
time, below a lifting that keeps the positions that `f` names: the body of the shape of `A`, on a
path that runs to an address that `Q` relates to `t`, gives a value, which the resumption of the
shape by the branches `P̄` of the closure of this lifting changes into one related to each term
`w` that the resumption `a` of `e` gives, by each relation of run time of `A` lifted by `τ₁` whose
leaves at the positions are `Y`, when the equality whose leaves are `Rs` relates `w` to itself.
The lifting `ρ₁` is that of the recursive results, and `τ₁` that of their types, which hold the
position of the lifting resumed where `ρ₁` holds its motive.
The binder `ν` stands for `λ`. -/
def NestedResumesAt (sig : Signature) (ι : Interpretation) (P : Program) (v : Lifting.Variables)
    (ρ₁ τ₁ : Lifting 0 [] []) (φ : BlockResults 0 []) (block : Name → Option Shape.Motive)
    (ρ ϱ : Multiplicity) {m₀ : Nat} (Ns₀ : TargetBranches m₀) (E₀ : List Nat) (Hb : Heap)
    {β : Type} (f : Name → Option β) (a : ResumeAction β) (Rs : β → NestLeaf) (Y : β → RunNestLeaf)
    {m₁ : Nat} (E₁ : List Nat) (Ps : TargetCorecBranches m₁) (ν : Nest Name) (A t : Term 0 [])
    (Q : RunRel) : Prop :=
  A.Fits ν → ∀ (e A' : Term 0 []) (mr : Lifting.Result 0) (ms : Shape.Motive),
    Term.NestedResult sig v ρ₁ φ ν A t e → Term.Lifts sig v τ₁ ν t A A' mr →
    A.shape v (Signature.shapes v .oneOne Grade.run sig) block Nesting.plain ν = some ms →
    ∀ {m : Nat} (g : TargetRen m m₀) (E : List Nat),
      (∀ x : Fin m₀, ∃ y : Fin m, g x = some y ∧ E[(y : Nat)]? = E₀[(x : Nat)]?) →
      ∀ (H : Heap) (O : Target m), Hb.Extends H →
      (ρ ≠ .zero → ms.factor.run ≠ .zero → O.RunsTo P Q t E H) → ∀ ϖ H₁, H.Extends H₁ →
        ∃ w H₂ tr, Eval P ϖ H₁ E (ms.next.body ρ ϱ O (Ns₀.rename g)) w H₂ tr ∧ H₁.Extends H₂ ∧
          ∃ c H₃, EvalResume H₂ m₁ E₁ Ps ms.next.resumption resumedOwnership w c H₃ ∧
            H₂.Extends H₃ ∧ ∀ ⦃k : Prop⦄ ⦃q : β → Nest Name⦄ (w₁ : Term 0 []),
              Res sig ι k true q a (ν.lifted f) A' e w₁ →
              NestEq sig ι ((ν.lifted f).map Rs) A' w₁ w₁ → ∀ n R',
                RunNestRel sig ι P n (fun m _ => levelRel sig ι m) ((ν.lifted f).map Y) A' R' →
                  ∀ H₄, H₃.Extends H₄ → R' H₄ w₁ c

variable {sig : Signature} {ι : Interpretation} {P : Program} {v : Lifting.Variables}
  {ρ ϱ : Multiplicity} {m₀ : Nat} {Ns₀ : TargetBranches m₀} {E₀ : List Nat} {Hb : Heap}

/-- The recursive result of a term of an instance of a plain codata type whose nesting has positions
that `f` keeps is resumed at run time when the result of each of its observations is: one whose
nesting has such a position is resumed, for each resumption of the instances of the lifting of the
type, and one without such a position is built as at the top, the hypothesis `horacle`.
The hypothesis `hstat` gives the equality of the results without such a position, since the
relation of run time of a codata type asks the equality of the observations. -/
theorem NestedResumesAt.inst (hd : sig.Distinct) (hord : sig.LiftsInOrder)
    (hr : ρ ≠ .zero → v.recursion ∉ Mode.oneOne.erased) (hvq : v.quality = .type)
    {ρ₁ τ₁ : Lifting 0 [] []} {φ : BlockResults 0 []} {block : Name → Option Shape.Motive}
    (hb : τ₁.BlockShapes block) {n : Nat} {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hI : decl.AsMany qs ls ps) (hpl : (T.body hI.inst).Plain decl.names)
    {as : InstanceArgs 0 [] decl.uniformScope} (hadm : decl.constraint hI.inst)
    {ns : List (Nest Name)} {bs : Args 0 [] decl.varyingParams} {t : Term 0 []} {Q : RunRel}
    {β : Type} {f : Name → Option β} (hτ : Lifting.TypesOf f ρ₁ ρ₁ τ₁ τ₁)
    (hop : Shape.OpenAt f block (.inst ns)) {a : ResumeAction β} (ha : a.Closed sig ι)
    {Rs : β → NestLeaf} {Y : β → RunNestLeaf} {m₁ : Nat} {E₁ : List Nat}
    {Ps₁ : TargetCorecBranches m₁}
    (hf : (Nest.inst ns).lifted f ≠ .plain)
    (hstat : ∀ (d : Name) (p q ς : Grade) (ps₁ : List Parameter) (Ξ : Scope)
      (Θ : Telescope decl.levels Ξ ps₁) (B : Term decl.levels (Ξ.extend ps₁.length))
      (ψ : ResultOwnership Grade ps₁.length) (hpos : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ),
      ∃ SΘ, TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain)
          ((Θ.substLevels hI.levelSubst).subst
            (hpos.obsSubstOf D qs ls ps (as.withVarying bs) t)) SΘ ∧
        ∀ ts us : Args 0 [] ps₁, SΘ ts.terms us.terms → ∀ νB, νB = B.nest (fun _ => none)
            (Nesting.liftN ps₁.length (hpos.nesting (Nesting.ofArgs ns))) →
          νB.lifted f = .plain → ResultSoundAt sig ι v ρ₁ ρ₁ φ φ νB
            ((B.substLevels hI.levelSubst).subst
              (Subst.append (hpos.obsSubstOf D qs ls ps (as.withVarying bs) t) ts.toSubst))
            ((B.substLevels hI.levelSubst).subst
              (Subst.append (hpos.obsSubstOf D qs ls ps (as.withVarying bs) t) us.toSubst))
            ((t.observation D qs ls ps (as.withVarying bs) d ps₁).subst ts.toSubst)
            ((t.observation D qs ls ps (as.withVarying bs) d ps₁).subst us.toSubst))
    (horacle : ∀ Z : ResumeAction Name, Z.Closed sig ι → ∀ (Xs : Name → NestLeaf)
      (X : Name → RunNestLeaf) (d : Name) (p q ς : Grade) (ps₁ : List Parameter) (Ξ : Scope)
      (Θ : Telescope decl.levels Ξ ps₁) (B : Term decl.levels (Ξ.extend ps₁.length))
      (ψ : ResultOwnership Grade ps₁.length) (hpos : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ),
      p ∉ Mode.oneOne.erased → ∃ i, sig.destructorCase D d = some i ∧
        ObservedAt sig ι P ρ n i ψ ς ((Θ.substLevels hI.levelSubst).subst
            (hpos.obsSubstOf D qs ls ps (as.withVarying bs) t))
          (t.observation D qs ls ps (as.withVarying bs) d ps₁) t Q fun ts Rb =>
          ∀ νB, νB = B.nest (fun _ => none)
              (Nesting.liftN ps₁.length (hpos.nesting (Nesting.ofArgs ns))) →
            (νB.lifted f = .plain → NestedRunsAt sig ι P v ρ₁ φ block ρ ϱ Ns₀ E₀ Hb νB
              ((B.substLevels hI.levelSubst).subst
                (Subst.append (hpos.obsSubstOf D qs ls ps (as.withVarying bs) t) ts.toSubst))
              ((t.observation D qs ls ps (as.withVarying bs) d ps₁).subst ts.toSubst) Rb) ∧
            (νB.lifted f ≠ .plain → NestedResumesAt sig ι P v ρ₁ τ₁ φ block ρ ϱ Ns₀ E₀ Hb
              (fun D => (f D).map .inl) (Sum.elim a Z) (Sum.elim Rs Xs) (Sum.elim Y X) E₁ Ps₁ νB
              ((B.substLevels hI.levelSubst).subst
                (Subst.append (hpos.obsSubstOf D qs ls ps (as.withVarying bs) t) ts.toSubst))
              ((t.observation D qs ls ps (as.withVarying bs) d ps₁).subst ts.toSubst) Rb)) :
    NestedResumesAt sig ι P v ρ₁ τ₁ φ block ρ ϱ Ns₀ E₀ Hb f a Rs Y E₁ Ps₁ (.inst ns)
      (.inst D qs ls ps (as.withVarying bs)) t Q := by
  intro hfit e A' mA msO h₁ hL hsh m g E hE H O hHb hO ϖ H₁ hH₁
  have hρ₁ : ∀ {a} (x : Var [] a), ρ₁.motive x = none := fun x => nomatch x
  have hτ₁ : ∀ {a} (x : Var [] a), τ₁.motive x = none := fun x => nomatch x
  have hid₁ : ∀ {a} (x : Var [] a), τ₁.ren x = x := fun x => nomatch x
  have hDn : D ∈ decl.names := h.2.2 ▸ TypeDeclaration.codata_name_mem_names h.2.1
  obtain ⟨_, S, rs₁, _, ar₁, nms, body, gs₁, rfl, hasR₁, hvn₁, hLm, hgs₁, hgt₁, -, hnN, -⟩ :=
    h₁.inst_inv hd h
  obtain ⟨_, ms₁, _, as', -, has₁, -⟩ := hL.inst_inv hd (fun _ h => h) h.1 hDn hI
  obtain rfl := InstanceArgs.Lifts.positions_eq hρ₁ hτ₁ hasR₁ has₁
  obtain rfl := hasR₁.scope_lifted hρ₁ hI
  obtain ⟨rfl, rfl⟩ := hL.inst_lifted hd h hτ₁ hI has₁
  have hmsU := has₁
  have hasR₀ := hasR₁
  rw [InstanceArgs.uniform_withVarying] at has₁ hasR₁
  simp only [InstanceArgs.varying_withVarying]
  have hh : as.SameHeads Level.ListEquiv (ns.drop decl.varying) as := by
    obtain ⟨_, _, _, _, _, _, heq, hfas⟩ := hfit
    cases heq
    have := (InstanceArgs.Fits.sameHeads (R := Level.ListEquiv) .refl _ _ hfas).uniform
      decl.varying
    rwa [InstanceArgs.uniform_withVarying] at this
  have hmr₁ := has₁.results_listEquiv hd hasR₁ hτ₁ hρ₁ hτ.left hh
  have hgr₁ : v.grades ps ms₁ = v.grades ps rs₁ := by
    rw [Lifting.Variables.grades, Lifting.Variables.grades, hmr₁.grades]
  have hqpL := hI.toAsMany.lifting v has₁.length_eq
  have hqpR₁ := hI.toAsMany.lifting v hasR₁.length_eq
  have hIR₁ := hI.lifted D nms body v hasR₁.length_eq
  have hIL := hI.lifted D nms body v has₁.length_eq
  let declL := decl.lifting D S nms body
  let TL : CodataType declL.sorts declL.grades declL.levels declL.scope := decl.liftingType D S body
  have hTL : sig.HasCodataType (Lifting.name D S) declL TL := Signature.hasCodataType_lifting hLm
  have hTLmem : TL ∈ declL.codataTypes := hTL.2.1
  have hLf := hord.lifts h.1 hDn hLm
  let I' : Instance (decl.sorts + 1) (decl.liftingGrades S) := hqpL.inst
  have hplainLD := hord.plain h.1 hDn hLm T h.2.1 h.2.2 hI.inst hadm
  have hsq : hIL.sort.quality = .type :=
    (hI.lifted_sort_quality D nms body v has₁.length_eq).trans hvq
  let L' := (ls ++ ms₁.map (·.level)).getFin (hI.length_lifted has₁.length_eq)
  let μs : List (Nest β) := .plain :: Nest.liftedArgs f ns
  have hμ : (Nest.inst ns).lifted f = .inst μs := Nest.lifted_ne_plain_inst hf
  let e₁ := Term.corec v.recursion (Lifting.name D S) (qs ++ [v.quality]) (ls ++ rs₁.map (·.level))
      (v.grades ps rs₁) (ar₁.withVarying (bs.snocVarying t)) .nil
      (.cons (decl.varyingParams.length + 1) .nil [] .nil) gs₁
  let obs₁ : Observations := e₁.observation (Lifting.name D S) (qs ++ [v.quality])
      (ls ++ rs₁.map (·.level)) (v.grades ps rs₁) (ar₁.withVarying (bs.snocVarying t))
  let θL : Subst 0 [] declL.scope := (as'.withVarying (bs.snocVarying t)).toSubst
  have hIR₁' : Instance.AsMany.inst hqpR₁ = I' := by
    show Instance.AsMany.inst hqpR₁ = Instance.AsMany.inst hqpL
    revert hqpR₁
    rw [← hgr₁]
    exact fun _ => rfl
  -- What the hypotheses give at each destructor of the lifting.
  have main : ∀ (d' : Name) (p' q' ς' : Grade) (ps₁' : List Parameter) (Ξ' : Scope)
      (Θ' : Telescope (decl.levels + S.length) Ξ' ps₁')
      (B' : Term (decl.levels + S.length) (Ξ'.extend ps₁'.length))
      (ψ' : ResultOwnership Grade ps₁'.length) (hpos' : (body I').Pos d' p' q' ς' Ξ' Θ' B' ψ'),
      hpos'.sort.quality = .type ∧
      ∃ (p q ς : Grade) (ps₁ : List Parameter) (Ξ : Scope) (Θ : Telescope decl.levels Ξ ps₁)
        (B : Term decl.levels (Ξ.extend ps₁.length)) (ψ : ResultOwnership Grade ps₁.length)
        (hpos : (T.body hI.inst).Pos d' p q ς Ξ Θ B ψ) (νB : Nest Name),
        B.blockNest decl.names = .plain ∧ νB = B.nest (fun _ => none)
            (Nesting.liftN ps₁.length (hpos.nesting (Nesting.ofArgs ns))) ∧
        (B'.substLevels L').nest (Nest.marks declL.names .inr) (Nesting.liftN ps₁'.length
          ((hpos'.substLevels L').nesting (innerNesting μs))) = (νB.lifted f).map .inl ∧
        (∃ r : Grade, ps₁' = ps₁.map (Parameter.scale r)) ∧
        (∀ SΘ nΘ, TelRel sig ι nΘ (fun m _ => levelRel sig ι m) .type (fun _ => .plain)
          ((Θ.substLevels hI.levelSubst).subst
            (hpos.obsSubstOf D qs ls ps (as.withVarying bs) t)) SΘ → ∀ o,
          TelRel sig ι nΘ (fun m _ => levelRel sig ι m) .type (fun _ => .plain)
            ((Θ'.substLevels L').subst (hpos'.obsSubst o θL)) SΘ) ∧
        ∀ (ts : Args 0 [] ps₁) (ts' : Args 0 [] ps₁'), ts.terms = ts'.terms → ∃ r₁,
          Term.NestedResult sig v ρ₁ φ νB ((B.substLevels hI.levelSubst).subst
              (Subst.append (hpos.obsSubstOf D qs ls ps (as.withVarying bs) t) ts.toSubst))
            ((t.observation D qs ls ps (as.withVarying bs) d' ps₁).subst ts.toSubst) r₁ ∧
          Term.Alike sig ι ((obs₁ d' ps₁').subst ts'.toSubst) r₁ ∧
          ∀ o, ∃ m, Term.Lifts sig v τ₁ νB
            ((t.observation D qs ls ps (as.withVarying bs) d' ps₁).subst ts.toSubst)
            ((B.substLevels hI.levelSubst).subst
              (Subst.append (hpos.obsSubstOf D qs ls ps (as.withVarying bs) t) ts.toSubst))
            ((B'.substLevels L').subst (Subst.append (hpos'.obsSubst o θL) ts'.toSubst)) m := by
    intro d' p' q' ς' ps₁' Ξ' Θ' B' ψ' hpos'
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hpos'.mem
    obtain ⟨p, q, ς, ps₁, Ξ, Θ, B, ψ, hpos, g₁, hg₁⟩ := hgs₁ i d' hi
    have hBL := hplainLD.pos hpos
    have hpos₀ : (T.body I'.lifted).Pos d' p q ς Ξ Θ B ψ := by
      rw [hI.toAsMany.lifted_inst hqpL]; exact hpos
    have hBp : B.blockNest decl.names = .plain := hpl.pos hpos
    have hΘo := fun o => TypeDeclaration.Lifts.observation (v := v) hd h hLf
      (ρ := τ₁) hτ₁ hI has₁ bs t hpos hBp hpos' o
    obtain ⟨mr, hps, -⟩ := hΘo obs₁
    subst hps
    have hiL : declL.codataCases[i]? = some (0, TL, d') := TypeDeclaration.lifting_codataCases hi
    have hq₁ : hpos'.sort.quality = .type := ((hLf.pos_quality I' hpos').trans
      (congrArg Lifting.Variables.quality
        (hI.toAsMany.liftingVariables_inst v has₁.length_eq))).trans hvq
    have hposc : ∀ (J : Instance (decl.sorts + 1) (decl.liftingGrades S)), J = I' →
        ∃ hposJ : (body J).Pos d' p' q' ς' Ξ' Θ' B' ψ', hposJ.sort = hpos'.sort := by
      rintro _ rfl
      exact ⟨hpos', rfl⟩
    obtain ⟨hposR₁, hsortR₁⟩ := hposc _ hIR₁'
    have hBn' := TypeDeclaration.Lifts.blockNest_plain hd h hLf _ hpos₀ hBp hBL hpos'
    refine ⟨hq₁, p, q, ς, ps₁, Ξ, Θ, B, ψ, hpos, _, hBp, rfl, ?_, ⟨_, rfl⟩, fun SΘ nΘ hΘ o => ?_,
      fun ts ts' hts => ?_⟩
    · rw [hpos'.nesting_substLevels, Term.nest_substLevels,
        Term.nest_marks_of_blockNest declL.names (Sum.inr : Name → β ⊕ Name) (fun _ _ => rfl) _ B'
          hBn']
      refine (Term.nest_map (.inl : β → β ⊕ Name) (fun _ => none) (ν := Nesting.liftN _
        (hpos'.nesting (Nesting.ofArgs μs))) (Nesting.liftN_map _ _
          (hpos'.nesting_map Sum.inl fun _ _ => rfl)) B').symm.trans ?_
      refine congrArg (Nest.map Sum.inl) ?_
      have hμd := Nest.liftedArgs_drop f decl.varying ns hvn₁
      rw [Nesting.ofArgs_eq_liftN_drop (decl.varying + 1) μs (fun μ hμ => by
          rcases List.mem_cons.1 hμ with rfl | hμ
          · rfl
          · exact hμd.1 μ hμ),
        show μs.drop (decl.varying + 1) = Nest.liftedArgs f (ns.drop decl.varying) from hμd.2]
      refine (TypeDeclaration.Lifts.nest_lifted_plain hd h hLf hI hτ₁ has₁ hpos hBp hpos' f).trans
        ?_
      rw [← Nesting.ofArgs_eq_liftN_drop decl.varying ns hvn₁]
    · obtain ⟨mr', hps', hΘeq, -⟩ := hΘo o
      have ht₁ : t.rename τ₁.ren = t := Term.rename_id_of hid₁ t
      have hb₁ : bs.rename τ₁.ren = bs := Args.rename_id_of hid₁ _
      rw (transparency := .default) [ht₁, hb₁, Telescope.rename_id_of hid₁] at hΘeq
      have hS := hΘ.scale (v.recursion * mr'.factor)
      rw [← hΘeq] at hS
      revert hS
      have : ∀ (qs' : List Parameter)
          (h : ps₁.map (Parameter.scale (v.recursion * mr.factor)) = qs')
          (Θ₀ : Telescope 0 [] (ps₁.map (Parameter.scale (v.recursion * mr.factor)))),
          TelRel sig ι nΘ (fun m _ => levelRel sig ι m) .type (fun _ => .plain)
            (h ▸ Θ₀ : Telescope 0 [] qs') SΘ →
          TelRel sig ι nΘ (fun m _ => levelRel sig ι m) .type (fun _ => .plain) Θ₀ SΘ := by
        rintro _ rfl _ h
        exact h
      exact this _ hps' _
    · have hN₁ := (hgt₁ i d' p q ς ps₁ Ξ Θ B ψ g₁ hi hpos hBp hg₁).lifting_closed hvn₁ t ts
      rw [InstanceArgs.varying_withVarying] at hN₁
      refine ⟨_, hN₁, fun w => ?_, fun o => ?_⟩
      · rw [Term.observation_subst_args, ← hts]
        exact Computesι.red_iff hd (Red.beta_state hTL hIR₁ hiL hposR₁
          ((hposR₁.resultNest declL.names (hd.destructors_nodup hTL)).trans hBn')
          (hposR₁.resultSort (hd.destructors_nodup hTL)) (hsortR₁ ▸ hq₁) hg₁
          (bs.snocVarying t) (InstanceArgs.varyingTerms_withVarying _ _) ts
          (by rw [hts]; exact ⟨_, Term.instantiateTerms_terms _ ts'⟩))
      · have hlift := hLf.observation_closed (v := v) hd h hI has₁ bs t hpos hBp hpos'
          (ts := ts) (ts' := ts') hts o
        simpa only [← Nesting.ofArgs_eq_liftN_drop decl.varying ns hvn₁] using hlift
  obtain ⟨ms', hms', hmsA⟩ := hmsU.shapes (fun _ h => h)
    (hord.liftingsHaveShapes (md := .oneOne) (ax := Grade.run) hd sig [] rfl)
    (ν := Nesting.plain) (fun x => nomatch x) hb
  have hmsI := (InstanceArgs.shapes_split (ν := Nesting.plain) decl.varying (as.withVarying bs) ns
    hvn₁ (fun x hx => absurd rfl hx)).trans hms'
  have hne : S.zip ms' ≠ [] := fun h0 => by
    simp only [Term.shape, Nest.args, hmsI, h0] at hsh
    exact nomatch hsh
  rw [InstanceArgs.uniform_withVarying] at hms'
  have hopen := (hop.shape hfit hsh).2 hf
  rw [Term.shape_inst (fun _ h => by cases h) hmsI hne] at hsh
  obtain ⟨⟨σ, π⟩, hσ, rfl⟩ := Option.map_eq_some_iff.1 hsh
  have htop : Shape.motivesTop (S.zip ms') = false := by
    simpa [Shape.Next.isOpen] using hopen
  rw [htop] at hO ⊢
  let Ps := σ.branches false ρ ϱ O (Ns₀.rename g)
  let Hc : Heap := H₁ ++ [.corec m E Ps [] [] []]
  let Hr : Heap := Hc ++ [.resumed m₁ E₁ Ps₁ σ.cases 0 H₁.length]
  refine ⟨H₁.length, Hc, [], .corec .nil, List.prefix_append _ _, Hc.length, Hr, .codata,
    List.prefix_append _ _, ?_⟩
  intro k q w₁ hres hNE nR R' hRn H₄ hH₄
  rw [hμ] at hres hNE hRn
  have hc₁ : Computesι sig ι e₁ e₁ := (Whnf.corec ..).computes
  have hcor₁ : e₁.CorecObservations (Lifting.name D S) obs₁ := ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩
  obtain ⟨Z, hZ, hlZ, -, hvZ, stZ⟩ := hres.codata_inv hd hTL hIL hsq
  obtain ⟨v₁, u₁, hw₁, hu₁⟩ := hvZ TL hTLmem _ _ _ _ _ hZ hc₁ hcor₁
  have hclZ := ResumeAction.closed_sum ha hlZ
  -- The equality of the resumed terms, which gives the equality of their observations.
  obtain ⟨G₀, hDS, hOb⟩ : ∃ G₀ : BlockFamily,
      DesSource sig ι (Nest.marks declL.names (G₀.leaf sig ι))
        (Nesting.ofArgs (Nest.mapList Rs μs))
        ((TL.body hIL.inst).substLevels hIL.levelSubst) θL u₁ u₁ ∧
      Observed sig ι (Nest.marks declL.names .inr) (innerNesting μs)
        ((TL.body hIL.inst).substLevels hIL.levelSubst) θL obs₁ obs₁ := by
    rcases hNE with ⟨_, h, _⟩ | ⟨nE, s, F, hF, hFw⟩
    · exact nomatch h
    generalize hτ : (Nest.inst μs).map Rs = τ at hF
    generalize hA : Term.inst (Lifting.name D S) _ _ _ _ = A at hF
    cases hF with
    | plain | direct => cases hτ
    | data h' _ hA' | dataProp h' _ hA' => exact (hd.inst_data_codata h' hTL
        (hA'.symm.trans hA.symm)).elim
    | codataProp h' hI' hA' _ hκ =>
      obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.codataInst_unique hTL h' (hA.trans hA')
      exact nomatch hsq.symm.trans hκ
    | codata h' hI' hA' _ hs hκ _ EE hEE hA₀ S₀ hS _ hb hm =>
    obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.codataInst_unique hTL h' (hA.trans hA')
    subst hA
    cases hτ
    obtain ⟨_, _, hv₁, hv₂, hB⟩ := hFw
    cases Computesι.det hd hw₁ hv₁
    cases Computesι.det hd hw₁ hv₂
    obtain ⟨o₁, o₂, ho₁, ho₂, hG⟩ := CodataType.blockRel_unfold hm
      (List.pairwise_singleton _ _) hTLmem hA₀ hB
    cases hu₁.unique ho₁
    cases hu₁.unique ho₂
    let X := Family.gfp EE (CodataType.blockStep declL.codataTypes S₀)
    have hDR := hS X Family.gfp_respects TL hTLmem _ hIL _ hA₀
    have hmR := (Nest.marks_map declL.names (Sum.elim Rs (BlockFamily.leaf sig ι X)) .inr).symm
    have hνR := fun (e : Scope.Entry) (x : Var declL.scope e) =>
      (innerNesting_map (Sum.elim Rs (BlockFamily.leaf sig ι X)) μs e x).symm
    refine ⟨X, hDR.source hd hG, (hDR.observed (o₂ := obs₁) hd hmR hνR ?_).1⟩
    intro d' p' q' ς' ps₁'
    refine Destructors.Pos.substLevels_rec hIL.levelSubst (TL.body hIL.inst)
      (fun Ξ' Θ' B' ψ' hpos' hn ts' us' hts' hty => ?_)
    rw [hpos'.obsSubst_posSubstLevels_eq] at hts' hty ⊢
    obtain ⟨-, p, q, ς, ps₁, Ξ, Θ, B, ψ, hpos, νB, hBp, hνB, hν, ⟨r, rfl⟩, htel, hK⟩ :=
      main d' p' q' ς' ps₁' Ξ' Θ' B' ψ' hpos'
    have hpl := Nest.map_eq_plain.1 (hν.symm.trans hn)
    obtain ⟨SΘ, hΘ, hsound⟩ := hstat d' p q ς ps₁ Ξ Θ B ψ hpos
    have hts'' := (TelRel.eqSubst_iff_plain hd (htel SΘ n hΘ obs₁) ts' us').2 hts'
    obtain ⟨ts, hts⟩ := Args.exists_terms_map (Parameter.scale r) ps₁ ts'
    obtain ⟨us, hus⟩ := Args.exists_terms_map (Parameter.scale r) ps₁ us'
    obtain ⟨r₁, hN₁, e₁, hL₁⟩ := hK ts ts' hts
    obtain ⟨r₂, hN₂, e₂, -⟩ := hK us us' hus
    obtain ⟨_, hLB⟩ := hL₁ obs₁
    have hr := hsound ts us (hts ▸ hus ▸ hts'') νB hνB hpl _ _ _ _ hN₁ hN₂
      (hLB.agree (fun _ hE => hE.of_lifted hpl) hτ.agree) hty
    exact (hr.congr_computes hd (.inr fun z => (e₁ z).symm)).symm.congr_computes hd
      (.inr fun z => (e₂ z).symm) |>.symm
  generalize hτ : (Nest.inst μs).map Y = τ at hRn
  generalize hA : Term.inst (Lifting.name D S) _ _ _ _ = A at hRn
  cases hRn with
  | plain | direct => cases hτ
  | data h' _ hA' | dataProp h' _ hA' => exact (hd.inst_data_codata h' hTL
      (hA'.symm.trans hA.symm)).elim
  | codataProp => trivial
  | codata h' hI' hA' _ hκ _ EE hEE hA₀ S₀ hS hrS hbR hm _ =>
  obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.codataInst_unique hTL h' (hA.trans hA')
  subst hA
  cases hτ
  refine ⟨v₁, hw₁, CodataType.runBlockRel_fold hEE.isPer hm hbR hTLmem hA₀ ⟨u₁, hu₁, ?_⟩⟩
  let X := Family.gfp EE (CodataType.runBlockStep declL.codataTypes S₀)
  have hDRr := hS X Family.gfp_respects TL hTLmem _ hIL _ hA₀
  have hcellr : H₄[Hc.length]? = some (.resumed m₁ E₁ Ps₁ σ.cases 0 H₁.length) :=
    hH₄.getElem? List.getElem?_concat_length
  have hcellc : H₄[H₁.length]? = some (.corec m E Ps [] [] []) :=
    (show Hc.Extends H₄ from (List.prefix_append _ _).trans hH₄).getElem?
      List.getElem?_concat_length
  refine RunNestDesRel.of_positions hd _ hDRr (fun d' p' q' ς' ps₁' Ξ' Θ' B' ψ' hpos' hn ts' us'
    hts' => ((hDS d' p' q' ς' ps₁' Ξ' Θ' B' ψ' hpos' ts' us' hts').2 ?_).1) ?_
  · have h₁ := (hpos'.nest_inner (Sum.elim Y (RunBlockFamily.leaf sig ι X)) declL.names μs).symm
    have h₂ := Nest.map_eq_plain.1 (h₁.trans hn)
    exact (hpos'.nest_inner (Sum.elim Rs (G₀.leaf sig ι)) declL.names μs).trans
      (congrArg (Nest.map (Sum.elim Rs (G₀.leaf sig ι))) h₂)
  intro d' p' q' ς' ps₁'
  refine Destructors.Pos.substLevels_rec hIL.levelSubst (TL.body hIL.inst)
    (fun Ξ' Θ' B' ψ' hpos' i' RΘ' hp' hi' hRΘ' H' hH' ts' bs' hts' R₂ hR₂ ϖ' => ?_)
  rw [hpos'.obsSubst_posSubstLevels_eq] at hRΘ' hR₂
  have hnR := ((hpos'.substLevels hIL.levelSubst).nest_inner
    (Sum.elim Y (RunBlockFamily.leaf sig ι X)) declL.names μs)
  have hR₂ := (congrArg (fun n => RunNestRel sig ι P _ _ n _ R₂) hnR).mp hR₂
  obtain ⟨hq', p, q, ς, ps₁, Ξ, Θ, B, ψ, hpos, νB, hBp, hνB, hν, ⟨r, rfl⟩, htel, hK⟩ :=
    main d' p' q' ς' ps₁' Ξ' Θ' B' ψ' hpos'
  obtain ⟨hpu, ts, Rt, mS, hts, hW, hEts, hmS, hget, m', g', E', O', Hd, hE', hHd, hO', hobs⟩ :=
    hord.obs_closure hd hr h hI hLm has₁ hnN hmsA hσ bs t hpos hpos' hp'
      (horacle Z hlZ (G₀.leaf sig ι) (RunBlockFamily.leaf sig ι X) d' p q ς ps₁ Ξ Θ B ψ hpos)
      hcellc hE (fun hρ hπ m'' f' E'' hE'' ϖ'' H₅ hH₅ => hO hρ hπ f' E'' hE'' ϖ'' H₅
        ((hH₁.trans ((List.prefix_append _ _).trans ((List.prefix_append _ _).trans hH₄))).trans
          hH₅)) hi' hRΘ' hH' ts' hts' ϖ'
  obtain ⟨SΘ, hΘ, -⟩ := hstat d' p q ς ps₁ Ξ Θ B ψ hpos
  have hEo : EqSubst sig ι (Context.empty.append ((Θ'.substLevels L').subst
      (hpos'.obsSubst obs₁ θL))) ts'.toSubst ts'.toSubst :=
    (TelRel.eqSubst_iff_plain hd (htel SΘ n hΘ obs₁) ts' ts').1
      ((TelRel.eqSubst_iff_plain hd (htel SΘ n hΘ u₁) ts' ts').2 hEts)
  obtain ⟨r₁, hN₁, e₁', hL₁⟩ := hK ts ts' hts
  obtain ⟨_, hLu⟩ := hL₁ u₁
  obtain ⟨_, hLo⟩ := hL₁ obs₁
  rw [hBp, Term.shape_plain_block (fun _ => none)] at hmS
  have hshape := TypeDeclaration.Lifts.shape_result hd h hLf (ρ := τ₁) hI has₁
    bs t hms' hpos hBp hpos' ts (fun hA _ hν hbA =>
      (hA.shape_eq hd hord (md := .oneOne) (ax := Grade.run) hν hbA).imp fun _ h => h.1) hb
  rw [Term.subst_append, ← Nesting.ofArgs_eq_liftN_drop decl.varying ns hvn₁,
    Shape.motives_eq_liftN decl.varying fun ⟨i, _⟩ hp => has₁.lt i (List.of_mem_zip hp).1]
    at hshape
  have hmS' := (congrArg (fun n => Term.shape _ _ _ _ n _) hνB).trans (hshape.trans hmS)
  have hfB : ((B.substLevels hI.levelSubst).subst
      (Subst.append (hpos.obsSubstOf D qs ls ps (as.withVarying bs) t) ts.toSubst)).Fits νB := by
    obtain ⟨_, _, _, _, _, _, heq, hfas⟩ := hfit
    cases heq
    rw [hνB, ← Term.subst_append]
    exact (Term.fits_nest _ _ _ (Subst.liftN_fits _ _ (hpos.obsSubst_fits hfas.toSubst)) B).subst _
  have hHbd : Hb.Extends Hd := hHb.trans (hH₁.trans ((List.prefix_append _ _).trans
    ((List.prefix_append _ _).trans (hH₄.trans (hH'.trans hHd)))))
  have hstep := (stZ TL hTLmem _ hIL _ _ _ _ _ _ _ hZ hc₁ hw₁ hcor₁ hu₁ _ hOb d' p' q' ς' _ _ _ _
    _ (hpos'.substLevels hIL.levelSubst) ts' ts' (by
      rw [hpos'.obsSubst_posSubstLevels_eq]; exact hEo) (fun _ _ => rfl)
      (fun h => nomatch hq'.symm.trans ((congrArg Universe.quality
        (hpos'.sort_substLevels hIL.levelSubst)).symm.trans h)))
  rw [hpos'.obsSubst_posSubstLevels_eq] at hstep
  have hstep := (congrArg (fun n => Res sig ι k true _ (Sum.elim a Z) n _ _ _) hν).mp hstep
  have hstep := hstep.congr hd hclZ ((congrArg (Term.LevelEquiv _) (hLo.unique hd hLu).1).mp
    (Term.LevelEquiv.refl _)) e₁' fun _ => .rfl
  have hsrc := (hDS d' p' q' ς' _ _ _ _ _ (hpos'.substLevels hIL.levelSubst) ts' ts' (by
      rw [hpos'.obsSubst_posSubstLevels_eq]; exact hEts)).1
  rw [hpos'.obsSubst_posSubstLevels_eq] at hsrc
  have hsn := ((hpos'.substLevels hIL.levelSubst).nest_inner
    (Sum.elim Rs (G₀.leaf sig ι)) declL.names μs)
  have hdone : ∀ w' H₃ tr H₅, Eval P ϖ' Hd E' (mS.next.body ρ ϱ O' (Ns₀.rename g')) w' H₃ tr →
      ∀ c, EvalResume H₃ m₁ E₁ Ps₁ mS.next.resumption resumedOwnership w' c H₅ →
      EvalObs P ϖ' H' Hc.length i' (ψ'.map Grade.run) ς'.run
        ((ps₁.map (Parameter.scale r)).map (·.usage.run))
        ((ps₁.map (Parameter.scale r)).map (·.requirement.run)) bs' c H₅ tr :=
    fun w' H₃ tr H₅ hev c hc => .resumed (hH'.getElem? hcellr) hget (hobs w' H₃ tr hev w' H₃ .none)
      ((mS.next.resumption_unfold _ 0).symm ▸ hc)
  have hR₂ := (congrArg (fun n => RunNestRel sig ι P _ _ (Nest.map _ n) _ R₂) hν).mp hR₂
  have hsrc := (congrArg (fun n => NestEq sig ι (Nest.map _ n) _ _ _) hν).mp
    ((congrArg (fun n => NestEq sig ι n _ _ _) hsn).mp hsrc)
  have hin : ∀ {γ : Type} (G : _ ⊕ Name → γ),
      ((νB.lifted f).map Sum.inl).map G = (νB.lifted fun D => (f D).map Sum.inl).map G := fun G =>
    congrArg (Nest.map G) (Nest.lifted_map f Sum.inl νB).symm
  by_cases hpB : νB.lifted f = .plain
  · have hopB : Shape.OpenAt f block νB := hop.of_holds fun E hE => by
      rcases hpos.holds_nest_args (hνB ▸ hE) with ⟨_, h⟩ | ⟨_, hν, h⟩
      · exact nomatch h
      · exact .inst hν h
    have hnone := Shape.Next.resumption_of_isOpen ((hopB.shape hfB hmS').1 hpB)
    rw [hpB] at hR₂ hsrc hstep
    cases hR₂ with
    | plain hvB hRB =>
    have hval := (NestEq.plain_iff hd).1 hsrc
    have hcl := hstep.plain_inv rfl
    have hvr : ValidTerm₀ sig ι r₁ _ := hcl.elim (fun hp => hval.prop_any hd hp) fun ha₁ =>
      (hval.congr_computes hd (.inr ha₁)).symm.congr_computes hd (.inr ha₁)
    obtain ⟨R'', hR''⟩ := hRB.hasRun
    obtain ⟨w', H₃, tr, hev, hext, hruns⟩ := (hW νB hνB).1 hpB g' E' O' hE' hfB r₁ _ _ mS hN₁
      (hLu.agree (fun _ hE => hE.of_lifted hpB) hτ.agree) hmS' ⟨_, R'', hvB, hR''⟩
      hvr Hd hHbd hO' ϖ' Hd (List.prefix_refl _)
    refine ⟨w', H₃, tr, hdone w' H₃ tr H₃ hev w' (hnone ▸ .none), hcl.elim (fun hp =>
      hRB.true_of_isProp hd (hp.isProp hd hvB) _ _ _) fun ha₁ => hRB.of_runsAs hd hvB
        ((RunsAs.congr_computes ha₁).2 hruns)⟩
  · rw [hin] at hR₂ hsrc
    rw [← Nest.lifted_map] at hstep
    obtain ⟨w', H₂, tr, hev, -, c, H₃, hc, -, hr₃⟩ := (hW νB hνB).2 hpB hfB r₁ _ _ mS hN₁ hLu hmS'
      g' E' hE' Hd O' hHbd hO' ϖ' Hd (List.prefix_refl _)
    exact ⟨c, H₃, tr, hdone w' H₂ tr H₃ hev c hc, hr₃ _ hstep hsrc _ _ hR₂ H₃ (List.prefix_refl _)⟩

end Sic.Core
