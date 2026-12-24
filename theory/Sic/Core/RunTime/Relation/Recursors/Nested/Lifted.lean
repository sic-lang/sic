module

public import Sic.Core.Lifting.Extension
public import Sic.Core.RunTime.Relation.Recursors.Nested.Observations
public import Sic.Core.Shape.Results.Substitution
import Sic.Core.Meaning.Equality.Nesting
import Sic.Core.Meaning.RunTime.Nesting
import Sic.Core.RunTime.Relation.Recursors.Nested.Branches
import Sic.Core.Shape.Results.Lifting
import Sic.Core.Soundness.Recursors.Nested
import Sic.Core.Soundness.Recursors.Nested.Marked
import Sic.Core.Syntax.Signature

/-!
# Observations of the Closure of a Lifting

This module states how run time observes the closure of a lifting, whose branches the evaluation
builds from a shape: at a destructor, the body of the shape of its result, on the path of the
destructor lifted.
The value of this body is then resumed when the shape stands at the top of a lifting.

ADE have no declared types, no liftings and no resumptions.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {sig : Signature} {ι : Interpretation} {P : Program} {v : Lifting.Variables}
  {ρ ϱ : Multiplicity} {m₀ : Nat} {Ns₀ : TargetBranches m₀} {E₀ : List Nat}

theorem TypeDeclaration.lifting_codataCases {decl : TypeDeclaration} {D : Name} {S : List Nat}
    {nms : List Name} {body : decl.LiftingBody S nms} {i : Nat} {d : Name}
    (hi : nms[i]? = some d) : (decl.lifting D S nms body).codataCases[i]? =
      some (0, (decl.liftingType D S body : CodataType (decl.lifting D S nms body).sorts
        (decl.lifting D S nms body).grades (decl.lifting D S nms body).levels
          (decl.lifting D S nms body).scope), d) := by
  let declL := decl.lifting D S nms body
  let TL : CodataType declL.sorts declL.grades declL.levels declL.scope := decl.liftingType D S body
  show (List.map (fun c => (0, TL, c)) nms ++ [])[i]? = _
  rw [List.append_nil, List.getElem?_map, hi]
  rfl

/-- The term `t` observed by a destructor of the case `i`, as run time reads it: the arguments that
the equality relates satisfy `W` of the relations of the results, and, when `ρ` is not `0`, an
address that `Q` relates to `t` is observed at arguments related at run time. -/
def ObservedAt (sig : Signature) (ι : Interpretation) (P : Program) (ρ : Multiplicity) (n : Nat)
    (i : Nat) {ps : List Parameter} (ψ : ResultOwnership Grade ps.length) (ς : Grade)
    (Θ : Telescope 0 [] ps) (f : Term 0 (Scope.extend [] ps.length)) (t : Term 0 []) (Q : RunRel)
    (W : Args 0 [] ps → RunRel → Prop) : Prop :=
  ∃ SΘ Rb, TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain) Θ SΘ ∧
    (ρ ≠ .zero → ∃ RΘ, RunTelRel sig ι P n (fun m _ => levelRel sig ι m) (fun _ => .plain) Θ RΘ ∧
      ∀ H a, Q H t a → RunAbstractionRel P i ψ ς RΘ Rb f H a) ∧
    ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms → W ts (Rb ts.terms)

/-- The observation of the closure of a lifting by a destructor, at the arguments `t̄'` related at
run time to `b̄`, evaluates the body of the shape of the destructor at the arguments `t̄` of the
destructor lifted, on a path that runs to its observation, and resumes the value. -/
theorem Signature.LiftsInOrder.obs_closure (hd : sig.Distinct) (hord : sig.LiftsInOrder)
    (hr : ρ ≠ .zero → v.recursion ∉ Mode.oneOne.erased) {ρ₁ : Lifting 0 [] []} {n n' : Nat}
    {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hI : decl.AsMany qs ls ps) {S : List Nat} {nms : List Name} {body : decl.LiftingBody S nms}
    (hLm : .typeDeclaration (decl.lifting D S nms body) ∈ sig) {ns : List (Nest Name)}
    {as : InstanceArgs 0 [] decl.uniformScope} {ms : List (Lifting.Result 0)}
    {as' : InstanceArgs 0 [] (decl.uniformScope.lifted S)}
    (has : InstanceArgs.Lifts sig v ρ₁ ns as S ms as')
    (hN : ∀ μ ∈ ns, ¬ μ.Holds (Lifting.name D S)) {ms' : List Shape.Motive}
    (hms : Shape.Motive.AllOf ms' ms) {σ : Shape} {π : Grade}
    (hσ : Signature.shapes v .oneOne Grade.run sig D qs ps (S.zip ms') = some (σ, π))
    (b : Args 0 [] decl.varyingParams) (t : Term 0 []) {d : Name} {p q ς : Grade}
    {ps₁ : List Parameter} {Ξ : Scope} {Θ : Telescope decl.levels Ξ ps₁}
    {B : Term decl.levels (Ξ.extend ps₁.length)} {ψ : ResultOwnership Grade ps₁.length}
    (hpos : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ) {p' q' ς' : Grade} {ps₁' : List Parameter}
    {Ξ' : Scope} {Θ' : Telescope (decl.levels + S.length) Ξ' ps₁'}
    {B' : Term (decl.levels + S.length) (Ξ'.extend ps₁'.length)}
    {ψ' : ResultOwnership Grade ps₁'.length}
    (hpos' : (body (hI.toAsMany.lifting v has.length_eq).inst).Pos d p' q' ς' Ξ' Θ' B' ψ')
    (hp' : p' ∉ Mode.oneOne.erased) {Q : RunRel} {W : Args 0 [] ps₁ → RunRel → Prop}
    (horacle : p ∉ Mode.oneOne.erased → ∃ i, sig.destructorCase D d = some i ∧
      ObservedAt sig ι P ρ n i ψ ς ((Θ.substLevels hI.levelSubst).subst
        (hpos.obsSubstOf D qs ls ps (as.withVarying b) t))
        (t.observation D qs ls ps (as.withVarying b) d ps₁) t Q W)
    {top : Bool} {m : Nat} {g : TargetRen m m₀} {O : Target m} {Ec : List Nat} {H : Heap} {a : Nat}
    (hcell : H[a]? = some (.corec m Ec (σ.branches top ρ ϱ O (Ns₀.rename g)) [] [] []))
    (hE : ∀ x : Fin m₀, ∃ y : Fin m, g x = some y ∧ Ec[(y : Nat)]? = E₀[(x : Nat)]?)
    (hO : ρ ≠ .zero → π.run ≠ .zero → O.RunsTo P Q t Ec H) {i' : Nat}
    (hi' : sig.destructorCase (Lifting.name D S) d = some i') {o' : Observations}
    {RΘ' : RunFieldsRel}
    (hRΘ' : RunTelRel sig ι P n' (fun m _ => levelRel sig ι m) (fun _ => .plain)
      ((Θ'.substLevels ((ls ++ ms.map (·.level)).getFin (hI.length_lifted has.length_eq))).subst
        (hpos'.obsSubst o' (as'.withVarying (b.snocVarying t)).toSubst)) RΘ') {H' : Heap}
    (hH' : H.Extends H') (ts' : Args 0 [] ps₁') {bs : List Nat} (hts' : RΘ' H' ts'.terms bs)
    (ϖ : Multiplicity) :
    p ∉ Mode.oneOne.erased ∧
    ∃ (ts : Args 0 [] ps₁) (Rt : RunRel) (mS : Shape.Motive), ts.terms = ts'.terms ∧ W ts Rt ∧
      EqSubst sig ι (Context.empty.append ((Θ'.substLevels ((ls ++ ms.map (·.level)).getFin
        (hI.length_lifted has.length_eq))).subst
          (hpos'.obsSubst o' (as'.withVarying (b.snocVarying t)).toSubst)))
        ts'.toSubst ts'.toSubst ∧
      B.shape v (Signature.shapes v .oneOne Grade.run sig) (Shape.selfBlock D)
        (Nesting.liftN ps₁.length (hpos.nesting (Shape.motives (S.zip ms'))))
        (B.blockNest decl.names) = some mS ∧
      σ.cases.get i' = some (0, p'.run, mS.next.resumption) ∧
      ∃ (m' : Nat) (g' : TargetRen m' m₀) (E' : List Nat) (O' : Target m') (Hd : Heap),
        (∀ x : Fin m₀, ∃ y : Fin m', g' x = some y ∧ E'[(y : Nat)]? = E₀[(x : Nat)]?) ∧
        H'.Extends Hd ∧
        (ρ ≠ .zero → mS.factor.run ≠ .zero → O'.RunsTo P Rt
          ((t.observation D qs ls ps (as.withVarying b) d ps₁).subst ts.toSubst) E' Hd) ∧
        ∀ w H₃ tr, Eval P ϖ Hd E' (mS.next.body ρ ϱ O' (Ns₀.rename g')) w H₃ tr → ∀ w' H₄,
          EvalResume H₃ m Ec (σ.branches top ρ ϱ O (Ns₀.rename g))
            (if top then mS.next.resumption else .none)
            ((Lifting.resultOwnership mS.ownership ps₁.length).map Grade.run) w w' H₄ →
          EvalObs P ϖ H' a i' (ψ'.map Grade.run) ς'.run (ps₁'.map (·.usage.run))
            (ps₁'.map (·.requirement.run)) bs w' H₄ tr := by
  have hDn : D ∈ decl.names := h.2.2 ▸ TypeDeclaration.codata_name_mem_names h.2.1
  have hLf := hord.lifts h.1 hDn hLm
  obtain ⟨mr, hps, hΘeq, -⟩ := TypeDeclaration.Lifts.observation_marked (v := v) hd h hLf hI has hN
    b t hpos hpos' o'
  subst hps
  obtain ⟨σ₂, π₂, mS, rest, hσ₂, hmS, hp'g, hς', hps', hψ', hdrop, hfac⟩ :=
    hord.shapes_get hd h hLm has.nodup has.lt hI.toAsMany has.length_eq hms hpos hpos'
  cases hσ.symm.trans hσ₂
  have hiL := TypeDeclaration.lifting_codataCases (decl := decl) (D := D) (body := body)
    hpos'.getElem?_index
  obtain rfl : i' = hpos'.index :=
    Option.some.inj (hi'.symm.trans (hd.destructorCase_of_codataCases hLm hiL))
  have hpu : p ∉ Mode.oneOne.erased := fun hp₀ => hp' ((Mode.erased_values.1 _).2
    (hp'g ▸ Lifting.resultGrade_run_eq_zero _ _ ((Mode.erased_values.1 _).1 hp₀)))
  have hprun : p'.run ≠ .zero := fun h0 => hp' ((Mode.erased_values.1 p').2 h0)
  obtain ⟨i, hi, SΘ, Rb, hΘ, hRun, hW⟩ := horacle hpu
  have hΘeq := show (Θ'.substLevels ((ls ++ ms.map (·.level)).getFin
    (hI.length_lifted has.length_eq))).subst
      (hpos'.obsSubst o' (as'.withVarying (b.snocVarying t)).toSubst) = _ from hΘeq
  rw [hΘeq] at hRΘ' ⊢
  obtain ⟨ts, hts⟩ := Args.exists_terms_map (Parameter.scale (v.recursion * mr.factor)) ps₁ ts'
  obtain ⟨hSΘ, hlen, hrel⟩ := RunTelRel.of_scale hd hΘ
    (TelRel.levelLe (Nat.le_max_left n n') (hΘ.scale _))
    (RunTelRel.levelLe (Nat.le_max_right n n') hRΘ') ts ts' hts hts'
  have hcase : (sig.destructorCase D d).getD 0 = i := by rw [hi]; rfl
  rw [hcase] at hdrop
  refine ⟨hpu, ts, Rb ts.terms, mS, hts, hW ts hSΘ, ?_, hmS, ?_, ?_⟩
  · exact (TelRel.eqSubst_iff_plain hd (hΘ.scale _) ts' ts').1 (hts ▸ hSΘ)
  · rw [Shape.cases_get _ _ hdrop, ite_eq_right hprun]
  · refine Shape.obs_branch hdrop hp' hς' hps' hψ' hcell hE (fun hρ hmf => hO hρ fun h0 => ?_) hH'
      hlen (fun hρ hmf => ?_) ϖ
    · rcases Multiplicity.modality.zero.mul_eq_zero _ _ (hfac h0) with h1 | h1
      · exact hprun h1
      · exact hmf h1
    · obtain ⟨RΘ, hRΘ, hAbs⟩ := hRun hρ
      refine ⟨RΘ, hAbs, hrel RΘ hRΘ fun p hp hu => ?_⟩
      rw [List.map_inj_left.1 hps' p hp]
      refine fun h => hu ((Mode.erasesUncounted .oneOne).mul _ _ (fun h => hmf
        ((Mode.erased_values.1 _).1 ((Mode.erasesUncounted .oneOne).mul _ _ (hr hρ) h))) h)

end Sic.Core
