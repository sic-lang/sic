module

public import Sic.Core.Lifting.Observations
public import Sic.Core.Soundness.Corecursors.NestedMaps.Sources
import Sic.Core.Results.Agreement
import Sic.Core.Results.Branches
import Sic.Core.Soundness.Recursors.Nested
import Sic.Core.Soundness.Substitution
import Sic.Core.Substitution.Nesting
import Sic.Core.Syntax.Signature

/-!
# Results of the Destructors of a Lifting at Its Own Mark

This module describes the results of the destructors of a codata type and of its lifting while the
lifted type is the motive of the codata type, as in the branches of the corecursors of the lifting.
At this mark, a recursive or nested destructor of the type has positions, which the result of the
same destructor of the lifting has at the lifted type.
The recursive results at such a position are the empty recursive results of the lifted type, and
a corecursor whose state is one of them resumes to itself.

ADE have no declared types, no liftings and no resumptions.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {k : Nat} {Γ : Scope} {sig : Signature} {ι : Interpretation} {v : Lifting.Variables}

/-- The motive of `D` in its lifting, at uniform arguments lifted. -/
def TypeDeclaration.AsMany.blockLifted {decl : TypeDeclaration} {qs : List Quality}
    {ls : List (Level k)} {ps : List Grade} (hI : decl.AsMany qs ls ps) (D : Name) (S : List Nat)
    (nms : List Name) (body : decl.LiftingBody S nms) (v : Lifting.Variables)
    {ms : List (Lifting.Result k)} (hm : ms.length = S.length) (as : InstanceArgs k Γ decl.scope)
    (as' : InstanceArgs k Γ (decl.uniformScope.lifted S)) : Lifting.BlockMotive k Γ Γ :=
  hI.liftedMotive D (hI.lifted D nms body v hm).sort.level as
    (decl.liftedInstanceAt (Lifting.name D S) (qs ++ [v.quality]) (ls ++ ms.map (·.level))
      (v.grades ps ms) as')

/-- The type of the result of a destructor of a codata type, as the scope of its lifting lifts it,
and its instantiation at an instance, while the lifted type is the motive of the codata type.
-/
theorem TypeDeclaration.Lifts.result_marked {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {S : List Nat} {nms : List Name}
    {body : decl.LiftingBody S nms} (hd : sig.Distinct) (hT : sig.HasCodataType D decl T)
    (hL : decl.Lifts sig D S body) {ρ : Lifting k Γ Γ}
    (hid : ∀ {a} (x : Var Γ a), ρ.ren x = x) (hρ : ∀ {a} (x : Var Γ a), ρ.motive x = none)
    {qs : List Quality} {ls : List (Level k)} {ms : List (Lifting.Result k)} {ps : List Grade}
    (hI : decl.AsMany qs ls ps) {nsA : List (Nest Name)} {as : InstanceArgs k Γ decl.uniformScope}
    {as' : InstanceArgs k Γ (decl.uniformScope.lifted S)}
    (has : InstanceArgs.Lifts sig v ρ nsA as S ms as')
    (hN : ∀ μ ∈ nsA, ¬ μ.Holds (Lifting.name D S))
    (bs : Args k Γ (List.replicate decl.varying ⟨.zero, .zero⟩)) (t : Term k Γ) {d : Name}
    {p q ς : Grade} {ps₁ : List Parameter} {Ξ : Scope} {Θ : Telescope decl.levels Ξ ps₁}
    {B : Term decl.levels (Ξ.extend ps₁.length)} {ψ : ResultOwnership Grade ps₁.length}
    (hpos : Destructors.Pos d p q ς (T.body hI.inst) Ξ Θ B ψ)
    {p' q' ς' : Grade} {ps₁' : List Parameter}
    {Ξ' : Scope} {Θ' : Telescope (decl.levels + S.length) Ξ' ps₁'}
    {B' : Term (decl.levels + S.length) (Ξ'.extend ps₁'.length)}
    {ψ' : ResultOwnership Grade ps₁'.length}
    (hpos' : Destructors.Pos d p' q' ς' (body (hI.lifting v has.length_eq).inst) Ξ' Θ' B' ψ')
    (o' : Name → (ps' : List Parameter) → Term k (Γ.extend ps'.length)) :
    ∃ (m : Lifting.Result k) (hps : ps₁' = ps₁.map (Parameter.scale (v.recursion * m.factor)))
      (ρ₁ : Lifting k Ξ' (decl.uniformScope.extend (decl.varying + 1)))
      (e₀ : Term k (Ξ'.extend ps₁.length))
      (A₀ : Term k ((decl.uniformScope.extend (decl.varying + 1)).extend ps₁.length))
      (A₀' : Term k (Ξ'.extend ps₁.length)),
      (hps ▸ (Θ'.substLevels ((ls ++ ms.map (·.level)).getFin
        (hI.length_lifted has.length_eq))).subst
          (hpos'.obsSubst o' (as'.withVarying (bs.snocVarying t)).toSubst) :
        Telescope k Γ (ps₁.map (Parameter.scale (v.recursion * m.factor)))) =
        ((Θ.substLevels hI.levelSubst).subst
          (hpos.obsSubstOf D qs ls ps (as.withVarying bs) t)).scale (v.recursion * m.factor) ∧
      Term.Lifts sig v (ρ₁.liftN ps₁.length) (B.blockNest decl.names) e₀ A₀ A₀' m ∧
      Lifting.Instantiates sig v (as.withVarying (bs.snocVarying t)).toSubst
        (hpos'.obsSubst o' (as'.withVarying (bs.snocVarying t)).toSubst) ρ₁
        (ρ.set (Lifting.name D S)
          (hI.blockLifted D S nms body v has.length_eq (as.withVarying bs) as'))
        (Nesting.liftN (decl.varying + 1) (Nesting.ofArgs nsA)) ∧
      Lifting.InstantiatesBlocks (as.withVarying (bs.snocVarying t)).toSubst
        (hpos'.obsSubst o' (as'.withVarying (bs.snocVarying t)).toSubst) ρ₁
        (ρ.set (Lifting.name D S)
          (hI.blockLifted D S nms body v has.length_eq (as.withVarying bs) as'))
        (Nest.marks decl.names id) (Nest.marks [D] fun _ => Lifting.name D S) ∧
      B.blockNest decl.names = A₀.nest (Nest.marks decl.names id) Nesting.plain ∧
      (∀ (mark : Name → Option Name) (Λ : Nesting Name decl.uniformScope),
        A₀.nest mark (Nesting.liftN ps₁.length (Nesting.liftN (decl.varying + 1) Λ)) =
          B.nest mark (Nesting.liftN ps₁.length (hpos.nesting (Nesting.liftN decl.varying Λ)))) ∧
      (∃ β : Subst (decl.levels + S.length) (decl.uniformScope.extend (decl.varying + 1)) Ξ,
        A₀ = ((B.substLevels (Level.lifted S.length)).subst (Subst.liftN ps₁.length β)).substLevels
          ((ls ++ ms.map (·.level)).getFin (hI.length_lifted has.length_eq)) ∧
        ∀ {α : Type} (ν : Nesting α decl.uniformScope),
          Subst.Nests β (hpos.nesting (Nesting.liftN decl.varying ν))
            (Nesting.liftN (decl.varying + 1) ν)) ∧
      e₀.subst (Subst.liftN ps₁.length
          (hpos'.obsSubst o' (as'.withVarying (bs.snocVarying t)).toSubst)) =
        t.observation D qs ls ps (as.withVarying bs) d ps₁ ∧
      A₀.subst (Subst.liftN ps₁.length (as.withVarying (bs.snocVarying t)).toSubst) =
        (B.substLevels hI.levelSubst).subst
          (Subst.liftN ps₁.length (hpos.obsSubstOf D qs ls ps (as.withVarying bs) t)) ∧
      A₀'.subst (Subst.liftN ps₁.length
          (hpos'.obsSubst o' (as'.withVarying (bs.snocVarying t)).toSubst)) =
        (((congrArg List.length hps).trans (List.length_map _)) ▸
          (B'.substLevels ((ls ++ ms.map (·.level)).getFin (hI.length_lifted has.length_eq))).subst
            (Subst.liftN ps₁'.length
              (hpos'.obsSubst o' (as'.withVarying (bs.snocVarying t)).toSubst))) := by
  have hDn : D ∈ decl.names := hT.2.2 ▸ TypeDeclaration.codata_name_mem_names hT.2.1
  obtain ⟨m, hps, ρ₁, e₀, A₀, A₀', hL₁, ⟨β, hβ, hbl⟩, hIs, hΘ, -, ⟨β', hA₀, hNests⟩, h₂, h₃, h₄⟩ :=
    hL.result hd hT hρ hI has bs t hpos hpos' o'
  have ht : t.rename ρ.ren = t := Term.rename_id_of hid t
  have hb : bs.rename ρ.ren = bs := Args.rename_id_of hid _
  rw (transparency := .default) [ht, hb] at hβ hIs hΘ h₂ h₄
  rw [Telescope.rename_id_of hid] at hΘ
  rw [Term.rename_id_of (Ren.liftN_id_of _ hid)] at h₂
  let b := hI.blockLifted D S nms body v has.length_eq (as.withVarying bs) as'
  have hag := Lifting.AgreesOn.of_set ρ (Lifting.name D S) b
  have hBl : Lifting.InstantiatesBlocks (as.withVarying (bs.snocVarying t)).toSubst
      (hpos'.obsSubst o' (as'.withVarying (bs.snocVarying t)).toSubst) ρ₁
      (ρ.set (Lifting.name D S) b) (Nest.marks decl.names id)
      (Nest.marks [D] fun _ => Lifting.name D S) := by
    refine ⟨Nest.marks_singleton_eq_none hDn id _, fun E E' b₀ hE hb => ?_⟩
    have hEE : E' = E := by
      unfold Nest.marks at hE
      split at hE <;> cases hE
      rfl
    subst hEE
    rw [hbl E'] at hb
    obtain ⟨b₂, hb₂, rfl⟩ := Option.map_eq_some_iff.1 hb
    have hb₂' : (if E' = D then some (decl.liftingBlock D S (hI.lifting v has.length_eq).inst)
      else none) = some b₂ := hb₂
    split at hb₂'
    · next h =>
      subst h
      cases hb₂'
      refine ⟨_, ite_eq_left (List.mem_singleton.2 rfl), ?_⟩
      rw [hI.liftingBlock_instantiate _ has.length_eq _ _ _ _ _ β _ hβ]
      exact ite_eq_left rfl
    · cases hb₂'
  have hIs' : Lifting.Instantiates sig v (as.withVarying (bs.snocVarying t)).toSubst
      (hpos'.obsSubst o' (as'.withVarying (bs.snocVarying t)).toSubst) ρ₁
      (ρ.set (Lifting.name D S) b) (Nesting.liftN (decl.varying + 1) (Nesting.ofArgs nsA)) :=
    { ren := hIs.ren
      motive' := hIs.motive'
      plain := hIs.plain
      lifted := fun x y m hx => by
        obtain ⟨B', hB', hL⟩ := hIs.lifted x y m hx
        refine ⟨B', hB', hL.agree (fun E hE hEN => ?_) (hag.liftN _).weaken⟩
        obtain ⟨μ, hμ, h⟩ := ((show Nesting.Holds E _ from ⟨_, x, hE⟩).of_liftN _).of_ofArgs
        exact hN μ hμ (hEN ▸ h) }
  have hnest : ∀ (mark : Name → Option Name) (Λ : Nesting Name decl.uniformScope),
      A₀.nest mark (Nesting.liftN ps₁.length (Nesting.liftN (decl.varying + 1) Λ)) =
        B.nest mark (Nesting.liftN ps₁.length (hpos.nesting (Nesting.liftN decl.varying Λ))) :=
    fun mark Λ => by
      rw [hA₀, Term.nest_substLevels,
        Term.nest_subst_of (Subst.Nests.liftN ps₁.length (@hNests _ Λ)), Term.nest_substLevels]
  have hplain : B.blockNest decl.names = A₀.nest (Nest.marks decl.names id) Nesting.plain := by
    have h := hnest (Nest.marks decl.names id) Nesting.plain
    rw [Nesting.liftN_plain_eq, Nesting.liftN_plain_eq, Nesting.liftN_plain_eq,
      hpos.nesting_plain, Nesting.liftN_plain_eq] at h
    exact h.symm
  exact ⟨m, hps, ρ₁, e₀, A₀, A₀', hΘ, hL₁, hIs', hBl, hplain, hnest, ⟨β', hA₀, hNests⟩, h₂, h₃, h₄⟩

/-- The result of a destructor of a codata type at an instance, lifted at the observation of a term
while the lifted type is the motive of the codata type, is the result of the same destructor of the
lifting, whatever the nesting of the result is: no position, the type itself or an instance that
holds it.
The lifting `ρ` of the arguments lifts no variable, and its block, the block `ℬ` of the formula, is
extended by this motive.
RFC: `\mathsf{inst}_{\uparrow}` -/
theorem TypeDeclaration.Lifts.observation_nested {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {S : List Nat} {nms : List Name}
    {body : decl.LiftingBody S nms} (hd : sig.Distinct) (hT : sig.HasCodataType D decl T)
    (hL : decl.Lifts sig D S body) {ρ : Lifting k Γ Γ}
    (hid : ∀ {a} (x : Var Γ a), ρ.ren x = x) (hρ : ∀ {a} (x : Var Γ a), ρ.motive x = none)
    {qs : List Quality} {ls : List (Level k)} {ms : List (Lifting.Result k)} {ps : List Grade}
    (hI : decl.AsMany qs ls ps) {nsA : List (Nest Name)} {as : InstanceArgs k Γ decl.uniformScope}
    {as' : InstanceArgs k Γ (decl.uniformScope.lifted S)}
    (has : InstanceArgs.Lifts sig v ρ nsA as S ms as')
    (hN : ∀ μ ∈ nsA, ¬ μ.Holds (Lifting.name D S))
    (bs : Args k Γ (List.replicate decl.varying ⟨.zero, .zero⟩)) (t : Term k Γ) {d : Name}
    {p q ς : Grade} {ps₁ : List Parameter} {Ξ : Scope} {Θ : Telescope decl.levels Ξ ps₁}
    {B : Term decl.levels (Ξ.extend ps₁.length)} {ψ : ResultOwnership Grade ps₁.length}
    (hpos : Destructors.Pos d p q ς (T.body hI.inst) Ξ Θ B ψ)
    {p' q' ς' : Grade} {ps₁' : List Parameter}
    {Ξ' : Scope} {Θ' : Telescope (decl.levels + S.length) Ξ' ps₁'}
    {B' : Term (decl.levels + S.length) (Ξ'.extend ps₁'.length)}
    {ψ' : ResultOwnership Grade ps₁'.length}
    (hpos' : Destructors.Pos d p' q' ς' (body (hI.lifting v has.length_eq).inst) Ξ' Θ' B' ψ')
    (o' : Name → (ps' : List Parameter) → Term k (Γ.extend ps'.length)) :
    ∃ (m : Lifting.Result k) (hps : ps₁' = ps₁.map (Parameter.scale (v.recursion * m.factor))),
      (hps ▸ (Θ'.substLevels ((ls ++ ms.map (·.level)).getFin
        (hI.length_lifted has.length_eq))).subst
          (hpos'.obsSubst o' (as'.withVarying (bs.snocVarying t)).toSubst) :
        Telescope k Γ (ps₁.map (Parameter.scale (v.recursion * m.factor)))) =
        ((Θ.substLevels hI.levelSubst).subst
          (hpos.obsSubstOf D qs ls ps (as.withVarying bs) t)).scale (v.recursion * m.factor) ∧
      Term.Lifts sig v ((ρ.set (Lifting.name D S)
          (hI.blockLifted D S nms body v has.length_eq (as.withVarying bs) as')).liftN ps₁.length)
        (B.nest (Nest.marks [D] fun _ => Lifting.name D S) (Nesting.liftN ps₁.length
          (hpos.nesting (Nesting.liftN decl.varying (Nesting.ofArgs nsA)))))
        (t.observation D qs ls ps (as.withVarying bs) d ps₁)
        ((B.substLevels hI.levelSubst).subst
          (Subst.liftN ps₁.length (hpos.obsSubstOf D qs ls ps (as.withVarying bs) t)))
        (((congrArg List.length hps).trans (List.length_map _)) ▸
          (B'.substLevels ((ls ++ ms.map (·.level)).getFin (hI.length_lifted has.length_eq))).subst
            (Subst.liftN ps₁'.length
              (hpos'.obsSubst o' (as'.withVarying (bs.snocVarying t)).toSubst))) m := by
  obtain ⟨m, hps, ρ₁, e₀, A₀, A₀', hΘ, hL₁, hIs, hBl, hplain, hnest, -, h₂, h₃, h₄⟩ :=
    hL.result_marked hd hT hid hρ hI has hN bs t hpos hpos' o'
  exact ⟨m, hps, hΘ, (hL₁.instantiate hplain (hIs.liftN ps₁.length) (hBl.liftN ps₁.length)).congr
    (hnest _ _) h₂ h₃ h₄⟩

/-- The result of a destructor at closed arguments, lifted while the lifted type is the motive of
the codata type, is that of the destructor of the lifting. -/
theorem TypeDeclaration.Lifts.observation_marked {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {S : List Nat} {nms : List Name}
    {body : decl.LiftingBody S nms} (hd : sig.Distinct) (hT : sig.HasCodataType D decl T)
    (hL : decl.Lifts sig D S body) {ρ : Lifting 0 [] []}
    {qs : List Quality} {ls : List (Level 0)} {ms : List (Lifting.Result 0)} {ps : List Grade}
    (hI : decl.AsMany qs ls ps) {nsA : List (Nest Name)} {as : InstanceArgs 0 [] decl.uniformScope}
    {as' : InstanceArgs 0 [] (decl.uniformScope.lifted S)}
    (has : InstanceArgs.Lifts sig v ρ nsA as S ms as')
    (hN : ∀ μ ∈ nsA, ¬ μ.Holds (Lifting.name D S))
    (bs : Args 0 [] (List.replicate decl.varying ⟨.zero, .zero⟩)) (t : Term 0 []) {d : Name}
    {p q ς : Grade} {ps₁ : List Parameter} {Ξ : Scope} {Θ : Telescope decl.levels Ξ ps₁}
    {B : Term decl.levels (Ξ.extend ps₁.length)} {ψ : ResultOwnership Grade ps₁.length}
    (hpos : Destructors.Pos d p q ς (T.body hI.inst) Ξ Θ B ψ)
    {p' q' ς' : Grade} {ps₁' : List Parameter}
    {Ξ' : Scope} {Θ' : Telescope (decl.levels + S.length) Ξ' ps₁'}
    {B' : Term (decl.levels + S.length) (Ξ'.extend ps₁'.length)}
    {ψ' : ResultOwnership Grade ps₁'.length}
    (hpos' : Destructors.Pos d p' q' ς' (body (hI.lifting v has.length_eq).inst) Ξ' Θ' B' ψ')
    (o' : Observations) :
    ∃ (m : Lifting.Result 0) (hps : ps₁' = ps₁.map (Parameter.scale (v.recursion * m.factor))),
      (hps ▸ (Θ'.substLevels ((ls ++ ms.map (·.level)).getFin
        (hI.length_lifted has.length_eq))).subst
          (hpos'.obsSubst o' (as'.withVarying (bs.snocVarying t)).toSubst) :
        Telescope 0 [] (ps₁.map (Parameter.scale (v.recursion * m.factor)))) =
        ((Θ.substLevels hI.levelSubst).subst
          (hpos.obsSubstOf D qs ls ps (as.withVarying bs) t)).scale (v.recursion * m.factor) ∧
      ∀ (ts : Args 0 [] ps₁) (ts' : Args 0 [] ps₁'), ts.terms = ts'.terms →
      Term.Lifts sig v (ρ.set (Lifting.name D S)
          (hI.blockLifted D S nms body v has.length_eq (as.withVarying bs) as'))
        (B.nest (Nest.marks [D] fun _ => Lifting.name D S) (Nesting.liftN ps₁.length
          (hpos.nesting (Nesting.liftN decl.varying (Nesting.ofArgs nsA)))))
        ((t.observation D qs ls ps (as.withVarying bs) d ps₁).subst ts.toSubst)
        ((B.substLevels hI.levelSubst).subst
          (Subst.append (hpos.obsSubstOf D qs ls ps (as.withVarying bs) t) ts.toSubst))
        ((B'.substLevels ((ls ++ ms.map (·.level)).getFin (hI.length_lifted has.length_eq))).subst
          (Subst.append (hpos'.obsSubst o' (as'.withVarying (bs.snocVarying t)).toSubst)
            ts'.toSubst)) m := by
  obtain ⟨m, hps, hΘ, hL₁⟩ := hL.observation_nested (Γ := []) hd hT (fun x => nomatch x)
    (fun x => nomatch x) hI has hN bs t hpos hpos' o'
  refine ⟨m, hps, hΘ, fun ts ts' hts => ?_⟩
  have h := hL₁.subst (Lifting.Substitutes.closedArgs _ ts)
  rw [Term.subst_append,
    Term.subst_toSubst_cast _ _ ts ts' hts, Term.subst_append] at h
  exact h

/-- `lifting_closed`, at a destructor that holds the type. -/
theorem Term.NestedResult.lifting_closed_marked {ρ : Lifting 0 [] []} {φ : BlockResults 0 []}
    {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} (hI : decl.AsMany qs ls ps) {S : List Nat}
    {ms : List (Lifting.Result 0)} {as' : InstanceArgs 0 [] (decl.uniformScope.lifted S)}
    {nms : List Name} {body : decl.LiftingBody S nms} (hms : ms.length = S.length)
    {as : InstanceArgs 0 [] decl.scope} {ns : List (Nest Name)} {d : Name} {p q ς : Grade}
    {ps₁ : List Parameter} {Ξ : Scope} {Θ : Telescope decl.levels Ξ ps₁}
    {B : Term decl.levels (Ξ.extend ps₁.length)} {ψ : ResultOwnership Grade ps₁.length}
    {hpos : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ}
    {g : Term 0 (((Scope.extend [] (decl.varyingParams.length + 1)).extend 0).extend ps₁.length)}
    (hN : Term.NestedResult sig v
      ((ρ.inBranches hI D (Lifting.name D S) (hI.lifted D nms body v hms).sort
        v.recursion as (decl.liftedInstanceAt (Lifting.name D S) (qs ++ [v.quality])
          (ls ++ ms.map (·.level)) (v.grades ps ms)
          (as'.rename (Ren.weakenN (decl.varyingParams.length + 1))))).liftN ps₁.length)
      ((φ.inBranches decl (Lifting.name D S) (hI.lifted D nms body v hms).sort
        v.recursion (decl.liftedInstanceAt (Lifting.name D S) (qs ++ [v.quality])
          (ls ++ ms.map (·.level)) (v.grades ps ms)
          (as'.rename (Ren.weakenN (decl.varyingParams.length + 1))))).weakenN ps₁.length)
      (B.nest (Nest.marks [D] fun _ => Lifting.name D S)
        (Nesting.liftN ps₁.length (hpos.nesting (Nesting.liftN decl.varying
          (Nesting.ofArgs (ns.drop decl.varying))))))
      ((B.substLevels hI.levelSubst).subst
        (Subst.liftN _ (hpos.obsSubstOf D qs ls ps (as.liftingBound decl) decl.liftingTop)))
      (decl.liftingTop.observation D qs ls ps (as.liftingBound decl) d ps₁) g)
    (hvn : ∀ μ ∈ ns.take decl.varying, μ = .plain) (t : Term 0 []) (ts : Args 0 [] ps₁) :
    Term.NestedResult sig v
      (ρ.set (Lifting.name D S) ((hI.blockLifted D S nms body v hms as as').positions
        (hI.lifted D nms body v hms).sort v.recursion))
      (φ.set (Lifting.name D S) decl.varying (Term.emptyPosition (hI.lifted D nms body v hms).sort
        v.recursion Grade.linearLinear (decl.liftedInstanceAt (Lifting.name D S) (qs ++ [v.quality])
          (ls ++ ms.map (·.level)) (v.grades ps ms) as')))
      (B.nest (Nest.marks [D] fun _ => Lifting.name D S)
        (Nesting.liftN ps₁.length (hpos.nesting (Nesting.ofArgs ns))))
      ((B.substLevels hI.levelSubst).subst
        (Subst.append (hpos.obsSubstOf D qs ls ps as t) ts.toSubst))
      ((t.observation D qs ls ps as d ps₁).subst ts.toSubst)
      ((g.subst (Subst.liftN ps₁.length ((as.varying decl.varying).snocVarying t).toSubst)).subst
        ts.toSubst) := by
  let bs := (as.varying decl.varying).snocVarying t
  let κ := (hI.lifted D nms body v hms).sort
  have hs := (Lifting.Substitutes.closedArgs ρ bs).set (Lifting.name D S)
    ((hI.liftedMotive D κ.level (as.liftingBound decl)
      (decl.liftedInstanceAt (Lifting.name D S) (qs ++ [v.quality])
          (ls ++ ms.map (·.level)) (v.grades ps ms)
          (as'.rename (Ren.weakenN (decl.varyingParams.length + 1))))).positions κ v.recursion)
  rw [TypeDeclaration.AsMany.liftedMotive_subst] at hs
  have hT : (decl.liftedInstanceAt (Lifting.name D S) (qs ++ [v.quality])
      (ls ++ ms.map (·.level)) (v.grades ps ms)
      (as'.rename (Ren.weakenN (decl.varyingParams.length + 1)))).subst
        (Subst.lift (Subst.liftN _ bs.toSubst)) =
      decl.liftedInstanceAt (Lifting.name D S) (qs ++ [v.quality])
        (ls ++ ms.map (·.level)) (v.grades ps ms) as' := by
    refine (TypeDeclaration.liftedInstanceAt_subst ..).trans (congrArg _ ?_)
    rw [InstanceArgs.subst_rename_of (θ' := fun {_} (y : Var [] _) => nomatch y)
        (fun (x : Var [] _) => nomatch x),
      InstanceArgs.subst_id_of (fun (x : Var [] _) => nomatch x)]
  erw [hT, InstanceArgs.liftingBound_subst_snocVarying] at hs
  have h := (hN.subst (hs.liftN ps₁.length)).subst (Lifting.Substitutes.closedArgs _ ts)
  erw [Term.observation_subst,
    Term.subst_subst_of (Subst.liftN_subst_of ps₁.length
      (hpos.obsSubstOf_subst bs.toSubst D qs ls ps (as.liftingBound decl) decl.liftingTop)),
    InstanceArgs.liftingBound_subst_snocVarying, TypeDeclaration.liftingTop_subst_snocVarying,
    Term.subst_append (hpos.obsSubstOf D qs ls ps as t) ts.toSubst,
    ← Nesting.ofArgs_eq_liftN_drop decl.varying ns hvn] at h
  have hφ : (BlockResults.subst (Subst.liftN ps₁.length bs.toSubst)
      ((φ.inBranches decl (Lifting.name D S) κ v.recursion
        (decl.liftedInstanceAt (Lifting.name D S) (qs ++ [v.quality])
          (ls ++ ms.map (·.level)) (v.grades ps ms)
          (as'.rename (Ren.weakenN (decl.varyingParams.length + 1))))).weakenN ps₁.length)).subst
        ts.toSubst = φ.set (Lifting.name D S) decl.varying (Term.emptyPosition κ
          v.recursion Grade.linearLinear (decl.liftedInstanceAt (Lifting.name D S)
            (qs ++ [v.quality]) (ls ++ ms.map (·.level)) (v.grades ps ms) as')) := by
    rw [BlockResults.weakenN_subst]
    erw [BlockResults.weakenN_subst_closed ts]
    unfold BlockResults.inBranches
    rw [BlockResults.set_subst]
    erw [BlockResults.weakenN_subst_closed bs, Term.emptyPosition_subst, hT]
  erw [hφ] at h
  exact h

theorem Term.NestedResult.inv_direct_of {k : Nat} {Γ : Scope}
    {ρ : Lifting k Γ Γ} {ℱ : BlockResults k Γ} {E : Name} {A t e : Term k Γ}
    (h : Term.NestedResult sig v ρ ℱ (.direct E) A t e) {n : Nat}
    {r : Term k ((Γ.extend (List.replicate n (⟨.zero, .zero⟩ : Parameter)).length).extend 1)}
    (hr : ℱ E = ⟨n, r⟩) :
    ∃ (Δ : Scope) (D : Name) (qs : List Quality) (ls : List (Level k)) (ps : List Grade)
      (as : InstanceArgs k Γ (Δ.extend n)),
      A = .inst D qs ls ps as ∧ e = r.motiveAt (as.varying n) t := by
  have h' := h.inv_direct
  rw [hr] at h'
  exact h'

/-- The motive of `D` in its lifting, at arguments that vary and a term. -/
theorem TypeDeclaration.liftedInstanceAt_motiveAt {decl : TypeDeclaration} (N : Name)
    (qs : List Quality) (ls : List (Level 0)) (ps : List Grade) {Δ' : Scope}
    (as' : InstanceArgs 0 [] Δ') (bs : Args 0 [] decl.varyingParams) (t : Term 0 []) :
    (decl.liftedInstanceAt N qs ls ps as').motiveAt bs t =
      .inst N qs ls ps (as'.withVarying (bs.snocVarying t)) := by
  rw [Term.motiveAt, Term.instantiate_eq_subst₀, TypeDeclaration.liftedInstanceAt]
  simp only [Term.subst₀]
  congr 1
  refine (InstanceArgs.subst₀_subst₀_of (fun _ => rfl) _).trans ?_
  refine (InstanceArgs.withVarying_subst₀ _ _ _).trans ?_
  refine congr (congrArg InstanceArgs.withVarying ?_) ((Args.snocVarying_subst₀ _ _ _).trans ?_)
  · exact (InstanceArgs.subst₀_rename_of (σ' := fun x => .var x)
      (fun (x : Var [] _) => nomatch x) _).trans (InstanceArgs.subst₀_id_of (fun _ => rfl) _)
  · refine congr (congrArg Args.snocVarying ?_) ?_
    · exact (Args.subst₀_rename_of (α := Ren.weaken) (σ' := fun y => bs.toSubst₀ y)
        (fun _ => rfl) _).trans (Args.bound_toSubst₀ bs)
    · show (t.rename (Ren.weakenN _)).subst₀ bs.toSubst₀ = t
      refine (Term.subst₀_rename_of (α := Ren.weakenN _) (σ' := fun y => .var y)
        (fun y => Args.toSubst₀_weakenN bs y) t).trans ?_
      exact Term.subst₀_id t

theorem Term.NestedResult.motive_inst {decl : TypeDeclaration} {D : Name} {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} (hI : decl.AsMany qs ls ps) {S : List Nat}
    {nms : List Name} {body : decl.LiftingBody S nms}
    {ms : List (Lifting.Result 0)} (hm : ms.length = S.length) {as : InstanceArgs 0 [] decl.scope}
    {as' : InstanceArgs 0 [] (decl.uniformScope.lifted S)} {ρ ρ' : Lifting 0 [] []}
    {φ : BlockResults 0 []} {κ : Universe 0} {r χ : Grade} {B₁ s₁ e₁ A₁' : Term 0 []}
    {m₁ : Lifting.Result 0}
    (h₁ : Term.NestedResult sig v ρ (φ.set (Lifting.name D S) decl.varying
      (Term.emptyPosition κ r χ (decl.liftedInstanceAt (Lifting.name D S) (qs ++ [v.quality])
        (ls ++ ms.map (·.level)) (v.grades ps ms) as'))) (.direct (Lifting.name D S)) B₁ s₁ e₁)
    (hL : Term.Lifts sig v (ρ'.set (Lifting.name D S) (hI.blockLifted D S nms body v hm as as'))
      (.direct (Lifting.name D S)) s₁ B₁ A₁' m₁) :
    ∃ (Δ : Scope) (D₁ : Name) (qs₁ : List Quality) (ls₁ : List (Level 0)) (ps₁ : List Grade)
      (cs : InstanceArgs 0 [] (Δ.extend decl.varying)), B₁ = .inst D₁ qs₁ ls₁ ps₁ cs ∧
      A₁' = .inst (Lifting.name D S) (qs ++ [v.quality]) (ls ++ ms.map (·.level)) (v.grades ps ms)
        (as'.withVarying ((cs.varying decl.varying).snocVarying s₁)) ∧
      ∃ (κ : Universe 0) (r χ : Grade) (X : Term 0 []), e₁ = Term.emptyPosition κ r χ X := by
  obtain ⟨Δ, D₁, qs₁, ls₁, ps₁, cs, rfl, rfl⟩ := h₁.inv_direct_of (ite_eq_left rfl)
  refine ⟨Δ, D₁, qs₁, ls₁, ps₁, cs, rfl, ?_, ?_⟩
  · obtain ⟨rfl, -⟩ := hL.direct_inv (b := hI.blockLifted D S nms body v hm as as')
      (ite_eq_left rfl) rfl
    rw [Args.rename_id_of (fun (x : Var [] _) => nomatch x)]
    exact TypeDeclaration.liftedInstanceAt_motiveAt ..
  · exact ⟨_, _, _, _, Term.emptyPosition_motiveAt _ _ _ _ _ _⟩

/-- A position whose state is empty is resumed to the corecursor of its type. -/
theorem Term.observed_empty (hpre : sig.HasPrelude) {N : Name} {r r₀ χ χ₀ : Grade}
    {qs : List Quality} {ls : List (Level 0)} {ps : List Grade} {N' : Name}
    {qs' : List Quality} {ls' : List (Level 0)} {ps' : List Grade} {Δ : Scope} {n m : Nat}
      (hm : m = n)
    (as : InstanceArgs 0 [] (Δ.extend n)) {gs : DestructorBranches 0 []} {κ κ₀ : Universe 0}
    (hκ : κ.quality = .type) {X x w : Term 0 []}
    (hx : Term.Alike sig ι x (Term.emptyPosition κ₀ r₀ χ₀ X))
    (hw : Term.Alike sig ι w (Term.observed [N] (some N) r qs ls ps (.inst N' qs' ls' ps' as)
      (.cons m .nil [] .nil) gs κ χ x)) :
    Computesι sig ι w (.corec r N qs ls ps as .nil (.cons m .nil [] .nil) gs) := by
  subst hm
  refine (hw _).2 ?_
  have hc : Computesι sig ι x (Term.emptyPosition κ₀ r₀ χ₀ X) :=
    (hx _).2 (Whnf.ctor ..).computes
  have hst : (States.cons m .nil [] .nil : States 0 []).stateOf [N] N =
      some ⟨m, [], .nil, []⟩ := by
    simp [States.stateOf, States.get]; rfl
  have hT : (Telescope.nil : Telescope 0 (Scope.extend [] m) []).instantiateTerms
      (as.varyingTerms m .nil) = some .nil := by
    have h : ∀ j, j = (List.replicate m (⟨.zero, .zero⟩ : Parameter)).length →
        (Telescope.nil : Telescope 0 (Scope.extend [] j) []).instantiateTerms
          (as.varying m).terms = some .nil := by
      rintro _ rfl
      exact Telescope.instantiateTerms_terms (Γ := []) .nil (as.varying m)
    rw [InstanceArgs.varyingTerms_eq]
    exact h m List.length_replicate.symm
  simp only [Term.observed, hst]
  rw [hT]
  refine ⟨RedStar.resume_next hpre hc.1 .nil ?_ hκ, Whnf.corec ..⟩
  show Term.Packs sig ι (.ctor "Unit" [] [.zero] [] .nil "mk" .nil) .nil
  rw [Term.Packs.eq_1]; exact ⟨_, _, _, _, _, (Whnf.ctor ..).computes⟩

end Sic.Core
