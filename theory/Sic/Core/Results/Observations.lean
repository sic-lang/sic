module

public import Sic.Core.Lifting.Observations
public import Sic.Core.Results
import Sic.Core.Results.Agreement
import Sic.Core.Results.Branches
import Sic.Core.Substitution.Nesting
import Sic.Core.Syntax.Signature

/-!
# Results of the Destructors of a Lifting

This module states that the result of a destructor of the lifting of a codata type of annex 13 of
RFC 36, at an instance of the lifting, is the result of the destructor that it lifts, lifted at the
observation of a term by this destructor, at every nesting of this result.
The result is lifted while the lifted type is the motive of the codata type, as in the branches of
the corecursors of the lifting: at this mark, a recursive or nested destructor of the type has
positions, which the result of the same destructor of the lifting has at the lifted type.

ADE have no declared types, and no liftings.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {k : Nat} {Γ : Scope} {sig : Signature} {v : Lifting.Variables}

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

end Sic.Core
