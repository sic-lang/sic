module

public import Sic.Core.Shape.Results.Substitution
public import Sic.Core.Soundness.Recursors.Nested.Marked
import Sic.Core.Lifting.Functionality
import Sic.Core.Shape.Results.Block
import Sic.Core.Soundness.Substitution

/-!
# Shapes of the Results of a Lifting at Its Own Mark

This module states the shape of the result of a destructor of a codata type while the lifted type
stands for the motive of the codata type, as run time reads it below the closure of the lifting.
The lifted type then has the shape `self`, which the shape of the lifting gives the type itself, so
that the result has the shape that the shape of the lifting gives the same destructor.

ADE have no declared types, no liftings and no resumptions.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {sig : Signature} {v : Lifting.Variables} {lookup : Shape.Lookup}
  {block : Name → Option Shape.Motive}

/-- The shapes `block` with the shape `self` at the type `N`, which stands for the motive of a
lifting while the shapes of the results of its destructors are read. -/
def Shape.setSelf (block : Name → Option Shape.Motive) (N : Name) : Name → Option Shape.Motive :=
  fun E => if E = N then some ⟨.self, .unrestrictedUnrestricted, .linearLinear⟩ else block E

theorem Shape.setSelf_self (block : Name → Option Shape.Motive) (N : Name) :
    Shape.setSelf block N N = some ⟨.self, .unrestrictedUnrestricted, .linearLinear⟩ :=
  ite_eq_left rfl

theorem Shape.setSelf_of_ne {block : Name → Option Shape.Motive} {N E : Name} (h : E ≠ N) :
    Shape.setSelf block N E = block E :=
  ite_eq_right h

/-- The motive of a type in its lifting has the shape `self`. -/
theorem TypeDeclaration.AsMany.blockShapes_blockLifted {ρ : Lifting 0 [] []}
    (hb : ρ.BlockShapes block) {decl : TypeDeclaration} {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} (hI : decl.AsMany qs ls ps) (D : Name) (S : List Nat)
    (nms : List Name) (body : decl.LiftingBody S nms) (v : Lifting.Variables)
    {ms : List (Lifting.Result 0)} (hm : ms.length = S.length) (as : InstanceArgs 0 [] decl.scope)
    (as' : InstanceArgs 0 [] (decl.uniformScope.lifted S)) :
    (ρ.set (Lifting.name D S) (hI.blockLifted D S nms body v hm as as')).BlockShapes
      (Shape.setSelf block (Lifting.name D S)) := fun E b hE => by
  unfold Lifting.set at hE
  unfold Shape.setSelf
  dsimp only at hE
  split at hE
  · next h =>
    cases hE
    rw [ite_eq_left h]
    exact ⟨_, rfl⟩
  · next h =>
    rw [ite_eq_right h]
    exact hb E b hE

/-- The result of a destructor of a codata type at a closed instance, whose lifted type stands for
the motive of the codata type, has the shape that the shape of the lifting gives the same
destructor. -/
theorem TypeDeclaration.Lifts.shape_marked {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {S : List Nat} {nms : List Name}
    {body : decl.LiftingBody S nms} (hd : sig.Distinct) (hT : sig.HasCodataType D decl T)
    (hL : decl.Lifts sig D S body) {ρ : Lifting 0 [] []}
    {qs : List Quality} {ls : List (Level 0)} {ms : List (Lifting.Result 0)} {ps : List Grade}
    (hI : decl.AsMany qs ls ps) {nsA : List (Nest Name)} {as : InstanceArgs 0 [] decl.uniformScope}
    {as' : InstanceArgs 0 [] (decl.uniformScope.lifted S)}
    (has : InstanceArgs.Lifts sig v ρ nsA as S ms as')
    (hN : ∀ μ ∈ nsA, ¬ μ.Holds (Lifting.name D S))
    (bs : Args 0 [] (List.replicate decl.varying ⟨.zero, .zero⟩)) (t : Term 0 [])
    {ms' : List Shape.Motive}
    (hms : as.shapes v lookup block Nesting.plain nsA = some (S.zip ms')) {d : Name}
    {p q ς : Grade} {ps₁ : List Parameter} {Ξ : Scope} {Θ : Telescope decl.levels Ξ ps₁}
    {B : Term decl.levels (Ξ.extend ps₁.length)} {ψ : ResultOwnership Grade ps₁.length}
    (hpos : Destructors.Pos d p q ς (T.body hI.inst) Ξ Θ B ψ)
    {p' q' ς' : Grade} {ps₁' : List Parameter}
    {Ξ' : Scope} {Θ' : Telescope (decl.levels + S.length) Ξ' ps₁'}
    {B' : Term (decl.levels + S.length) (Ξ'.extend ps₁'.length)}
    {ψ' : ResultOwnership Grade ps₁'.length}
    (hpos' : Destructors.Pos d p' q' ς' (body (hI.lifting v has.length_eq).inst) Ξ' Θ' B' ψ')
    (ts : Args 0 [] ps₁)
    (hex : ∀ {Ξ' Ξ : Scope} {ρ₀ : Lifting 0 Ξ' Ξ} {n₀ : Nest Name} {e₀ : Term 0 Ξ'}
      {B₀ : Term 0 Ξ} {B₀' : Term 0 Ξ'} {m₀ : Lifting.Result 0},
      Term.Lifts sig v ρ₀ n₀ e₀ B₀ B₀' m₀ → ∀ {ν₀ : Nesting Shape.Motive Ξ}, ρ₀.Shapes @ν₀ →
        ρ₀.BlockShapes (Shape.setSelf block (Lifting.name D S)) →
          ∃ m₁, B₀.shape v lookup (Shape.setSelf block (Lifting.name D S)) @ν₀ n₀ = some m₁)
    (hb : ρ.BlockShapes block) :
    ((B.substLevels hI.levelSubst).subst
        (Subst.append (hpos.obsSubstOf D qs ls ps (as.withVarying bs) t) ts.toSubst)).shape v lookup
        (Shape.setSelf block (Lifting.name D S)) Nesting.plain
        (B.nest (Nest.marks [D] fun _ => Lifting.name D S) (Nesting.liftN ps₁.length
          (hpos.nesting (Nesting.liftN decl.varying (Nesting.ofArgs nsA))))) =
      B.shape v lookup (Shape.selfBlock D) (Nesting.liftN ps₁.length
        (hpos.nesting (Nesting.liftN decl.varying (Shape.motives (S.zip ms')))))
          (B.blockNest decl.names) := by
  let N := Lifting.name D S
  have hρ : ∀ (b : Lifting.BlockMotive 0 [] []) {a} (x : Var [] a), (ρ.set N b).motive x = none :=
    fun _ _ x => nomatch x
  have h₀ : ∀ (a : Scope.Entry) (x : Var [] a), (Nesting.plain : Nesting Shape.Motive []) x =
      .plain := fun _ _ => rfl
  obtain ⟨_, _, ρ₁, e₀, A₀, A₀', -, hL₁, hIs, hBl, hplain, hnest, ⟨β, hA₀, hNe⟩, h₂, h₃, h₄⟩ :=
    hL.result_marked hd hT hI has hN bs t hpos hpos' (fun _ _ => .sort ⟨.prop, .zero⟩)
  have hLo := (hL₁.instantiate hplain (hIs.liftN ps₁.length) (hBl.liftN ps₁.length)).congr
    (hnest _ _) h₂ h₃ h₄
  have hms₂ : as.shapes v lookup (Shape.setSelf block N) Nesting.plain nsA = some (S.zip ms') :=
    (InstanceArgs.shapes_agree (fun E ⟨μ, hμ, hE⟩ =>
      Shape.setSelf_of_ne (N := N) (E := E) fun h =>
        hN μ hμ ((show E = Lifting.name D S from h) ▸ hE)) as).trans hms
  rw [← Term.subst_append, hLo.shape_subst (Lifting.liftN_motive_eq_none (hρ _) _) ts.toSubst
    (νs := Nesting.liftN ps₁.length Nesting.plain) (Nesting.liftN_plain _ h₀) h₀, ← h₃, ← hnest]
  refine (TypeDeclaration.shape_of_instantiates (block₀ := Shape.selfBlock D) hL₁ hplain hIs hBl
    (fun E E₁ E₂ h₁ h₂ => ?_) hms₂ hex
    (hI.blockShapes_blockLifted hb D S nms body v has.length_eq _ as')).trans ?_
  · unfold Nest.marks at h₁ h₂
    split at h₁ <;> cases h₁
    split at h₂ <;> cases h₂
    next h =>
    cases List.mem_singleton.1 h
    exact (Shape.setSelf_self _ _).trans (ite_eq_left rfl).symm
  · rw [hA₀, Term.shape_substLevels, Term.shape_subst_of (Subst.Nests.liftN ps₁.length (@hNe _ _)),
      Term.shape_substLevels]

end Sic.Core
