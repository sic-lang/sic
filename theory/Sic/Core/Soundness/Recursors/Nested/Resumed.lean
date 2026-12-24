module

public import Sic.Core.Lifting.Agreement
public import Sic.Core.Lifting.Nesting.Lifted
public import Sic.Core.Meaning.Levels.Liftings
public import Sic.Core.Soundness.Nesting.Positions.Same
public import Sic.Core.Soundness.Recursors.Nested.Observed
import Sic.Core.Lifting.Functionality
import Sic.Core.Lifting.Observations
import Sic.Core.Meaning.Equality.Nesting
import Sic.Core.Meaning.Levels
import Sic.Core.Meaning.Levels.Results
import Sic.Core.Meaning.Uniqueness.Per
import Sic.Core.Nesting.Marks
import Sic.Core.Results.Agreement
import Sic.Core.Soundness.Closed
import Sic.Core.Soundness.Corecursors.CodataMaps
import Sic.Core.Soundness.Levels
import Sic.Core.Soundness.Nesting.Positions
import Sic.Core.Soundness.Substitution
import Sic.Core.Substitution.Heads
import Sic.Core.Substitution.Nesting
import Sic.Core.Syntax.Signature

/-!
# Resumptions of the Recursive Results of a Nested Field

This module states that the recursive results of two terms of a field nested below a codata type,
which the equality of the type of the field relates, resume to equal terms of the type of the field
lifted, when those of the terms at its positions do.

A nested destructor of a codata type gives a value of an instance of another codata type.
The corecursors of the lifting of the first type compute the recursive results of such a value at
the type itself, and then resume them: each position holds a state, which the resumption replaces
by the corecursor at this state.
The two results resumed are related by coinduction on the positions of the type lifted.
A resumption reads its types too, the lifted types of the two terms, which have the same positions
at equal values.

At a codata type whose destructors have no recursive nor nested results, the results are
corecursors of its lifting.
A destructor whose result has a position after the lifting of the outer type relates the
resumptions of its results, and another relates its results themselves, whose types no resumption
changes.
A resumption at the instance adds its own positions to those of the destructors, so that the
hypotheses at the destructors hold for every resumption that extends the one at the instance.

ADE have no declared types, no recursive results of this form and no resumptions.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading
open Sic.Math (IsPer)

variable {sig : Signature} {ι : Interpretation} {v : Lifting.Variables}

/-- The lifting of the result of a destructor at closed arguments, read at any observations. -/
theorem TypeDeclaration.Lifts.observation_closed {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {S : List Nat} {nms : List Name}
    {body : decl.LiftingBody S nms} (hd : sig.Distinct) (hT : sig.HasCodataType D decl T)
    (hL : decl.Lifts sig D S body) {ρ : Lifting 0 [] []}
    {qs : List Quality} {ls : List (Level 0)} {ms : List (Lifting.Result 0)} {ps : List Grade}
    (hI : decl.AsMany qs ls ps) {nsA : List (Nest Name)} {as : InstanceArgs 0 [] decl.uniformScope}
    {as' : InstanceArgs 0 [] (decl.uniformScope.lifted S)}
    (has : InstanceArgs.Lifts sig v ρ nsA as S ms as')
    (bs : Args 0 [] (List.replicate decl.varying ⟨.zero, .zero⟩)) (t : Term 0 []) {d : Name}
    {p q ς : Grade} {ps₁ : List Parameter} {Ξ : Scope} {Θ : Telescope decl.levels Ξ ps₁}
    {B : Term decl.levels (Ξ.extend ps₁.length)} {ψ : ResultOwnership Grade ps₁.length}
    (hpos : Destructors.Pos d p q ς (T.body hI.inst) Ξ Θ B ψ)
    (hP : B.blockNest decl.names = .plain) {p' q' ς' : Grade} {ps₁' : List Parameter}
    {Ξ' : Scope} {Θ' : Telescope (decl.levels + S.length) Ξ' ps₁'}
    {B' : Term (decl.levels + S.length) (Ξ'.extend ps₁'.length)}
    {ψ' : ResultOwnership Grade ps₁'.length}
    (hpos' : Destructors.Pos d p' q' ς' (body (hI.lifting v has.length_eq).inst) Ξ' Θ' B' ψ')
    {ts : Args 0 [] ps₁} {ts' : Args 0 [] ps₁'} (hts : ts.terms = ts'.terms) (o' : Observations) :
    ∃ m, Term.Lifts sig v ρ
      (B.nest (fun _ => none) (Nesting.liftN ps₁.length (hpos.nesting (Nesting.liftN decl.varying
        (Nesting.ofArgs nsA)))))
      ((t.observation D qs ls ps (as.withVarying bs) d ps₁).subst ts.toSubst)
      ((B.substLevels hI.levelSubst).subst
        (Subst.append (hpos.obsSubstOf D qs ls ps (as.withVarying bs) t) ts.toSubst))
      ((B'.substLevels ((ls ++ ms.map (·.level)).getFin (hI.length_lifted has.length_eq))).subst
        (Subst.append (hpos'.obsSubst o' (as'.withVarying (bs.snocVarying t)).toSubst)
          ts'.toSubst)) m := by
  have hid : ∀ {a} (x : Var [] a), ρ.ren x = x := fun x => nomatch x
  obtain ⟨mr, hps, -, h⟩ := hL.observation (v := v) hd hT (ρ := ρ) (fun x => nomatch x) hI has bs t
    hpos hP hpos' o'
  rw (transparency := .default) [Term.rename_id_of hid t, Args.rename_id_of hid bs] at h
  have h := h.subst (Lifting.Substitutes.closedArgs ρ ts)
  rw [Term.rename_id_of (Ren.liftN_id_of _ hid), Term.subst_append,
    Term.subst_toSubst_cast _ _ ts ts' hts, Term.subst_append] at h
  exact ⟨mr, h⟩

/-- The liftings `τ₁` and `τ₂` give the types of two results, whose liftings are `ρ₁` and `ρ₂`: all
give the results of a type of the block the same levels, factor and ownership, and the types have
the motives of the results at the positions that `f` does not resume. -/
structure Lifting.TypesOf {β : Type} (f : Name → Option β) (ρ₁ ρ₂ τ₁ τ₂ : Lifting 0 [] []) :
    Prop where
  /-- The liftings of the two results give the types of the block the same results. -/
  results : ρ₁.SameBlockResults ρ₂
  /-- The liftings of the first type and of the second result give them the same results. -/
  left : τ₁.SameBlockResults ρ₂
  /-- The liftings of the two types give them the same results. -/
  types : τ₁.SameBlockResults τ₂
  /-- The lifting of the first type has the motives of the first result where `f` is none. -/
  agree : Lifting.AgreesOn (fun D => f D = none) τ₁ ρ₁

theorem Lifting.TypesOf.none {β : Type} {f : Name → Option β} {ρ₁ ρ₂ τ₁ τ₂ : Lifting 0 [] []}
    (hτ : Lifting.TypesOf f ρ₁ ρ₂ τ₁ τ₂) :
    Lifting.TypesOf (fun _ => (none : Option Empty)) ρ₁ ρ₂ ρ₁ ρ₂ :=
  ⟨hτ.results, hτ.results, hτ.results, rfl, fun _ => rfl, fun _ _ => rfl⟩

theorem Lifting.TypesOf.map {β γ : Type} {f : Name → Option β} {ρ₁ ρ₂ τ₁ τ₂ : Lifting 0 [] []}
    (h : Lifting.TypesOf f ρ₁ ρ₂ τ₁ τ₂) (g : β → γ) :
    Lifting.TypesOf (fun D => (f D).map g) ρ₁ ρ₂ τ₁ τ₂ :=
  ⟨h.results, h.left, h.types, h.agree.mono fun _ h => Option.map_eq_none_iff.1 h⟩

theorem InstanceArgs.Lifts.scope_lifted {ρ : Lifting 0 [] []}
    (hρ : ∀ {a} (x : Var [] a), ρ.motive x = none) {decl : TypeDeclaration} {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} (hI : decl.AsMany qs ls ps) {ns : List (Nest Name)}
    {as : InstanceArgs 0 [] decl.uniformScope} {S : List Nat} {ms : List (Lifting.Result 0)}
    {Δ' : Scope} {as' : InstanceArgs 0 [] Δ'} (has : InstanceArgs.Lifts sig v ρ ns as S ms as') :
    Δ' = decl.uniformScope.lifted S :=
  (has.instantiates hρ S
    (fun i => (decl.liftingMotive S (hI.toAsMany.lifting v has.length_eq).inst i).substLevels
      ((ls ++ ms.map (·.level)).getFin (hI.length_lifted has.length_eq)))
    (fun _ _ => Iff.rfl)
    (fun j h₁ h₂ => TypeDeclaration.liftingMotive_inst has.nodup hI has.length_eq j h₁ h₂)).1

/-! ## Recursive Results Resumed at an Instance

The results of two terms resume to equal terms of the type lifted when the results of their
observations do. -/

/-- The recursive results of the terms `t₁` and `t₂`, of types `A₁` and `A₂` of nesting `ν`, resume
to equal terms of the type `A₁` lifted, where the positions of the types that `f` marks are resumed
by `a₁` and `a₂`.
The liftings `ρ₁` and `ρ₂` are those of the results, and `τ₁` and `τ₂` give the types lifted.
The types lifted have the same positions, which `X₁` relates for two forms of the first type and
`X₂` for a form of each. -/
def ResultResumedAt (sig : Signature) (ι : Interpretation) (v : Lifting.Variables)
    (ρ₁ ρ₂ τ₁ τ₂ : Lifting 0 [] []) (φ₁ φ₂ : BlockResults 0 []) {β : Type} (f : Name → Option β)
    (a₁ a₂ : ResumeAction β) (R : β → NestLeaf) (X₁ X₂ : β → Term 0 [] → Term 0 [] → Prop)
    (ν : Nest Name) (A₁ A₂ t₁ t₂ : Term 0 []) : Prop :=
  ∀ (e₁ e₂ A₁' A₂' : Term 0 []) (m₁ m₂ : Lifting.Result 0),
    Term.NestedResult sig v ρ₁ φ₁ ν A₁ t₁ e₁ → Term.NestedResult sig v ρ₂ φ₂ ν A₂ t₂ e₂ →
    Term.Lifts sig v τ₁ ν t₁ A₁ A₁' m₁ → Term.Lifts sig v τ₂ ν t₂ A₂ A₂' m₂ →
    (∀ B₁ B₂, Term.LevelEquiv A₁' B₁ → Term.LevelEquiv A₁' B₂ →
      SamePositions sig ι true X₁ (ν.lifted f) B₁ B₂) ∧
    (∀ B₁ B₂, Term.LevelEquiv A₁' B₁ → Term.LevelEquiv A₂' B₂ →
      SamePositions sig ι false X₂ (ν.lifted f) B₁ B₂) ∧
    ∀ ⦃k k' : Prop⦄ ⦃q q₂ : β → Nest Name⦄ ⦃n : Nat⦄ ⦃s : Quality⦄ ⦃F : TermRel⦄
      (w₁ w₂ : Term 0 []),
      NestRel sig ι n (fun m _ => levelRel sig ι m) s ((ν.lifted f).map R) A₁' F →
      Res sig ι k true q a₁ (ν.lifted f) A₁' e₁ w₁ →
      Res sig ι k' false q₂ a₂ (ν.lifted f) A₁' e₂ w₂ → F w₁ w₂

theorem ResultResumedAt.inst (hd : sig.Distinct) (hord : sig.LiftsInOrder) (hvq : v.quality = .type)
    {ρ₁ ρ₂ τ₁ τ₂ : Lifting 0 [] []} {φ₁ φ₂ : BlockResults 0 []} {n : Nat}
    {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) {qs : List Quality} {ls ls₂ : List (Level 0)}
    {ps : List Grade} (hI : decl.AsMany qs ls ps) (hI₂ : decl.AsMany qs ls₂ ps)
    (hls : Level.ListEquiv ls ls₂)
    (hpl : (T.body hI.inst).Plain decl.names)
    {as₁ as₂ : InstanceArgs 0 [] decl.uniformScope}
    (hadm : decl.constraint hI.inst) {ns : List (Nest Name)}
    (hh : as₁.SameHeads Level.ListEquiv (ns.drop decl.varying) as₂)
    {bs₁ bs₂ : Args 0 [] decl.varyingParams} {t₁ t₂ : Term 0 []}
    {β : Type} {f : Name → Option β} (hτ : Lifting.TypesOf f ρ₁ ρ₂ τ₁ τ₂)
    {a₁ a₂ : ResumeAction β} (ha₁ : a₁.Closed sig ι) (ha₂ : a₂.Closed sig ι) {R : β → NestLeaf}
    {X₁ X₂ : β → Term 0 [] → Term 0 [] → Prop} (hf : (Nest.inst ns).lifted f ≠ .plain)
    (horacle : ∀ (Z₁ Z₂ : ResumeAction Name), Z₁.Closed sig ι → Z₂.Closed sig ι →
      ∀ (X : Name → NestLeaf) (Y₁ Y₂ : Name → Term 0 [] → Term 0 [] → Prop) (d : Name)
        (p q ς : Grade) (ps₁ : List Parameter) (Ξ : Scope) (Θ : Telescope decl.levels Ξ ps₁)
      (B : Term decl.levels (Ξ.extend ps₁.length)) (ψ : ResultOwnership Grade ps₁.length)
      (hpos : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ),
      ∃ SΘ, TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain)
          ((Θ.substLevels hI.levelSubst).subst
            (hpos.obsSubstOf D qs ls ps (as₁.withVarying bs₁) t₁)) SΘ ∧
        ∀ ts us : Args 0 [] ps₁, SΘ ts.terms us.terms → ∀ νB, νB = B.nest (fun _ => none)
            (Nesting.liftN ps₁.length (hpos.nesting (Nesting.ofArgs ns))) →
          (νB.lifted f = .plain → ResultSoundAt sig ι v ρ₁ ρ₂ φ₁ φ₂ νB
              ((B.substLevels hI.levelSubst).subst
                (Subst.append (hpos.obsSubstOf D qs ls ps (as₁.withVarying bs₁) t₁) ts.toSubst))
              ((B.substLevels hI₂.levelSubst).subst
                (Subst.append (hpos.obsSubstOf D qs ls₂ ps (as₂.withVarying bs₂) t₂) us.toSubst))
              ((t₁.observation D qs ls ps (as₁.withVarying bs₁) d ps₁).subst ts.toSubst)
              ((t₂.observation D qs ls₂ ps (as₂.withVarying bs₂) d ps₁).subst us.toSubst)) ∧
          (νB.lifted f ≠ .plain →
            ResultResumedAt sig ι v ρ₁ ρ₂ τ₁ τ₂ φ₁ φ₂ (fun D => (f D).map .inl)
              (Sum.elim a₁ Z₁) (Sum.elim a₂ Z₂) (Sum.elim R X) (Sum.elim X₁ Y₁) (Sum.elim X₂ Y₂) νB
              ((B.substLevels hI.levelSubst).subst
                (Subst.append (hpos.obsSubstOf D qs ls ps (as₁.withVarying bs₁) t₁) ts.toSubst))
              ((B.substLevels hI₂.levelSubst).subst
                (Subst.append (hpos.obsSubstOf D qs ls₂ ps (as₂.withVarying bs₂) t₂) us.toSubst))
              ((t₁.observation D qs ls ps (as₁.withVarying bs₁) d ps₁).subst ts.toSubst)
              ((t₂.observation D qs ls₂ ps (as₂.withVarying bs₂) d ps₁).subst us.toSubst))) :
    ResultResumedAt sig ι v ρ₁ ρ₂ τ₁ τ₂ φ₁ φ₂ f a₁ a₂ R X₁ X₂ (.inst ns)
      (.inst D qs ls ps (as₁.withVarying bs₁))
      (.inst D qs ls₂ ps (as₂.withVarying bs₂)) t₁ t₂ := by
  intro e₁ e₂ A₁' A₂' mA₁ mA₂ h₁ h₂ hL hL₂
  have hρ₁ : ∀ {a} (x : Var [] a), ρ₁.motive x = none := fun x => nomatch x
  have hρ₂ : ∀ {a} (x : Var [] a), ρ₂.motive x = none := fun x => nomatch x
  have hτ₁ : ∀ {a} (x : Var [] a), τ₁.motive x = none := fun x => nomatch x
  have hτ₂ : ∀ {a} (x : Var [] a), τ₂.motive x = none := fun x => nomatch x
  have hid₁ : ∀ {a} (x : Var [] a), τ₁.ren x = x := fun x => nomatch x
  have hDn : D ∈ decl.names := h.2.2 ▸ TypeDeclaration.codata_name_mem_names h.2.1
  obtain ⟨_, S, rs₁, _, ar₁, nms, body, gs₁, rfl, hasR₁, hvn₁, hLm, hgs₁, hgt₁, -⟩ :=
    h₁.inst_inv hd h
  obtain ⟨_, S₂, rs₂, _, ar₂, nms₂, body₂, gs₂, rfl, hasR₂, -, hLm₂, hgs₂, hgt₂, -⟩ :=
    h₂.inst_inv hd h
  obtain ⟨_, ms₁, _, as', -, has₁, -⟩ := hL.inst_inv hd (fun _ h => h) h.1 hDn hI
  obtain ⟨_, ms₂, _, as₂', -, has₂, -⟩ := hL₂.inst_inv hd (fun _ h => h) h.1 hDn hI₂
  obtain rfl := InstanceArgs.Lifts.positions_eq hρ₁ hρ₂ hasR₁ hasR₂
  obtain rfl := InstanceArgs.Lifts.positions_eq hρ₁ hτ₁ hasR₁ has₁
  obtain rfl := InstanceArgs.Lifts.positions_eq hρ₁ hτ₂ hasR₁ has₂
  obtain rfl := hasR₁.scope_lifted hρ₁ hI
  obtain rfl := hasR₂.scope_lifted hρ₂ hI₂
  have he := Entry.typeDeclaration.inj (hd.entry_unique hLm hLm₂ (n := Lifting.name D S)
    List.mem_cons_self List.mem_cons_self)
  obtain rfl := TypeDeclaration.lifting_destructors he
  obtain rfl := TypeDeclaration.lifting_body he
  have hDn : D ∈ decl.names := h.2.2 ▸ TypeDeclaration.codata_name_mem_names h.2.1
  obtain ⟨rfl, rfl⟩ := hL.inst_lifted hd h hτ₁ hI has₁
  obtain ⟨rfl, rfl⟩ := hL₂.inst_lifted hd h hτ₂ hI₂ has₂
  rw [InstanceArgs.uniform_withVarying] at has₁ has₂ hasR₁ hasR₂
  simp only [InstanceArgs.varying_withVarying]
  have hms := has₁.results_listEquiv hd has₂ hτ₁ hτ₂ hτ.types hh
  have hmr₁ := hasR₁.results_listEquiv hd hasR₂ hρ₁ hρ₂ hτ.results hh
  have hmr₂ := has₁.results_listEquiv hd hasR₂ hτ₁ hρ₂ hτ.left hh
  have hgr : v.grades ps ms₁ = v.grades ps ms₂ := by
    rw [Lifting.Variables.grades, Lifting.Variables.grades, hms.grades]
  have hgr₂ : v.grades ps ms₁ = v.grades ps rs₂ := by
    rw [Lifting.Variables.grades, Lifting.Variables.grades, hmr₂.grades]
  have hgr₁ : v.grades ps ms₁ = v.grades ps rs₁ := by
    rw [hgr₂, Lifting.Variables.grades, Lifting.Variables.grades, hmr₁.grades]
  have hqpL := hI.toAsMany.lifting v has₁.length_eq
  have hqpL₂ := hI.toAsMany.lifting v has₂.length_eq
  have hqpR₁ := hI.toAsMany.lifting v hasR₁.length_eq
  have hqpR₂ := hI.toAsMany.lifting v hasR₂.length_eq
  have hIR₁ := hI.lifted D nms body v hasR₁.length_eq
  have hIR₂ := hI₂.lifted D nms body v hasR₂.length_eq
  have hIL := hI.lifted D nms body v has₁.length_eq
  have hIL₂ := hI₂.lifted D nms body v has₂.length_eq
  let declL := decl.lifting D S nms body
  let TL : CodataType declL.sorts declL.grades declL.levels declL.scope := decl.liftingType D S body
  have hTL : sig.HasCodataType (Lifting.name D S) declL TL := Signature.hasCodataType_lifting hLm
  have hTLmem : TL ∈ declL.codataTypes := hTL.2.1
  have hLf := hord.lifts h.1 hDn hLm
  let I' : Instance (decl.sorts + 1) (decl.liftingGrades S) := hqpL.inst
  let I₂' : Instance (decl.sorts + 1) (decl.liftingGrades S) := hqpL₂.inst
  have hplainLD := hord.plain h.1 hDn hLm T h.2.1 h.2.2 hI.inst hadm
  have hsq : hIL.sort.quality = .type :=
    (hI.lifted_sort_quality D nms body v has₁.length_eq).trans hvq
  let L' := (ls ++ ms₁.map (·.level)).getFin (hI.length_lifted has₁.length_eq)
  let μs : List (Nest β) := .plain :: Nest.liftedArgs f ns
  have hμ : (Nest.inst ns).lifted f = .inst μs := Nest.lifted_ne_plain_inst hf
  rw [hμ]
  let e₁ := Term.corec v.recursion (Lifting.name D S) (qs ++ [v.quality]) (ls ++ rs₁.map (·.level))
      (v.grades ps rs₁) (ar₁.withVarying (bs₁.snocVarying t₁)) .nil
      (.cons (decl.varyingParams.length + 1) .nil [] .nil) gs₁
  let e₂ := Term.corec v.recursion (Lifting.name D S) (qs ++ [v.quality])
      (ls₂ ++ rs₂.map (·.level)) (v.grades ps rs₂) (ar₂.withVarying (bs₂.snocVarying t₂)) .nil
      (.cons (decl.varyingParams.length + 1) .nil [] .nil) gs₂
  let obs₁ : Observations := e₁.observation (Lifting.name D S) (qs ++ [v.quality])
      (ls ++ rs₁.map (·.level)) (v.grades ps rs₁) (ar₁.withVarying (bs₁.snocVarying t₁))
  let obs₂ : Observations := e₂.observation (Lifting.name D S) (qs ++ [v.quality])
      (ls₂ ++ rs₂.map (·.level)) (v.grades ps rs₂) (ar₂.withVarying (bs₂.snocVarying t₂))
  let θL : Subst 0 [] declL.scope := (as'.withVarying (bs₁.snocVarying t₁)).toSubst
  let θL₂ : Subst 0 [] declL.scope := (as₂'.withVarying (bs₂.snocVarying t₂)).toSubst
  let L₂' := (ls₂ ++ ms₂.map (·.level)).getFin (hI₂.length_lifted has₂.length_eq)
  have hII : I₂' = I' := by
    show Instance.AsMany.inst hqpL₂ = Instance.AsMany.inst hqpL
    revert hqpL₂
    rw [← hgr]
    exact fun _ => rfl
  have hIR₁' : Instance.AsMany.inst hqpR₁ = I' := by
    show Instance.AsMany.inst hqpR₁ = Instance.AsMany.inst hqpL
    revert hqpR₁
    rw [← hgr₁]
    exact fun _ => rfl
  have hIR₂' : Instance.AsMany.inst hqpR₂ = I' := by
    show Instance.AsMany.inst hqpR₂ = Instance.AsMany.inst hqpL
    revert hqpR₂
    rw [← hgr₂]
    exact fun _ => rfl
  -- What the hypothesis gives at each destructor of the lifting, at any observations.
  have main : ∀ (Z₁ Z₂ : ResumeAction Name), Z₁.Closed sig ι → Z₂.Closed sig ι →
      ∀ (X : Name → NestLeaf) (Y₁ Y₂ : Name → Term 0 [] → Term 0 [] → Prop) (d' : Name)
      (p' q' ς' : Grade) (ps₁' : List Parameter) (Ξ' : Scope)
      (Θ' : Telescope (decl.levels + S.length) Ξ' ps₁')
      (B' : Term (decl.levels + S.length) (Ξ'.extend ps₁'.length))
      (ψ' : ResultOwnership Grade ps₁'.length) (hpos' : (body I').Pos d' p' q' ς' Ξ' Θ' B' ψ')
      (o₀ : Observations)
      (σ : (e : Scope.Entry) → Var Ξ' e → Term 0 (Scope.extend [] e.params.length)),
      (σ = fun _ x => hpos'.obsSubst o₀ θL x) → ∀ (ts' us' : Args 0 [] ps₁'),
      EqSubst sig ι (Context.empty.append ((Θ'.substLevels L').subst (fun {e} x => σ e x)))
        ts'.toSubst us'.toSubst →
      (hpos'.sort.quality = .type ∧ EqSubst sig ι
        (Context.empty.append ((Θ'.substLevels L').subst (fun {e} x => σ e x)))
        ts'.toSubst ts'.toSubst) ∧
      ∃ (νB : Nest Name) (T₁ T₂ s₁ s₂ r₁ r₂ : Term 0 []) (m : Lifting.Result 0),
        (B'.substLevels L').nest (Nest.marks declL.names .inr) (Nesting.liftN ps₁'.length
          ((hpos'.substLevels L').nesting (innerNesting μs))) = (νB.lifted f).map .inl ∧
        Term.NestedResult sig v ρ₁ φ₁ νB T₁ s₁ r₁ ∧ Term.NestedResult sig v ρ₂ φ₂ νB T₂ s₂ r₂ ∧
        Term.Lifts sig v τ₁ νB s₁ T₁ ((B'.substLevels L').subst
          (Subst.append (fun {e} x => σ e x) ts'.toSubst)) m ∧
        (∀ o : Observations, (B'.substLevels L').subst
          (Subst.append (hpos'.obsSubst o θL) ts'.toSubst) = (B'.substLevels L').subst
          (Subst.append (fun {e} x => σ e x) ts'.toSubst)) ∧
        (∀ o : Observations, ∃ m₂, Term.Lifts sig v τ₂ νB s₂ T₂ ((B'.substLevels L₂').subst
          (Subst.append (hpos'.obsSubst o θL₂) us'.toSubst)) m₂) ∧
        Term.Alike sig ι ((obs₁ d' ps₁').subst ts'.toSubst) r₁ ∧
        Term.Alike sig ι ((obs₂ d' ps₁').subst us'.toSubst) r₂ ∧
        (νB.lifted f = .plain → ResultSoundAt sig ι v ρ₁ ρ₂ φ₁ φ₂ νB T₁ T₂ s₁ s₂) ∧
        (νB.lifted f ≠ .plain →
          ResultResumedAt sig ι v ρ₁ ρ₂ τ₁ τ₂ φ₁ φ₂ (fun D => (f D).map .inl)
            (Sum.elim a₁ Z₁) (Sum.elim a₂ Z₂) (Sum.elim R X) (Sum.elim X₁ Y₁) (Sum.elim X₂ Y₂)
            νB T₁ T₂ s₁ s₂) := by
    intro Z₁ Z₂ hZ₁ hZ₂ X Y₁ Y₂ d' p' q' ς' ps₁' Ξ' Θ' B' ψ' hpos' o₀ _ rfl ts' us' hts'
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hpos'.mem
    obtain ⟨p, q, ς, ps₁, Ξ, Θ, B, ψ, hpos, g₁, hg₁⟩ := hgs₁ i d' hi
    obtain ⟨_, _, _, ps₂, _, _, _, _, hpos₂, g₂, hg₂⟩ := hgs₂ i d' hi
    obtain ⟨-, rfl⟩ := hpos.params_unique (hd.destructors_nodup h) hpos₂
    have hBL := hplainLD.pos hpos
    have hpos₀ : (T.body I'.lifted).Pos d' p q ς Ξ Θ B ψ := by
      rw [hI.toAsMany.lifted_inst hqpL]; exact hpos
    have hBp : B.blockNest decl.names = .plain := hpl.pos hpos
    obtain ⟨mr, hps, hΘeq, hBL'⟩ := TypeDeclaration.Lifts.observation (v := v) hd h hLf
      (ρ := τ₁) hτ₁ hI has₁ bs₁ t₁ hpos hBp hpos' o₀
    subst hps
    have ht₁ : t₁.rename τ₁.ren = t₁ := Term.rename_id_of hid₁ t₁
    have hb₁ : bs₁.rename τ₁.ren = bs₁ := Args.rename_id_of hid₁ _
    rw (transparency := .default) [ht₁, hb₁] at hΘeq hBL'
    obtain ⟨SΘ, hΘ, hsound⟩ := horacle Z₁ Z₂ hZ₁ hZ₂ X Y₁ Y₂ d' p q ς ps₁ Ξ Θ B ψ hpos
    have hΘ' : TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain)
        ((Θ'.substLevels L').subst (hpos'.obsSubst o₀ θL)) SΘ := by
      have e := hΘeq
      rw [Telescope.rename_id_of hid₁] at e
      exact (congrArg (fun Θ => TelRel sig ι n (fun m _ => levelRel sig ι m) .type
        (fun _ => .plain) Θ SΘ) e).mpr (hΘ.scale (v.recursion * mr.factor))
    have hts'' := (TelRel.eqSubst_iff_plain hd hΘ' ts' us').2 hts'
    obtain ⟨ts, hts⟩ := Args.exists_terms_map (Parameter.scale (v.recursion * mr.factor)) ps₁ ts'
    obtain ⟨us, hus⟩ := Args.exists_terms_map (Parameter.scale (v.recursion * mr.factor)) ps₁ us'
    have hSΘ : SΘ ts.terms us.terms := hts ▸ hus ▸ hts''
    have hN₁ := (hgt₁ i d' p q ς ps₁ Ξ Θ B ψ g₁ hi hpos hBp hg₁).lifting_closed hvn₁ t₁ ts
    have hN₂ := (hgt₂ i d' p q ς ps₁ Ξ Θ B ψ g₂ hi hpos hBp hg₂).lifting_closed hvn₁ t₂ us
    rw [InstanceArgs.varying_withVarying] at hN₁ hN₂
    have hlift := fun o => hLf.observation_closed (v := v) hd h hI has₁ bs₁ t₁ hpos hBp hpos'
      (ts := ts) (ts' := ts') hts o
    have hposc : ∀ (J : Instance (decl.sorts + 1) (decl.liftingGrades S)), J = I' →
        ∃ hposJ : (body J).Pos d' p' q' ς' Ξ' Θ' B' ψ', hposJ.sort = hpos'.sort ∧
          ∀ (o : Observations) (θ : Subst 0 [] declL.scope) (θ' : Subst 0 [] (Scope.extend [] _))
            (C : Term 0 (Ξ'.extend (List.map (Parameter.scale (v.recursion * mr.factor))
              ps₁).length)),
            C.subst (Subst.append (hposJ.obsSubst o θ) θ') =
              C.subst (Subst.append (hpos'.obsSubst o θ) θ') := by
      rintro _ rfl
      exact ⟨hpos', rfl, fun _ _ _ _ => rfl⟩
    obtain ⟨hpos₂', hsort₂, hobs₂⟩ := hposc I₂' hII
    have hlift₂ := fun o => hLf.observation_closed (v := v) hd h hI₂ has₂ bs₂ t₂ hpos hBp hpos₂'
      (ts := us) (ts' := us') hus o
    simp only [← Nesting.ofArgs_eq_liftN_drop decl.varying ns hvn₁] at hlift hlift₂
    obtain ⟨m₀, hL'⟩ := hlift o₀
    have hiL : declL.codataCases[i]? = some (0, TL, d') := by
      show (List.map (fun c => (0, TL, c)) nms ++ [])[i]? = _
      rw [List.append_nil, List.getElem?_map, hi]
      rfl
    have hq₁ : hpos'.sort.quality = .type := ((hLf.pos_quality I' hpos').trans
      (congrArg Lifting.Variables.quality
        (hI.toAsMany.liftingVariables_inst v has₁.length_eq))).trans hvq
    obtain ⟨hposR₁, hsortR₁, -⟩ := hposc _ hIR₁'
    obtain ⟨hposR₂, hsortR₂, -⟩ := hposc _ hIR₂'
    have hBn' := TypeDeclaration.Lifts.blockNest_plain hd h hLf _ hpos₀ hBp hBL hpos'
    refine ⟨⟨hq₁, (TelRel.eqSubst_iff_plain hd hΘ' ts' ts').1
      ((TelRel.isPer hd (levelRel_isPer_lt hd _) (fun _ => .plain) hΘ').left hts'')⟩, _, _, _, _, _,
        _, _, _, ?_, hN₁, hN₂, hL',
      fun o => ((hlift o).elim fun _ h => (h.unique hd hL').1),
      fun o => (hlift₂ o).imp fun _ h => ?_, fun w => ?_, fun w => ?_,
      ((hsound ts us hSΘ) _ rfl).1, ((hsound ts us hSΘ) _ rfl).2⟩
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
    · exact hobs₂ o θL₂ us'.toSubst (B'.substLevels L₂') ▸ h
    · rw [Term.observation_subst_args, ← hts]
      exact Computesι.red_iff hd (Red.beta_state hTL hIR₁ hiL hposR₁
        ((hposR₁.resultNest declL.names (hd.destructors_nodup hTL)).trans hBn')
        (hposR₁.resultSort (hd.destructors_nodup hTL)) (hsortR₁ ▸ hq₁) hg₁
        (bs₁.snocVarying t₁) (InstanceArgs.varyingTerms_withVarying _ _) ts
        (by rw [hts]; exact ⟨_, Term.instantiateTerms_terms _ ts'⟩))
    · rw [Term.observation_subst_args, ← hus]
      exact Computesι.red_iff hd (Red.beta_state hTL hIR₂ hiL hposR₂
        ((hposR₂.resultNest declL.names (hd.destructors_nodup hTL)).trans hBn')
        (hposR₂.resultSort (hd.destructors_nodup hTL)) (hsortR₂ ▸ hq₁) hg₂
        (bs₂.snocVarying t₂) (InstanceArgs.varyingTerms_withVarying _ _) us
        (by rw [hus]; exact ⟨_, Term.instantiateTerms_terms _ us'⟩))
  have main' : ∀ (Z₁ Z₂ : ResumeAction Name), Z₁.Closed sig ι → Z₂.Closed sig ι →
      ∀ (X : Name → NestLeaf) (Y₁ Y₂ : Name → Term 0 [] → Term 0 [] → Prop) (d' : Name)
      (p' q' ς' : Grade) (ps₁' : List Parameter) (Ξ' : Scope) (Θ' : Telescope 0 Ξ' ps₁')
        (B' : Term 0 (Ξ'.extend ps₁'.length))
      (ψ' : ResultOwnership Grade ps₁'.length)
      (hpos' : ((TL.body hIL.inst).substLevels hIL.levelSubst).Pos d' p' q' ς' Ξ' Θ' B' ψ')
      (ts' us' : Args 0 [] ps₁'),
      EqSubst sig ι (Context.empty.append (Θ'.subst (hpos'.obsSubst obs₁ θL)))
        ts'.toSubst us'.toSubst →
      (hpos'.sort.quality = .type ∧ EqSubst sig ι
        (Context.empty.append (Θ'.subst (hpos'.obsSubst obs₁ θL))) ts'.toSubst ts'.toSubst) ∧
      ∃ (νB : Nest Name) (T₁ T₂ s₁ s₂ r₁ r₂ : Term 0 []) (m : Lifting.Result 0),
        B'.nest (Nest.marks declL.names .inr) (Nesting.liftN ps₁'.length
          (hpos'.nesting (innerNesting μs))) = (νB.lifted f).map .inl ∧
        Term.NestedResult sig v ρ₁ φ₁ νB T₁ s₁ r₁ ∧ Term.NestedResult sig v ρ₂ φ₂ νB T₂ s₂ r₂ ∧
        Term.Lifts sig v τ₁ νB s₁ T₁ (B'.subst
          (Subst.append (hpos'.obsSubst obs₁ θL) ts'.toSubst)) m ∧
        (∃ A₂ m₂, Term.Lifts sig v τ₂ νB s₂ T₂ A₂ m₂) ∧
        Term.Alike sig ι ((obs₁ d' ps₁').subst ts'.toSubst) r₁ ∧
        Term.Alike sig ι ((obs₂ d' ps₁').subst us'.toSubst) r₂ ∧
        (νB.lifted f = .plain → ResultSoundAt sig ι v ρ₁ ρ₂ φ₁ φ₂ νB T₁ T₂ s₁ s₂) ∧
        (νB.lifted f ≠ .plain →
          ResultResumedAt sig ι v ρ₁ ρ₂ τ₁ τ₂ φ₁ φ₂ (fun D => (f D).map .inl)
            (Sum.elim a₁ Z₁) (Sum.elim a₂ Z₂) (Sum.elim R X) (Sum.elim X₁ Y₁) (Sum.elim X₂ Y₂)
            νB T₁ T₂ s₁ s₂) := by
    intro Z₁ Z₂ hZ₁ hZ₂ X Y₁ Y₂ d' p' q' ς' ps₁'
    refine Destructors.Pos.substLevels_rec hIL.levelSubst (TL.body hIL.inst)
      (fun Ξ' Θ' B' ψ' hpos' ts' us' hts' => ?_)
    rw [hpos'.sort_substLevels]
    obtain ⟨hq, νB, T₁, T₂, s₁, s₂, r₁, r₂, m, h₁, h₂, h₃, h₄, -, h₅, h₆⟩ :=
      main Z₁ Z₂ hZ₁ hZ₂ X Y₁ Y₂ d' p' q' ς' ps₁' Ξ' Θ' B' ψ' hpos' obs₁ _
        (funext fun _ => funext fun x => hpos'.obsSubst_posSubstLevels L' obs₁ θL x) ts' us' hts'
    exact ⟨hq, νB, T₁, T₂, s₁, s₂, r₁, r₂, m, h₁, h₂, h₃, h₄, ⟨_, h₅ obs₂⟩, h₆⟩
  have hlt := hTL.2.2 ▸ TypeDeclaration.codata_name_mem_names hTL.2.1
  have hlsL : Level.ListEquiv (ls ++ ms₁.map (·.level)) (ls₂ ++ ms₂.map (·.level)) :=
    hls.append hms.levels
  -- The liftings of the two sides hold related types at their positions.
  have same : ∀ (e : Bool) (E : β → Term 0 [] → Term 0 [] → Prop)
      (l : List (Level 0)) (a : InstanceArgs 0 [] declL.scope)
      (L₀ : Fin declL.levels → Level 0) (hl : (l.length = declL.levels))
      (_ : ∀ i, L₀ i ≈ l.getFin hl i),
      Level.ListEquiv (ls ++ ms₁.map (·.level)) l →
      (∀ Y : Name → Term 0 [] → Term 0 [] → Prop, ∀ (d' : Name) (p' q' ς' : Grade)
        (ps₁' : List Parameter) (Ξ' : Scope)
        (Θ' : Telescope (decl.levels + S.length) Ξ' ps₁')
        (B' : Term (decl.levels + S.length) (Ξ'.extend ps₁'.length))
        (ψ' : ResultOwnership Grade ps₁'.length) (hpos' : (body I').Pos d' p' q' ς' Ξ' Θ' B' ψ')
        (f₁ f₂ : Observations) (ts' us' : Args 0 [] ps₁'),
        EqSubst sig ι (Context.empty.append ((Θ'.substLevels L').subst (hpos'.obsSubst f₁ θL)))
          ts'.toSubst us'.toSubst →
        ∀ us'' : Args 0 [] ps₁',
        ((e → (B'.substLevels L').nest (Nest.marks declL.names .inr) (Nesting.liftN ps₁'.length
          ((hpos'.substLevels L').nesting (innerNesting μs))) = .plain) → us'' = us') →
        (e → (B'.substLevels L').nest (Nest.marks declL.names .inr) (Nesting.liftN ps₁'.length
          ((hpos'.substLevels L').nesting (innerNesting μs))) ≠ .plain → us'' = ts') →
        ∀ B₁ B₂, Term.LevelEquiv ((B'.substLevels L').subst
            (Subst.append (hpos'.obsSubst f₁ θL) ts'.toSubst)) B₁ →
          Term.LevelEquiv ((B'.substLevels L₀).subst
            (Subst.append (hpos'.obsSubst f₂ a.toSubst) us''.toSubst)) B₂ →
          SamePositions sig ι e (Sum.elim E Y) ((B'.substLevels L').nest
            (Nest.marks declL.names .inr) (Nesting.liftN ps₁'.length
              ((hpos'.substLevels L').nesting (innerNesting μs)))) B₁ B₂) →
      ∀ B₁ B₂, Term.LevelEquiv (.inst (Lifting.name D S) (qs ++ [v.quality])
          (ls ++ ms₁.map (·.level)) (v.grades ps ms₁) (as'.withVarying (bs₁.snocVarying t₁))) B₁ →
        Term.LevelEquiv (.inst (Lifting.name D S) (qs ++ [v.quality]) l (v.grades ps ms₁) a) B₂ →
        SamePositions sig ι e E (.inst μs) B₁ B₂ := by
    intro e E l a L₀ hl hL₀ hll IH B₁ B₂ hB₁ hB₂
    obtain ⟨l₁, a₁, rfl, hl₁, ha₁⟩ := hB₁.inst_inv_left
    obtain ⟨l₂, a₂, rfl, hl₂, ha₂⟩ := hB₂.inst_inv_left
    let P : Name → Term 0 [] → Term 0 [] → Prop := fun y C₁ C₂ => y = Lifting.name D S ∧
      Term.LevelEquiv (.inst (Lifting.name D S) (qs ++ [v.quality])
        (ls ++ ms₁.map (·.level)) (v.grades ps ms₁) (as'.withVarying (bs₁.snocVarying t₁))) C₁ ∧
      Term.LevelEquiv (.inst (Lifting.name D S) (qs ++ [v.quality]) l (v.grades ps ms₁) a) C₂
    refine .codata (T := TL) hTL (hIL.levelEquiv hl₁) (show decl.constraint _ from ?_)
      (hl₁.symm.trans (hll.trans hl₂)) P ⟨rfl, hB₁, hB₂⟩
      (fun y C₁ C₂ C₁' C₂' ⟨hy, h₁, h₂⟩ h₁' h₂' => ⟨hy, h₁.trans h₁', h₂.trans h₂'⟩)
      (fun y C₁ C₂ ⟨hy, h₁, h₂⟩ => ⟨hy ▸ .refl, a₁.varying _, a₂.varying _, ?_, ?_⟩) ?_
    · have : I'.lifted = hI.inst := hI.toAsMany.lifted_inst hqpL
      exact this ▸ hadm
    · subst hy
      exact (congrArg (fun a => Term.LevelEquiv C₁ (.inst _ _ _ _ a))
        (InstanceArgs.withVarying_split (decl.varying + 1) a₁)).mpr (h₁.symm.trans hB₁)
    · subst hy
      exact (congrArg (fun a => Term.LevelEquiv C₂ (.inst _ _ _ _ a))
        (InstanceArgs.withVarying_split (decl.varying + 1) a₂)).mpr (h₂.symm.trans hB₂)
    intro T' hT' k₁ k₂ hK₁ c₁ c₂ hP f₁ f₂ d' p' q' ς' ps₁'
    cases List.mem_singleton.1 (show T' ∈ [TL] from hT')
    obtain ⟨-, hc₁, hc₂⟩ := hP
    cases hc₁ with
    | inst _ _ _ hk₁ hac₁ =>
    cases hc₂ with
    | inst _ _ _ hk₂ hac₂ =>
    refine Destructors.Pos.substLevels_rec hK₁.levelSubst (TL.body hIL.inst)
      (fun Ξ' Θ' B' ψ' hpos' ts' us' hts' us'' h₁ h₂ => ?_)
    have hn : ∀ (L : Fin declL.levels → Level 0) , (B'.substLevels L).nest
      (Nest.marks declL.names .inr)
        (Nesting.liftN ps₁'.length ((hpos'.substLevels L).nesting (innerNesting μs))) =
        (B'.substLevels L').nest (Nest.marks declL.names .inr) (Nesting.liftN ps₁'.length
          ((hpos'.substLevels L').nesting (innerNesting μs))) := fun L => by
      refine (Term.nest_substLevels ..).trans (Eq.trans ?_ (Term.nest_substLevels ..).symm)
      have e := fun L : Fin declL.levels → Level 0 => hpos'.nesting_substLevels (L := L)
        (ν := innerNesting μs)
      exact congrArg (fun ν : (e : Scope.Entry) → Var Ξ' e → Nest (β ⊕ Name) =>
        B'.nest _ (Nesting.liftN ps₁'.length fun {e} x => ν e x))
        (funext fun a => funext fun x =>
          (congrFun (congrFun (e L) a) x).trans (congrFun (congrFun (e L') a) x).symm)
    have hLe : ∀ i, L' i ≈ hK₁.levelSubst i := hk₁.getFin _ _
    have hθL : Subst.LevelEquiv θL c₁.toSubst := hac₁.toSubst
    rw [hn] at h₁ h₂ ⊢
    rw [hpos'.obsSubst_posSubstLevels_eq] at hts' ⊢
    rw [hpos'.obsSubst_posSubstLevels_eq]
    refine IH _ d' p' q' ς' ps₁' Ξ' Θ' B' ψ' hpos' f₁ f₂ ts' us' (EqSubst.levelEquiv
      (Context.LevelEquiv.append .empty (Telescope.LevelEquiv.subst
        (hpos'.obsSubst_levelEquiv (fun _ _ => .refl _) hθL)
        (Telescope.substLevels_levelEquiv hLe Θ')).symm) hts') us'' h₁ h₂ _ _ ?_ ?_
    · exact (Term.substLevels_levelEquiv hLe B').subst (Subst.LevelEquiv.append
        (hpos'.obsSubst_levelEquiv (fun _ _ => .refl _) hθL) (Subst.LevelEquiv.refl _))
    · exact (Term.substLevels_levelEquiv (fun i => Level.equivalence.trans (hL₀ i)
        (Level.equivalence.trans (Level.equivalence.symm
          (hll.getFin (hI.length_lifted has₁.length_eq) hl i)) (hLe i))) B').subst
        (Subst.LevelEquiv.append (hpos'.obsSubst_levelEquiv (fun _ _ => .refl _) hac₂.toSubst)
          (Subst.LevelEquiv.refl _))
  have closedE : ResumeAction.Closed sig ι (fun (_ : Name) _ _ _ => False) :=
    fun _ _ _ _ _ _ _ _ _ _ h => h
  refine ⟨?_, ?_, ?_⟩
  · refine same true X₁ (ls ++ ms₁.map (·.level)) _ L' (hI.length_lifted has₁.length_eq)
      (fun _ => Level.equivalence.refl _) (.refl _) ?_
    intro Y d' p' q' ς' ps₁' Ξ' Θ' B' ψ' hpos' f₁ f₂ ts' us' hts' us'' h₁ h₂ B₁ B₂ hB₁ hB₂
    obtain ⟨-, νB, T₁, T₂, s₁, s₂, r₁, r₂, m, hν, hN₁, hN₂, hL₁, hLo, hL₂, -, -, -, hK⟩ :=
      main _ _ closedE closedE (fun _ _ _ _ => False) Y (fun _ _ _ => False) d' p' q' ς' ps₁' Ξ' Θ'
        B' ψ' hpos' f₁ _ rfl
        ts' us' hts'
    rw [hν] at h₂ ⊢
    by_cases hne : νB.lifted f = .plain
    · rw [hne]; exact .plain
    · obtain rfl := h₂ rfl fun h => hne (Nest.map_eq_plain.1 h)
      obtain ⟨_, hL₂⟩ := hL₂ f₁
      have hB₂ := (congrArg (fun A => Term.LevelEquiv A B₂) (hLo f₂)).mp hB₂
      have := (hK hne _ _ _ _ _ _ hN₁ hN₂ hL₁ hL₂).1 B₁ B₂ hB₁ hB₂
      rwa [Nest.lifted_map] at this
  · rw [← hgr]
    refine same false X₂ (ls₂ ++ ms₂.map (·.level)) _ L₂' (hI₂.length_lifted has₂.length_eq)
      (fun _ => Level.equivalence.refl _) hlsL ?_
    intro Y d' p' q' ς' ps₁' Ξ' Θ' B' ψ' hpos' f₁ f₂ ts' us' hts' us'' h₁ h₂ B₁ B₂ hB₁ hB₂
    obtain ⟨-, νB, T₁, T₂, s₁, s₂, r₁, r₂, m, hν, hN₁, hN₂, hL₁, hLo, hL₂, -, -, -, hK⟩ :=
      main _ _ closedE closedE (fun _ _ _ _ => False) (fun _ _ _ => False) Y d' p' q' ς' ps₁' Ξ' Θ'
        B' ψ' hpos' f₁ _ rfl
        ts' us' hts'
    obtain rfl := h₁ nofun
    rw [hν]
    by_cases hne : νB.lifted f = .plain
    · rw [hne]; exact .plain
    · obtain ⟨_, hL₂⟩ := hL₂ f₂
      have := (hK hne _ _ _ _ _ _ hN₁ hN₂ hL₁ hL₂).2.1 B₁ B₂ hB₁ hB₂
      rwa [Nest.lifted_map] at this
  intro k k' q q₂ nL s F w₁ w₂ hF hr₁ hr₂
  have hc₁ : Computesι sig ι e₁ e₁ := (Whnf.corec ..).computes
  have hc₂ : Computesι sig ι e₂ e₂ := (Whnf.corec ..).computes
  have hcor₁ : e₁.CorecObservations (Lifting.name D S) obs₁ := ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩
  have hcor₂ : e₂.CorecObservations (Lifting.name D S) obs₂ := ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩
  obtain ⟨Z₁, hZ₁, hl₁, -, hv₁, st₁⟩ := hr₁.codata_inv hd hTL hIL hsq
  obtain ⟨Z₂, hZ₂, hl₂, -, hv₂, st₂⟩ := hr₂.codata_inv hd hTL hIL hsq
  obtain ⟨v₁', u₁, hz₁, hu₁⟩ := hv₁ TL hTLmem _ _ _ _ _ hZ₁ hc₁ hcor₁
  obtain ⟨v₂', u₂, hz₂, hu₂⟩ := hv₂ TL hTLmem _ _ _ _ _ hZ₂ hc₂ hcor₂
  have hcl : ∀ {a : ResumeAction β} {Z : ResumeAction Name}, a.Closed sig ι →
      (∀ D A A' x x' y y', Term.LevelEquiv A A' → Term.Alike sig ι x x' →
        Term.Alike sig ι y y' → Z D A x y → Z D A' x' y') →
      ResumeAction.Closed sig ι (Sum.elim a Z) := fun ha hZ b =>
    match b with
    | .inl b => ha b
    | .inr D => hZ D
  generalize hτ : (Nest.inst μs).map R = τ at hF
  generalize hA : Term.inst (Lifting.name D S) _ _ _ _ = A at hF
  cases hF with
  | plain | direct => cases hτ
  | data h' _ hA' | dataProp h' _ hA' => exact (hd.inst_data_codata h' hTL
      (hA'.symm.trans hA.symm)).elim
  | codataProp h' hI' hA' _ hκ =>
    obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.codataInst_unique hTL h' (hA.trans hA')
    exact nomatch hsq.symm.trans hκ
  | codata h' hI' hA' _ hs hκ _ E hE hA₀ S₀ hS _ hb hm =>
    obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.codataInst_unique hTL h' (hA.trans hA')
    subst hA
    cases hτ
    let Q : BlockFamily := fun D' b a => D' = TL.name ∧
      b = .inst (Lifting.name D S) (qs ++ [v.quality]) (ls ++ ms₁.map (·.level)) (v.grades ps ms₁)
        (as'.withVarying (bs₁.snocVarying t₁)) ∧ a = (v₁', v₂')
    refine ⟨v₁', v₂', hz₁, hz₂, Family.gfp_near (Q := Q) hE.isPer (CodataType.BlockBisim.step hb) ?_
      ⟨rfl, rfl, rfl⟩⟩
    rintro _ _ hb' _ ⟨rfl, rfl, rfl⟩
    refine ⟨TL, hTLmem, rfl, u₁, u₂, hu₁, hu₂, ?_⟩
    let X : BlockFamily := fun D c a => ∃ b, Q D b a ∧ IndexRel.Near E D b c
    have hX : X.Respects E := IndexRel.Near.exists_respects hE.isPer Q
    have hDR := hS X hX TL hTLmem _ hIL _ hb'
    have hmR := (Nest.marks_map declL.names (Sum.elim R (BlockFamily.leaf sig ι X)) .inr).symm
    have hνR := fun (e : Scope.Entry) (x : Var declL.scope e) =>
      (innerNesting_map (Sum.elim R (BlockFamily.leaf sig ι X)) μs e x).symm
    have ho : ObservedEq sig ι (Nest.marks declL.names .inr) (innerNesting μs)
        ((TL.body hIL.inst).substLevels hIL.levelSubst) θL obs₁ obs₂ := by
      intro d' p' q' ς' ps₁' Ξ' Θ' B' ψ' hpos' hn ts' us' hts' hty
      obtain ⟨-, νB, T₁, T₂, s₁, s₂, r₁, r₂, m, hν, hN₁, hN₂, hLB, -, e₁, e₂, hS, -⟩ :=
        main' Z₁ Z₂ hl₁ hl₂ (BlockFamily.leaf sig ι X) (fun _ _ _ => False) (fun _ _ _ => False) d'
          p' q' ς' ps₁' Ξ' Θ' B' ψ' hpos' ts' us' hts'
      have hpl := Nest.map_eq_plain.1 (hν.symm.trans hn)
      have hr := hS hpl _ _ _ _ hN₁ hN₂ (hLB.agree (fun _ hE => hE.of_lifted hpl) hτ.agree) hty
      exact (hr.congr_computes hd (.inr fun z => (e₁ z).symm)).symm.congr_computes hd
        (.inr fun z => (e₂ z).symm) |>.symm
    obtain ⟨hoo, ho₂⟩ := hDR.observed hd hmR hνR ho
    refine hDR.of_steps hd hmR hνR ho (st₁ TL hTLmem _ hIL _ _ _ _ _ _ _ hZ₁ hc₁ hz₁ hcor₁ hu₁ _
      hoo)
      (st₂ TL hTLmem _ hIL _ _ _ _ _ _ _ hZ₂ hc₂ hz₂ hcor₂ hu₂ _ ho₂) ?_
    intro d' p' q' ς' ps₁' Ξ' Θ' B' ψ' hpos' hn ts' us' hts' F' hF'
    obtain ⟨⟨hq, htt⟩, νB, T₁, T₂, s₁, s₂, r₁, r₂, m, hν, hN₁, hN₂, hLB, ⟨_, _, hLB₂⟩, e₁, e₂, -,
      hK⟩ :=
      main' Z₁ Z₂ hl₁ hl₂ (BlockFamily.leaf sig ι X) (fun _ _ _ => False) (fun _ _ _ => False) d' p'
        q' ς' ps₁' Ξ' Θ' B' ψ' hpos' ts' us' hts'
    have hne : νB.lifted f ≠ .plain := fun h => hn (hν.trans (h ▸ rfl))
    have hν' := hν.trans (Nest.lifted_map f (Sum.inl (β := Name)) νB).symm
    have hΘ := hts'
    have r₁' := st₁ TL hTLmem _ hIL _ _ _ _ _ _ _ hZ₁ hc₁ hz₁ hcor₁ hu₁ _ hoo d' p' q' ς' ps₁' Ξ' Θ'
      B' ψ' hpos' ts' ts' htt (fun _ _ => rfl) (fun h => nomatch hq.symm.trans h)
    have r₂' := st₂ TL hTLmem _ hIL _ _ _ _ _ _ _ hZ₂ hc₂ hz₂ hcor₂ hu₂ _ ho₂ d' p' q' ς' ps₁' Ξ' Θ'
      B' ψ' hpos' ts' us' hts' nofun (fun h => nomatch hq.symm.trans h)
    rw [hν'] at hF' r₁' r₂'
    exact (hK hne _ _ _ _ _ _ hN₁ hN₂ hLB hLB₂).2.2 _ _ hF'
      (r₁'.congr hd (hcl ha₁ hl₁) (.refl _) e₁ fun _ => .rfl)
      (r₂'.congr hd (hcl ha₂ hl₂) (.refl _) e₂ fun _ => .rfl)

/-! ## Recursive Results at the Positions

The results at each position are resumed, or are equal terms of the motives when the resumption
keeps them. -/

variable {ρ₁ ρ₂ τ₁ τ₂ : Lifting 0 [] []} {φ₁ φ₂ : BlockResults 0 []} {E : IndexRel (Term 0 [])}
  {β : Type} {f : Name → Option β} {a₁ a₂ : ResumeAction β} {R : β → NestLeaf}
  {X₁ X₂ : β → Term 0 [] → Term 0 [] → Prop}

/-- The leaf `x` relates terms of the types that `E` relates at `D` whose recursive results are
equal when `f` does not resume the positions of `D`, and resume to equal terms when it does. -/
def ResultResumedLeaf (sig : Signature) (ι : Interpretation) (v : Lifting.Variables)
    (ρ₁ ρ₂ τ₁ τ₂ : Lifting 0 [] []) (φ₁ φ₂ : BlockResults 0 []) (E : IndexRel (Term 0 []))
    {β : Type} (f : Name → Option β) (a₁ a₂ : ResumeAction β) (R : β → NestLeaf)
    (X₁ X₂ : β → Term 0 [] → Term 0 [] → Prop) (D : Name) (x : NestLeaf) : Prop :=
  ∀ A₁ A₂, E D A₁ A₂ → ∀ t₁ t₂, x A₁ t₁ t₂ →
    (f D = none → ResultSoundAt sig ι v ρ₁ ρ₂ φ₁ φ₂ (.direct D) A₁ A₂ t₁ t₂) ∧
    (f D ≠ none → ResultResumedAt sig ι v ρ₁ ρ₂ τ₁ τ₂ φ₁ φ₂ f a₁ a₂ R X₁ X₂ (.direct D) A₁ A₂ t₁ t₂)

theorem ResultResumedLeaf.none_leaf {D : Name} {x : NestLeaf}
    (h : ResultResumedLeaf sig ι v ρ₁ ρ₂ τ₁ τ₂ φ₁ φ₂ E f a₁ a₂ R X₁ X₂ D x)
    (hf : f D = none) :
    ResultResumedLeaf sig ι v ρ₁ ρ₂ ρ₁ ρ₂ φ₁ φ₂ E (fun _ => (none : Option Empty))
      (fun _ _ _ _ => False) (fun _ _ _ _ => False) (fun _ _ _ _ => False)
      (fun _ _ _ => False) (fun _ _ _ => False) D x :=
  fun A₁ A₂ hA t₁ t₂ ht => ⟨fun _ => (h A₁ A₂ hA t₁ t₂ ht).1 hf, fun h => absurd rfl h⟩

theorem ResultResumedLeaf.none_args {ns : List (Nest Name)} {ms : List (Nest NestLeaf)}
    (hf : (Nest.inst ns).lifted f = .plain)
    (h : Nest.ListRel₃ (fun a b _ =>
      ResultResumedLeaf sig ι v ρ₁ ρ₂ τ₁ τ₂ φ₁ φ₂ E f a₁ a₂ R X₁ X₂ a b) ns ms ms) :
    Nest.ListRel₃ (fun a b _ =>
      ResultResumedLeaf sig ι v ρ₁ ρ₂ ρ₁ ρ₂ φ₁ φ₂ E (fun _ => (none : Option Empty))
        (fun _ _ _ _ => False) (fun _ _ _ _ => False) (fun _ _ _ _ => False)
        (fun _ _ _ => False) (fun _ _ _ => False) a b) ns ms ms := by
  have := Nest.all_isPlain_of_ofArgs (Nest.lifted.eq_3 f ns ▸ hf)
  rw [List.all_cons, Bool.and_eq_true] at this
  exact h.of_lifted (fun _ _ _ h hf => h.none_leaf hf) this.2

theorem ResumeAction.closed_empty {a : ResumeAction Empty} : a.Closed sig ι := fun b => nomatch b

theorem ResumeAction.closed_sum {Z : ResumeAction Name} (ha : a₁.Closed sig ι)
    (hZ : Z.Closed sig ι) : ResumeAction.Closed sig ι (Sum.elim a₁ Z) := fun b =>
  match b with
  | .inl b => ha b
  | .inr D => hZ D

theorem ResultResumedLeaf.sum {D : Name} {x : NestLeaf}
    (h : ResultResumedLeaf sig ι v ρ₁ ρ₂ τ₁ τ₂ φ₁ φ₂ E f a₁ a₂ R X₁ X₂ D x)
    (Z₁ Z₂ : ResumeAction Name) (X : Name → NestLeaf)
    (Y₁ Y₂ : Name → Term 0 [] → Term 0 [] → Prop) :
    ResultResumedLeaf sig ι v ρ₁ ρ₂ τ₁ τ₂ φ₁ φ₂ E (fun D => (f D).map .inl) (Sum.elim a₁ Z₁)
      (Sum.elim a₂ Z₂) (Sum.elim R X) (Sum.elim X₁ Y₁) (Sum.elim X₂ Y₂) D x := by
  intro A₁ A₂ hA t₁ t₂ ht
  obtain ⟨h₁, h₂⟩ := h A₁ A₂ hA t₁ t₂ ht
  refine ⟨fun hf => h₁ (Option.map_eq_none_iff.1 hf), fun hf => ?_⟩
  have hf := fun h => hf (Option.map_eq_none_iff.2 h)
  intro e₁ e₂ A₁' A₂' m₁ m₂ hN₁ hN₂ hL₁ hL₂
  obtain ⟨hs₁, hs₂, hK⟩ := h₂ hf e₁ e₂ A₁' A₂' m₁ m₂ hN₁ hN₂ hL₁ hL₂
  rw [Nest.lifted] at hs₁ hs₂ hK ⊢
  cases hb : f D with
  | none => exact absurd hb hf
  | some b =>
    rw [hb] at hs₁ hs₂ hK
    refine ⟨fun B₁ B₂ h h' => .direct (show X₁ b B₁ B₂ from
      SamePositions.direct_iff.1 (hs₁ B₁ B₂ h h')),
      fun B₁ B₂ h h' => .direct (show X₂ b B₁ B₂ from
      SamePositions.direct_iff.1 (hs₂ B₁ B₂ h h')), ?_⟩
    intro k k' q q₂ n s F w₁ w₂ hF hr₁ hr₂
    cases hr₁ with
    | direct hr₁ =>
    cases hr₂ with
    | direct hr₂ =>
    exact hK (k := k) (k' := k') (q := fun b => q (.inl b)) (q₂ := fun b => q₂ (.inl b)) w₁ w₂ hF
      (.direct hr₁) (.direct hr₂)

theorem ResultResumedAt.of_source (hd : sig.Distinct) (hord : sig.LiftsInOrder)
    (hvq : v.quality = .type) {n : Nat} {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) {qs : List Quality} {ls ls' ls₁ ls₂ : List (Level 0)}
    {ps : List Grade} (hI : decl.AsMany qs ls ps) (hpl : (T.body hI.inst).Plain decl.names)
    (hadm : decl.constraint hI.inst) {as as' as₁ as₂ : InstanceArgs 0 [] decl.scope}
    (hls : Level.ListEquiv ls ls') (hls₁ : Level.ListEquiv ls ls₁) (hls₂ : Level.ListEquiv ls' ls₂)
    (has₁ : InstanceArgs.LevelEquiv as as₁) (has₂ : InstanceArgs.LevelEquiv as' as₂)
    {ns : List (Nest Name)} {t₁ t₂ : Term 0 []} (ha₁ : a₁.Closed sig ι) (ha₂ : a₂.Closed sig ι)
    (hf : (Nest.inst ns).lifted f ≠ .plain) (hτ : Lifting.TypesOf f ρ₁ ρ₂ τ₁ τ₂)
    (hh : as₁.SameHeads Level.ListEquiv ns as₂) {X₁ X₂ : β → Term 0 [] → Term 0 [] → Prop}
    (H : ∀ (Z₁ Z₂ : ResumeAction Name), Z₁.Closed sig ι → Z₂.Closed sig ι →
      ∀ (X : Name → NestLeaf) (Y₁ Y₂ : Name → Term 0 [] → Term 0 [] → Prop) (d : Name)
        (p q ς : Grade) (ps₁ : List Parameter) (Ξ : Scope)
        (Θ : Telescope decl.levels Ξ ps₁) (B : Term decl.levels (Ξ.extend ps₁.length))
        (ψ : ResultOwnership Grade ps₁.length) (hpos : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ),
      ∃ SΘ, TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain)
          ((Θ.substLevels hI.levelSubst).subst
            (hpos.obsSubst (t₁.observation D qs ls₁ ps as₁) as.toSubst)) SΘ ∧
        ∀ ts us : Args 0 [] ps₁, SΘ ts.terms us.terms →
          (B.substLevels hI.levelSubst).blockNest decl.names = .plain → ∀ A₁ A₂,
          Term.LevelEquiv ((B.substLevels hI.levelSubst).subst (Subst.append
            (hpos.obsSubst (t₁.observation D qs ls₁ ps as₁) as.toSubst) ts.toSubst)) A₁ →
          Term.LevelEquiv ((B.substLevels hI.levelSubst).subst (Subst.append
            (hpos.obsSubst (t₂.observation D qs ls₂ ps as₂) as'.toSubst) us.toSubst)) A₂ →
          let νB := B.nest (fun _ => none)
            (Nesting.liftN ps₁.length (hpos.nesting (Nesting.ofArgs ns)))
          (νB.lifted (fun D => (f D).map (Sum.inl (β := Name))) = .plain →
            ResultSoundAt sig ι v ρ₁ ρ₂ φ₁ φ₂ νB A₁ A₂
              ((t₁.observation D qs ls₁ ps as₁ d ps₁).subst ts.toSubst)
              ((t₂.observation D qs ls₂ ps as₂ d ps₁).subst us.toSubst)) ∧
          (νB.lifted (fun D => (f D).map (Sum.inl (β := Name))) ≠ .plain →
            ResultResumedAt sig ι v ρ₁ ρ₂ τ₁ τ₂ φ₁ φ₂ (fun D => (f D).map .inl)
              (Sum.elim a₁ Z₁) (Sum.elim a₂ Z₂) (Sum.elim R X) (Sum.elim X₁ Y₁) (Sum.elim X₂ Y₂)
              νB A₁ A₂
              ((t₁.observation D qs ls₁ ps as₁ d ps₁).subst ts.toSubst)
              ((t₂.observation D qs ls₂ ps as₂ d ps₁).subst us.toSubst))) :
    ResultResumedAt sig ι v ρ₁ ρ₂ τ₁ τ₂ φ₁ φ₂ f a₁ a₂ R X₁ X₂ (.inst ns) (.inst D qs ls₁ ps as₁)
      (.inst D qs ls₂ ps as₂) t₁ t₂ := by
  have key : ResultResumedAt sig ι v ρ₁ ρ₂ τ₁ τ₂ φ₁ φ₂ f a₁ a₂ R X₁ X₂ (.inst ns)
      (.inst D qs ls₁ ps ((as₁.uniform decl.varying).withVarying (as₁.varying decl.varying)))
      (.inst D qs ls₂ ps ((as₂.uniform decl.varying).withVarying (as₂.varying decl.varying)))
      t₁ t₂ := by
    refine ResultResumedAt.inst (n := n) hd hord hvq h
      (hI.levelEquiv hls₁) (hI.levelEquiv (hls.trans hls₂))
      (hls₁.symm.trans (hls.trans hls₂)) hpl hadm (hh.uniform _) hτ ha₁ ha₂ hf ?_
    rw [InstanceArgs.withVarying_split, InstanceArgs.withVarying_split]
    intro Z₁ Z₂ hZ₁ hZ₂ X Y₁ Y₂ d p q ς ps₁ Ξ Θ B ψ hpos
    obtain ⟨SΘ, hΘ, hs⟩ := H Z₁ Z₂ hZ₁ hZ₂ X Y₁ Y₂ d p q ς ps₁ Ξ Θ B ψ hpos
    refine ⟨SΘ, Destructors.Pos.telRel_atLevels hd hI hls₁ has₁ hpos hΘ, ?_⟩
    rintro ts us hts _ rfl
    obtain ⟨h₁, h₂⟩ := hs ts us hts ((Term.blockNest_substLevels _ _ B).trans (hpl.pos hpos)) _ _
      (Destructors.Pos.result_atLevels hI hls₁ has₁ hpos ts)
      (Destructors.Pos.result_atLevels hI (hls.trans hls₂) has₂ hpos us)
    rw [Nest.lifted_map] at h₁ h₂
    exact ⟨fun h => h₁ (h ▸ rfl), fun h => h₂ (fun h' => h (Nest.map_eq_plain.1 h'))⟩
  rwa [InstanceArgs.withVarying_split, InstanceArgs.withVarying_split] at key

end Sic.Core
