module

public import Sic.Core.Meaning.Equality
public import Sic.Core.Meaning.Levels.Substitution
public import Sic.Core.Resumption.Agreement
import Sic.Core.Meaning.Equality.Properties
import Sic.Core.Meaning.Levels.Results
import Sic.Core.RunTime.Relation.Recursors.Erasure
import Sic.Core.Substitution.Nesting
import Sic.Core.Syntax.Signature
import Sic.Core.Meaning.Levels.Graph

/-!
# Agreement of the Resumed Nestings at the Instances of a Resumption

This module reads the agreement of a resumed nesting at the instances of a declared type that a
resumption crosses: those with the same uniform arguments, at levels and arguments equal up to their
levels.

ADE have no declared types, and no corecursor.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {sig : Signature}

mutual

/-- The agreement of a resumed nesting reads a type up to the equality of its levels. -/
theorem ResumedNest.Agrees.levelEquiv {β : Type} {G : β → ResumedNest → Prop} {ϰ : ResumedNest}
    {ν : Nest β} {A : Term 0 []} : ResumedNest.Agrees sig G ϰ ν A →
    ∀ {A' : Term 0 []}, Term.LevelEquiv A A' → ResumedNest.Agrees sig G ϰ ν A'
  | .plain, _, _ => .plain
  | .direct h, _, _ => .direct h
  | .codata (decl := decl) h hI hA S hD hget step, _, hAA => by
    subst hA
    obtain ⟨_, _, rfl, hls, has⟩ := hAA.inst_inv_left
    refine .codata h (hI.levelEquiv hls) rfl S hD hget fun c hc ϰ hϰ bs o ts =>
      (step c hc ϰ hϰ bs o ts).levelEquiv ?_
    exact Term.LevelEquiv.subst (Subst.LevelEquiv.append
      (Destructors.Pos.obsSubst_levelEquiv (fun _ _ => Term.LevelEquiv.refl _) c.hd
        (InstanceArgs.LevelEquiv.withVarying (has.split decl.varying).1
          (Args.LevelEquiv.refl _)).toSubst) (Subst.LevelEquiv.refl _))
      (Term.substLevels_levelEquiv (hls.getFin hI.levels (hI.levelEquiv hls).levels) _)
  | .data h hI hA hget step, _, hAA => by
    subst hA
    obtain ⟨_, _, rfl, hls, has⟩ := hAA.inst_inv_left
    exact .data h (hI.levelEquiv hls) rfl hget fun c fs hfs bs =>
      (step c fs hfs bs).levelEquiv
        (Telescope.substLevels_levelEquiv (hls.getFin hI.levels (hI.levelEquiv hls).levels) _)
        (InstanceArgs.LevelEquiv.withVarying (has.split _).1 (Args.LevelEquiv.refl _)).toSubst

theorem ResumedNestFields.Agrees.levelEquiv {β : Type} {G : β → ResumedNest → Prop}
    {m : Name → Option β} {Γ : Scope} {ν : Nesting β Γ} {ps : List Parameter}
    {Θ : Telescope 0 Γ ps} {θ : Subst 0 [] Γ} {fs : ResumedNestFields} :
    ResumedNestFields.Agrees sig G m @ν Θ @θ fs → ∀ {Θ' : Telescope 0 Γ ps} {θ' : Subst 0 [] Γ},
      Telescope.LevelEquiv Θ Θ' → Subst.LevelEquiv θ θ' →
      ResumedNestFields.Agrees sig G m @ν Θ' @θ' fs
  | .nil, _, _, hΘ, _ => by
    cases hΘ
    exact .nil
  | .cons h hs, _, _, hΘ, hθ => by
    cases hΘ with
    | cons _ _ hA hΘ =>
      refine .cons ?_ fun t => (hs t).levelEquiv hΘ (hθ.snoc (Term.LevelEquiv.refl t))
      rw [← hA.nest m]
      exact h.levelEquiv (hA.subst hθ)

end

/-- A resumed nesting that agrees with an instance of a codata type gives each destructor of the
types `S` of its block its index, its grade and a resumed nesting that agrees with the nesting of
its result, at each instance of the block with the same uniform arguments. -/
theorem ResumedNest.Agrees.codata_inv (hd : sig.Distinct) {β : Type}
    {G : β → ResumedNest → Prop} {νs : List (Nest β)} {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} (h : sig.HasCodataType D decl T)
    {qs : List Quality} {ls : List (Level 0)} {ps : List Grade} (hI : decl.AsMany qs ls ps)
    {as : InstanceArgs 0 [] decl.scope} {ϰ : ResumedNest}
    (ha : ResumedNest.Agrees sig G ϰ (.inst νs) (.inst D qs ls ps as)) :
    ∃ (ds : ResumedNestCases) (S : Name → Prop), S D ∧ ϰ = .codata ds (decl.names.idxOf D) ∧
      ∀ T' ∈ decl.codataTypes, S T'.name →
        ∀ {l : List (Level 0)} (hI' : decl.AsMany qs l ps) {as' : InstanceArgs 0 [] decl.scope}
        {bs : Args 0 [] decl.varyingParams}, Level.ListEquiv l ls →
        InstanceArgs.LevelEquiv as' ((as.uniform decl.varying).withVarying bs) →
        ∀ {d : Name} {p q ς : Grade} {ps' : List Parameter} {Ξ : Scope} {Θ : Telescope 0 Ξ ps'}
          {B : Term 0 (Ξ.extend ps'.length)} {ψ : ResultOwnership Grade ps'.length}
          (hpos : ((T'.body hI.inst).substLevels hI'.levelSubst).Pos d p q ς Ξ Θ B ψ) {i : Nat},
        sig.destructorCase T'.name d = some i →
        ∃ ϰ, ds.get i = some (decl.names.idxOf T'.name, p, ϰ) ∧
          ∀ (o : Observations) (ts : Args 0 [] ps'),
          ResumedNest.Agrees sig (ResumedNest.innerLeaf G S decl.names) ϰ
            (B.nest (Nest.marks decl.names .inr)
              (Nesting.liftN ps'.length (hpos.nesting (innerNesting νs))))
            (B.subst (Subst.append (hpos.obsSubst o as'.toSubst) ts.toSubst)) := by
  generalize hA : Term.inst D qs ls ps as = A at ha
  cases ha with
  | data h' _ hA' => exact (hd.inst_data_codata h' h (hA'.symm.trans hA.symm)).elim
  | codata h' _ hA' S hD hget step =>
    obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.codataInst_unique h h' (hA.trans hA')
    refine ⟨_, S, hD, rfl, fun T' hT hS {l} hI' {as'} {bs} hl has {d p q ς ps' Ξ Θ B ψ} hpos {i}
      hi => ?_⟩
    revert hi
    refine Destructors.Pos.substLevels_rec hI'.levelSubst (T'.body hI.inst) ?_ Ξ Θ B ψ hpos
    intro Ξ Θ B ψ hpos hi
    have hdecl := h.1
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hT
    obtain ⟨i₁, hi₁⟩ := List.mem_iff_getElem?.1 (TypeDeclaration.mem_codataCases_of hj hpos.mem)
    obtain rfl : i₁ = i :=
      Option.some.inj ((hd.destructorCase_of_codataCases hdecl hi₁).symm.trans hi)
    let c : decl.CodataCase hI.inst := ⟨i₁, j, _, d, _, _, _, _, _, _, _, _, hi₁, hpos⟩
    obtain ⟨ϰ, hϰ⟩ := hget c hS
    refine ⟨ϰ, (TypeDeclaration.idxOf_codataTypes (hd.nodup hdecl) hj).symm ▸ hϰ, fun o ts => ?_⟩
    have := step c hS ϰ hϰ bs o ts
    simp only [hpos.nesting_substLevels, Term.nest_substLevels,
      Destructors.Pos.obsSubst_posSubstLevels_eq]
    refine this.levelEquiv (Term.LevelEquiv.subst (Subst.LevelEquiv.append
      (Destructors.Pos.obsSubst_levelEquiv (fun _ _ => Term.LevelEquiv.refl _) c.hd
        has.symm.toSubst) (Subst.LevelEquiv.refl _))
      (Term.substLevels_levelEquiv (hl.symm.getFin hI.levels hI'.levels) _))

/-- A resumed nesting that agrees with an instance of a data type gives each constructor of the
block its index and resumed nestings that agree with the nestings of its fields, at each instance of
the block with the same uniform arguments. -/
theorem ResumedNest.Agrees.data_inv (hd : sig.Distinct) {β : Type}
    {G : β → ResumedNest → Prop} {νs : List (Nest β)} {decl : TypeDeclaration} {D : Name}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} (h : sig.HasDataType D decl T)
    {qs : List Quality} {ls : List (Level 0)} {ps : List Grade} (hI : decl.AsMany qs ls ps)
    {as : InstanceArgs 0 [] decl.scope} {ϰ : ResumedNest}
    (ha : ResumedNest.Agrees sig G ϰ (.inst νs) (.inst D qs ls ps as)) :
    ∃ cs : ResumedNestCtors, ϰ = .data cs (decl.names.idxOf D) ∧
      ∀ {l : List (Level 0)} (hI' : decl.AsMany qs l ps) {as' : InstanceArgs 0 [] decl.scope}
        {bs : Args 0 [] decl.varyingParams}, Level.ListEquiv l ls →
        InstanceArgs.LevelEquiv as' ((as.uniform decl.varying).withVarying bs) →
        ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors, ∀ {i : Nat},
        sig.constructorCase T'.name c.name = some i →
        ∃ fs, cs.get i = some (decl.names.idxOf T'.name, fs) ∧
          ResumedNestFields.Agrees sig (ResumedNest.innerLeaf G (fun _ => True) decl.names)
            (Nest.marks decl.names .inr) (innerNesting νs)
            ((c.fields hI.inst).substLevels hI'.levelSubst) as'.toSubst fs := by
  generalize hA : Term.inst D qs ls ps as = A at ha
  cases ha with
  | codata h' _ hA' => exact (hd.inst_data_codata h h' (hA.trans hA')).elim
  | data h' _ hA' hget step =>
    obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.dataInst_unique h h' (hA.trans hA')
    refine ⟨_, rfl, fun {l} hI' {as'} {bs} hl has T' hT' c hc {i} hi => ?_⟩
    obtain ⟨j, hcase⟩ := hd.cases_of_constructorCase ⟨h.1, hT', rfl⟩ hc hi
    have hj : decl.names.idxOf T'.name = j := TypeDeclaration.idxOf_dataTypes (hd.nodup h.1)
      (TypeDeclaration.dataTypes_getElem?_of_cases (List.mem_of_getElem? hcase))
    obtain ⟨fs, hfs⟩ := hget ⟨i, j, T', c, hcase⟩
    exact ⟨fs, hj ▸ hfs, (step ⟨i, j, T', c, hcase⟩ fs hfs bs).levelEquiv
      (Telescope.substLevels_levelEquiv (hl.symm.getFin hI.levels hI'.levels) _)
      has.symm.toSubst⟩

end Sic.Core
