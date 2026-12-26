module

public import Sic.Core.Soundness.Recursors.Nested.Instances
import Sic.Core.Lifting.Functionality
import Sic.Core.Meaning.Uniqueness.Per
import Sic.Core.Nesting.Marks
import Sic.Core.Results.Agreement
import Sic.Core.Soundness.Nesting.Positions
import Sic.Core.Soundness.Substitution
import Sic.Core.Substitution.Nesting
import Sic.Core.Syntax.Signature

/-!
# Recursive Results of Equal Terms of a Nested Field

This module states that the recursive results of two terms of a field nested below a codata type,
which the equality of the type of the field relates, are equal terms of this type lifted at the
first term, when the results of the terms of the types of the block are.
The equality of the field is that of the graph of the nestings of annex 21 of RFC 36, which the
proof follows, clause by clause.

At a position, the results are those of the terms of a type of the block.
At an instance of a codata type, they are the corecursors of its lifting, whose results at each
destructor the equality of the destructors of the type relates.
The results at a destructor of the instance are read twice: as equal terms, and, where the lifting
of an outer type resumes them, as terms that resume to equal terms.
The statement gives both, at any nesting whose positions hold the terms that the equality relates
at them, so that a nested destructor is read at the marks of its own block.

ADE have no declared types, and no recursive results of this form.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading
open Sic.Math (IsPer)

variable {sig : Signature} {ι : Interpretation} {v : Lifting.Variables}

/-! ## Recursive Results Read at a Nesting -/

/-- The recursive results of the terms `t₁` and `t₂` of the type `A₁`, at the nesting `τ` whose
positions hold the equalities of their terms, are equal terms, or resume to equal terms, at each
type `A₂` with the same positions and at each lifting whose results at the positions do. -/
structure NestResultsSound (sig : Signature) (ι : Interpretation) (τ : Nest NestLeaf)
    (A₁ t₁ t₂ : Term 0 []) : Prop where
  /-- The recursive results at equal types, at the names that `ν` gives the positions. -/
  apply : ∀ {v : Lifting.Variables} {E : IndexRel (Term 0 [])},
    (∀ D A₁ A₂ A₁' A₂', E D A₁ A₂ → Term.LevelEquiv A₁ A₁' → Term.LevelEquiv A₂ A₂' →
      E D A₁' A₂') →
    ∀ {ρ₁ ρ₂ τ₁ τ₂ : Lifting 0 [] []} {φ₁ φ₂ : BlockResults 0 []} {β : Type}
      {f : Name → Option β}, Lifting.TypesOf f ρ₁ ρ₂ τ₁ τ₂ →
    ∀ {a₁ a₂ : ResumeAction β}, a₁.Closed sig ι → a₂.Closed sig ι →
    ∀ {R : β → NestLeaf} {X₁ X₂ : β → Term 0 [] → Term 0 [] → Prop} {ν : Nest Name},
      Nest.Rel (ResultResumedLeaf sig ι v ρ₁ ρ₂ τ₁ τ₂ φ₁ φ₂ E f a₁ a₂ R X₁ X₂) ν τ →
    ∀ {A₂ : Term 0 []} {use : NestUse} {κ : Universe 0}, NestPos sig ι E use κ ν ν A₁ A₂ →
      use ≠ .map →
      A₁.SameHeads Level.ListEquiv ν A₂ →
    ∀ A₁' A₂', Term.LevelEquiv A₁ A₁' → Term.LevelEquiv A₂ A₂' →
      (ν.lifted f = .plain → ResultSoundAt sig ι v ρ₁ ρ₂ φ₁ φ₂ ν A₁' A₂' t₁ t₂) ∧
      (ν.lifted f ≠ .plain → use = .below → v.quality = .type →
        ResultResumedAt sig ι v ρ₁ ρ₂ τ₁ τ₂ φ₁ φ₂ f a₁ a₂ R X₁ X₂ ν A₁' A₂' t₁ t₂)

/-- The recursive results are equal terms when those at the positions are. -/
theorem NestResultsSound.equal {τ : Nest NestLeaf} {A₁ t₁ t₂ : Term 0 []}
    (h : NestResultsSound sig ι τ A₁ t₁ t₂) {E : IndexRel (Term 0 [])}
    (hE : ∀ D A₁ A₂ A₁' A₂', E D A₁ A₂ → Term.LevelEquiv A₁ A₁' → Term.LevelEquiv A₂ A₂' →
      E D A₁' A₂')
    {ρ₁ ρ₂ : Lifting 0 [] []} {φ₁ φ₂ : BlockResults 0 []} (hρ : ρ₁.SameBlockResults ρ₂)
    {ν : Nest Name} (hν : Nest.Rel (ResultLeaf sig ι v ρ₁ ρ₂ φ₁ φ₂ E) ν τ) {A₂ : Term 0 []}
    {use : NestUse} {κ : Universe 0} (hP : NestPos sig ι E use κ ν ν A₁ A₂) (huse : use ≠ .map)
    (hh : A₁.SameHeads Level.ListEquiv ν A₂) {A₁' A₂' : Term 0 []}
    (h₁ : Term.LevelEquiv A₁ A₁') (h₂ : Term.LevelEquiv A₂ A₂') :
    ResultSoundAt sig ι v ρ₁ ρ₂ φ₁ φ₂ ν A₁' A₂' t₁ t₂ :=
  (h.apply hE (.unresumed hρ) (a₁ := nofun) (a₂ := nofun) ResumeAction.closed_empty
    ResumeAction.closed_empty (R := nofun) (X₁ := nofun) (X₂ := nofun)
    (hν.imp fun _ _ _ h => h.resumed rfl) hP huse hh A₁' A₂' h₁ h₂).1 (Nest.lifted_none _)

theorem NestResultsSound.plain {A t₁ t₂ : Term 0 []} : NestResultsSound sig ι .plain A t₁ t₂ := by
  refine ⟨?_⟩
  intro v E hE ρ₁ ρ₂ τ₁ τ₂ φ₁ φ₂ β f hτ a₁ a₂ ha₁ ha₂ R X₁ X₂ ν hν
  cases hν
  exact fun _ _ _ _ _ _ _ => ⟨fun _ => ResultSoundAt.plain, fun h => absurd rfl h⟩

theorem NestResultsSound.direct {x : NestLeaf} {A t₁ t₂ : Term 0 []} (hx : LeafCongr sig ι x)
    (h : x A t₁ t₂) : NestResultsSound sig ι (.direct x) A t₁ t₂ := by
  refine ⟨?_⟩
  intro v E hE ρ₁ ρ₂ τ₁ τ₂ φ₁ φ₂ β f hτ a₁ a₂ ha₁ ha₂ R X₁ X₂ ν hν A₂ use κ hP huse hh A₁' A₂' h₁ h₂
  cases hν with
  | direct hr =>
    cases hP with
    | direct hE' =>
      obtain ⟨hr₁, hr₂⟩ := hr _ _ (hE _ _ _ _ _ hE' h₁ h₂) t₁ t₂ (hx.2 _ _ h₁ ▸ h)
      rw [Nest.lifted]
      refine ⟨fun hf => hr₁ ?_, fun hf _ _ => hr₂ fun hn => hf ?_⟩
      · cases hD : f _ with
        | none => rfl
        | some _ => rw [hD] at hf; exact nomatch hf
      · rw [hn]; rfl

/-! ## Induction on the Equality of a Nested Field

A property of two terms of a type, at the nesting whose positions hold the equalities of their
terms, holds of the terms that the equality relates when it holds at each case of its graph.
The property of the observations of two terms is read at any names of the positions around their
block, since the types of the observations have the positions that these names say. -/

/-- The observations `f₁` and `f₂` of two terms of an instance of a block of names `names` have the
property `K` at each destructor of `ds` and at arguments that the equality of its telescope relates,
where the positions of the names are those of `lf`.
The observation `f₁` at a result without position is equal at equal arguments, the terms observed at
a recursive destructor are related by `lf`, and the types of the observations have the same
positions, which `P` relates at the names of the block. -/
structure DestructorResults (sig : Signature) (ι : Interpretation)
    (K : Nest NestLeaf → Term 0 [] → Term 0 [] → Term 0 [] → Prop) (n : Nat) (names : List Name)
    (lf : Name → NestLeaf) {Γ : Scope} {nms : List Name} (ds : Destructors 0 Γ nms)
    (θ₁ : Subst 0 [] Γ) (ν' : Nesting NestLeaf Γ) (f₁ f₂ : Observations) : Prop where
  /-- What the observations give at each destructor, whatever the names of the other positions. -/
  apply : ∀ {E : IndexRel (Term 0 [])} {P : Name → Term 0 [] → Term 0 [] → Prop} {use : NestUse}
    {κ : Universe 0} {ν : Nesting Name Γ} {θ₂ : Subst 0 [] Γ},
    Nesting.Rel (fun _ _ => True) @ν @ν' →
    NestDesPos sig ι (Sum.elim E P) use κ (Nest.marks names .inr) (Nest.marks names .inr)
      (Nesting.map .inl @ν) (Nesting.map .inl @ν) ds @θ₁ @θ₂ →
  ∀ {d : Name} {p q ς : Grade} {ps : List Parameter} {Ξ : Scope} {Θ : Telescope 0 Ξ ps}
    {B : Term 0 (Ξ.extend ps.length)} {ψ : ResultOwnership Grade ps.length}
    (hpos : ds.Pos d p q ς Ξ Θ B ψ)
    {σ₁ σ₂ : (e : Scope.Entry) → Var Ξ e → Term 0 (Scope.extend [] e.params.length)},
    (σ₁ = fun _ x => hpos.obsSubst f₁ θ₁ x) → (σ₂ = fun _ x => hpos.obsSubst f₂ θ₂ x) →
  ∃ SΘ, TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain)
      (Θ.subst fun {e} x => σ₁ e x) SΘ ∧
    ∀ ts us : Args 0 [] ps, SΘ ts.terms us.terms →
      K (B.nest (Nest.marks names lf) (Nesting.liftN ps.length (hpos.nesting @ν')))
        (B.subst (Subst.append (fun {e} x => σ₁ e x) ts.toSubst))
        ((f₁ d ps).subst ts.toSubst) ((f₂ d ps).subst us.toSubst) ∧
      (B.nest (Nest.marks names lf) (Nesting.liftN ps.length (hpos.nesting @ν')) = .plain →
        ValidEqTerm₀ sig ι ((f₁ d ps).subst ts.toSubst) ((f₁ d ps).subst us.toSubst)
          (B.subst (Subst.append (fun {e} x => σ₁ e x) ts.toSubst))) ∧
      (∀ y, B.blockNest names = .direct y →
        lf y (B.subst (Subst.append (fun {e} x => σ₁ e x) ts.toSubst))
          ((f₁ d ps).subst ts.toSubst) ((f₂ d ps).subst us.toSubst)) ∧
      NestPos sig ι (Sum.elim E P) use hpos.sort
        (B.nest (Nest.marks names .inr) (Nesting.liftN ps.length
          (Nesting.map .inl (hpos.nesting @ν))))
        (B.nest (Nest.marks names .inr) (Nesting.liftN ps.length
          (Nesting.map .inl (hpos.nesting @ν))))
        (B.subst (Subst.append (fun {e} x => σ₁ e x) ts.toSubst))
        (B.subst (Subst.append (fun {e} x => σ₂ e x) us.toSubst))

/-- A type of a scope extended, at two substitutions and at any arguments, has the same declared
types down to the positions of its nesting, where the new variables have none. -/
theorem Term.sameHeads_append {β : Type} (mark : Name → Option β) {Δ : Scope} {n : Nat}
    {θ θ' : Subst 0 [] Δ} {σ σ' : Subst 0 [] (Scope.extend [] n)} {ν : Nesting β Δ}
    (h : ∀ (e : Scope.Entry) (x : Var Δ e), (θ x).SameHeads Level.ListEquiv (ν x) (θ' x))
    (A : Term 0 (Δ.extend n)) :
    (A.subst (Subst.append θ σ)).SameHeads Level.ListEquiv (A.nest mark (Nesting.liftN n ν))
      (A.subst (Subst.append θ' σ')) := by
  rw [← Term.subst_append, ← Term.subst_append]
  have := Term.sameHeads_subst (R := Level.ListEquiv) mark Level.var Level.var
    (fun _ => .refl _) _ _ (Subst.liftN_sameHeads n θ θ' h) A
  rw [Term.substLevels_var] at this
  exact this.subst _ _

theorem DestructorResults.imp {K K' : Nest NestLeaf → Term 0 [] → Term 0 [] → Term 0 [] → Prop}
    (hK : ∀ τ A t₁ t₂, K τ A t₁ t₂ → K' τ A t₁ t₂) {n : Nat} {names : List Name}
    {lf : Name → NestLeaf} {Γ : Scope} {nms : List Name} {ds : Destructors 0 Γ nms}
    {θ₁ : Subst 0 [] Γ} {ν' : Nesting NestLeaf Γ} {f₁ f₂ : Observations}
    (h : DestructorResults sig ι K n names lf ds @θ₁ @ν' f₁ f₂) :
    DestructorResults sig ι K' n names lf ds @θ₁ @ν' f₁ f₂ := by
  refine ⟨?_⟩
  intro E P use κ' ν θ₂ hRel hP d p q ς ps Ξ Θ B ψ hpos σ₁ σ₂ h₁ h₂
  obtain ⟨SΘ, hΘ, hs⟩ := h.apply hRel hP hpos h₁ h₂
  exact ⟨SΘ, hΘ, fun ts us hts => (hs ts us hts).imp_left (hK _ _ _ _)⟩

theorem DestructorResults.pos {K : Nest NestLeaf → Term 0 [] → Term 0 [] → Term 0 [] → Prop}
    {l n : Nat} {names : List Name} {lf : Name → NestLeaf}
    {Γ : Scope} {nms : List Name} {ds : Destructors l Γ nms} {L : Fin l → Level 0}
    {θ₁ : Subst 0 [] Γ}
    {ν' : Nesting NestLeaf Γ} {f₁ f₂ : Observations}
    (hS : DestructorResults sig ι K n names lf (ds.substLevels L) @θ₁ @ν' f₁ f₂)
    {E : IndexRel (Term 0 [])} {P : Name → Term 0 [] → Term 0 [] → Prop} {use : NestUse}
    {ν : Nesting Name Γ} {θ₂ : Subst 0 [] Γ} (hRel : Nesting.Rel (fun _ _ => True) @ν @ν')
    {κ : Universe 0}
    (hP : NestDesPos sig ι (Sum.elim E P) use κ (Nest.marks names .inr) (Nest.marks names .inr)
      (Nesting.map .inl @ν) (Nesting.map .inl @ν) (ds.substLevels L) @θ₁ @θ₂)
    (hh : ∀ (e : Scope.Entry) (x : Var Γ e), (θ₁ x).SameHeads Level.ListEquiv (ν x) (θ₂ x))
    {d : Name} {p q ς : Grade} {ps : List Parameter} {Ξ : Scope} {Θ : Telescope l Ξ ps}
    {B : Term l (Ξ.extend ps.length)} {ψ : ResultOwnership Grade ps.length}
    (hpos : ds.Pos d p q ς Ξ Θ B ψ) :
    ∃ SΘ, TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain)
      ((Θ.substLevels L).subst (hpos.obsSubst f₁ θ₁)) SΘ ∧
    ∀ ts us : Args 0 [] ps, SΘ ts.terms us.terms → ∀ T₁ T₂ o₁ o₂,
      T₁ = (B.substLevels L).subst (Subst.append (hpos.obsSubst f₁ θ₁) ts.toSubst) →
      T₂ = (B.substLevels L).subst (Subst.append (hpos.obsSubst f₂ θ₂) us.toSubst) →
      o₁ = (f₁ d ps).subst ts.toSubst → o₂ = (f₂ d ps).subst us.toSubst →
      K (B.nest (Nest.marks names lf) (Nesting.liftN ps.length (hpos.nesting @ν'))) T₁ o₁ o₂ ∧
      (B.nest (Nest.marks names lf) (Nesting.liftN ps.length (hpos.nesting @ν')) = .plain →
        ValidEqTerm₀ sig ι o₁ ((f₁ d ps).subst us.toSubst) T₁) ∧
      (∀ y, B.blockNest names = .direct y → lf y T₁ o₁ o₂) ∧
      NestPos sig ι (Sum.elim E P) use (hpos.sort.substLevels L)
        (B.nest (Nest.marks names .inr) (Nesting.liftN ps.length
          (Nesting.map .inl (hpos.nesting @ν))))
        (B.nest (Nest.marks names .inr) (Nesting.liftN ps.length
          (Nesting.map .inl (hpos.nesting @ν)))) T₁ T₂ ∧
      ∀ mark : Name → Option Name, T₁.SameHeads Level.ListEquiv
        (B.nest mark (Nesting.liftN ps.length (hpos.nesting @ν))) T₂ := by
  obtain ⟨SΘ, hΘ, hs⟩ := hS.apply hRel hP (hpos.substLevels L)
    (σ₁ := fun _ x => hpos.obsSubst f₁ θ₁ x) (σ₂ := fun _ x => hpos.obsSubst f₂ θ₂ x)
    (funext fun _ => funext fun x => (hpos.obsSubst_posSubstLevels _ _ _ x).symm)
    (funext fun _ => funext fun x => (hpos.obsSubst_posSubstLevels _ _ _ x).symm)
  refine ⟨SΘ, hΘ, fun ts us hts T₁ T₂ o₁ o₂ e₁ e₂ e₃ e₄ => ?_⟩
  subst e₁ e₂ e₃ e₄
  obtain ⟨h₁, h₀, h₂, h₃⟩ := hs ts us hts
  rw [Term.nest_substLevels, hpos.nesting_substLevels] at h₁ h₀
  rw [Term.nest_substLevels, hpos.nesting_substLevels, hpos.sort_substLevels] at h₃
  refine ⟨h₁, h₀, fun y hy => h₂ y ((Term.blockNest_substLevels _ _ B).trans hy), h₃,
    fun mark => ?_⟩
  have := Term.sameHeads_append (σ := ts.toSubst) (σ' := us.toSubst) mark
    (hpos.sameHeads_obsSubst (f := f₁) (f' := f₂) hh) (B.substLevels L)
  rwa [Term.nest_substLevels] at this

/-- The cases of an induction on the graph of the equality of a nested field: a property `K` of two
terms of a type at a nesting holds at each constructor of `NestRel` when it holds at the
observations that it reads. -/
structure ResultsInduction (sig : Signature) (ι : Interpretation)
    (K : Nest NestLeaf → Term 0 [] → Term 0 [] → Term 0 [] → Prop) : Prop where
  /-- No position. -/
  plain : ∀ {A t₁ t₂ : Term 0 []}, K .plain A t₁ t₂
  /-- A position. -/
  direct : ∀ {x : NestLeaf} {A t₁ t₂ : Term 0 []}, LeafCongr sig ι x → x A t₁ t₂ →
    K (.direct x) A t₁ t₂
  /-- An admissible instance of a codata type, whose block has the equalities `lf`: two terms that
  they relate at an instance of the type have observations with the property. -/
  codata : ∀ {n : Nat} {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}, sig.HasCodataType D decl T →
    ∀ {qs : List Quality} {ls : List (Level 0)} {ps : List Grade} (hI : decl.AsMany qs ls ps),
    decl.constraint hI.inst → ∀ {as : InstanceArgs 0 [] decl.scope} {τs : List (Nest NestLeaf)}
      {lf : Name → NestLeaf}, (∀ y, LeafCongr sig ι (lf y)) →
    (∀ {ls' : List (Level 0)} (hI' : decl.AsMany qs ls' ps)
      (as' : InstanceArgs 0 [] decl.scope) (t₁ t₂ : Term 0 []),
      lf D (.inst D qs ls' ps as') t₁ t₂ → ∀ l₁ a₁ l₂ a₂,
        DestructorResults sig ι K n decl.names lf ((T.body hI.inst).substLevels hI'.levelSubst)
          as'.toSubst (Nesting.ofArgs τs) (t₁.observation (Δ := decl.scope) D qs l₁ ps a₁)
          (t₂.observation (Δ := decl.scope) D qs l₂ ps a₂)) →
    ∀ {t₁ t₂ : Term 0 []}, lf D (.inst D qs ls ps as) t₁ t₂ →
      K (.inst τs) (.inst D qs ls ps as) t₁ t₂
  /-- An instance of a data type. -/
  data : ∀ {decl : TypeDeclaration} {D : Name}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope}, sig.HasDataType D decl T →
    ∀ {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
      {as : InstanceArgs 0 [] decl.scope} {τs : List (Nest NestLeaf)} {t₁ t₂ : Term 0 []},
      K (.inst τs) (.inst D qs ls ps as) t₁ t₂

mutual

theorem NestRel.induction (hd : sig.Distinct)
    {K : Nest NestLeaf → Term 0 [] → Term 0 [] → Term 0 [] → Prop} (hK : ResultsInduction sig ι K)
    {n : Nat} {s : Quality} {τ : Nest NestLeaf} {A : Term 0 []} {F : TermRel} :
    NestRel sig ι n (fun m _ => levelRel sig ι m) s τ A F →
      Nest.All (fun x => LeafCongr sig ι x) τ → ∀ t₁ t₂, F t₁ t₂ → K τ A t₁ t₂
  | .plain _ _, _, _, _, _ => hK.plain
  | .direct (Y := Y) _, hτ, _, _, ht => by
    cases hτ with
    | direct hY => exact hK.direct hY ht
  | .codata (decl := decl) (T := T) (qs := qs) (ls := ls) (ps := ps) (as := as) h hI hA hadm
      _ hκ _ Eb hEb hA₀ Sb hSb hr _ hm, hτ, t₁, t₂, ht => by
    subst hA
    cases hτ with
    | inst hτs =>
    have hXR := Family.gfp_respects (E := Eb) (F := CodataType.blockStep sig decl.codataTypes Sb)
    have hX := Family.Respects.restrict hEb.isPer hXR
    have hXtype := CodataType.gfp_restrict_isTypeOfSort h hI hκ hEb hm
    let X := (Family.gfp Eb (CodataType.blockStep sig decl.codataTypes Sb)).restrict Eb
    refine hK.codata (n := n) (lf := BlockFamily.leaf sig ι X) h hI hadm
      (LeafCongr.blockFamily hd hXtype)
      (fun {ls'} hI' as' s₁ s₂ hl l₁ a₁ l₂ a₂ => ?_) ?_
    · obtain ⟨hdecl, hT, rfl⟩ := id h
      obtain ⟨w₁, w₂, hc₁, hc₂, hEbB, hg⟩ := hl _ (.refl _)
      obtain ⟨o₁, o₂, hw₁, hw₂, hSo⟩ := CodataType.blockRel_unfold hm
        (TypeDeclaration.codataTypes_nodup (hd.nodup hdecl)) hT hEbB hg
      exact NestDesRel.induction hd hK (LeafCongr.blockFamily hd hXtype) rfl
        (hSb _ hX T hT ls' hI' as' hEbB) (Nesting.ofArgs_rel₃ hτs)
        ((hr _ hXR T hT _ hEbB o₁ o₂).1 hSo)
        (ObsEquiv.of_computes hd h hI.toAsMany _ hc₁ hw₁)
        (ObsEquiv.of_computes hd h hI.toAsMany _ hc₂ hw₂)
    · obtain ⟨w₁, w₂, hc₁, hc₂, hw⟩ := ht
      exact fun A' hA' => ⟨w₁, w₂, hc₁, hc₂,
        (hEb.isPer _).right (hEb.levelEquiv _ _ _ _ hA₀ hA'),
        (hXR _ _ _ (hEb.levelEquiv _ _ _ _ hA₀ hA') _).1 hw⟩
  | .codataProp (decl := decl) (T := T) (qs := qs) (ls := ls) (ps := ps) (as := as) h hI hA
      hadm hκ _ Eb hEb hA₀ Sb hSb hr _ hm, hτ, t₁, t₂, ht => by
    subst hA
    cases hτ with
    | inst hτs =>
    have hXR := Family.gfp_respects (E := Eb) (F := CodataType.blockTruthStep decl.codataTypes Sb)
    have hX := Family.Respects.restrict hEb.isPer hXR
    let X := (Family.gfp Eb (CodataType.blockTruthStep decl.codataTypes Sb)).restrict Eb
    refine hK.codata (n := n) (lf := BlockTruths.leaf X) h hI hadm (LeafCongr.blockTruths _)
      (fun {ls'} hI' as' s₁ s₂ hl l₁ a₁ l₂ a₂ => ?_) ?_
    · obtain ⟨hdecl, hT, rfl⟩ := id h
      obtain ⟨hEbB, hg⟩ := hl _ (.refl _)
      obtain ⟨o, hSo⟩ := CodataType.blockTruth_unfold hm
        (TypeDeclaration.codataTypes_nodup (hd.nodup hdecl)) hT hEbB hg
      exact NestDesRel.induction hd hK (LeafCongr.blockTruths _) rfl
        (hSb _ hX T hT ls' hI' as' hEbB) (Nesting.ofArgs_rel₃ hτs)
        ((hr _ hXR T hT _ hEbB o o).1 hSo) (.inl rfl) (.inl rfl)
    · exact fun A' hA' => ⟨(hEb.isPer _).right (hEb.levelEquiv _ _ _ _ hA₀ hA'),
        (hXR _ _ _ (hEb.levelEquiv _ _ _ _ hA₀ hA') _).1 ht⟩
  | .data h _ hA .., _, _, _, _ | .dataProp h _ hA .., _, _, _, _ => by
    subst hA
    exact hK.data h
termination_by structural h => h

theorem NestDesRel.induction (hd : sig.Distinct)
    {K : Nest NestLeaf → Term 0 [] → Term 0 [] → Term 0 [] → Prop} (hK : ResultsInduction sig ι K)
    {names : List Name} {lf : Name → NestLeaf} (hlf : ∀ y, LeafCongr sig ι (lf y))
    {mark : Name → Option NestLeaf} (hmark : mark = Nest.marks names lf) {n : Nat} {s : Quality} :
    {Γ : Scope} → {nms : List Name} → {ds : Destructors 0 Γ nms} →
      {ν' : Nesting NestLeaf Γ} → {θ₁ : Subst 0 [] Γ} → {S : ObsRel} →
      NestDesRel sig ι n (fun m _ => levelRel sig ι m) s mark @ν' ds @θ₁ S →
      Nesting.All (fun x => LeafCongr sig ι x) @ν' → {o₁ o₂ f₁ f₂ : Observations} →
      S o₁ o₂ → ObsEquiv sig ι s ds f₁ o₁ → ObsEquiv sig ι s ds f₂ o₂ →
      DestructorResults sig ι K n names lf ds @θ₁ @ν' f₁ f₂
  | _, _, _, _, _, _, .nil, _, _, _, _, _, _, _, _ => by
    refine ⟨?_⟩
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpos
    cases hpos
  | _, _, _, ν', θ₁, _, .cons (d := d') (ps := ps') (B := B') (SΘ := SΘ) (κ := κ) hν hΘ F hF hκ
      hBresp G hG hresp _, hAll, o₁, o₂, f₁, f₂, hSo, hf₁, hf₂ => by
    have ih := levelRel_isPer_lt (ι := ι) hd n
    have hSp := TelRel.isPer hd ih (fun _ => .plain) hΘ
    have hFv : ∀ ts : Args 0 [] ps', SΘ ts.terms ts.terms →
        ∃ v, FieldRel sig ι n (fun m _ => levelRel sig ι m) κ.quality v (F ts.terms) :=
      fun ts hts => by
        cases hF ts hts with
        | plain _ hF' => exact ⟨_, hF'⟩
    have hEp := AbstractionRel.isPer hSp
      (fun ts hts => NestRel.isPer hd ih .plain (hF ts hts)) hBresp
    have hq : κ.quality = .prop ∨ κ.quality = .type := by cases κ.quality <;> simp
    have hfo : AbstractionRel SΘ F (f₁ d' ps') (o₁ d' ps') :=
      (AbstractionRel.congr_computes hSp hFv
        ((hf₁.head hκ hq).imp_right fun h => ⟨h, fun _ _ => .rfl⟩)).2 (hEp.left hSo.1)
    have hff : AbstractionRel SΘ F (f₁ d' ps') (f₂ d' ps') := by
      refine (AbstractionRel.congr_computes hSp hFv ?_).2 hSo.1
      rcases hf₁.head hκ hq with h₁ | h₁
      · exact .inl h₁
      rcases hf₂.head hκ hq with h₂ | h₂
      · exact .inl h₂
      exact .inr ⟨h₁, h₂⟩
    refine ⟨?_⟩
    intro E P use κ' ν θ₂ hRel hP d p q ς ps Ξ Θ B ψ hpos σ₁ σ₂ hσ₁ hσ₂
    cases hpos with
    | here =>
      subst hσ₁ hσ₂ hmark
      refine ⟨SΘ, hΘ, fun ts us hts => ⟨hν ▸ hK.plain, fun _ => ?_, fun y hy => ?_, ?_⟩⟩
      · exact AbstractionRel.validEqTerm hd hΘ hF (hEp.left hfo) ts.toSubst us.toSubst
          ((TelRel.eqSubst_iff_plain hd hΘ ts us).1 hts)
      · rw [(Term.nest_marks_of_blockNest_direct names lf _ hy).1] at hν
        exact nomatch hν
      · exact hP.head ((TelRel.eqSubst_iff_plain hd hΘ ts us).1 hts)
    | there hp =>
      exact (NestDesRel.induction hd hK hlf hmark (hG _ (hEp.left hfo)) (Nesting.lift_rel₃ hAll)
        ((hresp _ _ hfo o₁ o₂).2 hSo.2) hf₁.tail hf₂.tail).apply (Nesting.lift_rel₃ hRel)
        (hP.tail_inner _ _
          fun _ _ _ _ hts => AbstractionRel.validEqTerm hd hΘ hF hff _ _ hts) hp hσ₁ hσ₂
  | _, _, _, ν', θ₁, _, .nested (d := d') (ps := ps') (B := B') (SΘ := SΘ) hν hΘ F hF hκ _ _ hG _,
      hAll, o₁, o₂, f₁, f₂, hSo, hf₁, hf₂ => by
    refine ⟨?_⟩
    intro E P use κ' ν θ₂ hRel hP d p q ς ps Ξ Θ B ψ hpos σ₁ σ₂ hσ₁ hσ₂
    cases hpos with
    | here =>
      subst hσ₁ hσ₂
      have hSp := TelRel.isPer hd (levelRel_isPer_lt hd _) (fun _ => .plain) hΘ
      refine ⟨SΘ, hΘ, fun ts us hts => ?_⟩
      have htt := hSp.left hts
      have hAllB : Nest.All (fun x => LeafCongr sig ι x)
          (B'.nest mark (Nesting.liftN ps'.length ν')) :=
        Term.nest_all (by
          subst hmark
          intro D x hx
          unfold Nest.marks at hx
          split at hx <;> cases hx
          exact hlf D) (Nesting.liftN_rel₃ ps'.length hAll) B'
      have hF₀ := (NestRel.congr_computes (hF ts htt) hAllB (hf₁.at hf₂ hκ _ _)).2 (hSo.1 ts us hts)
      refine ⟨hmark ▸ NestRel.induction hd hK (hF ts htt) hAllB _ _ hF₀,
        fun h => absurd h (hmark ▸ hν), fun y hy => ?_,
        hP.head ((TelRel.eqSubst_iff_plain hd hΘ ts us).1 hts)⟩
      have hmk : B'.nest mark (Nesting.liftN ps'.length ν') = .direct (lf y) := by
        rw [hmark]
        exact (Term.nest_marks_of_blockNest_direct names lf _ hy).1
      have hFt := hF ts htt
      rw [hmk] at hFt
      have key : ∀ {s' τ A G}, NestRel sig ι n (fun m _ => levelRel sig ι m) s' τ A G →
          τ = .direct (lf y) → G = lf y A := by
        intro s' τ A G h e
        cases h with
        | direct => cases e; rfl
        | _ => cases e
      exact key hFt rfl ▸ hF₀
    | there hp =>
      exact (NestDesRel.induction hd hK hlf hmark (hG (f₁ d' ps')) (Nesting.lift_rel₃ hAll)
        hSo.2 hf₁.tail hf₂.tail).apply (Nesting.lift_rel₃ hRel)
        (hP.tail_inner _ _ fun hB h =>
          absurd (Term.nest_marks_eq_plain_of_rel (Nesting.liftN_rel₃ _ hRel) hB h)
            (hmark ▸ hν)) hp hσ₁ hσ₂
termination_by structural _ _ _ _ _ _ h => h

end

/-! ## Recursive Results at a Nested Destructor -/

/-- Results at a type whose positions do not hold `N` are the same at a motive more for `N`. -/
theorem ResultSoundAt.agree {ρ₁ ρ₂ ρ₁' ρ₂' : Lifting 0 [] []} {φ₁ φ₂ φ₁' φ₂' : BlockResults 0 []}
    {P : Name → Prop} (h₁ : Lifting.AgreesOn P ρ₁' ρ₁) (h₂ : Lifting.AgreesOn P ρ₂' ρ₂)
    (hφ₁ : ∀ E, P E → φ₁ E = φ₁' E) (hφ₂ : ∀ E, P E → φ₂ E = φ₂' E) {ν : Nest Name}
    (hν : ∀ E, ν.Holds E → P E) {A₁ A₂ t₁ t₂ : Term 0 []}
    (h : ResultSoundAt sig ι v ρ₁ ρ₂ φ₁ φ₂ ν A₁ A₂ t₁ t₂) :
    ResultSoundAt sig ι v ρ₁' ρ₂' φ₁' φ₂' ν A₁ A₂ t₁ t₂ :=
  fun e₁ e₂ A' m r₁ r₂ hL hA' => h e₁ e₂ A' m (r₁.agree hν h₁ hφ₁) (r₂.agree hν h₂ hφ₂)
    (hL.agree hν h₁) hA'

/-- The relation of the types at the positions where the name `N` stands for the type `D` of a block
whose instances `P` relates, and the other names for the positions that `E` relates. -/
def IndexRel.mark (E : IndexRel (Term 0 [])) (P : Name → Term 0 [] → Term 0 [] → Prop)
    (D N : Name) : IndexRel (Term 0 []) := fun F A₁ A₂ =>
  (F = N ∧ ∃ B₁ B₂, P D B₁ B₂ ∧ Term.LevelEquiv B₁ A₁ ∧ Term.LevelEquiv B₂ A₂) ∨
    (F ≠ N ∧ E F A₁ A₂)

theorem IndexRel.mark_levelEquiv {E : IndexRel (Term 0 [])}
    {P : Name → Term 0 [] → Term 0 [] → Prop} {D N : Name}
    (hE : ∀ D A₁ A₂ A₁' A₂', E D A₁ A₂ → Term.LevelEquiv A₁ A₁' → Term.LevelEquiv A₂ A₂' →
      E D A₁' A₂') :
    ∀ F A₁ A₂ A₁' A₂', E.mark P D N F A₁ A₂ → Term.LevelEquiv A₁ A₁' → Term.LevelEquiv A₂ A₂' →
      E.mark P D N F A₁' A₂' := by
  rintro F A₁ A₂ A₁' A₂' (⟨hF, B₁, B₂, hP, h₁, h₂⟩ | ⟨hF, h⟩) e₁ e₂
  · exact .inl ⟨hF, B₁, B₂, hP, h₁.trans e₁, h₂.trans e₂⟩
  · exact .inr ⟨hF, hE _ _ _ _ _ h e₁ e₂⟩

section

variable {l : Nat} {names : List Name} {D N : Name} {Δ : Scope} {nms : List Name}
  {ds : Destructors l Δ nms} {d : Name} {p q ς : Grade} {ps : List Parameter} {Ξ : Scope}
  {Θ : Telescope l Ξ ps} {B : Term l (Ξ.extend ps.length)} {ψ : ResultOwnership Grade ps.length}

/-- Two results of a destructor whose positions are related, those of the type of the block by `P`,
have related positions when a name that the other ones do not hold stands for the type. -/
theorem NestPos.mark {E : IndexRel (Term 0 [])} {P : Name → Term 0 [] → Term 0 [] → Prop}
    (hD : D ∈ names) (hpos : ds.Pos d p q ς Ξ Θ B ψ) (hB : (B.blockNest names).HoldsOnly D)
    {νs : List (Nest Name)} (hN : ∀ μ ∈ νs, ¬ μ.Holds N) {T₁ T₂ : Term 0 []} {κ : Universe 0}
    (hP : NestPos sig ι (Sum.elim E P) .below κ
        (B.nest (Nest.marks names .inr) (Nesting.liftN ps.length
          (Nesting.map .inl (hpos.nesting (Nesting.ofArgs νs)))))
        (B.nest (Nest.marks names .inr) (Nesting.liftN ps.length
          (Nesting.map .inl (hpos.nesting (Nesting.ofArgs νs))))) T₁ T₂) :
    NestPos sig ι (E.mark P D N) .below κ (B.nest (Nest.marks [D] fun _ => N)
        (Nesting.liftN ps.length (hpos.nesting (Nesting.ofArgs νs))))
      (B.nest (Nest.marks [D] fun _ => N)
        (Nesting.liftN ps.length (hpos.nesting (Nesting.ofArgs νs)))) T₁ T₂ := by
  rw [Term.nest_marks_singleton (α := Name ⊕ Name) hD .inr (Nesting.liftN ps.length
    (Nesting.map (α := Name) (β := Name ⊕ Name) .inl (hpos.nesting (Nesting.ofArgs νs)))) B hB]
    at hP
  let r : Name ⊕ Name → Name → Prop := fun a b =>
    Sum.elim (fun F => F = b ∧ F ≠ N) (fun F => F = D ∧ b = N) a
  have hr : Nest.Rel r
    (B.nest (Nest.marks [D] .inr) (Nesting.liftN ps.length
        (Nesting.map .inl (hpos.nesting (Nesting.ofArgs νs)))))
    (B.nest (Nest.marks [D] fun _ => N)
      (Nesting.liftN ps.length (hpos.nesting (Nesting.ofArgs νs)))) := by
    have hall : Nesting.All (· ≠ N) (hpos.nesting (Nesting.ofArgs νs)) :=
      hpos.nesting_all (Nesting.ofArgs_rel₃ (Nest.ListRel₃.all_of_holds νs fun μ hμ a ha e =>
        hN μ hμ (e ▸ ha)))
    refine Term.nest_marks_rel₃ (fun F => ?_) (Nesting.liftN_rel₃ _ fun e x => ?_) B
    · by_cases hF : F ∈ [D]
      · exact .inr ⟨.inr F, N, N, by simp only [Nest.marks, hF, ite_true],
          by simp only [Nest.marks, hF, ite_true], by simp only [Nest.marks, hF, ite_true],
          List.mem_singleton.1 hF, rfl⟩
      · exact .inl ⟨by simp only [Nest.marks, hF, ite_false],
          by simp only [Nest.marks, hF, ite_false], by simp only [Nest.marks, hF, ite_false]⟩
    · have := Nest.All.map_rel₃ (p := (· ≠ N)) (r := fun a b _ => r a b) (f := .inl) (g := id)
        (h := id) (fun F hF => ⟨rfl, hF⟩) (hall e x)
      rwa [Nest.map_id] at this
  refine NestPos.transport ?_ ?_ hr hr hP
  · rintro (F | F) b b' h h'
    · exact h.1.symm.trans h'.1
    · exact h.2.trans h'.2.symm
  · rintro (F | F) b A₁ A₂ h h'
    · obtain ⟨rfl, hF⟩ := h
      exact .inr ⟨hF, h'⟩
    · obtain ⟨rfl, rfl⟩ := h
      exact .inl ⟨rfl, _, _, h', .refl _, .refl _⟩

/-- The result of a destructor that holds a type of the block holds the name that stands for it. -/
theorem Destructors.Pos.lifted_mark_ne_plain (hD : D ∈ names)
    (hpos : ds.Pos d p q ς Ξ Θ B ψ) (hB : (B.blockNest names).HoldsOnly D)
    (hne : B.blockNest names ≠ .plain) (νs : List (Nest Name)) :
    (B.nest (Nest.marks [D] fun _ => N) (Nesting.liftN ps.length
      (hpos.nesting (Nesting.ofArgs νs)))).lifted N.only ≠ .plain := fun hpl => by
  have hN : (B.nest (Nest.marks [D] fun _ => N)
      (Nesting.liftN ps.length (hpos.nesting (Nesting.ofArgs νs)))).Holds N :=
    Term.holds_of_marked _ B fun h => hne ((Term.nest_marks_singleton hD id _ B hB).trans h)
  have := hN.of_lifted hpl
  simp [Name.only] at this

end

theorem NestedResultOracle.of_sound {ρ₁ ρ₂ : Lifting 0 [] []} {φ₁ φ₂ : BlockResults 0 []}
    {E : IndexRel (Term 0 [])}
    (hE : ∀ D A₁ A₂ A₁' A₂', E D A₁ A₂ → Term.LevelEquiv A₁ A₁' → Term.LevelEquiv A₂ A₂' →
      E D A₁' A₂')
    {νs : List (Nest Name)} {τs : List (Nest NestLeaf)}
    (hνs : Nest.ListRel₃ (fun a b _ => ResultLeaf sig ι v ρ₁ ρ₂ φ₁ φ₂ E a b) νs τs τs)
    {l : Nat} {names : List Name} {D : Name} (hD : D ∈ names) {lf : Name → NestLeaf}
    (hlf : ∀ y, LeafCongr sig ι (lf y)) {Δ : Scope} {nms : List Name} {ds : Destructors l Δ nms}
    {d : Name} {p q ς : Grade} {ps : List Parameter} {Ξ : Scope} {Θ : Telescope l Ξ ps}
    {B : Term l (Ξ.extend ps.length)} {ψ : ResultOwnership Grade ps.length}
    (hpos : ds.Pos d p q ς Ξ Θ B ψ) (hB : (B.blockNest names).HoldsOnly D)
    (hne : B.blockNest names ≠ .plain) (hvq : v.quality = .type)
    {P : Name → Term 0 [] → Term 0 [] → Prop}
    {V : Term 0 [] → Term 0 [] → Term 0 [] → Term 0 [] → Prop}
    (hV : ∀ B₁ B₂ A₁ A₂ s₁ s₂, P D B₁ B₂ → Term.LevelEquiv B₁ A₁ → Term.LevelEquiv B₂ A₂ →
      lf D B₁ s₁ s₂ → V A₁ s₁ A₂ s₂)
    {T₁ T₂ o₁ o₂ : Term 0 []}
    (hs : NestResultsSound sig ι (B.nest (Nest.marks names lf)
      (Nesting.liftN ps.length (hpos.nesting (Nesting.ofArgs τs)))) T₁ o₁ o₂) {κ : Universe 0}
    (hP : NestPos sig ι (Sum.elim E P) .below κ
        (B.nest (Nest.marks names .inr) (Nesting.liftN ps.length
          (Nesting.map .inl (hpos.nesting (Nesting.ofArgs νs)))))
        (B.nest (Nest.marks names .inr) (Nesting.liftN ps.length
          (Nesting.map .inl (hpos.nesting (Nesting.ofArgs νs))))) T₁ T₂)
    (hh : ∀ mark : Name → Option Name, T₁.SameHeads Level.ListEquiv
        (B.nest mark (Nesting.liftN ps.length (hpos.nesting (Nesting.ofArgs νs)))) T₂)
    {A₁ A₂ : Term 0 []} (h₁ : Term.LevelEquiv T₁ A₁) (h₂ : Term.LevelEquiv T₂ A₂) :
    NestedResultOracle sig ι v ρ₁ ρ₂ φ₁ φ₂ νs V (fun N => B.nest (Nest.marks [D] fun _ => N)
      (Nesting.liftN ps.length (hpos.nesting (Nesting.ofArgs νs)))) A₁ A₂ o₁ o₂ := by
  intro N hN ρ₁' ρ₂' τ₁ τ₂ φ₁' φ₂' hρ₁ hρ₂ hφ₁ hφ₂ hτ a₁ a₂ ha₁ ha₂ R X₁ X₂ hleaf
  have hE₀ := IndexRel.mark_levelEquiv (P := P) (D := D) (N := N) hE
  have hνs' := hνs.and_holds (p := (· ≠ N)) fun μ hμ a ha e => hN μ hμ (e ▸ ha)
  rw [Term.nest_marks_singleton hD lf _ B hB] at hs
  have hrel : Nest.Rel
      (ResultResumedLeaf sig ι v ρ₁' ρ₂' τ₁ τ₂ φ₁' φ₂' (E.mark P D N) N.only a₁ a₂ R X₁ X₂)
      (B.nest (Nest.marks [D] fun _ => N)
        (Nesting.liftN ps.length (hpos.nesting (Nesting.ofArgs νs))))
      (B.nest (Nest.marks [D] lf)
        (Nesting.liftN ps.length (hpos.nesting (Nesting.ofArgs τs)))) := by
    refine Term.nest_marks_rel₃ (fun F => ?_) (Nesting.liftN_rel₃ _
      (hpos.nesting_rel₃ (Nesting.ofArgs_rel₃ (hνs'.imp fun F y _ h => ?_)))) B
    · by_cases hF : F ∈ [D]
      · refine .inr ⟨N, lf F, lf F, by simp only [Nest.marks, hF, ite_true],
          by simp only [Nest.marks, hF, ite_true], by simp only [Nest.marks, hF, ite_true], ?_⟩
        cases List.mem_singleton.1 hF
        rintro A₁ A₂ (⟨-, B₁, B₂, hP, h₁, h₂⟩ | ⟨h, -⟩) s₁ s₂ hs
        · refine ⟨fun h => by simp [Name.only] at h, fun _ => hleaf _ _ _ _ (hV _ _ _ _ _ _ hP h₁ h₂
            (((hlf _).2 _ _ h₁).symm ▸ hs))⟩
        · exact absurd rfl h
      · exact .inl ⟨by simp only [Nest.marks, hF, ite_false],
          by simp only [Nest.marks, hF, ite_false], by simp only [Nest.marks, hF, ite_false]⟩
    · obtain ⟨hF, h⟩ := h
      rintro A₁ A₂ (⟨h', -⟩ | ⟨-, hA⟩) s₁ s₂ hs
      · exact absurd h' hF
      · refine ⟨fun _ => (h A₁ A₂ hA s₁ s₂ hs).agree hρ₁ hρ₂ hφ₁ hφ₂ fun G hG => ?_,
          fun h' => absurd (ite_eq_right hF) h'⟩
        cases hG
        exact hF
  exact (hs.apply hE₀ hτ ha₁ ha₂ hrel (hP.mark hD hpos hB hN) nofun (hh _) A₁ A₂ h₁ h₂).2
    (hpos.lifted_mark_ne_plain hD hB hne νs) rfl hvq

/-! ## Recursive Results at an Instance -/

theorem NestResultsSound.codata (he : LiftingPremises sig ι) {n : Nat}
    {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hI : decl.AsMany qs ls ps) (hadm : decl.constraint hI.inst)
    {as : InstanceArgs 0 [] decl.scope} {τs : List (Nest NestLeaf)} {lf : Name → NestLeaf}
    (hlf : ∀ y, LeafCongr sig ι (lf y))
    (hS : ∀ {ls' : List (Level 0)} (hI' : decl.AsMany qs ls' ps)
      (as' : InstanceArgs 0 [] decl.scope) (t₁ t₂ : Term 0 []),
      lf D (.inst D qs ls' ps as') t₁ t₂ → ∀ l₁ a₁ l₂ a₂,
        DestructorResults sig ι (NestResultsSound sig ι) n decl.names lf
          ((T.body hI.inst).substLevels hI'.levelSubst) as'.toSubst (Nesting.ofArgs τs)
          (t₁.observation (Δ := decl.scope) D qs l₁ ps a₁)
          (t₂.observation (Δ := decl.scope) D qs l₂ ps a₂))
    {t₁ t₂ : Term 0 []} (ht : lf D (.inst D qs ls ps as) t₁ t₂) :
    NestResultsSound sig ι (.inst τs) (.inst D qs ls ps as) t₁ t₂ := by
  have hd := he.distinct
  have hord := he.order
  have hDn : D ∈ decl.names := h.2.2 ▸ TypeDeclaration.codata_name_mem_names h.2.1
  obtain ⟨hdecl, hT, hTn⟩ := id h
  refine ⟨?_⟩
  intro v E hE ρ₁ ρ₂ τ₁ τ₂ φ₁ φ₂ β f hτ a₁ a₂ ha₁ ha₂ R X₁ X₂ ν hν A₂ use κ hP huse hh A₁' A₂' h₁ h₂
  cases hν with
  | inst hνs =>
  rename_i νs
  have hh' := hh.atLevels h₁ h₂
  obtain ⟨ls₁, as₁, rfl, hls₁, -⟩ := h₁.symm.inst_inv_right
  have hI₁ := hI.levelEquiv hls₁.symm
  obtain ⟨ls₂, as₂, hI₂, rfl, hls, hpl, hD, hpre, P, hP', hu, hSP⟩ :=
    (NestPos.levelEquiv hd hE (.refl _) hP h₁ h₂).codata_inv hd h hI₁ huse
  obtain ⟨_, _, _, _, _, _, _, _, e, e', -, hha⟩ := hh'
  cases e
  cases e'
  replace ht := ((hlf D).2 _ _ h₁) ▸ ht
  have hTrue : Nesting.Rel (fun (_ : Name) (_ : NestLeaf) => True)
      (Nesting.ofArgs (Δ := decl.scope) νs) (Nesting.ofArgs τs) :=
    Nesting.ofArgs_rel₃ (hνs.imp fun _ _ _ _ => trivial)
  refine ⟨fun hfp => ?_, fun hf hu hvq => ?_⟩
  rotate_left
  · refine ResultResumedAt.of_source (n := n) hd hord hvq h hI₁ (hpl hu) hadm hls ha₁ ha₂ hf hτ hha
      fun Z₁ Z₂ hZ₁ hZ₂ X' Y₁ Y₂ d p q ς ps₁ Ξ Θ B ψ hpos => ?_
    have hSP' := hSP T hT ls₁ ls₂ hI₁ as₁ as₂ (hTn ▸ hP')
    obtain ⟨SΘ, hΘ, hs⟩ := (hS hI₁ as₁ t₁ t₂ ht ls₁ as₁ ls₂ as₂).pos hTrue hSP' hha.toSubst hpos
    refine ⟨SΘ, hΘ, fun ts us hts => ?_⟩
    obtain ⟨hs₁, -, -, hs₃, hs₄⟩ := hs ts us hts _ _ _ _ rfl rfl rfl rfl
    have hB := (hpl hu).pos hpos
    rw [Term.nest_marks_of_blockNest decl.names lf (fun _ _ => rfl) _ B hB] at hs₁
    rw [← Nesting.map_liftN] at hs₃
    subst hu
    have := hs₁.apply hE (hτ.map (.inl (β := Name))) (ResumeAction.closed_sum ha₁ hZ₁)
      (ResumeAction.closed_sum ha₂ hZ₂)
      (Term.nest_rel₃ (Nesting.liftN_rel₃ _ (hpos.nesting_rel₃ (Nesting.ofArgs_rel₃
        (hνs.imp fun _ _ _ h => h.sum Z₁ Z₂ X' Y₁ Y₂)))) B)
      (hs₃.of_blockNest_plain hB) nofun (hs₄ _) _ _ (.refl _)
      (Destructors.Pos.result_atLevels hI₁ hls (.refl _) hpos us)
    exact ⟨this.1, fun h => this.2 h rfl hvq⟩
  replace hνs := ResultResumedLeaf.unresumed_args hfp hνs
  intro x₁ x₂ Ax mx r₁ r₂ hLx hAx
  obtain ⟨_, _, _, _, _, _, _, _, -, -, hvn, -⟩ := r₁.inst_inv hd h
  obtain ⟨_, _, _, _, -, -, -, hqv, -⟩ := hLx.inst_inv hd (fun _ h => h) h.1 hDn hI₁
  -- The terms that the equality relates at instances at the uniform arguments of the two types.
  let C : Args 0 [] decl.varyingParams → Term 0 [] → Args 0 [] decl.varyingParams → Term 0 [] →
      Prop := fun b₁ t₁ b₂ t₂ => ∃ B₁ B₂, P D B₁ B₂ ∧
    Term.LevelEquiv B₁ (.inst D qs ls₁ ps ((as₁.uniform decl.varying).withVarying b₁)) ∧
    Term.LevelEquiv B₂ (.inst D qs ls₂ ps ((as₂.uniform decl.varying).withVarying b₂)) ∧
    lf D B₁ t₁ t₂
  have hC₀ : C (as₁.varying decl.varying) t₁ (as₂.varying decl.varying) t₂ :=
    ⟨_, _, hP', by rw [InstanceArgs.withVarying_split]; exact .refl _,
      by rw [InstanceArgs.withVarying_split]; exact .refl _, ht⟩
  have hRS := ResultSoundAt.inst (v := v) (n := n) (as₁ := as₁.uniform decl.varying)
    (as₂ := as₂.uniform decl.varying) he h hI₁ hI₂ hls hpre hadm hD
    (fun hn => hqv.resolve_left fun hdir => hn (hdir T h.2.1 h.2.2 _))
    (hha.uniform _) hτ.results C
    (fun b₁ t₁ b₂ t₂ hC d p q ς ps₁ Ξ Θ B ψ hpos => by
      obtain ⟨B₁, B₂, hPB, e₁, e₂, hl⟩ := hC
      have hhB : B₁.SameHeads Level.ListEquiv (.inst νs) B₂ :=
        Term.SameHeads.atLevels ⟨_, _, _, _, _, _, _, _, rfl, rfl, hls,
          InstanceArgs.SameHeads.withVarying (R := Level.ListEquiv) decl.varying νs
            (hha.uniform decl.varying) hvn b₁ b₂⟩ e₁.symm e₂.symm
      obtain ⟨lB₁, aB₁, rfl, hlB₁, haB₁⟩ := e₁.inst_inv_right
      obtain ⟨lB₂, aB₂, rfl, hlB₂, haB₂⟩ := e₂.inst_inv_right
      have hIB := hI₁.levelEquiv hlB₁.symm
      obtain ⟨_, _, _, _, _, _, _, _, e, e', -, hhB⟩ := hhB
      cases e
      cases e'
      have hSP' := hSP T hT lB₁ lB₂ hIB aB₁ aB₂ (hTn ▸ hPB)
      obtain ⟨SΘ, hΘ, hs⟩ := (hS hIB aB₁ t₁ t₂ hl ls₁
        ((as₁.uniform decl.varying).withVarying b₁) ls₂
        ((as₂.uniform decl.varying).withVarying b₂)).pos hTrue hSP' hhB.toSubst hpos
      refine ⟨SΘ, Destructors.Pos.telRel_atLevels hd hIB hlB₁ haB₁ hpos hΘ,
        fun ts us hts A₁ A₂ o₁ o₂ eA₁ eA₂ eo₁ eo₂ => ?_⟩
      obtain ⟨hs₁, -, hs₂, hs₃, hs₄⟩ := hs ts us hts _ _ _ _ rfl rfl eo₁ eo₂
      have l₁ := eA₁ ▸ Destructors.Pos.result_atLevels (D := D) (t := t₁) hIB hlB₁ haB₁ hpos ts
      have l₂ := eA₂ ▸ Destructors.Pos.result_atLevels (D := D) (t := t₂) hIB (hlB₁.trans hls) haB₂
        hpos us
      have hV : ∀ B₁ B₂ A₁ A₂ s₁ s₂, B.blockNest decl.names ≠ .plain → P D B₁ B₂ →
          Term.LevelEquiv B₁ A₁ → Term.LevelEquiv B₂ A₂ → lf D B₁ s₁ s₂ →
            AtVarying decl.varying C A₁ s₁ A₂ s₂ := by
        intro B₁ B₂ A₁ A₂ s₁ s₂ hne hP h₁ h₂ hl _ _ _ _ _ _ _ _ _ _ cs₁ cs₂ e₁ e₂
        obtain ⟨_, _, h₁', h₂'⟩ := hu (fun hpl => hne (hpl.pos hpos)) D _ _ hP
        exact ⟨_, _, hP, h₁'.withVarying_of_inst (e₁ ▸ h₁), h₂'.withVarying_of_inst (e₂ ▸ h₂), hl⟩
      refine ⟨fun hB => ?_, fun hB => ?_, fun hne hvq => ?_⟩
      · rw [Term.nest_marks_of_blockNest decl.names lf (fun _ _ => rfl) _ B hB] at hs₁
        rw [← Nesting.map_liftN] at hs₃
        exact hs₁.equal hE hτ.results
          (Term.nest_rel₃ (Nesting.liftN_rel₃ _ (hpos.nesting_rel₃ (Nesting.ofArgs_rel₃ hνs))) B)
          (hs₃.of_blockNest_plain hB) (NestUse.inner_ne_map huse) (hs₄ _) l₁ l₂
      · exact hV _ _ _ _ _ _ (hB ▸ nofun) (hs₃.of_blockNest_direct hB) l₁ l₂ (hs₂ D hB)
      · have hi : use.inner = .below := by cases use <;> first | rfl | exact absurd rfl huse
        rw [hi] at hs₃
        exact NestedResultOracle.of_sound hE hνs hDn hlf hpos
          ((hD.holdsOnly).pos hpos) hne hvq (fun B₁ B₂ A₁ A₂ s₁ s₂ => hV B₁ B₂ A₁ A₂ s₁ s₂ hne)
          hs₁ hs₃ hs₄ l₁ l₂)
    hC₀
  rw [InstanceArgs.withVarying_split, InstanceArgs.withVarying_split] at hRS
  exact hRS x₁ x₂ Ax mx r₁ r₂ hLx hAx

/-! ## Recursive Results of a Field -/

theorem NestResultsSound.induction (he : LiftingPremises sig ι) :
    ResultsInduction sig ι (NestResultsSound sig ι) where
  plain := .plain
  direct := .direct
  codata := .codata he
  data h := by
    refine ⟨?_⟩
    intro v E hE ρ₁ ρ₂ τ₁ τ₂ φ₁ φ₂ β f hτ a₁ a₂ ha₁ ha₂ R X₁ X₂ ν hν A₂ use κ hP huse hh A₁' A₂'
      h₁ h₂
    cases hν with
    | inst _ =>
      obtain ⟨_, _, rfl, -, -⟩ := h₁.symm.inst_inv_right
      refine ⟨fun _ => ResultSoundAt.data he.distinct h, fun _ _ _ => ?_⟩
      intro e₁ _ _ _ _ _ hN₁
      generalize hA : Term.inst _ _ _ _ _ = A at hN₁
      cases hN₁ with
      | inst h' => exact (he.distinct.inst_data_codata h h' hA).elim

theorem NestRel.sound (he : LiftingPremises sig ι) {n : Nat} {s : Quality} {τ : Nest NestLeaf}
    {A : Term 0 []} {F : TermRel} (h : NestRel sig ι n (fun m _ => levelRel sig ι m) s τ A F)
    (hτ : Nest.All (fun x => LeafCongr sig ι x) τ) (t₁ t₂ : Term 0 []) (ht : F t₁ t₂) :
    NestResultsSound sig ι τ A t₁ t₂ :=
  NestRel.induction he.distinct (NestResultsSound.induction he) h hτ t₁ t₂ ht

end Sic.Core
