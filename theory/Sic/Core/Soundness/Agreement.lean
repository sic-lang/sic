module

public import Sic.Core.Resumption.Agreement
public import Sic.Core.Typing
import Sic.Core.Soundness.Nesting
import Sic.Core.Substitution.Nesting
import Sic.Core.Typing.Agreement
import Sic.Core.Typing.Induction
import Sic.Core.Typing.Presuppositions
import Sic.Core.Typing.Signature

/-!
# Agreement of the Destructors of a Block

This module proves that the resumed nesting of the result of each destructor of a codata type of a
well-formed signature agrees with its nesting, `ResumedNest.Agreeable`, at any values of its levels
and any substitution of its variables, so that the erasure of a corecursor resumes its branch at
the nesting at which its observation does.

The result of a destructor without position has no resumed nesting, and that of a recursive
destructor is a position that holds the type of its result.
The result of a nested destructor is its type over the type variables of the block, at the
abstractions of the types of the block: its resumed nesting and its nesting are those of this type
at the positions of these variables, by the declarations before the block.

ADE have no declared types, and no corecursor.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

/-- The resumed nesting of the result of each destructor of `d̄` through the maps `maps` agrees
with its nesting in the block whose names are `names`, at any values of its levels and any
substitution of its variables. -/
def Destructors.Agreeable (sig : Signature) (maps : ResumedMaps) (names : List Name) {k' : Nat} :
    {Γ : Scope} → {ns : List Name} → Destructors k' Γ ns → Prop
  | _, _, .nil => True
  | Γ, _, .cons (ps := ps₁) _ _ _ _ B _ _ ds =>
    (∀ (L : Fin k' → Level 0) {Γ' : Scope} (φ : Subst 0 Γ' (Γ.extend ps₁.length)),
      ResumedNest.Agreeable sig (ResumedNest.positionLeaf names)
        (B.resumedNest maps (ResumedNest.positions names) ResumedNesting.plain)
        (B.blockNest names) ((B.substLevels L).subst φ)) ∧
      Destructors.Agreeable sig maps names ds

variable {sig : Signature} {names : List Name} {maps : ResumedMaps}

theorem Destructors.Agreeable.rename {k' : Nat} {Γ Γ' : Scope} (α : Ren Γ' Γ) :
    {ns : List Name} → {ds : Destructors k' Γ ns} → ds.Agreeable sig maps names →
      (ds.rename α).Agreeable sig maps names
  | _, .nil, _ => by simp only [Destructors.rename, Destructors.Agreeable]
  | _, .cons .., h => by
    simp only [Destructors.rename, Destructors.Agreeable] at h ⊢
    refine ⟨fun L Γ'' φ => ?_, Destructors.Agreeable.rename (Ren.lift α) h.2⟩
    rw [Term.resumedNest_rename, Term.blockNest_rename, Term.substLevels_rename,
      Term.subst_rename_of (fun _ => rfl)]
    exact h.1 L _

theorem Destructors.Agreeable.pos {k' : Nat} {d : Name} {p q ς : Grade} {ps' : List Parameter} :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors k' Γ ns} → {Ξ : Scope} →
      {Θ : Telescope k' Ξ ps'} → {B : Term k' (Ξ.extend ps'.length)} →
      {ψ : ResultOwnership Grade ps'.length} →
      ds.Agreeable sig maps names → Destructors.Pos d p q ς ds Ξ Θ B ψ →
      ∀ (L : Fin k' → Level 0) {Γ' : Scope} (φ : Subst 0 Γ' (Ξ.extend ps'.length)),
        ResumedNest.Agreeable sig (ResumedNest.positionLeaf names)
          (B.resumedNest maps (ResumedNest.positions names) ResumedNesting.plain)
          (B.blockNest names) ((B.substLevels L).subst φ)
  | _, _, _, _, _, _, _, h, .here => by
    simp only [Destructors.Agreeable] at h
    exact h.1
  | _, _, _, _, _, _, _, h, .there hd => by
    simp only [Destructors.Agreeable] at h
    exact Destructors.Agreeable.pos h.2 hd

/-- The result of a nested destructor, its type `A₀` over the type variables of the block at their
abstractions, has a resumed nesting that agrees with its nesting, by the declarations of the
signature `Σ'` before the block. -/
theorem Term.agreeable_blockFamilies {sig' : Signature} (hsig : WfSig sig')
    (hs : ∀ decl', Entry.typeDeclaration decl' ∈ sig' → Entry.typeDeclaration decl' ∈ sig)
    {decl : TypeDeclaration} (fresh : ∀ e ∈ sig', ∀ D ∈ decl.names, D ∉ e.names)
    (ι : Instance decl.sorts decl.grades) {Γ : Scope}
    (as : InstanceArgs decl.levels Γ decl.scope) {ctx : Context decl.levels _} {κ₁ : Universe _}
    {A₀ : Term decl.levels (Γ.extendBy (.family decl.varyingParams) decl.names.length)}
    (hA₀ : HasType sig' ctx A₀ (.sort κ₁))
    (hpos : ∀ {e : Scope.Entry}
      (z : Var (Scope.extendBy [] (.family decl.varyingParams) decl.names.length) e),
      Term.Positive (sig'.MapsIn decl) (Ren.liftBy _ _ Ren.empty z) A₀)
    (L : Fin decl.levels → Level 0) {Γ' : Scope} (φ : Subst 0 Γ' Γ) :
    ResumedNest.Agreeable sig (ResumedNest.positionLeaf decl.names)
      ((A₀.subst (decl.blockFamilies ι as)).resumedNest (Signature.resumedMaps sig')
        (ResumedNest.positions decl.names) ResumedNesting.plain)
      ((A₀.subst (decl.blockFamilies ι as)).blockNest decl.names)
      (((A₀.subst (decl.blockFamilies ι as)).substLevels L).subst φ) := by
  let mark : Name → Option Name := Nest.marks decl.names id
  let νX : Nesting Name (Γ.extendBy (.family decl.varyingParams) decl.names.length) :=
    fun x => (decl.blockFamilies ι as x).nest mark Nesting.plain
  let ϰX : ResumedNesting (Γ.extendBy (.family decl.varyingParams) decl.names.length) :=
    fun x => (decl.blockFamilies ι as x).resumedNest (Signature.resumedMaps sig')
      (ResumedNest.positions decl.names) ResumedNesting.plain
  have context_plain : ∀ {e : Scope.Entry} (y : Var Γ e),
      νX (Ren.weakenBy _ decl.names.length y) = .plain ∧
        ϰX (Ren.weakenBy _ decl.names.length y) = .plain := fun y => by
    refine ⟨?_, ?_⟩
    · show (decl.blockFamilies ι as _).nest mark Nesting.plain = _
      rw [TypeDeclaration.blockFamilies, Subst.snocNames_weakenBy]
      rfl
    · show (decl.blockFamilies ι as _).resumedNest _ _ ResumedNesting.plain = _
      rw [TypeDeclaration.blockFamilies, Subst.snocNames_weakenBy]
      rfl
  have type_var : ∀ (z : Var (Scope.extendBy [] (.family decl.varyingParams) decl.names.length)
      (.family decl.varyingParams)),
      ∃ D, D ∈ decl.names ∧ νX (Ren.liftBy _ _ Ren.empty z) = .direct D ∧
        ϰX (Ren.liftBy _ _ Ren.empty z) = .direct (decl.names.idxOf D) ∧
        decl.blockFamilies ι as (Ren.liftBy _ _ Ren.empty z) =
          decl.blockInstance ι D (as.boundVarying decl.varying) := fun z => by
    obtain ⟨D, hD, h⟩ := Subst.snocNames_liftBy decl.names z
    refine ⟨D, hD, ?_, ?_, h _ _⟩
    · show (decl.blockFamilies ι as _).nest mark Nesting.plain = _
      rw [TypeDeclaration.blockFamilies, h, TypeDeclaration.blockInstance, Term.nest]
      have hm : mark D = some D := by
        show (if D ∈ decl.names then some D else none) = some D
        simp only [hD, ite_true]
      rw [hm]
    · show (decl.blockFamilies ι as _).resumedNest _ _ ResumedNesting.plain = _
      rw [TypeDeclaration.blockFamilies, h, TypeDeclaration.blockInstance]
      simp only [Term.resumedNest, Nest.marks, hD, ↓reduceIte]
  have hNM : Subst.NestsMarked mark (decl.blockFamilies ι as) νX Nesting.plain := by
    intro b x
    rcases Var.cases_extendBy _ x with ⟨y, rfl⟩ | ⟨z, rfl⟩
    · exact .inr ⟨y, Args.bound _, Subst.snocNames_weakenBy (fun x => Var.eta x) _ decl.names y,
        (context_plain y).1.symm⟩
    · obtain rfl := Var.extendBy_entry _ z
      obtain ⟨D, hD, hν, -, hX⟩ := type_var z
      refine .inl ⟨_, D, _, _, _, _, D, hX, ?_, hν⟩
      show (if D ∈ decl.names then some D else none) = some D
      simp only [hD, ite_true]
  have hRM : Subst.ResumedNestsMarked (ResumedNest.positions decl.names)
      (decl.blockFamilies ι as) ϰX ResumedNesting.plain := by
    intro b x
    rcases Var.cases_extendBy _ x with ⟨y, rfl⟩ | ⟨z, rfl⟩
    · exact .inr ⟨y, Args.bound _, Subst.snocNames_weakenBy (fun x => Var.eta x) _ decl.names y,
        (context_plain y).2.symm⟩
    · obtain rfl := Var.extendBy_entry _ z
      obtain ⟨D, hD, -, hϰ, hX⟩ := type_var z
      exact .inl ⟨_, D, _, _, _, _, hX, by simp only [Nest.marks, hD, ↓reduceIte, hϰ]⟩
  have hmark : ∀ e ∈ sig', ∀ D ∈ e.names, mark D = none := fun e he D hD => by
    have hn : D ∉ decl.names := fun h => fresh e he D h hD
    show (if D ∈ decl.names then some D else none) = none
    simp only [hn, ite_false]
  have hA₀pl : A₀.nest mark Nesting.plain = .plain := by
    rw [Term.nest_of_fresh mark hmark A₀ hA₀]
    exact Term.nest_plain (fun _ _ => rfl) A₀
  rw [Term.blockNest, Term.nest_subst_marked hNM, Term.nest_of_fresh mark hmark A₀ hA₀,
    Term.resumedNest_subst_marked hRM,
    Term.resumedNest_marks_of_blockNest _ (fun _ _ => rfl) _ A₀ hA₀pl,
    Term.substLevels_subst_of (θ' := fun x => (decl.blockFamilies ι as x).substLevels L)
      (fun _ => rfl), Term.subst_subst_of (fun _ => rfl)]
  refine Term.agreeable_of (Signature.instancesAgree sig' hsig hs)
    (by rintro _ _ rfl; rfl) L A₀ hA₀.instanced ϰX νX
    (fun x => ((decl.blockFamilies ι as x).substLevels L).subst (Subst.liftN _ φ))
    (fun e x hx => ?_) (fun x => ?_)
  · rcases Var.cases_extendBy _ x with ⟨y, rfl⟩ | ⟨z, rfl⟩
    · exact absurd (context_plain y).1 hx
    · obtain rfl := Var.extendBy_entry _ z
      exact Term.Positive.hasMapAt (Λ := Nesting.plain) (fun _ _ => rfl) (hpos z) hA₀pl
  · rcases Var.cases_extendBy _ x with ⟨y, rfl⟩ | ⟨z, rfl⟩
    · rw [(context_plain y).1, (context_plain y).2]
      exact ResumedNest.Agreeable.plain _
    · obtain rfl := Var.extendBy_entry _ z
      obtain ⟨D, -, hν, hϰ, -⟩ := type_var z
      rw [hν, hϰ]
      exact fun _ => .direct rfl

/-- The resumed nesting of the result of each destructor of a codata type of a block, well formed
in a well-formed signature that does not declare the names of the block, through the maps of this
signature agrees with its nesting. -/
theorem WfDestructors.agreeable {sig' : Signature} {decl : TypeDeclaration}
    {ι : Instance decl.sorts decl.grades} {Γ : Scope} {ns : List Name} {ν : Nesting Nat Γ}
    {as : InstanceArgs decl.levels Γ decl.scope} {ctx : Context decl.levels Γ}
    {ds : Destructors decl.levels Γ ns} {κ' : Universe decl.levels}
    (h : WfDestructors sig' decl ι @ν as ctx ds κ') (hsig : WfSig sig')
    (hs : ∀ decl', Entry.typeDeclaration decl' ∈ sig' → Entry.typeDeclaration decl' ∈ sig)
    (fresh : ∀ e ∈ sig', ∀ D ∈ decl.names, D ∉ e.names) :
    ds.Agreeable sig (Signature.resumedMaps sig') decl.names := by
  suffices H : Derivations.Conclusion
      (wfDestructors := fun sig' decl _ {_ _} _ _ _ ds _ _ => WfSig sig' →
        (∀ decl', Entry.typeDeclaration decl' ∈ sig' → Entry.typeDeclaration decl' ∈ sig) →
        (∀ e ∈ sig', ∀ D ∈ decl.names, D ∉ e.names) →
        ds.Agreeable sig (Signature.resumedMaps sig') decl.names) from
    H.wfDestructors h hsig hs fresh
  apply Derivations.induction
  case wfDestructors_cons =>
    refine fun hn _ _ _ _ _ _ _ _ hds_ih => fun hsig hs fresh => show _ ∧ _ from
      ⟨fun L _ φ => ?_, hds_ih hsig hs fresh⟩
    rw [Term.resumedNest_eq_plain (Signature.resumedMaps_isPlain _) hn, hn]
    exact ResumedNest.Agreeable.plain _
  case wfDestructors_nested =>
    refine fun hn _ _ _ _ _ _ _ _ hds_ih => fun hsig hs fresh => show _ ∧ _ from
      ⟨fun L _ φ => ?_, (hds_ih hsig hs fresh).rename _⟩
    rw [Term.resumedNest_eq_plain (Signature.resumedMaps_isPlain _) hn, hn]
    exact ResumedNest.Agreeable.plain _
  case wfDestructors_recursive =>
    refine fun hD _ _ _ _ _ _ hds_ih => fun hsig hs fresh => show _ ∧ _ from
      ⟨fun L _ φ => ?_, (hds_ih hsig hs fresh).rename _⟩
    simp only [TypeDeclaration.blockInstance, Term.blockNest, Term.nest, Term.resumedNest,
      Nest.marks, id, hD, ↓reduceIte]
    exact fun _ => .direct rfl
  case wfDestructors_nestedBlock =>
    refine fun _ _ hA₀ _ _ hpos _ _ _ _ _ hds_ih => fun hsig hs fresh => show _ ∧ _ from
      ⟨fun L _ φ => ?_, (hds_ih hsig hs fresh).rename _⟩
    exact Term.agreeable_blockFamilies hsig hs fresh _ _ hA₀ hpos L φ
  all_goals intros; trivial

/-- The resumed nesting of the result of each case of the block of a codata type of a well-formed
signature, at an admissible instance, names no map around it and agrees with the nesting of the
result of its destructor, at any values of its levels and any substitution of its variables. -/
theorem Signature.HasCodataType.agreeable (hsig : WfSig sig) {D : Name} {decl : TypeDeclaration}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} (h : sig.HasCodataType D decl T)
    {qs' : List Quality} {ps' : List Grade} (hqp : Instance.AsMany decl.sorts decl.grades qs' ps')
    (hadm : decl.constraint hqp.inst) : sig.ResumedNestsAgree D decl hqp := by
  intro ⟨i, j, T', d, p, q, ς, ps₁, Ξ, Θ, B, ψ, hc, hpos⟩
  obtain ⟨sig', hsuf, hdecl⟩ := hsig.wfTypeDeclaration h.1
  have hT' := (TypeDeclaration.mem_casesFrom (List.mem_of_getElem? hc)).1
  have hnd := hsig.distinct.destructors_nodup ⟨h.1, hT', rfl⟩
  have hres : sig.resumedNestAt D qs' ps' i =
      B.resumedNest (Signature.resumedMaps sig') (ResumedNest.positions decl.names)
        ResumedNesting.plain := by
    unfold Signature.resumedNestAt
    rw [← h.2.2, Signature.Distinct.resumedNests_of_suffix hsig.distinct hsuf h.2.1 hqp]
    simp only [Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_map, hc,
      Option.map_some, Option.getD_some]
    rw [hpos.resultResumedNest hnd]
    exact Term.resumedNest_congr (ResumedNesting.liftN_plain _
      (hpos.resumedNesting_plain fun _ => rfl)) B
  rw [hres]
  refine ⟨Term.shift_resumedNest (Signature.shifts_resumedMaps sig') (fun D => ?_) _ B,
    fun L Γ' φ => ?_⟩
  · by_cases hD : D ∈ decl.names <;> simp only [Nest.marks, hD, ↓reduceIte] <;> rfl
  cases hdecl with
  | data hb _ _ _ _ _ _ =>
    have hT := h.2.1
    simp [TypeDeclaration.codataTypes, hb] at hT
  | codata hb _ _ hds _ _ fresh _ =>
    exact ((hds _ hadm T' hT').agreeable (hsig.of_suffix ((List.suffix_cons _ _).trans hsuf))
      (fun decl' h' => Signature.subset_of_cons_suffix hsuf h') fresh).pos hpos L φ

end Sic.Core
