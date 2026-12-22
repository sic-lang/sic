module

public import Sic.Core.Typing.Resumption
import Sic.Core.Soundness.Nesting
import Sic.Core.Substitution.Nesting
import Sic.Core.Typing.Induction
import Sic.Core.Typing.Signature

/-!
# Resumption of the Destructors of a Block

This module proves that the result of each destructor of a codata type of a well-formed signature is
resumable at its nesting, `Term.Resumable`, at any values of its levels and any substitution of its
variables, so that the observation of a corecursor by any of its destructors resumes its branch.

A destructor whose result has no position resumes nothing, and a recursive destructor resumes a
position, whose type is an instance.
The result of a nested destructor is its type over the type variables of the block, at the
abstractions of the types of the block: its nesting is that of this type at the positions of these
variables, in which it is strictly positive below declared types that have a map, and these
abstractions are instances.

ADE have no declared types, and no corecursor.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {k : Nat}

section

variable (sig : Signature) (names : List Name) (r : Grade) (qs : List Quality)
  (ls : List (Level k)) (ps : List Grade) (κ : Universe k) (χ : Grade)

/-- The result of each destructor of `d̄` is resumable at its nesting in the block whose names are
`dnames`, at any values of its levels and any substitution of its variables. -/
def Destructors.Resumable {k' : Nat} (dnames : List Name) :
    {Γ : Scope} → {ns : List Name} → Destructors k' Γ ns → Prop
  | _, _, .nil => True
  | Γ, _, .cons (ps := ps₁) _ _ _ _ B _ _ ds =>
    (∀ (L : Fin k' → Level k) {Γ' : Scope} (φ : Subst k Γ' (Γ.extend ps₁.length)),
      Term.Resumable sig names r qs ls ps κ χ ((B.blockNest dnames).map .corec)
        ((B.substLevels L).subst φ)) ∧
      Destructors.Resumable dnames ds

end

variable {sig : Signature} {names : List Name} {r : Grade} {qs : List Quality}
  {ls : List (Level k)} {ps : List Grade} {κ : Universe k} {χ : Grade}

theorem Destructors.Resumable.rename {k' : Nat} {dnames : List Name} {Γ Γ' : Scope}
    (α : Ren Γ' Γ) :
    {ns : List Name} → {ds : Destructors k' Γ ns} →
      ds.Resumable sig names r qs ls ps κ χ dnames →
        (ds.rename α).Resumable sig names r qs ls ps κ χ dnames
  | _, .nil, _ => by simp only [Destructors.rename, Destructors.Resumable]
  | _, .cons .., h => by
    simp only [Destructors.rename, Destructors.Resumable] at h ⊢
    refine ⟨fun L Γ'' φ => ?_, Destructors.Resumable.rename (Ren.lift α) h.2⟩
    rw [Term.blockNest_rename, Term.substLevels_rename, Term.subst_rename_of (fun _ => rfl)]
    exact h.1 L _

theorem Destructors.Resumable.pos {k' : Nat} {dnames : List Name} {d : Name} {p q ς : Grade}
    {ps' : List Parameter} :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors k' Γ ns} → {Ξ : Scope} →
      {Θ : Telescope k' Ξ ps'} → {B : Term k' (Ξ.extend ps'.length)} →
      {ψ : ResultOwnership Grade ps'.length} →
      ds.Resumable sig names r qs ls ps κ χ dnames → Destructors.Pos d p q ς ds Ξ Θ B ψ →
      ∀ (L : Fin k' → Level k) {Γ' : Scope} (φ : Subst k Γ' (Ξ.extend ps'.length)),
        Term.Resumable sig names r qs ls ps κ χ ((B.blockNest dnames).map .corec)
          ((B.substLevels L).subst φ)
  | _, _, _, _, _, _, _, h, .here => by
    simp only [Destructors.Resumable] at h
    exact h.1
  | _, _, _, _, _, _, _, h, .there hd => by
    simp only [Destructors.Resumable] at h
    exact Destructors.Resumable.pos h.2 hd

/-- The result of a nested destructor, its type `A₀` over the type variables of the block at their
abstractions, is resumable at its nesting. -/
theorem Term.resumable_blockFamilies {sig' : Signature} (hsig : WfSig sig')
    (hs : ∀ decl', Entry.typeDeclaration decl' ∈ sig' → Entry.typeDeclaration decl' ∈ sig)
    {decl : TypeDeclaration} (fresh : ∀ e ∈ sig', ∀ D ∈ decl.names, D ∉ e.names)
    (ι : Instance decl.sorts decl.grades) {Γ : Scope}
    (as : InstanceArgs decl.levels Γ decl.scope) {ctx : Context decl.levels _} {κ₁ : Universe _}
    {A₀ : Term decl.levels (Γ.extendBy (.family decl.varyingParams) decl.names.length)}
    (hA₀ : HasType sig' ctx A₀ (.sort κ₁))
    (hpos : ∀ {e : Scope.Entry}
      (z : Var (Scope.extendBy [] (.family decl.varyingParams) decl.names.length) e),
      Term.Positive (sig'.MapsIn decl) (Ren.liftBy _ _ Ren.empty z) A₀)
    (L : Fin decl.levels → Level k) {Γ' : Scope} (φ : Subst k Γ' Γ) :
    Term.Resumable sig names r qs ls ps κ χ
      (((A₀.subst (decl.blockFamilies ι as)).blockNest decl.names).map .corec)
      (((A₀.subst (decl.blockFamilies ι as)).substLevels L).subst φ) := by
  let mark : Name → Option Name := Nest.marks decl.names id
  let νX : Nesting Name (Γ.extendBy (.family decl.varyingParams) decl.names.length) :=
    fun x => (decl.blockFamilies ι as x).nest mark Nesting.plain
  have context_plain : ∀ {e : Scope.Entry} (y : Var Γ e),
      νX (Ren.weakenBy _ decl.names.length y) = .plain := fun y => by
    show (decl.blockFamilies ι as _).nest mark Nesting.plain = _
    rw [TypeDeclaration.blockFamilies, Subst.snocNames_weakenBy]
    rfl
  have type_var : ∀ (z : Var (Scope.extendBy [] (.family decl.varyingParams) decl.names.length)
      (.family decl.varyingParams)),
      ∃ D, D ∈ decl.names ∧ νX (Ren.liftBy _ _ Ren.empty z) = .direct D ∧
        decl.blockFamilies ι as (Ren.liftBy _ _ Ren.empty z) =
          decl.blockInstance ι D (as.boundVarying decl.varying) := fun z => by
    obtain ⟨D, hD, h⟩ := Subst.snocNames_liftBy decl.names z
    refine ⟨D, hD, ?_, h _ _⟩
    show (decl.blockFamilies ι as _).nest mark Nesting.plain = _
    rw [TypeDeclaration.blockFamilies, h, TypeDeclaration.blockInstance, Term.nest]
    have hm : mark D = some D := by
      show (if D ∈ decl.names then some D else none) = some D
      simp only [hD, ite_true]
    rw [hm]
  have hNM : Subst.NestsMarked mark (decl.blockFamilies ι as) νX Nesting.plain := by
    intro b x
    rcases Var.cases_extendBy _ x with ⟨y, rfl⟩ | ⟨z, rfl⟩
    · exact .inr ⟨y, Args.bound _, Subst.snocNames_weakenBy (fun x => Var.eta x) _ decl.names y,
        (context_plain y).symm⟩
    · obtain rfl := Var.extendBy_entry _ z
      obtain ⟨D, hD, hν, hX⟩ := type_var z
      refine .inl ⟨_, D, _, _, _, _, D, hX, ?_, hν⟩
      show (if D ∈ decl.names then some D else none) = some D
      simp only [hD, ite_true]
  have hmark : ∀ e ∈ sig', ∀ D ∈ e.names, mark D = none := fun e he D hD => by
    have hn : D ∉ decl.names := fun h => fresh e he D h hD
    show (if D ∈ decl.names then some D else none) = none
    simp only [hn, ite_false]
  rw [Term.blockNest, Term.nest_subst_marked hNM, Term.nest_of_fresh mark hmark A₀ hA₀,
    Term.nest_map Position.corec _ (fun _ _ => rfl),
    Term.substLevels_subst_of (θ' := fun x => (decl.blockFamilies ι as x).substLevels L)
      (fun _ => rfl), Term.subst_subst_of (fun _ => rfl)]
  have hI : Signature.InstancesResumable sig names r qs ls ps κ χ sig' :=
    Signature.instancesResumable sig' hsig hs
  refine Term.resumable_of hI L A₀ hA₀.instanced (fun x => (νX x).map .corec)
    (fun x => ((decl.blockFamilies ι as x).substLevels L).subst (Subst.liftN _ φ))
    (fun e x hx => ?_) (fun e x hx => ?_)
  · rcases Var.cases_extendBy _ x with ⟨y, rfl⟩ | ⟨z, rfl⟩
    · exact absurd (Nest.map_eq_plain.2 (context_plain y)) hx
    · obtain rfl := Var.extendBy_entry _ z
      refine Term.Positive.hasMapAt (Λ := Nesting.plain) (fun _ _ => rfl) (hpos z) ?_
      rw [Term.nest_of_fresh mark hmark A₀ hA₀]
      exact Term.nest_plain (fun _ _ => rfl) A₀
  · rcases Var.cases_extendBy _ x with ⟨y, rfl⟩ | ⟨z, rfl⟩
    · exact absurd (Nest.map_eq_plain.2 (context_plain y)) hx
    · obtain rfl := Var.extendBy_entry _ z
      obtain ⟨D, -, hν, hX⟩ := type_var z
      rw [hν]
      show Term.Resumable _ _ _ _ _ _ _ _ _
        (((decl.blockFamilies ι as (Ren.liftBy _ _ Ren.empty z)).substLevels L).subst _)
      rw [hX, TypeDeclaration.blockInstance, Term.substLevels, Term.subst]
      exact Term.Resumable.direct_inst _ _ _ _ _ _

/-- The result of each destructor of a codata type of a block, well formed in a well-formed
signature that does not declare the names of the block, is resumable at its nesting. -/
theorem WfDestructors.resumable {sig' : Signature} {decl : TypeDeclaration}
    {ι : Instance decl.sorts decl.grades} {Γ : Scope} {ns : List Name} {ν : Nesting Nat Γ}
    {as : InstanceArgs decl.levels Γ decl.scope} {ctx : Context decl.levels Γ}
    {ds : Destructors decl.levels Γ ns} {κ' : Universe decl.levels}
    (h : WfDestructors sig' decl ι @ν as ctx ds κ') (hsig : WfSig sig')
    (hs : ∀ decl', Entry.typeDeclaration decl' ∈ sig' → Entry.typeDeclaration decl' ∈ sig)
    (fresh : ∀ e ∈ sig', ∀ D ∈ decl.names, D ∉ e.names) :
    ds.Resumable sig names r qs ls ps κ χ decl.names := by
  suffices H : Derivations.Conclusion
      (wfDestructors := fun sig' decl _ {_ _} _ _ _ ds _ _ => WfSig sig' →
        (∀ decl', Entry.typeDeclaration decl' ∈ sig' → Entry.typeDeclaration decl' ∈ sig) →
        (∀ e ∈ sig', ∀ D ∈ decl.names, D ∉ e.names) →
        ds.Resumable sig names r qs ls ps κ χ decl.names) from
    H.wfDestructors h hsig hs fresh
  apply Derivations.induction
  case wfDestructors_cons =>
    refine fun hn _ _ _ _ _ _ _ _ hds_ih => fun hsig hs fresh => show _ ∧ _ from
      ⟨fun L _ φ => ?_, hds_ih hsig hs fresh⟩
    rw [hn]
    exact Term.Resumable.plain _
  case wfDestructors_nested =>
    refine fun hn _ _ _ _ _ _ _ _ hds_ih => fun hsig hs fresh => show _ ∧ _ from
      ⟨fun L _ φ => ?_, (hds_ih hsig hs fresh).rename _⟩
    rw [hn]
    exact Term.Resumable.plain _
  case wfDestructors_recursive =>
    refine fun hD _ _ _ _ _ _ hds_ih => fun hsig hs fresh => show _ ∧ _ from
      ⟨fun L _ φ => ?_, (hds_ih hsig hs fresh).rename _⟩
    simp only [TypeDeclaration.blockInstance, Term.blockNest, Term.nest, Nest.marks, id, hD,
      ↓reduceIte, Term.substLevels, Term.subst]
    exact Term.Resumable.direct_inst _ _ _ _ _ _
  case wfDestructors_nestedBlock =>
    refine fun _ _ hA₀ _ _ hpos _ _ _ _ _ hds_ih => fun hsig hs fresh => show _ ∧ _ from
      ⟨fun L _ φ => ?_, (hds_ih hsig hs fresh).rename _⟩
    exact Term.resumable_blockFamilies hsig hs fresh _ _ hA₀ hpos L φ
  all_goals intros; trivial

/-- Destructors well formed in the sort `κ` with a nested destructor are in a universe of types. -/
theorem WfDestructors.nested_type {sig' : Signature} {decl : TypeDeclaration}
    {ι : Instance decl.sorts decl.grades} {Γ : Scope} {ns : List Name} {ν : Nesting Nat Γ}
    {as : InstanceArgs decl.levels Γ decl.scope} {ctx : Context decl.levels Γ}
    {ds : Destructors decl.levels Γ ns} {κ' : Universe decl.levels}
    (h : WfDestructors sig' decl ι @ν as ctx ds κ') :
    ∀ νs, Nest.inst νs ∈ ds.nest decl.names → κ'.quality = .type := by
  suffices H : Derivations.Conclusion
      (wfDestructors := fun _ decl _ {_ _} _ _ _ ds κ' _ =>
        ∀ νs, Nest.inst νs ∈ ds.nest decl.names → κ'.quality = .type) from
    H.wfDestructors h
  apply Derivations.induction
  case wfDestructors_nil => exact fun _ _ _ hν => nomatch hν
  case wfDestructors_cons =>
    refine fun hn _ _ _ _ _ _ _ _ hds_ih => fun νs hν => ?_
    rcases List.mem_cons.1 hν with e | e
    · exact nomatch e.trans hn
    · exact hds_ih νs (by simpa only [Destructors.nest_rename] using e)
  case wfDestructors_nested =>
    refine fun hn _ _ _ _ _ _ _ _ hds_ih => fun νs hν => ?_
    rcases List.mem_cons.1 hν with e | e
    · exact nomatch e.trans hn
    · exact hds_ih νs (by simpa only [Destructors.nest_rename] using e)
  case wfDestructors_recursive =>
    refine fun hD _ _ _ _ _ _ hds_ih => fun νs hν => ?_
    rcases List.mem_cons.1 hν with e | e
    · simp only [TypeDeclaration.blockInstance, Term.blockNest, Term.nest, Nest.marks, hD,
      ↓reduceIte] at e
      cases e
    · exact hds_ih νs (by simpa only [Destructors.nest_rename] using e)
  case wfDestructors_nestedBlock => exact fun _ _ _ _ hq _ _ _ _ _ _ _ => fun _ _ => hq
  all_goals intros; trivial

/-- A block of codata types of a well-formed signature that has a nested destructor, at an
admissible instance, is in a universe of types. -/
theorem Signature.HasCodataType.hasNested_type (hsig : WfSig sig) {D : Name}
    {decl : TypeDeclaration} {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) {qs' : List Quality} {ps' : List Grade}
    (hqp : Instance.AsMany decl.sorts decl.grades qs' ps') (hadm : decl.constraint hqp.inst) :
    decl.HasNested hqp.inst → (decl.sort hqp.inst).quality = .type := by
  rintro ⟨j, T', i, νs, hj, hn⟩
  obtain ⟨sig', -, hdecl⟩ := hsig.wfTypeDeclaration h.1
  cases hdecl with
  | data hb _ _ _ _ _ _ =>
    simp [TypeDeclaration.codataTypes, hb] at hj
  | codata _ _ _ hds _ _ _ _ =>
    refine (hds _ hadm T' (List.mem_of_getElem? hj)).nested_type νs ?_
    unfold Destructors.nestAt at hn
    cases e : ((T'.body hqp.inst).nest decl.names)[i]? with
    | none => simp [e] at hn
    | some x =>
      simp only [e, Option.getD_some] at hn
      exact hn ▸ List.mem_of_getElem? e

/-- The result of each destructor of a codata type of a well-formed signature, at an admissible
instance, is resumable at its nesting, at any values of its levels and any substitution of its
variables. -/
theorem Signature.HasCodataType.resumable (hsig : WfSig sig) {D : Name} {decl : TypeDeclaration}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} (h : sig.HasCodataType D decl T)
    {qs' : List Quality} {ps' : List Grade} (hqp : Instance.AsMany decl.sorts decl.grades qs' ps')
    (hadm : decl.constraint hqp.inst) {d : Name} {p q ς : Grade} {ps₁ : List Parameter}
    {Ξ : Scope} {Θ : Telescope decl.levels Ξ ps₁} {B : Term decl.levels (Ξ.extend ps₁.length)}
    {ψ : ResultOwnership Grade ps₁.length} (hd : (T.body hqp.inst).Pos d p q ς Ξ Θ B ψ)
    (L : Fin decl.levels → Level k) {Γ' : Scope} (φ : Subst k Γ' (Ξ.extend ps₁.length)) :
    Term.Resumable sig names r qs ls ps κ χ ((B.blockNest decl.names).map .corec)
      ((B.substLevels L).subst φ) := by
  obtain ⟨sig', hsuf, hdecl⟩ := hsig.wfTypeDeclaration h.1
  cases hdecl with
  | data hb _ _ _ _ _ _ =>
    have hT := h.2.1
    simp [TypeDeclaration.codataTypes, hb] at hT
  | codata hb _ _ hds _ _ fresh _ =>
    exact ((hds _ hadm T h.2.1).resumable (hsig.of_suffix ((List.suffix_cons _ _).trans hsuf))
      (fun decl' h' => Signature.subset_of_cons_suffix hsuf h') fresh).pos hd L φ

end Sic.Core
