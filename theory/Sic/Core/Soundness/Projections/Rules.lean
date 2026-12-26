module

public import Sic.Core.Projections
public import Sic.Core.Soundness.Signature
import Sic.Core.Meaning.Levels
import Sic.Core.Soundness.Casts
import Sic.Core.Soundness.Closed
import Sic.Core.Soundness.Projections.Entries
import Sic.Core.Soundness.Rules
import Sic.Core.Soundness.Substitution
import Sic.Core.Soundness.Transport
import Sic.Core.Syntax.Signature

/-!
# Soundness of the Projections

This module proves that the rules `(proj_c)`, `(proj_{d.i})` and `(proj_d)` of annex 15 of RFC 36
keep the meaning.
The meaning of a proof of the equality of two instances makes them equal types, whose entries are
equal types, over the terms of the telescope at one instance and over their casts at the other, so
that every term is a proof of the equality of these entries.
The casts read the positions of the signature, which its formation checks, so that the three rules
ask for them.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {sig sigT : Signature} {ι : Interpretation} {Γ : Scope} {ctx : Context 0 Γ}
  {decl : TypeDeclaration} {D : Name} {qs : List Quality} {ls₁ ls₂ : List (Level 0)}
  {ps : List Grade} {l : Level 0} {as₁ as₂ : InstanceArgs 0 Γ decl.scope} {t : Term 0 Γ}

/-- Two terms are equal when a proof of their equality has a meaning. -/
theorem ValidTermΓ.eqTerm_of_equality {s : Quality} {A t₁ t₂ : Term 0 Γ}
    (hA : ValidTermΓ sig ι ctx A (.sort ⟨s, l⟩)) (ht₁ : ValidTermΓ sig ι ctx t₁ A)
    (ht₂ : ValidTermΓ sig ι ctx t₂ A) (ht : ValidTermΓ sig ι ctx t (.equality s l A t₁ t₂)) :
    ValidEqTermΓ sig ι ctx t₁ t₂ A :=
  ⟨ht₁.1, fun _ _ hσ =>
    (ValidTermΓ.equality_eq hA ht₁ ht₂ ht (hσ.left ht₁.1.1)).trans (ht₂.2 _ _ hσ)⟩

/-- The equality of two types equal in a sort has a proof, whatever the term. -/
theorem ValidEqTermΓ.equality_sort {κ : Universe 0} {A B : Term 0 Γ}
    (h : ValidEqTermΓ sig ι ctx A B (.sort κ)) (p : Term 0 Γ) :
    ValidTermΓ sig ι ctx p (.equality .type (.succ κ.level) (.sort κ) A B) :=
  .of_equality_eq (ValidEqTermΓ.equality (ValidEqTermΓ.sort h.1.1 (Level.equivalence.refl _))
    (h.trans h.symm) (h.symm.trans h) (Level.equivalence.refl _)) fun σ hσ => (h.2 σ σ hσ).2

/-- Two instances of a declared type of a universe are equal types of it when a proof of their
equality has a meaning. -/
theorem ValidTermΓ.instances_eq (hent : sig.ValidEntries ι sigT) (h : sigT.HasDeclaredType D decl)
    (hI₁ : decl.AsMany qs ls₁ ps) (hI₂ : decl.AsMany qs ls₂ ps) (hadm : decl.constraint hI₁.inst)
    (has₁ : ValidInstanceArgsΓ sig ι ctx as₁ hI₁.params)
    (has₂ : ValidInstanceArgsΓ sig ι ctx as₂ hI₂.params)
    (hl₁ : Universe.LevelEquiv hI₁.sort ⟨.type, l⟩) (hl₂ : Universe.LevelEquiv hI₂.sort ⟨.type, l⟩)
    (ht : ValidTermΓ sig ι ctx t (.equality .type (.succ l) (.sort ⟨.type, l⟩)
      (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂))) :
    ValidEqTermΓ sig ι ctx (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂)
      (.sort ⟨.type, l⟩) := by
  have hU := ValidEqTermΓ.sort (sig := sig) (ι := ι) has₁.1 (q := .type)
    (Level.equivalence.refl l)
  have side : ∀ {ls} {as : InstanceArgs 0 Γ decl.scope} (hI : decl.AsMany qs ls ps),
      decl.constraint hI.inst → ValidInstanceArgsΓ sig ι ctx as hI.params →
      Universe.LevelEquiv hI.sort ⟨.type, l⟩ →
      ValidTermΓ sig ι ctx (.inst D qs ls ps as) (.sort ⟨.type, l⟩) := fun hI hadm has hl =>
    ⟨⟨has.1, fun _ _ _ => ValidType₀.sort ι has.1.distinct _⟩, fun σ₁ σ₂ hσ =>
      ((ValidEqTermΓ.inst hent h hI hI hadm has fun _ => Level.equivalence.refl _).2 σ₁ σ₂
        hσ).levelEquiv (Term.LevelEquiv.refl _) (Term.LevelEquiv.refl _) hl.sort⟩
  exact ValidTermΓ.eqTerm_of_equality hU (side hI₁ hadm has₁ hl₁) (side hI₂ hadm has₂ hl₂) ht

/-- The cast of a term between two equal types is equal to it, at equal closed substitutions. -/
theorem ValidTermΓ.eq_cast (hs : sig.Positions) {κ : Universe 0} {A B u : Term 0 Γ}
    (hT : ValidEqTermΓ sig ι ctx A B (.sort κ)) (hu : ValidTermΓ sig ι ctx u A) (e : Term 0 Γ)
    {σ₁ σ₂ : Subst 0 [] Γ} (hσ : EqSubst sig ι ctx σ₁ σ₂) :
    ValidEqTerm₀ sig ι (u.subst σ₁) ((Term.cast κ A B e u).subst σ₂) (A.subst σ₁) :=
  have hσ' := hσ.symm hT.1.1
  (ValidEqTerm₀.cast hs (e.subst σ₂) (hT.2 σ₂ σ₂ (hσ.right hT.1.1)) (hu.2 σ₂ σ₁ hσ')).symm.conv
    (hT.2 σ₁ σ₂ hσ).symm.sortType

/-- `(proj_c)` keeps the meaning. -/
theorem ValidTermΓ.projField (hent : sig.ValidEntries ι sigT) (hs : sig.Positions)
    {T : DataType decl.sorts decl.grades decl.levels decl.scope}
    {con : Constructor decl.sorts decl.grades decl.levels decl.scope}
    (h : sigT.HasDataType D decl T) (hc : con ∈ T.constructors)
    (hI₁ : decl.AsMany qs ls₁ ps) (hI₂ : decl.AsMany qs ls₂ ps) (hadm : decl.constraint hI₁.inst)
    (has₁ : ValidInstanceArgsΓ sig ι ctx as₁ hI₁.params)
    (has₂ : ValidInstanceArgsΓ sig ι ctx as₂ hI₂.params)
    (hl₁ : Universe.LevelEquiv hI₁.sort ⟨.type, l⟩) (hl₂ : Universe.LevelEquiv hI₂.sort ⟨.type, l⟩)
    (ht : ValidTermΓ sig ι ctx t (.equality .type (.succ l) (.sort ⟨.type, l⟩)
      (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂)))
    {i : Nat} {κ : Universe 0}
    {A₁ A₂ : Term 0 (Γ.extend ((con.params hI₁.inst).take i).length)}
    (hκᵢ : (con.sortsAt hI₁.inst hI₁.levelSubst)[i]? = some κ)
    (hA₁ : (con.fieldsAt hI₁.inst hI₁.levelSubst as₁).entry i = some A₁)
    (hA₂ : (con.fieldsAt hI₂.inst hI₂.levelSubst as₂).entry i = some A₂)
    {ts : Args 0 Γ ((con.params hI₁.inst).take i)}
    (hts : ValidArgsΓ sig ι ctx ts ((con.fieldsAt hI₁.inst hI₁.levelSubst as₁).before i))
    (p : Term 0 Γ) :
    ValidTermΓ sig ι ctx p
      (.equality .type (.succ κ.level) (.sort κ) (A₁.instantiate ts)
        (A₂.instantiate (ts.castFields con.name (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂) t
          ((con.fieldsAt hI₁.inst hI₁.levelSubst as₁).before i)
          ((con.fieldsAt hI₂.inst hI₂.levelSubst as₂).before i)
          ((con.sortsAt hI₁.inst hI₁.levelSubst).take i)))) := by
  have hT := ValidTermΓ.instances_eq hent h.hasDeclaredType hI₁ hI₂ hadm has₁ has₂ hl₁ hl₂ ht
  obtain ⟨h', hv⟩ := hent.hasDataType h
  have hctx := has₁.1
  have hd := hctx.distinct
  refine ValidEqTermΓ.equality_sort (κ := κ)
    ⟨⟨hctx, fun _ _ _ => ValidType₀.sort ι hd _⟩, fun σ₁ σ₂ hσ => ?_⟩ p
  have hσ₁ := hσ.left hctx
  have hσ₂ := hσ.right hctx
  have hΘ := ValidEqTerm₀.fields hd h' hv hc hI₁ hI₂ hadm hl₁.1 (has₁.2 σ₁ σ₁ hσ₁)
    (has₂.2 σ₂ σ₂ hσ₂) (hT.2 σ₁ σ₂ hσ)
  have hΘ₂ := ValidEqTerm₀.fields hd h' hv hc hI₁ hI₂ hadm hl₁.1 (has₁.2 σ₂ σ₂ hσ₂)
    (has₂.2 σ₂ σ₂ hσ₂) (hT.2 σ₂ σ₂ hσ₂)
  have hts' := hts.2 σ₁ σ₂ hσ
  rw [← Telescope.before_subst, Constructor.fieldsAt_subst] at hts'
  rw [Term.instantiate_subst, Term.instantiate_subst, Args.castFields_subst,
    ← Telescope.before_subst, ← Telescope.before_subst, Constructor.fieldsAt_subst,
    Constructor.fieldsAt_subst]
  exact hΘ.entry hκᵢ
    (by rw [← Constructor.fieldsAt_subst, Telescope.entry_subst, hA₁]; rfl)
    (by rw [← Constructor.fieldsAt_subst, Telescope.entry_subst, hA₂]; rfl)
    (EqSubst.cast_right hs (hΘ.before hd i) (hΘ₂.before hd i) hts')

variable {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {d : Name} {p q ς : Grade}
  {ps' : List Parameter} {Ξ : Scope} {Θ : Telescope decl.levels Ξ ps'}
  {B : Term decl.levels (Ξ.extend ps'.length)} {ψ : ResultOwnership Grade ps'.length}
  {u : Term 0 Γ}

/-- `(proj_{d.i})` keeps the meaning. -/
theorem ValidTermΓ.projArgument (hent : sig.ValidEntries ι sigT) (hs : sig.Positions)
    (h : sigT.HasCodataType D decl T)
    (hI₁ : decl.AsMany qs ls₁ ps) (hI₂ : decl.AsMany qs ls₂ ps) (hadm : decl.constraint hI₁.inst)
    (hpos : (T.body hI₁.inst).Pos d p q ς Ξ Θ B ψ)
    (has₁ : ValidInstanceArgsΓ sig ι ctx as₁ hI₁.params)
    (has₂ : ValidInstanceArgsΓ sig ι ctx as₂ hI₂.params)
    (hl₁ : Universe.LevelEquiv hI₁.sort ⟨.type, l⟩) (hl₂ : Universe.LevelEquiv hI₂.sort ⟨.type, l⟩)
    (ht : ValidTermΓ sig ι ctx t (.equality .type (.succ l) (.sort ⟨.type, l⟩)
      (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂)))
    (hu : ValidTermΓ sig ι ctx u (.inst D qs ls₁ ps as₁))
    {u' : Term 0 Γ}
    (hu' : u' = .cast ⟨.type, l⟩ (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂) t u)
    {i : Nat} {κ : Universe 0} {A₁ A₂ : Term 0 (Γ.extend (ps'.take i).length)}
    (hκᵢ : (hpos.argumentSortsAt hI₁)[i]? = some κ)
    (hA₁ : (hpos.argumentsAt D hI₁ as₁ u).entry i = some A₁)
    (hA₂ : (hpos.argumentsAt D hI₂ as₂ u').entry i = some A₂) {ts : Args 0 Γ (ps'.take i)}
    (hts : ValidArgsΓ sig ι ctx ts ((hpos.argumentsAt D hI₂ as₂ u').before i)) (e : Term 0 Γ) :
    ValidTermΓ sig ι ctx e
      (.equality .type (.succ κ.level) (.sort κ) (A₂.instantiate ts)
        (A₁.instantiate (ts.castArguments d (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂) t u
          ((hpos.argumentsAt D hI₂ as₂ u').before i) ((hpos.argumentsAt D hI₁ as₁ u).before i)
          ((hpos.argumentSortsAt hI₁).take i)))) := by
  subst hu'
  have hT := ValidTermΓ.instances_eq hent h.hasDeclaredType hI₁ hI₂ hadm has₁ has₂ hl₁ hl₂ ht
  obtain ⟨h', hv⟩ := hent.hasCodataType h
  have hctx := has₁.1
  have hd := hctx.distinct
  refine ValidEqTermΓ.equality_sort (κ := κ)
    ⟨⟨hctx, fun _ _ _ => ValidType₀.sort ι hd _⟩, fun σ₁ σ₂ hσ => ?_⟩ e
  have hσ' := hσ.symm hctx
  have hσ₂ := hσ.right hctx
  have h₁ := has₁.2 σ₂ σ₂ hσ₂
  have hΘ := ValidEqTerm₀.arguments hd h' hv hI₁ hI₂ hadm hl₁.1 hpos h₁
    (has₂.2 σ₁ σ₁ (hσ.left hctx)) (hT.2 σ₂ σ₁ hσ') (hu.eq_cast hs hT t hσ')
  have hΘ₂ := ValidEqTerm₀.arguments hd h' hv hI₁ hI₂ hadm hl₁.1 hpos h₁ (has₂.2 σ₂ σ₂ hσ₂)
    (hT.2 σ₂ σ₂ hσ₂) (hu.eq_cast hs hT t hσ₂)
  have hts' := hts.2 σ₁ σ₂ hσ
  rw [← Telescope.before_subst, hpos.argumentsAt_subst] at hts'
  rw [Term.instantiate_subst, Term.instantiate_subst, Args.castArguments_subst,
    ← Telescope.before_subst, ← Telescope.before_subst, hpos.argumentsAt_subst,
    hpos.argumentsAt_subst]
  exact hΘ.entry hκᵢ
    (by
      have := congrArg (Option.map (Term.subst (Subst.liftN _ σ₁))) hA₂
      rw [← Telescope.entry_subst, hpos.argumentsAt_subst] at this
      exact this)
    (by
      have := congrArg (Option.map (Term.subst (Subst.liftN _ σ₂))) hA₁
      rw [← Telescope.entry_subst, hpos.argumentsAt_subst] at this
      exact this)
    (EqSubst.cast_right hs (hΘ.before hd i) (hΘ₂.before hd i) hts')

/-- `(proj_d)` keeps the meaning. -/
theorem ValidTermΓ.projResult (hent : sig.ValidEntries ι sigT) (hs : sig.Positions)
    (h : sigT.HasCodataType D decl T)
    (hI₁ : decl.AsMany qs ls₁ ps) (hI₂ : decl.AsMany qs ls₂ ps) (hadm : decl.constraint hI₁.inst)
    (hpos : (T.body hI₁.inst).Pos d p q ς Ξ Θ B ψ)
    (has₁ : ValidInstanceArgsΓ sig ι ctx as₁ hI₁.params)
    (has₂ : ValidInstanceArgsΓ sig ι ctx as₂ hI₂.params)
    (hl₁ : Universe.LevelEquiv hI₁.sort ⟨.type, l⟩) (hl₂ : Universe.LevelEquiv hI₂.sort ⟨.type, l⟩)
    (ht : ValidTermΓ sig ι ctx t (.equality .type (.succ l) (.sort ⟨.type, l⟩)
      (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂)))
    (hu : ValidTermΓ sig ι ctx u (.inst D qs ls₁ ps as₁))
    {u' : Term 0 Γ}
    (hu' : u' = .cast ⟨.type, l⟩ (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂) t u)
    {ts : Args 0 Γ ps'} (hts : ValidArgsΓ sig ι ctx ts (hpos.argumentsAt D hI₂ as₂ u'))
    (e : Term 0 Γ) :
    ValidTermΓ sig ι ctx e
      (.equality .type (.succ (hpos.sortAt hI₁).level) (.sort (hpos.sortAt hI₁))
        ((hpos.resultAt D hI₁ as₁ u).instantiate
          (ts.castArguments d (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂) t u
            (hpos.argumentsAt D hI₂ as₂ u') (hpos.argumentsAt D hI₁ as₁ u)
            (hpos.argumentSortsAt hI₁)))
        ((hpos.resultAt D hI₂ as₂ u').instantiate ts)) := by
  subst hu'
  have hT := ValidTermΓ.instances_eq hent h.hasDeclaredType hI₁ hI₂ hadm has₁ has₂ hl₁ hl₂ ht
  obtain ⟨h', hv⟩ := hent.hasCodataType h
  have hctx := has₁.1
  have hd := hctx.distinct
  refine ValidEqTermΓ.equality_sort (κ := hpos.sortAt hI₁)
    ⟨⟨hctx, fun _ _ _ => ValidType₀.sort ι hd _⟩, fun σ₁ σ₂ hσ => ?_⟩ e
  have hσ' := hσ.symm hctx
  have hσ₁ := hσ.left hctx
  have h₁ := has₁.2 σ₁ σ₁ hσ₁
  have h₂ := has₂.2 σ₂ σ₂ (hσ.right hctx)
  have huu := hu.eq_cast hs hT t hσ
  have hΘ := ValidEqTerm₀.arguments hd h' hv hI₁ hI₂ hadm hl₁.1 hpos h₁ h₂ (hT.2 σ₁ σ₂ hσ) huu
  have hΘ₁ := ValidEqTerm₀.arguments hd h' hv hI₁ hI₂ hadm hl₁.1 hpos h₁ (has₂.2 σ₁ σ₁ hσ₁)
    (hT.2 σ₁ σ₁ hσ₁) (hu.eq_cast hs hT t hσ₁)
  have hts' := hts.2 σ₂ σ₁ hσ'
  rw [hpos.argumentsAt_subst] at hts'
  rw [Term.instantiate_subst, Term.instantiate_subst, Args.castArguments_subst,
    hpos.resultAt_subst, hpos.resultAt_subst, hpos.argumentsAt_subst, hpos.argumentsAt_subst]
  exact ValidEqTerm₀.result hd h' hv hI₁ hI₂ hadm hl₁.1 hpos h₁ h₂ (hT.2 σ₁ σ₂ hσ) huu
    (EqSubst.cast_right hs hΘ hΘ₁ hts')

end Sic.Core
