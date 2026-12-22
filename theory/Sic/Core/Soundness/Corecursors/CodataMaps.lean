module

public import Sic.Core.Meaning
import Sic.Core.Meaning.Levels.Results
import Sic.Core.Meaning.Uniqueness
import Sic.Core.Resumption.Positivity
import Sic.Core.Resumption.Substitution
import Sic.Core.Soundness.Closed
import Sic.Core.Soundness.DeclaredTypes
import Sic.Core.Soundness.Recursors.Nested
import Sic.Core.Soundness.Substitution
import Sic.Core.Substitution.Nesting
import Sic.Core.Syntax.Signature

/-!
# Maps of the Codata Types

This module states how the map of a codata type, the corecursor whose branches resume the
observations of its state, computes under an observation: it gives the resumption of the
observation of the term that it maps, and, at a recursive destructor, the map at this observation.
It reads the observations of the equal terms that two maps take, destructor by destructor, and
states that these observations are equal states of the two maps at a recursive destructor.

ADE have no declared types, and no nesting.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

section

variable {sig : Signature} {ι : Interpretation}

/-! ## Terms That Compute Alike

Two equal terms stay equal when one of them is replaced by a term that computes alike. -/

/-- A term equal to another stays equal to it when it is replaced by a term that computes alike,
or by any term when the type is a proposition. -/
theorem ValidEqTerm₀.congr_computes (hd : sig.Distinct) {t t' u A : Term 0 []}
    (h : ValidEqTerm₀ sig ι t u A)
    (ht : ComputesToProp sig ι A ∨ ∀ w, Computesι sig ι t w ↔ Computesι sig ι t' w) :
    ValidEqTerm₀ sig ι t' u A := by
  rcases ht with hp | ht
  · exact h.prop_any hd hp
  · refine ⟨h.1, fun hn => ?_, fun hp => ?_⟩
    · obtain ⟨v, w₁, w₂, R, hv, hw₁, hw₂, hR, hw⟩ := h.2.1 hn
      exact ⟨v, w₁, w₂, R, hv, (ht w₁).1 hw₁, hw₂, hR, hw⟩
    · exact (h.prop_any hd hp).2.2 hp

/-! ## Observations of the Terms Mapped

The equality of an instance of a codata type relates the observations of two equal terms by its
destructors, each at the observations of the first term by the destructors before it. -/

/-- The observations of two equal terms of an instance of a codata type are related by the equality
of the destructors of the type at the arguments of the instance, and compute as the observations
that it relates, whatever the instance that the observations carry.
The relation `R` that this equality gives the recursive destructors relates equal terms of the type
of their result, and relates with two terms those that compute alike, or any terms at a
proposition. -/
theorem ValidEqTerm₀.relatedObs_direct (hd : sig.Distinct) {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hI : decl.AsMany qs ls ps) {a : InstanceArgs 0 [] decl.scope} {t₁ t₂ : Term 0 []}
    (ht : ValidEqTerm₀ sig ι t₁ t₂ (.inst D qs ls ps a)) :
    ∃ (R : Name → NestLeaf) (S : ObsRel) (o₁ o₂ : Observations),
      DesRel sig ι hI.sort.level.closedValue
        (fun m _ => levelRel sig ι m) (decl.sort hI.inst).quality
        (fun i => ((T.body hI.inst).nestAt decl.names i).map R)
        ((T.body hI.inst).substLevels hI.levelSubst) a.toSubst S ∧ S o₁ o₂ ∧
      (∀ {Δ : Scope} (ls' : List (Level 0)) (a' : InstanceArgs 0 [] Δ),
        ObsEquiv sig ι (decl.sort hI.inst).quality
          ((T.body hI.inst).substLevels hI.levelSubst) (t₁.observation D qs ls' ps a') o₁ ∧
        ObsEquiv sig ι (decl.sort hI.inst).quality
          ((T.body hI.inst).substLevels hI.levelSubst) (t₂.observation D qs ls' ps a') o₂) ∧
      (∀ B u₁ u₂, R D B u₁ u₂ → ValidEqTerm₀ sig ι u₁ u₂ B) ∧
      ∀ D' B u₁ u₂ u₁' u₂', ((decl.sort hI.inst).quality = .prop ∨
        (∀ w, Computesι sig ι u₁ w ↔ Computesι sig ι u₁' w) ∧
          ∀ w, Computesι sig ι u₂ w ↔ Computesι sig ι u₂' w) →
        (R D' B u₁ u₂ ↔ R D' B u₁' u₂') := by
  have hinst : Computesι sig ι (.inst D qs ls ps a) (.inst D qs ls ps a) := (Whnf.inst ..).computes
  obtain ⟨-, v, -, R, hv, -, hR, -, -⟩ := ht.1
  cases Computesι.det hd hinst hv
  -- The form of the equality of the instance tells whether it is a proposition.
  have hrel : (∃ w₁ w₂, Computesι sig ι t₁ w₁ ∧ Computesι sig ι t₂ w₂ ∧ R w₁ w₂) ∨ R t₁ t₂ := by
    cases id hR with
    | univ m hU =>
      have hp : ¬ComputesToProp sig ι (.inst D qs ls ps a) := fun ⟨_, hc, _, _, hb⟩ => by
        cases Computesι.det hd hinst hc
        exact UnivRel.not_prop hd (levelRel_univ_iff.1 hU) (levelRel_prop_iff.1 hb)
      obtain ⟨v', w₁, w₂, R', hv', hw₁, hw₂, hR', hr⟩ := ht.2.1 hp
      cases Computesι.det hd hinst hv'
      exact .inl ⟨w₁, w₂, hw₁, hw₂, (HasEq.unique hd hR' hR _ _).1 hr⟩
    | prop m b hb _ =>
      obtain ⟨v', R', hv', hR', hr⟩ := ht.2.2 ⟨_, hinst, m, b, hb⟩
      cases Computesι.det hd hinst hv'
      exact .inr ((HasEq.unique hd hR' hR _ _).1 hr)
  obtain ⟨E, hE, hEA, hcases⟩ := HasEq.instCodata_inv hd h hI hR
  have hn := TypeDeclaration.codataTypes_nodup (hd.nodup h.1)
  -- The datum of the block at an instance of its support gives the equality of this instance.
  have hsupp : ∀ B, E D B B → ∃ (ls₁ : List (Level 0)) (hI₁ : decl.AsMany qs ls₁ ps)
      (a₁ : InstanceArgs 0 [] decl.scope), B = .inst D qs ls₁ ps a₁ ∧
        decl.IndexData qs ls₁ ps E ∧
        hI₁.sort.level.closedValue = hI.sort.level.closedValue := fun B hB => by
    obtain ⟨ls₁, a₁, hls, rfl⟩ := hE.support D B hB
    have hI₁ := hI.levelEquiv hls.symm
    exact ⟨ls₁, hI₁, a₁, rfl, hE.ofListEquiv hls.symm,
      Level.equal_closed_iff.1 (hI₁.sort_levelEquiv hI rfl hls).2⟩
  obtain ⟨hdecl, hT, rfl⟩ := id h
  rcases hcases with ⟨hq, S, hS, hr, hb, hm, rfl⟩ | ⟨hq, S, hS, hr, hb, hm, hRb⟩
  · let X := Family.gfp E (CodataType.blockStep decl.codataTypes S)
    have hX : X.Respects E := Family.gfp_respects
    have hDes := hS _ (hX.restrict hE.isPer) T hT ls hI a hEA
    rw [← hq] at hDes
    have hc : ∀ {w₁ w₂ : Term 0 []}, Computesι sig ι t₁ w₁ → Computesι sig ι t₂ w₂ →
        CodataType.blockRel decl.codataTypes E S T.name (.inst T.name qs ls ps a) w₁ w₂ →
        ∃ (o₁ o₂ : Observations), S (X.restrict E) T (.inst T.name qs ls ps a) o₁ o₂ ∧
          ∀ {Δ : Scope} (ls' : List (Level 0)) (a' : InstanceArgs 0 [] Δ),
            ObsEquiv sig ι (decl.sort hI.inst).quality
              ((T.body hI.inst).substLevels hI.levelSubst) (t₁.observation T.name qs ls' ps a')
              o₁ ∧
            ObsEquiv sig ι (decl.sort hI.inst).quality
              ((T.body hI.inst).substLevels hI.levelSubst) (t₂.observation T.name qs ls' ps a')
              o₂ := fun hw₁ hw₂ hr' => by
      obtain ⟨o₁, o₂, hc₁, hc₂, ho⟩ := CodataType.blockRel_unfold hm hn hT hEA hr'
      exact ⟨o₁, o₂, (hr X hX T hT _ hEA o₁ o₂).1 ho, fun _ _ =>
        ⟨ObsEquiv.of_computes hd h hI.toAsMany _ hw₁ hc₁,
          ObsEquiv.of_computes hd h hI.toAsMany _ hw₂ hc₂⟩⟩
    have hrel' : ∃ w₁ w₂, Computesι sig ι t₁ w₁ ∧ Computesι sig ι t₂ w₂ ∧
        CodataType.blockRel decl.codataTypes E S T.name (.inst T.name qs ls ps a) w₁ w₂ := by
      rcases hrel with hrel | hr'
      · exact hrel
      · obtain ⟨o₁, o₂, hc₁, hc₂, -⟩ := CodataType.blockRel_unfold hm hn hT hEA hr'
        refine ⟨_, _, ?_, ?_, hr'⟩
        · obtain ⟨_, _, _, _, _, _, _, _, _, rfl, -⟩ := hc₁
          exact (Whnf.corec ..).computes
        · obtain ⟨_, _, _, _, _, _, _, _, _, rfl, -⟩ := hc₂
          exact (Whnf.corec ..).computes
    obtain ⟨w₁, w₂, hw₁, hw₂, hw⟩ := hrel'
    obtain ⟨o₁, o₂, ho, hobs⟩ := hc hw₁ hw₂ hw
    refine ⟨_, _, o₁, o₂, hDes, ho, hobs, fun B u₁ u₂ hu => ?_, fun D' B u₁ u₂ u₁' u₂' hu =>
      BlockFamily.leaf_congr_computes (hu.resolve_left (by rw [hq]; nofun)).1
        (hu.resolve_left (by rw [hq]; nofun)).2⟩
    obtain ⟨w₁, w₂, hw₁, hw₂, hEB, hw⟩ := hu B (Term.LevelEquiv.refl _)
    obtain ⟨ls₁, hI₁, a₁, rfl, hE₁, hl⟩ := hsupp B hEB
    have hU' := levelRel_univ_iff.2 (UnivRel.codata (sig := sig) (ι := ι) h hI₁ rfl hq
      hl E hE₁ hEB S hS hr hb hm)
    have hU := HasEq.univ _ hU'
    have hB := (Whnf.inst (sig := sig.interpret ι) T.name qs ls₁ ps a₁).computes
    exact ⟨⟨hd, _, _, _, hB, hB, hU, hU, fun _ _ => .rfl⟩,
      fun _ => ⟨_, w₁, w₂, _, hB, hw₁, hw₂, hU, hw⟩,
      fun hp => absurd hp (Computesι.not_computesToProp hd hB hU')⟩
  · let X := Family.gfp E (CodataType.blockTruthStep decl.codataTypes S)
    have hX : X.Respects E := Family.gfp_respects
    have hDes := hS _ (hX.restrict hE.isPer) T hT ls hI a hEA
    rw [← hq] at hDes
    have htr : CodataType.blockTruth decl.codataTypes E S T.name (.inst T.name qs ls ps a) := by
      rcases hrel with ⟨_, _, -, -, hr⟩ | hr
      · exact (hRb _ _).1 hr
      · exact (hRb _ _).1 hr
    obtain ⟨o, ho⟩ := CodataType.blockTruth_unfold hm hn hT hEA htr
    refine ⟨_, _, o, o, hDes, (hr X hX T hT _ hEA o o).1 ho, fun _ _ => ⟨.inl hq, .inl hq⟩,
      fun B u₁ u₂ hu => ?_, fun _ _ _ _ _ _ _ => .rfl⟩
    obtain ⟨hEB, hw⟩ := hu B (Term.LevelEquiv.refl _)
    obtain ⟨ls₁, hI₁, a₁, rfl, hE₁, hl⟩ := hsupp B hEB
    have hP := levelRel_prop_iff.2 (PropRel.codata (sig := sig) (ι := ι) h hI₁ rfl hq
      hl E hE₁ hEB S hS hr hb hm)
    have hU := HasEq.prop (sig := sig) (ι := ι) _ _ hP fun _ _ => .rfl
    have hB := (Whnf.inst (sig := sig.interpret ι) T.name qs ls₁ ps a₁).computes
    have hp : ComputesToProp sig ι (.inst T.name qs ls₁ ps a₁) := ⟨_, hB, _, _, hP⟩
    exact ⟨⟨hd, _, _, _, hB, hB, hU, hU, fun _ _ => .rfl⟩, fun hn => absurd hp hn,
      fun _ => ⟨_, _, hB, hU, hw⟩⟩

/-- The observations of two equal terms of an instance of a codata type none of whose destructors is
recursive or nested are related by the equality of the destructors of the type at the arguments of
the instance, and compute as the observations that it relates, whatever the instance that the
observations carry. -/
theorem ValidEqTerm₀.relatedObs_plain (hd : sig.Distinct) {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hI : decl.AsMany qs ls ps)
    (hrec : (T.body hI.inst).Plain decl.names) {a : InstanceArgs 0 [] decl.scope}
    {t₁ t₂ : Term 0 []} (ht : ValidEqTerm₀ sig ι t₁ t₂ (.inst D qs ls ps a)) :
    ∃ (S : ObsRel) (o₁ o₂ : Observations),
      DesRel sig ι hI.sort.level.closedValue
        (fun m _ => levelRel sig ι m) (decl.sort hI.inst).quality (fun _ => .plain)
        ((T.body hI.inst).substLevels hI.levelSubst) a.toSubst S ∧ S o₁ o₂ ∧
      ∀ {Δ : Scope} (ls' : List (Level 0)) (a' : InstanceArgs 0 [] Δ),
        ObsEquiv sig ι (decl.sort hI.inst).quality
          ((T.body hI.inst).substLevels hI.levelSubst) (t₁.observation D qs ls' ps a') o₁ ∧
        ObsEquiv sig ι (decl.sort hI.inst).quality
          ((T.body hI.inst).substLevels hI.levelSubst) (t₂.observation D qs ls' ps a') o₂ := by
  obtain ⟨R, S, o₁, o₂, hDes, hS, hobs, -⟩ := ValidEqTerm₀.relatedObs_direct hd h hI ht
  have hrs : (fun i => ((T.body hI.inst).nestAt decl.names i).map R) = fun _ => .plain :=
    funext fun i => by
      rw [hrec.nestAt i]
      rfl
  exact ⟨S, o₁, o₂, hrs ▸ hDes, hS, hobs⟩

/-- The observations of two equal terms of a codata type none of whose destructors is recursive or
nested are equal, by each destructor, at the observations of the first term by the destructors
before it. -/
theorem DesRel.at_pos (hd : sig.Distinct) {n : Nat} {s : Quality} {d : Name} {p q ς : Grade}
    {ps : List Parameter} :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors 0 Γ ns} → {Ξ : Scope} →
      {Θ : Telescope 0 Ξ ps} → {B : Term 0 (Ξ.extend ps.length)} →
      {ψ : ResultOwnership Grade ps.length} → (hpos : ds.Pos d p q ς Ξ Θ B ψ) →
      {rs : Nat → Nest NestLeaf} → (∀ i, rs i = .plain) → {θ : Subst 0 [] Γ} → {S : ObsRel} →
      DesRel sig ι n (fun m _ => levelRel sig ι m) s rs ds @θ S →
      {o₁ o₂ f₁ f₂ : Observations} → S o₁ o₂ → ObsEquiv sig ι s ds f₁ o₁ →
      ObsEquiv sig ι s ds f₂ o₂ → ∀ ts us : Args 0 [] ps,
      EqSubst sig ι (Context.empty.append (Θ.subst (hpos.obsSubst f₁ θ))) ts.toSubst us.toSubst →
      ValidEqTerm₀ sig ι ((f₁ d ps).subst ts.toSubst) ((f₂ d ps).subst us.toSubst)
        (B.subst (Subst.append (hpos.obsSubst f₁ θ) ts.toSubst))
  | _, _, _, _, _, _, _, .here, _, hN, _, _, h, _, _, _, _, hS, hf₁, hf₂ =>
    (DesRel.head hd h (hN 0) hS hf₁ hf₂).1
  | _, _, _, _, _, _, _, .there hpos, _, hN, _, _, h, _, _, _, _, hS, hf₁, hf₂ =>
    have ⟨_, h', hS'⟩ := (DesRel.head hd h (hN 0) hS hf₁ hf₂).2
    DesRel.at_pos hd hpos (fun i => hN (i + 1)) h' hS' hf₁.tail hf₂.tail

/-! ## Observations of the Maps

At a recursive destructor, the observation of a map is a map again, not the resumption of an
observation at a type of positions, so that the observations of a map are not those of the term that
it maps.
The types of the destructors are the same at both, since no destructor depends on one whose result
has a position. -/

/-- Observations that satisfy `P` at each destructor, when a term satisfies it at each. -/
theorem Destructors.exists_observations {k' : Nat} :
    {Γ : Scope} → {ns : List Name} → (ds : Destructors k' Γ ns) → ns.Nodup →
    {P : ∀ {d : Name} {p q ς : Grade} {ps : List Parameter} {Ξ : Scope} {Θ : Telescope k' Ξ ps}
      {B : Term k' (Ξ.extend ps.length)} {ψ : ResultOwnership Grade ps.length},
      ds.Pos d p q ς Ξ Θ B ψ → Term 0 (Scope.extend [] ps.length) → Prop} →
    (∀ {d : Name} {p q ς : Grade} {ps : List Parameter} {Ξ : Scope} {Θ : Telescope k' Ξ ps}
      {B : Term k' (Ξ.extend ps.length)} {ψ : ResultOwnership Grade ps.length}
      (h : ds.Pos d p q ς Ξ Θ B ψ), ∃ t, P h t) →
    ∃ o : Observations, ∀ {d : Name} {p q ς : Grade} {ps : List Parameter} {Ξ : Scope}
      {Θ : Telescope k' Ξ ps} {B : Term k' (Ξ.extend ps.length)}
      {ψ : ResultOwnership Grade ps.length} (h : ds.Pos d p q ς Ξ Θ B ψ), P h (o d ps)
  | _, _, .nil, _, _, _ => ⟨fun _ _ => .sort ⟨.type, .zero⟩, fun h => nomatch h⟩
  | _, _, .cons (d := d₀) (ps := ps₀) _ _ _ _ _ _ _ ds, hn, P, h => by
    obtain ⟨o, ho⟩ := ds.exists_observations (List.nodup_cons.1 hn).2 (P := fun h => P (.there h))
      fun hp => h (.there hp)
    obtain ⟨t, ht⟩ := h .here
    refine ⟨fun d ps => if e : d = d₀ ∧ ps = ps₀ then e.2 ▸ t else o d ps, ?_⟩
    intro d p q ς ps Ξ Θ B ψ hp
    cases hp with
    | here => simpa using ht
    | there hp =>
      have e : ¬(d = d₀ ∧ ps = ps₀) := fun e => (List.nodup_cons.1 hn).1 (e.1 ▸ hp.mem)
      simp only [e, ↓reduceDIte]
      exact ho hp

/-- The types of a destructor of destructors weakened by the renaming `α` are the same at two
substitutions that agree on the variables that `α` reaches. -/
theorem Destructors.Pos.subst_obsSubst_rename {k k' : Nat} {Γ' : Scope}
    (o : Name → (ps' : List Parameter) → Term k (Γ'.extend ps'.length))
    (L : Fin k' → Level k) {d : Name} {p q ς : Grade} {ps : List Parameter} :
    {Γ Γ₀ : Scope} → {ns : List Name} → (ds₀ : Destructors k' Γ₀ ns) → (α : Ren Γ Γ₀) →
      ∀ (ds : Destructors k' Γ ns), ds = ds₀.rename α → {Ξ : Scope} →
      {Θ : Telescope k' Ξ ps} → {B : Term k' (Ξ.extend ps.length)} →
      {ψ : ResultOwnership Grade ps.length} → (h : ds.Pos d p q ς Ξ Θ B ψ) →
      {θ₁ θ₂ : Subst k Γ' Γ} → (∀ {e} (x : Var Γ₀ e), θ₁ (α x) = θ₂ (α x)) →
      (Θ.substLevels L).subst (h.obsSubst o θ₁) = (Θ.substLevels L).subst (h.obsSubst o θ₂) ∧
      (B.substLevels L).subst (Subst.liftN ps.length (h.obsSubst o θ₁)) =
        (B.substLevels L).subst (Subst.liftN ps.length (h.obsSubst o θ₂))
  | _, _, _, .nil, _, _, e, _, _, _, _, h, _, _, _ => by
    rw [Destructors.rename] at e
    subst e
    nomatch h
  | _, _, _, .cons _ _ _ Θ₀ B₀ _ _ ds₀, α, _, e, _, _, _, _, h, θ₁, θ₂, hθ => by
    rw [Destructors.rename] at e
    subst e
    cases h with
    | here =>
      refine ⟨?_, ?_⟩
      · rw [Telescope.substLevels_rename]
        exact (Telescope.subst_rename_of (fun x => hθ x) _).trans
          (Telescope.subst_rename_of (fun _ => rfl) _).symm
      · rw [Term.substLevels_rename]
        exact (Term.subst_rename_of (Subst.liftN_rename_of _ fun x => hθ x) _).trans
          (Term.subst_rename_of (Subst.liftN_rename_of _ fun _ => rfl) _).symm
    | there h =>
      exact Destructors.Pos.subst_obsSubst_rename o L ds₀ (Ren.lift α) _ rfl h fun x => by
        cases x with
        | zero => rfl
        | succ x => exact hθ x

/-- The types of a destructor are the same at two observations that agree on the destructors whose
result has no position, when no destructor depends on another one. -/
theorem Destructors.Independent.subst_obsSubst {k k' : Nat} {α : Type} {Γ' : Scope}
    {o₁ o₂ : Name → (ps' : List Parameter) → Term k (Γ'.extend ps'.length)}
    (L : Fin k' → Level k) {d : Name} {p q ς : Grade} {ps : List Parameter} :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors k' Γ ns} → {Λ : Nesting α Γ} →
      ds.Independent @Λ →
      (∀ (d' : Name) (p' q' ς' : Grade) (ps' : List Parameter) (Ξ : Scope) (Θ : Telescope k' Ξ ps')
        (B : Term k' (Ξ.extend ps'.length)) (ψ : ResultOwnership Grade ps'.length)
        (h : ds.Pos d' p' q' ς' Ξ Θ B ψ),
        B.nest (fun _ => none) (Nesting.liftN ps'.length (h.nesting @Λ)) = .plain →
          o₁ d' ps' = o₂ d' ps') →
      {Ξ : Scope} → {Θ : Telescope k' Ξ ps} → {B : Term k' (Ξ.extend ps.length)} →
      {ψ : ResultOwnership Grade ps.length} → (h : ds.Pos d p q ς Ξ Θ B ψ) →
      (θ : Subst k Γ' Γ) →
      (Θ.substLevels L).subst (h.obsSubst o₁ θ) = (Θ.substLevels L).subst (h.obsSubst o₂ θ) ∧
      (B.substLevels L).subst (Subst.liftN ps.length (h.obsSubst o₁ θ)) =
        (B.substLevels L).subst (Subst.liftN ps.length (h.obsSubst o₂ θ))
  | _, _, .nil, _, _, _, _, _, _, _, h, _ => nomatch h
  | _, _, .cons (d := d₀) (ps := ps₀) _ _ _ _ B₀ _ _ ds, Λ, hi, ho, _, _, _, _, h, θ => by
    cases h with
    | here => exact ⟨rfl, rfl⟩
    | there h =>
    have ih := fun θ => Destructors.Independent.subst_obsSubst (o₁ := o₁) (o₂ := o₂) L hi.2
      (fun d' p' q' ς' ps' Ξ Θ B ψ h => ho d' p' q' ς' ps' Ξ Θ B ψ (.there h)) h θ
    by_cases hB : B₀.nest (fun _ => none) (Nesting.liftN ps₀.length @Λ) = .plain
    · simp only [Destructors.Pos.obsSubst]
      rw [ho _ _ _ _ _ _ _ _ _ .here hB]
      exact ih _
    · obtain ⟨ds', e⟩ := hi.1 hB
      have hr := Destructors.Pos.subst_obsSubst_rename o₁ L ds' Ren.weaken ds e h
        (θ₁ := Subst.snoc (e := .secondOrder ps₀ _) θ (o₁ d₀ ps₀))
        (θ₂ := Subst.snoc (e := .secondOrder ps₀ _) θ (o₂ d₀ ps₀)) fun _ => rfl
      exact ⟨hr.1.trans (ih _).1, hr.2.trans (ih _).2⟩

/-- Observations that compute as `g`, when `v` computes as `g` at the destructors whose result has
no position, and that give each destructor the types that `v` gives it, when no destructor depends
on another one. -/
theorem Destructors.Independent.exists_agree {k' : Nat} {α : Type} {Γ : Scope} {ns : List Name}
    {ds : Destructors k' Γ ns} {Λ : Nesting α Γ} (hind : ds.Independent @Λ) (hn : ns.Nodup)
    (L : Fin k' → Level 0) {s : Quality} {v g : Observations}
    (hv : ∀ {d : Name} {p q ς : Grade} {ps : List Parameter} {Ξ : Scope} {Θ : Telescope k' Ξ ps}
      {B : Term k' (Ξ.extend ps.length)} {ψ : ResultOwnership Grade ps.length}
      (hpos : ds.Pos d p q ς Ξ Θ B ψ),
      B.nest (fun _ => none) (Nesting.liftN ps.length (hpos.nesting @Λ)) = .plain →
      s = .type → hpos.sort.quality = .type → ∀ (us : Args 0 [] ps) w,
        Computesι sig ι ((v d ps).subst us.toSubst) w ↔
          Computesι sig ι ((g d ps).subst us.toSubst) w) :
    ∃ f : Observations,
      (∀ o, ObsEquiv sig ι s (ds.substLevels L) g o → ObsEquiv sig ι s (ds.substLevels L) f o) ∧
      ∀ {d : Name} {p q ς : Grade} {ps : List Parameter} {Ξ : Scope} {Θ : Telescope k' Ξ ps}
        {B : Term k' (Ξ.extend ps.length)} {ψ : ResultOwnership Grade ps.length}
        (hpos : ds.Pos d p q ς Ξ Θ B ψ) (θ : Subst 0 [] Γ),
        (Θ.substLevels L).subst (hpos.obsSubst f θ) =
            (Θ.substLevels L).subst (hpos.obsSubst v θ) ∧
          (B.substLevels L).subst (Subst.liftN ps.length (hpos.obsSubst f θ)) =
            (B.substLevels L).subst (Subst.liftN ps.length (hpos.obsSubst v θ)) := by
  obtain ⟨f, hf⟩ := ds.exists_observations hn
    (P := fun {d _ _ _ ps' _ _ B _} hpos t =>
      (B.nest (fun _ => none) (Nesting.liftN ps'.length (hpos.nesting @Λ)) = .plain → t = v d ps') ∧
      (B.nest (fun _ => none) (Nesting.liftN ps'.length (hpos.nesting @Λ)) ≠ .plain →
        t = g d ps')) fun {_ _ _ _ ps' _ _ B _} hpos => by
      rcases Decidable.em
        (B.nest (fun _ => none) (Nesting.liftN ps'.length (hpos.nesting @Λ)) = .plain) with hB | hB
      · exact ⟨_, fun _ => rfl, fun h => absurd hB h⟩
      · exact ⟨_, fun h => absurd h hB, fun _ => rfl⟩
  refine ⟨f, fun o ho => ?_, fun hpos θ => hind.subst_obsSubst (o₁ := f) (o₂ := v) L
    (fun _ _ _ _ _ _ _ _ _ hp hB => (hf hp).1 hB) hpos θ⟩
  rcases ho with hq | ho
  · exact .inl hq
  cases s with
  | prop => exact .inl rfl
  | type =>
  refine .inr fun {d p q ς ps Ξ Θ B ψ} hp => ?_
  refine Destructors.Pos.substLevels_rec L ds ?_ Ξ Θ B ψ hp
  intro Ξ Θ B ψ hp hq τ w
  obtain ⟨ts, rfl⟩ := Subst.exists_args ps @τ
  refine Iff.trans ?_ (ho (hp.substLevels _) hq ts.toSubst w)
  rcases Decidable.em
    (B.nest (fun _ => none) (Nesting.liftN ps.length (hp.nesting @Λ)) = .plain) with hB | hB
  · rw [(hf hp).1 hB]
    exact hv hp hB rfl ((congrArg Universe.quality (hp.sort_substLevels L)).symm.trans hq) ts w
  · rw [(hf hp).2 hB]

/-- Equal arguments of the first destructor are equal to themselves. -/
theorem DesRel.args_left (hd : sig.Distinct) {n : Nat} {s : Quality} {rs : Nat → Nest NestLeaf}
    {Γ : Scope} {d : Name} {ns : List Name} {ps : List Parameter} {p q ς : Grade}
    {Θ : Telescope 0 Γ ps} {B : Term 0 (Γ.extend ps.length)} {κ_B : Universe 0}
    {ψ : ResultOwnership Grade ps.length} {ds : Destructors 0 (.secondOrder ps ψ :: Γ) ns}
    {θ : Subst 0 [] Γ} {S : ObsRel}
    (h : DesRel sig ι n (fun m _ => levelRel sig ι m) s rs (.cons (d := d) p q ς Θ B κ_B ψ ds) @θ S)
    {ts us : Args 0 [] ps}
    (hts : EqSubst sig ι (Context.empty.append (Θ.subst θ)) ts.toSubst us.toSubst) :
    EqSubst sig ι (Context.empty.append (Θ.subst θ)) ts.toSubst ts.toSubst := by
  obtain ⟨SΘ, hΘ⟩ : ∃ SΘ, TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain)
      (Θ.subst θ) SΘ := by
    cases h with
    | cons hΘ | recursive _ hΘ | nested _ hΘ => exact ⟨_, hΘ⟩
  exact (TelRel.eqSubst_iff_plain hd hΘ ts ts).1
    ((TelRel.isPer hd (levelRel_isPer_lt hd _) (fun _ => .plain) hΘ).left
      ((TelRel.eqSubst_iff_plain hd hΘ ts us).2 hts))

/-- The type of the first destructor computes to a proposition when it is of a sort of
propositions, or when the codata type is. -/
theorem DesRel.head_prop (hd : sig.Distinct) {n : Nat} {s : Quality} {rs : Nat → Nest NestLeaf}
    {Γ : Scope} {d : Name} {ns : List Name} {ps : List Parameter} {p q ς : Grade}
    {Θ : Telescope 0 Γ ps} {B : Term 0 (Γ.extend ps.length)} {κ_B : Universe 0}
    {ψ : ResultOwnership Grade ps.length} {ds : Destructors 0 (.secondOrder ps ψ :: Γ) ns}
    {θ : Subst 0 [] Γ} {S : ObsRel}
    (h : DesRel sig ι n (fun m _ => levelRel sig ι m) s rs (.cons (d := d) p q ς Θ B κ_B ψ ds) @θ S)
    (hr : rs 0 = .plain) {ts : Args 0 [] ps}
    (hts : EqSubst sig ι (Context.empty.append (Θ.subst θ)) ts.toSubst ts.toSubst)
    (hq : s = .prop ∨ κ_B.quality = .prop) :
    ComputesToProp sig ι (B.subst (Subst.append θ ts.toSubst)) := by
  cases h with
  | recursive hrs | nested hrs => rw [hr] at hrs; cases hrs
  | cons hΘ F hB hF hκ =>
    have hts := (TelRel.eqSubst_iff_plain hd hΘ ts ts).2 hts
    obtain ⟨v, hv⟩ := hB ts hts
    refine ⟨v, hv, (hF ts hts v hv).isProp (hq.elim (fun hs => ?_) id)⟩
    subst hs
    revert hκ
    show κ_B.quality ≤ .prop → _
    cases κ_B.quality
    · exact fun h => absurd h (by decide)
    · exact fun _ => rfl

/-- The observations by each destructor of two equal terms of a codata type are related at the
observations of the first term by the destructors before it: they are equal when the result holds
no type of the block, and the relation of the block relates them at a recursive destructor. -/
theorem DesRel.at_pos_direct (hd : sig.Distinct) {n : Nat} {s : Quality} {d : Name} {p q ς : Grade}
    {ps : List Parameter} {names : List Name} {D : Name} {R : Name → NestLeaf}
    (hR : ∀ B u₁ u₂ u₁' u₂', (s = .prop ∨ (∀ w, Computesι sig ι u₁ w ↔ Computesι sig ι u₁' w) ∧
      ∀ w, Computesι sig ι u₂ w ↔ Computesι sig ι u₂' w) → (R D B u₁ u₂ ↔ R D B u₁' u₂')) :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors 0 Γ ns} → {Ξ : Scope} →
      {Θ : Telescope 0 Ξ ps} → {B : Term 0 (Ξ.extend ps.length)} →
      {ψ : ResultOwnership Grade ps.length} → (hpos : ds.Pos d p q ς Ξ Θ B ψ) →
      ds.Direct names D → {θ : Subst 0 [] Γ} → {S : ObsRel} →
      DesRel sig ι n (fun m _ => levelRel sig ι m) s (fun i => (ds.nestAt names i).map R) ds @θ S →
      {o₁ o₂ f₁ f₂ : Observations} → S o₁ o₂ → ObsEquiv sig ι s ds f₁ o₁ →
      ObsEquiv sig ι s ds f₂ o₂ → ∀ ts us : Args 0 [] ps,
      EqSubst sig ι (Context.empty.append (Θ.subst (hpos.obsSubst f₁ θ))) ts.toSubst us.toSubst →
      EqSubst sig ι (Context.empty.append (Θ.subst (hpos.obsSubst f₁ θ))) ts.toSubst ts.toSubst ∧
      (B.blockNest names = .plain →
        ValidEqTerm₀ sig ι ((f₁ d ps).subst ts.toSubst) ((f₂ d ps).subst us.toSubst)
            (B.subst (Subst.append (hpos.obsSubst f₁ θ) ts.toSubst)) ∧
          (s = .prop ∨ hpos.sort.quality = .prop →
            ComputesToProp sig ι (B.subst (Subst.append (hpos.obsSubst f₁ θ) ts.toSubst)))) ∧
      (B.blockNest names = .direct D → (s = .prop ∨ hpos.sort.quality = .type) →
        R D (B.subst (Subst.append (hpos.obsSubst f₁ θ) ts.toSubst)) ((f₁ d ps).subst ts.toSubst)
          ((f₂ d ps).subst us.toSubst))
  | _, _, _, _, _, _, _, .here, _, _, _, h, _, _, _, _, hS, hf₁, hf₂ => fun ts us hts =>
    ⟨h.args_left hd hts,
      fun hB => ⟨(DesRel.head hd h (congrArg (Nest.map R) hB) hS hf₁ hf₂).1 ts us hts,
        h.head_prop hd (congrArg (Nest.map R) hB) (h.args_left hd hts)⟩,
      fun hB hκ => (DesRel.headLeaf hd h (congrArg (Nest.map R) hB) (fun _ _ => hR _) hS hf₁
        hf₂).1 hκ ts us hts⟩
  | _, _, .cons (d := d₀) (ps := ps₀) .., _, _, _, _, .there hpos, hdir, _, _, h, _, _, f₁, _, hS,
      hf₁, hf₂ => by
    rcases hdir.cons_inv.1 with hB | hB
    · have ⟨_, h', hS'⟩ := (DesRel.head hd h (congrArg (Nest.map R) hB) hS hf₁ hf₂).2
      exact DesRel.at_pos_direct hd hR hpos hdir.cons_inv.2 h' hS' hf₁.tail hf₂.tail
    · have ⟨_, h', hS'⟩ :=
        (DesRel.headLeaf hd h (congrArg (Nest.map R) hB) (fun _ _ => hR _) hS hf₁ hf₂).2 (f₁ d₀ ps₀)
      exact DesRel.at_pos_direct hd hR hpos hdir.cons_inv.2 h' hS' hf₁.tail hf₂.tail

/-- The observations by each destructor of two equal terms of a codata type are equal at the types
that the observations `v` of another term give, when `v` computes as the observations of the first
term at the destructors whose result has no position, since no destructor depends on another
one.
The type of the observations computes to a proposition when it, or the codata type, is of a sort of
propositions. -/
theorem ValidEqTerm₀.obs_of_agree (hd : sig.Distinct) {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hI : decl.AsMany qs ls ps) {α : Type} {Λ : Nesting α decl.scope}
    (hdir : (T.body hI.inst).Direct decl.names D) (hind : (T.body hI.inst).Independent @Λ)
    {a : InstanceArgs 0 [] decl.scope} {t₁ t₂ : Term 0 []}
    (ht : ValidEqTerm₀ sig ι t₁ t₂ (.inst D qs ls ps a)) {Δ : Scope} {ls₁ ls₂ : List (Level 0)}
    {a₁ a₂ : InstanceArgs 0 [] Δ} {v : Observations}
    (hv : ∀ {d : Name} {p q ς : Grade} {ps' : List Parameter} {Ξ : Scope}
      {Θ : Telescope decl.levels Ξ ps'} {B : Term decl.levels (Ξ.extend ps'.length)}
      {ψ : ResultOwnership Grade ps'.length} (hpos : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ),
      B.nest (fun _ => none) (Nesting.liftN ps'.length (hpos.nesting @Λ)) = .plain →
      (decl.sort hI.inst).quality = .type → hpos.sort.quality = .type → ∀ (us : Args 0 [] ps') w,
        Computesι sig ι ((v d ps').subst us.toSubst) w ↔
          Computesι sig ι ((t₁.observation D qs ls₁ ps a₁ d ps').subst us.toSubst) w)
    {d : Name} {p q ς : Grade} {ps' : List Parameter} {Ξ : Scope}
    {Θ : Telescope decl.levels Ξ ps'} {B : Term decl.levels (Ξ.extend ps'.length)}
    {ψ : ResultOwnership Grade ps'.length} (hpos : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ)
    {ts us : Args 0 [] ps'}
    (hκ : B.blockNest decl.names = .direct D →
      (decl.sort hI.inst).quality = .prop ∨ hpos.sort.quality = .type)
    (hts : EqSubst sig ι (Context.empty.append ((Θ.substLevels hI.levelSubst).subst
      (hpos.obsSubst v a.toSubst))) ts.toSubst us.toSubst) :
    ValidEqTerm₀ sig ι ((t₁.observation D qs ls₁ ps a₁ d ps').subst ts.toSubst)
      ((t₂.observation D qs ls₂ ps a₂ d ps').subst us.toSubst)
        ((B.substLevels hI.levelSubst).subst
          (Subst.append (hpos.obsSubst v a.toSubst) ts.toSubst)) ∧
      (B.blockNest decl.names = .plain →
        (decl.sort hI.inst).quality = .prop ∨ hpos.sort.quality = .prop →
          ComputesToProp sig ι ((B.substLevels hI.levelSubst).subst
            (Subst.append (hpos.obsSubst v a.toSubst) ts.toSubst))) := by
  obtain ⟨f, hfo, hft⟩ := hind.exists_agree (hd.destructors_nodup h) hI.levelSubst hv
  obtain ⟨eΘ, eB⟩ := hft hpos a.toSubst
  rw [← eΘ] at hts
  rw [← Term.subst_append, ← eB, Term.subst_append]
  have key : ∀ {t' : Term 0 []} {us : Args 0 [] ps'} {ls' : List (Level 0)}
      {a' : InstanceArgs 0 [] Δ}, ValidEqTerm₀ sig ι t₁ t' (.inst D qs ls ps a) →
      EqSubst sig ι (Context.empty.append ((Θ.substLevels hI.levelSubst).subst
        (hpos.obsSubst f a.toSubst))) ts.toSubst us.toSubst →
      EqSubst sig ι (Context.empty.append ((Θ.substLevels hI.levelSubst).subst
          (hpos.obsSubst f a.toSubst))) ts.toSubst ts.toSubst ∧
        ValidEqTerm₀ sig ι ((f d ps').subst ts.toSubst)
          ((t'.observation D qs ls' ps a' d ps').subst us.toSubst)
          ((B.substLevels hI.levelSubst).subst
            (Subst.append (hpos.obsSubst f a.toSubst) ts.toSubst)) ∧
        (B.blockNest decl.names = .plain →
          (decl.sort hI.inst).quality = .prop ∨ hpos.sort.quality = .prop →
            ComputesToProp sig ι ((B.substLevels hI.levelSubst).subst
              (Subst.append (hpos.obsSubst f a.toSubst) ts.toSubst))) :=
    fun {t' us ls' a'} ht hts => by
    obtain ⟨R, S, o₁, o₂, hDes, hS, hobs, hR, hRc⟩ := ValidEqTerm₀.relatedObs_direct hd h hI ht
    rw [← Destructors.Pos.obsSubst_posSubstLevels_eq] at hts ⊢
    have hr := DesRel.at_pos_direct hd (fun _ => hRc D _) (hpos.substLevels hI.levelSubst)
      (names := decl.names) (hdir.substLevels _) (R := R) (S := S) (θ := a.toSubst)
      (by
        have e : (fun i => (((T.body hI.inst).substLevels hI.levelSubst).nestAt decl.names i).map R)
            = fun i => ((T.body hI.inst).nestAt decl.names i).map R := funext fun i => by
          rw [Destructors.nestAt, Destructors.nestAt, Destructors.nest_substLevels]
        rw [e]
        exact hDes) hS (hfo _ (hobs ls₁ a₁).1) (hobs ls' a').2 ts us hts
    rw [Term.blockNest_substLevels] at hr
    have eq : (hpos.substLevels hI.levelSubst).sort.quality = hpos.sort.quality :=
      congrArg Universe.quality (hpos.sort_substLevels _)
    rw [eq] at hr
    refine ⟨hr.1, ?_, fun hB => (hr.2.1 hB).2⟩
    rcases hdir.pos hpos with hB | hB
    · exact (hr.2.1 hB).1
    · exact hR _ _ _ (hr.2.2 hB (hκ hB))
  obtain ⟨hus, ht₂, hp⟩ := key (ls' := ls₂) (a' := a₂) ht hts
  exact ⟨(key ht.left hus).2.1.symm.trans ht₂, hp⟩

/-! ## Map of a Codata Type

A branch of the map of a codata type binds the parameters that vary and the state `z`, so that at
closed arguments `b̄` that vary and at a term `t` it speaks of the observation of `t` at the
arguments `b̄`. -/

namespace TypeDeclaration.AsMany

variable {decl : TypeDeclaration} {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
  (hI : decl.AsMany qs ls ps) (as : InstanceArgs 0 [] decl.scope)
  (bs : Args 0 [] decl.varyingParams) (p : Parameter) (t : Term 0 [])

/-- The states of a map at a type of its block hold one term of the instance that they map. -/
theorem stateOf_mapStates {D : Name} : (Ds : List Name) → D ∈ Ds →
    (hI.mapStates as Ds).stateOf Ds D = some ⟨decl.varyingParams.length, [⟨Grade.one, Grade.one⟩],
      .cons .zero ⟨Grade.one, Grade.one⟩ (hI.typeAt D as) .nil, [hI.sort]⟩
  | D' :: Ds, h => by
    unfold States.stateOf
    by_cases e : D' = D
    · subst e
      simp [List.idxOf?_cons, mapStates, States.get, States.sorts]
    · have ih := stateOf_mapStates Ds ((List.mem_cons.1 h).resolve_left (Ne.symm e))
      unfold States.stateOf at ih
      have e' : (D' == D) = false := by simp [e]
      rw [List.idxOf?_cons, e']
      cases hj : Ds.idxOf? D with
      | none => simp [hj] at ih
      | some j =>
        rw [hj] at ih
        simpa [mapStates, States.get, States.sorts] using ih

theorem mapArgs_subst_append :
    (hI.mapArgs as).subst (Subst.append bs.toSubst (Args.cons (p := p) t .nil).toSubst) =
      (as.uniform decl.varying).withVarying bs := by
  let σ₀ : Subst 0 [] [] := fun {_} y => nomatch y
  have h := InstanceArgs.boundVarying_subst_append σ₀ as bs
  rw [InstanceArgs.subst_id_of (fun x => by cases x)] at h
  rw [mapArgs, ← h]
  exact InstanceArgs.subst_rename_of (α := Ren.weakenN 1) (fun y =>
    (Subst.append_weakenN _ _ y).trans (Subst.append_empty σ₀ bs.toSubst y).symm) _

theorem mapObservation_subst_append (c : decl.CodataCase hI.inst) :
    (hI.mapObservation c as).subst (Subst.liftN c.ps₁.length
        (Subst.append bs.toSubst (Args.cons (p := p) t .nil).toSubst)) =
      t.observation c.T'.name qs ls ps ((as.uniform decl.varying).withVarying bs) c.d c.ps₁ := by
  rw [mapObservation, Term.observation_subst, hI.mapArgs_subst_append]
  rfl

theorem mapResult_subst_append (c : decl.CodataCase hI.inst) :
    (hI.mapResult c as).subst (Subst.liftN c.ps₁.length
        (Subst.append bs.toSubst (Args.cons (p := p) t .nil).toSubst)) =
      (c.B.substLevels hI.levelSubst).subst (Subst.liftN _
        (c.hd.obsSubstOf c.T'.name qs ls ps ((as.uniform decl.varying).withVarying bs) t)) := by
  rw [mapResult, Term.subst_subst_of (Subst.liftN_subst_of _ (c.hd.obsSubstOf_subst _ _ _ _ _ _ _)),
    hI.mapArgs_subst_append]
  rfl

end TypeDeclaration.AsMany

section Resumed

variable {names : List Name} {r : Grade} {qs : List Quality} {ls : List (Level 0)}
  {ps : List Grade} {κ : Universe 0} {χ : Grade}

/-- The resumption of a term at an instance of a codata type that has a map is a corecursor of the
type. -/
theorem Term.Resumed.inst_corec (hd : sig.Distinct) {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) {qs₀ : List Quality} {ls' : List (Level 0)}
    {ps₀ : List Grade} {Δ : Scope} {as' : InstanceArgs 0 [] Δ} {νs : List (Nest Name)}
    {Ss : States 0 []} {gs : DestructorBranches 0 []} {t w : Term 0 []}
    (hr : Term.Resumed (sig.interpret ι) names r qs ls ps κ χ Ss gs (.inst νs)
      (.inst D qs₀ ls' ps₀ as') t w) :
    ∃ (ts : Terms 0 []) (Ss' : States 0 []) (gs' : DestructorBranches 0 []),
      w = .corec Grade.one D qs₀ ls' ps₀ as' ts Ss' gs' := by
  generalize hA : Term.inst D qs₀ ls' ps₀ as' = A at hr
  cases hr with
  | codata =>
    injection hA with _ hΔ hD hqs hls hps has
    subst hΔ hD hqs hls hps
    cases eq_of_heq has
    exact ⟨_, _, _, rfl⟩
  | data h' =>
    injection hA with _ _ hD
    subst hD
    exact (hd.interpret.not_hasDataType_hasCodataType h' h.interpret).elim

/-- A closed state, weakened then substituted, is itself. -/
theorem States.subst_rename_weakenN_closed {n : Nat} (Ss : States 0 [])
    (τ : Subst 0 [] (Scope.extend [] n)) : (Ss.rename (Ren.weakenN n)).subst τ = Ss := by
  rw [States.subst_rename_of (Ξ := []) (θ' := fun x => by cases x) (fun x => by cases x),
    States.subst_id_of (fun x => by cases x)]

/-- Closed branches, weakened then substituted, are themselves. -/
theorem DestructorBranches.subst_rename_weakenN_closed {n : Nat} (gs : DestructorBranches 0 [])
    (τ : Subst 0 [] (Scope.extend [] n)) : (gs.rename (Ren.weakenN n)).subst τ = gs := by
  rw [DestructorBranches.subst_rename_of (Ξ := []) (θ' := fun x => by cases x)
      (fun x => by cases x),
    DestructorBranches.subst_id_of (fun x => by cases x)]

variable (sig ι names r qs ls ps κ) in
/-- The states `Ss'` and the branches `gs'` are those of the map of a codata type at an instance
with the arguments `as'`, whose positions `νs` hold the states `Ss` and the branches `gs`: the
observations of the corecursor that they give, at any arguments that vary `a` and at any state `x`,
are the resumptions of those of `x`.
At a destructor whose result holds no type of the block, the branch of the map is a resumption `g`
of the observation of `x`, as which the observation of the corecursor computes; at a recursive
destructor, the observation of the corecursor reduces to the corecursor from the observation of
`x`, at the arguments that vary of the result. -/
def CodataType.IsMap {decl : TypeDeclaration} (D : Name)
    (T : CodataType decl.sorts decl.grades decl.levels decl.scope) {qs₀ : List Quality}
    {ls' : List (Level 0)} {ps₀ : List Grade} (hI' : decl.AsMany qs₀ ls' ps₀)
    (νs : List (Nest Name)) (as' : InstanceArgs 0 [] decl.scope) (Ss : States 0 [])
    (gs : DestructorBranches 0 []) (Ss' : States 0 []) (gs' : DestructorBranches 0 []) : Prop :=
  ∀ {d : Name} {p q ς : Grade} {ps' : List Parameter} {Ξ : Scope}
    {Θ : Telescope decl.levels Ξ ps'} {B : Term decl.levels (Ξ.extend ps'.length)}
    {ψ : ResultOwnership Grade ps'.length} (hpos : (T.body hI'.inst).Pos d p q ς Ξ Θ B ψ),
    (B.blockNest decl.names = .direct D →
      B.nest (fun _ => none) (Nesting.liftN ps'.length (hpos.nesting (Nesting.ofArgs νs))) =
        .inst νs) ∧
    ∀ (a : InstanceArgs 0 [] decl.scope) (x : Term 0 []),
    (B.blockNest decl.names = .plain → ∃ g : Term 0 (Scope.extend [] ps'.length),
      Term.Resumed (sig.interpret ι) names r qs ls ps κ Grade.one
        (Ss.rename (Ren.weakenN ps'.length)) (gs.rename (Ren.weakenN ps'.length))
        (B.nest (fun _ => none) (Nesting.liftN ps'.length (hpos.nesting (Nesting.ofArgs νs))))
        ((B.substLevels hI'.levelSubst).subst (Subst.liftN _ (hpos.obsSubstOf D qs₀ ls' ps₀
          ((as'.uniform decl.varying).withVarying (a.varying decl.varying)) x)))
        (x.observation D qs₀ ls' ps₀ (((InstanceArgs.positionsIn names κ r Ss νs as').uniform
          decl.varying).withVarying (a.varying decl.varying)) d ps') g ∧
      (hpos.sort.quality = .type → ∀ (us : Args 0 [] ps') v,
        Computesι sig ι (((Term.corec Grade.one D qs₀ ls' ps₀ a (.cons x .nil) Ss'
          gs').observation D qs₀ ls' ps₀ a d ps').subst us.toSubst) v ↔
          Computesι sig ι (g.subst us.toSubst) v)) ∧
    (B.blockNest decl.names = .direct D → sig.HasPrelude → hpos.sort.quality = .type →
      hI'.sort.quality = .type → ∀ (us : Args 0 [] ps') {qs₁ : List Quality}
        {ls₁ : List (Level 0)} {ps₁ : List Grade} {as₁ : InstanceArgs 0 [] decl.scope},
      (B.substLevels hI'.levelSubst).subst (Subst.append (hpos.obsSubstOf D qs₀ ls' ps₀ a
        (.corec Grade.one D qs₀ ls' ps₀ a (.cons x .nil) Ss' gs')) us.toSubst) =
          .inst D qs₁ ls₁ ps₁ as₁ →
      RedStar (sig.interpret ι)
        (((Term.corec Grade.one D qs₀ ls' ps₀ a (.cons x .nil) Ss' gs').observation D qs₀ ls'
          ps₀ a d ps').subst us.toSubst)
        (.corec Grade.one D qs₀ ls' ps₀ as₁ (.cons ((x.observation D qs₀ ls' ps₀
          (((InstanceArgs.positionsIn names κ r Ss νs as').uniform decl.varying).withVarying
            (a.varying decl.varying)) d ps').subst us.toSubst) .nil) Ss' gs'))

/-- The resumption `w` of a term `t` at an instance of a codata type that has a map is the
corecursor of the map whose state is `t`. -/
theorem Term.Resumed.codata_red (hd : sig.Distinct) {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) {qs₀ : List Quality} {ps₀ : List Grade}
    (hqp : Instance.AsMany decl.sorts decl.grades qs₀ ps₀) {ls' : List (Level 0)}
    {as' : InstanceArgs 0 [] decl.scope} {νs : List (Nest Name)} {Ss : States 0 []}
    {gs : DestructorBranches 0 []} {t w : Term 0 []}
    (hr : Term.Resumed (sig.interpret ι) names r qs ls ps κ χ Ss gs (.inst νs)
      (.inst D qs₀ ls' ps₀ as') t w) :
    ∃ (hI' : decl.AsMany qs₀ ls' ps₀) (Ss' : States 0 []) (gs' : DestructorBranches 0 []),
      w = .corec Grade.one D qs₀ ls' ps₀ as' (.cons t .nil) Ss' gs' ∧
      as'.InstancesAt νs ∧ (T.body hqp.inst).Direct decl.names D ∧
      (∀ (e : Scope.Entry) (x : Var decl.scope e), Nesting.ofArgs νs x ≠ .plain →
        x.level < decl.uniformScope.length ∧
          Destructors.Positive (fun _ _ => True) x (T.body hqp.inst)) ∧
      (T.body hqp.inst).Independent (Nesting.ofArgs νs) ∧
      CodataType.IsMap sig ι names r qs ls ps κ D T hI' νs as' Ss gs Ss' gs' := by
  generalize hA : Term.inst D qs₀ ls' ps₀ as' = A at hr
  cases hr with
  | data h' =>
    injection hA with _ _ hD
    subst hD
    exact (hd.interpret.not_hasDataType_hasCodataType h' h.interpret).elim
  | @codata _ _ _ _ _ _ _ _ _ _ _ _ _ gs' h' hI' hin hdir hpo hind hnest _ hgs _ hgr hgt =>
    injection hA with _ _ hD hqs hls hps has
    subst hD hqs hls hps
    obtain ⟨rfl, hT⟩ := hd.interpret.hasCodataType_unique h.interpret h'
    cases eq_of_heq hT
    cases eq_of_heq has
    obtain ⟨-, hTm, rfl⟩ := id h
    refine ⟨hI', _, _, rfl, hin, hdir T hTm rfl _, hpo, hind, ?_⟩
    intro d p q ς ps' Ξ Θ B ψ hpos
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hTm
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1
      (TypeDeclaration.mem_codataCases_of hj hpos.mem)
    let c : decl.CodataCase hI'.inst := ⟨i, j, T, d, p, q, ς, _, Ξ, Θ, B, ψ, hi, hpos⟩
    refine ⟨hnest c rfl, fun a x => ?_⟩
    obtain ⟨g, hg⟩ := hgs c
    let bs := a.varying decl.varying
    let s : Args 0 [] [⟨Grade.one, Grade.one⟩] := .cons x .nil
    have eSs : ((Ss.rename (Ren.weakenN decl.varyingParams.length)).rename (Ren.weakenN 1)).subst
        (Subst.append bs.toSubst s.toSubst) = Ss :=
      (States.subst_rename_weakenN_append _ s _).trans (States.subst_rename_weakenN_closed _ _)
    have egs : ((gs.rename (Ren.weakenN decl.varyingParams.length)).rename (Ren.weakenN 1)).subst
        (Subst.append bs.toSubst s.toSubst) = gs :=
      (DestructorBranches.subst_rename_weakenN_append _ s _).trans
        (DestructorBranches.subst_rename_weakenN_closed _ _)
    refine ⟨fun hB => ?_, fun hB hpre hq hsort us qs₁ ls₁ ps₁ as₁ hT' => ?_⟩
    · have hr₁ := (hgt c g rfl hB hg).subst (Subst.liftN ps'.length
        (Subst.append bs.toSubst s.toSubst))
      rw [States.subst_liftN_rename_weakenN, DestructorBranches.subst_liftN_rename_weakenN,
        eSs, egs, hI'.mapResult_subst_append as' bs _ x c,
        hI'.mapObservation_subst_append _ bs _ x c] at hr₁
      refine ⟨_, hr₁, fun hq us v => ?_⟩
      rw [Term.observation_subst_args]
      exact Computesι.red_iff hd (Red.beta_states h hI' hi hpos
        ((hpos.resultNest _ (hd.destructors_nodup h)).trans hB)
        (hpos.resultSort (hd.destructors_nodup h)) hq hg bs
        (InstanceArgs.varyingTerms_varyingParams decl _)
        s us ⟨_, Term.instantiateTerms_terms _ _⟩)
    · rw [Term.observation_subst_args, Term.observation_subst_args]
      have eg := hgr c g rfl hB hg
      have hT₂ : ((B.substLevels hI'.levelSubst).subst (Subst.liftN _ (hpos.obsSubstOf T.name qs₀
          ls' ps₀ a (.corec Grade.one T.name qs₀ ls' ps₀ a s.terms (hI'.mapStates
            (InstanceArgs.positionsIn names κ r Ss νs as') decl.names) gs')))).instantiateTerms
            us.terms = some (.inst T.name qs₁ ls₁ ps₁ as₁) := by
        rw [Term.instantiateTerms_terms, Term.instantiate_eq_subst, Term.subst_append]
        exact congrArg some hT'
      have hst := hI'.stateOf_mapStates (InstanceArgs.positionsIn names κ r Ss νs as') decl.names
        (TypeDeclaration.codata_name_mem_names hTm)
      let S₁ : Telescope 0 (Scope.extend [] decl.varyingParams.length) [⟨Grade.one, Grade.one⟩] :=
        .cons .zero ⟨Grade.one, Grade.one⟩ (hI'.typeAt T.name (InstanceArgs.positionsIn names κ r Ss
          νs as')) .nil
      have hn : S₁.instantiateTerms (as₁.varyingTerms decl.varyingParams.length .nil) =
          some (S₁.subst₀ (as₁.varying decl.varying).toSubst₀) := by
        rw [InstanceArgs.varyingTerms_varyingParams]
        exact Telescope.instantiateTerms_terms _ _
      -- The branch gives the observation of the state as a new state.
      obtain ⟨S₂, C, ev⟩ : ∃ (S₂ : Telescope 0 [] [⟨Grade.one, Grade.one⟩]) (C : Term 0 []),
          (g.subst (Subst.liftN ps'.length (Subst.append bs.toSubst s.toSubst))).subst
            us.toSubst = Term.position hI'.sort Grade.one
              (ψ.constant.getD .unrestrictedUnrestricted) S₂ [hI'.sort]
              (.cons ((x.observation T.name qs₀ ls' ps₀ (((InstanceArgs.positionsIn names
                κ r Ss νs as').uniform decl.varying).withVarying bs) d ps').subst us.toSubst)
                .nil) C := by
        rw [eg]
        unfold TypeDeclaration.AsMany.mapPosition
        rw [Term.position_subst, Term.position_subst]
        simp only [Args.subst]
        rw [hI'.mapObservation_subst_append _ bs _ x c]
        exact ⟨_, _, rfl⟩
      have hrd := RedStar.beta_recursive (ι := ι) hd hpre h hI' hi hpos hB hst
        (hpos.resultSort (hd.destructors_nodup h)) hq hg bs
        (InstanceArgs.varyingTerms_varyingParams decl _) s us hT₂ hn hsort
        (by rw [ev]; exact RedStar.refl _) (.cons _ .nil) (Term.Packs.single _ _ _ _)
        (D' := T.name) (qs' := qs₀) (ls' := ls') (ps'' := ps₀) (as' := a)
      simpa only [s, Args.terms, Term.observation_subst_args] using hrd

/-- The resumption `w` of a term `t` at an instance of a codata type that has a map, at a
destructor of the type whose result holds no type of the block: the branch of the map, at the
arguments that vary of the instance and at the state `t`, is a resumption `g` of the observation of
`t` by the destructor, and the observation of `w` computes as `g` when the result is a type of a
quality of the types. -/
theorem Term.Resumed.codata_branch (hd : sig.Distinct) {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) {qs₀ : List Quality} {ps₀ : List Grade}
    (hqp : Instance.AsMany decl.sorts decl.grades qs₀ ps₀) {ls' : List (Level 0)}
    {as' : InstanceArgs 0 [] decl.scope} {νs : List (Nest Name)} {Ss : States 0 []}
    {gs : DestructorBranches 0 []} {t w : Term 0 []}
    (hr : Term.Resumed (sig.interpret ι) names r qs ls ps κ χ Ss gs (.inst νs)
      (.inst D qs₀ ls' ps₀ as') t w)
    {d : Name} {p q ς : Grade} {ps' : List Parameter} {Ξ : Scope}
    {Θ : Telescope decl.levels Ξ ps'} {B : Term decl.levels (Ξ.extend ps'.length)}
    {ψ : ResultOwnership Grade ps'.length} (hpos : (T.body hqp.inst).Pos d p q ς Ξ Θ B ψ)
    (hB : B.blockNest decl.names = .plain) :
    ∃ (hI' : decl.AsMany qs₀ ls' ps₀) (g : Term 0 (Scope.extend [] ps'.length)),
      as'.InstancesAt νs ∧
      (∀ (e : Scope.Entry) (x : Var decl.scope e), Nesting.ofArgs νs x ≠ .plain →
        Destructors.Positive (fun _ _ => True) x (T.body hqp.inst)) ∧
      Term.Resumed (sig.interpret ι) names r qs ls ps κ Grade.one
        (Ss.rename (Ren.weakenN ps'.length)) (gs.rename (Ren.weakenN ps'.length))
        (B.nest (fun _ => none) (Nesting.liftN ps'.length (hpos.nesting (Nesting.ofArgs νs))))
        ((B.substLevels hI'.levelSubst).subst
          (Subst.liftN _ (hpos.obsSubstOf D qs₀ ls' ps₀ as' t)))
        (t.observation D qs₀ ls' ps₀ (InstanceArgs.positionsIn names κ r Ss νs as') d ps') g ∧
      (hpos.sort.quality = .type → ∀ (us : Args 0 [] ps') v,
        Computesι sig ι ((w.observation D qs₀ ls' ps₀ as' d ps').subst us.toSubst) v ↔
          Computesι sig ι (g.subst us.toSubst) v) := by
  obtain ⟨hI', Ss', gs', rfl, hin, -, hpo, -, hred⟩ := hr.codata_red hd h hqp
  obtain ⟨g, hg, hw⟩ := ((hred hpos).2 as' t).1 hB
  have hu : ∀ (e : Scope.Entry) (x : Var decl.scope e), Nesting.ofArgs νs x ≠ .plain →
      x.level < decl.uniformScope.length := fun e x hx => (hpo e x hx).1
  have ev : as'.varying decl.varying =
      (InstanceArgs.positionsIn names κ r Ss νs as').varying decl.varying :=
    (InstanceArgs.varying_positionsIn _ _ _ _ _ _ _ hu).symm
  rw [InstanceArgs.withVarying_split, ev, InstanceArgs.withVarying_split] at hg
  exact ⟨hI', g, hin, fun e x hx => (hpo e x hx).2, hg, hw⟩

/-- The observation of a map by a destructor whose result has no position computes as that of the
term that it maps. -/
theorem CodataType.IsMap.plain_iff {names : List Name} {r : Grade} {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} {κ : Universe 0} {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs₀ : List Quality}
    {ls' : List (Level 0)} {ps₀ : List Grade} {hI' : decl.AsMany qs₀ ls' ps₀}
    {νs : List (Nest Name)} {as' : InstanceArgs 0 [] decl.scope} {Ss : States 0 []}
    {gs : DestructorBranches 0 []} {Ss' : States 0 []} {gs' : DestructorBranches 0 []}
    (hm : CodataType.IsMap sig ι names r qs ls ps κ D T hI' νs as' Ss gs Ss' gs')
    (hdir : (T.body hI'.inst).Direct decl.names D)
    {d : Name} {p q ς : Grade} {ps' : List Parameter} {Ξ : Scope}
    {Θ : Telescope decl.levels Ξ ps'} {B : Term decl.levels (Ξ.extend ps'.length)}
    {ψ : ResultOwnership Grade ps'.length} (hpos : (T.body hI'.inst).Pos d p q ς Ξ Θ B ψ)
    (hB : B.nest (fun _ => none) (Nesting.liftN ps'.length (hpos.nesting (Nesting.ofArgs νs))) =
      .plain) (hq : hpos.sort.quality = .type) (a : InstanceArgs 0 [] decl.scope) (x : Term 0 [])
    (us : Args 0 [] ps') (v : Term 0 []) :
    Computesι sig ι (((Term.corec Grade.one D qs₀ ls' ps₀ a (.cons x .nil) Ss'
        gs').observation D qs₀ ls' ps₀ a d ps').subst us.toSubst) v ↔
      Computesι sig ι ((x.observation D qs₀ ls' ps₀ (((InstanceArgs.positionsIn names κ r Ss νs
        as').uniform decl.varying).withVarying (a.varying decl.varying)) d ps').subst
          us.toSubst) v := by
  have hBp : B.blockNest decl.names = .plain := (hdir.pos hpos).resolve_right fun h =>
    nomatch ((hm hpos).1 h).symm.trans hB
  obtain ⟨g, hg, hw⟩ := ((hm hpos).2 a x).1 hBp
  rw [hB] at hg
  cases hg
  exact hw hq us v

/-! ## Maps of Two Equal Terms

The states of the maps of two equal terms at two instances whose positions are related stay equal,
at instances whose positions are related, under each recursive destructor: this is the invariant of
the coinduction that relates the two maps. -/

/-- The observations of equal terms of a codata type by a destructor compute alike at any two
instances that they carry, when the sorts of the type and of the result are of the quality
`type`. -/
theorem ValidEqTerm₀.observation_iff (hd : sig.Distinct) {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hI : decl.AsMany qs ls ps) {a : InstanceArgs 0 [] decl.scope} {t₁ t₂ : Term 0 []}
    (ht : ValidEqTerm₀ sig ι t₁ t₂ (.inst D qs ls ps a)) {Δ : Scope} (l l' : List (Level 0))
    (c c' : InstanceArgs 0 [] Δ) {d : Name} {p q ς : Grade} {ps' : List Parameter} {Ξ : Scope}
    {Θ : Telescope decl.levels Ξ ps'} {B : Term decl.levels (Ξ.extend ps'.length)}
    {ψ : ResultOwnership Grade ps'.length} (hpos : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ)
    (hq : (decl.sort hI.inst).quality = .type) (hq' : hpos.sort.quality = .type)
    (us : Args 0 [] ps') (w : Term 0 []) :
    Computesι sig ι ((t₁.observation D qs l ps c d ps').subst us.toSubst) w ↔
      Computesι sig ι ((t₁.observation D qs l' ps c' d ps').subst us.toSubst) w := by
  obtain ⟨_, _, o₁, _, -, -, hobs, -⟩ := ValidEqTerm₀.relatedObs_direct hd h hI ht
  have hne : (decl.sort hI.inst).quality ≠ .prop := by
    rw [hq]
    exact nofun
  have hq₀ : (hpos.substLevels hI.levelSubst).sort.quality = .type :=
    (congrArg Universe.quality (hpos.sort_substLevels _)).trans hq'
  exact (((hobs l c).1.resolve_left hne) (hpos.substLevels _) hq₀ us.toSubst w).trans
    (((hobs l' c').1.resolve_left hne) (hpos.substLevels _) hq₀ us.toSubst w).symm

/-- An instance with the uniform arguments of `s` is one with those of arguments equal to `s` up to
the values of their levels. -/
theorem Term.LevelEquiv.inst_uniform {n : Nat} {D : Name} {Δ : Scope} {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} {s s' : InstanceArgs 0 [] (Δ.extend n)}
    {bs : Args 0 [] (List.replicate n ⟨.zero, .zero⟩)} {B : Term 0 []}
    (h : Term.LevelEquiv B (.inst D qs ls ps ((s.uniform n).withVarying bs)))
    (hs : InstanceArgs.LevelEquiv s s') :
    Term.LevelEquiv B (.inst D qs ls ps ((s'.uniform n).withVarying bs)) :=
  h.trans (.inst _ _ _ (Level.ListEquiv.refl _)
    (InstanceArgs.LevelEquiv.withVarying (hs.split n).1 (Args.LevelEquiv.refl _)))

variable (sig ι names κ r) in
/-- The terms `x₁` and `x₂` are equal states of two maps of the codata type `D` at the arguments
`a₁` and `a₂`, whose parameters that do not vary are those of `s₁` and `s₂`: the instance `b`, equal
to that of `a₁` up to the values of its levels, is related by `P` to that of `a₂`, and the terms are
equal at the types of the positions `νs` of its arguments, which hold the states `Ss`. -/
def TypeDeclaration.MappedStates (decl : TypeDeclaration) (D : Name) (qs₀ : List Quality)
    (ps₀ : List Grade) (P : Name → Term 0 [] → Term 0 [] → Prop) (νs : List (Nest Name))
    (Ss : States 0 []) (ls₁ : List (Level 0)) (s₁ s₂ : InstanceArgs 0 [] decl.scope)
    (b x₁ x₂ : Term 0 []) (a₁ a₂ : InstanceArgs 0 [] decl.scope) : Prop :=
  ∃ (lb lb₂ : List (Level 0)) (b₁ b₂ : InstanceArgs 0 [] decl.scope),
    Term.LevelEquiv b (.inst D qs₀ lb ps₀ b₁) ∧ Level.ListEquiv lb ls₁ ∧
    P D (.inst D qs₀ lb ps₀ b₁) (.inst D qs₀ lb₂ ps₀ b₂) ∧
    InstanceArgs.LevelEquiv b₁ a₁ ∧ InstanceArgs.LevelEquiv b₂ a₂ ∧
    InstanceArgs.LevelEquiv b₁ ((s₁.uniform decl.varying).withVarying (a₁.varying decl.varying)) ∧
    InstanceArgs.LevelEquiv b₂ ((s₂.uniform decl.varying).withVarying (a₂.varying decl.varying)) ∧
    ValidEqTerm₀ sig ι x₁ x₂
      (.inst D qs₀ lb ps₀ (InstanceArgs.positionsIn names κ r Ss νs b₁))

/-- The type of the positions of the result of a destructor, at closed arguments whose positions
`νs` hold instances, is the result at the arguments with the types of these positions. -/
theorem Destructors.Pos.result_positionsIn {k' : Nat} {Δ : Scope} {ns : List Name}
    {ds : Destructors k' Δ ns} {d : Name} {p q ς : Grade} {ps' : List Parameter} {Ξ : Scope}
    {Θ : Telescope k' Ξ ps'} {B : Term k' (Ξ.extend ps'.length)}
    {ψ : ResultOwnership Grade ps'.length} (hpos : ds.Pos d p q ς Ξ Θ B ψ)
    {marks : Name → Nat → Prop} {νs : List (Nest Name)}
    (hpo : ∀ (e : Scope.Entry) (x : Var Δ e), Nesting.ofArgs νs x ≠ .plain →
      Destructors.Positive marks x ds)
    (L : Fin k' → Level 0) (f : Observations) (Ss : States 0 []) {as : InstanceArgs 0 [] Δ}
    (hin : as.InstancesAt νs) (ts : Args 0 [] ps') :
    ((B.substLevels L).subst (Subst.append (hpos.obsSubst f as.toSubst) ts.toSubst)).positionsIn
        names κ r Grade.one Ss
        (B.nest (fun _ => none) (Nesting.liftN ps'.length (hpos.nesting (Nesting.ofArgs νs)))) =
      (B.substLevels L).subst (Subst.append (hpos.obsSubst f
        (InstanceArgs.positionsIn names κ r Ss νs as).toSubst) ts.toSubst) := by
  have hnin : ((B.substLevels L).subst (Subst.liftN ps'.length
        (hpos.obsSubst f as.toSubst))).InstancesAt
      (B.nest (fun _ => none)
        (Nesting.liftN ps'.length (hpos.nesting (Nesting.ofArgs νs)))) := by
    rw [← Term.nest_substLevels _ L]
    exact Term.instancesAt_nest_subst _ _ (Subst.liftN_instancesAt _ _
      (hpos.instancesAt_obsSubst (InstanceArgs.instancesAt_toSubst νs _ hin))) _
  rw [← Term.subst_append, ← Term.subst_append, hpos.subst_positionsIn hpo _ _ Ss hin,
    Term.positionsIn_subst names κ r Grade.one _ _ hnin, States.subst_rename_weakenN_closed]

/-- The observations by each destructor of two equal terms at the types of the positions of an
instance of a codata type are equal at the types of the positions of the result, at observations
`f₁` that compute as those of the first term at the destructors whose result has no position. -/
theorem ValidEqTerm₀.obs_mapped (hd : sig.Distinct) {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) {qs₀ : List Quality} {lb : List (Level 0)} {ps₀ : List Grade}
    (hI : decl.AsMany qs₀ lb ps₀) {νs : List (Nest Name)} {Ss : States 0 []}
    (hdir : (T.body hI.inst).Direct decl.names D)
    (hpo : ∀ (e : Scope.Entry) (x : Var decl.scope e), Nesting.ofArgs νs x ≠ .plain →
      Destructors.Positive (fun _ _ => True) x (T.body hI.inst))
    (hind : (T.body hI.inst).Independent (Nesting.ofArgs νs))
    {b₁ : InstanceArgs 0 [] decl.scope} (hin : b₁.InstancesAt νs) {x₁ x₂ : Term 0 []}
    (hx : ValidEqTerm₀ sig ι x₁ x₂
      (.inst D qs₀ lb ps₀ (InstanceArgs.positionsIn names κ r Ss νs b₁)))
    {Δ : Scope} {l₁ l₂ : List (Level 0)} {c₁ c₂ : InstanceArgs 0 [] Δ} {f₁ : Observations}
    (hf₁ : ∀ {d : Name} {p q ς : Grade} {ps' : List Parameter} {Ξ : Scope}
      {Θ : Telescope decl.levels Ξ ps'} {B : Term decl.levels (Ξ.extend ps'.length)}
      {ψ : ResultOwnership Grade ps'.length} (hpos : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ),
      B.nest (fun _ => none) (Nesting.liftN ps'.length (hpos.nesting (Nesting.ofArgs νs))) =
        .plain → (decl.sort hI.inst).quality = .type → hpos.sort.quality = .type →
      ∀ (us : Args 0 [] ps') w, Computesι sig ι ((f₁ d ps').subst us.toSubst) w ↔
        Computesι sig ι ((x₁.observation D qs₀ l₁ ps₀ c₁ d ps').subst us.toSubst) w)
    {d : Name} {p q ς : Grade} {ps' : List Parameter} {Ξ : Scope}
    {Θ : Telescope decl.levels Ξ ps'} {B : Term decl.levels (Ξ.extend ps'.length)}
    {ψ : ResultOwnership Grade ps'.length} (hpos : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ)
    (hκ : B.blockNest decl.names = .direct D →
      (decl.sort hI.inst).quality = .prop ∨ hpos.sort.quality = .type)
    {ts us : Args 0 [] ps'}
    (hts : EqSubst sig ι (Context.empty.append ((Θ.substLevels hI.levelSubst).subst
      (hpos.obsSubst f₁ b₁.toSubst))) ts.toSubst us.toSubst) :
    ValidEqTerm₀ sig ι ((x₁.observation D qs₀ l₁ ps₀ c₁ d ps').subst ts.toSubst)
        ((x₂.observation D qs₀ l₂ ps₀ c₂ d ps').subst us.toSubst)
        (((B.substLevels hI.levelSubst).subst
          (Subst.append (hpos.obsSubst f₁ b₁.toSubst) ts.toSubst)).positionsIn names κ r
          Grade.one Ss (B.nest (fun _ => none)
            (Nesting.liftN ps'.length (hpos.nesting (Nesting.ofArgs νs))))) ∧
      (B.blockNest decl.names = .plain →
        (decl.sort hI.inst).quality = .prop ∨ hpos.sort.quality = .prop →
          ComputesToProp sig ι (((B.substLevels hI.levelSubst).subst
            (Subst.append (hpos.obsSubst f₁ b₁.toSubst) ts.toSubst)).positionsIn names κ r Grade.one
            Ss (B.nest (fun _ => none)
              (Nesting.liftN ps'.length (hpos.nesting (Nesting.ofArgs νs)))))) := by
  rw [hpos.result_positionsIn hpo _ _ Ss hin]
  exact ValidEqTerm₀.obs_of_agree hd h hI hdir hind hx hf₁ hpos hκ
    (by rw [hpos.telescope_positionsIn hpo _ _ Ss hin]; exact hts)

/-- The results of a recursive destructor `d` are related by `P` at two families of observations
that are equal at the destructors before `d` whose result has no position, when the destructors
hold related instances at their positions. -/
theorem NestDesPos.pos_recursive {E : IndexRel (Term 0 [])} {use : NestUse}
    {P : Name → Term 0 [] → Term 0 [] → Prop} {names : List Name} {D : Name} {f₁ f₂ : Observations}
    {d : Name} {p q ς : Grade} {ps : List Parameter} :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors 0 Γ ns} → {ν₁ ν₂ : Nesting Name Γ} →
      {θ₁ θ₂ : Subst 0 [] Γ} → NestDesPos sig ι E use P (Nest.marks names id) (Nest.marks names id)
        @ν₁ @ν₂ ds @θ₁ @θ₂ →
      (∀ {d : Name} {p q ς : Grade} {ps : List Parameter} {Ξ : Scope} {Θ : Telescope 0 Ξ ps}
        {B : Term 0 (Ξ.extend ps.length)} {ψ : ResultOwnership Grade ps.length}
        (hpos : ds.Pos d p q ς Ξ Θ B ψ),
        B.nest (Nest.marks names id) (Nesting.liftN ps.length (hpos.nesting @ν₁)) = .plain →
        ∀ ts us : Args 0 [] ps,
        EqSubst sig ι (Context.empty.append (Θ.subst (hpos.obsSubst f₁ θ₁)))
          ts.toSubst us.toSubst →
        ValidEqTerm₀ sig ι ((f₁ d ps).subst ts.toSubst) ((f₂ d ps).subst us.toSubst)
          (B.subst (Subst.append (hpos.obsSubst f₁ θ₁) ts.toSubst))) →
      {Ξ : Scope} → {Θ : Telescope 0 Ξ ps} → {B : Term 0 (Ξ.extend ps.length)} →
      {ψ : ResultOwnership Grade ps.length} → (hpos : ds.Pos d p q ς Ξ Θ B ψ) →
      B.blockNest names = .direct D → ∀ ts us : Args 0 [] ps,
      EqSubst sig ι (Context.empty.append (Θ.subst (hpos.obsSubst f₁ θ₁)))
        ts.toSubst us.toSubst →
      P D (B.subst (Subst.append (hpos.obsSubst f₁ θ₁) ts.toSubst))
        (B.subst (Subst.append (hpos.obsSubst f₂ θ₂) us.toSubst))
  | _, _, _, ν₁, _, _, _, hP, _, _, _, _, _, .here, hB, ts, us, hts => by
    have hm := (Term.nest_marks_of_blockNest_direct names id (Nesting.liftN ps.length @ν₁) hB)
    cases hP with
    | cons hν₁ => exact nomatch hm.1.symm.trans hν₁
    | nested hn => exact (hm.2 _ (hn.symm.trans hm.1)).elim
    | recursive hy₁ _ hP =>
      have e := hm.1
      simp only [Term.nest, hy₁, Nest.direct.injEq, id] at e
      subst e
      exact hP _ _ hts
  | _, _, .cons (d := d₀) (ps := ps₀) .., _, ν₂, _, _, hP, hf, _, _, _, _, .there hpos, hB, ts, us,
      hts => by
    refine NestDesPos.pos_recursive (E := E) (use := use) (f₁ := f₁) (f₂ := f₂)
      (ν₂ := Nesting.lift @ν₂) ?_ (fun h => hf (.there h)) hpos hB ts us hts
    cases hP with
    | cons hν₁ _ hG =>
      refine hG _ _ fun τ₁ τ₂ hτ => ?_
      obtain ⟨ts, rfl⟩ := Subst.exists_args ps₀ @τ₁
      obtain ⟨us, rfl⟩ := Subst.exists_args ps₀ @τ₂
      exact hf .here hν₁ ts us hτ
    | nested _ _ hG => exact hG _ _
    | recursive _ _ _ hG => exact hG _ _

/-- The observations of two equal states of two maps by a recursive destructor are equal states of
the maps at the arguments of its result, at any observations that compute as those of the states at
the destructors whose result has no position. -/
theorem TypeDeclaration.MappedStates.next (hd : sig.Distinct) {E : IndexRel (Term 0 [])}
    {use : NestUse} {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) {qs₀ : List Quality} {lb ls₁ ls₂ : List (Level 0)}
    {ps₀ : List Grade} (hI : decl.AsMany qs₀ lb ps₀) (hI₁ : decl.AsMany qs₀ ls₁ ps₀)
    (hI₂ : decl.AsMany qs₀ ls₂ ps₀) (hls₁ : Level.ListEquiv lb ls₁)
    (hls₂ : Level.ListEquiv lb ls₂) {νs : List (Nest Name)} {Ss : States 0 []}
    (hdir : (T.body hI.inst).Direct decl.names D)
    (hpo : ∀ (e : Scope.Entry) (x : Var decl.scope e), Nesting.ofArgs νs x ≠ .plain →
      Destructors.Positive (fun _ _ => True) x (T.body hI.inst))
    (hind : (T.body hI.inst).Independent (Nesting.ofArgs νs))
    {P : Name → Term 0 [] → Term 0 [] → Prop} {s₁ s₂ b₁ b₂ a₁ a₂ : InstanceArgs 0 [] decl.scope}
    (hu : ∀ B₁ B₂, P D B₁ B₂ → ∃ (l₁ l₂ : List (Level 0)) (bs₁ bs₂ : Args 0 [] decl.varyingParams),
      Level.ListEquiv l₁ ls₁ ∧
      Term.LevelEquiv B₁ (.inst D qs₀ l₁ ps₀ ((s₁.uniform decl.varying).withVarying bs₁)) ∧
      Term.LevelEquiv B₂ (.inst D qs₀ l₂ ps₀ ((s₂.uniform decl.varying).withVarying bs₂)))
    (hP : NestDesPos sig ι E use P (Nest.marks decl.names id) (Nest.marks decl.names id)
      (Nesting.ofArgs νs) (Nesting.ofArgs νs) ((T.body hI.inst).substLevels hI.levelSubst)
      b₁.toSubst b₂.toSubst)
    (hb₁ : InstanceArgs.LevelEquiv b₁ a₁) (hb₂ : InstanceArgs.LevelEquiv b₂ a₂)
    (hin : b₁.InstancesAt νs) {x₁ x₂ : Term 0 []}
    (hx : ValidEqTerm₀ sig ι x₁ x₂
      (.inst D qs₀ lb ps₀ (InstanceArgs.positionsIn names κ r Ss νs b₁)))
    {Δ : Scope} {l₁ l₂ : List (Level 0)} {c₁ c₂ : InstanceArgs 0 [] Δ} {f₁ f₂ : Observations}
    (hf : ∀ {d : Name} {p q ς : Grade} {ps' : List Parameter} {Ξ : Scope}
      {Θ : Telescope decl.levels Ξ ps'} {B : Term decl.levels (Ξ.extend ps'.length)}
      {ψ : ResultOwnership Grade ps'.length} (hpos : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ),
      B.nest (fun _ => none) (Nesting.liftN ps'.length (hpos.nesting (Nesting.ofArgs νs))) =
        .plain → (decl.sort hI.inst).quality = .type → hpos.sort.quality = .type →
      ∀ (us : Args 0 [] ps') w, (Computesι sig ι ((f₁ d ps').subst us.toSubst) w ↔
          Computesι sig ι ((x₁.observation D qs₀ l₁ ps₀ c₁ d ps').subst us.toSubst) w) ∧
        (Computesι sig ι ((f₂ d ps').subst us.toSubst) w ↔
          Computesι sig ι ((x₂.observation D qs₀ l₂ ps₀ c₂ d ps').subst us.toSubst) w))
    {d : Name} {p q ς : Grade} {ps' : List Parameter} {Ξ : Scope}
    {Θ : Telescope decl.levels Ξ ps'} {B : Term decl.levels (Ξ.extend ps'.length)}
    {ψ : ResultOwnership Grade ps'.length} (hpos : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ)
    (hB : B.blockNest decl.names = .direct D)
    (hnest : B.nest (fun _ => none) (Nesting.liftN ps'.length (hpos.nesting (Nesting.ofArgs νs))) =
      .inst νs)
    {ts us : Args 0 [] ps'}
    (hts : EqSubst sig ι (Context.empty.append ((Θ.substLevels hI.levelSubst).subst
      (hpos.obsSubst f₁ b₁.toSubst))) ts.toSubst us.toSubst)
    (hsort : ∃ k, ((B.substLevels hI.levelSubst).subst (Subst.append (hpos.obsSubst f₁ b₁.toSubst)
      ts.toSubst)).IsTypeOfSort sig hpos.sort.quality k) :
    hpos.sort.quality = (decl.sort hI.inst).quality ∧
    ∃ (l₁' l₂' : List (Level 0)) (a₁' a₂' : InstanceArgs 0 [] decl.scope),
      (B.substLevels hI₁.levelSubst).subst (Subst.append (hpos.obsSubst f₁ a₁.toSubst) ts.toSubst) =
        .inst D qs₀ l₁' ps₀ a₁' ∧
      (B.substLevels hI₂.levelSubst).subst (Subst.append (hpos.obsSubst f₂ a₂.toSubst) us.toSubst) =
        .inst D qs₀ l₂' ps₀ a₂' ∧
      ∀ A, Term.LevelEquiv ((B.substLevels hI.levelSubst).subst
        (Subst.append (hpos.obsSubst f₁ b₁.toSubst) ts.toSubst)) A →
        decl.MappedStates sig ι names r κ D qs₀ ps₀ P νs Ss ls₁ s₁ s₂ A
          ((x₁.observation D qs₀ l₁ ps₀ c₁ d ps').subst ts.toSubst)
          ((x₂.observation D qs₀ l₂ ps₀ c₂ d ps').subst us.toSubst) a₁' a₂' := by
  -- The results of the destructor at the two families of observations are related.
  have hP' := hP.pos_recursive (D := D) (f₁ := f₁) (f₂ := f₂) (by
    intro d p q ς ps' Ξ Θ B ψ hp
    refine Destructors.Pos.substLevels_rec hI.levelSubst (T.body hI.inst) ?_ Ξ Θ B ψ hp
    intro Ξ Θ B ψ hp hm ts us hts
    rw [Destructors.Pos.nesting_substLevels, Term.nest_substLevels] at hm
    rw [Destructors.Pos.obsSubst_posSubstLevels_eq] at hts ⊢
    have hBp : B.blockNest decl.names = .plain := (hdir.pos hp).resolve_right fun hB =>
      nomatch (Term.nest_marks_of_blockNest_direct decl.names id _ hB).1.symm.trans hm
    have hnp := (Term.nest_marks_of_blockNest decl.names id (fun _ _ => rfl) _ B hBp).symm.trans hm
    obtain ⟨hv, hpr⟩ := ValidEqTerm₀.obs_mapped hd h hI hdir hpo hind hin hx (l₂ := l₂) (c₂ := c₂)
      (fun hp hn hq hq' us w => (hf hp hn hq hq' us w).1) hp (fun h => nomatch hBp.symm.trans h) hts
    rw [hnp, Term.positionsIn] at hv hpr
    have hc : ∀ {f : Observations} {x : Term 0 []} {l : List (Level 0)}
        {c : InstanceArgs 0 [] Δ}, ((decl.sort hI.inst).quality = .type → hp.sort.quality = .type →
        ∀ (us : Args 0 [] ps') w, Computesι sig ι ((f d ps').subst us.toSubst) w ↔
          Computesι sig ι ((x.observation D qs₀ l ps₀ c d ps').subst us.toSubst) w) →
        ∀ us : Args 0 [] ps', ComputesToProp sig ι ((B.substLevels hI.levelSubst).subst
          (Subst.append (hp.obsSubst f₁ b₁.toSubst) ts.toSubst)) ∨ ∀ w,
            Computesι sig ι ((x.observation D qs₀ l ps₀ c d ps').subst us.toSubst) w ↔
              Computesι sig ι ((f d ps').subst us.toSubst) w := fun hf us => by
      cases hq : (decl.sort hI.inst).quality with
      | prop => exact .inl (hpr hBp (.inl hq))
      | type => cases hq' : hp.sort.quality with
        | prop => exact .inl (hpr hBp (.inr hq'))
        | type => exact .inr fun w => (hf hq hq' us w).symm
    exact ((hv.congr_computes hd (hc (fun hq hq' us w => (hf hp hnp hq hq' us w).1) ts)).symm
      |>.congr_computes hd (hc (fun hq hq' us w => (hf hp hnp hq hq' us w).2) us)).symm)
    (hpos.substLevels hI.levelSubst) ((Term.blockNest_substLevels _ _ _).trans hB) ts us
    (by rw [Destructors.Pos.obsSubst_posSubstLevels_eq]; exact hts)
  rw [Destructors.Pos.obsSubst_posSubstLevels_eq, Destructors.Pos.obsSubst_posSubstLevels_eq] at hP'
  obtain ⟨m₁, m₂, bs₁, bs₂, hm₁, hB₁, hB₂⟩ := hu _ _ hP'
  obtain ⟨l₁', b₁', e₁, hl₁', hb₁'⟩ := hB₁.inst_inv_right
  obtain ⟨l₂', b₂', e₂, hl₂', hb₂'⟩ := hB₂.inst_inv_right
  have hlev : ∀ {ls' : List (Level 0)} (hI' : decl.AsMany qs₀ ls' ps₀), Level.ListEquiv lb ls' →
      ∀ {b a : InstanceArgs 0 [] decl.scope}, InstanceArgs.LevelEquiv b a → ∀ (f : Observations)
      (ts : Args 0 [] ps'), Term.LevelEquiv
        ((B.substLevels hI'.levelSubst).subst
          (Subst.append (hpos.obsSubst f a.toSubst) ts.toSubst))
        ((B.substLevels hI.levelSubst).subst
          (Subst.append (hpos.obsSubst f b.toSubst) ts.toSubst)) :=
    fun hI' hls' _ _ hb f ts => Term.LevelEquiv.subst (Subst.LevelEquiv.append
      (Destructors.Pos.obsSubst_levelEquiv (fun _ _ => Term.LevelEquiv.refl _) hpos
        hb.symm.toSubst) (Subst.LevelEquiv.refl _))
      (Term.substLevels_levelEquiv (fun i => Level.equivalence.symm
        (hls'.getFin hI.levels hI'.levels i)) B)
  have hq : hpos.sort.quality = (decl.sort hI.inst).quality := by
    obtain ⟨k, hk⟩ := hsort
    rw [e₁] at hk
    have hD : D ∈ decl.names := by
      obtain ⟨-, hT, rfl⟩ := h
      exact TypeDeclaration.codata_name_mem_names hT
    exact (hk.unique hd (.inst h.1 hD (hI₁.levelEquiv (hl₁'.trans hm₁).symm) rfl)).1
  have hA₁ := hlev hI₁ hls₁ hb₁ f₁ ts
  have hA₂ := hlev hI₂ hls₂ hb₂ f₂ us
  rw [e₁] at hA₁ hP' ⊢
  rw [e₂] at hA₂ hP'
  obtain ⟨l₁'', a₁', e₁', hl₁'', ha₁'⟩ := hA₁.inst_inv_right
  obtain ⟨l₂'', a₂', e₂', hl₂'', ha₂'⟩ := hA₂.inst_inv_right
  refine ⟨hq, l₁'', l₂'', a₁', a₂', e₁', e₂', fun A hA => ⟨l₁', l₂', b₁', b₂', hA.symm,
    hl₁'.trans hm₁, hP', ha₁'.symm, ha₂'.symm, ?_, ?_, ?_⟩⟩
  · have hv := (ha₁'.trans hb₁').split decl.varying
    refine hb₁'.trans (InstanceArgs.LevelEquiv.withVarying (InstanceArgs.LevelEquiv.refl _) ?_)
    have := hv.2.symm
    rwa [show (((s₁.uniform decl.varying).withVarying bs₁).split decl.varying).2 = bs₁ from
      InstanceArgs.varying_withVarying _ _] at this
  · have hv := (ha₂'.trans hb₂').split decl.varying
    refine hb₂'.trans (InstanceArgs.LevelEquiv.withVarying (InstanceArgs.LevelEquiv.refl _) ?_)
    have := hv.2.symm
    rwa [show (((s₂.uniform decl.varying).withVarying bs₂).split decl.varying).2 = bs₂ from
      InstanceArgs.varying_withVarying _ _] at this
  · have hv := (ValidEqTerm₀.obs_mapped hd h hI hdir hpo hind hin hx (l₂ := l₂) (c₂ := c₂)
      (fun hp hn hq hq' us w => (hf hp hn hq hq' us w).1) hpos
      (fun _ => by rw [hq]; cases (decl.sort hI.inst).quality <;> simp) hts).1
    rw [hnest, e₁, Term.positionsIn] at hv
    exact hv

/-- Observations that are those of `o` at the destructors that are not recursive, and, at each
recursive one, the corecursor of the states `Ss` and the branches `gs` from the observation by `x`,
at the arguments of its result at the observations `f`. -/
theorem Destructors.exists_mapObservations {decl : TypeDeclaration} {D : Name}
    {ns : List Name} {ds : Destructors decl.levels decl.scope ns} (hn : ns.Nodup)
    (hdir : ds.Direct decl.names D) (L : Fin decl.levels → Level 0)
    (a : InstanceArgs 0 [] decl.scope) (f o x : Observations) (qs₀ : List Quality)
    (ls₀ : List (Level 0)) (ps₀ : List Grade) (Ss : States 0 []) (gs : DestructorBranches 0 []) :
    ∃ õ : Observations, ∀ {d : Name} {p q ς : Grade} {ps' : List Parameter} {Ξ : Scope}
      {Θ : Telescope decl.levels Ξ ps'} {B : Term decl.levels (Ξ.extend ps'.length)}
      {ψ : ResultOwnership Grade ps'.length} (hpos : ds.Pos d p q ς Ξ Θ B ψ),
      (B.blockNest decl.names = .plain → õ d ps' = o d ps') ∧
      (B.blockNest decl.names = .direct D → ∀ (ts : Args 0 [] ps') {qs₁ : List Quality}
        {ls₁ : List (Level 0)} {ps₁ : List Grade} {a' : InstanceArgs 0 [] decl.scope},
        (B.substLevels L).subst (Subst.append (hpos.obsSubst f a.toSubst) ts.toSubst) =
          .inst D qs₁ ls₁ ps₁ a' →
        (õ d ps').subst ts.toSubst =
          .corec Grade.one D qs₀ ls₀ ps₀ a' (.cons ((x d ps').subst ts.toSubst) .nil) Ss gs) := by
  refine ds.exists_observations hn (P := fun {d _ _ _ ps' _ _ B _} hpos t =>
      (B.blockNest decl.names = .plain → t = o d ps') ∧
      (B.blockNest decl.names = .direct D → ∀ (ts : Args 0 [] ps') {qs₁ : List Quality}
        {ls₁ : List (Level 0)} {ps₁ : List Grade} {a' : InstanceArgs 0 [] decl.scope},
        (B.substLevels L).subst (Subst.append (hpos.obsSubst f a.toSubst) ts.toSubst) =
          .inst D qs₁ ls₁ ps₁ a' →
        t.subst ts.toSubst =
          .corec Grade.one D qs₀ ls₀ ps₀ a' (.cons ((x d ps').subst ts.toSubst) .nil) Ss gs))
    fun {d _ _ _ ps' _ _ B _} hpos => ?_
  rcases hdir.pos hpos with hB | hB
  · exact ⟨o d ps', fun _ => rfl, fun h => nomatch hB.symm.trans h⟩
  · obtain ⟨-, qs₂, ls₂, ps₂, Δ, as, rfl⟩ := Term.blockNest_direct_inv B hB
    refine ⟨.corec Grade.one D qs₀ ls₀ ps₀ ((as.substLevels L).subst (Subst.liftN ps'.length
      (hpos.obsSubst f a.toSubst))) (.cons (x d ps') .nil) (Ss.rename (Ren.weakenN ps'.length))
        (gs.rename (Ren.weakenN ps'.length)), fun h => (nomatch hB.symm.trans h), ?_⟩
    intro _ ts qs₁ ls₁ ps₁ a' e
    rw [← Term.subst_append, Term.substLevels, Term.subst, Term.subst] at e
    injection e with _ hΔ _ _ _ _ ha
    subst hΔ
    cases eq_of_heq ha
    rw [Term.subst, States.subst_rename_weakenN_closed,
      DestructorBranches.subst_rename_weakenN_closed]
    rfl

/-! ## Resumption of Equal Observations -/

variable {χ : Grade} {Ss₁ Ss₂ : States 0 []} {gs₁ gs₂ : DestructorBranches 0 []}

variable (sig ι names r qs ls ps κ χ Ss₁ Ss₂ gs₁ gs₂) in
/-- The resumptions `w₁` and `w₂` of the observations of two terms by a destructor whose result has
the nesting `ν`, at the types `A₁` and `A₂`, of equal observations `x₁` and `x₂` at the types of the
positions: when the result is of the quality `q` of the types, the observations `f₁` and `f₂`
compute as `x₁` and `x₂`, and the observations `o₁` and `o₂` as the resumptions. -/
def ResumedObservation (ν : Nest Name) (A₁ A₂ : Term 0 []) (q : Quality)
    (f₁ f₂ o₁ o₂ : Term 0 []) : Prop :=
  ∃ A₁' A₂' x₁ x₂ w₁ w₂ : Term 0 [], Term.LevelEquiv A₁ A₁' ∧ Term.LevelEquiv A₂ A₂' ∧
    Term.Resumed (sig.interpret ι) names r qs ls ps κ χ Ss₁ gs₁ ν A₁' x₁ w₁ ∧
    Term.Resumed (sig.interpret ι) names r qs ls ps κ χ Ss₂ gs₂ ν A₂' x₂ w₂ ∧
    ValidEqTerm₀ sig ι x₁ x₂ (A₁.positionsIn names κ r χ Ss₁ ν) ∧
    (q = .type → (∀ z, Computesι sig ι f₁ z ↔ Computesι sig ι x₁ z) ∧
      (∀ z, Computesι sig ι f₂ z ↔ Computesι sig ι x₂ z) ∧
      (∀ z, Computesι sig ι o₁ z ↔ Computesι sig ι w₁ z) ∧
      ∀ z, Computesι sig ι o₂ z ↔ Computesι sig ι w₂ z)

/-- At an instance of a codata type that has a map, the observations of the maps of two equal terms
by a destructor whose result holds no type of the block, at equal arguments, resume equal
observations of the terms, as the premise of `NestDesRel.resumed` asks. -/
theorem ResumedObservation.codata (hd : sig.Distinct)
    {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) {qs₀ : List Quality} {lb ls₁ ls₂ : List (Level 0)}
    {ps₀ : List Grade} (hI : decl.AsMany qs₀ lb ps₀) {hI₁ : decl.AsMany qs₀ ls₁ ps₀}
    {hI₂ : decl.AsMany qs₀ ls₂ ps₀} (hls₁ : Level.ListEquiv lb ls₁)
    (hls₂ : Level.ListEquiv lb ls₂) {νs : List (Nest Name)}
    (hdir : (T.body hI.inst).Direct decl.names D)
    (hpo : ∀ (e : Scope.Entry) (x : Var decl.scope e), Nesting.ofArgs νs x ≠ .plain →
      Destructors.Positive (fun _ _ => True) x (T.body hI.inst))
    (hind : (T.body hI.inst).Independent (Nesting.ofArgs νs))
    {s₁ s₂ b₁ b₂ a₁ a₂ : InstanceArgs 0 [] decl.scope} {Ss₁' Ss₂' : States 0 []}
    {gs₁' gs₂' : DestructorBranches 0 []}
    (hm₁ : CodataType.IsMap sig ι names r qs ls ps κ D T hI₁ νs s₁ Ss₁ gs₁ Ss₁' gs₁')
    (hm₂ : CodataType.IsMap sig ι names r qs ls ps κ D T hI₂ νs s₂ Ss₂ gs₂ Ss₂' gs₂')
    (hb₁ : InstanceArgs.LevelEquiv b₁
      ((s₁.uniform decl.varying).withVarying (a₁.varying decl.varying)))
    (hb₂ : InstanceArgs.LevelEquiv b₂
      ((s₂.uniform decl.varying).withVarying (a₂.varying decl.varying)))
    (hin : b₁.InstancesAt νs) {x₁ x₂ : Term 0 []}
    (hx : ValidEqTerm₀ sig ι x₁ x₂
      (.inst D qs₀ lb ps₀ (InstanceArgs.positionsIn names κ r Ss₁ νs b₁)))
    {d : Name} {p q ς : Grade} {ps' : List Parameter} {Ξ : Scope}
    {Θ : Telescope decl.levels Ξ ps'} {B : Term decl.levels (Ξ.extend ps'.length)}
    {ψ : ResultOwnership Grade ps'.length} (hpos : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ)
    (hB : B.blockNest decl.names = .plain)
    (hqd : hpos.sort.quality = .type → (decl.sort hI.inst).quality = .type)
    (ts us : Args 0 [] ps')
    (hts : EqSubst sig ι (Context.empty.append ((Θ.substLevels hI.levelSubst).subst
      (hpos.obsSubst (x₁.observation D qs₀ ls₁ ps₀
        ((s₁.uniform decl.varying).withVarying (a₁.varying decl.varying))) b₁.toSubst)))
      ts.toSubst us.toSubst) :
    ResumedObservation sig ι names r qs ls ps κ Grade.one Ss₁ Ss₂ gs₁ gs₂
      (B.nest (fun _ => none) (Nesting.liftN ps'.length (hpos.nesting (Nesting.ofArgs νs))))
      ((B.substLevels hI.levelSubst).subst (Subst.append (hpos.obsSubst
        (x₁.observation D qs₀ ls₁ ps₀
          ((s₁.uniform decl.varying).withVarying (a₁.varying decl.varying))) b₁.toSubst)
        ts.toSubst))
      ((B.substLevels hI.levelSubst).subst (Subst.append (hpos.obsSubst
        (x₂.observation D qs₀ ls₂ ps₀
          ((s₂.uniform decl.varying).withVarying (a₂.varying decl.varying))) b₂.toSubst)
        us.toSubst))
      hpos.sort.quality
      ((x₁.observation D qs₀ ls₁ ps₀
        ((s₁.uniform decl.varying).withVarying (a₁.varying decl.varying)) d ps').subst ts.toSubst)
      ((x₂.observation D qs₀ ls₂ ps₀
        ((s₂.uniform decl.varying).withVarying (a₂.varying decl.varying)) d ps').subst us.toSubst)
      (((Term.corec Grade.one D qs₀ ls₁ ps₀ a₁ (.cons x₁ .nil) Ss₁' gs₁').observation D qs₀ ls₁ ps₀
        a₁ d ps').subst ts.toSubst)
      (((Term.corec Grade.one D qs₀ ls₂ ps₀ a₂ (.cons x₂ .nil) Ss₂' gs₂').observation D qs₀ ls₂ ps₀
        a₂ d ps').subst us.toSubst) := by
  -- The resumptions of the observations of the terms, as which those of the maps compute.
  obtain ⟨g₁, hr₁, hw₁⟩ := ((hm₁ hpos).2 a₁ x₁).1 hB
  obtain ⟨g₂, hr₂, hw₂⟩ := ((hm₂ hpos).2 a₂ x₂).1 hB
  have hr₁' := hr₁.subst ts.toSubst
  have hr₂' := hr₂.subst us.toSubst
  rw [States.subst_rename_weakenN_closed, DestructorBranches.subst_rename_weakenN_closed,
    Term.subst_append] at hr₁' hr₂'
  -- The equal observations of the terms, at the arguments with the types of the positions.
  obtain ⟨hxf, hpr⟩ := ValidEqTerm₀.obs_mapped hd h hI hdir hpo hind hin hx
    (l₁ := ls₁) (l₂ := ls₂) (c₁ := ((InstanceArgs.positionsIn names κ r Ss₁ νs s₁).uniform
      decl.varying).withVarying (a₁.varying decl.varying))
    (c₂ := ((InstanceArgs.positionsIn names κ r Ss₂ νs s₂).uniform
      decl.varying).withVarying (a₂.varying decl.varying))
    (fun hp _ hq hq' us w => hx.observation_iff hd h hI _ _ _ _ hp hq hq' us w) hpos
    (fun h => nomatch hB.symm.trans h) hts
  -- The types of the positions of the result.
  have hlev : ∀ {ls' : List (Level 0)} (hI' : decl.AsMany qs₀ ls' ps₀), Level.ListEquiv lb ls' →
      ∀ {b a : InstanceArgs 0 [] decl.scope}, InstanceArgs.LevelEquiv b a → ∀ (f : Observations)
      (ts : Args 0 [] ps'), Term.LevelEquiv
        ((B.substLevels hI.levelSubst).subst
          (Subst.append (hpos.obsSubst f b.toSubst) ts.toSubst))
        ((B.substLevels hI'.levelSubst).subst
          (Subst.append (hpos.obsSubst f a.toSubst) ts.toSubst)) :=
    fun hI' hls' _ _ hb f ts => Term.LevelEquiv.subst (Subst.LevelEquiv.append
      (Destructors.Pos.obsSubst_levelEquiv (fun _ _ => Term.LevelEquiv.refl _) hpos
        hb.toSubst) (Subst.LevelEquiv.refl _))
      (Term.substLevels_levelEquiv (hls'.getFin hI.levels hI'.levels) B)
  refine ⟨_, _, _, _, _, _, hlev hI₁ hls₁ hb₁ _ ts, hlev hI₂ hls₂ hb₂ _ us, hr₁', hr₂', hxf,
    fun hq => ⟨fun z => ?_, fun z => ?_, hw₁ hq ts, hw₂ hq us⟩⟩
  · exact hx.observation_iff hd h hI _ _ _ _ hpos (hqd hq) hq ts z
  · exact hx.symm.observation_iff hd h hI _ _ _ _ hpos (hqd hq) hq us z

end Resumed

end

end Sic.Core
