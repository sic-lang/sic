module

public import Sic.Core.Meaning
import Sic.Core.Resumption.Substitution
import Sic.Core.Soundness.Closed
import Sic.Core.Soundness.Corecursors
import Sic.Core.Soundness.Substitution
import Sic.Core.Syntax.Signature

/-!
# Maps of the Codata Types

This module states how the map of a codata type, the corecursor whose branches resume the
observations of its state, computes under an observation: it gives the observation of the term that
it maps, resumed twice, first at the positions of the arguments, with new states of the map at the
types of the block, then at these states into the map.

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
/-- The states `Ss'` and the branches `gs'` are those of the map of the codata type `D` at an
instance with the arguments `as'`, whose nestings `νs` hold, at their positions, what a corecursor
with the states `Ss` and the branches `gs` does there: at each type of its block that `D` reaches,
the observations of the corecursor that they give, at any arguments that vary `a` and at any state
`x`, are those of `x` resumed twice. -/
structure TypeDeclaration.IsMap {decl : TypeDeclaration} (D : Name) {qs₀ : List Quality}
    {ls' : List (Level 0)} {ps₀ : List Grade} (hI' : decl.AsMany qs₀ ls' ps₀)
    (νs : List (Nest Position)) (as' : InstanceArgs 0 [] decl.scope) (Ss : States 0 [])
    (gs : DestructorBranches 0 []) (Ss' : States 0 []) (gs' : DestructorBranches 0 []) : Prop where
  /-- The state of each type of the block is a term of the instance that the map takes. -/
  states : Ss' = hI'.mapStates
    (InstanceArgs.positionsIn names κ r Ss (Nest.sources νs) as') decl.names
  /-- The branch of each destructor is a first resumption `g` of the observation of `x`, whose
  positions of the block are new states of the map, and the observation of the corecursor computes
  as each second resumption of `g`, into the corecursor itself. -/
  passes : ∀ {T : CodataType decl.sorts decl.grades decl.levels decl.scope},
    T ∈ decl.codataTypes → decl.Reaches hI'.inst D T.name →
    ∀ {d : Name} {p q ς : Grade} {ps' : List Parameter} {Ξ : Scope}
    {Θ : Telescope decl.levels Ξ ps'} {B : Term decl.levels (Ξ.extend ps'.length)}
    {ψ : ResultOwnership Grade ps'.length} (hpos : (T.body hI'.inst).Pos d p q ς Ξ Θ B ψ)
    (a : InstanceArgs 0 [] decl.scope) (x : Term 0 []),
    ∃ (g : Term 0 (Scope.extend [] ps'.length)) (χ₁ : Grade),
      Term.Resumed (sig.interpret ι) names r qs ls ps κ χ₁
        (Ss.rename (Ren.weakenN ps'.length)) (gs.rename (Ren.weakenN ps'.length))
        (B.nest (Nest.marks decl.names fun _ => .next decl νs)
          (Nesting.liftN ps'.length (hpos.nesting (Nesting.ofArgs νs))))
        ((B.substLevels hI'.levelSubst).subst (Subst.liftN _ (hpos.obsSubstOf T.name qs₀ ls' ps₀
          ((as'.uniform decl.varying).withVarying (a.varying decl.varying)) x)))
        (x.observation T.name qs₀ ls' ps₀ (((InstanceArgs.positionsIn names κ r Ss (Nest.sources νs)
          as').uniform decl.varying).withVarying (a.varying decl.varying)) d ps') g ∧
      (hpos.sort.quality = .type → ∀ (us : Args 0 [] ps') w,
        Term.Resumed (sig.interpret ι) decl.names Grade.one qs₀ ls' ps₀ hI'.sort
          (ψ.constant.getD .unrestrictedUnrestricted) Ss' gs' ((B.blockNest decl.names).map .corec)
          ((B.substLevels hI'.levelSubst).subst (Subst.append (hpos.obsSubstOf T.name qs₀ ls' ps₀ a
            (.corec Grade.one T.name qs₀ ls' ps₀ a (.cons x .nil) Ss' gs')) us.toSubst))
          (g.subst us.toSubst) w →
        ∀ v, Computesι sig ι (((Term.corec Grade.one T.name qs₀ ls' ps₀ a (.cons x .nil) Ss'
          gs').observation T.name qs₀ ls' ps₀ a d ps').subst us.toSubst) v ↔ Computesι sig ι w v)

/-- The resumption `w` of a term `t` at an instance of a codata type that has a map is the
corecursor of the map whose state is `t`. -/
theorem Term.Resumed.codata_map (hd : sig.Distinct) {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) {qs₀ : List Quality} {ps₀ : List Grade}
    {ls' : List (Level 0)} {as' : InstanceArgs 0 [] decl.scope} {νs : List (Nest Position)}
    {Ss : States 0 []} {gs : DestructorBranches 0 []} {t w : Term 0 []}
    (hr : Term.Resumed (sig.interpret ι) names r qs ls ps κ χ Ss gs (.inst νs)
      (.inst D qs₀ ls' ps₀ as') t w) :
    ∃ (hI' : decl.AsMany qs₀ ls' ps₀) (Ss' : States 0 []) (gs' : DestructorBranches 0 []),
      w = .corec Grade.one D qs₀ ls' ps₀ (InstanceArgs.targetIn names κ r Ss νs as') (.cons t .nil)
        Ss' gs' ∧
      TypeDeclaration.IsMap sig ι names r qs ls ps κ D hI' νs as' Ss gs Ss' gs' := by
  generalize hA : Term.inst D qs₀ ls' ps₀ as' = A at hr
  cases hr with
  | data h' =>
    injection hA with _ _ hD
    subst hD
    exact (hd.interpret.not_hasDataType_hasCodataType h' h.interpret).elim
  | @codata _ _ _ _ _ _ _ _ _ _ _ _ _ gs' h' hI' _ _ _ _ _ hgs _ hgt =>
    injection hA with _ _ hD hqs hls hps has
    subst hD hqs hls hps
    obtain ⟨rfl, hT⟩ := hd.interpret.hasCodataType_unique h.interpret h'
    cases eq_of_heq hT
    cases eq_of_heq has
    refine ⟨hI', _, _, rfl, rfl, fun {T} hTm hR {d p q ς ps' Ξ Θ B ψ} hpos a x => ?_⟩
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hTm
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 (TypeDeclaration.mem_codataCases_of hj hpos.mem)
    let c : decl.CodataCase hI'.inst := ⟨i, j, T, d, p, q, ς, _, Ξ, Θ, B, ψ, hi, hpos⟩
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
    have hr₁ := (hgt c g hR hg).subst
      (Subst.liftN ps'.length (Subst.append bs.toSubst s.toSubst))
    rw [States.subst_liftN_rename_weakenN, DestructorBranches.subst_liftN_rename_weakenN,
      eSs, egs, hI'.mapResult_subst_append as' bs _ x c,
      hI'.mapObservation_subst_append _ bs _ x c] at hr₁
    refine ⟨_, _, hr₁, fun hq us w hw v => ?_⟩
    rw [Term.observation_subst_args]
    let σ : Subst 0 [] [] := fun {_} y => nomatch y
    have hred := Red.beta_corec (ι := ι) hd ⟨h.1, hTm, rfl⟩ hI' hi hpos hq hg σ s us (w := w)
      (Ss := hI'.mapStates (InstanceArgs.positionsIn names κ r Ss (Nest.sources νs) as')
        decl.names) (a := a) (r := Grade.one) (D' := T.name) (qs' := qs₀) (ls' := ls')
      (ps'' := ps₀) (as' := a) (by
        rw [States.subst_id_of (fun x => by cases x), DestructorBranches.subst_id_of
          (fun x => by cases x)]
        rw [Term.subst_append] at hw
        have e : ∀ {b} (y : Var ((Scope.extend [] decl.varyingParams.length).extend 1) b),
            Subst.append (Subst.append σ bs.toSubst) s.toSubst y =
              Subst.append bs.toSubst s.toSubst y := fun y => by
          have h' := Subst.append_liftN_rename (fun y => y) (Subst.append_empty σ bs.toSubst)
            s.toSubst y
          rwa [Ren.liftN_id_of _ (fun _ => rfl)] at h'
        have e' := Term.subst_congr (θ := Subst.append (Subst.append (Subst.append σ bs.toSubst)
            s.toSubst) us.toSubst) (θ' := Subst.append (Subst.append bs.toSubst s.toSubst)
            us.toSubst) (fun y => by
          have h' := Subst.append_liftN_rename (fun y => y) e us.toSubst y
          rwa [Ren.liftN_id_of _ (fun _ => rfl)] at h') g
        exact e' ▸ hw)
    rw [States.subst_id_of (fun x => by cases x), DestructorBranches.subst_id_of
      (fun x => by cases x)] at hred
    exact Computesι.red_iff hd hred

end Resumed

end

end Sic.Core
