module

public import Sic.Core.Meaning
import Sic.Core.Meaning.Uniqueness
import Sic.Core.Resumption.Positivity
import Sic.Core.Resumption.Substitution
import Sic.Core.Soundness.Closed
import Sic.Core.Soundness.Recursors.Nested
import Sic.Core.Soundness.Substitution
import Sic.Core.Syntax.Signature

/-!
# Maps of the Codata Types

This module states how the map of a codata type, the corecursor whose branches resume the
observations of its state, computes under an observation: it gives the resumption of the
observation of the term that it maps.
It reads the observations of the equal terms that two maps take, destructor by destructor.

ADE have no declared types, and no nesting.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

section

variable {sig : Signature} {ι : Interpretation}

/-! ## Observations of the Terms Mapped

The equality of an instance of a codata type relates the observations of two equal terms by its
destructors, each at the observations of the first term by the destructors before it. -/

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
  obtain ⟨E, -, hEA, hcases⟩ := HasEq.instCodata_inv hd h hI hR
  have hn := TypeDeclaration.codataTypes_nodup (hd.nodup h.1)
  have hrs : ∀ {α : Type} (f : Name → α),
      (fun i => ((T.body hI.inst).nestAt decl.names i).map f) = fun _ => .plain :=
    fun f => funext fun i => by
      rw [hrec.nestAt i]
      rfl
  obtain ⟨hdecl, hT, rfl⟩ := h
  rcases hcases with ⟨hq, S, hS, -, -, hm, rfl⟩ | ⟨hq, S, hS, -, -, hm, hRb⟩
  · have hDes := hS _ (Family.gfp_respects (F := CodataType.blockStep decl.codataTypes S)) T hT ls
      hI a hEA
    rw [hrs, ← hq] at hDes
    have hc : ∀ {w₁ w₂ : Term 0 []}, Computesι sig ι t₁ w₁ → Computesι sig ι t₂ w₂ →
        CodataType.blockRel decl.codataTypes E S T.name (.inst T.name qs ls ps a) w₁ w₂ →
        ∃ (S' : ObsRel) (o₁ o₂ : Observations),
          DesRel sig ι hI.sort.level.closedValue
            (fun m _ => levelRel sig ι m) (decl.sort hI.inst).quality (fun _ => .plain)
            ((T.body hI.inst).substLevels hI.levelSubst) a.toSubst S' ∧ S' o₁ o₂ ∧
          ∀ {Δ : Scope} (ls' : List (Level 0)) (a' : InstanceArgs 0 [] Δ),
            ObsEquiv sig ι (decl.sort hI.inst).quality
              ((T.body hI.inst).substLevels hI.levelSubst) (t₁.observation T.name qs ls' ps a')
              o₁ ∧
            ObsEquiv sig ι (decl.sort hI.inst).quality
              ((T.body hI.inst).substLevels hI.levelSubst) (t₂.observation T.name qs ls' ps a')
              o₂ := fun hw₁ hw₂ hr => by
      obtain ⟨o₁, o₂, hc₁, hc₂, ho⟩ := CodataType.blockRel_unfold hm hn hT hEA hr
      exact ⟨_, o₁, o₂, hDes, ho, fun _ _ =>
        ⟨ObsEquiv.of_computes hd ⟨hdecl, hT, rfl⟩ hI.toAsMany _ hw₁ hc₁,
          ObsEquiv.of_computes hd ⟨hdecl, hT, rfl⟩ hI.toAsMany _ hw₂ hc₂⟩⟩
    rcases hrel with ⟨w₁, w₂, hw₁, hw₂, hr⟩ | hr
    · exact hc hw₁ hw₂ hr
    · obtain ⟨o₁, o₂, hc₁, hc₂, -⟩ := CodataType.blockRel_unfold hm hn hT hEA hr
      have hw₁ : Computesι sig ι t₁ t₁ := by
        obtain ⟨_, _, _, _, _, _, _, _, _, rfl, -⟩ := hc₁
        exact (Whnf.corec ..).computes
      have hw₂ : Computesι sig ι t₂ t₂ := by
        obtain ⟨_, _, _, _, _, _, _, _, _, rfl, -⟩ := hc₂
        exact (Whnf.corec ..).computes
      exact hc hw₁ hw₂ hr
  · have hDes := hS _ (Family.gfp_respects (F := CodataType.blockTruthStep decl.codataTypes S)) T
      hT ls hI a hEA
    rw [hrs, ← hq] at hDes
    have htr : CodataType.blockTruth decl.codataTypes E S T.name (.inst T.name qs ls ps a) := by
      rcases hrel with ⟨_, _, -, -, hr⟩ | hr
      · exact (hRb _ _).1 hr
      · exact (hRb _ _).1 hr
    obtain ⟨o, ho⟩ := CodataType.blockTruth_unfold hm hn hT hEA htr
    exact ⟨_, o, o, hDes, ho, fun _ _ => ⟨.inl hq, .inl hq⟩⟩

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
theorem Destructors.exists_observations {k' : Nat}
    {P : Name → (ps : List Parameter) → Term 0 (Scope.extend [] ps.length) → Prop} :
    {Γ : Scope} → {ns : List Name} → (ds : Destructors k' Γ ns) →
    (∀ (d : Name) (p q ς : Grade) (ps : List Parameter) (Ξ : Scope) (Θ : Telescope k' Ξ ps)
      (B : Term k' (Ξ.extend ps.length)) (ψ : ResultOwnership Grade ps.length),
      ds.Pos d p q ς Ξ Θ B ψ → ∃ t, P d ps t) →
    ∃ o : Observations, ∀ (d : Name) (p q ς : Grade) (ps : List Parameter) (Ξ : Scope)
      (Θ : Telescope k' Ξ ps) (B : Term k' (Ξ.extend ps.length))
      (ψ : ResultOwnership Grade ps.length), ds.Pos d p q ς Ξ Θ B ψ → P d ps (o d ps)
  | _, _, .nil, _ => ⟨fun _ _ => .sort ⟨.type, .zero⟩, fun _ _ _ _ _ _ _ _ _ h => nomatch h⟩
  | _, _, .cons (d := d₀) (ps := ps₀) _ _ _ _ _ _ _ ds, h => by
    obtain ⟨o, ho⟩ := ds.exists_observations fun d p q ς ps Ξ Θ B ψ hp =>
      h d p q ς ps Ξ Θ B ψ (.there hp)
    obtain ⟨t, ht⟩ := h d₀ _ _ _ ps₀ _ _ _ _ .here
    refine ⟨fun d ps => if e : d = d₀ ∧ ps = ps₀ then e.2 ▸ t else o d ps, ?_⟩
    intro d p q ς ps Ξ Θ B ψ hp
    by_cases e : d = d₀ ∧ ps = ps₀
    · obtain ⟨rfl, rfl⟩ := e
      simpa using ht
    · simp only [e, ↓reduceDIte]
      cases hp with
      | here => exact absurd ⟨rfl, rfl⟩ e
      | there hp => exact ho _ _ _ _ _ _ _ _ _ hp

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

/-- The resumption `w` of a term `t` at an instance of a codata type that has a map is the
corecursor whose state is `t`, and the observations of this corecursor, at any arguments that
vary `a` and at any state `x`, are the resumptions of those of `x`.
At a destructor whose result holds no type of the block, the branch of the map is a resumption `g`
of the observation of `x`, as which the observation of the corecursor computes; at a recursive
destructor, the observation of the corecursor reduces to the corecursor from the observation of
`x`, at the arguments that vary of the result. -/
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
      ∀ {d : Name} {p q ς : Grade} {ps' : List Parameter} {Ξ : Scope}
        {Θ : Telescope decl.levels Ξ ps'} {B : Term decl.levels (Ξ.extend ps'.length)}
        {ψ : ResultOwnership Grade ps'.length} (hpos : (T.body hqp.inst).Pos d p q ς Ξ Θ B ψ),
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
                (a.varying decl.varying)) d ps').subst us.toSubst) .nil) Ss' gs')) := by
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

end Resumed

end

end Sic.Core
