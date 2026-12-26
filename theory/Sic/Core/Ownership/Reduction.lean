module

public import Sic.Core.Ownership
public import Sic.Core.Reduction
import Sic.Core.Syntax.Signature

/-!
# Ownership of the Steps of a Cast

This module proves that a step of a transport keeps its ownership, as annex 18 of RFC 36 states: a
transport has the ownership of its term, whatever its types and its proof are, and a cast of the
fields of a constructor or of the arguments of an observation gives each of them the ownership that
it had.
A step that reads a constructor or an observation keeps its ownership when it carries the qualities
and the grades of the instances of the cast, since the telescope that checks its terms is at these
qualities and grades.
Such a term is inverted in a signature whose names are distinct, so that the declaration of the step
is the one that the ownership reads.

ADE have no ownership.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {sig : Signature} {k : Nat} {Γ : Scope} {φ : Var Γ .var → Grade} {m : Mode}

/-! ## Inversion

A transport, a constructor and an observation have the ownership that their rules give, or a lower
one. -/

theorem Ownership.inv_transp {A t₁ t₂ t u : Term k Γ} {C : Term k (Γ.extend 1)} {κ : Universe k} :
    ∀ {p : Grade} {v : Term k Γ}, Ownership sig φ m p v → v = .transp A t₁ t₂ C κ t u →
      Ownership sig φ m p u
  | _, _, .transp hu, he => by cases he; exact hu
  | _, _, .sub h hle, he => .sub (h.inv_transp he) hle
  | _, _, .var, he | _, _, .secondOrder .., he | _, _, .const .., he | _, _, .sort, he
  | _, _, .inst, he | _, _, .ctor .., he | _, _, .recursor .., he | _, _, .obs .., he
  | _, _, .corec .., he | _, _, .equality, he | _, _, .reflProof, he | _, _, .propExt, he
  | _, _, .proj, he | _, _, .coind, he => nomatch he

theorem Ownership.inv_ctor (hd : sig.Distinct) {decl : TypeDeclaration} {D : Name}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope}
    {con : Constructor decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasDataType D decl T) (hc : con ∈ T.constructors) {qs : List Quality}
    {ls : List (Level k)} {ps : List Grade} {Δ : Scope} {as : InstanceArgs k Γ Δ}
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) {ts : Args k Γ (con.params hqp.inst)} :
    ∀ {p : Grade} {v : Term k Γ}, Ownership sig φ m p v →
      v = .ctor D qs ls ps as con.name ts.terms →
      p ≤ .linearLinear ∧ ∃ os, OwnershipArgs sig φ m ts os
  | _, _, .ctor (con := con') h' hc' _ hts, he => by
    injection he with _ hΔ hD hqs hls hps has hn hts'
    subst hD hqs hls hps
    obtain ⟨rfl, hT⟩ := hd.hasDataType_unique h' h
    cases hT
    cases List.eq_of_nodup_map (hd.constructors_nodup h) hc' hc hn
    cases Args.terms_inj hts'
    exact ⟨Grade.le_refl _, _, hts⟩
  | _, _, .sub h' hle, he =>
    have ⟨hp, hts⟩ := h'.inv_ctor hd h hc hqp he
    ⟨Grade.le_trans _ _ _ hle hp, hts⟩
  | _, _, .var, he | _, _, .secondOrder .., he | _, _, .const .., he | _, _, .sort, he
  | _, _, .inst, he | _, _, .recursor .., he | _, _, .obs .., he | _, _, .corec .., he
  | _, _, .equality, he | _, _, .reflProof, he | _, _, .transp .., he | _, _, .propExt, he
  | _, _, .proj, he | _, _, .coind, he => nomatch he

theorem Ownership.inv_obs (hd : sig.Distinct) {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) {qs : List Quality} {ls : List (Level k)} {ps : List Grade}
    {Δ : Scope} {as : InstanceArgs k Γ Δ} (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    {d : Name} {p' q ς : Grade} {ps' : List Parameter} {Ξ : Scope}
    {Θ : Telescope decl.levels Ξ ps'} {B : Term decl.levels (Ξ.extend ps'.length)}
    {ψ : ResultOwnership Grade ps'.length} (hpos : (T.body hqp.inst).Pos d p' q ς Ξ Θ B ψ)
    {t : Term k Γ} {bs : Args k Γ ps'} :
    ∀ {p : Grade} {v : Term k Γ}, Ownership sig φ m p v → v = .obs D qs ls ps as t d bs.terms →
      ∃ o os r, p ≤ o * r ∧ Ownership sig φ m o t ∧ OwnershipArgs sig φ m bs os ∧
        ψ.value os = some r ∧
        (∀ i : Fin ps'.length, (ψ.coefficient i).isSome → m ⊙ ps'[i].usage = m) ∧ ς ≤ o
  | _, _, .obs h' _ hpos' ht hbs hv hf hς, he => by
    injection he with _ hΔ hD hqs hls hps has ht' hd' hbs'
    subst hD hqs hls hps ht' hd'
    obtain ⟨rfl, hT⟩ := hd.hasCodataType_unique h' h
    cases hT
    revert bs hbs'
    refine Destructors.Pos.forall_of (hd.destructors_nodup h)
      (motive := fun {_ _ ς ps' _ _ _ ψ} _ => ∀ {bs : Args k Γ ps'}, Args.terms _ = bs.terms →
        ∃ o os r, _ ≤ o * r ∧ Ownership sig φ m o _ ∧ OwnershipArgs sig φ m bs os ∧
          ψ.value os = some r ∧
          (∀ i : Fin ps'.length, (ψ.coefficient i).isSome → m ⊙ ps'[i].usage = m) ∧ ς ≤ o)
      hpos' (fun hbs' => ?_) hpos
    cases Args.terms_inj hbs'
    exact ⟨_, _, _, Grade.le_refl _, ht, hbs, hv, hf, hς⟩
  | _, _, .sub h' hle, he =>
    have ⟨o, os, r, hp, hrest⟩ := h'.inv_obs hd h hqp hpos he
    ⟨o, os, r, Grade.le_trans _ _ _ hle hp, hrest⟩
  | _, _, .var, he | _, _, .secondOrder .., he | _, _, .const .., he | _, _, .sort, he
  | _, _, .inst, he | _, _, .ctor .., he | _, _, .recursor .., he | _, _, .corec .., he
  | _, _, .equality, he | _, _, .reflProof, he | _, _, .transp .., he | _, _, .propExt, he
  | _, _, .proj, he | _, _, .coind, he => nomatch he

/-! ## Casts of the Terms of a Telescope -/

/-- The casts of the terms of a telescope have the ownerships of these terms. -/
theorem OwnershipArgs.cast : {ps : List Parameter} → (e : Terms k Γ → Term k Γ) →
    (Θ Θ' : Telescope k Γ ps) → (κs : List (Universe k)) → {ts : Args k Γ ps} →
      {os : List Grade} → OwnershipArgs sig φ m ts os →
      OwnershipArgs sig φ m (ts.cast e Θ Θ' κs) os
  | [], _, .nil, .nil, _, .nil, _, .nil => .nil
  | _ :: _, _, .cons .., .cons .., [], .cons .., _, h => h
  | _ :: _, _, .cons .., .cons .., _ :: κs, .cons .., _, .cons ht hr hts =>
    .cons (.transp ht) hr (OwnershipArgs.cast _ _ _ κs hts)

/-! ## Steps

Each step of a transport is a theorem, named after the rule of the step, whose reduct has the
ownership of the transport. -/

section

variable {p : Grade}

/-- The step to a cast.
RFC: `\mathsf{transp}_{\longrightarrow◀}.\mathsf{head}` -/
theorem Ownership.transpU {A t₁ t₂ t u : Term k Γ} {C : Term k (Γ.extend 1)} {κ : Universe k}
    (h : Ownership sig φ m p (.transp A t₁ t₂ C κ t u)) :
    Ownership sig φ m p (.cast κ (C.subst₀ (Subst₀.single t₁)) (C.subst₀ (Subst₀.single t₂))
      (.motiveProof A t₁ t₂ C κ t) u) :=
  .transp (h.inv_transp rfl)

section

variable {κ₀ κ : Universe k} {T₁ T₂ e : Term k Γ}

/-- The step of the first type of a cast, whatever the reduct `T₁'` of this type is.
RFC: `\mathsf{transp}_{\longrightarrow◀}.\mathsf{head}` -/
theorem Ownership.castLeft {T₁' u : Term k Γ}
    (h : Ownership sig φ m p (.transp (.sort κ₀) T₁ T₂ (.var .zero .nil) κ e u)) :
    Ownership sig φ m p (.transp (.sort κ₀) T₁' T₂ (.var .zero .nil) κ e u) :=
  .transp (h.inv_transp rfl)

/-- The step of the second type of a cast, whatever the reduct `T₂'` of this type is.
RFC: `\mathsf{transp}_{\longrightarrow◀}.\mathsf{head}` -/
theorem Ownership.castRight {T₂' u : Term k Γ}
    (h : Ownership sig φ m p (.transp (.sort κ₀) T₁ T₂ (.var .zero .nil) κ e u)) :
    Ownership sig φ m p (.transp (.sort κ₀) T₁ T₂' (.var .zero .nil) κ e u) :=
  .transp (h.inv_transp rfl)

/-- The step of the term of a cast, when the step of this term keeps its ownership.
RFC: `\mathsf{transp}_{\longrightarrow◀}.\mathsf{below}` -/
theorem Ownership.castTerm {u u' : Term k Γ}
    (hu : ∀ p' m', Ownership sig φ m' p' u → Ownership sig φ m' p' u')
    (h : Ownership sig φ m p (.transp (.sort κ₀) T₁ T₂ (.var .zero .nil) κ e u)) :
    Ownership sig φ m p (.transp (.sort κ₀) T₁ T₂ (.var .zero .nil) κ e u') :=
  .transp (hu _ _ (h.inv_transp rfl))

/-- The step of a cast between two sorts.
RFC: `\mathsf{transp}_{\longrightarrow◀}.\mathsf{head}` -/
theorem Ownership.castSort {s : Quality} {l₁ l₂ : Level k} {u : Term k Γ}
    (h : Ownership sig φ m p
      (.transp (.sort κ₀) (.sort ⟨s, l₁⟩) (.sort ⟨s, l₂⟩) (.var .zero .nil) κ e u)) :
    Ownership sig φ m p u :=
  h.inv_transp rfl

section

variable {decl : TypeDeclaration} {D : Name} {qs : List Quality} {ls₁ ls₂ ls' : List (Level k)}
  {ps : List Grade} {as₁ as₂ : InstanceArgs k Γ decl.scope} {Δ' : Scope} {as' : InstanceArgs k Γ Δ'}

/-- The step of a cast of a constructor that carries the qualities and the grades of the instances
of the cast.
RFC: `\mathsf{transp}_{\longrightarrow◀}.\mathsf{head}` -/
theorem Ownership.castCtor (hd : sig.Distinct)
    {T : DataType decl.sorts decl.grades decl.levels decl.scope}
    {con : Constructor decl.sorts decl.grades decl.levels decl.scope}
    (hT : sig.HasDataType D decl T) (hc : con ∈ T.constructors) (hI₁ : decl.AsMany qs ls₁ ps)
    (hI₂ : decl.AsMany qs ls₂ ps) {ts : Args k Γ (con.params hI₁.inst)}
    (h : Ownership sig φ m p (.transp (.sort κ₀) T₁ T₂ (.var .zero .nil) κ e
      (.ctor D qs ls' ps as' con.name ts.terms))) :
    Ownership sig φ m p (.ctor D qs ls₂ ps as₂ con.name (ts.castFields con.name T₁ T₂ e
      (con.fieldsAt hI₁.inst hI₁.levelSubst as₁) (con.fieldsAt hI₁.inst hI₂.levelSubst as₂)
      (con.sortsAt hI₁.inst hI₁.levelSubst)).terms) :=
  have ⟨hp, _, hts⟩ := (h.inv_transp rfl).inv_ctor hd hT hc hI₁.toAsMany rfl
  .sub (.ctor hT hc hI₁.toAsMany (hts.cast _ _ _ _)) hp

/-- The step of an observation of a cast that carries the qualities and the grades of the instances
of the cast.
RFC: `\mathsf{transp}_{\longrightarrow◀}.\mathsf{head}` -/
theorem Ownership.castObs (hd : sig.Distinct) {d : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} (hT : sig.HasCodataType D decl T)
    (hI₁ : decl.AsMany qs ls₁ ps) (hI₂ : decl.AsMany qs ls₂ ps) {p' q ς : Grade}
    {ps₀ : List Parameter} {Ξ : Scope} {Θ : Telescope decl.levels Ξ ps₀}
    {B : Term decl.levels (Ξ.extend ps₀.length)} {ψ : ResultOwnership Grade ps₀.length}
    {κ_B : Universe decl.levels} (hpos : (T.body hI₁.inst).Pos d p' q ς Ξ Θ B ψ) {u : Term k Γ}
    {ts : Args k Γ ps₀}
    (h : Ownership sig φ m p (.obs D qs ls' ps as'
      (.transp (.sort κ₀) T₁ T₂ (.var .zero .nil) κ e u) d ts.terms)) :
    Ownership sig φ m p (.castObservation hI₁ hI₂ D as₁ as₂ T₁ T₂ e u
      (.transp (.sort κ₀) T₁ T₂ (.var .zero .nil) κ e u) κ_B hpos ts) :=
  have ⟨_, _, _, hp, hu, hts, hv, hf, hς⟩ := h.inv_obs hd hT hI₁.toAsMany hpos rfl
  .transp (.sub (.obs hT hI₁.toAsMany hpos (hu.inv_transp rfl) (hts.cast _ _ _ _) hv hf hς) hp)

end

end

end

end Sic.Core
