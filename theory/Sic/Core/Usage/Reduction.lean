module

public import Sic.Core.Reduction
public import Sic.Core.Usage
import Sic.Core.Usage.Declarations
import Sic.Core.Usage.Erased
import Sic.Core.Usage.Inversion
import Sic.Core.Usage.Levels

/-!
# Usage of the Steps of a Cast

This module proves that a step of a transport keeps its usage, as annex 17 of RFC 36 states: the
reduct uses the variables as the term of the transport does, since the types and the proofs that the
step adds use none, checked in the mode `00ᵐ`, and the casts that it adds use the variables of their
terms only.
A step that reads a constructor or an observation keeps its usage when it carries the qualities and
the grades of the instances of the cast, since the telescope that checks its terms is at these
qualities and grades, and when the constraint of the block admits these.
The reduct holds the types of the fields, or of the arguments and of the result, at this instance,
which the judgment `⊢ Σ ▶` checks only where the constraint holds, while neither the step nor the
usage of the instances of the cast asks it.
Such a term is inverted in a signature whose names are distinct, so that the declaration of the step
is the one that the usage reads.

ADE reduce a cast only when its proof is a reflexivity, so that their usage of this step,
[`usagePresTerm`][ADE], in `Graded/Reduction.agda`, reads no declaration.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {sig : Signature} {k : Nat} {Γ : Scope} {γ : GradeVector Γ.length} {m : Mode}

/-! ## Casts

A cast uses the variables as its term does, when its types and its proof are checked in the mode
`00ᵐ`, and so do the casts of the terms of a telescope. -/

theorem Usage.cast {κ : Universe k} {T₁ T₂ e u : Term k Γ} (hT₁ : Usage sig 𝟘ᶜ .zeroZero T₁)
    (hT₂ : Usage sig 𝟘ᶜ .zeroZero T₂) (he : Usage sig 𝟘ᶜ .zeroZero e) (hu : Usage sig γ m u) :
    Usage sig γ m (.cast κ T₁ T₂ e u) :=
  .transp .sort hT₁ hT₂ (Usage.var (m := .zeroZero) .nil).zeroZero he hu

theorem UsageArgs.cast : {ps : List Parameter} → {e : Terms k Γ → Term k Γ} →
    (∀ us, (∀ j u, us.get j = some u → Usage sig 𝟘ᶜ .zeroZero u) →
      Usage sig 𝟘ᶜ .zeroZero (e us)) →
    {Θ Θ' : Telescope k Γ ps} → UsageTelescope sig 𝟘ᶜ .zeroZero Θ →
      UsageTelescope sig 𝟘ᶜ .zeroZero Θ' → (κs : List (Universe k)) → {γ : GradeVector Γ.length} →
      {ts : Args k Γ ps} → UsageArgs sig γ m ts → UsageArgs sig γ m (ts.cast e Θ Θ' κs)
  | [], _, _, .nil, .nil, _, _, _, _, .nil, .nil => .nil
  | _ :: _, _, _, .cons .., .cons .., _, _, [], _, .cons .., h => h
  | _ :: _, _, he, .cons .., .cons .., hΘ, hΘ', κ :: κs, _, .cons .., .cons ht hts =>
    have ht' := Usage.cast (κ := κ) hΘ.entries.1 hΘ'.entries.1 (he .nil nofun) ht
    .cons ht' (UsageArgs.cast (fun us hus => he (.cons _ us) fun
        | 0, _, h => by cases h; exact ht.zeroZero
        | j + 1, u, h => hus j u h)
      (hΘ.entries.2.zeroZero_subst₀ ht.zeroZero) (hΘ'.entries.2.zeroZero_subst₀ ht'.zeroZero) κs
        hts)

/-! ## Steps

Each step of a transport is a theorem, named after the rule of the step, whose reduct uses the
variables as the transport does. -/

/-- The step to a cast.
RFC: `\mathsf{transp}_{\longrightarrow▶}.\mathsf{head}` -/
theorem Usage.transpU {A t₁ t₂ t u : Term k Γ} {C : Term k (Γ.extend 1)} {κ : Universe k}
    (h : Usage sig γ m (.transp A t₁ t₂ C κ t u)) :
    Usage sig γ m (.cast κ (C.subst₀ (Subst₀.single t₁)) (C.subst₀ (Subst₀.single t₂))
      (.motiveProof A t₁ t₂ C κ t) u) :=
  have ⟨_, hγ, hA, ht₁, ht₂, hC, ht, hu⟩ := h.inv_transp rfl
  have hC₁ := hC.zeroZero_subst₀ ht₁
  .sub (.cast hC₁ (hC.zeroZero_subst₀ ht₂)
    (.transp hA ht₁ ht₂ (.equality .sort (hC₁.zeroZero_rename _) hC) ht (.reflProof .sort hC₁)) hu)
    hγ

section

variable {κ₀ κ : Universe k} {T₁ T₂ e : Term k Γ}

/-- The step of the first type of a cast, when the step of this type keeps its usage.
RFC: `\mathsf{transp}_{\longrightarrow▶}.\mathsf{below}` -/
theorem Usage.castLeft {T₁' u : Term k Γ}
    (hT : ∀ (γ' : GradeVector Γ.length) m', Usage sig γ' m' T₁ → Usage sig γ' m' T₁')
    (h : Usage sig γ m (.transp (.sort κ₀) T₁ T₂ (.var .zero .nil) κ e u)) :
    Usage sig γ m (.transp (.sort κ₀) T₁' T₂ (.var .zero .nil) κ e u) :=
  have ⟨_, hγ, hA, hT₁, hT₂, hC, he, hu⟩ := h.inv_transp rfl
  .sub (.transp hA (hT _ _ hT₁) hT₂ hC he hu) hγ

/-- The step of the second type of a cast, when the step of this type keeps its usage.
RFC: `\mathsf{transp}_{\longrightarrow▶}.\mathsf{below}` -/
theorem Usage.castRight {T₂' u : Term k Γ}
    (hT : ∀ (γ' : GradeVector Γ.length) m', Usage sig γ' m' T₂ → Usage sig γ' m' T₂')
    (h : Usage sig γ m (.transp (.sort κ₀) T₁ T₂ (.var .zero .nil) κ e u)) :
    Usage sig γ m (.transp (.sort κ₀) T₁ T₂' (.var .zero .nil) κ e u) :=
  have ⟨_, hγ, hA, hT₁, hT₂, hC, he, hu⟩ := h.inv_transp rfl
  .sub (.transp hA hT₁ (hT _ _ hT₂) hC he hu) hγ

/-- The step of the term of a cast, when the step of this term keeps its usage.
RFC: `\mathsf{transp}_{\longrightarrow▶}.\mathsf{below}` -/
theorem Usage.castTerm {u u' : Term k Γ}
    (hu' : ∀ (γ' : GradeVector Γ.length) m', Usage sig γ' m' u → Usage sig γ' m' u')
    (h : Usage sig γ m (.transp (.sort κ₀) T₁ T₂ (.var .zero .nil) κ e u)) :
    Usage sig γ m (.transp (.sort κ₀) T₁ T₂ (.var .zero .nil) κ e u') :=
  have ⟨_, hγ, hA, hT₁, hT₂, hC, he, hu⟩ := h.inv_transp rfl
  .sub (.transp hA hT₁ hT₂ hC he (hu' _ _ hu)) hγ

/-- The step of a cast between two sorts.
RFC: `\mathsf{transp}_{\longrightarrow▶}.\mathsf{head}` -/
theorem Usage.castSort {s : Quality} {l₁ l₂ : Level k} {u : Term k Γ}
    (h : Usage sig γ m
      (.transp (.sort κ₀) (.sort ⟨s, l₁⟩) (.sort ⟨s, l₂⟩) (.var .zero .nil) κ e u)) :
    Usage sig γ m u :=
  have ⟨_, hγ, _, _, _, _, _, hu⟩ := h.inv_transp rfl
  .sub hu hγ

section

variable {decl : TypeDeclaration} {D : Name} {qs : List Quality} {ls₁ ls₂ ls' : List (Level k)}
  {ps : List Grade} {as₁ as₂ as' : InstanceArgs k Γ decl.scope}

/-- The step of a cast of a constructor that carries the qualities and the grades of the instances
of the cast, which the constraint of the block admits.
RFC: `\mathsf{transp}_{\longrightarrow▶}.\mathsf{head}` -/
theorem Usage.castCtor (hsig : UsageSig sig) (hd : sig.Distinct)
    {T : DataType decl.sorts decl.grades decl.levels decl.scope}
    {con : Constructor decl.sorts decl.grades decl.levels decl.scope}
    (hT : sig.HasDataType D decl T) (hc : con ∈ T.constructors) (hI₁ : decl.AsMany qs ls₁ ps)
    (hI₂ : decl.AsMany qs ls₂ ps) (hι : decl.constraint hI₁.inst)
    (h₁ : T₁ = .inst D qs ls₁ ps as₁) (h₂ : T₂ = .inst D qs ls₂ ps as₂)
    {ts : Args k Γ (con.params hI₁.inst)}
    (h : Usage sig γ m (.transp (.sort κ₀) T₁ T₂ (.var .zero .nil) κ e
      (.ctor D qs ls' ps as' con.name ts.terms))) :
    Usage sig γ m (.ctor D qs ls₂ ps as₂ con.name (ts.castFields con.name T₁ T₂ e
      (con.fieldsAt hI₁.inst hI₁.levelSubst as₁) (con.fieldsAt hI₁.inst hI₂.levelSubst as₂)
      (con.sortsAt hI₁.inst hI₁.levelSubst)).terms) :=
  have ⟨_, hγ, _, hT₁, hT₂, _, he, hu⟩ := h.inv_transp rfl
  have ⟨_, hγ', hts⟩ := hu.inv_ctor hd hT hc hI₁.toAsMany rfl
  have hΘ := hsig.fields hd hT hι hc
  .sub (.ctor hT hc hI₁.toAsMany (.cast (fun _ hus => .proj hT₁ hT₂ he hus)
    ((usageStableUnderLevels.usageTelescope _ hΘ).zeroZero_subst (hT₁.inv_inst h₁).toSubst)
    ((usageStableUnderLevels.usageTelescope _ hΘ).zeroZero_subst (hT₂.inv_inst h₂).toSubst) _ hts))
    ((Sic.Math.Vector.preorder Grade.modality).trans hγ hγ')

/-- The step of an observation of a cast that carries the qualities and the grades of the instances
of the cast, which the constraint of the block admits.
RFC: `\mathsf{transp}_{\longrightarrow▶}.\mathsf{head}` -/
theorem Usage.castObs (hsig : UsageSig sig) (hd : sig.Distinct) {d : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} (hT : sig.HasCodataType D decl T)
    (hI₁ : decl.AsMany qs ls₁ ps) (hI₂ : decl.AsMany qs ls₂ ps) (hι : decl.constraint hI₁.inst)
    (h₁ : T₁ = .inst D qs ls₁ ps as₁) (h₂ : T₂ = .inst D qs ls₂ ps as₂) {p q ς : Grade}
    {ps₀ : List Parameter} {Ξ : Scope} {Θ : Telescope decl.levels Ξ ps₀}
    {B : Term decl.levels (Ξ.extend ps₀.length)} {ψ : ResultOwnership Grade ps₀.length}
    {κ_B : Universe decl.levels} (hpos : (T.body hI₁.inst).Pos d p q ς Ξ Θ B ψ) {u : Term k Γ}
    {ts : Args k Γ ps₀}
    (h : Usage sig γ m (.obs D qs ls' ps as'
      (.transp (.sort κ₀) T₁ T₂ (.var .zero .nil) κ e u) d ts.terms)) :
    Usage sig γ m (.castObservation hI₁ hI₂ D as₁ as₂ T₁ T₂ e u
      (.transp (.sort κ₀) T₁ T₂ (.var .zero .nil) κ e u) κ_B hpos ts) := by
  obtain ⟨_, _, hγ, hu', hts, hm⟩ := h.inv_obs hd hT hI₁.toAsMany hpos rfl
  obtain ⟨_, hγ', _, hT₁, hT₂, _, he, hu⟩ := hu'.inv_transp rfl
  have ⟨hΘ, hB⟩ := hsig.destructors hd hT hι hpos
  have hθ {ls as} {t : Term k Γ} (has : UsageInstanceArgs sig 𝟘ᶜ .zeroZero as)
      (ht : Usage sig 𝟘ᶜ .zeroZero t) {e : Scope.Entry} (x : Var Ξ e) :
      Usage sig 𝟘ᶜ .zeroZero (hpos.obsSubstOf D qs ls ps as t x) :=
    Usage.zeroZero_obsSubst hpos has.toSubst
      (fun hp => .zeroZero_observation hT hI₁.toAsMany hp ht) x
  have hθ₁ {e} := hθ (ls := ls₁) (hT₁.inv_inst h₁) hu.zeroZero (e := e)
  have hθ₂ {e} := hθ (ls := ls₂) (hT₂.inv_inst h₂) hu'.zeroZero (e := e)
  have hts' (κs) := UsageArgs.cast
    (e := fun us => .proj (.argument d us.length) T₁ T₂ e (.cons u us))
    (fun _ hus => .proj hT₁ hT₂ he fun
        | 0, _, h => by cases h; exact hu.zeroZero
        | j + 1, u, h => hus j u h)
      ((usageStableUnderLevels.usageTelescope hI₂.levelSubst hΘ).zeroZero_subst hθ₂)
      ((usageStableUnderLevels.usageTelescope hI₁.levelSubst hΘ).zeroZero_subst hθ₁) κs hts
  exact .cast
    (((usageStableUnderLevels.usage _ hB).zeroZero_subst
      (Usage.zeroZero_liftN _ hθ₁)).zeroZero_instantiate (hts' _).zeroZero)
    (((usageStableUnderLevels.usage _ hB).zeroZero_subst
      (Usage.zeroZero_liftN _ hθ₂)).zeroZero_instantiate hts.zeroZero)
    (.proj hT₁ hT₂ he fun
      | 0, _, h => by cases h; exact hu.zeroZero
      | j + 1, _, h => hts.get h)
    (.sub (.obs hT hI₁.toAsMany hpos hu (hts' _) hm) fun i =>
      Grade.le_trans _ _ _ (hγ i) (Grade.modality.add_le _ _ _ (hγ' i)))

end

end

end Sic.Core
