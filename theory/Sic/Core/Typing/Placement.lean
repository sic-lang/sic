module

public import Sic.Core.Typing.Block
import Sic.Core.Positivity.Nesting
import Sic.Core.Positivity.Substitution
import Sic.Core.Resumption.Positivity
import Sic.Core.Typing.Independence
import Sic.Core.Typing.Presuppositions
import Sic.Core.Typing.Signature

/-!
# Positions of a Well-Formed Signature

This module proves that the positions of the fields of the constructors and of the results of the
destructors of the types of a well-formed signature are independent and placed, as annex 21 of RFC
36 states: they lie, at every depth, at parameters in which their types are declared strictly
positive.
A type that holds a type of the block, or a parameter in which the type is strictly positive, holds
it below declared types that have a map at its parameter, and such a type declares this parameter.
A type of the block at a position is at the uniform parameters themselves, and the parameters in
which a type is strictly positive are uniform.

ADE have no declared types.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {k : Nat} {sig : Signature} {decl : TypeDeclaration}

/-! ## Instances of the Fields -/

/-- The type of each field of `Θ` satisfies `Term.InBlock`. -/
def Telescope.InBlock (sig : Signature) (decl : TypeDeclaration) : {Γ : Scope} →
    {ps : List Parameter} → InstanceArgs k Γ decl.scope → Telescope k Γ ps → Prop
  | _, _, _, .nil => True
  | _, _, as, .cons _ _ A Θ =>
    Term.InBlock sig decl as A ∧ Telescope.InBlock sig decl (as.rename Ren.weaken) Θ

theorem Telescope.InBlock.rename {Γ Γ' : Scope} (α : Ren Γ' Γ) :
    {ps : List Parameter} → {as : InstanceArgs k Γ decl.scope} → {Θ : Telescope k Γ ps} →
      Θ.InBlock sig decl as → (Θ.rename α).InBlock sig decl (as.rename α)
  | _, _, .nil, _ => trivial
  | _, _, .cons .., h => by
    refine ⟨Term.InBlock.rename α h.1, ?_⟩
    rw [← InstanceArgs.rename_lift_weaken]
    exact Telescope.InBlock.rename (Ren.lift α) h.2

/-- The well-formed fields of a constructor of a block, in a signature that declares no name of the
block, have only the instances of `Term.InBlock`. -/
theorem WfFields.inBlock (hd : sig.Distinct)
    (fresh : ∀ e ∈ sig, ∀ D ∈ decl.names, D ∉ e.names) {ι : Instance decl.sorts decl.grades} :
    {Γ : Scope} → {ps : List Parameter} → {ν : Nesting Nat Γ} →
      {as : InstanceArgs decl.levels Γ decl.scope} → {ctx : Context decl.levels Γ} →
      {Θ : Telescope decl.levels Γ ps} → {κs : List (Universe decl.levels)} →
      {κ : Universe decl.levels} → WfFields sig decl ι @ν as ctx Θ κs κ → Θ.InBlock sig decl as
  | _, _, _, _, _, _, _, _, .nil _ => trivial
  | _, _, _, _, _, _, _, _, .cons _ hA _ _ hΘ _ =>
    ⟨(HasType.instanced hA).inBlock fresh _, WfFields.inBlock hd fresh hΘ⟩
  | _, _, _, _, _, _, _, _, .positioned _ _ hA _ hΘ _ =>
    ⟨(HasType.instanced hA).inBlock fresh _, (WfFields.inBlock hd fresh hΘ).rename _⟩
  | _, _, _, _, _, _, _, _, .recursive hD _ hΘ _ =>
    ⟨TypeDeclaration.blockInstance_inBlock hD, (WfFields.inBlock hd fresh hΘ).rename _⟩
  | _, _, _, _, _, _, _, _, .nested _ hA₀ _ _ hpos _ hΘ _ =>
    ⟨(HasType.instanced hA₀).blockFamilies_inBlock fresh _ _ fun z =>
        (hpos z).toPositive.mono fun _ _ h =>
          h.elim (fun h => h.mapsIn hd) fun h => .inr (h.hasMapAt hd),
      (WfFields.inBlock hd fresh hΘ).rename _⟩

/-! ## Uniform Parameters -/

/-- The uniform arguments of `ā` are the uniform parameters of the block themselves, and those that
`positive` holds of have a position in the nestings `Λ`. -/
def InstanceArgs.Carries {α : Type} (decl : TypeDeclaration) (positive : Nat → Bool) {Γ : Scope}
    (as : InstanceArgs k Γ decl.scope) (Λ : Nesting α Γ) : Prop :=
  ∀ (e : Scope.Entry) (y : Var decl.scope e), y.level < decl.uniformScope.length →
    ∃ x : Var Γ e, as.toSubst y = Var.eta x ∧ x.level = y.level ∧
      (positive y.level = true → Λ x ≠ .plain)

theorem InstanceArgs.Carries.rename {α : Type} {positive : Nat → Bool} {Γ Γ' : Scope}
    {as : InstanceArgs k Γ decl.scope} {Λ : Nesting α Γ} {Λ' : Nesting α Γ'} (ρ : Ren Γ' Γ)
    (hρ : ∀ (e : Scope.Entry) (x : Var Γ e), (ρ x).level = x.level)
    (hΛ : ∀ (e : Scope.Entry) (x : Var Γ e), Λ' (ρ x) = Λ x)
    (h : InstanceArgs.Carries decl positive as @Λ) :
    InstanceArgs.Carries decl positive (as.rename ρ) @Λ' := fun e y hy => by
  obtain ⟨x, hx, hl, hν⟩ := h e y hy
  refine ⟨ρ x, ?_, (hρ e x).trans hl, fun hp => hΛ e x ▸ hν hp⟩
  rw [← InstanceArgs.toSubst_rename, hx, Var.eta_rename]

theorem InstanceArgs.Carries.identity {positive : Nat → Bool} :
    InstanceArgs.Carries decl positive (InstanceArgs.identity (k := k) decl.scope)
      (Nesting.ofParameters positive) := fun _ y _ => ⟨y, by
  rw [← InstanceArgs.rename_id_of (α := fun x => x) (fun _ => rfl) (InstanceArgs.identity _),
    InstanceArgs.identity_rename_toSubst], rfl, fun h => by
    simp [Nesting.ofParameters, Nesting.map, Nesting.ofPositive, h, Nest.map]⟩

/-! ## Placement -/

variable {sig' : Signature} {α : Type} {f : Name → α} {positive : Nat → Bool}

/-- A type of an admissible instance that has a map at a parameter declares it. -/
theorem Signature.HasMapAt.declares (hd : sig'.Distinct) (hs : sig ⊆ sig')
    {D : Name} {i : Nat} (h : sig.HasMapAt D i)
    {decl' : TypeDeclaration} (hD : sig.HasDeclaredType D decl')
    (I : Instance decl'.sorts decl'.grades) : sig'.Declares D i := by
  have h' := h.mono hs
  have hD' : sig'.HasDeclaredType D decl' := ⟨hs hD.1, hD.2⟩
  refine ⟨decl', hD'.1, ?_⟩
  rcases hD'.2 with ⟨T, hT⟩ | ⟨T, hT⟩
  · exact .inl ⟨T, hT.1, hT.2, (h'.dataMapAt hd ⟨hD'.1, hT⟩ T hT.1).1⟩
  · exact .inr ⟨T, hT.1, hT.2, h'.codataMapAt hd ⟨hD'.1, hT⟩ I T hT.1 (hT.2 ▸ .refl)⟩

mutual

/-- A type of the fields or of the results of a block, strictly positive in the variables with a
position, has its positions at parameters declared strictly positive. -/
theorem Term.InBlock.wellPlaced (hd : sig'.Distinct) (hs : sig ⊆ sig')
    (hdecl : .typeDeclaration decl ∈ sig') (fresh : ∀ e ∈ sig, ∀ D ∈ decl.names, D ∉ e.names)
    (hν : ∀ i, i < decl.scope.length → positive i = true → i < decl.uniformScope.length) :
    {Γ : Scope} → {as : InstanceArgs k Γ decl.scope} → {Λ : Nesting α Γ} → {A : Term k Γ} →
      A.InBlock sig decl as →
      (∀ (e : Scope.Entry) (x : Var Γ e), Λ x ≠ .plain → Term.Positive (sig.MapsIn decl) x A) →
      InstanceArgs.Carries decl positive as @Λ →
      A.WellPlaced sig'.Declares decl.scope positive (Nest.marks decl.names f) @Λ
  | _, as, Λ, .inst (Δ := Δ) D qs ls ps as', h, hpos, hu => by
    simp only [Term.InBlock] at h
    rcases h with ⟨hD, hI, bs, has⟩ | ⟨hD, ⟨decl', hΔ, hI, hT, -⟩, has⟩
    · simp only [Term.WellPlaced, Nest.marks, hD, ↓reduceIte]
      cases has
      refine ⟨rfl, fun e y hy => ?_⟩
      have hy' := hν _ y.level_lt hy
      obtain ⟨x, hx, hl, hΛ⟩ := hu e y hy'
      have hyx : ((as.uniform decl.varying).withVarying bs :
          InstanceArgs k _ decl.scope).toSubst y = Var.eta x :=
        (InstanceArgs.toSubst_uniform_withVarying _ _ y hy').trans hx
      refine ⟨⟨decl, hdecl, Signature.MapsIn.positive fresh hD
        (InstanceArgs.marks_of_nest (ν := Λ) (fun e x hx => (hpos e x hx).inst_args) y ?_)⟩, x,
        hyx, hl⟩
      rw [InstanceArgs.ofArgs_nest, hyx]
      show Nesting.liftN e.params.length @Λ (x.weakenN e.params.length) ≠ .plain
      rw [Nesting.liftN_weakenN]
      exact hΛ hy
    · simp only [Term.WellPlaced, Nest.marks, hD, ↓reduceIte]
      refine ⟨fun e y hy => ?_, InstanceArgs.InBlock.wellPlaced hd hs hdecl fresh hν has
        (fun e x hx => (hpos e x hx).inst_args) hu⟩
      exact Signature.HasMapAt.declares hd hs (InstanceArgs.InBlock.hasMapAt (f := f) hD has
        (fun e x hx => (hpos e x hx).inst_args) y hy) hT hI.inst
  | _, _, _, .var .., _, _, _ | _, _, _, .sort _, _, _, _ | _, _, _, .const .., _, _, _
  | _, _, _, .ctor .., _, _, _ | _, _, _, .recursor .., _, _, _ | _, _, _, .obs .., _, _, _
  | _, _, _, .corec .., _, _, _ | _, _, _, .equality .., _, _, _ | _, _, _, .refl .., _, _, _
  | _, _, _, .transp .., _, _, _ | _, _, _, .propExt .., _, _, _ | _, _, _, .proj .., _, _, _
  | _, _, _, .coind .., _, _, _ => by simp only [Term.WellPlaced]

theorem InstanceArgs.InBlock.wellPlaced (hd : sig'.Distinct) (hs : sig ⊆ sig')
    (hdecl : .typeDeclaration decl ∈ sig') (fresh : ∀ e ∈ sig, ∀ D ∈ decl.names, D ∉ e.names)
    (hν : ∀ i, i < decl.scope.length → positive i = true → i < decl.uniformScope.length)
    {E : Name} {head : Nat → Prop} :
    {Γ Δ : Scope} → {as : InstanceArgs k Γ decl.scope} → {Λ : Nesting α Γ} →
      {as' : InstanceArgs k Γ Δ} → as'.InBlock sig decl E as →
      (∀ (e : Scope.Entry) (x : Var Γ e), Λ x ≠ .plain →
        InstanceArgs.Positive (sig.MapsIn decl) head x as') →
      InstanceArgs.Carries decl positive as @Λ →
      as'.WellPlaced sig'.Declares decl.scope positive (Nest.marks decl.names f) @Λ
  | _, _, _, _, .nil, _, _, _ => by simp only [InstanceArgs.WellPlaced]
  | _, _, _, Λ, .snoc (e := e') as' B, h, hpos, hu => by
    simp only [InstanceArgs.InBlock] at h
    simp only [InstanceArgs.WellPlaced]
    refine ⟨Term.InBlock.wellPlaced hd hs hdecl fresh hν h.2.1 (fun e z hz => ?_)
      (hu.rename _ (fun _ x => Var.level_weakenN _ x) fun _ x => Nesting.liftN_weakenN _ @Λ x),
      InstanceArgs.InBlock.wellPlaced hd hs hdecl fresh hν h.2.2
        (fun e x hx => (hpos e x hx).snoc_inv.1) hu⟩
    obtain ⟨x, rfl, hx⟩ := Nesting.exists_of_liftN _ z hz
    exact (hpos e x hx).snoc_inv.2

end

theorem Telescope.InBlock.wellPlaced (hd : sig'.Distinct) (hs : sig ⊆ sig')
    (hdecl : .typeDeclaration decl ∈ sig') (fresh : ∀ e ∈ sig, ∀ D ∈ decl.names, D ∉ e.names)
    (hν : ∀ i, i < decl.scope.length → positive i = true → i < decl.uniformScope.length) :
    {Γ : Scope} → {ps : List Parameter} → {as : InstanceArgs k Γ decl.scope} →
      {Λ : Nesting α Γ} → {Θ : Telescope k Γ ps} → Θ.InBlock sig decl as →
      (∀ (e : Scope.Entry) (x : Var Γ e), Λ x ≠ .plain →
        Telescope.Positive (sig.MapsIn decl) x Θ) →
      InstanceArgs.Carries decl positive as @Λ →
      Θ.WellPlaced sig'.Declares decl.scope positive (Nest.marks decl.names f) @Λ
  | _, _, _, _, .nil, _, _, _ => trivial
  | _, _, _, _, .cons .., h, hpos, hu =>
    ⟨h.1.wellPlaced hd hs hdecl fresh hν (fun e x hx => (hpos e x hx).cons_inv.1) hu,
      Telescope.InBlock.wellPlaced hd hs hdecl fresh hν h.2 (fun e x hx => match x, hx with
        | .zero, hx => absurd rfl hx
        | .succ x, hx => (hpos e x hx).cons_inv.2) (hu.rename _ (fun _ _ => rfl) fun _ _ => rfl)⟩

theorem Destructors.InBlock.wellPlaced (hd : sig'.Distinct) (hs : sig ⊆ sig')
    (hdecl : .typeDeclaration decl ∈ sig') (fresh : ∀ e ∈ sig, ∀ D ∈ decl.names, D ∉ e.names)
    (hν : ∀ i, i < decl.scope.length → positive i = true → i < decl.uniformScope.length) :
    {Γ : Scope} → {ns : List Name} → {as : InstanceArgs k Γ decl.scope} →
      {Λ : Nesting α Γ} → {ds : Destructors k Γ ns} → ds.InBlock sig decl as →
      (∀ (e : Scope.Entry) (x : Var Γ e), Λ x ≠ .plain →
        Destructors.Positive (sig.MapsIn decl) x ds) →
      InstanceArgs.Carries decl positive as @Λ →
      ds.WellPlaced sig'.Declares decl.scope positive (Nest.marks decl.names f) @Λ
  | _, _, _, _, .nil, _, _, _ => trivial
  | _, _, _, Λ, .cons .., h, hpos, hu =>
    ⟨h.1.wellPlaced hd hs hdecl fresh hν (fun e z hz => by
        obtain ⟨x, rfl, hx⟩ := Nesting.exists_of_liftN _ z hz
        exact (hpos e x hx).cons_inv.2.1)
        (hu.rename _ (fun _ x => Var.level_weakenN _ x) fun _ x => Nesting.liftN_weakenN _ @Λ x),
      Destructors.InBlock.wellPlaced hd hs hdecl fresh hν (Λ := Nesting.lift @Λ) h.2
        (fun e x hx => match x, hx with
        | .zero, hx => absurd rfl hx
        | .succ x, hx => (hpos e x hx).cons_inv.2.2) (hu.rename _ (fun _ _ => rfl) fun _ _ => rfl)⟩

/-- A parameter at a level that leaves out the parameters that vary is uniform. -/
theorem TypeDeclaration.level_lt_uniform (decl : TypeDeclaration) {i : Nat}
    (h : i + decl.varying < decl.scope.length) : i < decl.uniformScope.length := by
  rw [Scope.length_extend] at h
  exact Nat.lt_of_add_lt_add_right h

theorem Nesting.positive_of_ofParameters {Γ : Scope} {positive : Nat → Bool} {e : Scope.Entry}
    (x : Var Γ e) (hx : Nesting.ofParameters positive x ≠ .plain) : positive x.level = true := by
  cases h : positive x.level with
  | true => rfl
  | false => simp [Nesting.ofParameters, Nesting.map, Nesting.ofPositive, h, Nest.map] at hx

/-- The positions of a well-formed signature are independent and placed.
RFC: `\mathsf{positions}_\Sigma` -/
theorem WfSig.positions {sig : Signature} (h : WfSig sig) : sig.Positions where
  data {_ _ T} hT I hI c hc := by
    obtain ⟨sig₁, hs, hdecl⟩ := h.wfTypeDeclaration hT.1
    have hd := (h.of_suffix ((List.suffix_cons _ _).trans hs)).distinct
    cases hdecl with
    | codata hb => exact absurd hT.2.1 (by simp [TypeDeclaration.dataTypes, hb])
    | data _ _ _ hΘ hp _ fresh hu =>
      have hc' := hΘ I hI _ hT.2.1 c hc
      exact ⟨hc'.independent (Nest.marks_eq_none _ _ _) (Nesting.ofParameters_isPlain _),
        (hc'.inBlock hd fresh).wellPlaced h.distinct (Signature.subset_of_cons_suffix hs) hT.1 fresh
          (fun i hi hy => TypeDeclaration.level_lt_uniform _ (hu T hT.2.1 i hi hy))
          (fun _ x hx => hp I hI T hT.2.1 x (Nesting.positive_of_ofParameters x hx) c hc)
          .identity⟩
  codata {_ _ T} hT I hI := by
    obtain ⟨sig₁, hs, hdecl⟩ := h.wfTypeDeclaration hT.1
    cases hdecl with
    | data hb => exact absurd hT.2.1 (by simp [TypeDeclaration.codataTypes, hb])
    | codata _ _ _ hds hp _ fresh hu =>
      have hd := hds I hI _ hT.2.1
      exact ⟨hd.independent (Nest.marks_eq_none _ _ _) (Nesting.ofParameters_isPlain _),
        Destructors.InBlock.wellPlaced (as := .identity _) h.distinct
          (Signature.subset_of_cons_suffix hs) hT.1 fresh
          (fun i hi hy => TypeDeclaration.level_lt_uniform _ (hu T hT.2.1 i hi hy))
          (hd.inBlock fresh)
          (fun _ x hx => hp I hI T hT.2.1 x (Nesting.positive_of_ofParameters x hx)) .identity⟩

end Sic.Core
