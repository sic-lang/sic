module

public import Sic.Core.Positivity
import Sic.Core.Substitution.Nesting

/-!
# Independence and Placement at Every Nesting

The positions of a signature are independent and placed at one nesting, `nest_{𝒟; Π}`, whose
positions are those of the types of a block and of the parameters in which a type is declared
strictly positive.
This module proves that they are then independent and placed at every nesting at the types of the
block whose variables have no more positions, whatever its positions hold: the casts read them at
the nestings of the arguments of an instance.

ADE have no declared types.
-/

@[expose] public section

namespace Sic.Core

variable {k : Nat} {α β : Type} {m : Name → Option α} {m' : Name → Option β}
  {declared : Name → Nat → Prop} {Δ₀ : Scope} {positive : Nat → Bool}

theorem Telescope.Independent.mono (hm : ∀ D, m' D = none → m D = none) :
    {Γ : Scope} → {Λ : Nesting α Γ} → {Λ' : Nesting β Γ} →
      (∀ (e : Scope.Entry) (x : Var Γ e), (Λ' x).isPlain = true → (Λ x).isPlain = true) →
      {ps : List Parameter} → {Θ : Telescope k Γ ps} → Θ.Independent m' @Λ' →
        Θ.Independent m @Λ
  | _, _, _, _, _, .nil, _ => trivial
  | _, _, _, h, _, .cons _ _ A _, hi =>
    ⟨fun hA => hi.1 fun hA' => hA (Nest.isPlain_iff.1
        (Term.nest_marks_isPlain_mono hm h A (Nest.isPlain_iff.2 hA'))),
      Telescope.Independent.mono hm (Nesting.lift_isPlain_mono h) hi.2⟩

theorem Destructors.Independent.mono (hm : ∀ D, m' D = none → m D = none) :
    {Γ : Scope} → {Λ : Nesting α Γ} → {Λ' : Nesting β Γ} →
      (∀ (e : Scope.Entry) (x : Var Γ e), (Λ' x).isPlain = true → (Λ x).isPlain = true) →
      {ns : List Name} → {ds : Destructors k Γ ns} → ds.Independent m' @Λ' →
        ds.Independent m @Λ
  | _, _, _, _, _, .nil, _ => trivial
  | _, _, _, h, _, .cons (ps := ps) _ _ _ _ _ B _ _ _, hi =>
    ⟨fun hB => hi.1 fun hB' => hB (Nest.isPlain_iff.1 (Term.nest_marks_isPlain_mono hm
        (Nesting.liftN_isPlain_mono ps.length h) B (Nest.isPlain_iff.2 hB'))),
      Destructors.Independent.mono hm (Nesting.lift_isPlain_mono h) hi.2⟩

mutual

/-- A type is placed at the marks of the same names and at nestings of the variables of which fewer
have positions. -/
theorem Term.WellPlaced.mono (hm : ∀ D, m' D = none ↔ m D = none) :
    {Γ : Scope} → {Λ : Nesting α Γ} → {Λ' : Nesting β Γ} →
      (∀ (e : Scope.Entry) (x : Var Γ e), (Λ' x).isPlain = true → (Λ x).isPlain = true) →
      {A : Term k Γ} → A.WellPlaced declared Δ₀ positive m' @Λ' →
        A.WellPlaced declared Δ₀ positive m @Λ
  | _, _, _, h, .inst D _ _ _ as, hA => by
    simp only [Term.WellPlaced] at hA ⊢
    cases hD : m D with
    | some _ =>
      cases hD' : m' D with
      | some _ => rwa [hD'] at hA
      | none => exact nomatch hD.symm.trans ((hm D).1 hD')
    | none =>
      rw [(hm D).2 hD] at hA
      refine ⟨fun e y hy => hA.1 e y fun hy' => hy ?_, InstanceArgs.WellPlaced.mono hm h hA.2⟩
      rw [InstanceArgs.ofArgs_nest] at hy' ⊢
      exact Nest.isPlain_iff.1 (Term.nest_marks_isPlain_mono (fun D => (hm D).1)
        (Nesting.liftN_isPlain_mono _ h) _ (Nest.isPlain_iff.2 hy'))
  | _, _, _, _, .var .., _ | _, _, _, _, .sort _, _ | _, _, _, _, .const .., _
  | _, _, _, _, .ctor .., _ | _, _, _, _, .recursor .., _ | _, _, _, _, .obs .., _
  | _, _, _, _, .corec .., _ | _, _, _, _, .equality .., _ | _, _, _, _, .refl .., _
  | _, _, _, _, .transp .., _ | _, _, _, _, .propExt .., _ | _, _, _, _, .proj .., _
  | _, _, _, _, .coind .., _ => by simp only [Term.WellPlaced]

theorem InstanceArgs.WellPlaced.mono (hm : ∀ D, m' D = none ↔ m D = none) :
    {Γ Δ : Scope} → {Λ : Nesting α Γ} → {Λ' : Nesting β Γ} →
      (∀ (e : Scope.Entry) (x : Var Γ e), (Λ' x).isPlain = true → (Λ x).isPlain = true) →
      {as : InstanceArgs k Γ Δ} → as.WellPlaced declared Δ₀ positive m' @Λ' →
        as.WellPlaced declared Δ₀ positive m @Λ
  | _, _, _, _, _, .nil, _ => by simp only [InstanceArgs.WellPlaced]
  | _, _, _, _, h, .snoc _ _, has => by
    simp only [InstanceArgs.WellPlaced] at has ⊢
    exact ⟨Term.WellPlaced.mono hm (Nesting.liftN_isPlain_mono _ h) has.1,
      InstanceArgs.WellPlaced.mono hm h has.2⟩

end

theorem Telescope.WellPlaced.mono (hm : ∀ D, m' D = none ↔ m D = none) :
    {Γ : Scope} → {Λ : Nesting α Γ} → {Λ' : Nesting β Γ} →
      (∀ (e : Scope.Entry) (x : Var Γ e), (Λ' x).isPlain = true → (Λ x).isPlain = true) →
      {ps : List Parameter} → {Θ : Telescope k Γ ps} →
      Θ.WellPlaced declared Δ₀ positive m' @Λ' → Θ.WellPlaced declared Δ₀ positive m @Λ
  | _, _, _, _, _, .nil, _ => trivial
  | _, _, _, h, _, .cons .., hΘ =>
    ⟨hΘ.1.mono hm h, Telescope.WellPlaced.mono hm (Nesting.lift_isPlain_mono h) hΘ.2⟩

theorem Destructors.WellPlaced.mono (hm : ∀ D, m' D = none ↔ m D = none) :
    {Γ : Scope} → {Λ : Nesting α Γ} → {Λ' : Nesting β Γ} →
      (∀ (e : Scope.Entry) (x : Var Γ e), (Λ' x).isPlain = true → (Λ x).isPlain = true) →
      {ns : List Name} → {ds : Destructors k Γ ns} →
      ds.WellPlaced declared Δ₀ positive m' @Λ' → ds.WellPlaced declared Δ₀ positive m @Λ
  | _, _, _, _, _, .nil, _ => trivial
  | _, _, _, h, _, .cons .., hds =>
    ⟨hds.1.mono hm (Nesting.liftN_isPlain_mono _ h),
      Destructors.WellPlaced.mono hm (Nesting.lift_isPlain_mono h) hds.2⟩

/-! ## Positions of a Signature

The nestings of the parameters of a type at which its fields and its destructors are independent and
placed have no position where the type does not declare that it is strictly positive. -/

/-- The nestings `Λ` of the parameters have no position out of the parameters of `nest_{𝒟; Π}`. -/
theorem Nesting.isPlain_of_ofParameters {Γ : Scope} {Λ : Nesting α Γ}
    (hΛ : ∀ {e : Scope.Entry} (x : Var Γ e), positive x.level = false → Λ x = .plain)
    (e : Scope.Entry) (x : Var Γ e) (hx : (Nesting.ofParameters positive x).isPlain = true) :
    (Λ x).isPlain = true := by
  cases h : positive x.level with
  | false => rw [hΛ x h]; rfl
  | true =>
    simp [Nesting.ofParameters, Nesting.map, Nesting.ofPositive, h, Nest.map, Nest.isPlain] at hx

section Positions

variable {sig : Signature} (hp : sig.Positions) {decl : TypeDeclaration} {D : Name}
  {I : Instance decl.sorts decl.grades} (f : Name → α) {Λ : Nesting α decl.scope}
include hp

/-- The fields of a data type are independent and placed at every nesting. -/
theorem Signature.Positions.fields
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} (hT : sig.HasDataType D decl T)
    (hI : decl.constraint I) {c : Constructor decl.sorts decl.grades decl.levels decl.scope}
    (hc : c ∈ T.constructors)
    (hΛ : ∀ {e : Scope.Entry} (x : Var decl.scope e), T.positive x.level = false → Λ x = .plain) :
    (c.fields I).Independent (Nest.marks decl.names f) @Λ ∧
      (c.fields I).WellPlaced sig.Declares decl.scope T.positive (Nest.marks decl.names f) @Λ :=
  have h := hp.data hT I hI c hc
  ⟨h.1.mono (Nest.marks_eq_none _ _ _) (Nesting.isPlain_of_ofParameters hΛ),
    h.2.mono (fun D => ⟨Nest.marks_eq_none _ _ _ D, Nest.marks_eq_none _ _ _ D⟩)
      (Nesting.isPlain_of_ofParameters hΛ)⟩

/-- The destructors of a codata type are independent and placed at every nesting. -/
theorem Signature.Positions.destructors
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} (hT : sig.HasCodataType D decl T)
    (hI : decl.constraint I)
    (hΛ : ∀ {e : Scope.Entry} (x : Var decl.scope e), T.positive x.level = false → Λ x = .plain) :
    (T.body I).Independent (Nest.marks decl.names f) @Λ ∧
      (T.body I).WellPlaced sig.Declares decl.scope T.positive (Nest.marks decl.names f) @Λ :=
  have h := hp.codata hT I hI
  ⟨h.1.mono (Nest.marks_eq_none _ _ _) (Nesting.isPlain_of_ofParameters hΛ),
    h.2.mono (fun D => ⟨Nest.marks_eq_none _ _ _ D, Nest.marks_eq_none _ _ _ D⟩)
      (Nesting.isPlain_of_ofParameters hΛ)⟩

end Positions

end Sic.Core
