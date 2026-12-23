module

public import Sic.Core.Lifting.MotivePositions
public import Sic.Core.Lifting.Neutral
public import Sic.Core.Positivity.Nesting
import Sic.Core.Lifting.Functionality
import Sic.Core.Lifting.Observations
import Sic.Core.Lifting.Strengthening
import Sic.Core.Positivity.Arguments
import Sic.Core.Positivity.Substitution
import Sic.Core.Substitution.Nesting
import Sic.Core.Substitution.Reflection

/-!
# Strict Positivity of the Liftings

This module states that the destructors of the lifting of a codata type are strictly positive in the
motive of each parameter in which the destructors of this type are, at marks that give each lifting
the motives of the parameters that the marks give the type lifted.
A motive occurs in the lifting only as the result of a destructor, at arguments in which no variable
lifted occurs, or as the argument of an instance of another lifting that follows the argument
lifted.
The declaration of a lifting, `TypeDeclaration.liftingType`, marks none of its parameters, so that
no type nests a position below a lifting at one of its motives.

ADE have no declared types, and no liftings.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {k : Nat} {sig : Signature} {v : Lifting.Variables}

/-! ## Motives in the Arguments of a Lifting

The motive of a variable lifted is applied to the arguments of this variable and to the term lifted,
and the motive of an argument lifted follows this argument. -/

theorem Args.Avoids.snoc {Γ : Scope} {e : Scope.Entry} {y : Var Γ e} {p : Parameter} {t : Term k Γ}
    (ht : t.Avoids y) : {ps : List Parameter} → {ts : Args k Γ ps} → ts.Avoids y →
      (ts.snoc (p := p) t).Avoids y := fun ⟨ts', hts⟩ => by
  obtain ⟨t', rfl⟩ := ht
  exact ⟨ts'.snoc t', by rw [Args.rename_snoc, hts]⟩

/-- A property of the terms in a variable holds of the motive that follows an argument lifted, in
the scope that the parameters of this motive extend. -/
theorem Scope.extend_snoc_transport
    {P : {Γ : Scope} → {e : Scope.Entry} → Var Γ e → Term k Γ → Prop} (p : Parameter)
    {e : Scope.Entry} :
    (ps : List Parameter) → {Γ : Scope} → (y : Var Γ e) →
      {B : Term k (.var :: Γ.extend ps.length)} → P (.succ (y.weakenN ps.length)) B →
        P (y.weakenN (ps ++ [p]).length) (Scope.extend_snoc Γ ps p ▸ B)
  | [], _, _, _, h => h
  | _ :: ps, Γ, y, _, h => Scope.extend_snoc_transport p ps (Γ := .var :: Γ) (.succ y) h

/-! ## Variables Lifted and Their Motives

The lifting of a destructor reads its result at the observations of the term lifted by the
destructors before it, which are neither lifted nor instances. -/

/-- `y` is the motive of the variable `x` alone, in the lifting `ρ` of the terms that the
substitution `θ` gives: `y` is no variable of the scope lifted, and `θ` gives each variable a
neutral abstraction, whose variable has the motive `y` for `x` only. -/
structure Lifting.MotiveOf {Γ' Γ Γ₀ : Scope} (ρ : Lifting k Γ' Γ) (θ : Subst k Γ Γ₀)
    {e e' : Scope.Entry} (x : Var Γ₀ e) (y : Var Γ' e') : Prop where
  /-- The motive is no variable of the scope lifted. -/
  ren : ∀ {a : Scope.Entry} (z : Var Γ a), (ρ.ren z).level ≠ y.level
  /-- The substitution gives no instance of a declared type. -/
  neutral : Subst.Neutral @θ
  /-- The variable that the substitution gives a variable has the motive `y` for `x` only. -/
  motive : ∀ {a b : Scope.Entry} (z : Var Γ₀ a) (z' : Var Γ b)
    (us : Args k (Γ.extend a.params.length) b.params) (w : Var Γ' b.motive) (m : Lifting.Result k),
    θ z = .var (z'.weakenN a.params.length) us → ρ.motive z' = some (w, m) →
      w.level = y.level → z.level = x.level

namespace Lifting.MotiveOf

variable {Γ' Γ Γ₀ : Scope} {ρ : Lifting k Γ' Γ} {θ : Subst k Γ Γ₀} {e e' : Scope.Entry}
  {x : Var Γ₀ e} {y : Var Γ' e'}

theorem lift (h : ρ.MotiveOf θ x y) {e₀ : Scope.Entry} :
    (ρ.lift (e := e₀)).MotiveOf (Subst.lift θ) (.succ x) (.succ y) where
  ren := fun z => by
    cases z with
    | zero => exact Nat.ne_of_gt y.level_lt
    | succ z => exact h.ren z
  neutral := Subst.Neutral.lift h.neutral
  motive := fun z z' us w m hz hm hl => by
    cases z with
    | zero =>
      obtain ⟨rfl, hv, -⟩ := Term.var.inj (show Term.var _ _ = _ from hz)
      cases Var.weakenN_inj _ (eq_of_heq hv)
      cases hm
    | succ z =>
      have hz : (θ z).rename (Ren.liftN _ Ren.weaken) = _ := hz
      have hn := h.neutral z
      generalize hu : θ z = u at hn hz
      cases hn with
      | obs => simp [Term.rename] at hz
      | var z₀ us₀ =>
        rw [Term.rename, Ren.liftN_weakenN] at hz
        obtain ⟨rfl, hv, -⟩ := Term.var.inj hz
        cases Var.weakenN_inj _ (eq_of_heq hv)
        obtain ⟨⟨w', m'⟩, hw', he⟩ := Option.map_eq_some_iff.1 hm
        cases he
        exact h.motive z z₀ us₀ w' _ hu hw' hl

theorem liftN : (n : Nat) → {Γ' Γ Γ₀ : Scope} → {ρ : Lifting k Γ' Γ} → {θ : Subst k Γ Γ₀} →
    {x : Var Γ₀ e} → {y : Var Γ' e'} → ρ.MotiveOf θ x y →
      (ρ.liftN n).MotiveOf (Subst.liftN n θ) (x.weakenN n) (y.weakenN n)
  | 0, _, _, _, _, _, _, _, h => h
  | n + 1, _, _, _, _, _, _, _, h => liftN n h.lift

theorem weaken (h : ρ.MotiveOf θ x y) {e₀ : Scope.Entry} :
    (ρ.weaken (e := e₀)).MotiveOf θ x (.succ y) where
  ren := h.ren
  neutral := h.neutral
  motive := fun z z' us w m hz hm hl => by
    obtain ⟨⟨w', m'⟩, hw', he⟩ := Option.map_eq_some_iff.1 hm
    cases he
    exact h.motive z z' us w' _ hz hw' hl

/-- The substitution may give one more variable an observation. -/
theorem snoc (h : ρ.MotiveOf θ x y) {e₀ : Scope.Entry} {u : Term k (Γ.extend e₀.params.length)}
    {Δ : Scope} {D : Name} {qs : List Quality} {ls : List (Level k)} {ps : List Grade}
    {as : InstanceArgs k (Γ.extend e₀.params.length) Δ} {t : Term k (Γ.extend e₀.params.length)}
    {d : Name} {bs : Terms k (Γ.extend e₀.params.length)} (hu : u = .obs D qs ls ps as t d bs) :
    ρ.MotiveOf (θ.snoc (e := e₀) u) (.succ x) y where
  ren := h.ren
  neutral := Subst.Neutral.snoc h.neutral (hu ▸ .obs ..)
  motive := fun z z' us w m hz hm hl => by
    cases z with
    | zero => exact nomatch hu.symm.trans hz
    | succ z => exact h.motive z z' us w m hz hm hl

theorem avoids (h : ρ.MotiveOf θ x y) (n : Nat) (B : Term k (Γ.extend n)) :
    (B.rename (Ren.liftN n ρ.ren)).Avoids (y.weakenN n) := by
  refine Term.avoids_rename (fun z => ?_) B
  have := (h.liftN n).ren z
  rwa [Lifting.liftN_ren] at this

/-- The abstraction that the substitution gives a variable, at arguments, is lifted as a variable,
at the motive `y` for `x` only. -/
theorem lifts_var (h : ρ.MotiveOf θ x y) {a : Scope.Entry} (z : Var Γ₀ a)
    {ts : Args k Γ a.params} {n : Nest Name} (hn : ∀ E, n ≠ .direct E) {u B' : Term k Γ'}
    {m : Lifting.Result k} (hu : u.Avoids y)
    (hB : Term.Lifts sig v ρ n u ((θ z).instantiate ts) B' m) :
    B'.Avoids y ∨ z.level = x.level ∧ ∃ us : Args k Γ' e'.params, B' = .var y us ∧ us.Avoids y := by
  rw [Term.instantiate_eq_subst₀] at hB
  have hz := h.neutral z
  generalize hw : θ z = w at hz hB
  cases hz with
  | obs => rw [Term.subst₀] at hB; cases hB
  | var z' us =>
    rw [Term.subst₀_var, Args.toSubst₀_weakenN] at hB
    generalize us.subst₀ ts.toSubst₀ = us' at hB
    have hB : Term.Lifts sig v ρ n u (.var z' us') B' m := hB
    cases hB with
    | @var _ _ _ _ _ _ y' _ _ hy _ =>
      have hus : ((us'.rename ρ.ren).snoc (p := Lifting.termParam) u).Avoids y :=
        (Args.avoids_rename h.ren us').snoc hu
      by_cases hl : y'.level = y.level
      · have he := Var.eq_of_level y' y hl
        cases he
        exact .inr ⟨h.motive z z' us y' _ hw hy rfl, _, rfl, hus⟩
      · exact .inl (.of_var hl hus)

theorem positive_var {marks marks' : Name → Nat → Prop} (h : ρ.MotiveOf θ x y)
    {a : Scope.Entry} (z : Var Γ₀ a) {ts : Args k Γ₀ a.params} {n : Nest Name}
    (hn : ∀ E, n ≠ .direct E) {u B' : Term k Γ'} {m : Lifting.Result k} (hu : u.Avoids y)
    (hB : Term.Lifts sig v ρ n u ((θ z).instantiate (ts.subst θ)) B' m) :
    ((Term.var z ts).Avoids x → B'.Avoids y) ∧
      (Term.Positive marks x (.var z ts) → Term.Positive marks' y B') := by
  rcases h.lifts_var z hn hu hB with hB' | ⟨hl, us, rfl, hus⟩
  · exact ⟨fun _ => hB', fun _ => .absent hB'⟩
  · refine ⟨fun hz => ?_, fun _ => .var hus⟩
    cases Var.eq_of_level z x hl
    exact absurd hz (Term.not_avoids_var x ts)

end Lifting.MotiveOf

/-! ## Types Lifted

The lifting of a type strictly positive in a variable is strictly positive in the motive of this
variable, and holds no motive of a variable that does not occur in the type. -/

/-- The marks `marks'` give each lifting of the signature the motives of the parameters that the
marks `marks` give the type lifted. -/
def Lifting.Marks (sig : Signature) (marks marks' : Name → Nat → Prop) : Prop :=
  ∀ (decl : TypeDeclaration) (D : Name) (S : List Nat) (ns : List Name)
    (body : decl.LiftingBody S ns), D ∈ decl.names →
      .typeDeclaration (decl.lifting D S ns body) ∈ sig →
        ∀ i ∈ S, marks D i → marks' (Lifting.name D S) (Lifting.motivePosition S i)

theorem InstanceArgs.Lifts.length_scope {Γ' Γ : Scope} {ρ : Lifting k Γ' Γ}
    {ns : List (Nest Name)} :
    {Δ : Scope} → {as : InstanceArgs k Γ Δ} → {S : List Nat} → {ms : List (Lifting.Result k)} →
      {Δ' : Scope} → {as' : InstanceArgs k Γ' Δ'} → InstanceArgs.Lifts sig v ρ ns as S ms as' →
        Δ'.length = Δ.length + S.length
  | _, _, _, _, _, _, .nil => rfl
  | _, _, _, _, _, _, .lifted has _ => by
    simp only [List.length_cons, List.length_append, List.length_nil, has.length_scope]
    omega
  | _, _, _, _, _, _, .absent has _ _ => by
    simp only [List.length_cons, has.length_scope]
    omega

mutual

theorem Term.Lifts.positive {marks marks' : Name → Nat → Prop}
    (hm : Lifting.Marks sig marks marks') :
    {Γ' Γ : Scope} → {ρ : Lifting k Γ' Γ} → {n : Nest Name} → {u : Term k Γ'} → {A : Term k Γ} →
      {B' : Term k Γ'} → {m : Lifting.Result k} → Term.Lifts sig v ρ n u A B' m → n = .plain →
      ∀ {Γ₀ : Scope} {θ : Subst k Γ Γ₀} {e e' : Scope.Entry} {x : Var Γ₀ e} {y : Var Γ' e'}
        (B : Term k Γ₀), A = B.subst θ → ρ.MotiveOf θ x y → u.Avoids y →
          (B.Avoids x → B'.Avoids y) ∧ (Term.Positive marks x B → Term.Positive marks' y B')
  | _, _, _, _, _, _, _, _, .var hx hts, hn => fun B hA hρ hu => by
    cases B with
    | var z ts =>
      rw [Term.subst] at hA
      exact hρ.positive_var z (by rw [hn]; nofun) hu
        (hA ▸ Term.Lifts.var (sig := sig) (v := v) hx hts)
    | _ => simp [Term.subst] at hA
  | _, _, _, _, _, _, _, _, .block _, hn => nomatch hn
  | _, _, _, _, _, _, _, _, .inst (decl := decl) (D := D) (S := S) (ns := ns) (body := body) h hD
      hn' hI hνs hasu has hv hvn hS hL hπ, hn => fun B hA hρ hu => by
    rename_i θ y
    cases B with
    | var z ts =>
      rw [Term.subst] at hA
      exact hρ.positive_var z hn' hu
        (hA ▸ Term.Lifts.inst h hD hn' hI hνs hasu has hv hvn hS hL hπ)
    | inst D₀ qs₀ ls₀ ps₀ as₀ =>
      rw [Term.subst] at hA
      obtain ⟨hΔ, hD₀, -, -, -, has₀⟩ := Term.inst.inj hA
      subst hΔ hD₀
      cases has₀
      have hvar := (Args.avoids_rename hρ.ren
        ((as₀.subst θ).varying decl.varying)).snocVarying hu
      have IH := has.positive hm (hνs.symm.trans (by rw [hn]; exact List.drop_nil))
        (hm decl D S ns body hD hL) (as₀.uniform decl.varying)
        (hasu.symm.trans (InstanceArgs.uniform_subst _ _ _)) hρ
      exact ⟨fun h => .of_inst ((IH.1 (h.inst_args.uniform _)).withVarying hvar),
        fun h => .inst ((IH.2 (h.inst_args.uniform _)).withVarying hvar)⟩
    | _ => simp [Term.subst] at hA

theorem InstanceArgs.Lifts.positive {marks marks' : Name → Nat → Prop}
    (hm : Lifting.Marks sig marks marks') {head head' : Nat → Prop} :
    {Γ' Γ : Scope} → {ρ : Lifting k Γ' Γ} → {ns : List (Nest Name)} → {Δ : Scope} →
      {as₀ : InstanceArgs k Γ Δ} → {S : List Nat} → {ms : List (Lifting.Result k)} →
      {Δ' : Scope} → {as' : InstanceArgs k Γ' Δ'} → InstanceArgs.Lifts sig v ρ ns as₀ S ms as' →
      ns = [] → (∀ i ∈ S, head i → head' (Lifting.motivePosition S i)) →
      ∀ {Γ₀ : Scope} {θ : Subst k Γ Γ₀} {e e' : Scope.Entry} {x : Var Γ₀ e} {y : Var Γ' e'}
        (as : InstanceArgs k Γ₀ Δ), as₀ = as.subst θ → ρ.MotiveOf θ x y →
          (as.Avoids x → as'.Avoids y) ∧
            (InstanceArgs.Positive marks head x as → InstanceArgs.Positive marks' head' y as')
  | _, _, _, _, _, _, _, _, _, _, .nil, _, _ => fun as hA _ => by
    cases as
    exact ⟨fun _ => ⟨.nil, by rw [InstanceArgs.rename]⟩, fun _ => .nil⟩
  | _, _, _, _, _, _, _, _, _, _, .lifted (Δ := Δ) (Δ' := Δ') (a := a) (S := S) has hB, hn, hh =>
    fun as hA hρ => by
    rename_i θ y
    cases as with
    | snoc as₁ B₁ =>
      rw [InstanceArgs.subst] at hA
      obtain ⟨has₁, hB₁⟩ := InstanceArgs.snoc.inj hA
      have IH := has.positive hm (by rw [hn]; rfl) (head := head) (head' := head')
        (fun i hi hhi => Lifting.motivePosition_append (Nat.le_of_lt (has.lt i hi)) ▸
          hh i (List.mem_append_left _ hi) hhi) as₁ has₁ hρ
      have IHB := hB.positive hm (by rw [hn]; rfl) B₁ hB₁ (hρ.liftN _).weaken
        (Term.Avoids.of_var (Nat.ne_of_gt (Var.level_lt (y.weakenN a.params.length))) ⟨.nil, rfl⟩)
      have hr := hρ.avoids a.params.length
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have h := h.of_snoc
        exact ((IH.1 h.1).snoc (hr _)).snoc (e' := a.motive)
          (Scope.extend_snoc_transport (P := fun y t => t.Avoids y) _ _ _ (IHB.1 h.2))
      · cases h with
        | positive hhd hA' hB' =>
          have hp : head' (Δ'.length + 1) := by
            have := hh Δ.length (List.mem_append_right _ (.head _)) hhd
            rwa [Lifting.motivePosition_append (Nat.le_refl _),
              Lifting.motivePosition_of_lt has.lt, ← has.length_scope] at this
          exact .positive (e' := a.motive) hp (.absent (IH.2 hA') (hr _))
            (Scope.extend_snoc_transport (P := fun y t => Term.Positive marks' y t) _ _ _
              (IHB.2 hB'))
        | absent hA' hB' =>
          exact .absent (e' := a.motive) (.absent (IH.2 hA') (hr _))
            (Scope.extend_snoc_transport (P := fun y t => t.Avoids y) _ _ _ (IHB.1 hB'))
  | _, _, _, _, _, _, _, _, _, _, .absent (a := a) has _ _, hn, hh => fun as hA hρ => by
    cases as with
    | snoc as₁ B₁ =>
      rw [InstanceArgs.subst] at hA
      obtain ⟨has₁, -⟩ := InstanceArgs.snoc.inj hA
      have IH := has.positive hm (by rw [hn]; rfl) hh as₁ has₁ hρ
      have hr := hρ.avoids a.params.length
      refine ⟨fun h => (IH.1 h.of_snoc.1).snoc (hr _), fun h => ?_⟩
      cases h with
      | positive _ hA' _ => exact .absent (IH.2 hA') (hr _)
      | absent hA' _ => exact .absent (IH.2 hA') (hr _)

end

/-! ## Motives of the Types of the Block

The lifting of a recursive destructor of a type is an instance of the lifting itself at the
parameters of the lifting, which is strictly positive in each motive at which the marks mark the
lifting. -/

/-- The motive `b` of a type of the block, at any arguments and at any term in which `y` does not
occur, is strictly positive in `y`, in any scope renamed that keeps `y` apart. -/
def Lifting.BlockMotive.PositiveAt (marks : Name → Nat → Prop) {Γ' Γ : Scope} {e : Scope.Entry}
    (y : Var Γ' e) (b : Lifting.BlockMotive k Γ' Γ) : Prop :=
  ∀ {Γ₂ : Scope} (α : Ren Γ₂ Γ'),
    (∀ {a : Scope.Entry} (z : Var Γ' a), (α z).level = (α y).level → z.level = y.level) →
      ∀ (bs : Args k Γ₂ (List.replicate b.varying ⟨.zero, .zero⟩)) (u : Term k Γ₂),
        bs.Avoids (α y) → u.Avoids (α y) →
          Term.Positive marks (α y) ((b.motive.rename (Ren.liftN 1 (Ren.liftN _ α))).motiveAt bs u)

theorem Lifting.BlockMotive.PositiveAt.weaken {marks : Name → Nat → Prop} {Γ' Γ : Scope}
    {e e₀ : Scope.Entry} {y : Var Γ' e} {b : Lifting.BlockMotive k Γ' Γ}
    (h : b.PositiveAt marks y) : (b.weaken (e := e₀)).PositiveAt marks (.succ y) := by
  intro Γ₂ α hα bs u hbs hu
  have := h (fun x => α (.succ x)) (fun z hz => hα (.succ z) hz) bs u hbs hu
  show Term.Positive marks _ (((b.motive.rename (Ren.liftN 1 (Ren.liftN _ Ren.weaken))).rename
    (Ren.liftN 1 (Ren.liftN _ α))).motiveAt bs u)
  rwa [Term.rename_rename_of (Ren.liftN_comp_of 1 (Ren.liftN_comp_of _ fun _ => rfl))]

/-- The lifting `ρ` gives each type of the block a motive that is strictly positive in `y`. -/
def Lifting.BlocksPositive (marks : Name → Nat → Prop) {Γ' Γ : Scope} (ρ : Lifting k Γ' Γ)
    {e : Scope.Entry} (y : Var Γ' e) : Prop :=
  ∀ E b, ρ.block E = some b → b.PositiveAt marks y

theorem Lifting.BlocksPositive.weaken {marks : Name → Nat → Prop} {Γ' Γ : Scope}
    {ρ : Lifting k Γ' Γ} {e e₀ : Scope.Entry} {y : Var Γ' e} (h : ρ.BlocksPositive marks y) :
    (ρ.weaken (e := e₀)).BlocksPositive marks (.succ y) := fun E b hb => by
  obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.1 hb
  exact Lifting.BlockMotive.PositiveAt.weaken (h E b' hb')

theorem Lifting.BlocksPositive.liftN {marks : Name → Nat → Prop} :
    (n : Nat) → {Γ' Γ : Scope} → {ρ : Lifting k Γ' Γ} → {e : Scope.Entry} → {y : Var Γ' e} →
      ρ.BlocksPositive marks y → (ρ.liftN n).BlocksPositive marks (y.weakenN n)
  | 0, _, _, _, _, _, h => h
  | n + 1, _, _, _, _, _, h => Lifting.BlocksPositive.liftN n fun E b hb => by
    obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.1 hb
    exact Lifting.BlockMotive.PositiveAt.weaken (h E b' hb')

/-- The lifting of a type of the block is strictly positive in a motive in which its motive is. -/
theorem Term.Lifts.positive_direct {marks : Name → Nat → Prop} {Γ' Γ : Scope} {ρ : Lifting k Γ' Γ}
    {E : Name} {u : Term k Γ'} {A : Term k Γ} {B' : Term k Γ'} {m : Lifting.Result k}
    {e : Scope.Entry} {y : Var Γ' e} (hρ : ρ.BlocksPositive marks y)
    (hr : ∀ {a : Scope.Entry} (z : Var Γ a), (ρ.ren z).level ≠ y.level) (hu : u.Avoids y)
    (h : Term.Lifts sig v ρ (.direct E) u A B' m) : Term.Positive marks y B' := by
  cases h with
  | @block _ _ _ _ _ _ _ _ _ b _ as hE =>
    have := hρ E b hE (fun x => x) (fun _ h => h) _ u
      (Args.avoids_rename hr (as.varying b.varying)) hu
    rwa [Term.rename_id_of (Ren.liftN_id_of 1 (Ren.liftN_id_of _ fun _ => rfl))] at this
  | inst _ _ hn => exact absurd rfl (hn E)

/-! ## Destructors Lifted -/

theorem Telescope.Avoids.scale (r : Grade) {Γ : Scope} {e : Scope.Entry} {y : Var Γ e}
    {ps : List Parameter} {Θ : Telescope k Γ ps} : Θ.Avoids y → (Θ.scale r).Avoids y
  | ⟨Θ', h⟩ => ⟨Θ'.scale r, by rw [h, Telescope.scale_rename]⟩

theorem Term.Positive.cast {marks : Name → Nat → Prop} {Γ : Scope} {e : Scope.Entry} {y : Var Γ e}
    {n m : Nat} (h : n = m) {B : Term k (Γ.extend n)} (hB : Term.Positive marks (y.weakenN n) B) :
    Term.Positive marks (y.weakenN m) (h ▸ B : Term k (Γ.extend m)) := by
  subst h
  exact hB

/-- The destructors lifted of destructors that are strictly positive in a variable, and whose
results hold a type of their block as a whole or not at all, are strictly positive in the motive of
this variable, when the motives of the types of the block are. -/
theorem Destructors.Lifts.positive {marks marks' : Name → Nat → Prop}
    (hm : Lifting.Marks sig marks marks') {Γ₀ : Scope} {κ : Universe k} {names : List Name}
    {o : Name → (ps : List Parameter) → Term k (Γ₀.extend ps.length)}
    (ho : ∀ d ps, ∃ (Δ : Scope) (D : Name) (qs : List Quality) (ls : List (Level k))
      (ps' : List Grade) (as : InstanceArgs k _ Δ) (t : Term k _) (bs : Terms k _),
        o d ps = .obs D qs ls ps' as t d bs) :
    {Γ' : Scope} → {ρ : Lifting k Γ' Γ₀} → {Ξ : Scope} → {θ : Subst k Γ₀ Ξ} → {ns : List Name} →
      {ds : Destructors k Ξ ns} → {ns' : List Name} → {ds' : Destructors k Γ' ns'} →
      Destructors.Lifts sig v κ names o ρ @θ ds ds' →
      (∀ ν ∈ ds.nest names, ν = .plain ∨ ∃ E, ν = .direct E) →
      ∀ {e e' : Scope.Entry} {x : Var Ξ e} {y : Var Γ' e'}, ρ.MotiveOf θ x y →
        ρ.BlocksPositive marks' y → Destructors.Positive marks x ds →
          Destructors.Positive marks' y ds'
  | _, _, _, _, _, _, _, _, .nil, _, _, _, _, _, _, _, _ => .nil
  | _, ρ, _, θ, _, _, _, _, .lifted (d := d) (ps := ps) (B := B) hB _ hds, hn, _, _,
      _, _, hρ, hb, h => by
    obtain ⟨-, hBx, hdx⟩ := h.cons_inv
    obtain ⟨_, _, _, _, _, _, _, _, hod⟩ := ho d ps
    refine .cons ((Telescope.avoids_rename hρ.ren _).scale _) (.cast _ ?_)
      (hds.positive hm ho (fun ν hν => hn ν (List.mem_cons_of_mem _ hν)) (hρ.snoc hod).weaken
        hb.weaken hdx)
    have hu := hρ.avoids ps.length (o d ps)
    rcases hn _ (List.mem_cons_self ..) with hp | ⟨E, hE⟩
    · exact (hB.positive hm hp B rfl (hρ.liftN _) hu).2 hBx
    · rw [show B.blockNest names = _ from hE] at hB
      exact hB.positive_direct (hb.liftN _) (hρ.liftN _).ren hu
  | _, ρ, _, θ, _, _, _, _, .absent (d := d) (ps := ps) _ _ hds, hn, _, _, _, _, hρ, hb, h => by
    obtain ⟨_, _, _, _, _, _, _, _, hod⟩ := ho d ps
    exact hds.positive hm ho (fun ν hν => hn ν (List.mem_cons_of_mem _ hν)) (hρ.snoc hod) hb
      h.cons_inv.2.2

/-- In the lifting of parameters, the variable at the position of the motive of a parameter is the
motive of this parameter alone. -/
theorem Lifting.base_motiveOf {S : List Nat} (hS : S.Nodup) (mv : Nat → Lifting.Result k)
    {Δ : Scope} {e e' : Scope.Entry} {x : Var Δ e} (hx : x.level ∈ S) {y : Var (Δ.lifted S) e'}
    (hy : y.level = Lifting.motivePosition S x.level) :
    (Lifting.base S mv Δ).MotiveOf (fun z => Var.eta z) x y where
  ren := fun z => by
    rw [Lifting.base_ren_level hS mv Δ z, hy]
    exact Lifting.position_ne_motivePosition hS hx
  neutral := fun z => .var z _
  motive := fun z z' us w m hz hm hl => by
    obtain ⟨rfl, hv, -⟩ := Term.var.inj (show Term.var _ _ = _ from hz)
    cases Var.weakenN_inj _ (eq_of_heq hv)
    obtain ⟨w', hw', hwl⟩ :=
      Lifting.base_motive_level hS mv Δ z (Lifting.base_motive_mem mv Δ z (hm ▸ rfl))
    cases hm.symm.trans hw'
    exact Lifting.motivePosition_inj (hwl.symm.trans (hl.trans hy))

/-! ## Liftings of Codata Types -/

/-- The motive that the lifting of a codata type gives this type, the lifting itself, is strictly
positive in each parameter at which the marks mark the lifting. -/
theorem TypeDeclaration.liftingBlock_positiveAt {marks : Name → Nat → Prop}
    (decl : TypeDeclaration) (D : Name) (S : List Nat)
    (I : Instance (decl.sorts + 1) (decl.liftingGrades S)) {e : Scope.Entry}
    {y : Var ((decl.uniformScope.lifted S).extend (decl.varying + 1)) e}
    (h : marks (Lifting.name D S) y.level) :
    (decl.liftingBlock D S I).PositiveAt marks y := by
  intro Γ₂ α hα bs u hbs hu
  refine (congrArg (Term.Positive marks (α y))
    (decl.liftingBound_motiveAt S α _ _ _ _ bs u)).mpr ?_
  exact .inst (((InstanceArgs.Positive.identity_rename _ α fun z hz => hα z hz ▸ h).uniform
    _).withVarying (hbs.snocVarying hu))

/-- The lifting of a codata type whose destructors are plain or recursive to this type is strictly
positive in the motive of each of its uniform parameters in which this type is strictly positive,
when the marks give this motive to the lifting itself and to the liftings that its destructors
hold. -/
theorem TypeDeclaration.Lifts.positive {marks marks' : Name → Nat → Prop}
    (hm : Lifting.Marks sig marks marks') {decl : TypeDeclaration} {D : Name} {S : List Nat}
    (hS : S.Nodup) {ns : List Name} {body : decl.LiftingBody S ns} (h : decl.Lifts sig D S body)
    (hdir : decl.DirectCodata D) {e : Scope.Entry} {x : Var decl.uniformScope e} (hx : x.level ∈ S)
    (hpos : ∀ T ∈ decl.codataTypes, T.name = D → ∀ I,
      Destructors.Positive marks (x.weakenN decl.varying) (T.body I))
    (hself : marks' (Lifting.name D S) (Lifting.motivePosition S x.level)) {e' : Scope.Entry}
    {y : Var ((decl.uniformScope.lifted S).extend (decl.varying + 1)) e'}
    (hy : y.level = Lifting.motivePosition S x.level)
    (I : Instance (decl.sorts + 1) (decl.liftingGrades S)) :
    Destructors.Positive marks' y (body I) := by
  obtain ⟨T, hT, hTn, hL⟩ := h
  obtain ⟨w, -, hw⟩ := Lifting.base_motive_level hS (decl.liftingMotive S I) decl.uniformScope x hx
  have hyw : (w.weakenN (decl.varying + 1)).level = y.level :=
    (Var.level_weakenN _ w).trans (hw.trans hy.symm)
  cases Var.eq_of_level _ y hyw
  have hb := (Lifting.base_motiveOf hS (decl.liftingMotive S I) hx hw).liftN (decl.varying + 1)
  refine (hL I).positive hm (fun d ps => ⟨_, _, _, _, _, _, _, _, rfl⟩) (fun ν hν => ?_)
    (x := x.weakenN decl.varying) ⟨hb.ren, InstanceArgs.identity_rename_neutral _, ?_⟩ ?_
    ((hpos T hT hTn _).substLevels _)
  · exact ((hdir T hT hTn _).substLevels _ ν hν).imp_right fun h => ⟨D, h⟩
  · intro a b z z' us w' m hz hm' hl
    have he : Subst.liftN (k := decl.levels + S.length) (decl.varying + 1) (fun z => Var.eta z)
        (Ren.weakenTop decl.varying z) = Var.eta (Ren.weakenTop decl.varying z) :=
      (Subst.liftN_eta_of _ (α := fun z => z) (fun _ => rfl) _).trans
        (by rw [Ren.liftN_id_of _ fun _ => rfl])
    have := hb.motive (Ren.weakenTop decl.varying z) z' us w' m
      (he.trans ((InstanceArgs.identity_rename_toSubst _ z).symm.trans hz)) hm' hl
    exact (Var.level_weakenTop _ z).symm.trans
      (this.trans ((Var.level_weakenN _ x).trans (Var.level_weakenN _ x).symm))
  · intro E b hE
    dsimp only [TypeDeclaration.liftingScope] at hE
    split at hE
    · cases hE
      exact decl.liftingBlock_positiveAt D S I (hy ▸ hself)
    · exact nomatch hE

end Sic.Core
