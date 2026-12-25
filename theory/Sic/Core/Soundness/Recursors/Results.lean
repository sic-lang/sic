module

public import Sic.Core.Meaning.Levels.Liftings
public import Sic.Core.Soundness.Recursors.Nested
public import Sic.Core.Soundness.Recursors.Nested.Premises
import Sic.Core.Lifting.Instantiation
import Sic.Core.Meaning.Judgments
import Sic.Core.Soundness.Closed
import Sic.Core.Soundness.Nesting.Positions
import Sic.Core.Soundness.Recursors.Nested.Equality
import Sic.Core.Soundness.Substitution

/-!
# Meaning of the Recursive Results of the Fields of a Constructor

This module states that the recursive results of the terms of the fields of a constructor, on two
sides, are equal arguments of the telescope of the recursive results, at the terms of the first
side, when the equality of the fields relates these terms.
The result of a recursive field is that of a term of a type of the block, which the relation at its
position makes equal.
The result of a field nested below a codata type is equal by the meaning of the recursive result of
a nested field, which `Sic/Core/Soundness/Recursors/Nested/Equality.lean` states.

ADE have no declared types, and no recursive results of this form.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {sig : Signature} {ι : Interpretation} {v : Lifting.Variables}

/-! ## Positions of the Fields

The types of the fields of two constructors hold, at each position, instances that a relation
relates, as the meaning of the fields tells of two equal arguments of the parameters. -/

/-- `held(E)[λ̄]` for the types `Ā₁` and `Ā₂` of fields one by one, at their nestings `λ̄`: each
pair holds at its positions instances that `E` relates. -/
def Terms.Positions (sig : Signature) (ι : Interpretation) (E : IndexRel (Term 0 []))
    (use : NestUse) : List (Nest Name) → Terms 0 [] → Terms 0 [] → Prop
  | ν :: ns, .cons A₁ As₁, .cons A₂ As₂ => (∃ κ, NestPos sig ι E use κ ν ν A₁ A₂) ∧
    Terms.Positions sig ι E use ns As₁ As₂
  | _, _, _ => True

/-- The positions of fields stay related when their types change up to the values of their levels,
as the relation does. -/
theorem Terms.Positions.levelEquiv (hd : sig.Distinct) {E : IndexRel (Term 0 [])} {use : NestUse}
    (hE : ∀ D A₁ A₂ A₁' A₂', E D A₁ A₂ → Term.LevelEquiv A₁ A₁' → Term.LevelEquiv A₂ A₂' →
      E D A₁' A₂') :
    {ns : List (Nest Name)} → {As₁ As₂ As₁' As₂' : Terms 0 []} →
      Terms.Positions sig ι E use ns As₁ As₂ → Terms.LevelEquiv As₁ As₁' →
      Terms.LevelEquiv As₂ As₂' → Terms.Positions sig ι E use ns As₁' As₂'
  | [], _, _, _, _, _, _, _ => trivial
  | _ :: _, _, _, _, _, _, .nil, _ => trivial
  | _ :: _, _, _, _, _, _, .cons _ _, .nil => trivial
  | _ :: _, _, _, _, _, hP, .cons h₁ hs₁, .cons h₂ hs₂ =>
    ⟨hP.1.imp fun _ h => h.levelEquiv hd hE (.refl _) h₁ h₂,
      Terms.Positions.levelEquiv hd hE hP.2 hs₁ hs₂⟩

/-- The types of a field hold related instances at its positions. -/
theorem Terms.Positions.get {E : IndexRel (Term 0 [])} {use : NestUse} :
    {ns : List (Nest Name)} → {As₁ As₂ : Terms 0 []} → Terms.Positions sig ι E use ns As₁ As₂ →
      ∀ {i : Nat} {ν : Nest Name} {A₁ A₂ : Term 0 []}, ns[i]? = some ν → As₁.get i = some A₁ →
        As₂.get i = some A₂ → ∃ κ, NestPos sig ι E use κ ν ν A₁ A₂
  | _ :: _, .cons _ _, .cons _ _, h, 0, _, _, _, hν, h₁, h₂ => by
    cases hν
    cases h₁
    cases h₂
    exact h.1
  | _ :: _, .cons _ _, .cons _ _, h, _ + 1, _, _, _, hν, h₁, h₂ => Terms.Positions.get h.2 hν h₁ h₂
  | [], _, _, _, _, _, _, _, hν, _, _ => nomatch hν
  | _ :: _, .nil, _, _, _, _, _, _, _, h₁, _ => nomatch h₁
  | _ :: _, .cons _ _, .nil, _, _, _, _, _, _, _, h₂ => nomatch h₂

/-- The meaning of the fields of two constructors relates the instances at the positions of their
types at equal terms of the fields, where the instances of the recursive fields are types of one
sort. -/
theorem ValidEqFields₀.positions {κ : Universe 0} {E P : IndexRel (Term 0 [])} :
    {ps : List Parameter} → {rs : Nat → Nest Name} → (ns : List (Nest Name)) →
      {Θ₁ Θ₂ : Telescope 0 [] ps} → {ts₁ ts₂ : Args 0 [] ps} →
      (∀ i, rs i = (ns[i]?).getD .plain) →
      (∀ i D, rs i = .direct D → ∀ A₁ A₂, P D A₁ A₂ →
        ∃ s k, A₁.IsTypeOfSort sig s k ∧ A₂.IsTypeOfSort sig s k) →
      {κs : List (Universe 0)} → ValidEqFields₀ sig ι κ E P rs Θ₁ Θ₂ κs →
      EqSubst sig ι (Context.empty.append Θ₁) ts₁.toSubst ts₂.toSubst →
      Terms.Positions sig ι P .field ns (Θ₁.typesAt ts₁) (Θ₂.typesAt ts₂)
  | [], _, ns, .nil, .nil, .nil, .nil, _, _, _, _, _ => by cases ns <;> trivial
  | _ :: _, _, [], .cons _ _ _ _, .cons _ _ _ _, .cons _ _, .cons _ _, _, _, _, _, _ => trivial
  | _ :: _, _, _ :: _, .cons _ _ _ _, .cons _ _ _ _, .cons _ _, .cons _ _, _, _, [], h, _ => by
    rw [ValidEqFields₀] at h
    exact h.elim
  | _ :: _, rs, ν :: ns, .cons _ _ A₁ Θ₁, .cons _ _ A₂ Θ₂, .cons t₁ ts₁, .cons t₂ ts₂, hrs, hdir,
      _ :: _, h, hts => by
    obtain ⟨ht, hts⟩ := EqSubst.args_cons_iff.1 hts
    have hr : rs 0 = ν := hrs 0
    have hrs' : ∀ i, rs (i + 1) = (ns[i]?).getD .plain := fun i => hrs (i + 1)
    have hdir' : ∀ i D, rs (i + 1) = .direct D → _ := fun i => hdir (i + 1)
    rw [ValidEqFields₀, hr] at h
    refine ⟨?_, ?_⟩
    · cases ν with
      | plain => exact ⟨_, .plain h.2.1⟩
      | direct D =>
        obtain ⟨s, k, h₁, h₂⟩ := hdir 0 D hr _ _ h.2.1
        have hk : (Level.ofNat (k := 0) k).closedValue = k := Level.value_ofNat _ k
        exact ⟨⟨s, .ofNat k⟩, .direct h.2.1 (hk.symm ▸ h₁) (hk.symm ▸ h₂)⟩
      | inst νs => exact ⟨_, h.2.2.2.2.1⟩
    · cases ν with
      | plain => exact ValidEqFields₀.positions ns hrs' hdir' (h.2.2.2 t₁ t₂ ht) hts
      | direct D => exact ValidEqFields₀.positions ns hrs' hdir' (h.2.2 t₁ t₂) hts
      | inst νs => exact ValidEqFields₀.positions ns hrs' hdir' (h.2.2.2.2.2.2 t₁ t₂) hts

/-- The types `Ā₁` and `Ā₂` of fields one by one, at their nestings `λ̄`, are instances of the same
declared types down to the positions of their nestings, at levels of the same values. -/
def Terms.SameHeads : List (Nest Name) → Terms 0 [] → Terms 0 [] → Prop
  | ν :: ns, .cons A₁ As₁, .cons A₂ As₂ => A₁.SameHeads Level.ListEquiv ν A₂ ∧
    Terms.SameHeads ns As₁ As₂
  | _, _, _ => True

/-- The types of the fields of a telescope, at two substitutions, at levels of the same values and
at any terms of the fields, are instances of the same declared types down to the positions of the
fields. -/
theorem Telescope.typesAt_sameHeads {l : Nat} (names : List Name) {L₁ L₂ : Fin l → Level 0}
    (hL : ∀ i, L₁ i ≈ L₂ i) : {Δ : Scope} → {ps : List Parameter} → (Θ : Telescope l Δ ps) →
      (θ₁ θ₂ : Subst 0 [] Δ) → (ts₁ ts₂ : Args 0 [] ps) →
      Terms.SameHeads (Θ.nest names) (((Θ.substLevels L₁).subst θ₁).typesAt ts₁)
        (((Θ.substLevels L₂).subst θ₂).typesAt ts₂)
  | _, [], .nil, _, _, _, _ => trivial
  | _, _ :: _, .cons _ _ A Θ, θ₁, θ₂, .cons t₁ ts₁, .cons t₂ ts₂ => by
    refine ⟨Term.sameHeads_subst _ L₁ L₂ (Level.ListEquiv.map_subst hL) θ₁ θ₂
      (ν := Nesting.plain) (fun _ _ => trivial) A, ?_⟩
    rw [Telescope.subst_lift_single_snoc, Telescope.subst_lift_single_snoc]
    exact Telescope.typesAt_sameHeads names hL Θ _ _ ts₁ ts₂

/-- The recursive results of the closed terms of the types of a block: a term over the arguments
that vary of their instances and the term. -/
abbrev ResultFamily (n : Nat) : Type :=
  Name → Term 0 ((Scope.extend [] (List.replicate n (⟨.zero, .zero⟩ : Parameter)).length).extend 1)

/-- A type lifted at a position that holds a type of the block is the motive of this type at the
arguments that vary of its instance. -/
theorem Term.Lifts.inv_direct {k : Nat} {Γ' Γ : Scope} {ρ : Lifting k Γ' Γ} {E : Name}
    {u : Term k Γ'} {A : Term k Γ} {A' : Term k Γ'} {m : Lifting.Result k}
    (h : Term.Lifts sig v ρ (.direct E) u A A' m) :
    ∃ (b : Lifting.BlockMotive k Γ' Γ) (Δ : Scope) (D : Name) (qs : List Quality)
      (ls : List (Level k)) (ps : List Grade) (as : InstanceArgs k Γ (Δ.extend b.varying)),
      ρ.block E = some b ∧ A = .inst D qs ls ps as ∧
        A' = b.motive.motiveAt ((as.varying b.varying).rename ρ.ren) u := by
  cases h with
  | block hb => exact ⟨_, _, _, _, _, _, _, hb, rfl, rfl⟩
  | inst _ _ hn => exact absurd rfl (hn E)

/-- The recursive results at a position that holds a type of the block of a recursor, whose lifting
gives the types of the block their motives, are equal when the result of the first term, at the
arguments that vary of its instance, is equal to the second one in the motive at them. -/
theorem ResultSoundAt.ofMotives_direct {names : List Name} {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} {nv : Nat}
    {Θ : Telescope 0 [] (List.replicate nv ⟨.zero, .zero⟩)} {Ξ : Scope}
    {asR : InstanceArgs 0 [] (Ξ.extend nv)} {l : Level 0} {χ : Grade} {Cs : Motives 0 []}
    {ρ₂ : Lifting 0 [] []} {φ₁ φ₂ : ResultFamily nv} {D : Name} {A₁ A₂ t₁ t₂ : Term 0 []}
    (H : ∀ C, Cs.get (names.idxOf D) =
        some ⟨(List.replicate nv (⟨.zero, .zero⟩ : Parameter)).length, C⟩ →
      ∀ (Δ : Scope) (F : Name) (qs₁ : List Quality) (ls₁ : List (Level 0)) (ps₁ : List Grade)
        (as₁ : InstanceArgs 0 [] (Δ.extend nv)), A₁ = .inst F qs₁ ls₁ ps₁ as₁ →
      ∀ e₂, Term.NestedResult sig v ρ₂ (.ofBlock φ₂) (.direct D) A₂ t₂ e₂ →
      IsType₀ sig ι (C.motiveAt (as₁.varying nv) t₁) →
      ValidEqTerm₀ sig ι ((φ₁ D).motiveAt (as₁.varying nv) t₁) e₂
        (C.motiveAt (as₁.varying nv) t₁)) :
    ResultSoundAt sig ι v (Lifting.ofMotives names qs ls ps Θ asR l χ Cs) ρ₂ (.ofBlock φ₁)
      (.ofBlock φ₂) (.direct D) A₁ A₂ t₁ t₂ := by
  intro e₁ e₂ A' m he₁ he₂ hL hty
  obtain ⟨Δ₁, F, qs₁, ls₁, ps₁, as₁, rfl, rfl⟩ := he₁.inv_direct
  obtain ⟨b, Δ₂, _, qs₂, ls₂, ps₂, as₂, hb, hA, rfl⟩ := hL.inv_direct
  obtain ⟨-, C, hC, rfl⟩ := Lifting.ofMotives_block_inv hb
  obtain ⟨hΔ, -, -, -, -, has⟩ := Term.inst.inj hA
  obtain rfl := Scope.extend_inj nv hΔ
  cases has
  have hid : (as₁.varying nv).rename (Lifting.ofMotives names qs ls ps Θ asR l χ Cs).ren =
      as₁.varying nv :=
    Args.rename_id_of (fun _ => rfl) _
  dsimp only at hty ⊢
  rw [hid] at hty ⊢
  exact H C hC Δ₁ F qs₁ ls₁ ps₁ as₁ rfl e₂ he₂ hty

/-! ## Equality of the Recursive Results

The telescope of the recursive results is in the scope of the fields, and each result is in the
scope of the results before it.
The statement is at a closed substitution of the scope of the fields, and at closed terms of the
results before, which the induction extends, result by result.
A result of a field whose nesting has a position is equal by the meaning of the recursive result of
a nested type, which `Sic/Core/Soundness/Recursors/Nested/Equality.lean` states, a recursive field
being nested at a position. -/

theorem EqSubst.resultTerms (hlifts : LiftingPremises sig ι)
    {E : IndexRel (Term 0 [])}
    (hE : ∀ D A₁ A₂ A₁' A₂', E D A₁ A₂ → Term.LevelEquiv A₁ A₁' → Term.LevelEquiv A₂ A₂' →
      E D A₁' A₂')
    {ρ₁ ρ₂ : Lifting 0 [] []} {nv : Nat} {φ₁ φ₂ : ResultFamily nv} {n : Nat} {s : Quality}
    (hρ : ρ₁.SameBlockResults ρ₂)
    (hblock : ∀ D b, ρ₁.block D = some b → ∃ b', ρ₂.block D = some b')
    {L : Name → NestLeaf} (hL : ∀ D, ResultLeaf sig ι v ρ₁ ρ₂ (.ofBlock φ₁) (.ofBlock φ₂) E D (L D))
    (hLc : ∀ D, LeafCongr sig ι (L D)) {Δ' Δ : Scope} {ρ : Lifting 0 Δ' Δ}
    {ns : List (Nest Name)} {ps : List Parameter} {As xs : Terms 0 Δ} {ps' : List Parameter}
    {R : Telescope 0 Δ' ps'} {πs : List Grade} (h : Terms.ResultTypes sig v ρ ns ps As xs R πs) :
    ∀ {θ : Subst 0 [] Δ} {θ' : Subst 0 [] Δ'}, Lifting.Substitutes θ θ' ρ ρ₁ →
      ∀ {ctx : Context 0 Δ'}, ValidCtx₀ sig ι (ctx.append R) → EqSubst sig ι ctx θ' θ' →
      ∀ {Θ : Telescope 0 [] ps} {ts₁ ts₂ : Args 0 [] ps} {As₂ : Terms 0 []}
        {rs₁ rs₂ : Args 0 [] ps'},
        As.subst θ = Θ.typesAt ts₁ → xs.subst θ = ts₁.terms →
        Terms.NestedRel sig ι n s L ns Θ ts₁.terms ts₂.terms →
        Terms.Positions sig ι E .field ns (Θ.typesAt ts₁) As₂ →
        Terms.SameHeads ns (Θ.typesAt ts₁) As₂ →
        Terms.ResultTerms sig v ρ₁ φ₁ ns ps (Θ.typesAt ts₁) ts₁.terms rs₁ →
        Terms.ResultTerms sig v ρ₂ φ₂ ns ps As₂ ts₂.terms rs₂ →
        EqSubst sig ι (Context.empty.append (R.subst θ')) rs₁.toSubst rs₂.toSubst := by
  have hid : ∀ {a} (y : Var [] a), ρ₁.ren y = y := fun y => nomatch y
  -- The result of a field whose nesting has a position, from the meaning of its recursive result.
  have step : ∀ {Δ' Δ : Scope} {ρ : Lifting 0 Δ' Δ} {ν : Nest Name} {A x : Term 0 Δ}
      {A' : Term 0 Δ'} {m : Lifting.Result 0} {θ : Subst 0 [] Δ} {θ' : Subst 0 [] Δ'},
      Term.Lifts sig v ρ ν (x.rename ρ.ren) A A' m → Lifting.Substitutes θ θ' ρ ρ₁ →
      ∀ {ctx : Context 0 Δ'}, ValidCtx₀ sig ι (ctx.var A') → EqSubst sig ι ctx θ' θ' →
      ∀ {A₂ t₂ e₁ e₂ : Term 0 []}, ν ≠ .plain →
      (∃ F, NestRel sig ι n (fun m _ => levelRel sig ι m) s (ν.map L) (A.subst θ) F ∧
        F (x.subst θ) t₂) →
      (∃ κ, NestPos sig ι E .field κ ν ν (A.subst θ) A₂) →
      (A.subst θ).SameHeads Level.ListEquiv ν A₂ →
      Term.NestedResult sig v ρ₁ (.ofBlock φ₁) ν (A.subst θ) (x.subst θ) e₁ →
      Term.NestedResult sig v ρ₂ (.ofBlock φ₂) ν A₂ t₂ e₂ →
      ValidEqTerm₀ sig ι e₁ e₂ (A'.subst θ') := by
    intro Δ' Δ ρ ν A x A' m θ θ' hA hs ctx hctx hθ' A₂ t₂ e₁ e₂ hν hN ⟨_, hP⟩ hh he₁ he₂
    obtain ⟨F, hF, hFt⟩ := hN
    have hL' := hA.subst hs
    rw [hs.subst_rename₀ x, Term.rename_id_of hid] at hL'
    have hty : IsType₀ sig ι (A'.subst θ') :=
      (((validCtx₀_var ctx A').1 hctx).2 θ' θ' hθ').isType
    have hS := NestRel.sound hlifts hF
      (Nest.map_rel₃ (r := fun a _ _ => LeafCongr sig ι a) (f := L) (g := L) (h := L) hLc ν) _ _ hFt
    exact hS.equal hE hρ
      (Nest.rel_map (r := ResultLeaf sig ι v ρ₁ ρ₂ (.ofBlock φ₁) (.ofBlock φ₂) E) (f := L) hL ν)
      hP nofun hh (Term.LevelEquiv.refl _) (Term.LevelEquiv.refl _) _ _ _ _ he₁ he₂ hL' hty
  induction h with
  | nil =>
    intro θ θ' _ ctx _ _ Θ ts₁ ts₂ As₂ rs₁ rs₂ _ _ _ _ _ _ _
    cases rs₁
    cases rs₂
    exact (EqSubst.empty_iff _ _).2 trivial
  | plain h ih =>
    intro θ θ' hs ctx hctx hθ' Θ ts₁ ts₂ As₂ rs₁ rs₂ hAs hxs hN hS hH hr₁ hr₂
    cases Θ with
    | cons q _ A₁ Θ =>
      cases ts₁ with
      | cons t₁ ts₁ =>
        cases ts₂ with
        | cons t₂ ts₂ =>
          rw [Terms.subst, Telescope.typesAt] at hAs
          rw [Terms.subst, Args.terms] at hxs
          injection hAs with _ hA hAs
          injection hxs with _ hx hxs
          subst hA hx
          rw [Telescope.typesAt, Args.terms] at hr₁
          rw [Args.terms] at hr₂
          obtain ⟨-, hN₂⟩ := hN
          cases hr₁ with
          | plain hr₁ =>
            cases hr₂ with
            | plain hr₂ =>
              exact ih hs hctx hθ' hAs hxs hN₂ hS.2 hH.2 hr₁ hr₂
  | @recursive _ _ ρ D _ p _ _ x _ _ b _ _ _ _ as R _ hD h ih =>
    intro θ θ' hs ctx hctx hθ' Θ ts₁ ts₂ As₂ rs₁ rs₂ hAs hxs hN hS hH hr₁ hr₂
    cases Θ with
    | cons q _ A₁ Θ =>
      cases ts₁ with
      | cons t₁ ts₁ =>
        cases ts₂ with
        | cons t₂ ts₂ =>
          rw [Terms.subst, Telescope.typesAt] at hAs
          rw [Terms.subst, Args.terms] at hxs
          injection hAs with _ hA hAs
          injection hxs with _ hx hxs
          subst hA hx
          rw [Telescope.typesAt, Args.terms] at hr₁
          rw [Args.terms] at hr₂
          obtain ⟨hN₁, hN₂⟩ := hN
          cases rs₁ with
          | cons e₁ rs₁ =>
            cases rs₂ with
            | cons e₂ rs₂ =>
              have hb₁ : ρ₁.block D = some (b.subst θ θ') := by rw [hs.block, hD]; rfl
              obtain ⟨b₂, hb₂⟩ := hblock D _ hb₁
              cases As₂ with
              | nil => cases hr₂
              | cons A₂ As₂ =>
              obtain ⟨hS₁, hS₂⟩ := hS
              obtain ⟨he₁, hr₁⟩ := hr₁.inv_direct hb₁
              obtain ⟨he₂, hr₂⟩ := hr₂.inv_direct hb₂
              have hctx' : ValidCtx₀ sig ι ((ctx.var _).append R) := hctx
              have he := step (.block (u := x.rename ρ.ren) (as := as) hD) hs
                (ValidCtx₀.append_left hctx') hθ' (fun h => nomatch h)
                (hN₁ (fun h => nomatch h)) hS₁ hH.1 he₁ he₂
              exact (EqSubst.args_cons_subst_iff θ').2 ⟨he,
                ih (hs.ofSnoc (e := .var) _) hctx'
                  ((EqSubst.var_iff ..).2 ⟨hθ', he.trans he.symm⟩) hAs hxs hN₂ hS₂ hH.2 hr₁ hr₂⟩
  | @nested _ _ ρ ms _ p _ _ _ x _ _ A' l R _ hA h ih =>
    intro θ θ' hs ctx hctx hθ' Θ ts₁ ts₂ As₂ rs₁ rs₂ hAs hxs hN hS hH hr₁ hr₂
    cases Θ with
    | cons q _ A₁ Θ =>
      cases ts₁ with
      | cons t₁ ts₁ =>
        cases ts₂ with
        | cons t₂ ts₂ =>
          rw [Terms.subst, Telescope.typesAt] at hAs
          rw [Terms.subst, Args.terms] at hxs
          injection hAs with _ hA hAs
          injection hxs with _ hx hxs
          subst hA hx
          rw [Telescope.typesAt, Args.terms] at hr₁
          rw [Args.terms] at hr₂
          obtain ⟨hN₁, hN₂⟩ := hN
          cases hr₁ with
          | nested he₁ hr₁ =>
            cases hr₂ with
            | nested he₂ hr₂ =>
              obtain ⟨hS₁, hS₂⟩ := hS
              have hctx' : ValidCtx₀ sig ι ((ctx.var A').append R) := hctx
              have he := step hA hs (ValidCtx₀.append_left hctx') hθ' (fun h => nomatch h)
                (hN₁ (fun h => nomatch h)) hS₁ hH.1 he₁ he₂
              exact (EqSubst.args_cons_subst_iff θ').2 ⟨he,
                ih (hs.ofSnoc (e := .var) _) hctx'
                  ((EqSubst.var_iff ..).2 ⟨hθ', he.trans he.symm⟩) hAs hxs hN₂ hS₂ hH.2 hr₁ hr₂⟩

/-! ## Recursive Results of a Constructor

The telescope of the recursive results of a constructor is that of its fields, at the instance and
at the terms of the constructor. -/

theorem Terms.subst_toSubst {ps : List Parameter} (ts : Args 0 [] ps) :
    (As : Terms 0 (Scope.extend [] ps.length)) → As.subst ts.toSubst = As.subst₀ ts.toSubst₀
  | .nil => rfl
  | .cons A As => by
    rw [Terms.subst, Terms.subst₀, Terms.subst_toSubst ts As, ← Term.instantiate_eq_subst,
      Term.instantiate_eq_subst₀]

theorem Telescope.types_subst_append {Γ : Scope} {ps : List Parameter} (σ : Subst 0 [] Γ)
    (Θ : Telescope 0 Γ ps) (ts : Args 0 [] ps) :
    Θ.types.subst (Subst.append σ ts.toSubst) = (Θ.subst σ).typesAt ts := by
  rw [← Terms.subst_subst_of (fun x => (Subst.append_eq_liftN σ ts.toSubst x).symm),
    ← Telescope.types_subst, Terms.subst_toSubst, Telescope.types_toSubst₀]

theorem Args.bound_terms_subst_append {Γ : Scope} {ps : List Parameter} (σ : Subst 0 [] Γ)
    (ts : Args 0 [] ps) :
    (Args.bound (Γ := Γ) ps).terms.subst (Subst.append σ ts.toSubst) = ts.terms := by
  rw [← Terms.subst_subst_of (fun x => (Subst.append_eq_liftN σ ts.toSubst x).symm),
    ← Args.terms_subst, Args.bound_subst, Terms.subst_toSubst, ← Args.terms_subst₀,
    Args.bound_toSubst₀]

theorem Lifting.Substitutes.appendArgs {Γ : Scope} {ρ : Lifting 0 Γ Γ} {ρ₁ : Lifting 0 [] []}
    {τ : Subst 0 [] Γ} (h : Lifting.Substitutes τ τ ρ ρ₁) {ps : List Parameter}
    (ts : Args 0 [] ps) :
    Lifting.Substitutes (Subst.append τ ts.toSubst) (Subst.append τ ts.toSubst)
      (ρ.liftN ps.length) ρ₁ :=
  have e : @Eq (Subst 0 [] (Γ.extend ps.length))
      (fun {a} x => (Subst.liftN ps.length τ x).subst (Subst.liftN a.params.length ts.toSubst))
      (Subst.append τ ts.toSubst) :=
    Subst.ext fun x => (Subst.append_eq_liftN τ ts.toSubst x).symm
  e ▸ (h.liftN ps.length).comp (Lifting.Substitutes.closedArgs ρ₁ ts)

theorem EqSubst.constructorResultTerms (hlifts : LiftingPremises sig ι)
    {E : IndexRel (Term 0 [])}
    (hE : ∀ D A₁ A₂ A₁' A₂', E D A₁ A₂ → Term.LevelEquiv A₁ A₁' → Term.LevelEquiv A₂ A₂' →
      E D A₁' A₂')
    {ρ₁ ρ₂ : Lifting 0 [] []} {nv : Nat} {φ₁ φ₂ : ResultFamily nv} {n : Nat} {s : Quality}
    (hρ : ρ₁.SameBlockResults ρ₂)
    (hblock : ∀ D b, ρ₁.block D = some b → ∃ b', ρ₂.block D = some b')
    {L : Name → NestLeaf} (hL : ∀ D, ResultLeaf sig ι v ρ₁ ρ₂ (.ofBlock φ₁) (.ofBlock φ₂) E D (L D))
    (hLc : ∀ D, LeafCongr sig ι (L D)) {j g k' : Nat} {Γ Ξ : Scope}
    {c : Constructor j g k' Ξ} {I : Instance j g} {names : List Name} {ls₁ ls₂ : Fin k' → Level 0}
    (hls : ∀ i, ls₁ i ≈ ls₂ i) {as₁ : InstanceArgs 0 Γ Ξ} {as₂ : InstanceArgs 0 [] Ξ}
    {ρ : Lifting 0 Γ Γ} {ps' : List Parameter} {R : Telescope 0 (Γ.extend (c.params I).length) ps'}
    {πs : List Grade} (h : Constructor.ResultTypes sig v c I names ls₁ as₁ ρ R πs)
    {τ : Subst 0 [] Γ}
    (hs : Lifting.Substitutes τ τ ρ ρ₁) {ctx : Context 0 Γ}
    (hctx : ValidCtx₀ sig ι ((ctx.append (c.fieldsAt I ls₁ as₁)).append R))
    {ts₁ ts₂ : Args 0 [] (c.params I)}
    (hθ : EqSubst sig ι (ctx.append (c.fieldsAt I ls₁ as₁)) (Subst.append τ ts₁.toSubst)
      (Subst.append τ ts₁.toSubst))
    (hN : Terms.NestedRel sig ι n s L ((c.fields I).nest names) (c.fieldsAt I ls₁ (as₁.subst τ))
      ts₁.terms ts₂.terms)
    (hP : Terms.Positions sig ι E .field ((c.fields I).nest names)
      ((c.fieldsAt I ls₁ (as₁.subst τ)).typesAt ts₁) ((c.fieldsAt I ls₂ as₂).typesAt ts₂))
    {rs₁ rs₂ : Args 0 [] ps'}
    (hr₁ : Constructor.ResultTerms sig v c I names ls₁ (as₁.subst τ) ρ₁ φ₁ ts₁ rs₁)
    (hr₂ : Constructor.ResultTerms sig v c I names ls₂ as₂ ρ₂ φ₂ ts₂ rs₂) :
    EqSubst sig ι (Context.empty.append (R.subst (Subst.append τ ts₁.toSubst))) rs₁.toSubst
      rs₂.toSubst :=
  EqSubst.resultTerms hlifts hE hρ hblock hL hLc h (hs.appendArgs ts₁) hctx hθ
    ((Telescope.types_subst_append τ _ ts₁).trans
      (congrArg (Telescope.typesAt · ts₁) (Constructor.fieldsAt_subst c I ls₁ as₁ τ)))
    (Args.bound_terms_subst_append τ ts₁) hN hP
    (Telescope.typesAt_sameHeads names hls (c.fields I) _ _ ts₁ ts₂) hr₁ hr₂

end Sic.Core
