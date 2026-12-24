module

public import Sic.Core.Lifting.Positivity
import Sic.Core.Lifting.Instantiation
import Sic.Core.Positivity.Arguments
import Sic.Core.Positivity.Substitution
import Sic.Core.Substitution.Nesting

/-!
# Motives Abstracted in a Lifting

This module proves that a lifting of annex 13 of RFC 36 whose motives of the types of the block are
those of another lifting, substituted, lifts a type to the lifting of this type by the other one,
substituted.
A nested destructor of a lifting holds the lifting itself below the lifting of another type: its
result is thus a type over a type variable that stands for the lifting itself, the lifting by a
variable as the motive of the type lifted, as the formation of a block requires.

The substitution changes the scope of the lifting only, and gives the variables of its renaming and
the motives of the variables lifted variables, since the type lifted does not hold the variables
that the motives of the block bring.
At a type variable, the lifting is strictly positive in it when the type is in the types of the
block.

ADE have no declared types, and no liftings.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {k : Nat} {sig : Signature} {v : Lifting.Variables}

/-! ## Liftings That Abstract the Motives of the Block -/

/-- The motive `b` of a type of a block in the scope `Δ'` substituted by `σ`, over the same
parameters and the same instance. -/
def Lifting.BlockMotive.substMotive {Γ' Δ' Γ : Scope} (σ : Subst k Γ' Δ')
    (b : Lifting.BlockMotive k Δ' Γ) : Lifting.BlockMotive k Γ' Γ :=
  ⟨b.varying, b.telescope, b.type, b.motive.subst (Subst.lift (Subst.liftN _ σ)), b.level,
    b.factor, b.ownership⟩

/-- The lifting `ρ₀` abstracts the motives of the types of the block of the lifting `ρ`, which are
those of `ρ₀` substituted by `σ`, and lifts the same variables, to the same motives. -/
structure Lifting.Abstracts {Γ' Δ' Γ : Scope} (σ : Subst k Γ' Δ') (ρ : Lifting k Γ' Γ)
    (ρ₀ : Lifting k Δ' Γ) : Prop where
  /-- The substitution gives the variables of the renaming of `ρ₀` those of `ρ`. -/
  ren : ∀ {a} (x : Var Γ a), σ (ρ₀.ren x) = Var.eta (ρ.ren x)
  /-- The liftings lift the same variables, and the substitution gives the motives of `ρ₀` those of
  `ρ`. -/
  motive : ∀ {a} (x : Var Γ a), (ρ.motive x = none ∧ ρ₀.motive x = none) ∨
    ∃ y y₀ m, ρ.motive x = some (y, m) ∧ ρ₀.motive x = some (y₀, m) ∧ σ y₀ = Var.eta y
  /-- The motives of the types of the block are those of `ρ₀`, substituted. -/
  block : ∀ D, ρ.block D = (ρ₀.block D).map (Lifting.BlockMotive.substMotive σ)

namespace Lifting.Abstracts

variable {Γ' Δ' Γ : Scope} {σ : Subst k Γ' Δ'} {ρ : Lifting k Γ' Γ} {ρ₀ : Lifting k Δ' Γ}

theorem weaken {e : Scope.Entry} (h : Lifting.Abstracts σ ρ ρ₀) :
    Lifting.Abstracts (Subst.lift (e := e) σ) ρ.weaken ρ₀.weaken where
  ren := fun x => by
    show (σ (ρ₀.ren x)).rename _ = _
    rw [h.ren x]
    exact Var.eta_rename Ren.weaken _
  motive := fun x => by
    rcases h.motive x with ⟨h₁, h₂⟩ | ⟨y, y₀, m, h₁, h₂, hy⟩
    · refine .inl ⟨?_, ?_⟩
      · show (ρ.motive x).map _ = none
        rw [h₁]
        rfl
      · show (ρ₀.motive x).map _ = none
        rw [h₂]
        rfl
    · refine .inr ⟨.succ y, .succ y₀, m, ?_, ?_, ?_⟩
      · show (ρ.motive x).map _ = _
        rw [h₁]
        rfl
      · show (ρ₀.motive x).map _ = _
        rw [h₂]
        rfl
      · show (σ y₀).rename _ = _
        rw [hy]
        exact Var.eta_rename Ren.weaken y
  block := fun D => by
    show (ρ.block D).map _ = ((ρ₀.block D).map _).map _
    rw [h.block D, Option.map_map, Option.map_map]
    refine congrArg (fun f => Option.map f (ρ₀.block D)) (funext fun b => ?_)
    exact Lifting.BlockMotive.mk_congr _ _ _ rfl rfl
      (Term.subst_rename_comm_of (Subst.liftN_rename_comm_of 1
        (Subst.liftN_rename_comm_of _ fun _ => rfl)) b.motive).symm

theorem lift {e : Scope.Entry} (h : Lifting.Abstracts σ ρ ρ₀) :
    Lifting.Abstracts (Subst.lift (e := e) σ) ρ.lift ρ₀.lift where
  ren := fun x =>
    match x with
    | .zero => rfl
    | .succ x => h.weaken.ren x
  motive := fun x =>
    match x with
    | .zero => .inl ⟨rfl, rfl⟩
    | .succ x => h.weaken.motive x
  block := fun D => by
    show (ρ.block D).map _ = ((ρ₀.block D).map _).map _
    rw [h.block D, Option.map_map, Option.map_map]
    refine congrArg (fun f => Option.map f (ρ₀.block D)) (funext fun b => ?_)
    exact Lifting.BlockMotive.mk_congr _ _ _ rfl rfl
      (Term.subst_rename_comm_of (Subst.liftN_rename_comm_of 1
        (Subst.liftN_rename_comm_of _ fun _ => rfl)) b.motive).symm

theorem liftN : (n : Nat) → {Γ' Δ' Γ : Scope} → {σ : Subst k Γ' Δ'} → {ρ : Lifting k Γ' Γ} →
    {ρ₀ : Lifting k Δ' Γ} → Lifting.Abstracts σ ρ ρ₀ →
      Lifting.Abstracts (Subst.liftN n σ) (ρ.liftN n) (ρ₀.liftN n)
  | 0, _, _, _, _, _, _, h => h
  | n + 1, _, _, _, _, _, _, h => liftN n h.lift

theorem subst_rename (h : Lifting.Abstracts σ ρ ρ₀) (n : Nat) (t : Term k (Γ.extend n)) :
    (t.rename (Ren.liftN n ρ₀.ren)).subst (Subst.liftN n σ) = t.rename (Ren.liftN n ρ.ren) :=
  (Term.subst_rename_of (fun _ => rfl) t).trans
    (Term.rename_eq_subst_of (fun x => (Subst.liftN_rename_of n h.ren x).trans
      (Subst.liftN_eta_of (α := ρ.ren) n (fun _ => rfl) x)) t).symm

theorem args_subst_rename (h : Lifting.Abstracts σ ρ ρ₀) {ps : List Parameter} (ts : Args k Γ ps) :
    (ts.rename ρ₀.ren).subst σ = ts.rename ρ.ren :=
  (Args.subst_rename_of h.ren ts).trans (Args.rename_eq_subst ρ.ren ts).symm

theorem avoids_of_isSome (h : Lifting.Abstracts σ ρ ρ₀) {a : Scope.Entry} (x : Var Γ a) :
    (ρ₀.motive x).isSome → (ρ.motive x).isSome := by
  rcases h.motive x with ⟨h₁, h₂⟩ | ⟨y, y₀, m, h₁, h₂, -⟩
  · rw [h₂]; nofun
  · rw [h₁]; exact fun _ => rfl

end Lifting.Abstracts

/-! ## The Motive of a Type Abstracted

A lifting that gives one type of the block a motive abstracts it by a type variable, over the
parameters that vary and a term of this type. -/

/-- The type variable `X` after the scope of the motive `b`, over the parameters of `b` followed by
the term lifted, as a motive in place of that of `b`. -/
def Lifting.BlockMotive.abstracted {Γ' Γ : Scope} (b : Lifting.BlockMotive k Γ' Γ) :
    Lifting.BlockMotive k (.family (List.replicate (b.varying + 1) ⟨.zero, .zero⟩) :: Γ') Γ where
  varying := b.varying
  telescope := b.telescope
  type := b.type
  motive := .var (.succ (Var.weakenN _ .zero))
    (((Args.bound (List.replicate b.varying ⟨.zero, .zero⟩)).rename Ren.weaken).snocVarying
      (.var₀ .zero))
  level := b.level
  factor := b.factor
  ownership := b.ownership

/-- The lifting `ρ` in the scope extended by a type variable, which it gives the type `D` alone, as
the motive in place of `b`. -/
def Lifting.abstracted {Γ' Γ : Scope} (ρ : Lifting k Γ' Γ) (D : Name)
    (b : Lifting.BlockMotive k Γ' Γ) :
    Lifting k (.family (List.replicate (b.varying + 1) ⟨.zero, .zero⟩) :: Γ') Γ :=
  { ρ.weaken with block := fun E => if E = D then some b.abstracted else none }

/-- The type variable abstracts the motive `b` when its abstraction `Y`, at the parameters of `b`
and at the term lifted, is this motive. -/
theorem Lifting.abstracts_abstracted {Γ' Γ : Scope} {ρ : Lifting k Γ' Γ} {D : Name}
    {b : Lifting.BlockMotive k Γ' Γ} (hb : ∀ E, ρ.block E = if E = D then some b else none)
    {Y : Term k (Γ'.extend (List.replicate (b.varying + 1) (⟨.zero, .zero⟩ : Parameter)).length)}
    (hY : (Y.rename (Ren.liftN _ fun x => .succ (Ren.weakenN _ x))).instantiate
      (((Args.bound (List.replicate b.varying ⟨.zero, .zero⟩)).rename Ren.weaken).snocVarying
        (.var₀ .zero)) = b.motive) :
    Lifting.Abstracts (Subst.snoc (e := .family (List.replicate (b.varying + 1) ⟨.zero, .zero⟩))
      (fun x => Var.eta x) Y) ρ (ρ.abstracted D b) where
  ren := fun _ => rfl
  motive := fun x => by
    cases h : ρ.motive x with
    | none =>
      refine .inl ⟨rfl, ?_⟩
      show (ρ.motive x).map _ = none
      rw [h]
      rfl
    | some y =>
      refine .inr ⟨y.1, .succ y.1, y.2, rfl, ?_, rfl⟩
      show (ρ.motive x).map _ = _
      rw [h]
      rfl
  block := fun E => by
    rw [hb]
    show _ = Option.map _ (if E = D then some b.abstracted else none)
    split
    · refine congrArg some (Lifting.BlockMotive.mk_congr _ _ _ rfl rfl ?_)
      refine Eq.trans hY.symm ?_
      show _ = Term.subst (Subst.lift (Subst.liftN _ _)) (Term.var (.succ (Var.weakenN _ .zero)) _)
      rw [Term.subst]
      refine congr (congrArg Term.instantiate ?_) ?_
      · refine Eq.trans ?_ (congrArg (Term.rename (Ren.liftN _ Ren.weaken))
          (Subst.liftN_weakenN _ (Subst.snoc (e := .family _) (fun x => Var.eta x) Y) .zero).symm)
        exact (Term.rename_rename_of (Ren.liftN_comp_of _ fun _ => rfl) Y).symm
      · rw [Args.snocVarying_subst]
        refine congr (congrArg Args.snocVarying ?_) (Term.var₀_zero_subst_lift _).symm
        refine Eq.trans ?_ (Args.subst_rename_of (fun _ => rfl) _).symm
        refine Eq.trans ?_ (Args.rename_subst_of (α := Ren.weaken) (fun _ => rfl) _)
        exact congrArg _ (Args.bound_subst _ _).symm
    · rfl

/-- The motive that is a type variable, renamed, at arguments and at a term, is this variable at
them. -/
theorem Lifting.BlockMotive.abstracted_motiveAt {Γ'' Γ' Γ : Scope} (b : Lifting.BlockMotive k Γ' Γ)
    (α : Ren Γ'' (.family (List.replicate (b.varying + 1) ⟨.zero, .zero⟩) :: Γ'))
    (bs : Args k Γ'' (List.replicate b.varying ⟨.zero, .zero⟩)) (u : Term k Γ'') :
    (b.abstracted.motive.rename (Ren.liftN 1 (Ren.liftN _ α))).motiveAt bs u =
      .var (α .zero) (bs.snocVarying u) := by
  refine (Term.instantiate_eq_subst₀ _ bs).trans ?_
  refine (Term.subst₀_subst₀_of (fun _ => rfl) _).trans ?_
  refine (Term.subst₀_rename_of (fun _ => rfl) _).trans ?_
  refine (Term.subst₀_var _ _ _).trans ?_
  have hX : bs.toSubst₀ (Ren.liftN _ α (Var.weakenN _ .zero)) = .var (α .zero) := by
    rw [Ren.liftN_weakenN, Args.toSubst₀_weakenN]
  refine (congrArg (fun w => Val.apply w _) hX).trans (congrArg (Term.var (α .zero)) ?_)
  refine (Args.snocVarying_subst₀ _ _ _).trans (congr (congrArg Args.snocVarying ?_) ?_)
  · refine (Args.subst₀_rename_of (α := Ren.weaken)
      (σ' := fun y => bs.toSubst₀ (Ren.liftN _ α y)) (fun _ => rfl) _).trans ?_
    rw [← Args.subst₀_rename_of (σ := bs.toSubst₀) (α := Ren.liftN _ α) (fun _ => rfl),
      Args.bound_rename, Args.bound_toSubst₀]
  · show (u.rename (Ren.weakenN _)).subst₀ bs.toSubst₀ = u
    refine (Term.subst₀_rename_of (α := Ren.weakenN _) (σ' := fun y => .var y)
      (fun y => Args.toSubst₀_weakenN bs y) u).trans ?_
    exact Term.subst₀_id u

/-- A type lifted by a lifting that gives a type of the block a type variable is strictly positive
in this variable, when the type that it lifts is so in the types of the block. -/
theorem Term.Lifts.positive_abstracted {marks marks' : Name → Nat → Prop}
    (hm : Lifting.Marks sig marks marks') {names : List Name} {Γ' Γ Γ₀ : Scope}
    {ρ : Lifting k Γ' Γ} {D : Name} {b : Lifting.BlockMotive k Γ' Γ} {θ : Subst k Γ Γ₀}
    (hθ : Subst.Neutral @θ) {B : Term k Γ₀} (hB : B.BlockPositive marks names)
    {u B' : Term k (.family (List.replicate (b.varying + 1) ⟨.zero, .zero⟩) :: Γ')}
    (hu : u.Avoids .zero) {m : Lifting.Result k}
    (h : Term.Lifts sig v (ρ.abstracted D b) (B.blockNest names) u (B.subst θ) B' m) :
    Term.Positive marks' .zero B' := by
  -- The type lifted occurs in no variable: a variable that it does not hold stands for one.
  let θ' : Subst k Γ (.var :: Γ₀) := Subst.snoc (e := .var) θ
    (.obs (Δ := []) D [] [] [] .nil (.sort ⟨.type, .zero⟩) D .nil)
  refine h.positive hm (Γ₀ := .var :: Γ₀) (θ := θ') (x := .zero) (B.rename Ren.weaken)
    (Term.blockNest_rename ..).symm (Term.subst_snoc_rename_weaken ..).symm ⟨fun z => ?_, ?_, ?_⟩
    ?_ hu (Term.blockPositive_rename.2 hB) (.absent ⟨B, rfl⟩)
  · exact Nat.ne_of_lt (Var.level_lt (ρ.ren z))
  · exact Subst.Neutral.snoc hθ (.obs ..)
  · intro _ _ z z' us w m _ hw hl
    obtain ⟨⟨w', _⟩, -, he⟩ := Option.map_eq_some_iff.1 hw
    cases he
    exact absurd hl (Nat.ne_of_lt (Var.level_lt w'))
  · intro E b' hb'
    have hb' : (if E = D then some b.abstracted else none) = some b' := hb'
    split at hb'
    · cases hb'
      intro _ α _ bs u hbs hu
      exact b.abstracted_motiveAt α bs u ▸ .var (.snocVarying hu hbs)
    · exact nomatch hb'

/-! ## Terms Lifted With Motives Abstracted -/

mutual

/-- The lifting of a type is its lifting with the motives of the block abstracted, substituted. -/
theorem Term.Lifts.abstract :
    {Γ' Δ' Γ : Scope} → {σ : Subst k Γ' Δ'} → {ρ : Lifting k Γ' Γ} → {ρ₀ : Lifting k Δ' Γ} →
      Lifting.Abstracts σ ρ ρ₀ → {n : Nest Name} → {u : Term k Γ'} → {u₀ : Term k Δ'} →
      {A : Term k Γ} → {A' : Term k Γ'} → {m : Lifting.Result k} → u₀.subst σ = u →
      Term.Lifts sig v ρ n u A A' m →
        ∃ A₀ : Term k Δ', A₀.subst σ = A' ∧ Term.Lifts sig v ρ₀ n u₀ A A₀ m
  | _, _, _, σ, ρ, ρ₀, h, _, _, u₀, _, _, _, hu, .var (x := x) (ts := ts) hx hts => by
    rcases h.motive x with ⟨h₁, -⟩ | ⟨y, y₀, m, h₁, h₂, hy⟩
    · exact nomatch h₁.symm.trans hx
    · cases h₁.symm.trans hx
      refine ⟨.var y₀ ((ts.rename ρ₀.ren).snoc u₀), ?_,
        .var h₂ fun z hz => hts z (h.avoids_of_isSome z hz)⟩
      rw [Term.subst, Args.subst_snoc, h.args_subst_rename, hu, hy, Var.eta_instantiate]
  | _, _, _, σ, ρ, ρ₀, h, _, _, u₀, _, _, _, hu, .block (as := as) hD => by
    rw [h.block] at hD
    obtain ⟨b, hD₀, rfl⟩ := Option.map_eq_some_iff.1 hD
    refine ⟨b.motive.motiveAt ((as.varying b.varying).rename ρ₀.ren) u₀, ?_, .block hD₀⟩
    rw [Term.motiveAt_subst, h.args_subst_rename, hu]
    rfl
  | _, _, _, σ, ρ, ρ₀, h, _, _, u₀, _, _, _, hu,
      .inst (as := as) hd hD hn hI hνs hasu has hv hvn hS hq hL hπ => by
    obtain ⟨as₀, rfl, has₀⟩ := InstanceArgs.Lifts.abstract h has
    refine ⟨_, ?_, .inst hd hD hn hI hνs hasu has₀ (fun z hz => hv z (h.avoids_of_isSome z hz))
      hvn hS hq hL (hπ.inst_congr ρ₀.withoutBlocks _ _ fun _ => rfl)⟩
    rw [Term.subst, InstanceArgs.withVarying_subst, Args.snocVarying_subst, h.args_subst_rename,
      hu]

/-- The lifting of the arguments of an instance is their lifting with the motives of the block
abstracted, substituted. -/
theorem InstanceArgs.Lifts.abstract :
    {Γ' Δ' Γ : Scope} → {σ : Subst k Γ' Δ'} → {ρ : Lifting k Γ' Γ} → {ρ₀ : Lifting k Δ' Γ} →
      Lifting.Abstracts σ ρ ρ₀ → {ns : List (Nest Name)} → {Δ : Scope} →
      {as : InstanceArgs k Γ Δ} → {S : List Nat} → {ms : List (Lifting.Result k)} → {Ξ : Scope} →
      {as' : InstanceArgs k Γ' Ξ} → InstanceArgs.Lifts sig v ρ ns as S ms as' →
        ∃ as₀ : InstanceArgs k Δ' Ξ, as₀.subst σ = as' ∧
          InstanceArgs.Lifts sig v ρ₀ ns as S ms as₀
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, .nil => ⟨.nil, rfl, .nil⟩
  | _, _, _, σ, ρ, ρ₀, h, _, _, _, _, _, _, _, .lifted (a := a) (B := B) has hB => by
    obtain ⟨as₀, rfl, has₀⟩ := InstanceArgs.Lifts.abstract h has
    obtain ⟨B₀, rfl, hB₀⟩ := Term.Lifts.abstract (h.liftN a.params.length).weaken
      (Term.var₀_zero_subst_lift _) hB
    refine ⟨_, ?_, .lifted has₀ hB₀⟩
    rw [InstanceArgs.subst, InstanceArgs.subst, Term.subst_extend_snoc,
      h.subst_rename a.params.length B]
  | _, _, _, σ, ρ, ρ₀, h, _, _, _, _, _, _, _, .absent (a := a) (B := B) has hB hn => by
    obtain ⟨as₀, rfl, has₀⟩ := InstanceArgs.Lifts.abstract h has
    refine ⟨_, ?_, .absent has₀
      (fun z hz => hB z ((h.liftN a.params.length).avoids_of_isSome z hz)) hn⟩
    rw [InstanceArgs.subst, h.subst_rename a.params.length B]

end

end Sic.Core
