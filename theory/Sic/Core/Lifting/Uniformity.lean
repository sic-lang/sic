module

public import Sic.Core.Lifting.Conditions
public import Sic.Core.Lifting.Relabeling
import Sic.Core.Lifting.Functionality
import Sic.Core.Lifting.MotivePositions
import Sic.Core.Lifting.Observations
import Sic.Core.Lifting.Strengthening
import Sic.Core.Positivity.Substitution
import Sic.Core.Syntax.Signature
import Sic.Core.Syntax.Terms

/-!
# Uniformity of the Liftings

This module proves that the lifting of a codata type whose destructors are uniform over the
instances of its declaration has uniform destructors too.
At two instances, the destructors of the type are lifted by two derivations of the lifting, whose
sources have the same outlines.
An induction on these derivations gives their results the same outlines, since the two liftings of
the scope rename the variables to the same levels and give them motives of the same levels, and the
motive of the type is its lifting at both.
The numbers of arguments of the destructors count: the motives of a result are under the arguments
of its destructor, and the level of the variable that each of them binds depends on their number.

ADE have no declared types, and no liftings.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {k : Nat}

/-! ## Levels of the Variables of a Lifting -/

/-- The lifting `ρ` of a scope renames the variables to the levels that `g` gives, and gives motives
of the levels that `h` gives. -/
structure Lifting.Relabels {Γ' Γ : Scope} (ρ : Lifting k Γ' Γ) (g h : Nat → Option Nat) :
    Prop where
  /-- The variables have the levels that `g` gives. -/
  ren : Ren.Relabels ρ.ren g
  /-- The motives have the levels that `h` gives. -/
  motive : ∀ {e : Scope.Entry} (x : Var Γ e), (ρ.motive x).map (·.1.level) = h x.level
  /-- The variables lifted are variables of the scope. -/
  motive_lt : ∀ l, (h l).isSome = true → l < Γ.length

theorem Lifting.Relabels.lift {Γ' Γ : Scope} {e : Scope.Entry} {ρ : Lifting k Γ' Γ}
    {g h : Nat → Option Nat} (hρ : ρ.Relabels g h) : (ρ.lift (e := e)).Relabels g h where
  ren := hρ.ren.lift
  motive := fun x => by
    cases x with
    | zero =>
      show none = h Γ.length
      cases hl : h Γ.length with
      | none => rfl
      | some _ => exact absurd (hρ.motive_lt _ (by rw [hl]; rfl)) (Nat.lt_irrefl _)
    | succ x =>
      show ((ρ.motive x).map _).map _ = h x.level
      rw [Option.map_map, ← hρ.motive x]
      rfl
  motive_lt := fun l hl => Nat.lt_succ_of_lt (hρ.motive_lt l hl)

theorem Lifting.Relabels.liftN {g h : Nat → Option Nat} : (n : Nat) → {Γ' Γ : Scope} →
    {ρ : Lifting k Γ' Γ} → ρ.Relabels g h → (ρ.liftN n).Relabels g h
  | 0, _, _, _, hρ => hρ
  | n + 1, _, _, _, hρ => Lifting.Relabels.liftN n hρ.lift

theorem Lifting.Relabels.weaken {Γ' Γ : Scope} {e : Scope.Entry} {ρ : Lifting k Γ' Γ}
    {g h : Nat → Option Nat} (hρ : ρ.Relabels g h) :
    (ρ.weaken (e := e)).Relabels (Outline.shift Γ.length (Γ'.length + 1) g) h where
  ren := hρ.ren.weaken
  motive := fun x => by
    show ((ρ.motive x).map _).map _ = h x.level
    rw [Option.map_map, ← hρ.motive x]
    rfl
  motive_lt := hρ.motive_lt

theorem Lifting.Relabels.at {Γ' Γ : Scope} {ρ : Lifting k Γ' Γ} {g h : Nat → Option Nat}
    (hρ : ρ.Relabels g h) : Nesting.At ρ.nesting fun l => (h l).isSome where
  isPlain := fun x => by
    show (if (ρ.motive x).isSome then _ else _ : Nest Unit).isPlain = _
    rw [← hρ.motive x, Option.isSome_map]
    cases (ρ.motive x).isSome <;> rfl
  lt := hρ.motive_lt

/-- Whether a lifting lifts a type is read on the outline of the type. -/
theorem Lifting.Relabels.unlifted_iff {Γ' Γ : Scope} {ρ : Lifting k Γ' Γ} {g h : Nat → Option Nat}
    (hρ : ρ.Relabels g h) (A : Term k Γ) :
    A.Unlifted ρ ↔ A.outline.isPlain [] (fun l => (h l).isSome) = true := by
  rw [← Term.isPlain_nest (mark := fun _ => none) (by simp) hρ.at A]
  exact Nest.isPlain_iff.symm

theorem Lifting.Relabels.base (S : List Nat) (mv : Nat → Lifting.Result k) (Δ : Scope) :
    (Lifting.base S mv Δ).Relabels
      (Outline.shift Δ.length (Δ.lifted S).length fun l => some (l + Lifting.motivesBefore S l))
      (fun l => if l ∈ S ∧ l < Δ.length then some (Lifting.motivePosition S l) else none) where
  ren :=
    { var := fun x => by
        rw [Outline.shift, ite_eq_left x.level_lt, Lifting.base_ren_level]
      bound := fun n => by
        rw [Outline.shift, ite_eq_right (by omega)]
        congr 1
        omega }
  motive := fun x => by
    by_cases h : x.level ∈ S
    · obtain ⟨w, hw, hl⟩ := Lifting.base_motive_level mv Δ x h
      rw [hw, ite_eq_left ⟨h, x.level_lt⟩, Option.map_some, hl]
    · rw [ite_eq_right fun h' => h h'.1]
      cases hm : (Lifting.base S mv Δ).motive x with
      | none => rfl
      | some _ => exact absurd (Lifting.base_motive_mem mv Δ x (by rw [hm]; rfl)) h
  motive_lt := fun l hl => by
    split at hl
    · rename_i h; exact h.2
    · cases hl

/-! ## Motive of the Type Lifted -/

/-- The motives of the types of the block that `ρ` gives are the lifting of the type `F`, renamed by
a renaming that keeps the levels of its parameters. -/
def Lifting.OwnBlock (decl : TypeDeclaration) (F : Name) (S : List Nat)
    (I : Instance (decl.sorts + 1) (decl.liftingGrades S)) {Γ' Γ : Scope}
    (ρ : Lifting (decl.levels + S.length) Γ' Γ) : Prop :=
  ∀ E b, ρ.block E = some b →
    ∃ β : Ren Γ' ((decl.uniformScope.lifted S).extend (decl.varying + 1)),
      Ren.Relabels β (Outline.shift ((decl.uniformScope.lifted S).extend
        (decl.varying + 1)).length Γ'.length some) ∧
      ∃ tel ty l π χ, b = ⟨decl.varying, tel, ty, (decl.liftingBlock F S I).motive.rename
        (Ren.liftN 1 (Ren.liftN _ β)), l, π, χ⟩

variable {decl : TypeDeclaration} {F : Name} {S : List Nat}
  {I J : Instance (decl.sorts + 1) (decl.liftingGrades S)}

theorem Ren.Relabels.weaken_shift {Γ Δ : Scope} {e : Scope.Entry} {β : Ren Γ Δ}
    (h : Ren.Relabels β (Outline.shift Δ.length Γ.length some)) :
    Ren.Relabels (fun {_} x => Var.succ (e' := e) (β x))
      (Outline.shift Δ.length (e :: Γ).length some) := by
  have := h.weaken (e₀ := e)
  have he : Outline.shift Δ.length (Γ.length + 1) (Outline.shift Δ.length Γ.length some) =
      Outline.shift Δ.length (e :: Γ).length some := by
    funext l
    unfold Outline.shift
    split <;> rfl
  rwa [he] at this

theorem Lifting.OwnBlock.weaken {Γ' Γ : Scope} {e : Scope.Entry}
    {ρ : Lifting (decl.levels + S.length) Γ' Γ} (h : ρ.OwnBlock decl F S I) :
    (ρ.weaken (e := e)).OwnBlock decl F S I := fun E b hb => by
  obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.1 hb
  obtain ⟨β, hβ, tel, ty, l, π, χ, rfl⟩ := h E b' hb'
  exact ⟨_, hβ.weaken_shift, _, _, _, _, _, Lifting.BlockMotive.mk_congr _ _ _ rfl rfl
    (Term.rename_rename_of (Ren.liftN_comp_of 1 (Ren.liftN_comp_of _ fun _ => rfl)) _)⟩

theorem Lifting.OwnBlock.lift {Γ' Γ : Scope} {e : Scope.Entry}
    {ρ : Lifting (decl.levels + S.length) Γ' Γ} (h : ρ.OwnBlock decl F S I) :
    (ρ.lift (e := e)).OwnBlock decl F S I := fun E b hb => by
  obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.1 hb
  obtain ⟨β, hβ, tel, ty, l, π, χ, rfl⟩ := h E b' hb'
  exact ⟨_, hβ.weaken_shift, _, _, _, _, _, Lifting.BlockMotive.mk_congr _ _ _ rfl rfl
    (Term.rename_rename_of (Ren.liftN_comp_of 1 (Ren.liftN_comp_of _ fun _ => rfl)) _)⟩

theorem Lifting.OwnBlock.liftN : (n : Nat) → {Γ' Γ : Scope} →
    {ρ : Lifting (decl.levels + S.length) Γ' Γ} → ρ.OwnBlock decl F S I →
      (ρ.liftN n).OwnBlock decl F S I
  | 0, _, _, _, h => h
  | n + 1, _, _, _, h => Lifting.OwnBlock.liftN n h.lift

theorem Args.outline_snoc {Γ : Scope} {p : Parameter} : {ps : List Parameter} →
    (ts : Args k Γ ps) → (t : Term k Γ) → (ts.snoc (p := p) t).outline = ts.outline ++ [t.outline]
  | [], .nil, _ => rfl
  | _ :: _, .cons _ ts, t => congrArg (_ :: ·) (Args.outline_snoc ts t)

/-- The motive of the type lifted at arguments is an instance of the lifting of this type. -/
theorem Lifting.OwnBlock.outline_motiveAt {Γ' Γ : Scope}
    {ρ : Lifting (decl.levels + S.length) Γ' Γ} (h : ρ.OwnBlock decl F S I) {E : Name}
    {b : Lifting.BlockMotive (decl.levels + S.length) Γ' Γ} (hb : ρ.block E = some b)
    (bs : Args (decl.levels + S.length) Γ' (List.replicate b.varying ⟨.zero, .zero⟩))
    (u : Term (decl.levels + S.length) Γ') :
    b.varying = decl.varying ∧ (b.motive.motiveAt bs u).outline =
      .inst (Lifting.name F S) (decl.sorts + 1) (decl.levels + S.length) (decl.liftingGrades S)
        ((decl.uniformScope.lifted S).extend (decl.varying + 1))
        ((bs.outline ++ [u.outline]).reverse ++ Outline.relabelAll
          (Outline.shift ((decl.uniformScope.lifted S).extend (decl.varying + 1)).length
            Γ'.length some) ((InstanceArgs.identity (k := decl.levels + S.length)
              ((decl.uniformScope.lifted S).extend (decl.varying + 1))).uniform
                (decl.varying + 1)).outline) := by
  obtain ⟨β, hβ, tel, ty, l, π, χ, rfl⟩ := h E b hb
  refine ⟨rfl, ?_⟩
  refine (congrArg Term.outline (decl.liftingBound_motiveAt S β _ _ _ _ bs u)).trans ?_
  rw [Term.outline, InstanceArgs.outline_withVarying, Args.outline_snocVarying,
    InstanceArgs.uniform_rename, InstanceArgs.outline_rename hβ, List.length_ofFn,
    List.length_ofFn, List.length_ofFn]

theorem Outline.shift_self (n : Nat) : Outline.shift n n some = some := by
  funext l
  unfold Outline.shift
  split
  · rfl
  · congr 1
    omega

theorem TypeDeclaration.liftingScope_ownBlock (decl : TypeDeclaration) (F : Name) (S : List Nat)
    (I : Instance (decl.sorts + 1) (decl.liftingGrades S)) :
    (decl.liftingScope F S I).OwnBlock decl F S I := fun E b hb => by
  have hb : (if E = F then some (decl.liftingBlock F S I) else none) = some b := hb
  split at hb
  · cases hb
    refine ⟨fun x => x, ⟨fun x => by rw [Outline.shift_self], fun n => by
      rw [Outline.shift_self]⟩, (decl.liftingBlock F S I).telescope,
      (decl.liftingBlock F S I).type, (decl.liftingBlock F S I).level,
      (decl.liftingBlock F S I).factor, (decl.liftingBlock F S I).ownership, ?_⟩
    exact (Lifting.BlockMotive.rename_id _).symm
  · cases hb

/-! ## Liftings at Two Instances -/

/-- The liftings `ρ₁` and `ρ₂`, those of the scope of `decl` at the instances `I` and `J`, rename
the variables to the same levels, and give motives of the same levels. -/
structure Lifting.Alike (decl : TypeDeclaration) (F : Name) (S : List Nat)
    (I J : Instance (decl.sorts + 1) (decl.liftingGrades S)) {Γ₁' Γ₁ Γ₂' Γ₂ : Scope}
    (ρ₁ : Lifting (decl.levels + S.length) Γ₁' Γ₁) (ρ₂ : Lifting (decl.levels + S.length) Γ₂' Γ₂) :
    Prop where
  /-- The variables and their motives have the same levels. -/
  relabels : ∃ g h, ρ₁.Relabels g h ∧ ρ₂.Relabels g h
  /-- The scopes lifted have the same length. -/
  length : Γ₁.length = Γ₂.length
  /-- The scopes of the liftings have the same length. -/
  length' : Γ₁'.length = Γ₂'.length
  /-- The motive of `F` at `I` is its lifting. -/
  left : ρ₁.OwnBlock decl F S I
  /-- The motive of `F` at `J` is its lifting. -/
  right : ρ₂.OwnBlock decl F S J

theorem Lifting.Alike.weaken {Γ₁' Γ₁ Γ₂' Γ₂ : Scope} {e₁ e₂ : Scope.Entry}
    {ρ₁ : Lifting (decl.levels + S.length) Γ₁' Γ₁} {ρ₂ : Lifting (decl.levels + S.length) Γ₂' Γ₂}
    (h : Lifting.Alike decl F S I J ρ₁ ρ₂) :
    Lifting.Alike decl F S I J (ρ₁.weaken (e := e₁)) (ρ₂.weaken (e := e₂)) where
  relabels := by
    obtain ⟨g, m, h₁, h₂⟩ := h.relabels
    have := h₂.weaken (e := e₂)
    rw [← h.length, ← h.length'] at this
    exact ⟨_, _, h₁.weaken, this⟩
  length := h.length
  length' := congrArg (· + 1) h.length'
  left := h.left.weaken
  right := h.right.weaken

theorem Lifting.Alike.liftN {n₁ n₂ : Nat} (hn : n₁ = n₂) {Γ₁' Γ₁ Γ₂' Γ₂ : Scope}
    {ρ₁ : Lifting (decl.levels + S.length) Γ₁' Γ₁} {ρ₂ : Lifting (decl.levels + S.length) Γ₂' Γ₂}
    (h : Lifting.Alike decl F S I J ρ₁ ρ₂) :
    Lifting.Alike decl F S I J (ρ₁.liftN n₁) (ρ₂.liftN n₂) where
  relabels := by
    obtain ⟨g, m, h₁, h₂⟩ := h.relabels
    exact ⟨_, _, h₁.liftN n₁, h₂.liftN n₂⟩
  length := by rw [Scope.length_extend, Scope.length_extend, h.length, hn]
  length' := by rw [Scope.length_extend, Scope.length_extend, h.length', hn]
  left := h.left.liftN n₁
  right := h.right.liftN n₂

theorem Lifting.Alike.unlifted {Γ₁' Γ₁ Γ₂' Γ₂ : Scope}
    {ρ₁ : Lifting (decl.levels + S.length) Γ₁' Γ₁} {ρ₂ : Lifting (decl.levels + S.length) Γ₂' Γ₂}
    (h : Lifting.Alike decl F S I J ρ₁ ρ₂) {A₁ : Term _ Γ₁} {A₂ : Term _ Γ₂}
    (hA : A₁.outline = A₂.outline) : A₁.Unlifted ρ₁ ↔ A₂.Unlifted ρ₂ := by
  obtain ⟨g, m, h₁, h₂⟩ := h.relabels
  rw [h₁.unlifted_iff, h₂.unlifted_iff, hA]

theorem Lifting.Alike.rename {Γ₁' Γ₁ Γ₂' Γ₂ : Scope}
    {ρ₁ : Lifting (decl.levels + S.length) Γ₁' Γ₁} {ρ₂ : Lifting (decl.levels + S.length) Γ₂' Γ₂}
    (h : Lifting.Alike decl F S I J ρ₁ ρ₂) {A₁ : Term (decl.levels + S.length) Γ₁}
    {A₂ : Term (decl.levels + S.length) Γ₂}
    (hA : A₁.outline = A₂.outline) : (A₁.rename ρ₁.ren).outline = (A₂.rename ρ₂.ren).outline := by
  obtain ⟨g, m, h₁, h₂⟩ := h.relabels
  rw [Term.outline_rename h₁.ren, Term.outline_rename h₂.ren, hA]

theorem Lifting.Alike.renameArgs {Γ₁' Γ₁ Γ₂' Γ₂ : Scope}
    {ρ₁ : Lifting (decl.levels + S.length) Γ₁' Γ₁} {ρ₂ : Lifting (decl.levels + S.length) Γ₂' Γ₂}
    (h : Lifting.Alike decl F S I J ρ₁ ρ₂) {ps₁ ps₂ : List Parameter}
    {ts₁ : Args (decl.levels + S.length) Γ₁ ps₁} {ts₂ : Args (decl.levels + S.length) Γ₂ ps₂}
    (hts : ts₁.outline = ts₂.outline) :
    (ts₁.rename ρ₁.ren).outline = (ts₂.rename ρ₂.ren).outline := by
  obtain ⟨g, m, h₁, h₂⟩ := h.relabels
  rw [Args.outline_rename h₁.ren, Args.outline_rename h₂.ren, hts]

theorem Lifting.Alike.liftingScope (decl : TypeDeclaration) (F : Name) (S : List Nat)
    (I J : Instance (decl.sorts + 1) (decl.liftingGrades S)) :
    Lifting.Alike decl F S I J (decl.liftingScope F S I) (decl.liftingScope F S J) where
  relabels := by
    have h := fun I => (Lifting.Relabels.base S (decl.liftingMotive S I)
      decl.uniformScope).liftN (decl.varying + 1)
    exact ⟨_, _, ⟨(h I).ren, (h I).motive, (h I).motive_lt⟩,
      ⟨(h J).ren, (h J).motive, (h J).motive_lt⟩⟩
  length := rfl
  length' := rfl
  left := decl.liftingScope_ownBlock F S I
  right := decl.liftingScope_ownBlock F S J

/-! ## Types Lifted at Two Instances

Two liftings of types of the same outline, at the same nesting, have the same outline, by induction
on the derivation of the first one. -/

variable {sig : Signature} {v₁ v₂ : Lifting.Variables}

theorem Lifting.Alike.outline_var {Γ₁' Γ₁ Γ₂' Γ₂ : Scope}
    {ρ₁ : Lifting (decl.levels + S.length) Γ₁' Γ₁} {ρ₂ : Lifting (decl.levels + S.length) Γ₂' Γ₂}
    (hρ : Lifting.Alike decl F S I J ρ₁ ρ₂) {a : Scope.Entry} {x₁ : Var Γ₁ a}
    {y₁ : Var Γ₁' a.motive} {m₁ m₂ : Lifting.Result (decl.levels + S.length)}
    (hx₁ : ρ₁.motive x₁ = some (y₁, m₁)) {ts₁ : Args (decl.levels + S.length) Γ₁ a.params}
    {n : Nest Name}
    {u₁ : Term (decl.levels + S.length) Γ₁'} {u₂ A₂' : Term (decl.levels + S.length) Γ₂'}
    {A₂ : Term (decl.levels + S.length) Γ₂}
    (h₂ : Term.Lifts sig v₂ ρ₂ n u₂ A₂ A₂' m₂) (hA : (Term.var x₁ ts₁).outline = A₂.outline)
    (hu : u₁.outline = u₂.outline) :
    (Term.var y₁ ((ts₁.rename ρ₁.ren).snoc u₁)).outline = A₂'.outline := by
  obtain ⟨g, h, hρ₁, hρ₂⟩ := hρ.relabels
  cases h₂ with
  | var hx₂ _ =>
    simp only [Term.outline, Outline.var.injEq] at hA
    have h₁ := hρ₁.motive x₁
    rw [hA.1, ← hρ₂.motive, hx₁, hx₂] at h₁
    simp only [Option.map_some, Option.some.injEq] at h₁
    rw [Term.outline, Term.outline, Args.outline_snoc, Args.outline_snoc, hu, h₁,
      hρ.renameArgs hA.2]
  | inst => simp [Term.outline] at hA
  | block => simp [Term.outline] at hA

theorem Lifting.Alike.outline_block {Γ₁' Γ₁ Γ₂' Γ₂ : Scope}
    {ρ₁ : Lifting (decl.levels + S.length) Γ₁' Γ₁} {ρ₂ : Lifting (decl.levels + S.length) Γ₂' Γ₂}
    (hρ : Lifting.Alike decl F S I J ρ₁ ρ₂) {E D : Name}
    {b₁ : Lifting.BlockMotive (decl.levels + S.length) Γ₁' Γ₁} (hb₁ : ρ₁.block E = some b₁)
    {qs : List Quality} {ls : List (Level (decl.levels + S.length))} {ps : List Grade}
    {Δ₁ : Scope} {as₁ : InstanceArgs (decl.levels + S.length) Γ₁ (Δ₁.extend b₁.varying)}
    {m₂ : Lifting.Result (decl.levels + S.length)}
    {u₁ : Term (decl.levels + S.length) Γ₁'} {u₂ A₂' : Term (decl.levels + S.length) Γ₂'}
    {A₂ : Term (decl.levels + S.length) Γ₂}
    (h₂ : Term.Lifts sig v₂ ρ₂ (.direct E) u₂ A₂ A₂' m₂)
    (hA : (Term.inst D qs ls ps as₁).outline = A₂.outline) (hu : u₁.outline = u₂.outline) :
    (b₁.motive.motiveAt ((as₁.varying b₁.varying).rename ρ₁.ren) u₁).outline = A₂'.outline := by
  generalize hn : Nest.direct E = n at h₂
  cases h₂ with
  | var => simp [Term.outline] at hA
  | block hb₂ =>
    rename_i E₂ D₂ qs₂ ls₂ ps₂ Δ₂ b₂ as₂
    cases hn
    simp only [Term.outline, Outline.inst.injEq] at hA
    obtain ⟨e₁, h₁⟩ := hρ.left.outline_motiveAt hb₁ ((as₁.varying _).rename ρ₁.ren) u₁
    obtain ⟨e₂, h₂⟩ := hρ.right.outline_motiveAt hb₂ ((as₂.varying _).rename ρ₂.ren) u₂
    have hv : b₁.varying = b₂.varying := e₁.trans e₂.symm
    have : (as₁.varying b₁.varying).outline = (as₂.varying b₂.varying).outline := by
      obtain ⟨n₁, _, _, _, _, _, _⟩ := b₁
      obtain ⟨n₂, _, _, _, _, _, _⟩ := b₂
      cases hv
      obtain rfl := Scope.extend_inj _ hA.2.2.2.2.1
      exact (InstanceArgs.outline_split _ hA.2.2.2.2.2).2
    rw [h₁, h₂, hρ.length', hu, hρ.renameArgs this]
  | inst _ _ hn' => exact absurd hn.symm (hn' _)

theorem Lifting.inst_outline {N : Name} {Γ₁' Γ₂' Δ' : Scope} {n : Nat}
    {qs₁ qs₂ : List Quality} {ls₁ ls₂ : List (Level k)} {ps₁ ps₂ : List Grade}
    {ms₁ ms₂ : List (Lifting.Result k)} {as₁ : InstanceArgs k Γ₁' Δ'} {as₂ : InstanceArgs k Γ₂' Δ'}
    {bs₁ : Args k Γ₁' (List.replicate n ⟨.zero, .zero⟩)}
    {bs₂ : Args k Γ₂' (List.replicate n ⟨.zero, .zero⟩)} {u₁ : Term k Γ₁'} {u₂ : Term k Γ₂'}
    (hq : qs₁.length = qs₂.length) (hl : ls₁.length = ls₂.length) (hp : ps₁.length = ps₂.length)
    (hm : ms₁.length = ms₂.length) (has : as₁.outline = as₂.outline)
    (hbs : bs₁.outline = bs₂.outline) (hu : u₁.outline = u₂.outline) :
    (Term.inst N (qs₁ ++ [v₁.quality]) (ls₁ ++ ms₁.map (·.level)) (v₁.grades ps₁ ms₁)
        (as₁.withVarying (bs₁.snocVarying u₁))).outline =
      (Term.inst N (qs₂ ++ [v₂.quality]) (ls₂ ++ ms₂.map (·.level)) (v₂.grades ps₂ ms₂)
        (as₂.withVarying (bs₂.snocVarying u₂))).outline := by
  rw [Term.outline, Term.outline, InstanceArgs.outline_withVarying,
    InstanceArgs.outline_withVarying, Args.outline_snocVarying, Args.outline_snocVarying,
    v₁.length_grades rfl rfl, v₂.length_grades rfl rfl]
  simp only [List.length_append, List.length_map, hq, hl, hp, hm, has, hbs, hu, List.length_cons,
    List.length_nil]

mutual

/-- The results of two liftings of types of the same outline have the same outline. -/
theorem Term.Lifts.outline_eq (hd : sig.Distinct) :
    {Γ₁' Γ₁ Γ₂' Γ₂ : Scope} → {ρ₁ : Lifting (decl.levels + S.length) Γ₁' Γ₁} →
      {ρ₂ : Lifting (decl.levels + S.length) Γ₂' Γ₂} → Lifting.Alike decl F S I J ρ₁ ρ₂ →
      {n : Nest Name} → {u₁ : Term (decl.levels + S.length) Γ₁'} →
      {u₂ : Term (decl.levels + S.length) Γ₂'} → {A₁ : Term (decl.levels + S.length) Γ₁} →
      {A₂ : Term (decl.levels + S.length) Γ₂} → {A₁' : Term (decl.levels + S.length) Γ₁'} →
      {A₂' : Term (decl.levels + S.length) Γ₂'} →
      {m₁ m₂ : Lifting.Result (decl.levels + S.length)} →
      Term.Lifts sig v₁ ρ₁ n u₁ A₁ A₁' m₁ → Term.Lifts sig v₂ ρ₂ n u₂ A₂ A₂' m₂ →
        A₁.outline = A₂.outline → u₁.outline = u₂.outline → A₁'.outline = A₂'.outline
  | _, _, _, _, _, _, hρ, _, _, _, _, _, _, _, _, _, .var hx₁ _, h₂, hA, hu =>
    hρ.outline_var hx₁ h₂ hA hu
  | _, _, _, _, _, _, hρ, _, _, _, _, _, _, _, _, _, .block hb₁, h₂, hA, hu =>
    hρ.outline_block hb₁ h₂ hA hu
  | _, _, _, _, _, _, hρ, _, _, _, _, _, _, _, _, _,
      .inst hd₁ hD₁ hn₁ hI₁ hνs₁ hasu₁ has₁ _ _ _ _ _ _, h₂, hA, hu => by
    cases h₂ with
    | var => simp [Term.outline] at hA
    | block => exact absurd rfl (hn₁ _)
    | inst hd₂ hD₂ _ hI₂ hνs₂ hasu₂ has₂ _ _ _ _ _ _ =>
      simp only [Term.outline, Outline.inst.injEq] at hA
      obtain ⟨rfl, hq, hl, hp, -, has⟩ := hA
      obtain rfl := Entry.typeDeclaration.inj (hd.entry_unique hd₁ hd₂ hD₁ hD₂)
      have hs := InstanceArgs.outline_split _ has
      have hνs : _ = _ := hνs₁.symm.trans hνs₂
      subst hνs
      rw [hasu₁, hasu₂] at hs
      obtain ⟨rfl, rfl, has'⟩ := InstanceArgs.Lifts.outline_eq hd hρ has₁ has₂ hs.1
      have hm := has₁.length_eq.trans has₂.length_eq.symm
      exact Lifting.inst_outline hq hl hp hm has' (hρ.renameArgs hs.2) hu
termination_by structural _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h

/-- The results of two liftings of arguments of the same outlines have the same outlines, and lift
the same parameters. -/
theorem InstanceArgs.Lifts.outline_eq (hd : sig.Distinct) :
    {Γ₁' Γ₁ Γ₂' Γ₂ : Scope} → {ρ₁ : Lifting (decl.levels + S.length) Γ₁' Γ₁} →
      {ρ₂ : Lifting (decl.levels + S.length) Γ₂' Γ₂} → Lifting.Alike decl F S I J ρ₁ ρ₂ →
      {ns : List (Nest Name)} → {Δ : Scope} → {as₁ : InstanceArgs (decl.levels + S.length) Γ₁ Δ} →
      {as₂ : InstanceArgs (decl.levels + S.length) Γ₂ Δ} → {S₁ S₂ : List Nat} →
      {ms₁ ms₂ : List (Lifting.Result (decl.levels + S.length))} → {Δ₁ Δ₂ : Scope} →
      {as₁' : InstanceArgs (decl.levels + S.length) Γ₁' Δ₁} →
      {as₂' : InstanceArgs (decl.levels + S.length) Γ₂' Δ₂} →
      InstanceArgs.Lifts sig v₁ ρ₁ ns as₁ S₁ ms₁ as₁' →
        InstanceArgs.Lifts sig v₂ ρ₂ ns as₂ S₂ ms₂ as₂' → as₁.outline = as₂.outline →
          S₁ = S₂ ∧ Δ₁ = Δ₂ ∧ as₁'.outline = as₂'.outline
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, .nil, h₂, _ => by
    cases h₂
    exact ⟨rfl, rfl, rfl⟩
  | _, _, _, _, _, _, hρ, _, _, _, _, _, _, _, _, _, _, _, _, .lifted (a := a) has₁ hB₁, h₂,
      has => by
    cases h₂ with
    | lifted has₂ hB₂ =>
      simp only [InstanceArgs.outline, List.cons.injEq] at has
      obtain ⟨rfl, rfl, has'⟩ := InstanceArgs.Lifts.outline_eq hd hρ has₁ has₂ has.2
      have hρ' := hρ.liftN (n₁ := a.params.length) rfl
      have hB := Term.Lifts.outline_eq hd hρ'.weaken hB₁ hB₂ has.1 (by
        simp only [Term.outline, Args.outline]
        exact congrArg (Outline.var · []) hρ'.length')
      refine ⟨rfl, rfl, ?_⟩
      have hr := hρ'.rename has.1
      rw [Lifting.liftN_ren, Lifting.liftN_ren] at hr
      simp only [InstanceArgs.outline, has', hr]
      refine congrArg (· :: _) ?_
      exact (Term.outline_cast (Scope.extend_snoc _ a.params Lifting.termParam) _).trans
        (hB.trans (Term.outline_cast (Scope.extend_snoc _ a.params Lifting.termParam) _).symm)
    | absent _ hB₂ hn =>
      simp only [InstanceArgs.outline, List.cons.injEq] at has
      refine (hB₁.not_unlifted hn ?_).elim
      exact (((hρ.liftN (n₁ := a.params.length) rfl).unlifted has.1).2 hB₂).mono
        (Lifting.isSome_of_weaken _)
  | _, _, _, _, _, _, hρ, _, _, _, _, _, _, _, _, _, _, _, _, .absent (a := a) has₁ hB₁ hn, h₂,
      has => by
    cases h₂ with
    | lifted _ hB₂ =>
      simp only [InstanceArgs.outline, List.cons.injEq] at has
      refine (hB₂.not_unlifted hn ?_).elim
      exact (((hρ.liftN (n₁ := a.params.length) rfl).unlifted has.1).1 hB₁).mono
        (Lifting.isSome_of_weaken _)
    | absent has₂ _ _ =>
      simp only [InstanceArgs.outline, List.cons.injEq] at has
      obtain ⟨rfl, rfl, has'⟩ := InstanceArgs.Lifts.outline_eq hd hρ has₁ has₂ has.2
      refine ⟨rfl, rfl, ?_⟩
      have hr := (hρ.liftN (n₁ := a.params.length) rfl).rename has.1
      rw [Lifting.liftN_ren, Lifting.liftN_ren] at hr
      simp only [InstanceArgs.outline, has', hr]
termination_by structural _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h

end

/-! ## Destructors Lifted at Two Instances -/

theorem TypeDeclaration.isObservation_liftedObservation (decl : TypeDeclaration) (D : Name)
    (n : Nat) (I : Instance decl.sorts decl.grades) (d : Name) (ps : List Parameter) :
    (decl.liftedObservation D n I d ps).IsObservation := trivial

/-- The results of two liftings of destructors of the same numbers of arguments and of the same
outlines have the same numbers of arguments and the same outlines. -/
theorem Destructors.Lifts.outline_eq (hd : sig.Distinct) {Γ₀ : Scope} {names : List Name}
    {κ₁ κ₂ : Universe (decl.levels + S.length)}
    {o₁ o₂ : Name → (ps : List Parameter) → Term (decl.levels + S.length) (Γ₀.extend ps.length)}
    (ho₁ : ∀ d ps, (o₁ d ps).IsObservation) (ho₂ : ∀ d ps, (o₂ d ps).IsObservation)
    {Γ₁' : Scope} {ρ₁ : Lifting (decl.levels + S.length) Γ₁' Γ₀} {Ξ₁ : Scope}
    {θ₁ : Subst (decl.levels + S.length) Γ₀ Ξ₁} {ns : List Name}
    {ds₁ : Destructors (decl.levels + S.length) Ξ₁ ns} {ns₁ : List Name}
    {ds₁' : Destructors (decl.levels + S.length) Γ₁' ns₁}
    (h₁ : Destructors.Lifts sig v₁ κ₁ names o₁ ρ₁ θ₁ ds₁ ds₁') :
    ∀ {Γ₂' : Scope} {ρ₂ : Lifting (decl.levels + S.length) Γ₂' Γ₀} {Ξ₂ : Scope}
    {θ₂ : Subst (decl.levels + S.length) Γ₀ Ξ₂}
    {ds₂ : Destructors (decl.levels + S.length) Ξ₂ ns} {ns₂ : List Name}
    {ds₂' : Destructors (decl.levels + S.length) Γ₂' ns₂} {g : Nat → Option Nat},
    Lifting.Alike decl F S I J ρ₁ ρ₂ → θ₁.Relabels g → θ₂.Relabels g → Ξ₁.length = Ξ₂.length →
    Destructors.Lifts sig v₂ κ₂ names o₂ ρ₂ θ₂ ds₂ ds₂' →
    ds₁.arities = ds₂.arities → ds₁.outline = ds₂.outline →
    ds₁'.arities = ds₂'.arities ∧ ds₁'.outline = ds₂'.outline := by
  cases h₁ with
  | nil =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ h₂ _ _
    cases h₂
    exact ⟨rfl, rfl⟩
  | lifted hB hκ hds =>
    rename_i d ns ns' ps p q ς κs κ_B ψ m B' ds' Θ B ds
    intro Γ₂' ρ₂ Ξ₂ θ₂ ds₂ ns₂ ds₂' g hρ hθ₁ hθ₂ hΞ h₂ hA hO
    cases h₂ with
    | lifted hB₂ hκ₂ hds₂ =>
      rename_i ps₂ _ _ _ _ _ ψ₂ _ _ _ _ B₂ _
      simp only [Destructors.outline, Destructors.arities, List.cons.injEq] at hO hA
      have hθ₂' := hθ₂.snocObs (e := .secondOrder ps₂ ψ₂) (ho₂ d ps₂)
      rw [← hΞ] at hθ₂'
      have hr := Destructors.Lifts.outline_eq hd ho₁ ho₂ hds (ρ₂ := ρ₂.weaken) hρ.weaken
        (hθ₁.snocObs (e := .secondOrder ps ψ) (ho₁ d ps)) hθ₂' (congrArg (· + 1) hΞ) hds₂
        hA.2 hO.2
      have hs : (B.subst (Subst.liftN ps.length θ₁)).outline =
          (B₂.subst (Subst.liftN ps₂.length θ₂)).outline := by
        rw [Term.outline_subst (hθ₁.liftN _), Term.outline_subst (hθ₂.liftN _), hO.1]
      have hn := Term.blockNest_eq_of_outline names hO.1
      rw [← hn] at hB₂
      have hB' := Term.Lifts.outline_eq hd (hρ.liftN hA.1) hB hB₂ hs
        (((ho₁ d ps).rename _).outline.trans ((ho₂ d ps₂).rename _).outline.symm)
      simp only [Destructors.outline, Destructors.arities, List.length_map, hr, hA.1, true_and]
      rw [Term.outline_cast_extend, Term.outline_cast_extend, hB']
    | absent hB₂ hn₂ hds₂ =>
      rename_i ps₂ _ _ _ _ _ ψ₂ _ B₂ _
      simp only [Destructors.outline, Destructors.arities, List.cons.injEq] at hO hA
      have hs : (B.subst (Subst.liftN ps.length θ₁)).outline =
          (B₂.subst (Subst.liftN ps₂.length θ₂)).outline := by
        rw [Term.outline_subst (hθ₁.liftN _), Term.outline_subst (hθ₂.liftN _), hO.1]
      have hn := Term.blockNest_eq_of_outline names hO.1
      exact (hB.not_unlifted (hn.trans hn₂) (((hρ.liftN hA.1).unlifted hs).2 hB₂)).elim
  | absent hB hn₁ hds =>
    rename_i d ns ps p q ς κs κ_B ψ Θ B ds
    intro Γ₂' ρ₂ Ξ₂ θ₂ ds₂ ns₂ ds₂' g hρ hθ₁ hθ₂ hΞ h₂ hA hO
    cases h₂ with
    | lifted hB₂ hκ₂ hds₂ =>
      rename_i ps₂ _ _ _ _ _ ψ₂ _ _ _ _ B₂ _
      simp only [Destructors.outline, Destructors.arities, List.cons.injEq] at hO hA
      have hs : (B.subst (Subst.liftN ps.length θ₁)).outline =
          (B₂.subst (Subst.liftN ps₂.length θ₂)).outline := by
        rw [Term.outline_subst (hθ₁.liftN _), Term.outline_subst (hθ₂.liftN _), hO.1]
      have hn := Term.blockNest_eq_of_outline names hO.1
      exact (hB₂.not_unlifted (hn.symm.trans hn₁) (((hρ.liftN hA.1).unlifted hs).1 hB)).elim
    | absent hB₂ hn₂ hds₂ =>
      rename_i ps₂ _ _ _ _ _ ψ₂ _ B₂ _
      simp only [Destructors.outline, Destructors.arities, List.cons.injEq] at hO hA
      have hθ₂' := hθ₂.snocObs (e := .secondOrder ps₂ ψ₂) (ho₂ d ps₂)
      rw [← hΞ] at hθ₂'
      exact Destructors.Lifts.outline_eq hd ho₁ ho₂ hds hρ
        (hθ₁.snocObs (e := .secondOrder ps ψ) (ho₁ d ps)) hθ₂' (congrArg (· + 1) hΞ) hds₂
        hA.2 hO.2
termination_by ns.length

theorem Subst.Relabels.identityTop (Δ : Scope) (n : Nat) :
    Subst.Relabels (k := k) (((InstanceArgs.identity (Δ.extend n)).rename
      (Ren.weakenTop n)).toSubst)
      (Outline.shift (Δ.extend n).length (Δ.extend (n + 1)).length some) where
  var := fun x => .inl ⟨Ren.weakenTop n x, InstanceArgs.identity_rename_toSubst _ _, by
    rw [Outline.shift, ite_eq_left x.level_lt, Var.level_weakenTop]⟩
  bound := fun m => by
    rw [Outline.shift, ite_eq_right (by omega)]
    congr 1
    omega

/-- The lifting of a codata type whose destructors are uniform has uniform destructors. -/
theorem TypeDeclaration.UniformDestructors.lifting {sig : Signature} (hd : sig.Distinct)
    {ns : List Name} {body : decl.LiftingBody S ns} (h : decl.UniformDestructors)
    (hl : decl.Lifts sig F S body) : (decl.lifting F S ns body).UniformDestructors := by
  obtain ⟨T, hT, hn, hl⟩ := hl
  intro T' hT' I J
  cases List.mem_singleton.1 hT'
  refine Destructors.Lifts.outline_eq hd (decl.isObservation_liftedObservation F _ _)
    (decl.isObservation_liftedObservation F _ _) (hl I)
    (Lifting.Alike.liftingScope decl F S I J) (Subst.Relabels.identityTop _ _)
    (Subst.Relabels.identityTop _ _) rfl (hl J) ?_ ?_
  · rw [Destructors.arities_substLevels, Destructors.arities_substLevels]
    exact (h T hT _ _).1
  · rw [Destructors.outline_substLevels, Destructors.outline_substLevels]
    exact (h T hT _ _).2

end Sic.Core
