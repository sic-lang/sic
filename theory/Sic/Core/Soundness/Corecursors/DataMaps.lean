module

public import Sic.Core.Meaning.Equality.Properties
public import Sic.Core.Resumption.Positivity
import Sic.Core.Lifting.Nesting
import Sic.Core.Meaning.Levels
import Sic.Core.Meaning.Uniqueness
import Sic.Core.Results.Substitution
import Sic.Core.Resumption.Substitution
import Sic.Core.Soundness.Corecursors
import Sic.Core.Soundness.DeclaredTypes
import Sic.Core.Soundness.Nesting.Varying
import Sic.Core.Soundness.Substitution
import Sic.Core.Syntax.Signature

/-!
# Maps of the Data Types

This module states how the map of a data type, the recursor of its block whose branches rebuild
each constructor, computes on a constructor: it rebuilds it from the resumptions of its fields with
a position and from the recursive results of its recursive fields.

ADE have no declared types, and no recursor.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

section

variable {sig : Signature}

/-! ## Nestings of the Fields

A type that holds no type of the block has the same nesting whatever the marks of the types of the
block. -/

mutual

/-- A type that holds no type of the block has the same nesting at any marks of the block. -/
theorem Term.nest_marks_of_blockNest {α : Type} {k : Nat} (names : List Name) (f : Name → α) :
    {Γ : Scope} → {Λ₀ : Nesting Name Γ} → (∀ (e : Scope.Entry) (x : Var Γ e), Λ₀ x = .plain) →
      (Λ : Nesting α Γ) → (A : Term k Γ) → A.nest (Nest.marks names id) @Λ₀ = .plain →
      A.nest (Nest.marks names f) @Λ = A.nest (fun _ => none) @Λ
  | _, _, _, _, .var _ _, _ => rfl
  | _, _, h₀, Λ, .inst D _ _ _ as, hA => by
    by_cases hD : D ∈ names
    · simp only [Term.nest, Nest.marks, hD, ite_true] at hA
      cases hA
    · simp only [Term.nest, Nest.marks, hD, ite_false] at hA ⊢
      rw [InstanceArgs.nest_marks_of_blockNest names f h₀ Λ as (Nest.ofArgs_eq_plain hA)]
  | _, _, _, _, .sort _, _ | _, _, _, _, .const .., _ | _, _, _, _, .ctor .., _
  | _, _, _, _, .recursor .., _ | _, _, _, _, .obs .., _ | _, _, _, _, .corec .., _
  | _, _, _, _, .equality .., _ | _, _, _, _, .refl .., _ | _, _, _, _, .transp .., _
  | _, _, _, _, .propExt .., _ | _, _, _, _, .coind .., _ => rfl

/-- Arguments that hold no type of the block have the same nestings at any marks of the block. -/
theorem InstanceArgs.nest_marks_of_blockNest {α : Type} {k : Nat} (names : List Name)
    (f : Name → α) :
    {Γ Δ : Scope} → {Λ₀ : Nesting Name Γ} → (∀ (e : Scope.Entry) (x : Var Γ e), Λ₀ x = .plain) →
      (Λ : Nesting α Γ) → (as : InstanceArgs k Γ Δ) →
      (as.nest (Nest.marks names id) @Λ₀).all Nest.isPlain = true →
      as.nest (Nest.marks names f) @Λ = as.nest (fun _ => none) @Λ
  | _, _, _, _, _, .nil, _ => rfl
  | _, _, _, h₀, Λ, .snoc as B, h => by
    simp only [InstanceArgs.nest, List.all_cons, Bool.and_eq_true] at h ⊢
    rw [Term.nest_marks_of_blockNest names f (Nesting.liftN_plain _ h₀) _ B
        (Nest.isPlain_iff.1 h.1),
      InstanceArgs.nest_marks_of_blockNest names f h₀ Λ as h.2]

end

/-- A type whose nesting in the block is a position is an instance of a type of the block. -/
theorem Term.blockNest_direct_inv {k : Nat} {Γ : Scope} {names : List Name} {D : Name} :
    (A : Term k Γ) → A.blockNest names = .direct D →
      D ∈ names ∧ ∃ (qs : List Quality) (ls : List (Level k)) (ps : List Grade) (Δ : Scope)
        (as : InstanceArgs k Γ Δ), A = .inst D qs ls ps as
  | .inst D' qs ls ps as, h => by
    unfold Term.blockNest at h
    rw [Term.nest] at h
    by_cases hD : D' ∈ names
    · simp only [Nest.marks, id, hD, ite_true, Nest.direct.injEq] at h
      subst h
      exact ⟨hD, qs, ls, ps, _, as, rfl⟩
    · simp only [Nest.marks, hD, ite_false] at h
      exact absurd h (Nest.ofArgs_ne_direct _ _)
  | .var _ _, h => nomatch h
  | .sort _, h | .const .., h | .ctor .., h | .recursor .., h | .obs .., h | .corec .., h
  | .equality .., h | .refl .., h | .transp .., h | .propExt .., h | .coind .., h => nomatch h

/-- A type whose nesting in the block is a position holds the mark of its type at any marks of the
block, and no position without them. -/
theorem Term.nest_marks_of_blockNest_direct {α : Type} {k : Nat} {Γ : Scope} (names : List Name)
    (f : Name → α) (Λ : Nesting α Γ) {D : Name} {A : Term k Γ}
    (h : A.blockNest names = .direct D) :
    A.nest (Nest.marks names f) @Λ = .direct (f D) ∧
      ∀ y, A.nest (fun _ => none) @Λ ≠ .direct y := by
  obtain ⟨hD, qs, ls, ps, Δ, as, rfl⟩ := Term.blockNest_direct_inv A h
  refine ⟨?_, fun y => ?_⟩
  · simp only [Term.nest, Nest.marks, hD, ite_true]
  · simp only [Term.nest]
    exact Nest.ofArgs_ne_direct _ _

/-- An instance read at the nesting of its arguments has the types of their positions. -/
theorem Term.positionsIn_ofArgs_inst {k : Nat} (names : List Name) (κ : Universe k) (r χ : Grade)
    {Γ Δ : Scope} (Ss : States k Γ) (E : Name) (qs : List Quality) (ls : List (Level k))
    (ps : List Grade) (νs : List (Nest Name)) (as : InstanceArgs k Γ Δ) :
    (Term.inst E qs ls ps as).positionsIn names κ r χ Ss (Nest.ofArgs νs) =
      .inst E qs ls ps (InstanceArgs.positionsIn names κ r Ss νs as) := by
  unfold Nest.ofArgs
  split
  · rename_i h
    rw [Term.positionsIn, InstanceArgs.positionsIn_plain (names := names) (κ := κ) (r := r) Ss νs as
      h]
  · rfl

/-- The uniform arguments of the arguments with the types of their positions are the uniform
arguments with the types of theirs. -/
theorem InstanceArgs.uniform_positionsIn {k : Nat} (names : List Name) (κ : Universe k) (r : Grade)
    {Γ : Scope} (Ss : States k Γ) :
    {Δ : Scope} → (n : Nat) → (νs : List (Nest Name)) → (as : InstanceArgs k Γ (Δ.extend n)) →
      (InstanceArgs.positionsIn names κ r Ss νs as).uniform n =
        InstanceArgs.positionsIn names κ r Ss (νs.drop n) (as.uniform n)
  | _, 0, _, _ => rfl
  | Δ, n + 1, νs, as => by
    have ih : (InstanceArgs.split (Δ := .var :: Δ) n
        (InstanceArgs.positionsIn (Δ := Δ.extend (n + 1)) names κ r Ss νs as)).1 =
        InstanceArgs.positionsIn names κ r Ss (νs.drop n)
          (InstanceArgs.split (Δ := .var :: Δ) n as).1 :=
      InstanceArgs.uniform_positionsIn names κ r Ss (Δ := .var :: Δ) n νs as
    unfold InstanceArgs.uniform
    rw [InstanceArgs.split, InstanceArgs.split]
    generalize InstanceArgs.split (Δ := .var :: Δ) n as = p at ih ⊢
    generalize InstanceArgs.split (Δ := .var :: Δ) n
      (InstanceArgs.positionsIn (Δ := Δ.extend (n + 1)) names κ r Ss νs as) = q at ih ⊢
    obtain ⟨as', bs⟩ := p
    obtain ⟨a, bs'⟩ := q
    dsimp only at ih
    subst ih
    cases as' with
    | snoc as' B =>
      rw [← List.tail_drop]
      cases νs.drop n with
      | nil => simp only [InstanceArgs.positionsIn, List.tail_nil]
      | cons ν νs' => simp only [InstanceArgs.positionsIn, List.tail_cons]

/-- The uniform arguments of the arguments with the types of their positions depend only on the
uniform arguments. -/
theorem InstanceArgs.uniform_positionsIn_withVarying {k : Nat} (names : List Name)
    (κ : Universe k) (r : Grade) {Γ Δ : Scope} (Ss : States k Γ) (n : Nat)
    (νs : List (Nest Name)) (as : InstanceArgs k Γ (Δ.extend n))
    (bs : Args k Γ (List.replicate n ⟨.zero, .zero⟩)) :
    (InstanceArgs.positionsIn names κ r Ss νs ((as.uniform n).withVarying bs)).uniform n =
      (InstanceArgs.positionsIn names κ r Ss νs as).uniform n := by
  rw [InstanceArgs.uniform_positionsIn, InstanceArgs.uniform_positionsIn,
    InstanceArgs.uniform_withVarying]

/-- A variable of a scope is a variable of the scope extended by new variables, at the same level,
whose nesting at the arguments of an instance skips the nestings of the new variables. -/
theorem Var.exists_extend {α : Type} {e : Scope.Entry} :
    (n : Nat) → {Γ : Scope} → (x₀ : Var Γ e) → (νs : List (Nest α)) →
      ∃ x : Var (Γ.extend n) e, x.level = x₀.level ∧
        Nesting.ofArgs νs x = Nesting.ofArgs (νs.drop n) x₀
  | 0, _, x₀, _ => ⟨x₀, rfl, rfl⟩
  | n + 1, _, x₀, νs => by
    obtain ⟨x, hx, hν⟩ := Var.exists_extend n (Var.succ (e' := .var) x₀) νs
    refine ⟨x, hx, hν.trans ?_⟩
    rw [List.drop_add_one_eq_tail_drop]
    cases νs.drop n <;> cases x₀ <;> rfl

/-- The arguments that vary of the arguments with the types of their positions are the arguments
that vary, when only the uniform parameters have positions. -/
theorem InstanceArgs.varying_positionsIn {k : Nat} (names : List Name) (κ : Universe k)
    (r : Grade) {Γ : Scope} (Ss : States k Γ) :
    {Δ : Scope} → (n : Nat) → (νs : List (Nest Name)) → (as : InstanceArgs k Γ (Δ.extend n)) →
      (∀ (e : Scope.Entry) (x : Var (Δ.extend n) e), Nesting.ofArgs νs x ≠ .plain →
        x.level < Δ.length) →
      (InstanceArgs.positionsIn names κ r Ss νs as).varying n = as.varying n
  | _, 0, _, _, _ => rfl
  | Δ, n + 1, νs, as, h => by
    have ih : (InstanceArgs.split (Δ := .var :: Δ) n
        (InstanceArgs.positionsIn (Δ := Δ.extend (n + 1)) names κ r Ss νs as)).2 =
        (InstanceArgs.split (Δ := .var :: Δ) n as).2 :=
      InstanceArgs.varying_positionsIn names κ r Ss (Δ := .var :: Δ) n νs as
        fun e x hx => Nat.lt_succ_of_lt (h e x hx)
    have hu : (InstanceArgs.split (Δ := .var :: Δ) n
        (InstanceArgs.positionsIn (Δ := Δ.extend (n + 1)) names κ r Ss νs as)).1 =
        InstanceArgs.positionsIn names κ r Ss (νs.drop n)
          (InstanceArgs.split (Δ := .var :: Δ) n as).1 :=
      InstanceArgs.uniform_positionsIn names κ r Ss (Δ := .var :: Δ) n νs as
    obtain ⟨x, hx, hν⟩ := Var.exists_extend n (Γ := .var :: Δ) .zero νs
    have hp : (νs.drop n).headD .plain = .plain := by
      rw [show (νs.drop n).headD .plain = Nesting.ofArgs νs x from
        (hν.trans (by cases νs.drop n <;> rfl)).symm]
      cases hc : Nesting.ofArgs νs x with
      | plain => rfl
      | _ =>
        exact absurd (hx.symm ▸ (h _ x fun e => nomatch hc.symm.trans e))
          (Nat.lt_irrefl _)
    unfold InstanceArgs.varying
    rw [InstanceArgs.split, InstanceArgs.split]
    generalize InstanceArgs.split (Δ := .var :: Δ) n as = p at ih hu ⊢
    generalize InstanceArgs.split (Δ := .var :: Δ) n
      (InstanceArgs.positionsIn (Δ := Δ.extend (n + 1)) names κ r Ss νs as) = q at ih hu ⊢
    obtain ⟨as', bs⟩ := p
    obtain ⟨a, bs'⟩ := q
    dsimp only at ih hu
    subst ih hu
    cases as' with
    | snoc as' B =>
      revert hp
      cases νs.drop n with
      | nil => intro; simp only [InstanceArgs.positionsIn]
      | cons ν νs' =>
        intro hp
        simp only [List.headD_cons] at hp
        subst hp
        simp only [InstanceArgs.positionsIn, Term.positionsIn_plain]

/-- The arguments with the types of their positions of arguments whose arguments that vary are
replaced are the arguments with the types of their positions whose arguments that vary are replaced,
when only the uniform parameters have positions. -/
theorem InstanceArgs.positionsIn_withVarying {k : Nat} (names : List Name) (κ : Universe k)
    (r : Grade) {Γ Δ : Scope} (Ss : States k Γ) (n : Nat) (νs : List (Nest Name))
    (h : ∀ (e : Scope.Entry) (x : Var (Δ.extend n) e), Nesting.ofArgs νs x ≠ .plain →
      x.level < Δ.length)
    (as : InstanceArgs k Γ (Δ.extend n)) (bs : Args k Γ (List.replicate n ⟨.zero, .zero⟩)) :
    InstanceArgs.positionsIn names κ r Ss νs ((as.uniform n).withVarying bs) =
      ((InstanceArgs.positionsIn names κ r Ss νs as).uniform n).withVarying bs := by
  rw [← InstanceArgs.withVarying_split n
      (InstanceArgs.positionsIn names κ r Ss νs ((as.uniform n).withVarying bs)),
    InstanceArgs.uniform_positionsIn_withVarying, InstanceArgs.varying_positionsIn _ _ _ _ _ _ _ h,
    InstanceArgs.varying_withVarying]

/-- Each argument of an instance is an instance at the positions of the nesting of its
parameter. -/
theorem InstanceArgs.instancesAt_toSubst {α : Type} {k : Nat} {Γ : Scope} :
    {Δ : Scope} → (νs : List (Nest α)) → (as : InstanceArgs k Γ Δ) → as.InstancesAt νs →
      ∀ (e : Scope.Entry) (x : Var Δ e), (as.toSubst x).InstancesAt (Nesting.ofArgs νs x)
  | _, [], _, _, _, x => by cases x <;> trivial
  | _, _ :: _, .nil, _, _, x => nomatch x
  | _, _ :: νs, .snoc as _, h, _, x =>
    match x with
    | .zero => h.1
    | .succ y => InstanceArgs.instancesAt_toSubst νs as h.2 _ y

/-- Arguments whose arguments are instances at the positions of the nestings of their parameters
are instances at these positions. -/
theorem InstanceArgs.instancesAt_of_toSubst {α : Type} {k : Nat} {Γ : Scope} :
    {Δ : Scope} → (νs : List (Nest α)) → (as : InstanceArgs k Γ Δ) →
      (∀ (e : Scope.Entry) (x : Var Δ e), (as.toSubst x).InstancesAt (Nesting.ofArgs νs x)) →
      as.InstancesAt νs
  | _, [], _, _ => trivial
  | _, _ :: _, .nil, _ => trivial
  | _, _ :: νs, .snoc as _, h =>
    ⟨h _ .zero, InstanceArgs.instancesAt_of_toSubst νs as fun e y => h e (.succ y)⟩

/-- Arguments that are instances at the positions of their nestings stay so when their arguments
that vary are replaced, when only the uniform parameters have positions. -/
theorem InstanceArgs.instancesAt_withVarying {α : Type} {k : Nat} {Γ Δ : Scope} (n : Nat)
    (νs : List (Nest α))
    (h : ∀ (e : Scope.Entry) (x : Var (Δ.extend n) e), Nesting.ofArgs νs x ≠ .plain →
      x.level < Δ.length)
    {as : InstanceArgs k Γ (Δ.extend n)} (has : as.InstancesAt νs)
    (bs : Args k Γ (List.replicate n ⟨.zero, .zero⟩)) :
    ((as.uniform n).withVarying bs).InstancesAt νs := by
  refine InstanceArgs.instancesAt_of_toSubst νs _ fun e x => ?_
  rcases Nat.lt_or_ge x.level Δ.length with hl | hl
  · rw [InstanceArgs.toSubst_withVarying_of_lt Δ.length (as.uniform n) (as.uniform n) bs
      (as.varying n) (fun _ _ => rfl) (Nat.le_refl _) x hl, InstanceArgs.withVarying_split]
    exact InstanceArgs.instancesAt_toSubst νs as has e x
  · cases hc : Nesting.ofArgs νs x with
    | plain => trivial
    | _ => exact absurd (h e x fun e' => nomatch hc.symm.trans e') (Nat.not_lt.2 hl)

/-- An instance of a type of the block at values of the levels and at closed arguments is the
instance at these values and at these arguments. -/
theorem TypeDeclaration.blockInstance_atLevels_toSubst (decl : TypeDeclaration)
    {qs : List Quality} {ps : List Grade} (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (ρ : Fin decl.levels → Nat) (D : Name) (as : InstanceArgs 0 [] decl.scope) :
    ((decl.blockInstance hqp.inst D (.identity decl.scope)).atLevels ρ).subst as.toSubst =
      .inst D qs (List.ofFn fun i => Level.ofNat (ρ i)) ps as := by
  show Term.inst D (List.ofFn (qs.getFin hqp.sorts))
    ((List.ofFn Level.var).map (Level.subst fun i => Level.ofNat (ρ i)))
    (List.ofFn (ps.getFin hqp.grades))
    (((InstanceArgs.identity decl.scope).substLevels fun i => Level.ofNat (ρ i)).subst
      as.toSubst) = _
  rw [List.ofFn_getFin, List.ofFn_getFin, InstanceArgs.identity_substLevels,
    InstanceArgs.identity_subst_toSubst, List.map_ofFn]
  rfl

/-- Two instances equal up to their levels, whose last `n` parameters vary, have arguments that vary
equal up to their levels. -/
theorem Term.LevelEquiv.inst_varying {k : Nat} {Γ Δ Δ' : Scope} {n : Nat} {D D' : Name}
    {qs qs' : List Quality} {ls ls' : List (Level k)} {ps ps' : List Grade}
    {a : InstanceArgs k Γ (Δ.extend n)} {a' : InstanceArgs k Γ (Δ'.extend n)}
    (h : Term.LevelEquiv (.inst D qs ls ps a) (.inst D' qs' ls' ps' a')) :
    Args.LevelEquiv (a.varying n) (a'.varying n) := by
  obtain ⟨_, a'', e, -, ha⟩ := h.symm.inst_inv_right
  injection e with _ hΔ _ _ _ _ has
  cases Scope.extend_inj n hΔ
  cases eq_of_heq has
  exact (ha.symm.split n).2

/-- The rest of two telescopes equal up to their levels, at a first term. -/
theorem Telescope.LevelEquiv.rest_snoc {Γ : Scope} {ps : List Parameter} {σ : Subst 0 [] Γ}
    {Θ : Telescope 0 (.var :: Γ) ps} {Θ' : Telescope 0 [.var] ps}
    (h : Telescope.LevelEquiv (Θ.subst (Subst.lift σ)) Θ') (t : Term 0 []) :
    Telescope.LevelEquiv (Θ.subst (Subst.snoc (e := .var) σ t)) (Θ'.subst₀ (Subst₀.single t)) := by
  rw [← Telescope.subst_lift_single_snoc]
  exact h.subst₀ (Subst₀.LevelEquiv.single (Term.LevelEquiv.refl t))

variable {ι : Interpretation} in
/-- The positions of the fields after a field that holds no type of the block, which has positions
when its nesting has one. -/
theorem NestTelPos.inv_unmarked {E : IndexRel (Term 0 [])}
    {P : Name → Term 0 [] → Term 0 [] → Prop} {names : List Name} {m₂ : Name → Option Name}
    {Γ : Scope} {ν₁ ν₂ : Nesting Name Γ} {ps : List Parameter} {q : Grade} {p : Parameter}
    {A : Term 0 Γ} {Θ : Telescope 0 (.var :: Γ) ps} {θ₁ θ₂ : Subst 0 [] Γ}
    (hb : A.blockNest names = .plain)
    (h : NestTelPos sig ι E P (Nest.marks names id) m₂ @ν₁ @ν₂ (.cons q p A Θ) @θ₁ @θ₂) :
    (A.nest (fun _ => none) @ν₁ ≠ .plain →
      NestPos sig ι E (A.nest (fun _ => none) @ν₁) (A.nest (fun _ => none) @ν₂) (A.subst θ₁)
        (A.subst θ₂)) ∧
    ∀ a₁ a₂, (A.nest (fun _ => none) @ν₁ = .plain → ValidEqTerm₀ sig ι a₁ a₂ (A.subst θ₁)) →
      NestTelPos sig ι E P (Nest.marks names id) m₂ (Nesting.lift (e := .var) @ν₁)
        (Nesting.lift (e := .var) @ν₂) Θ (Subst.snoc (e := .var) θ₁ a₁)
        (Subst.snoc (e := .var) θ₂ a₂) := by
  have hm := Term.nest_marks_of_blockNest names id (fun _ _ => rfl) ν₁ A hb
  cases h with
  | cons hν₁ _ hΘ =>
    rw [hm] at hν₁
    exact ⟨fun hn => absurd hν₁ hn, fun a₁ a₂ ha => hΘ a₁ a₂ (ha hν₁)⟩
  | nested _ hA hΘ => exact ⟨fun _ => hA, fun a₁ a₂ _ => hΘ a₁ a₂⟩
  | recursive hy₁ _ _ _ =>
    simp only [Term.blockNest, Term.nest, hy₁] at hb
    exact nomatch hb

variable {ι : Interpretation} in
/-- The positions of the fields after a recursive field, whose two instances `P` relates. -/
theorem NestTelPos.inv_marked {E : IndexRel (Term 0 [])}
    {P : Name → Term 0 [] → Term 0 [] → Prop} {names : List Name} {m₂ : Name → Option Name}
    {Γ : Scope} {ν₁ ν₂ : Nesting Name Γ} {ps : List Parameter} {q : Grade} {p : Parameter}
    {A : Term 0 Γ} {Θ : Telescope 0 (.var :: Γ) ps} {θ₁ θ₂ : Subst 0 [] Γ} {D : Name}
    (hb : A.blockNest names = .direct D)
    (h : NestTelPos sig ι E P (Nest.marks names id) m₂ @ν₁ @ν₂ (.cons q p A Θ) @θ₁ @θ₂) :
    P D (A.subst θ₁) (A.subst θ₂) ∧
    ∀ a₁ a₂, NestTelPos sig ι E P (Nest.marks names id) m₂ (Nesting.lift (e := .var) @ν₁)
      (Nesting.lift (e := .var) @ν₂) Θ (Subst.snoc (e := .var) θ₁ a₁)
      (Subst.snoc (e := .var) θ₂ a₂) := by
  have ⟨hm, hn⟩ := Term.nest_marks_of_blockNest_direct names id ν₁ hb
  cases h with
  | cons hν₁ _ _ =>
    rw [hm] at hν₁
    exact nomatch hν₁
  | nested hm' _ _ =>
    rw [hm] at hm'
    exact absurd hm'.symm (hn D)
  | recursive hy₁ _ hP hΘ =>
    simp only [Term.blockNest, Term.nest, hy₁, Nest.direct.injEq] at hb
    subst hb
    exact ⟨hP, hΘ⟩

variable {ι : Interpretation} in
/-- The positions of an instance of a data type relate it to an instance of the same type at levels
of the same values, whose fields hold related instances at their positions. -/
theorem NestPos.data_inv (hd : sig.Distinct) {E : IndexRel (Term 0 [])} {decl : TypeDeclaration}
    {D : Name} {T : DataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasDataType D decl T) {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl : ls.length = decl.levels)
    {as : InstanceArgs 0 [] decl.scope} {νs : List (Nest Name)} {A₂ : Term 0 []}
    (hP : NestPos sig ι E (.inst νs) (.inst νs) (.inst D qs ls ps as) A₂) :
    ∃ (ls₂ : List (Level 0)) (as₂ : InstanceArgs 0 [] decl.scope)
      (_ : ls₂.length = decl.levels), A₂ = .inst D qs ls₂ ps as₂ ∧ Level.ListEquiv ls ls₂ ∧
      ∃ a₁ a₂ : InstanceArgs 0 [] decl.scope,
        ValidCtx₀ sig ι ((decl.params hqp.inst).atLevels fun x => (ls.getFin hl x).closedValue) ∧
        EqSubst sig ι ((decl.params hqp.inst).atLevels fun x => (ls.getFin hl x).closedValue)
          ((a₁.uniform decl.varying).withVarying (as.varying decl.varying)).toSubst
          ((a₂.uniform decl.varying).withVarying (as₂.varying decl.varying)).toSubst ∧
        ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors, ∀ bs₁ bs₂ : Args 0 [] decl.varyingParams,
          EqSubst sig ι ((decl.params hqp.inst).atLevels fun x => (ls.getFin hl x).closedValue)
            ((a₁.uniform decl.varying).withVarying bs₁).toSubst
            ((a₂.uniform decl.varying).withVarying bs₂).toSubst →
          NestTelPos sig ι E
            (decl.EqualInstances sig ι hqp (fun x => (ls.getFin hl x).closedValue) as as₂ a₁ a₂)
            (Nest.marks decl.names id) (Nest.marks decl.names id)
            (Nesting.ofArgs νs) (Nesting.ofArgs νs)
            ((c.fields hqp.inst).atLevels fun x => (ls.getFin hl x).closedValue)
            ((as.uniform decl.varying).withVarying bs₁).toSubst
            ((as₂.uniform decl.varying).withVarying bs₂).toSubst := by
  generalize hA : Term.inst D qs ls ps as = A at hP
  cases hP with
  | data h₂ _ hl₂ hls a₁ a₂ hctx ha hS =>
    injection hA with _ _ hD hqs hls' hps has
    subst hD hqs hls' hps
    obtain ⟨rfl, hT⟩ := hd.hasDataType_unique h h₂
    cases eq_of_heq hT
    cases eq_of_heq has
    exact ⟨_, _, hls.length_eq.symm.trans hl, rfl, hls, a₁, a₂, hctx, ha, hS⟩
  | codata h₂ => exact (hd.inst_data_codata h h₂ hA).elim

/-- The fields of a telescope at any substitution and at any terms have recursive results when some
terms rebuild them at one substitution and at some terms, which gives each of its recursive fields
the shape of an instance whose last `nv` parameters vary. -/
theorem Telescope.exists_resultTerms_of_resumed {k : Nat} {names : List Name} {r : Grade}
    {qs : List Quality} {ls : List (Level k)} {πs : List Grade} {κ : Universe k} {nv : Nat}
    {μ : Nest Name}
    {Γ : Scope} {Ss : States k Γ} {gs : DestructorBranches k Γ} {v : Lifting.Variables}
    {ρ : Lifting k Γ Γ}
    (φ : Name → Term k
      ((Γ.extend (List.replicate nv (⟨.zero, .zero⟩ : Parameter)).length).extend 1))
    (names' : List Name) {k' : Nat} (L : Fin k' → Level k) :
    {Δ : Scope} → {ps : List Parameter} → (Θ : Telescope k' Δ ps) → (θ₁ θ₂ : Subst k Γ Δ) →
      (ts₁ ts₂ : Args k Γ ps) → {νs : List (Nest Name)} → {ys ws : Terms k Γ} →
      Terms.Resumed sig names r qs ls πs κ nv μ Ss gs (Θ.nest names') νs
        (((Θ.substLevels L).subst θ₁).typesAt ts₁) ts₁.terms ys ws →
      ∃ rs : Args k Γ (Telescope.nestResultParams (Θ.nest names') ps),
        Terms.ResultTerms sig v ρ φ (Θ.nest names') ps (((Θ.substLevels L).subst θ₂).typesAt ts₂)
          ts₂.terms rs
  | _, [], .nil, _, _, .nil, .nil, _, _, _, h => by
    cases h
    exact ⟨.nil, .nil⟩
  | _, _ :: _, .cons _ _ B Θ, θ₁, θ₂, .cons t₁ ts₁, .cons t₂ ts₂, νs, ys, ws, h => by
    have hΘ : ∀ (θ : Subst k Γ _) (t : Term k Γ),
        ((Θ.substLevels L).subst (Subst.lift θ)).subst₀ (Subst₀.single t) =
          (Θ.substLevels L).subst
            (fun x => (Subst.lift θ x).subst (Subst.liftN _ (Subst₀.toSubst (Subst₀.single t)))) :=
      fun θ t => by
        rw [Telescope.subst₀_eq_subst]
        exact Telescope.subst_subst_of (fun _ => rfl) _
    have h' : Terms.Resumed sig names r qs ls πs κ nv μ Ss gs (B.blockNest names' :: Θ.nest names')
        νs (.cons ((B.substLevels L).subst θ₁) (((Θ.substLevels L).subst
          (fun x => (Subst.lift θ₁ x).subst
            (Subst.liftN _ (Subst₀.toSubst (Subst₀.single t₁))))).typesAt ts₁))
        (.cons t₁ ts₁.terms) ys ws := by
      rw [← hΘ]
      exact h
    show ∃ rs : Args k Γ (Telescope.nestResultParams (B.blockNest names' :: Θ.nest names') _),
      Terms.ResultTerms sig v ρ φ (B.blockNest names' :: Θ.nest names') _
        (.cons ((B.substLevels L).subst θ₂) ((((Θ.substLevels L).subst
          (Subst.lift θ₂)).subst₀ (Subst₀.single t₂)).typesAt ts₂)) (.cons t₂ ts₂.terms) rs
    rw [hΘ]
    cases hn : B.blockNest names' with
    | plain =>
      rw [hn] at h'
      cases h' with
      | plain h' =>
        obtain ⟨rs, hr⟩ := Telescope.exists_resultTerms_of_resumed (v := v) (ρ := ρ) φ names' L Θ _
            (fun x => (Subst.lift θ₂ x).subst (Subst.liftN _ (Subst₀.toSubst (Subst₀.single t₂))))
            ts₁ ts₂ h'
        exact ⟨rs, .plain hr⟩
      | positioned _ _ h' =>
        obtain ⟨rs, hr⟩ := Telescope.exists_resultTerms_of_resumed (v := v) (ρ := ρ) φ names' L Θ _
            (fun x => (Subst.lift θ₂ x).subst (Subst.liftN _ (Subst₀.toSubst (Subst₀.single t₂))))
            ts₁ ts₂ h'
        exact ⟨rs, .plain hr⟩
    | inst ms =>
      rw [hn] at h'
      cases h'
    | direct D =>
      have hb := (Term.blockNest_eq_direct B).1 hn
      cases B with
      | inst D' qs₀ ls₀ ps₀ as₀ =>
        rw [hn] at h'
        cases h' with
        | recursive hΔ h' =>
          obtain ⟨rs, hr⟩ := Telescope.exists_resultTerms_of_resumed (v := v) (ρ := ρ) φ names' L
            Θ _
            (fun x => (Subst.lift θ₂ x).subst (Subst.liftN _ (Subst₀.toSubst (Subst₀.single t₂))))
            ts₁ ts₂ h'
          obtain ⟨Ξ, rfl⟩ := hΔ
          exact ⟨.cons _ rs, .recursive hr⟩
      | _ => simp [Term.blockName] at hb

/-- The resumption of a term at an instance of a data type is the map of its block at the term,
whose parameters with positions are uniform and whose branches rebuild each constructor. -/
theorem Term.Resumed.inst_data (hd : sig.Distinct) {names : List Name} {r : Grade}
    {qs : List Quality} {ls : List (Level 0)} {ps : List Grade} {κ : Universe 0} {χ : Grade}
    {decl : TypeDeclaration} {D : Name}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasDataType D decl T) {qs₀ : List Quality} {ps₀ : List Grade}
    (hqp : Instance.AsMany decl.sorts decl.grades qs₀ ps₀) {ls' : List (Level 0)}
    (hl : ls'.length = decl.levels) {as' : InstanceArgs 0 [] decl.scope}
    {νs : List (Nest Name)} {Ss : States 0 []} {gs : DestructorBranches 0 []} {t w : Term 0 []}
    (hr : Term.Resumed sig names r qs ls ps κ χ Ss gs (.inst νs) (.inst D qs₀ ls' ps₀ as') t w) :
    ∃ (Cs : Motives 0 []) (us : Branches 0 []),
      w = .recursor Grade.one Grade.one Grade.one D qs₀ ls' ps₀
        (InstanceArgs.positionsIn names κ r Ss νs as') t
        ((decl.sort hqp.inst).substLevels (ls'.getFin hl)) Cs us ∧
      as'.InstancesAt νs ∧
      (∀ (e : Scope.Entry) (x : Var decl.scope e), Nesting.ofArgs νs x ≠ .plain →
        x.level < decl.uniformScope.length ∧ decl.DataMapAt x.level ∧
        ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors, (c.fields hqp.inst).Positive
          (fun D i => D ∈ decl.names → i < decl.uniformScope.length) x) ∧
      (∀ i j (T' : DataType decl.sorts decl.grades decl.levels decl.scope)
        (con : Constructor decl.sorts decl.grades decl.levels decl.scope),
        decl.cases[i]? = some (j, T', con) →
          us.grades i = (con.nestResultParams hqp.inst decl.names).map Parameter.usage ∧ ∃ ws,
          us.get i = some ⟨decl.varyingParams.length, (con.params hqp.inst).length,
            (con.nestResultParams hqp.inst decl.names).length,
            .ctor T'.name qs₀ ls' ps₀
              (((as'.boundVarying decl.varying).rename (Ren.weakenN _)).rename (Ren.weakenN _))
              con.name ws⟩) ∧
      (∀ i j (T' : DataType decl.sorts decl.grades decl.levels decl.scope)
        (con : Constructor decl.sorts decl.grades decl.levels decl.scope) ws,
        decl.cases[i]? = some (j, T', con) →
          us.get i = some ⟨decl.varyingParams.length, (con.params hqp.inst).length,
            (con.nestResultParams hqp.inst decl.names).length,
            .ctor T'.name qs₀ ls' ps₀
              (((as'.boundVarying decl.varying).rename (Ren.weakenN _)).rename (Ren.weakenN _))
              con.name ws⟩ →
          Terms.Resumed sig names r qs ls ps κ decl.varying (Nest.ofArgs νs)
            (((Ss.rename (Ren.weakenN _)).rename (Ren.weakenN _)).rename (Ren.weakenN _))
            (((gs.rename (Ren.weakenN _)).rename (Ren.weakenN _)).rename (Ren.weakenN _))
            ((con.fields hqp.inst).nest decl.names)
            ((con.fields hqp.inst).nestIn (fun _ => none) (Nesting.ofArgs νs))
            ((((con.fieldsAt hqp.inst (ls'.getFin hl) (as'.boundVarying decl.varying)).rename
              (Ren.weakenN (con.params hqp.inst).length)).typesAt (Args.bound _)).rename
              (Ren.weakenN (con.nestResultParams hqp.inst decl.names).length))
            ((Args.bound (con.params hqp.inst)).terms.rename (Ren.weakenN _))
            (Args.bound (con.nestResultParams hqp.inst decl.names)).terms ws) := by
  generalize hA : Term.inst D qs₀ ls' ps₀ as' = A at hr
  cases hr with
  | data h' _ _ has hpos _ _ _ hus hut =>
    injection hA with _ hΔ hD hqs hls hps has'
    subst hD hqs hls hps
    obtain ⟨rfl, hT⟩ := hd.hasDataType_unique h h'
    cases eq_of_heq hT
    cases eq_of_heq has'
    exact ⟨_, _, rfl, has, hpos, hus, hut⟩
  | codata h' =>
    injection hA with _ _ hD
    subst hD
    exact (hd.not_hasDataType_hasCodataType h h').elim

/-- The recursor of a data map, at closed arguments that vary of its instance, has recursive results
on a constructor, and rebuilds it from the resumptions of its fields, which `Terms.Resumed` gives at
the terms of its fields and at their recursive results. -/
theorem Term.Resumed.data_red {names : List Name} {r : Grade} {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} {κ : Universe 0} {Ss : States 0 []}
    {gs : DestructorBranches 0 []} {decl : TypeDeclaration}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} {E : Name} {qs' : List Quality}
    {ls' : List (Level 0)} {ps' : List Grade} {as : InstanceArgs 0 [] decl.scope}
    {νs : List (Nest Name)} {Cs : Motives 0 []} {us : Branches 0 []}
    (h : sig.HasDataType E decl T) (hqp : Instance.AsMany decl.sorts decl.grades qs' ps')
    (hl : ls'.length = decl.levels)
    (hus : ∀ i j (T' : DataType decl.sorts decl.grades decl.levels decl.scope)
      (con : Constructor decl.sorts decl.grades decl.levels decl.scope),
      decl.cases[i]? = some (j, T', con) →
        us.grades i = (con.nestResultParams hqp.inst decl.names).map Parameter.usage ∧ ∃ ws,
        us.get i = some ⟨decl.varyingParams.length, (con.params hqp.inst).length,
          (con.nestResultParams hqp.inst decl.names).length,
          .ctor T'.name qs' ls' ps'
            (((as.boundVarying decl.varying).rename (Ren.weakenN _)).rename (Ren.weakenN _))
            con.name ws⟩)
    (hut : ∀ i j (T' : DataType decl.sorts decl.grades decl.levels decl.scope)
      (con : Constructor decl.sorts decl.grades decl.levels decl.scope) ws,
      decl.cases[i]? = some (j, T', con) →
        us.get i = some ⟨decl.varyingParams.length, (con.params hqp.inst).length,
          (con.nestResultParams hqp.inst decl.names).length,
          .ctor T'.name qs' ls' ps'
            (((as.boundVarying decl.varying).rename (Ren.weakenN _)).rename (Ren.weakenN _))
            con.name ws⟩ →
        Terms.Resumed sig names r qs ls ps κ decl.varying (Nest.ofArgs νs)
          (((Ss.rename (Ren.weakenN _)).rename (Ren.weakenN _)).rename (Ren.weakenN _))
          (((gs.rename (Ren.weakenN _)).rename (Ren.weakenN _)).rename (Ren.weakenN _))
          ((con.fields hqp.inst).nest decl.names)
          ((con.fields hqp.inst).nestIn (fun _ => none) (Nesting.ofArgs νs))
          ((((con.fieldsAt hqp.inst (ls'.getFin hl) (as.boundVarying decl.varying)).rename
            (Ren.weakenN (con.params hqp.inst).length)).typesAt (Args.bound _)).rename
            (Ren.weakenN (con.nestResultParams hqp.inst decl.names).length))
          ((Args.bound (con.params hqp.inst)).terms.rename (Ren.weakenN _))
          (Args.bound (con.nestResultParams hqp.inst decl.names)).terms ws)
    {i j : Nat} {T' : DataType decl.sorts decl.grades decl.levels decl.scope}
    {con : Constructor decl.sorts decl.grades decl.levels decl.scope}
    (hi : decl.cases[i]? = some (j, T', con)) (a : InstanceArgs 0 [] decl.scope)
    (ts : Args 0 [] (con.params hqp.inst)) {r' ς χ : Grade} {κ' : Universe 0}
    (hκ : κ'.quality = .type) {D' : Name} {qs'' : List Quality} {ls'' : List (Level 0)}
    {ps'' : List Grade} {Δ : Scope} {as'' : InstanceArgs 0 [] Δ} :
    ∃ (rs : Args 0 [] (con.nestResultParams hqp.inst decl.names)) (ws : Terms 0 []),
      Constructor.ResultTerms sig ⟨κ'.quality, r', ς⟩ con hqp.inst decl.names (ls'.getFin hl) a
        (Lifting.ofMotives decl.names qs' ls' ps'
          (decl.varyingTelescope hqp.inst (ls'.getFin hl) a) a κ'.level χ Cs)
        (Term.recursorAt r' ς χ qs' ls' ps' a κ' Cs us) ts rs ∧
      Red sig
        (.recursor r' ς χ D' qs' ls' ps' a (.ctor T'.name qs'' ls'' ps'' as'' con.name ts.terms) κ'
          Cs us)
        (.ctor T'.name qs' ls' ps' ((as.uniform decl.varying).withVarying (a.varying decl.varying))
          con.name ws) ∧
      Terms.Resumed sig names r qs ls ps κ decl.varying (Nest.ofArgs νs) Ss gs
        ((con.fields hqp.inst).nest decl.names)
        ((con.fields hqp.inst).nestIn (fun _ => none) (Nesting.ofArgs νs))
        ((con.fieldsAt hqp.inst (ls'.getFin hl)
          ((as.uniform decl.varying).withVarying (a.varying decl.varying))).typesAt ts)
        ts.terms rs.terms ws := by
  obtain ⟨-, ws, hu⟩ := hus i j T' con hi
  have hR := hut i j T' con ws hi hu
  let σ : Subst 0 [] [] := fun x => by cases x
  have hσ : ∀ {e} (x : Var [] e), σ x = Var.eta x := fun x => by cases x
  have hargs : ∀ rs : Args 0 [] (con.nestResultParams hqp.inst decl.names),
      (((as.boundVarying decl.varying).rename (Ren.weakenN _)).rename (Ren.weakenN _)).subst
        (Subst.append (Subst.append (Subst.append σ (a.varying decl.varying).toSubst)
          ts.toSubst) rs.toSubst) =
      (as.uniform decl.varying).withVarying (a.varying decl.varying) := fun rs => by
    rw [InstanceArgs.subst_rename_of (α := Ren.weakenN _) (fun y => Subst.append_weakenN _ _ y),
      InstanceArgs.subst_rename_of (α := Ren.weakenN _) (fun y => Subst.append_weakenN _ _ y),
      InstanceArgs.boundVarying_subst_append, InstanceArgs.subst_id_of hσ]
  have hSs : ∀ {Γ₁ Γ₂ Γ₃ : Scope} (α₁ : Ren Γ₁ []) (α₂ : Ren Γ₂ Γ₁) (α₃ : Ren Γ₃ Γ₂)
      (θ : Subst 0 [] Γ₃) (Ss : States 0 []), (((Ss.rename α₁).rename α₂).rename α₃).subst θ = Ss :=
    fun α₁ α₂ α₃ θ Ss => by
      rw [States.subst_rename_of (fun _ => rfl), States.subst_rename_of (fun _ => rfl),
        States.subst_rename_of (Ξ := []) (θ' := fun x => by cases x) (fun x => by cases x),
        States.subst_id_of (fun x => by cases x)]
  have hgs : ∀ {Γ₁ Γ₂ Γ₃ : Scope} (α₁ : Ren Γ₁ []) (α₂ : Ren Γ₂ Γ₁) (α₃ : Ren Γ₃ Γ₂)
      (θ : Subst 0 [] Γ₃) (gs : DestructorBranches 0 []),
      (((gs.rename α₁).rename α₂).rename α₃).subst θ = gs :=
    fun α₁ α₂ α₃ θ gs => by
      rw [DestructorBranches.subst_rename_of (fun _ => rfl),
        DestructorBranches.subst_rename_of (fun _ => rfl),
        DestructorBranches.subst_rename_of (Ξ := []) (θ' := fun x => by cases x)
          (fun x => by cases x),
        DestructorBranches.subst_id_of (fun x => by cases x)]
  have hb : ∀ {Γ : Scope} (θ : Subst 0 [] Γ) {ps : List Parameter} (xs : Args 0 [] ps),
      (Args.bound (Γ := Γ) ps).subst (Subst.append θ xs.toSubst) = xs := fun θ _ xs => by
    rw [← Args.subst_append, Args.bound_subst, Args.bound_subst_toSubst]
  have hR' : ∀ rs : Args 0 [] (con.nestResultParams hqp.inst decl.names),
      Terms.Resumed sig names r qs ls ps κ decl.varying (Nest.ofArgs νs) Ss gs
        ((con.fields hqp.inst).nest decl.names)
        ((con.fields hqp.inst).nestIn (fun _ => none) (Nesting.ofArgs νs))
        ((con.fieldsAt hqp.inst (ls'.getFin hl)
          ((as.uniform decl.varying).withVarying (a.varying decl.varying))).typesAt ts)
        ts.terms rs.terms
        (ws.subst (Subst.append (Subst.append (Subst.append σ (a.varying decl.varying).toSubst)
          ts.toSubst) rs.toSubst)) := fun rs => by
    have hR' := Terms.Resumed.subst hR (Subst.append (Subst.append
      (Subst.append σ (a.varying decl.varying).toSubst) ts.toSubst) rs.toSubst)
    rw [hSs, hgs] at hR'
    rw [Terms.subst_rename_of (α := Ren.weakenN _) (fun y => Subst.append_weakenN _ _ y),
      Telescope.typesAt_subst,
      Telescope.subst_rename_of (α := Ren.weakenN _) (fun y => Subst.append_weakenN _ _ y),
      Constructor.fieldsAt_subst, InstanceArgs.boundVarying_subst_append,
      InstanceArgs.subst_id_of hσ, hb,
      Terms.subst_rename_of (α := Ren.weakenN _) (fun y => Subst.append_weakenN _ _ y),
      ← Args.terms_subst, hb, ← Args.terms_subst, hb] at hR'
    exact hR'
  have hne : ∀ ps : List Parameter, Nonempty (Args 0 [] ps) := fun ps => by
    induction ps with
    | nil => exact ⟨.nil⟩
    | cons _ _ ih =>
      obtain ⟨xs⟩ := ih
      exact ⟨.cons (.sort κ) xs⟩
  obtain ⟨rs₀⟩ := hne (con.nestResultParams hqp.inst decl.names)
  obtain ⟨rs, hrs⟩ := Telescope.exists_resultTerms_of_resumed
    (v := ⟨κ'.quality, r', ς⟩)
    (ρ := Lifting.ofMotives decl.names qs' ls' ps'
      (decl.varyingTelescope hqp.inst (ls'.getFin hl) a) a κ'.level χ Cs)
    (Term.recursorAt r' ς χ qs' ls' ps' a κ' Cs us) decl.names (ls'.getFin hl)
    (con.fields hqp.inst) _ a.toSubst ts ts (hR' rs₀)
  have hu0 : (Term.ctor T'.name qs' ls' ps'
      (((as.boundVarying decl.varying).rename (Ren.weakenN _)).rename (Ren.weakenN _))
      con.name ws : Term 0 (((Scope.extend [] decl.varyingParams.length).extend
        (con.params hqp.inst).length).extend
          (con.nestResultParams hqp.inst decl.names).length)).subst
        (Subst.liftN _ (Subst.liftN _ (Subst.liftN _ σ))) =
      .ctor T'.name qs' ls' ps'
        (((as.boundVarying decl.varying).rename (Ren.weakenN _)).rename (Ren.weakenN _))
        con.name ws :=
    Term.subst_id_of (Subst.liftN_id_of _ (Subst.liftN_id_of _ (Subst.liftN_id_of _ hσ))) _
  have hv := Term.instantiateTerms₃_subst_append σ (Term.ctor T'.name qs' ls' ps'
      (((as.boundVarying decl.varying).rename (Ren.weakenN _)).rename (Ren.weakenN _))
      con.name ws) (a.varying decl.varying) ts rs
  rw [hu0] at hv
  have hred : Red sig (.recursor r' ς χ D' qs' ls' ps' a
      (.ctor T'.name qs'' ls'' ps'' as'' con.name ts.terms) κ' Cs us) _ :=
    Red.iota (sig := sig) h.1 hi rfl rfl hqp hl hu hrs
    (by rw [InstanceArgs.varyingTerms_varyingParams]; exact hv) hκ
  refine ⟨rs, _, hrs, ?_, hR' rs⟩
  have e : (Term.ctor T'.name qs' ls' ps'
      (((as.boundVarying decl.varying).rename (Ren.weakenN _)).rename (Ren.weakenN _))
      con.name ws).subst (Subst.append (Subst.append
        (Subst.append σ (a.varying decl.varying).toSubst) ts.toSubst) rs.toSubst) =
      .ctor T'.name qs' ls' ps' ((as.uniform decl.varying).withVarying (a.varying decl.varying))
        con.name (ws.subst (Subst.append (Subst.append
          (Subst.append σ (a.varying decl.varying).toSubst) ts.toSubst) rs.toSubst)) := by
    rw [← hargs rs]
    rfl
  exact e ▸ hred


/-! ## Equal Terms of a Data Type

Two equal terms of an instance of a data type compute to values that the equality of its block
relates, and a term of an instance of a proposition declared as a data type makes it true. -/

section

variable {ι : Interpretation}

/-- A recursive field of a constructor whose instances at two substitutions are related by
`TypeDeclaration.EqualInstances`, at the arguments that vary `b̄₁` and `b̄₂`, is at the first one an
instance of the block at the uniform arguments of `ā₁` and at `b̄₁`, and at its positions the same
instance at the types of the positions, when its nesting is that of the arguments and only the
uniform parameters have positions; the arguments that vary of the instances at the positions are
`b̄₁` and `b̄₂`. -/
theorem TypeDeclaration.EqualInstances.positions_inv {ι : Interpretation} {decl : TypeDeclaration}
    {qs : List Quality} {ps : List Grade} {hqp : Instance.AsMany decl.sorts decl.grades qs ps}
    {ρ : Fin decl.levels → Nat} {as₁ as₂ a₁ a₂ : InstanceArgs 0 [] decl.scope} {names : List Name}
    {κ : Universe 0} {r : Grade} {Ss₁ Ss₂ : States 0 []} {νs : List (Nest Name)}
    (hu : ∀ (e : Scope.Entry) (x : Var decl.scope e), Nesting.ofArgs νs x ≠ .plain →
      x.level < decl.uniformScope.length)
    {marks : Name → Nat → Prop} {Ψ : Scope} {Λ : Nesting Name Ψ} {σ σ' θ₂ θ₂' : Subst 0 [] Ψ}
    (hσ : Subst.PositionsOf names κ r Grade.one Ss₁ Λ σ σ')
    (hθ : Subst.PositionsOf names κ r Grade.one Ss₂ Λ θ₂ θ₂') {B : Term decl.levels Ψ}
    (L : Fin decl.levels → Level 0) (hBμ : B.nest (fun _ => none) @Λ = Nest.ofArgs νs)
    (hBpos : ∀ (e : Scope.Entry) (x : Var Ψ e), Λ x ≠ .plain → Term.Positive marks x B) {D : Name}
    (hP : decl.EqualInstances sig ι hqp ρ as₁ as₂ a₁ a₂ D ((B.substLevels L).subst σ)
      ((B.substLevels L).subst θ₂))
    {Ξ₁ Ξ₂ : Scope} {qs₁ qs₂ : List Quality} {ls₁ ls₂ : List (Level 0)} {ps₁ ps₂ : List Grade}
    {b₁ : InstanceArgs 0 [] (Ξ₁.extend decl.varying)}
    {b₂ : InstanceArgs 0 [] (Ξ₂.extend decl.varying)}
    (hb₁ : Term.LevelEquiv ((B.substLevels L).subst σ') (.inst D qs₁ ls₁ ps₁ b₁))
    (hb₂ : Term.LevelEquiv ((B.substLevels L).subst θ₂') (.inst D qs₂ ls₂ ps₂ b₂)) :
    ∃ bs₁ bs₂ : Args 0 [] decl.varyingParams,
      EqSubst sig ι ((decl.params hqp.inst).atLevels ρ)
        ((a₁.uniform decl.varying).withVarying bs₁).toSubst
        ((a₂.uniform decl.varying).withVarying bs₂).toSubst ∧
      Term.LevelEquiv ((B.substLevels L).subst σ')
        (.inst D qs (List.ofFn fun i => Level.ofNat (ρ i)) ps
          (InstanceArgs.positionsIn names κ r Ss₁ νs
            ((as₁.uniform decl.varying).withVarying bs₁))) ∧
      Term.LevelEquiv ((B.substLevels L).subst σ)
        (.inst D qs (List.ofFn fun i => Level.ofNat (ρ i)) ps
          ((as₁.uniform decl.varying).withVarying bs₁)) ∧
      Args.LevelEquiv bs₁ (b₁.varying decl.varying) ∧
      Args.LevelEquiv bs₂ (b₂.varying decl.varying) := by
  obtain ⟨bs₁, bs₂, hEq, hB₁, hB₂⟩ := hP
  rw [TypeDeclaration.blockInstance_atLevels_toSubst] at hB₁ hB₂
  have e₁ := Term.subst_positionsOf L B hσ hBpos
  have e₂ := Term.subst_positionsOf L B hθ hBpos
  rw [hBμ] at e₁ e₂
  obtain ⟨lsx, ax, hBx, hlsx, haxs⟩ := hB₁.inst_inv_right
  obtain ⟨lsy, ay, hBy, -, hays⟩ := hB₂.inst_inv_right
  rw [hBx, Term.positionsIn_ofArgs_inst] at e₁
  rw [hBy, Term.positionsIn_ofArgs_inst] at e₂
  rw [e₁] at hb₁ ⊢
  rw [e₂] at hb₂
  have hv₁ := Term.LevelEquiv.inst_varying (Δ := decl.uniformScope) (n := decl.varying) hb₁
  have hv₂ := Term.LevelEquiv.inst_varying (Δ := decl.uniformScope) (n := decl.varying) hb₂
  rw [InstanceArgs.varying_positionsIn _ _ _ _ _ _ _ hu] at hv₁ hv₂
  have hbs₁ : Args.LevelEquiv bs₁ (ax.varying decl.varying) :=
    InstanceArgs.varying_withVarying (as₁.uniform decl.varying) bs₁ ▸
      (haxs.symm.split decl.varying).2
  have hbs₂ : Args.LevelEquiv bs₂ (ay.varying decl.varying) :=
    InstanceArgs.varying_withVarying (as₂.uniform decl.varying) bs₂ ▸
      (hays.symm.split decl.varying).2
  exact ⟨bs₁, bs₂, hEq, .inst D qs ps hlsx (InstanceArgs.LevelEquiv.positionsIn names r κ.quality
    (Level.equivalence.refl _) (States.LevelEquiv.refl _) νs haxs), hB₁, hbs₁.trans hv₁,
    hbs₂.trans hv₂⟩

/-- The equality of the terms of a field in a sort of propositions relates two terms when it relates
any two: it is the truth of the proposition. -/
theorem FieldRel.prop_const {n : Nat} {below : LevelRel.Below n} {s : Quality} {v : Term 0 []}
    {F : TermRel} (hs : s = .prop) :
    FieldRel sig ι n below s v F → ∀ x₁ y₁ x₂ y₂, F x₁ y₁ → F x₂ y₂
  | .univ h _ | .univBelow h _ _ _ => nomatch hs.symm.trans h
  | .prop _ | .propBelow _ _ _ => fun _ _ _ _ h => h

/-- Two equal terms of an instance of a data type in a universe of types compute to values that the
equality `(eq_μ)` of its block relates, at the relation and the equalities of its fields that its
equality reads. -/
theorem ValidEqTerm₀.data_blockRel {decl : TypeDeclaration} {D : Name}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasDataType D decl T) {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (hs : (decl.sort hqp.inst).quality = .type) {as : InstanceArgs 0 [] decl.scope}
    {t₁ t₂ : Term 0 []} (ht : ValidEqTerm₀ sig ι t₁ t₂ (.inst D qs ls ps as)) :
    ∃ (n : Nat) (E : IndexRel (Term 0 []))
      (S : BlockFamily → Constructor decl.sorts decl.grades decl.levels decl.scope → Term 0 [] →
        FieldsRel),
      decl.IndexData qs ls ps E ∧ E D (.inst D qs ls ps as) (.inst D qs ls ps as) ∧
      (∀ X : BlockFamily, X.Respects E → ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors,
        ∀ (ls' : List (Level 0)) (hl' : ls'.length = decl.levels)
          (as' : InstanceArgs 0 [] decl.scope),
        E T'.name (.inst T'.name qs ls' ps as') (.inst T'.name qs ls' ps as') →
        TelRel sig ι n (fun m _ => levelRel sig ι m) .type
          (fun i => ((c.fields hqp.inst).nestAt decl.names i).map (X.leaf sig ι))
          (c.fieldsAt hqp.inst (ls'.getFin hl') as') (S X c (.inst T'.name qs ls' ps as'))) ∧
      DataType.BlockBisim decl.dataTypes E S ∧ Family.Mono E (DataType.blockStep decl.dataTypes S) ∧
      ∃ v₁ v₂, Computesι sig ι t₁ v₁ ∧ Computesι sig ι t₂ v₂ ∧
        DataType.blockRel decl.dataTypes E S D (.inst D qs ls ps as) v₁ v₂ := by
  obtain ⟨⟨hd, v, -, R, hv, -, hR, -⟩, hne, -⟩ := ht
  have hw : Computesι sig ι (.inst D qs ls ps as) (.inst D qs ls ps as) :=
    (Whnf.inst ..).computes
  cases Computesι.det hd hw hv
  obtain ⟨n, E, S, hE, hv₀, hS, hb, hm, hiff⟩ := HasEq.dataInst hd h hqp hs hR
  obtain ⟨v', w₁, w₂, R', hv', hw₁, hw₂, hR', hrel⟩ := hne fun ⟨v', hv', _, _, hP⟩ => by
    cases Computesι.det hd hw hv'
    exact nomatch hs.symm.trans (PropRel.dataInst_quality hd h hqp hP)
  cases Computesι.det hd hw hv'
  exact ⟨n, E, S, hE, hv₀, hS, hb, hm, w₁, w₂, hw₁, hw₂,
    (hiff w₁ w₂).1 ((HasEq.unique hd hR' hR w₁ w₂).1 hrel)⟩

/-- A term of an instance of a proposition declared as a data type makes the instance true by
`(true_μ)`, at the relation and the equalities of its fields that its truth reads. -/
theorem ValidEqTerm₀.dataProp_truth {decl : TypeDeclaration} {D : Name}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasDataType D decl T) {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (hs : (decl.sort hqp.inst).quality = .prop) {as : InstanceArgs 0 [] decl.scope}
    {t₁ t₂ : Term 0 []} (ht : ValidEqTerm₀ sig ι t₁ t₂ (.inst D qs ls ps as)) :
    ∃ (n : Nat) (E : IndexRel (Term 0 []))
      (S : BlockTruths → Constructor decl.sorts decl.grades decl.levels decl.scope → Term 0 [] →
        FieldsRel),
      decl.IndexData qs ls ps E ∧ E D (.inst D qs ls ps as) (.inst D qs ls ps as) ∧
      (∀ B : BlockTruths, B.Respects E → ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors,
        ∀ (ls' : List (Level 0)) (hl' : ls'.length = decl.levels)
          (as' : InstanceArgs 0 [] decl.scope),
        E T'.name (.inst T'.name qs ls' ps as') (.inst T'.name qs ls' ps as') →
        TelRel sig ι n (fun m _ => levelRel sig ι m) .prop
          (fun i => ((c.fields hqp.inst).nestAt decl.names i).map B.leaf)
          (c.fieldsAt hqp.inst (ls'.getFin hl') as') (S B c (.inst T'.name qs ls' ps as'))) ∧
      DataType.BlockBisim decl.dataTypes E S ∧
      Family.Mono E (DataType.blockTruthStep decl.dataTypes S) ∧
      DataType.blockTruth decl.dataTypes E S D (.inst D qs ls ps as) := by
  obtain ⟨⟨hd, v, -, R, hv, -, hR, -⟩, -, hprop⟩ := ht
  have hw : Computesι sig ι (.inst D qs ls ps as) (.inst D qs ls ps as) :=
    (Whnf.inst ..).computes
  cases Computesι.det hd hw hv
  cases hR with
  | univ n hU =>
    rw [levelRel_univ_iff] at hU
    cases hU with
    | data h' _ _ hv' hs' =>
      obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.dataInst_unique h h' hv'
      exact nomatch hs.symm.trans hs'
    | codata h' _ _ hv' => exact (hd.inst_data_codata h h' hv').elim
  | prop n b hP hRb =>
    have hP' := hP
    rw [levelRel_prop_iff] at hP'
    cases hP' with
    | data h' _ _ hv' _ _ E hE hv₀ S hS _ hb hm =>
      obtain ⟨rfl, rfl, -, rfl, rfl, rfl, ⟨⟩⟩ := hd.dataInst_unique h h' hv'
      obtain ⟨v', R', hv', hR', hrel⟩ := hprop ⟨_, hw, _, _, hP⟩
      cases Computesι.det hd hw hv'
      exact ⟨n, E, S, hE, hv₀, hS, hb, hm,
        (hRb t₁ t₂).1 ((HasEq.unique hd hR' (.prop n _ hP hRb) t₁ t₂).1 hrel)⟩
    | codata h' _ _ hv' => exact (hd.inst_data_codata h h' hv').elim

end

end

end Sic.Core
