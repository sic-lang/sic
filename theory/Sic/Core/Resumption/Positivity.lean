module

public import Sic.Core.Positivity
public import Sic.Core.Prelude
public import Sic.Core.Substitution.Closed
import Sic.Core.Positivity.Nesting
import Sic.Core.Positivity.Substitution
import Sic.Core.Substitution.Nesting

/-!
# Positions of a Strictly Positive Type

This module proves that a type, strictly positive in the variables whose nestings have a position,
substituted by the types of the positions of what a substitution gives these variables, is the type
substituted, with the types of the positions at its nesting.
The positions of the arguments of an instance of a codata type that has a map are thus those of the
results of its destructors, and of no other part of their types, which the meaning of a resumption
reads.
The uniform arguments of the arguments with the types of their positions are the uniform arguments
with the types of theirs, and their arguments that vary are the arguments that vary when only the
uniform parameters have positions.

ADE have no declared types, and no corecursor.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {k : Nat} (names : List Name) (κ : Universe k) (r χ : Grade)

theorem States.rename_eq_subst {Γ Δ : Scope} (α : Ren Γ Δ) (Ss : States k Δ) :
    Ss.rename α = Ss.subst (Ren.toSubst α) :=
  (States.subst_id_of (θ := fun x => Var.eta x) (fun _ => rfl) (Ss.rename α)).symm.trans
    (States.subst_rename_of (fun _ => rfl) Ss)

theorem Term.positionsIn_rename {Γ Δ : Scope} (α : Ren Γ Δ) (Ss : States k Δ) {ν : Nest Name}
    {T : Term k Δ} (hT : T.InstancesAt ν) :
    (T.positionsIn names κ r χ Ss ν).rename α =
      (T.rename α).positionsIn names κ r χ (Ss.rename α) ν := by
  rw [Term.rename_eq_subst, Term.rename_eq_subst, States.rename_eq_subst,
    Term.positionsIn_subst names κ r χ _ Ss hT]

theorem Term.positionsIn_plain {Γ : Scope} (Ss : States k Γ) (T : Term k Γ) :
    T.positionsIn names κ r χ Ss .plain = T := by
  simp only [Term.positionsIn]

theorem InstanceArgs.positionsIn_plain {Γ : Scope} (Ss : States k Γ) :
    {Δ : Scope} → (νs : List (Nest Name)) → (as : InstanceArgs k Γ Δ) →
      νs.all Nest.isPlain = true → InstanceArgs.positionsIn names κ r Ss νs as = as
  | _, [], _, _ => by simp only [InstanceArgs.positionsIn]
  | _, _ :: _, .nil, _ => by simp only [InstanceArgs.positionsIn]
  | _, ν :: νs, .snoc as B, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    simp only [InstanceArgs.positionsIn]
    rw [Nest.isPlain_iff.1 h.1, Term.positionsIn_plain,
      InstanceArgs.positionsIn_plain Ss νs as h.2]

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

theorem InstanceArgs.Positive.snoc_inv {marks : Name → Nat → Prop} {head : Nat → Prop} {Γ Δ : Scope}
    {e e' : Scope.Entry} {x : Var Γ e} {as : InstanceArgs k Γ Δ}
    {B : Term k (Γ.extend e'.params.length)}
    (h : InstanceArgs.Positive marks head x (InstanceArgs.snoc (e := e') as B)) :
    InstanceArgs.Positive marks head x as ∧ Term.Positive marks (x.weakenN e'.params.length) B := by
  cases h with
  | positive _ has hB => exact ⟨has, hB⟩
  | absent has hB => exact ⟨has, .absent hB⟩

/-- The substitution `σ'` gives each variable of `Ψ` the type of the positions of what `σ` gives
it, at its nesting in `Λ`, at the states `Ss` of the block whose names are `names`, and `σ` gives it
an instance at this nesting. -/
def Subst.PositionsOf {Γ Ψ : Scope} (Ss : States k Γ) (Λ : Nesting Name Ψ)
    (σ σ' : Subst k Γ Ψ) : Prop :=
  ∀ (e : Scope.Entry) (x : Var Ψ e), (σ x).InstancesAt (Λ x) ∧
    σ' x = (σ x).positionsIn names κ r χ (Ss.rename (Ren.weakenN e.params.length)) (Λ x)

variable {names κ r χ}

theorem Subst.PositionsOf.lift {Γ Ψ : Scope} {e₀ : Scope.Entry} {Ss : States k Γ}
    {Λ : Nesting Name Ψ} {σ σ' : Subst k Γ Ψ} (h : Subst.PositionsOf names κ r χ Ss Λ σ σ') :
    Subst.PositionsOf names κ r χ (Ss.rename (Ren.weaken (e := e₀)))
      (Nesting.lift (e := e₀) @Λ) (Subst.lift σ) (Subst.lift σ') := by
  intro e x
  cases x with
  | zero => exact ⟨trivial, (Term.positionsIn_plain names κ r χ _ _).symm⟩
  | succ y =>
    obtain ⟨hI, he⟩ := h e y
    dsimp only at hI he
    refine ⟨Term.instancesAt_rename _ hI, ?_⟩
    show (σ' y).rename _ = ((σ y).rename _).positionsIn names κ r χ _ (Λ y)
    rw [he, Term.positionsIn_rename names κ r χ _ _ hI]
    congr 1
    exact (States.rename_rename_of (α₃ := fun z => (Ren.weaken z).weakenN e.params.length)
        (fun z => Ren.liftN_weakenN _ _ z) Ss).trans
      (States.rename_rename_of (α₃ := fun z => (Ren.weaken z).weakenN e.params.length)
        (fun _ => rfl) Ss).symm

theorem Subst.PositionsOf.liftN {Γ Ψ : Scope} :
    (n : Nat) → {Ss : States k Γ} → {Λ : Nesting Name Ψ} → {σ σ' : Subst k Γ Ψ} →
      Subst.PositionsOf names κ r χ Ss Λ σ σ' →
      Subst.PositionsOf names κ r χ (Ss.rename (Ren.weakenN n)) (Nesting.liftN n @Λ)
        (Subst.liftN n σ) (Subst.liftN n σ')
  | 0, Ss, _, _, _, h => fun e x => by
    refine ⟨(h e x).1, (h e x).2.trans ?_⟩
    congr 1
    exact (States.rename_rename_of (fun _ => rfl) Ss).symm
  | n + 1, Ss, _, _, _, h => by
    have h' := Subst.PositionsOf.liftN (Γ := .var :: Γ) (Ψ := .var :: Ψ) n h.lift
    intro e x
    refine ⟨(h' e x).1, (h' e x).2.trans ?_⟩
    congr 1
    exact congrArg (fun S => States.rename (Ren.weakenN e.params.length) S)
      (States.rename_rename_of (fun _ => rfl) Ss)

/-- A type strictly positive in the variables whose nestings have a position, and whose nesting has
none, is substituted alike by the types of the positions, `Subst.PositionsOf`. -/
theorem Term.subst_positionsOf_plain {marks : Name → Nat → Prop} {k' : Nat} (L : Fin k' → Level k)
    {Ψ Γ : Scope} {B : Term k' Ψ} {Λ : Nesting Name Ψ} {Ss : States k Γ} {σ σ' : Subst k Γ Ψ}
    (h : Subst.PositionsOf names κ r χ Ss Λ σ σ')
    (hpos : ∀ (e : Scope.Entry) (x : Var Ψ e), Λ x ≠ .plain → Term.Positive marks x B)
    (hB : B.nest (fun _ => none) @Λ = .plain) :
    (B.substLevels L).subst σ' = (B.substLevels L).subst σ :=
  Term.subst_eq_of_avoids fun {e} y => by
    by_cases hy : Λ y = .plain
    · have he := (h e y).2
      dsimp only at he
      rw [he, hy, Term.positionsIn_plain]
      exact .inl rfl
    · exact .inr (((hpos e y hy).avoids hy hB).substLevels L)

mutual

/-- A type strictly positive in the variables whose nestings have a position, substituted by the
types of the positions, `Subst.PositionsOf`, is the type substituted, with the types of the
positions at its nesting, all of which the ownership `11ᵖ` requires, as below an instance of a type
that has a map. -/
theorem Term.subst_positionsOf {marks : Name → Nat → Prop} {k' : Nat} (L : Fin k' → Level k) :
    {Ψ Γ : Scope} → (B : Term k' Ψ) → {Λ : Nesting Name Ψ} → {Ss : States k Γ} →
      {σ σ' : Subst k Γ Ψ} → Subst.PositionsOf names κ r Grade.one Ss Λ σ σ' →
      (∀ (e : Scope.Entry) (x : Var Ψ e), Λ x ≠ .plain → Term.Positive marks x B) →
      (B.substLevels L).subst σ' =
        ((B.substLevels L).subst σ).positionsIn names κ r Grade.one Ss (B.nest (fun _ => none) @Λ)
  | _, _, .var x ts, Λ, Ss, σ, σ', h, hpos => by
    have hts : (ts.substLevels L).subst σ' = (ts.substLevels L).subst σ := by
      refine Args.subst_eq_of_avoids fun {e} y => ?_
      by_cases hy : Λ y = .plain
      · have he := (h e y).2
        dsimp only at he
        rw [he, hy, Term.positionsIn_plain]
        exact .inl rfl
      · exact .inr (((hpos e y hy).var_args).substLevels L)
    have hx := h _ x
    dsimp only at hx
    rw [Term.substLevels, Term.subst, Term.subst, hts, Term.nest, hx.2,
      Term.instantiate_eq_subst₀, Term.instantiate_eq_subst₀, Term.subst₀_eq_subst,
      Term.subst₀_eq_subst, Term.positionsIn_subst names κ r Grade.one _ _ hx.1,
      States.subst_rename_of (θ' := fun z => Var.eta z)
        (fun z => by
          show ((Args.toSubst₀ _) (z.weakenN _)).eta = _
          rw [Args.toSubst₀_weakenN]
          rfl),
      States.subst_id_of (fun _ => rfl)]
  | _, _, .inst D qs ls ps as, Λ, Ss, σ, σ', h, hpos => by
    have has := InstanceArgs.subst_positionsOf L as h fun e x hx => (hpos e x hx).inst_args
    rw [Term.substLevels, Term.subst, Term.subst, has, Term.nest]
    simp only [Nest.ofArgs]
    split
    · rename_i hall
      rw [InstanceArgs.positionsIn_plain names κ r _ _ _ hall, Term.positionsIn_plain]
    · simp only [Term.positionsIn]
  | _, _, .sort _, _, _, _, _, h, hpos | _, _, .const .., _, _, _, _, h, hpos
  | _, _, .ctor .., _, _, _, _, h, hpos | _, _, .recursor .., _, _, _, _, h, hpos
  | _, _, .obs .., _, _, _, _, h, hpos | _, _, .corec .., _, _, _, _, h, hpos
  | _, _, .equality .., _, _, _, _, h, hpos | _, _, .refl .., _, _, _, _, h, hpos
  | _, _, .transp .., _, _, _, _, h, hpos | _, _, .propExt .., _, _, _, _, h, hpos
  | _, _, .coind .., _, _, _, _, h, hpos =>
    (Term.subst_positionsOf_plain L h hpos rfl).trans
      (Term.positionsIn_plain names κ r Grade.one _ _).symm
termination_by structural _ _ B => B

/-- The arguments `ā` of an instance, as `Term.subst_positionsOf` states of a type. -/
theorem InstanceArgs.subst_positionsOf {marks : Name → Nat → Prop} {k' : Nat}
    (L : Fin k' → Level k) {head : Nat → Prop} :
    {Ψ Γ Δ : Scope} → (as : InstanceArgs k' Ψ Δ) → {Λ : Nesting Name Ψ} → {Ss : States k Γ} →
      {σ σ' : Subst k Γ Ψ} → Subst.PositionsOf names κ r Grade.one Ss Λ σ σ' →
      (∀ (e : Scope.Entry) (x : Var Ψ e), Λ x ≠ .plain → InstanceArgs.Positive marks head x as) →
      (as.substLevels L).subst σ' =
        InstanceArgs.positionsIn names κ r Ss (as.nest (fun _ => none) @Λ)
          ((as.substLevels L).subst σ)
  | _, _, _, .nil, _, _, _, _, _, _ => by
    simp only [InstanceArgs.substLevels, InstanceArgs.subst, InstanceArgs.nest,
      InstanceArgs.positionsIn]
  | Ψ, _, _, .snoc (e := e') as B, Λ, Ss, σ, σ', h, hpos => by
    simp only [InstanceArgs.substLevels, InstanceArgs.subst, InstanceArgs.nest,
      InstanceArgs.positionsIn]
    have hB : ∀ (e : Scope.Entry) (z : Var (Ψ.extend e'.params.length) e),
        Nesting.liftN _ @Λ z ≠ .plain → Term.Positive marks z B := fun e z hz => by
      obtain ⟨x, rfl, hx⟩ := Nesting.exists_of_liftN _ z hz
      exact (hpos e x hx).snoc_inv.2
    rw [InstanceArgs.subst_positionsOf L as h (fun e x hx => (hpos e x hx).snoc_inv.1),
      Term.subst_positionsOf L B (h.liftN _) hB]
termination_by structural _ _ _ as => as

end

theorem Subst.PositionsOf.snoc {Γ Ψ : Scope} {e₀ : Scope.Entry} {Ss : States k Γ}
    {Λ : Nesting Name Ψ} {θ θ' : Subst k Γ Ψ} (h : Subst.PositionsOf names κ r χ Ss Λ θ θ')
    (f : Term k (Γ.extend e₀.params.length)) :
    Subst.PositionsOf names κ r χ Ss (Nesting.lift (e := e₀) @Λ) (Subst.snoc θ f)
      (Subst.snoc θ' f) := fun e x =>
  match x with
  | .zero => ⟨trivial, (Term.positionsIn_plain names κ r χ _ _).symm⟩
  | .succ y => h e y

theorem Subst.PositionsOf.append {Γ : Scope} {Ss : States k []} {Λ : Nesting Name Γ}
    {θ θ₀ : Subst k [] Γ} (h : Subst.PositionsOf names κ r χ Ss Λ θ θ₀) {n : Nat}
    (τ : Subst k [] (Scope.extend [] n)) :
    Subst.PositionsOf names κ r χ Ss (Nesting.liftN n @Λ) (Subst.append θ τ)
      (Subst.append θ₀ τ) := fun e x => by
  rcases Var.cases_extend n x with ⟨y, rfl⟩ | ⟨z, rfl⟩
  · have hy := h e y
    dsimp only at hy ⊢
    rw [Subst.append_weakenN, Subst.append_weakenN, Nesting.liftN_weakenN]
    exact hy
  · have hz : Nesting.liftN n @Λ (Ren.liftN n Ren.empty z) = .plain :=
      (Nesting.liftN_rename n (ν := Nesting.plain) (fun _ y => by cases y) e z).trans
        (Nesting.liftN_plain n (fun _ _ => rfl) e z)
    dsimp only
    rw [Subst.append_liftN_empty, Subst.append_liftN_empty, hz, Term.positionsIn_plain]
    exact ⟨trivial, rfl⟩

/-- The substitutions of the scope of a destructor, from substitutions of the scope of the
destructors that give the types of the positions, and the same observations, do too. -/
theorem Destructors.Pos.positionsOf {k' : Nat} {Γ' : Scope} {d : Name} {p q ς : Grade}
    {ps' : List Parameter} (o : Name → (ps'' : List Parameter) → Term k (Γ'.extend ps''.length))
    {Ss : States k Γ'} :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors k' Γ ns} → {Ξ : Scope} →
      {Θ : Telescope k' Ξ ps'} → {B : Term k' (Ξ.extend ps'.length)} →
      {ψ : ResultOwnership Grade ps'.length} → (hd : Destructors.Pos d p q ς ds Ξ Θ B ψ) →
      {Λ : Nesting Name Γ} → {θ θ' : Subst k Γ' Γ} →
      Subst.PositionsOf names κ r χ Ss Λ θ θ' →
      Subst.PositionsOf names κ r χ Ss (hd.nesting @Λ) (hd.obsSubst o θ) (hd.obsSubst o θ')
  | _, _, _, _, _, _, _, .here, _, _, _, h => h
  | _, _, _, _, _, _, _, .there (d' := d') (ps' := ps'') hd, _, _, _, h =>
    hd.positionsOf o (h.snoc (e₀ := .secondOrder ps'' _) (o d' ps''))

/-- The arguments of an instance, which are instances at the positions of their nestings, and the
types of their positions, `InstanceArgs.positionsIn`, are substitutions that give the types of the
positions. -/
theorem InstanceArgs.positionsOf_toSubst {Γ : Scope} (Ss : States k Γ) :
    {Δ : Scope} → (νs : List (Nest Name)) → (as : InstanceArgs k Γ Δ) → as.InstancesAt νs →
      Subst.PositionsOf names κ r Grade.one Ss (Nesting.ofArgs νs) as.toSubst
        (InstanceArgs.positionsIn names κ r Ss νs as).toSubst
  | _, [], as, _ => fun e x => by
    refine ⟨?_, ?_⟩
    · cases x <;> trivial
    · simp only [InstanceArgs.positionsIn]
      cases x <;> exact (Term.positionsIn_plain names κ r Grade.one _ _).symm
  | _, _ :: _, .nil, _ => fun _ x => nomatch x
  | _, ν :: νs, .snoc as B, h => fun e x =>
    match x with
    | .zero => ⟨h.1, rfl⟩
    | .succ y => InstanceArgs.positionsOf_toSubst Ss νs as h.2 e y

theorem Destructors.Pos.positive {marks : Name → Nat → Prop} {α : Type} {d : Name}
    {p q ς : Grade} {ps' : List Parameter} :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors k Γ ns} → {Ξ : Scope} →
      {Θ : Telescope k Ξ ps'} → {B : Term k (Ξ.extend ps'.length)} →
      {ψ : ResultOwnership Grade ps'.length} → (hd : Destructors.Pos d p q ς ds Ξ Θ B ψ) →
      {Λ : Nesting α Γ} →
      (∀ (e : Scope.Entry) (x : Var Γ e), Λ x ≠ .plain → Destructors.Positive marks x ds) →
      ∀ (e : Scope.Entry) (z : Var (Ξ.extend ps'.length) e),
        Nesting.liftN ps'.length (hd.nesting @Λ) z ≠ .plain → Term.Positive marks z B
  | _, _, _, _, _, _, _, .here, _, h, e, z, hz => by
    obtain ⟨x, rfl, hx⟩ := Nesting.exists_of_liftN _ z hz
    exact (h e x hx).cons_inv.2.1
  | _, _, _, _, _, _, _, .there hd, Λ, h, e, z, hz =>
    hd.positive (Λ := Nesting.lift @Λ) (fun e x hx => by
      cases x with
      | zero => exact absurd rfl hx
      | succ x => exact (h e x hx).cons_inv.2.2) e z hz

/-- The telescope of a destructor strictly positive in the variables whose nestings have a
position avoids the variables of its scope whose nestings have one. -/
theorem Destructors.Pos.avoids {marks : Name → Nat → Prop} {α : Type} {d : Name}
    {p q ς : Grade} {ps' : List Parameter} :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors k Γ ns} → {Ξ : Scope} →
      {Θ : Telescope k Ξ ps'} → {B : Term k (Ξ.extend ps'.length)} →
      {ψ : ResultOwnership Grade ps'.length} → (hd : Destructors.Pos d p q ς ds Ξ Θ B ψ) →
      {Λ : Nesting α Γ} →
      (∀ (e : Scope.Entry) (x : Var Γ e), Λ x ≠ .plain → Destructors.Positive marks x ds) →
      ∀ (e : Scope.Entry) (z : Var Ξ e), hd.nesting @Λ z ≠ .plain → Θ.Avoids z
  | _, _, _, _, _, _, _, .here, _, h, e, z, hz => (h e z hz).cons_inv.1
  | _, _, _, _, _, _, _, .there hd, Λ, h, e, z, hz =>
    hd.avoids (Λ := Nesting.lift @Λ) (fun e x hx => by
      cases x with
      | zero => exact absurd rfl hx
      | succ x => exact (h e x hx).cons_inv.2.2) e z hz

/-- The telescope of a destructor of a codata type strictly positive in the parameters whose
arguments have positions, at the types of the positions of these arguments, is its telescope at the
arguments. -/
theorem Destructors.Pos.telescope_positionsIn {k' : Nat} {Γ' Δ : Scope} {d : Name}
    {p q ς : Grade} {ps' : List Parameter} {ns : List Name} {ds : Destructors k' Δ ns} {Ξ : Scope}
    {Θ : Telescope k' Ξ ps'} {B : Term k' (Ξ.extend ps'.length)}
    {ψ : ResultOwnership Grade ps'.length} (hd : Destructors.Pos d p q ς ds Ξ Θ B ψ)
    {marks : Name → Nat → Prop} {νs : List (Nest Name)}
    (hpos : ∀ (e : Scope.Entry) (x : Var Δ e), Nesting.ofArgs νs x ≠ .plain →
      Destructors.Positive marks x ds)
    (L : Fin k' → Level k) (o : Name → (ps'' : List Parameter) → Term k (Γ'.extend ps''.length))
    (Ss : States k Γ') {as : InstanceArgs k Γ' Δ} (has : as.InstancesAt νs) :
    (Θ.substLevels L).subst
        (hd.obsSubst o (InstanceArgs.positionsIn names κ r Ss νs as).toSubst) =
      (Θ.substLevels L).subst (hd.obsSubst o as.toSubst) :=
  Telescope.subst_eq_of_avoids fun {e} y => by
    have hp := (hd.positionsOf o
      (InstanceArgs.positionsOf_toSubst (names := names) (κ := κ) (r := r) Ss νs as
        has)) e y
    by_cases hy : hd.nesting (Nesting.ofArgs νs) y = .plain
    · refine .inl ?_
      have he := hp.2
      dsimp only at he
      rw [he, hy, Term.positionsIn_plain]
    · exact .inr ((hd.avoids hpos e y hy).substLevels L)

/-- The result of a destructor of a codata type strictly positive in the parameters whose arguments
have positions, at the types of the positions of these arguments, is its result at the arguments,
with the types of the positions at its nesting. -/
theorem Destructors.Pos.subst_positionsIn {k' : Nat} {Γ' Δ : Scope} {d : Name} {p q ς : Grade}
    {ps' : List Parameter} {ns : List Name} {ds : Destructors k' Δ ns} {Ξ : Scope}
    {Θ : Telescope k' Ξ ps'} {B : Term k' (Ξ.extend ps'.length)}
    {ψ : ResultOwnership Grade ps'.length} (hd : Destructors.Pos d p q ς ds Ξ Θ B ψ)
    {marks : Name → Nat → Prop} {νs : List (Nest Name)}
    (hpos : ∀ (e : Scope.Entry) (x : Var Δ e), Nesting.ofArgs νs x ≠ .plain →
      Destructors.Positive marks x ds)
    (L : Fin k' → Level k) (o : Name → (ps'' : List Parameter) → Term k (Γ'.extend ps''.length))
    (Ss : States k Γ') {as : InstanceArgs k Γ' Δ} (has : as.InstancesAt νs) :
    (B.substLevels L).subst (Subst.liftN ps'.length
        (hd.obsSubst o (InstanceArgs.positionsIn names κ r Ss νs as).toSubst)) =
      ((B.substLevels L).subst (Subst.liftN ps'.length (hd.obsSubst o as.toSubst))).positionsIn
        names κ r Grade.one (Ss.rename (Ren.weakenN ps'.length))
        (B.nest (fun _ => none) (Nesting.liftN ps'.length (hd.nesting (Nesting.ofArgs νs)))) :=
  Term.subst_positionsOf L B
    ((hd.positionsOf o (InstanceArgs.positionsOf_toSubst Ss νs as has)).liftN _)
    (hd.positive hpos)

end Sic.Core
