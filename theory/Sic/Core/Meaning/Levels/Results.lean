module

public import Sic.Core.Meaning.Levels.Substitution
import Sic.Core.Lifting.Functionality
import Sic.Core.Lifting.Substitution
import Sic.Core.Meaning.Levels.Positions
import Sic.Core.Syntax.Signature

/-!
# Recursive Results Equal up to Their Levels

This module states that the results of the nested fields that the reduction of a recursor builds are
equal up to their levels when the terms, types, motives and instance that they are built from are.

The reduction of a recursor builds the results of the nested fields from the types of the fields, by
the liftings of their instances: the levels of these results are those of the types, of the motives
and of the instance of the recursor, so that the results of terms, at types, motives and an instance
equal up to their levels, are equal up to their levels.
The result of a nested field reads each destructor of its type by its name, which names one
destructor in a signature whose names are distinct.

ADE have no declared types, and no recursive results of this form.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

/-! ## Pieces Equal up to Their Levels

The pieces that a recursive result reads, such as joins of levels, arguments, motives, branches of
destructors and observations, keep equal up to their levels what they are given equal up to their
levels. -/

theorem Level.joins_equiv {k : Nat} : {ls₁ ls₂ : List (Level k)} → Level.ListEquiv ls₁ ls₂ →
    {l₁ l₂ : Level k} → l₁ ≈ l₂ → l₁.joins ls₁ ≈ l₂.joins ls₂
  | _, _, .nil, _, _, h => h
  | _, _, .cons h hs, _, _, hl =>
    Level.joins_equiv hs fun ρ => by
      show Max.max _ _ = Max.max _ _
      rw [hl ρ, h ρ]

theorem Level.ListEquiv.append {k : Nat} : {ls₁ ls₂ ls₁' ls₂' : List (Level k)} →
    Level.ListEquiv ls₁ ls₂ → Level.ListEquiv ls₁' ls₂' →
      Level.ListEquiv (ls₁ ++ ls₁') (ls₂ ++ ls₂')
  | _, _, _, _, .nil, h' => h'
  | _, _, _, _, .cons h hs, h' => .cons h (hs.append h')

theorem Term.LevelEquiv.cast {k : Nat} {Γ Γ' : Scope} (h : Γ = Γ') {t₁ t₂ : Term k Γ}
    (ht : Term.LevelEquiv t₁ t₂) : Term.LevelEquiv (h ▸ t₁) (h ▸ t₂) := by
  subst h
  exact ht

theorem Args.LevelEquiv.terms {k : Nat} {Γ : Scope} : {ps : List Parameter} →
    {ts₁ ts₂ : Args k Γ ps} → Args.LevelEquiv ts₁ ts₂ → Terms.LevelEquiv ts₁.terms ts₂.terms
  | _, _, _, .nil => .nil
  | _, _, _, .cons h hs => .cons h hs.terms

theorem Args.exists_of_terms_levelEquiv {k : Nat} {Γ : Scope} : {ps : List Parameter} →
    (ts : Args k Γ ps) → {fs : Terms k Γ} → Terms.LevelEquiv ts.terms fs →
      ∃ ts₂ : Args k Γ ps, ts₂.terms = fs ∧ Args.LevelEquiv ts ts₂
  | [], .nil, _, h => by
    cases h with
    | nil => exact ⟨.nil, rfl, .nil⟩
  | _ :: _, .cons _ ts, _, h => by
    cases h with
    | cons h hs =>
      obtain ⟨ts₂, rfl, hts⟩ := Args.exists_of_terms_levelEquiv ts hs
      exact ⟨.cons _ ts₂, rfl, .cons h hts⟩

theorem Telescope.LevelEquiv.typesAt {k : Nat} {Γ : Scope} : {ps : List Parameter} →
    {Θ₁ Θ₂ : Telescope k Γ ps} → {ts₁ ts₂ : Args k Γ ps} → Telescope.LevelEquiv Θ₁ Θ₂ →
      Args.LevelEquiv ts₁ ts₂ → Terms.LevelEquiv (Θ₁.typesAt ts₁) (Θ₂.typesAt ts₂)
  | _, _, _, _, _, .nil, .nil => .nil
  | _, _, _, _, _, .cons _ _ hA hΘ, .cons ht hts =>
    .cons hA (Telescope.LevelEquiv.typesAt (hΘ.subst₀ (Subst₀.LevelEquiv.single ht)) hts)

theorem Motives.LevelEquiv.get {k : Nat} {Γ : Scope} : {Cs₁ Cs₂ : Motives k Γ} →
    Motives.LevelEquiv Cs₁ Cs₂ → (i : Nat) →
      (Cs₁.get i = none ∧ Cs₂.get i = none) ∨
        ∃ (n : Nat) (C₁ C₂ : Term k ((Γ.extend n).extend 1)),
          Cs₁.get i = some ⟨n, C₁⟩ ∧ Cs₂.get i = some ⟨n, C₂⟩ ∧ Term.LevelEquiv C₁ C₂
  | _, _, .nil, _ => .inl ⟨rfl, rfl⟩
  | _, _, .cons h _, 0 => .inr ⟨_, _, _, rfl, rfl, h⟩
  | _, _, .cons _ hs, i + 1 => hs.get i

theorem DestructorBranches.LevelEquiv.get {k : Nat} {Γ : Scope} :
    {vs₁ vs₂ : DestructorBranches k Γ} → DestructorBranches.LevelEquiv vs₁ vs₂ → {i n m a : Nat} →
      {v₁ : Term k (((Γ.extend n).extend m).extend a)} → vs₁.get i = some ⟨n, m, a, v₁⟩ →
        ∃ v₂, vs₂.get i = some ⟨n, m, a, v₂⟩ ∧ Term.LevelEquiv v₁ v₂
  | _, _, .nil, _, _, _, _, _, he => nomatch he
  | _, _, .cons h _, 0, _, _, _, _, he => by
    cases he
    exact ⟨_, rfl, h⟩
  | _, _, .cons _ hs, _ + 1, _, _, _, _, he => hs.get he

theorem DestructorBranches.LevelEquiv.length_eq {k : Nat} {Γ : Scope} :
    {gs₁ gs₂ : DestructorBranches k Γ} →
    DestructorBranches.LevelEquiv gs₁ gs₂ → gs₁.length = gs₂.length
  | _, _, .nil => rfl
  | _, _, .cons _ hs => congrArg (· + 1) hs.length_eq

theorem DestructorBranches.LevelEquiv.exists_of_forall {k : Nat} {Γ : Scope} :
    (gs₁ : DestructorBranches k Γ) →
      (Q : Nat → (Σ n m a, Term k (((Γ.extend n).extend m).extend a)) → Prop) →
      (∀ i n m a (g₁ : Term k (((Γ.extend n).extend m).extend a)),
        gs₁.get i = some ⟨n, m, a, g₁⟩ → ∃ g₂, Term.LevelEquiv g₁ g₂ ∧ Q i ⟨n, m, a, g₂⟩) →
      ∃ gs₂, DestructorBranches.LevelEquiv gs₁ gs₂ ∧ ∀ i b, gs₂.get i = some b → Q i b
  | .nil, _, _ => ⟨.nil, .nil, fun _ _ h => nomatch h⟩
  | .cons n m a g gs, Q, h => by
    obtain ⟨g₂, hg, hq⟩ := h 0 n m a g rfl
    obtain ⟨gs₂, hgs, hqs⟩ := DestructorBranches.LevelEquiv.exists_of_forall gs (fun i => Q (i + 1))
      (fun i n m a g₁ hi => h (i + 1) n m a g₁ hi)
    refine ⟨.cons n m a g₂ gs₂, .cons hg hgs, fun i b hb => ?_⟩
    cases i with
    | zero =>
      cases hb
      exact hq
    | succ i => exact hqs i b hb

theorem Motives.LevelEquiv.length_eq {k : Nat} {Γ : Scope} :
    {Cs₁ Cs₂ : Motives k Γ} → Motives.LevelEquiv Cs₁ Cs₂ → Cs₁.length = Cs₂.length
  | _, _, .nil => rfl
  | _, _, .cons _ hs => congrArg (· + 1) hs.length_eq

theorem Motives.LevelEquiv.exists_of_forall {k : Nat} {Γ : Scope} :
    (Cs₁ : Motives k Γ) → (Q : Nat → (Σ n, Term k ((Γ.extend n).extend 1)) → Prop) →
      (∀ j n (C₁ : Term k ((Γ.extend n).extend 1)),
        Cs₁.get j = some ⟨n, C₁⟩ → ∃ C₂, Term.LevelEquiv C₁ C₂ ∧ Q j ⟨n, C₂⟩) →
      ∃ Cs₂, Motives.LevelEquiv Cs₁ Cs₂ ∧ ∀ j b, Cs₂.get j = some b → Q j b
  | .nil, _, _ => ⟨.nil, .nil, fun _ _ h => nomatch h⟩
  | .cons n C Cs, Q, h => by
    obtain ⟨C₂, hC, hq⟩ := h 0 n C rfl
    obtain ⟨Cs₂, hCs, hqs⟩ := Motives.LevelEquiv.exists_of_forall Cs (fun j => Q (j + 1))
      (fun j n C₁ hj => h (j + 1) n C₁ hj)
    refine ⟨.cons n C₂ Cs₂, .cons hC hCs, fun j b hb => ?_⟩
    cases j with
    | zero =>
      cases hb
      exact hq
    | succ j => exact hqs j b hb

theorem Branches.LevelEquiv.length_eq {k : Nat} {Γ : Scope} :
    {us₁ us₂ : Branches k Γ} → Branches.LevelEquiv us₁ us₂ → us₁.length = us₂.length
  | _, _, .nil => rfl
  | _, _, .cons _ hs => congrArg (· + 1) hs.length_eq

theorem Branches.LevelEquiv.grades {k : Nat} {Γ : Scope} :
    {us₁ us₂ : Branches k Γ} → Branches.LevelEquiv us₁ us₂ → ∀ i, us₂.grades i = us₁.grades i
  | _, _, .nil, _ => rfl
  | _, _, .cons _ _, 0 => rfl
  | _, _, .cons _ hs, i + 1 => hs.grades i

theorem Branches.LevelEquiv.exists_of_forall {k : Nat} {Γ : Scope} :
    (us₁ : Branches k Γ) →
      (Q : Nat → (Σ v n m, Term k (((Γ.extend v).extend n).extend m)) → Prop) →
      (∀ i v n m (u₁ : Term k (((Γ.extend v).extend n).extend m)),
        us₁.get i = some ⟨v, n, m, u₁⟩ → ∃ u₂, Term.LevelEquiv u₁ u₂ ∧ Q i ⟨v, n, m, u₂⟩) →
      ∃ us₂, Branches.LevelEquiv us₁ us₂ ∧ ∀ i b, us₂.get i = some b → Q i b
  | .nil, _, _ => ⟨.nil, .nil, fun _ _ h => nomatch h⟩
  | .cons v n m es u us, Q, h => by
    obtain ⟨u₂, hu, hq⟩ := h 0 v n m u rfl
    obtain ⟨us₂, hus, hqs⟩ := Branches.LevelEquiv.exists_of_forall us (fun i => Q (i + 1))
      (fun i v n m u₁ hi => h (i + 1) v n m u₁ hi)
    refine ⟨.cons v n m es u₂ us₂, .cons hu hus, fun i b hb => ?_⟩
    cases i with
    | zero =>
      cases hb
      exact hq
    | succ i => exact hqs i b hb

theorem Destructors.Pos.obsSubst_levelEquiv {k k' : Nat} {Γ' : Scope} {d : Name} {p q ς : Grade}
    {ps : List Parameter} {o₁ o₂ : Name → (ps' : List Parameter) → Term k (Γ'.extend ps'.length)}
    (ho : ∀ d ps', Term.LevelEquiv (o₁ d ps') (o₂ d ps')) :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors k' Γ ns} → {Ξ : Scope} →
      {Θ : Telescope k' Ξ ps} → {B : Term k' (Ξ.extend ps.length)} →
      {ψ : ResultOwnership Grade ps.length} → (h : Destructors.Pos d p q ς ds Ξ Θ B ψ) →
      {θ₁ θ₂ : Subst k Γ' Γ} → Subst.LevelEquiv θ₁ θ₂ →
        Subst.LevelEquiv (h.obsSubst o₁ θ₁) (h.obsSubst o₂ θ₂)
  | _, _, _, _, _, _, _, .here, _, _, hθ => hθ
  | _, _, _, _, _, _, _, .there (d' := d') (ps' := ps') h, _, _, hθ =>
    h.obsSubst_levelEquiv ho (hθ.snoc (ho d' ps'))

/-! ## Liftings

Two liftings are equal up to their levels when they rename alike and lift the same variables and
types, with results and motives equal up to their levels.
They stay so under binders, and the liftings built from instances and motives equal up to their
levels are. -/

/-- What two lifted types give the results, equal up to their levels. -/
structure Lifting.Result.LevelEquiv {k : Nat} (m₁ m₂ : Lifting.Result k) : Prop where
  /-- The levels are equal. -/
  level : m₁.level ≈ m₂.level
  /-- The factors are the same. -/
  factor : m₁.factor = m₂.factor
  /-- The ownerships are the same. -/
  ownership : m₁.ownership = m₂.ownership

/-- Lists of what lifted types give the results, equal one by one up to their levels. -/
inductive Lifting.Result.ListEquiv {k : Nat} :
    List (Lifting.Result k) → List (Lifting.Result k) → Prop where
  /-- No result. -/
  | nil : ListEquiv [] []
  /-- Two results equal up to their levels, then equal lists. -/
  | cons {m₁ m₂ : Lifting.Result k} {ms₁ ms₂ : List (Lifting.Result k)} (h : m₁.LevelEquiv m₂)
      (hs : ListEquiv ms₁ ms₂) : ListEquiv (m₁ :: ms₁) (m₂ :: ms₂)

theorem Lifting.Result.ListEquiv.levels {k : Nat} : {ms₁ ms₂ : List (Lifting.Result k)} →
    Lifting.Result.ListEquiv ms₁ ms₂ → Level.ListEquiv (ms₁.map (·.level)) (ms₂.map (·.level))
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons h.level hs.levels

theorem Lifting.Result.ListEquiv.grades {k : Nat} : {ms₁ ms₂ : List (Lifting.Result k)} →
    Lifting.Result.ListEquiv ms₁ ms₂ → Lifting.Result.grades ms₁ = Lifting.Result.grades ms₂
  | _, _, .nil => rfl
  | _, _, .cons h hs => by
    have ih := hs.grades
    simp only [Lifting.Result.grades, List.flatMap_cons] at ih ⊢
    rw [h.factor, h.ownership, ih]

theorem Lifting.Result.ListEquiv.append {k : Nat} : {ms₁ ms₂ ms₁' ms₂' : List (Lifting.Result k)} →
    Lifting.Result.ListEquiv ms₁ ms₂ → Lifting.Result.ListEquiv ms₁' ms₂' →
      Lifting.Result.ListEquiv (ms₁ ++ ms₁') (ms₂ ++ ms₂')
  | _, _, _, _, .nil, h' => h'
  | _, _, _, _, .cons h hs, h' => .cons h (hs.append h')

/-- Two motives of a type of a block equal up to their levels: over as many parameters that vary,
whose telescopes, instances and motives are equal up to their levels, at equal levels, with the same
ownership. -/
inductive Lifting.BlockMotive.LevelEquiv {k : Nat} {Γ' Γ : Scope} :
    Lifting.BlockMotive k Γ' Γ → Lifting.BlockMotive k Γ' Γ → Prop where
  /-- The parts of the two motives, equal up to their levels. -/
  | mk {n : Nat} {Θ₁ Θ₂ : Telescope k Γ (List.replicate n ⟨.zero, .zero⟩)}
      {T₁ T₂ : Term k (Γ.extend (List.replicate n (⟨.zero, .zero⟩ : Parameter)).length)}
      {C₁ C₂ : Term k ((Γ'.extend (List.replicate n (⟨.zero, .zero⟩ : Parameter)).length).extend 1)}
      {l₁ l₂ : Level k} {π χ : Grade} (hΘ : Telescope.LevelEquiv Θ₁ Θ₂) (hT : Term.LevelEquiv T₁ T₂)
      (hC : Term.LevelEquiv C₁ C₂) (hl : l₁ ≈ l₂) :
      Lifting.BlockMotive.LevelEquiv ⟨n, Θ₁, T₁, C₁, l₁, π, χ⟩ ⟨n, Θ₂, T₂, C₂, l₂, π, χ⟩

/-- Two liftings equal up to their levels. -/
structure Lifting.LevelEquiv {k : Nat} {Γ' Γ : Scope} (ρ₁ ρ₂ : Lifting k Γ' Γ) : Prop where
  /-- The renamings are equal. -/
  ren : @Lifting.ren k Γ' Γ ρ₁ = @Lifting.ren k Γ' Γ ρ₂
  /-- A variable is lifted by both or by none, with the same motive at equal levels. -/
  motive : ∀ {e : Scope.Entry} (x : Var Γ e),
    (ρ₁.motive x = none ∧ ρ₂.motive x = none) ∨
      ∃ y m₁ m₂, ρ₁.motive x = some (y, m₁) ∧ ρ₂.motive x = some (y, m₂) ∧ m₁.LevelEquiv m₂
  /-- A type is lifted by both or by none, with motives equal up to their levels. -/
  block : ∀ D : Name,
    (ρ₁.block D = none ∧ ρ₂.block D = none) ∨
      ∃ b₁ b₂, ρ₁.block D = some b₁ ∧ ρ₂.block D = some b₂ ∧ b₁.LevelEquiv b₂

theorem Lifting.Result.LevelEquiv.refl {k : Nat} (m : Lifting.Result k) : m.LevelEquiv m :=
  ⟨Level.equivalence.refl _, rfl, rfl⟩

theorem Lifting.BlockMotive.LevelEquiv.refl {k : Nat} {Γ' Γ : Scope} :
    (b : Lifting.BlockMotive k Γ' Γ) → b.LevelEquiv b
  | ⟨_, Θ, T, C, l, _, _⟩ => .mk (Telescope.LevelEquiv.refl Θ) (Term.LevelEquiv.refl T)
    (Term.LevelEquiv.refl C) (Level.equivalence.refl l)

namespace Lifting.LevelEquiv

variable {k : Nat} {Γ' Γ : Scope} {ρ₁ ρ₂ : Lifting k Γ' Γ}

theorem refl (ρ : Lifting k Γ' Γ) : Lifting.LevelEquiv ρ ρ where
  ren := rfl
  motive x := by
    cases ρ.motive x with
    | none => exact .inl ⟨rfl, rfl⟩
    | some p => exact .inr ⟨p.1, p.2, p.2, rfl, rfl, Lifting.Result.LevelEquiv.refl _⟩
  block D := by
    cases ρ.block D with
    | none => exact .inl ⟨rfl, rfl⟩
    | some b => exact .inr ⟨b, b, rfl, rfl, Lifting.BlockMotive.LevelEquiv.refl b⟩

theorem lift {e : Scope.Entry} (h : Lifting.LevelEquiv ρ₁ ρ₂) :
    Lifting.LevelEquiv (ρ₁.lift (e := e)) ρ₂.lift where
  ren := by
    funext a x
    show Ren.lift ρ₁.ren x = Ren.lift ρ₂.ren x
    rw [h.ren]
  motive := fun x => by
    cases x with
    | zero => exact .inl ⟨rfl, rfl⟩
    | succ x =>
      rcases h.motive x with ⟨h₁, h₂⟩ | ⟨y, l₁, l₂, h₁, h₂, hl⟩
      · exact .inl ⟨by show (ρ₁.motive x).map _ = none; rw [h₁]; rfl,
          by show (ρ₂.motive x).map _ = none; rw [h₂]; rfl⟩
      · exact .inr ⟨.succ y, l₁, l₂, by show (ρ₁.motive x).map _ = _; rw [h₁]; rfl,
          by show (ρ₂.motive x).map _ = _; rw [h₂]; rfl, hl⟩
  block := fun D => by
    rcases h.block D with ⟨h₁, h₂⟩ | ⟨b₁, b₂, h₁, h₂, hb⟩
    · exact .inl ⟨by show (ρ₁.block D).map _ = none; rw [h₁]; rfl,
        by show (ρ₂.block D).map _ = none; rw [h₂]; rfl⟩
    · cases hb with
      | mk hΘ hT hC hl =>
        exact .inr ⟨_, _, by show (ρ₁.block D).map _ = _; rw [h₁]; rfl,
          by show (ρ₂.block D).map _ = _; rw [h₂]; rfl,
          .mk (hΘ.rename _) (hT.rename _) (hC.rename _) hl⟩

theorem weaken {e : Scope.Entry} (h : Lifting.LevelEquiv ρ₁ ρ₂) :
    Lifting.LevelEquiv (ρ₁.weaken (e := e)) ρ₂.weaken where
  ren := by
    funext a x
    show Var.succ (ρ₁.ren x) = Var.succ (ρ₂.ren x)
    rw [h.ren]
  motive := fun x => by
    rcases h.motive x with ⟨h₁, h₂⟩ | ⟨y, l₁, l₂, h₁, h₂, hl⟩
    · exact .inl ⟨by show (ρ₁.motive x).map _ = none; rw [h₁]; rfl,
        by show (ρ₂.motive x).map _ = none; rw [h₂]; rfl⟩
    · exact .inr ⟨.succ y, l₁, l₂, by show (ρ₁.motive x).map _ = _; rw [h₁]; rfl,
        by show (ρ₂.motive x).map _ = _; rw [h₂]; rfl, hl⟩
  block := fun D => by
    rcases h.block D with ⟨h₁, h₂⟩ | ⟨b₁, b₂, h₁, h₂, hb⟩
    · exact .inl ⟨by show (ρ₁.block D).map _ = none; rw [h₁]; rfl,
        by show (ρ₂.block D).map _ = none; rw [h₂]; rfl⟩
    · cases hb with
      | mk hΘ hT hC hl =>
        exact .inr ⟨_, _, by show (ρ₁.block D).map _ = _; rw [h₁]; rfl,
          by show (ρ₂.block D).map _ = _; rw [h₂]; rfl, .mk hΘ hT (hC.rename _) hl⟩

theorem liftN : (n : Nat) → {Γ' Γ : Scope} → {ρ₁ ρ₂ : Lifting k Γ' Γ} →
    Lifting.LevelEquiv ρ₁ ρ₂ → Lifting.LevelEquiv (ρ₁.liftN n) (ρ₂.liftN n)
  | 0, _, _, _, _, h => h
  | n + 1, _, _, _, _, h => liftN n h.lift

theorem motive_eq_none (h : Lifting.LevelEquiv ρ₁ ρ₂)
    (hρ : ∀ {a} (x : Var Γ a), ρ₁.motive x = none) : ∀ {a} (x : Var Γ a), ρ₂.motive x = none :=
  fun x => by
    rcases h.motive x with ⟨_, h₂⟩ | ⟨y, l₁, l₂, h₁, _, _⟩
    · exact h₂
    · exact nomatch (hρ x).symm.trans h₁

theorem rename_liftN (h : Lifting.LevelEquiv ρ₁ ρ₂) (n : Nat) {B₁ B₂ : Term k (Γ.extend n)}
    (hB : Term.LevelEquiv B₁ B₂) :
    Term.LevelEquiv (B₁.rename (Ren.liftN n ρ₁.ren)) (B₂.rename (Ren.liftN n ρ₂.ren)) := by
  have e : B₂.rename (Ren.liftN n ρ₂.ren) = B₂.rename (Ren.liftN n ρ₁.ren) := by rw [h.ren]
  rw [e]
  exact hB.rename _

theorem args_rename (h : Lifting.LevelEquiv ρ₁ ρ₂) {ps : List Parameter} {bs₁ bs₂ : Args k Γ ps}
    (hbs : Args.LevelEquiv bs₁ bs₂) :
    Args.LevelEquiv (bs₁.rename ρ₁.ren) (bs₂.rename ρ₂.ren) := by
  have e : bs₂.rename ρ₂.ren = bs₂.rename ρ₁.ren := by rw [h.ren]
  rw [e]
  exact hbs.rename _

theorem ofMotives {Γ Δ : Scope} (names : List Name) (qs : List Quality)
    {ls₁ ls₂ : List (Level k)} (ps : List Grade) {n : Nat}
    {Θ₁ Θ₂ : Telescope k Γ (List.replicate n ⟨.zero, .zero⟩)}
      {as₁ as₂ : InstanceArgs k Γ (Δ.extend n)}
    {l₁ l₂ : Level k} (χ : Grade) {Cs₁ Cs₂ : Motives k Γ} (hls : Level.ListEquiv ls₁ ls₂)
    (hΘ : Telescope.LevelEquiv Θ₁ Θ₂) (has : InstanceArgs.LevelEquiv as₁ as₂) (hl : l₁ ≈ l₂)
    (hCs : Motives.LevelEquiv Cs₁ Cs₂) :
    Lifting.LevelEquiv (Lifting.ofMotives names qs ls₁ ps Θ₁ as₁ l₁ χ Cs₁)
      (Lifting.ofMotives names qs ls₂ ps Θ₂ as₂ l₂ χ Cs₂) where
  ren := rfl
  motive := fun _ => .inl ⟨rfl, rfl⟩
  block := fun D => by
    unfold Lifting.ofMotives
    by_cases hD : D ∈ names
    · simp only [hD, ↓reduceIte]
      rcases hCs.get (names.idxOf D) with ⟨h₁, h₂⟩ | ⟨n', C₁, C₂, h₁, h₂, hC⟩
      · rw [h₁, h₂]
        exact .inl ⟨rfl, rfl⟩
      · rw [h₁, h₂]
        dsimp only
        cases Nat.decEq n' (List.replicate n (⟨.zero, .zero⟩ : Parameter)).length with
        | isFalse hn =>
          rw [dite_eq_right hn, dite_eq_right hn]
          exact .inl ⟨rfl, rfl⟩
        | isTrue hn =>
          subst hn
          rw [dite_eq_left rfl, dite_eq_left rfl]
          exact .inr ⟨_, _, rfl, rfl, .mk hΘ (.inst _ _ _ hls (has.boundVarying n)) hC hl⟩
    · simp only [hD, ↓reduceIte]
      exact .inl ⟨trivial, trivial⟩

end Lifting.LevelEquiv

/-! ## Recursive Results

The liftings, the nested results and the terms of the results that two liftings equal up to their
levels give for terms equal up to their levels are equal up to their levels. -/

mutual

theorem Term.Lifts.levelEquiv {sig : Signature} {k : Nat} {v : Lifting.Variables} :
    {Γ' Γ : Scope} → {ρ₁ ρ₂ : Lifting k Γ' Γ} → {n : Nest Name} → {e₁ e₂ : Term k Γ'} →
      {A₁ A₂ : Term k Γ} → {A₁' : Term k Γ'} → {m₁ : Lifting.Result k} →
      Term.Lifts sig v ρ₁ n e₁ A₁ A₁' m₁ → Lifting.LevelEquiv ρ₁ ρ₂ →
      (∀ {a} (x : Var Γ a), ρ₁.motive x = none) → Term.LevelEquiv e₁ e₂ →
      Term.LevelEquiv A₁ A₂ →
        ∃ A₂' m₂, Term.Lifts sig v ρ₂ n e₂ A₂ A₂' m₂ ∧ Term.LevelEquiv A₁' A₂' ∧
          m₁.LevelEquiv m₂
  | _, _, _, _, _, _, _, _, _, _, _, .var (x := x) hx _, _, hρ₁, _, _ =>
    nomatch (hρ₁ x).symm.trans hx
  | _, _, _, _, _, _, _, _, _, _, _, .block (E := E) hE, hρ, _, he, hA => by
    cases hA with
    | inst _ _ _ _ hase =>
      rcases hρ.block E with ⟨h₁, _⟩ | ⟨b₁, b₂, h₁, h₂, hb⟩
      · exact nomatch h₁.symm.trans hE
      · cases Option.some.inj (h₁.symm.trans hE)
        cases hb with
        | @mk n _ Θ₂ _ T₂ _ C₂ _ l₂ π χ _ _ hC hl =>
          exact ⟨_, _, .block (b := ⟨n, Θ₂, T₂, C₂, l₂, π, χ⟩) h₂,
            hC.motiveAt (hρ.args_rename (hase.split _).2) he, ⟨hl, rfl, rfl⟩⟩
  | _, _, _, _, _, _, _, _, _, _, _,
      .inst (decl := decl) (ps := ps) (ms := ms₁) h hD hn hI hνs hasu has _ hvn hS hq hL hπ, hρ,
      hρ₁, he, hA => by
    cases hA with
    | inst _ _ _ hls hase =>
      obtain ⟨ms₂, as₂', has₂, hms, has'⟩ := InstanceArgs.Lifts.levelEquiv has hρ hρ₁
        (by rw [← hasu]; exact (hase.split decl.varying).1)
      have hI₂ := hI.levelEquiv hls
      have hg : v.grades ps ms₁ = v.grades ps ms₂ := by
        rw [Lifting.Variables.grades, Lifting.Variables.grades, hms.grades]
      rw [hg] at hπ
      rw [hg]
      exact ⟨_, _, .inst h hD hn hI₂ hνs rfl has₂
          (fun x hx => absurd hx (by simp [hρ.motive_eq_none hρ₁ x])) hvn hS hq hL
          (hπ.inst_congr _ _ _ fun _ => rfl),
        .inst _ _ _ (hls.append hms.levels)
          (has'.withVarying ((hρ.args_rename (hase.split _).2).snocVarying he)),
        ⟨Level.joins_equiv hms.levels (Level.subst_equiv (hls.getFin hI.levels hI₂.levels) _),
          rfl, rfl⟩⟩

theorem InstanceArgs.Lifts.levelEquiv {sig : Signature} {k : Nat} {v : Lifting.Variables} :
    {Γ' Γ : Scope} → {ρ₁ ρ₂ : Lifting k Γ' Γ} → {ns : List (Nest Name)} → {Δ : Scope} →
      {as₁ as₂ : InstanceArgs k Γ Δ} → {S : List Nat} → {ms₁ : List (Lifting.Result k)} →
      {Δ' : Scope} → {as₁' : InstanceArgs k Γ' Δ'} → InstanceArgs.Lifts sig v ρ₁ ns as₁ S ms₁ as₁' →
      Lifting.LevelEquiv ρ₁ ρ₂ → (∀ {a} (x : Var Γ a), ρ₁.motive x = none) →
      InstanceArgs.LevelEquiv as₁ as₂ →
        ∃ (ms₂ : List (Lifting.Result k)) (as₂' : InstanceArgs k Γ' Δ'),
          InstanceArgs.Lifts sig v ρ₂ ns as₂ S ms₂ as₂' ∧ Lifting.Result.ListEquiv ms₁ ms₂ ∧
            InstanceArgs.LevelEquiv as₁' as₂'
  | _, _, _, _, _, _, _, _, _, _, _, _, .nil, _, _, hA => by
    cases hA with
    | nil => exact ⟨[], .nil, .nil, .nil, .nil⟩
  | _, _, _, _, _, _, _, _, _, _, _, _, .lifted (a := a) has hB, hρ, hρ₁, hA => by
    cases hA with
    | snoc hase hBe =>
      obtain ⟨ls₂, as₂', has₂, hls, has'⟩ := InstanceArgs.Lifts.levelEquiv has hρ hρ₁ hase
      obtain ⟨B₂', l₂, hB₂, hB', hl⟩ := Term.Lifts.levelEquiv hB (hρ.liftN _).weaken
        (Lifting.weaken_motive_eq_none (Lifting.liftN_motive_eq_none hρ₁ _))
        (Term.LevelEquiv.refl _) hBe
      exact ⟨_, _, .lifted has₂ hB₂, hls.append (.cons hl .nil),
        .snoc (.snoc has' (hρ.rename_liftN _ hBe)) (hB'.cast _)⟩
  | _, _, _, _, _, _, _, _, _, _, _, _, .absent (a := a) has hB hn, hρ, hρ₁, hA => by
    cases hA with
    | snoc hase hBe =>
      obtain ⟨ls₂, as₂', has₂, hls, has'⟩ := InstanceArgs.Lifts.levelEquiv has hρ hρ₁ hase
      refine ⟨_, _, .absent has₂ (fun y hy => ?_) hn, hls, .snoc has' (hρ.rename_liftN _ hBe)⟩
      rw [Lifting.liftN_motive_eq_none (hρ.motive_eq_none hρ₁) _ y] at hy
      exact nomatch hy

end

/-- A term equal up to its levels to an instance is an instance of the same type, at equivalent
levels and at arguments equal up to their levels. -/
theorem Term.LevelEquiv.inst_inv_left {k : Nat} {Γ Δ : Scope} {D : Name} {qs : List Quality}
    {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ Δ} {A : Term k Γ}
    (h : Term.LevelEquiv (.inst D qs ls ps as) A) :
    ∃ (ls₂ : List (Level k)) (as₂ : InstanceArgs k Γ Δ), A = .inst D qs ls₂ ps as₂ ∧
      Level.ListEquiv ls ls₂ ∧ InstanceArgs.LevelEquiv as as₂ := by
  cases h with
  | inst _ _ _ hl has => exact ⟨_, _, rfl, hl, has⟩

/-- The sorts of a declaration at two instances with the same qualities and grades, at equivalent
levels, have the same quality and equivalent levels. -/
theorem TypeDeclaration.AsMany.sort_levelEquiv {decl : TypeDeclaration} {k : Nat}
    {qs : List Quality} {ls₁ ls₂ : List (Level k)} {ps₁ ps₂ : List Grade}
    (hI₁ : decl.AsMany qs ls₁ ps₁) (hI₂ : decl.AsMany qs ls₂ ps₂) (hp : ps₁ = ps₂)
    (hls : Level.ListEquiv ls₁ ls₂) :
    hI₁.sort.quality = hI₂.sort.quality ∧ hI₁.sort.level ≈ hI₂.sort.level := by
  subst hp
  exact ⟨rfl, Level.subst_equiv (hls.getFin hI₁.levels hI₂.levels) _⟩

/-! ## Results of the Types of a Block

The results of the branches of the corecursor of a lifting are equal up to their levels when those
of the block and the lifting are. -/

/-- Two results of the types of a block equal up to their levels: over as many parameters that
vary. -/
def BlockResults.LevelEquiv {k : Nat} {Γ : Scope} (ℱ₁ ℱ₂ : BlockResults k Γ) : Prop :=
  ∀ E, ∃ (n : Nat) (r₁ r₂ : Term k
    ((Γ.extend (List.replicate n (⟨.zero, .zero⟩ : Parameter)).length).extend 1)),
      ℱ₁ E = ⟨n, r₁⟩ ∧ ℱ₂ E = ⟨n, r₂⟩ ∧ Term.LevelEquiv r₁ r₂

namespace BlockResults.LevelEquiv

variable {k : Nat} {Γ : Scope} {ℱ₁ ℱ₂ : BlockResults k Γ}

theorem refl (ℱ : BlockResults k Γ) : BlockResults.LevelEquiv ℱ ℱ :=
  fun _ => ⟨_, _, _, rfl, rfl, Term.LevelEquiv.refl _⟩

theorem ofBlock {n : Nat} {φ₁ φ₂ : Name → Term k
      ((Γ.extend (List.replicate n (⟨.zero, .zero⟩ : Parameter)).length).extend 1)}
    (h : ∀ E, Term.LevelEquiv (φ₁ E) (φ₂ E)) :
    BlockResults.LevelEquiv (.ofBlock φ₁) (.ofBlock φ₂) :=
  fun E => ⟨n, _, _, rfl, rfl, h E⟩

theorem weakenN (h : BlockResults.LevelEquiv ℱ₁ ℱ₂) (m : Nat) :
    BlockResults.LevelEquiv (ℱ₁.weakenN m) (ℱ₂.weakenN m) := fun E => by
  obtain ⟨n, r₁, r₂, h₁, h₂, hr⟩ := h E
  unfold BlockResults.weakenN
  rw [h₁, h₂]
  exact ⟨n, _, _, rfl, rfl, hr.rename _⟩

theorem set (h : BlockResults.LevelEquiv ℱ₁ ℱ₂) (N : Name) {n : Nat}
    {e₁ e₂ : Term k ((Γ.extend (List.replicate n (⟨.zero, .zero⟩ : Parameter)).length).extend 1)}
    (he : Term.LevelEquiv e₁ e₂) :
    BlockResults.LevelEquiv (ℱ₁.set N n e₁) (ℱ₂.set N n e₂) := fun E => by
  unfold BlockResults.set
  split
  · exact ⟨n, _, _, rfl, rfl, he⟩
  · exact h E

theorem inBranches (h : BlockResults.LevelEquiv ℱ₁ ℱ₂) (decl : TypeDeclaration) (N : Name)
    {κ₁ κ₂ : Universe k} (hq : κ₁.quality = κ₂.quality) (hl : κ₁.level ≈ κ₂.level) (r : Grade)
    {T₁ T₂ : Term k (((Γ.extend (decl.varyingParams.length + 1)).extend
      decl.varyingParams.length).extend 1)} (hT : Term.LevelEquiv T₁ T₂) :
    BlockResults.LevelEquiv (ℱ₁.inBranches decl N κ₁ r T₁) (ℱ₂.inBranches decl N κ₂ r T₂) :=
  (h.weakenN _).set N (Term.position_levelEquiv hq hl r _ .nil .nil .nil hT)

end BlockResults.LevelEquiv

/-- The parameters that vary of a declaration at two instances equal up to their levels. -/
theorem TypeDeclaration.AsMany.varyingTelescope_levelEquiv {decl : TypeDeclaration} {k : Nat}
    {qs : List Quality} {ls₁ ls₂ : List (Level k)} {ps : List Grade} (hI₁ : decl.AsMany qs ls₁ ps)
    (hI₂ : decl.AsMany qs ls₂ ps) (hls : Level.ListEquiv ls₁ ls₂) {Γ : Scope}
    {as₁ as₂ : InstanceArgs k Γ decl.scope} (has : InstanceArgs.LevelEquiv as₁ as₂) :
    Telescope.LevelEquiv (hI₁.varyingTelescope as₁) (hI₂.varyingTelescope as₂) :=
  (Telescope.substLevels_levelEquiv (hls.getFin hI₁.levels hI₂.levels) _).subst
    (has.split decl.varying).1.toSubst

theorem Lifting.LevelEquiv.set {k : Nat} {Γ' Γ : Scope} {ρ₁ ρ₂ : Lifting k Γ' Γ}
    (h : Lifting.LevelEquiv ρ₁ ρ₂) (N : Name) {b₁ b₂ : Lifting.BlockMotive k Γ' Γ}
    (hb : b₁.LevelEquiv b₂) : Lifting.LevelEquiv (ρ₁.set N b₁) (ρ₂.set N b₂) where
  ren := h.ren
  motive := h.motive
  block := fun D => by
    unfold Lifting.set
    dsimp only
    split
    · exact .inr ⟨_, _, rfl, rfl, hb⟩
    · exact h.block D

/-- The liftings of the branches of the corecursors of a lifting at two instances equal up to their
levels. -/
theorem Lifting.LevelEquiv.inBranches {k : Nat} {Γ : Scope} {ρ₁ ρ₂ : Lifting k Γ Γ}
    (h : Lifting.LevelEquiv ρ₁ ρ₂) {decl : TypeDeclaration} {qs : List Quality}
    {ls₁ ls₂ : List (Level k)} {ps : List Grade} (hI₁ : decl.AsMany qs ls₁ ps)
    (hI₂ : decl.AsMany qs ls₂ ps) (hls : Level.ListEquiv ls₁ ls₂) (D N : Name) {κ₁ κ₂ : Universe k}
    (hq : κ₁.quality = κ₂.quality) (hl : κ₁.level ≈ κ₂.level) (r : Grade)
    {as₁ as₂ : InstanceArgs k Γ decl.scope} (has : InstanceArgs.LevelEquiv as₁ as₂)
    {T₁ T₂ : Term k (((Γ.extend (decl.varyingParams.length + 1)).extend
      decl.varyingParams.length).extend 1)} (hT : Term.LevelEquiv T₁ T₂) :
    Lifting.LevelEquiv (ρ₁.inBranches hI₁ D N κ₁ r as₁ T₁) (ρ₂.inBranches hI₂ D N κ₂ r as₂ T₂) :=
  have hb : InstanceArgs.LevelEquiv (as₁.liftingBound decl) (as₂.liftingBound decl) :=
    (has.boundVarying _).rename _
  (h.liftN _).set N (.mk (hI₁.varyingTelescope_levelEquiv hI₂ hls hb)
    (.inst _ _ _ hls (hb.boundVarying _)) (Term.positions_levelEquiv hq hl r _ .nil .nil hT) hl)

theorem Term.NestedResult.levelEquiv {sig : Signature} {k : Nat} {v : Lifting.Variables}
    (hsig : sig.Distinct) :
    {Γ : Scope} → {ρ₁ ρ₂ : Lifting k Γ Γ} → {ℱ₁ ℱ₂ : BlockResults k Γ} →
      {n : Nest Name} → {A₁ A₂ t₁ t₂ e₁ : Term k Γ} →
      Term.NestedResult sig v ρ₁ ℱ₁ n A₁ t₁ e₁ → Lifting.LevelEquiv ρ₁ ρ₂ →
      (∀ {a} (x : Var Γ a), ρ₁.motive x = none) → BlockResults.LevelEquiv ℱ₁ ℱ₂ →
      Term.LevelEquiv A₁ A₂ → Term.LevelEquiv t₁ t₂ →
        ∃ e₂, Term.NestedResult sig v ρ₂ ℱ₂ n A₂ t₂ e₂ ∧ Term.LevelEquiv e₁ e₂
  | _, _, _, ℱ₁, _, _, _, _, _, _, _, .block (E := E) (as := as) hE, hρ, _, hℱ, hA, ht => by
    cases hA with
    | @inst _ _ _ _ _ _ _ _ as₂ _ hase =>
      rcases hρ.block E with ⟨h₁, _⟩ | ⟨b₁, b₂, h₁, h₂, hb⟩
      · exact nomatch h₁.symm.trans hE
      · obtain ⟨n, r₁, r₂, hr₁, hr₂, hr⟩ := hℱ E
        generalize ℱ₁ E = x at hr₁ as as₂ hase
        subst hr₁
        exact ⟨_, .block_of h₂ hr₂, hr.motiveAt (hase.split _).2 ht⟩
  | Γ, ρ₁, ρ₂, _, ℱ₂, n, _, _, t₁, t₂, _,
      .inst (decl := decl) (T := T) (D := D) (qs := qs) (ls := ls₁) (ms := ms₁) (ps := ps)
        (as := as₁) (S := S) (ns := ns) (body := body) (as' := as₁') (gs := gs₁) (νs := νs) h hn hI
        hνs hasu has hvn hS hL hgl hgs hN hgt,
      hρ, hρ₁, hℱ, hA, ht => by
    cases hA with
    | @inst _ _ _ _ _ ls₂ _ _ as₂ hls hase =>
      obtain ⟨ms₂, as₂', has₂, hms, has'⟩ := InstanceArgs.Lifts.levelEquiv has hρ hρ₁
        (by rw [← hasu]; exact (hase.split decl.varying).1)
      have hI₂ := hI.levelEquiv hls
      have hgr : v.grades ps ms₁ = v.grades ps ms₂ := by
        rw [Lifting.Variables.grades, Lifting.Variables.grades, hms.grades]
      rw [hgr]
      have hb : InstanceArgs.LevelEquiv (as₁.liftingBound decl) (as₂.liftingBound decl) :=
        (hase.boundVarying _).rename _
      have ho : ∀ d ps', Term.LevelEquiv
          (decl.liftingTop.observation D qs ls₁ ps (as₁.liftingBound decl) d ps')
          (decl.liftingTop.observation D qs ls₂ ps (as₂.liftingBound decl) d ps') := fun d ps' =>
        .obs _ _ _ _ hls (hb.rename _) ((Term.LevelEquiv.refl _).rename _)
          (Terms.LevelEquiv.refl _)
      have hκ := TypeDeclaration.AsMany.sort_levelEquiv (hI.lifted D ns body v has.length_eq)
        (hI₂.lifted D ns body v has₂.length_eq) hgr (hls.append hms.levels)
      let κ₂ := (hI₂.lifted D ns body v has₂.length_eq).sort
      let T₂ := decl.liftedInstanceAt (Lifting.name D S) (qs ++ [v.quality])
        (ls₂ ++ ms₂.map (·.level)) (v.grades ps ms₂)
        (as₂'.rename (Ren.weakenN (decl.varyingParams.length + 1)))
      have hT : Term.LevelEquiv (decl.liftedInstanceAt (Lifting.name D S) (qs ++ [v.quality])
          (ls₁ ++ ms₁.map (·.level)) (v.grades ps ms₁)
          (as₁'.rename (Ren.weakenN (decl.varyingParams.length + 1)))) T₂ := by
        rw [hgr]
        exact .inst _ _ _ (hls.append hms.levels) (InstanceArgs.LevelEquiv.withVarying
          ((has'.rename _).rename _) (Args.LevelEquiv.refl _))
      -- The branch `g` of a destructor at the levels `ls₂`: the result of its observation.
      let Branch : ∀ {d : Name} {p q ς : Grade} {ps₁ : List Parameter} {Ξ : Scope}
          {Θ : Telescope decl.levels Ξ ps₁} {B : Term decl.levels (Ξ.extend ps₁.length)}
          {ψ : ResultOwnership Grade ps₁.length}, (T.body hI.inst).Pos d p q ς Ξ Θ B ψ →
            Term k (((Γ.extend (decl.varyingParams.length + 1)).extend 0).extend ps₁.length) →
              Prop :=
        fun {d _ _ _ ps₁ _ _ B _} hd g =>
          Term.NestedResult sig v
            ((ρ₂.inBranches hI₂ D (Lifting.name D S) κ₂ v.recursion as₂ T₂).liftN ps₁.length)
            ((ℱ₂.inBranches decl (Lifting.name D S) κ₂ v.recursion T₂).weakenN ps₁.length)
            (B.nest (Nest.marks [D] fun _ => Lifting.name D S) (Nesting.liftN ps₁.length
              (hd.nesting (Nesting.liftN decl.varying (Nesting.ofArgs νs)))))
            ((B.substLevels hI₂.levelSubst).subst (Subst.liftN _
              (hd.obsSubstOf D qs ls₂ ps (as₂.liftingBound decl) decl.liftingTop)))
            (decl.liftingTop.observation D qs ls₂ ps (as₂.liftingBound decl) d ps₁) g
      obtain ⟨gs₂, hgse, hQ⟩ := DestructorBranches.LevelEquiv.exists_of_forall gs₁
        (fun i b => ∀ d, ns[i]? = some d → ∀ (p q ς : Grade) (ps₁ : List Parameter) (Ξ : Scope)
          (Θ : Telescope decl.levels Ξ ps₁) (B : Term decl.levels (Ξ.extend ps₁.length))
          (ψ : ResultOwnership Grade ps₁.length)
          (hd : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ)
          (g : Term k (((Γ.extend (decl.varyingParams.length + 1)).extend 0).extend
            ps₁.length)), b = ⟨decl.varyingParams.length + 1, 0, ps₁.length, g⟩ → Branch hd g)
        (fun i n' m' a' g₁ hi => by
          rcases hnd : ns[i]? with _ | d
          · exact ⟨g₁, .refl _, fun d h' => nomatch h'⟩
          · obtain ⟨p, q, ς, ps₁, Ξ, Θ, B, ψ, hd, g, hg⟩ := hgs i d hnd
            cases Option.some.inj (hi.symm.trans hg)
            have hR : Term.LevelEquiv ((B.substLevels hI.levelSubst).subst (Subst.liftN _
                (hd.obsSubstOf D qs ls₁ ps (as₁.liftingBound decl) decl.liftingTop)))
                ((B.substLevels hI₂.levelSubst).subst (Subst.liftN _
                  (hd.obsSubstOf D qs ls₂ ps (as₂.liftingBound decl) decl.liftingTop))) :=
              (Term.substLevels_levelEquiv (hls.getFin hI.levels hI₂.levels) B).subst
                (Subst.LevelEquiv.liftN _ (hd.obsSubst_levelEquiv ho hb.toSubst))
            obtain ⟨g₂, hbr, hgg⟩ := Term.NestedResult.levelEquiv hsig
              (hgt i d p q ς ps₁ Ξ Θ B ψ g hnd hd hg)
              ((hρ.inBranches hI hI₂ hls D _ hκ.1 hκ.2 v.recursion hase hT).liftN _)
              (Lifting.liftN_motive_eq_none (ρ := ρ₁.inBranches _ _ _ _ _ _ _)
                (Lifting.liftN_motive_eq_none hρ₁ (decl.varyingParams.length + 1)) _)
              ((hℱ.inBranches decl _ hκ.1 hκ.2 v.recursion hT).weakenN _) hR (ho d ps₁)
            refine ⟨g₂, hgg, fun d' hd' => ?_⟩
            cases hd'
            intro p' q' ς' ps₁' Ξ' Θ' B' ψ' hd₂
            exact Destructors.Pos.forall_of (hsig.destructors_nodup h)
              (motive := fun {_ _ _ ps₁' _ _ _ _} hd =>
                ∀ g : Term k (((Γ.extend (decl.varyingParams.length + 1)).extend 0).extend
                    ps₁'.length),
                  (⟨decl.varyingParams.length + 1, 0, ps₁.length, g₂⟩ :
                    Σ n m a, Term k (((Γ.extend n).extend m).extend a)) =
                      ⟨decl.varyingParams.length + 1, 0, ps₁'.length, g⟩ → Branch hd g)
              hd (fun g hg' => by cases hg'; exact hbr) hd₂)
      refine ⟨_, .inst h hn hI₂ hνs rfl has₂ hvn hS hL (hgse.length_eq.symm.trans hgl)
          (fun i d hnd => ?_) hN fun i d p q ς ps₁ Ξ Θ B ψ g hnd hd hg => ?_,
        .corec _ _ _ _ (hls.append hms.levels)
          (has'.withVarying ((hase.split _).2.snocVarying ht)) .nil
          (States.LevelEquiv.refl _) hgse⟩
      · obtain ⟨p, q, ς, ps₁, Ξ, Θ, B, ψ, hd, g, hg⟩ := hgs i d hnd
        obtain ⟨g₂, hg₂, -⟩ := hgse.get hg
        exact ⟨p, q, ς, ps₁, Ξ, Θ, B, ψ, hd, g₂, hg₂⟩
      · exact hQ i _ hg d hnd p q ς ps₁ Ξ Θ B ψ hd g rfl

theorem Terms.ResultTerms.levelEquiv {sig : Signature} {k : Nat} {v : Lifting.Variables}
    (hsig : sig.Distinct) {Γ : Scope} {ρ₁ ρ₂ : Lifting k Γ Γ} {nv : Nat}
    {φ₁ φ₂ : Name → Term k
      ((Γ.extend (List.replicate nv (⟨.zero, .zero⟩ : Parameter)).length).extend 1)}
    (hρ : Lifting.LevelEquiv ρ₁ ρ₂)
    (hρ₁ : ∀ {a} (x : Var Γ a), ρ₁.motive x = none)
    (hφ : ∀ E, Term.LevelEquiv (φ₁ E) (φ₂ E)) :
    {ns : List (Nest Name)} → {ps : List Parameter} → {As₁ As₂ ts₁ ts₂ : Terms k Γ} →
      {ps' : List Parameter} → {rs₁ : Args k Γ ps'} →
      Terms.ResultTerms sig v ρ₁ φ₁ ns ps As₁ ts₁ rs₁ → Terms.LevelEquiv As₁ As₂ →
      Terms.LevelEquiv ts₁ ts₂ →
        ∃ rs₂ : Args k Γ ps', Terms.ResultTerms sig v ρ₂ φ₂ ns ps As₂ ts₂ rs₂ ∧
          Args.LevelEquiv rs₁ rs₂
  | _, _, _, _, _, _, _, _, .nil, .nil, .nil => ⟨.nil, .nil, .nil⟩
  | _, _, _, _, _, _, _, _, .plain h, .cons _ hAs, .cons _ hts => by
    obtain ⟨rs₂, hr, hrs⟩ := Terms.ResultTerms.levelEquiv hsig hρ hρ₁ hφ h hAs hts
    exact ⟨rs₂, .plain hr, hrs⟩
  | _, _, _, _, _, _, _, _, .recursive (D := D) h, .cons hA hAs, .cons ht hts => by
    cases hA with
    | inst _ _ _ _ hase =>
      obtain ⟨rs₂, hr, hrs⟩ := Terms.ResultTerms.levelEquiv hsig hρ hρ₁ hφ h hAs hts
      exact ⟨.cons _ rs₂, .recursive hr, .cons ((hφ D).motiveAt (hase.split _).2 ht) hrs⟩
  | _, _, _, _, _, _, _, _, .nested he h, .cons hA hAs, .cons ht hts => by
    obtain ⟨e₂, he₂, hee⟩ := he.levelEquiv hsig hρ hρ₁ (.ofBlock hφ) hA ht
    obtain ⟨rs₂, hr, hrs⟩ := Terms.ResultTerms.levelEquiv hsig hρ hρ₁ hφ h hAs hts
    exact ⟨.cons e₂ rs₂, .nested he₂ hr, .cons hee hrs⟩

end Sic.Core
