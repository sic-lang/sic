module

public import Sic.Core.Meaning
public import Sic.Core.Meaning.Levels.Substitution
public import Sic.Core.Nesting.Relation
import Sic.Core.Meaning.Equality.Properties
import Sic.Core.Meaning.Levels.Results
import Sic.Core.Meaning.RunTime.Properties
import Sic.Core.Meaning.Uniqueness.Per
import Sic.Core.Substitution.Nesting
import Sic.Core.Syntax.Signature
import Sic.Math.Nat

/-!
# Levels by Their Values

This module states that the relations of the levels of `Sic/Core/Meaning.lean` read the levels by
their values.

The meaning reads the levels of a closed term by their values, while the reduction copies them as
they are written: an instance `f.{0 ⊔ 0}` of a definition unfolds to its body at `0 ⊔ 0`, which is
not the body at the value `0` that the meaning of the signature makes meaningful, and the rule
`(f_≡)` relates two instances of a constant whose levels are written differently.
Two terms that differ only by levels of the same values compute alike, to canonical terms that
differ in the same way, and the graph of the sorts reads the levels of the sorts and of the
instances of the data types by their values, so that no closed judgment tells them apart.
The fields of an instance are the fields of its declaration at its levels and its arguments, so that
a substitution that gives each variable terms equal up to their levels keeps two terms equal up to
their levels.
The agreements of the graphs of the nestings, in `Sic/Core/Meaning/Equality/Nesting.lean` and
`Sic/Core/Meaning/RunTime/Nesting.lean`, read this invariance, and the soundness reads it too.

The core reduces by `(δ_⟶)` alone, which copies the levels of the constant into its body.
The kinds of declarations add the cases of their reductions.

ADE have levels as terms, which their rules of equality and their logical relation compare as terms.
The levels of Sic are not terms, and no counterpart is needed there.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

/-! ## Reduction

The branches that a reduction selects and the instantiations that it computes stay equal up to their
levels when their pieces are, and a term equal up to its levels to a neutral term or to a weak head
normal form is one too. -/

theorem Branches.LevelEquiv.get {k : Nat} {Γ : Scope} :
    {us₁ us₂ : Branches k Γ} → Branches.LevelEquiv us₁ us₂ → {i v n m : Nat} →
      {u₁ : Term k (((Γ.extend v).extend n).extend m)} → us₁.get i = some ⟨v, n, m, u₁⟩ →
        ∃ u₂, us₂.get i = some ⟨v, n, m, u₂⟩ ∧ Term.LevelEquiv u₁ u₂
  | _, _, .nil, _, _, _, _, _, he => nomatch he
  | _, _, .cons h _, 0, _, _, _, _, he => by
    cases he
    exact ⟨_, rfl, h⟩
  | _, _, .cons _ hs, _ + 1, _, _, _, _, he => hs.get he

theorem Term.LevelEquiv.instantiateTerms {k : Nat} {Γ : Scope} :
    {n : Nat} → {u₁ u₂ : Term k (Γ.extend n)} → Term.LevelEquiv u₁ u₂ → {ts₁ ts₂ : Terms k Γ} →
      Terms.LevelEquiv ts₁ ts₂ → {v₁ : Term k Γ} → u₁.instantiateTerms ts₁ = some v₁ →
        ∃ v₂, u₂.instantiateTerms ts₂ = some v₂ ∧ Term.LevelEquiv v₁ v₂
  | 0, _, _, h, _, _, .nil, _, hv => by
    cases hv
    exact ⟨_, rfl, h⟩
  | _ + 1, _, _, h, _, _, .cons ht hts, _, hv =>
    Term.LevelEquiv.instantiateTerms
      (h.subst₀ (Subst₀.LevelEquiv.liftN _ (Subst₀.LevelEquiv.single ht))) hts hv
  | 0, _, _, _, _, _, .cons .., _, hv => nomatch hv
  | _ + 1, _, _, _, _, _, .nil, _, hv => nomatch hv

theorem Term.LevelEquiv.instantiateTerms₂ {k : Nat} {Γ : Scope} {m a : Nat}
    {g₁ g₂ : Term k ((Γ.extend m).extend a)} (h : Term.LevelEquiv g₁ g₂)
    {ts₁ ts₂ us₁ us₂ : Terms k Γ}
    (hts : Terms.LevelEquiv ts₁ ts₂) (hus : Terms.LevelEquiv us₁ us₂) {v₁ : Term k Γ}
    (hv : g₁.instantiateTerms₂ ts₁ us₁ = some v₁) :
    ∃ v₂, g₂.instantiateTerms₂ ts₂ us₂ = some v₂ ∧ Term.LevelEquiv v₁ v₂ := by
  unfold Term.instantiateTerms₂ at hv ⊢
  cases hg₁ : g₁.instantiateTerms (us₁.rename (Ren.weakenN m)) with
  | none => rw [hg₁] at hv; cases hv
  | some w₁ =>
    rw [hg₁] at hv
    obtain ⟨w₂, hg₂, hw⟩ := h.instantiateTerms (hus.rename _) hg₁
    obtain ⟨v₂, hv₂, hvv⟩ := hw.instantiateTerms hts hv
    exact ⟨v₂, by rw [hg₂]; exact hv₂, hvv⟩

theorem Term.LevelEquiv.instantiateTerms₃ {k : Nat} {Γ : Scope} {v m a : Nat}
    {u₁ u₂ : Term k (((Γ.extend v).extend m).extend a)} (h : Term.LevelEquiv u₁ u₂)
    {bs₁ bs₂ ts₁ ts₂ us₁ us₂ : Terms k Γ} (hbs : Terms.LevelEquiv bs₁ bs₂)
    (hts : Terms.LevelEquiv ts₁ ts₂) (hus : Terms.LevelEquiv us₁ us₂) {w₁ : Term k Γ}
    (hw : u₁.instantiateTerms₃ bs₁ ts₁ us₁ = some w₁) :
    ∃ w₂, u₂.instantiateTerms₃ bs₂ ts₂ us₂ = some w₂ ∧ Term.LevelEquiv w₁ w₂ := by
  unfold Term.instantiateTerms₃ at hw ⊢
  cases hu₁ : u₁.instantiateTerms₂ (ts₁.rename (Ren.weakenN v)) (us₁.rename (Ren.weakenN v)) with
  | none => rw [hu₁] at hw; cases hw
  | some x₁ =>
    rw [hu₁] at hw
    obtain ⟨x₂, hu₂, hx⟩ := h.instantiateTerms₂ (hts.rename _) (hus.rename _) hu₁
    obtain ⟨w₂, hw₂, hww⟩ := hx.instantiateTerms hbs hw
    exact ⟨w₂, by rw [hu₂]; exact hw₂, hww⟩

/-- Two telescopes equal up to their levels, at terms equal up to their levels, are both
instantiated, to telescopes equal up to their levels, or neither is. -/
theorem Telescope.LevelEquiv.instantiateTerms {k : Nat} {Γ : Scope} {ps : List Parameter} :
    {n : Nat} → {S₁ S₂ : Telescope k (Γ.extend n) ps} → Telescope.LevelEquiv S₁ S₂ →
      {ts₁ ts₂ : Terms k Γ} → Terms.LevelEquiv ts₁ ts₂ →
        (S₁.instantiateTerms ts₁ = none ∧ S₂.instantiateTerms ts₂ = none) ∨
          ∃ S₁' S₂', S₁.instantiateTerms ts₁ = some S₁' ∧ S₂.instantiateTerms ts₂ = some S₂' ∧
            Telescope.LevelEquiv S₁' S₂'
  | 0, _, _, h, _, _, .nil => .inr ⟨_, _, rfl, rfl, h⟩
  | _ + 1, _, _, h, _, _, .cons ht hts =>
    Telescope.LevelEquiv.instantiateTerms
      (h.subst₀ (Subst₀.LevelEquiv.liftN _ (Subst₀.LevelEquiv.single ht))) hts
  | 0, _, _, _, _, _, .cons .. => .inl ⟨rfl, rfl⟩
  | _ + 1, _, _, _, _, _, .nil => .inl ⟨rfl, rfl⟩

theorem Neutral.levelEquiv {sig : Signature} {k : Nat} {Γ : Scope} {t t' : Term k Γ}
    (hn : Neutral sig t) (h : Term.LevelEquiv t t') : Neutral sig t' := by
  induction hn generalizing t' with
  | var => cases h; exact .var _ _
  | const hc => cases h; exact .const hc
  | recursor _ ih =>
    cases h with
    | recursor _ _ _ _ _ _ _ _ _ ht => exact .recursor (ih ht)
  | obs _ ih =>
    cases h with
    | obs _ _ _ _ _ _ ht => exact .obs (ih ht)

theorem Whnf.levelEquiv {sig : Signature} {k : Nat} {Γ : Scope} {t t' : Term k Γ}
    (hw : Whnf sig t) (h : Term.LevelEquiv t t') : Whnf sig t' := by
  cases hw with
  | sort => cases h; exact .sort _
  | inst => cases h; exact .inst _ _ _ _ _
  | ctor => cases h; exact .ctor _ _ _ _ _ _ _
  | corec => cases h; exact .corec _ _ _ _ _ _ _ _ _
  | equality => cases h; exact .equality _ _ _ _ _
  | ne hn => exact .ne (hn.levelEquiv h)

/-! ## Positions

The telescopes packed at a position, the states of the corecursors and the terms that an observation
gives stay equal up to their levels when the pieces that they are built from are. -/

theorem Universe.ListEquiv.tail {k : Nat} {κs₁ κs₂ : List (Universe k)} :
    Universe.ListEquiv κs₁ κs₂ → Universe.ListEquiv κs₁.tail κs₂.tail
  | .nil => .nil
  | .cons _ _ hs => hs

theorem Telescope.packLevel_equiv {k : Nat} : {κs₁ κs₂ : List (Universe k)} →
    Universe.ListEquiv κs₁ κs₂ → {l₁ l₂ : Level k} → l₁ ≈ l₂ →
      Telescope.packLevel κs₁ l₁ ≈ Telescope.packLevel κs₂ l₂
  | _, _, .nil, _, _, h => h
  | _, _, .cons _ h hs, _, _, hl => fun ρ => by
    show Level.value ρ (.max _ (Telescope.packLevel _ _)) =
      Level.value ρ (.max _ (Telescope.packLevel _ _))
    simp only [Level.value]
    rw [h ρ, Telescope.packLevel_equiv hs hl ρ]

theorem Telescope.LevelEquiv.pack {k : Nat} : {Γ : Scope} → {ps : List Parameter} →
    {Θ₁ Θ₂ : Telescope k Γ ps} → Telescope.LevelEquiv Θ₁ Θ₂ →
    {κs₁ κs₂ : List (Universe k)} → Universe.ListEquiv κs₁ κs₂ → {l₁ l₂ : Level k} → l₁ ≈ l₂ →
      Term.LevelEquiv (Θ₁.pack κs₁ l₁) (Θ₂.pack κs₂ l₂)
  | _, [], _, _, .nil, _, _, _, _, _, hl =>
    .inst _ _ _ (.cons hl .nil) .nil
  | _, _ :: _, _, _, .cons _ _ hA hΘ, _, _, .nil, _, _, hl =>
    .inst _ _ _ (.cons hl (.cons (Telescope.packLevel_equiv .nil hl) .nil))
      (.snoc (.snoc .nil hA) (hΘ.pack .nil hl))
  | _, _ :: _, _, _, .cons _ _ hA hΘ, _, _, .cons _ h hs, _, _, hl =>
    .inst _ _ _ (.cons h (.cons (Telescope.packLevel_equiv hs hl) .nil))
      (.snoc (.snoc .nil hA) (hΘ.pack hs hl))

theorem Args.LevelEquiv.pack {k : Nat} {Γ : Scope} : {ps : List Parameter} →
    {ts₁ ts₂ : Args k Γ ps} → Args.LevelEquiv ts₁ ts₂ → {Θ₁ Θ₂ : Telescope k Γ ps} →
    Telescope.LevelEquiv Θ₁ Θ₂ → {κs₁ κs₂ : List (Universe k)} → Universe.ListEquiv κs₁ κs₂ →
    {l₁ l₂ : Level k} → l₁ ≈ l₂ → Term.LevelEquiv (ts₁.pack Θ₁ κs₁ l₁) (ts₂.pack Θ₂ κs₂ l₂)
  | [], _, _, .nil, _, _, .nil, _, _, _, _, _, hl => .ctor _ _ _ _ (.cons hl .nil) .nil .nil
  | _ :: _, _, _, .cons ht hts, _, _, .cons _ _ hA hΘ, _, _, .nil, _, _, hl =>
    .ctor _ _ _ _ (.cons hl (.cons (Telescope.packLevel_equiv .nil hl) .nil))
      (.snoc (.snoc .nil hA) (hΘ.pack .nil hl))
      (.cons ht (.cons (hts.pack (hΘ.subst₀ (Subst₀.LevelEquiv.single ht)) .nil hl) .nil))
  | _ :: _, _, _, .cons ht hts, _, _, .cons _ _ hA hΘ, _, _, .cons _ h hs, _, _, hl =>
    .ctor _ _ _ _ (.cons h (.cons (Telescope.packLevel_equiv hs hl) .nil))
      (.snoc (.snoc .nil hA) (hΘ.pack hs hl))
      (.cons ht (.cons (hts.pack (hΘ.subst₀ (Subst₀.LevelEquiv.single ht)) hs hl) .nil))

/-- The positions of new states equal up to their levels, at sorts of the same quality and of
equivalent levels, are equal up to their levels. -/
theorem Term.position_levelEquiv {k : Nat} {Γ : Scope} {ps : List Parameter}
    {κ₁ κ₂ : Universe k} (hq : κ₁.quality = κ₂.quality) (hl : κ₁.level ≈ κ₂.level) (r χ : Grade)
    {S₁ S₂ : Telescope k Γ ps} (hS : Telescope.LevelEquiv S₁ S₂) {κs₁ κs₂ : List (Universe k)}
    (hκs : Universe.ListEquiv κs₁ κs₂) {ts₁ ts₂ : Args k Γ ps} (hts : Args.LevelEquiv ts₁ ts₂)
    {T₁ T₂ : Term k Γ} (hT : Term.LevelEquiv T₁ T₂) :
    Term.LevelEquiv (Term.position κ₁ r χ S₁ κs₁ ts₁ T₁)
      (Term.position κ₂ r χ S₂ κs₂ ts₂ T₂) := by
  obtain ⟨s, l₁⟩ := κ₁
  obtain ⟨_, l₂⟩ := κ₂
  cases hq
  have h0 := Telescope.packLevel_equiv hκs (Level.equivalence.refl .zero)
  exact .ctor _ _ _ _ (.cons (Telescope.packLevel_equiv hκs h0) (.cons hl .nil))
    (.snoc (.snoc .nil (hS.pack hκs h0)) hT) (.cons (hts.pack hS hκs h0) .nil)

theorem Term.LevelEquiv.unpack {k : Nat} (r : Grade) : {Γ : Scope} → {ps : List Parameter} →
    {u₁ u₂ : Term k Γ} → Term.LevelEquiv u₁ u₂ → {Θ₁ Θ₂ : Telescope k Γ ps} →
    Telescope.LevelEquiv Θ₁ Θ₂ → {κs₁ κs₂ : List (Universe k)} → Universe.ListEquiv κs₁ κs₂ →
    {l₁ l₂ : Level k} → l₁ ≈ l₂ → (s : Quality) → {l₁' l₂' : Level k} → l₁' ≈ l₂' →
    {C₁ C₂ : Term k Γ} → Term.LevelEquiv C₁ C₂ →
    {b₁ b₂ : Term k (Γ.extend ps.length)} → Term.LevelEquiv b₁ b₂ →
      Term.LevelEquiv (Term.unpack r u₁ Θ₁ κs₁ l₁ ⟨s, l₁'⟩ C₁ b₁)
        (Term.unpack r u₂ Θ₂ κs₂ l₂ ⟨s, l₂'⟩ C₂ b₂)
  | _, [], _, _, hu, _, _, .nil, _, _, _, _, _, hl, s, _, _, hs, _, _, hC, _, _, hb =>
    .recursor _ _ _ _ _ _ s (.cons hl .nil) .nil hu hs (.cons (hC.rename _) .nil) (.cons hb .nil)
  | _, _ :: _, _, _, hu, _, _, .cons _ _ hA hΘ, _, _, hκ, _, _, hl, s, _, _, hs', _, _, hC, _, _,
      hb => by
    cases hκ with
    | nil =>
      exact .recursor _ _ _ _ _ _ s (.cons hl (.cons (Telescope.packLevel_equiv .nil hl) .nil))
        (.snoc (.snoc .nil hA) (hΘ.pack .nil hl)) hu hs' (.cons (hC.rename _) .nil)
        (.cons (Term.LevelEquiv.unpack r (Term.LevelEquiv.refl _) (hΘ.rename _) .nil hl s hs'
          (hC.rename _) (hb.rename _)) .nil)
    | cons _ h hs =>
      exact .recursor _ _ _ _ _ _ s (.cons h (.cons (Telescope.packLevel_equiv hs hl) .nil))
        (.snoc (.snoc .nil hA) (hΘ.pack hs hl)) hu hs' (.cons (hC.rename _) .nil)
        (.cons (Term.LevelEquiv.unpack r (Term.LevelEquiv.refl _) (hΘ.rename _) hs hl s hs'
          (hC.rename _) (hb.rename _)) .nil)

theorem States.LevelEquiv.getAt {k : Nat} {Γ : Scope} : {Ss₁ Ss₂ : States k Γ} →
    States.LevelEquiv Ss₁ Ss₂ → (j : Nat) →
      (Ss₁.get j = none ∧ Ss₂.get j = none) ∨
        ∃ (n : Nat) (ps : List Parameter) (S₁ S₂ : Telescope k (Γ.extend n) ps),
          Ss₁.get j = some ⟨n, ps, S₁⟩ ∧ Ss₂.get j = some ⟨n, ps, S₂⟩ ∧
          Telescope.LevelEquiv S₁ S₂ ∧ Universe.ListEquiv (Ss₁.sorts j) (Ss₂.sorts j)
  | _, _, .nil, _ => .inl ⟨rfl, rfl⟩
  | _, _, .cons hS hκ _, 0 => .inr ⟨_, _, _, _, rfl, rfl, hS, hκ⟩
  | _, _, .cons _ _ hs, j + 1 => hs.getAt j

theorem States.LevelEquiv.stateOf {k : Nat} {Γ : Scope} (names : List Name) (D : Name)
    {Ss₁ Ss₂ : States k Γ} (h : States.LevelEquiv Ss₁ Ss₂) :
    (Ss₁.stateOf names D = none ∧ Ss₂.stateOf names D = none) ∨
      ∃ (n : Nat) (ps : List Parameter) (S₁ S₂ : Telescope k (Γ.extend n) ps)
        (κs₁ κs₂ : List (Universe k)),
        Ss₁.stateOf names D = some ⟨n, ps, S₁, κs₁⟩ ∧
        Ss₂.stateOf names D = some ⟨n, ps, S₂, κs₂⟩ ∧
        Telescope.LevelEquiv S₁ S₂ ∧ Universe.ListEquiv κs₁ κs₂ := by
  unfold States.stateOf
  cases names.idxOf? D with
  | none => exact .inl ⟨rfl, rfl⟩
  | some j =>
    simp only
    rcases h.getAt j with ⟨h₁, h₂⟩ | ⟨n, ps, S₁, S₂, h₁, h₂, hS, hκ⟩
    · rw [h₁, h₂]; exact .inl ⟨rfl, rfl⟩
    · rw [h₁, h₂]
      exact .inr ⟨_, _, S₁, S₂, _, _, rfl, rfl, hS, hκ⟩

theorem Term.LevelEquiv.resume {k : Nat} {Γ Δ : Scope} {ps' : List Parameter} (r : Grade)
    (D : Name) (qs : List Quality) {ls₁ ls₂ : List (Level k)} (ps : List Grade)
    {as₁ as₂ : InstanceArgs k Γ Δ} {Ss₁ Ss₂ : States k Γ} {gs₁ gs₂ : DestructorBranches k Γ}
    (s : Quality) {l₁ l₂ : Level k} (χ : Grade) {S₁ S₂ : Telescope k Γ ps'}
    {κs₁ κs₂ : List (Universe k)} {v₁ v₂ : Term k Γ} (hl : Level.ListEquiv ls₁ ls₂)
    (has : InstanceArgs.LevelEquiv as₁ as₂) (hSs : States.LevelEquiv Ss₁ Ss₂)
    (hgs : DestructorBranches.LevelEquiv gs₁ gs₂) (hκ : l₁ ≈ l₂) (hS : Telescope.LevelEquiv S₁ S₂)
    (hκs : Universe.ListEquiv κs₁ κs₂) (hv : Term.LevelEquiv v₁ v₂) :
    Term.LevelEquiv (Term.resume r D qs ls₁ ps as₁ Ss₁ gs₁ ⟨s, l₁⟩ χ S₁ κs₁ v₁)
      (Term.resume r D qs ls₂ ps as₂ Ss₂ gs₂ ⟨s, l₂⟩ χ S₂ κs₂ v₂) := by
  have h0 := Telescope.packLevel_equiv hκs (Level.equivalence.refl .zero)
  have hT : Term.LevelEquiv (Term.inst D qs ls₁ ps as₁) (Term.inst D qs ls₂ ps as₂) :=
    .inst _ _ _ hl has
  exact .recursor _ _ _ _ _ _ s (.cons (Telescope.packLevel_equiv hκs h0) (.cons hκ .nil))
    (.snoc (.snoc .nil (hS.pack hκs h0)) hT) hv hκ (.cons (hT.rename _) .nil)
    (.cons (Term.LevelEquiv.unpack r (Term.LevelEquiv.refl _) (hS.rename _) hκs h0 s hκ
        (hT.rename _)
        (.corec _ _ _ _ hl ((has.rename _).rename _) (Terms.LevelEquiv.refl _)
          ((hSs.rename _).rename _) ((hgs.rename _).rename _)))
      (.cons (Term.LevelEquiv.refl _) .nil))

theorem Term.LevelEquiv.varyingTerms {k : Nat} {Γ : Scope} (n : Nat) {T₁ T₂ : Term k Γ}
    (hT : Term.LevelEquiv T₁ T₂) : Terms.LevelEquiv (T₁.varyingTerms n) (T₂.varyingTerms n) := by
  cases hT
  case inst has => exact has.varyingTerms n .nil
  all_goals exact Terms.LevelEquiv.refl _

theorem Term.positions_levelEquiv {k : Nat} {Γ : Scope} {ps : List Parameter}
    {κ₁ κ₂ : Universe k} (hq : κ₁.quality = κ₂.quality) (hl : κ₁.level ≈ κ₂.level) (r χ : Grade)
    {S₁ S₂ : Telescope k Γ ps} (hS : Telescope.LevelEquiv S₁ S₂) {κs₁ κs₂ : List (Universe k)}
    (hκs : Universe.ListEquiv κs₁ κs₂) {T₁ T₂ : Term k Γ} (hT : Term.LevelEquiv T₁ T₂) :
    Term.LevelEquiv (Term.positions κ₁ r χ S₁ κs₁ T₁) (Term.positions κ₂ r χ S₂ κs₂ T₂) := by
  obtain ⟨s, l₁⟩ := κ₁
  obtain ⟨_, l₂⟩ := κ₂
  cases hq
  have h0 := Telescope.packLevel_equiv hκs (Level.equivalence.refl .zero)
  exact .inst _ _ _ (.cons (Telescope.packLevel_equiv hκs h0) (.cons hl .nil))
    (.snoc (.snoc .nil (hS.pack hκs h0)) hT)

/-- The type of the positions of a state at instances equal up to their levels. -/
theorem Term.LevelEquiv.positionAt {k : Nat} {Γ : Scope} (names : List Name) (r χ : Grade)
    (s : Quality) {l₁ l₂ : Level k} {Ss₁ Ss₂ : States k Γ} (D : Name) {T₁ T₂ : Term k Γ}
    (hκ : l₁ ≈ l₂) (hSs : States.LevelEquiv Ss₁ Ss₂) (hT : Term.LevelEquiv T₁ T₂) :
    Term.LevelEquiv (Term.positionAt names ⟨s, l₁⟩ r χ Ss₁ D T₁)
      (Term.positionAt names ⟨s, l₂⟩ r χ Ss₂ D T₂) := by
  unfold Term.positionAt
  rcases hSs.stateOf names D with ⟨h₁, h₂⟩ | ⟨n, ps', S₁, S₂, κs₁, κs₂, h₁, h₂, hS, hκs⟩
  · rw [h₁, h₂]; exact hT
  · rw [h₁, h₂]
    dsimp only
    rcases hS.instantiateTerms (hT.varyingTerms n) with
      ⟨h₁', h₂'⟩ | ⟨S₁', S₂', h₁', h₂', hS'⟩
    · rw [h₁', h₂']; exact hT
    · rw [h₁', h₂']
      exact Term.positions_levelEquiv (κ₁ := ⟨s, l₁⟩) (κ₂ := ⟨s, l₂⟩) rfl hκ r χ hS'
        hκs hT

mutual

/-- The types with the positions of the states at a nesting, at types equal up to their levels. -/
theorem Term.LevelEquiv.positionsIn {k : Nat} (names : List Name) (r χ : Grade) (s : Quality)
    {l₁ l₂ : Level k} (hκ : l₁ ≈ l₂) :
    {Γ : Scope} → {Ss₁ Ss₂ : States k Γ} → States.LevelEquiv Ss₁ Ss₂ → (ν : Nest Name) →
      {T₁ T₂ : Term k Γ} → Term.LevelEquiv T₁ T₂ →
        Term.LevelEquiv (T₁.positionsIn names ⟨s, l₁⟩ r χ Ss₁ ν)
          (T₂.positionsIn names ⟨s, l₂⟩ r χ Ss₂ ν)
  | _, _, _, _, .plain, _, _, hT => by simp only [Term.positionsIn]; exact hT
  | _, _, _, hSs, .direct D, _, _, hT => by
    simp only [Term.positionsIn]
    exact Term.LevelEquiv.positionAt names r χ s D hκ hSs hT
  | _, _, _, hSs, .inst νs, _, _, hT => by
    have hT' := hT
    cases hT with
    | inst _ _ _ hl has =>
      simp only [Term.positionsIn]
      exact .inst _ _ _ hl (InstanceArgs.LevelEquiv.positionsIn names r s hκ hSs νs has)
    | _ => simp only [Term.positionsIn]; exact hT'

/-- The arguments with the positions of the states at their nestings, at arguments equal up to
their levels. -/
theorem InstanceArgs.LevelEquiv.positionsIn {k : Nat} (names : List Name) (r : Grade)
    (s : Quality) {l₁ l₂ : Level k} (hκ : l₁ ≈ l₂) :
    {Γ Δ : Scope} → {Ss₁ Ss₂ : States k Γ} → States.LevelEquiv Ss₁ Ss₂ →
      (νs : List (Nest Name)) → {as₁ as₂ : InstanceArgs k Γ Δ} → InstanceArgs.LevelEquiv as₁ as₂ →
        InstanceArgs.LevelEquiv (InstanceArgs.positionsIn names ⟨s, l₁⟩ r Ss₁ νs as₁)
          (InstanceArgs.positionsIn names ⟨s, l₂⟩ r Ss₂ νs as₂)
  | _, _, _, _, _, [], _, _, h => by simp only [InstanceArgs.positionsIn]; exact h
  | _, _, _, _, _, _ :: _, _, _, .nil => by simp only [InstanceArgs.positionsIn]; exact .nil
  | _, _, _, _, hSs, ν :: νs, _, _, .snoc has hB => by
    simp only [InstanceArgs.positionsIn]
    exact .snoc (InstanceArgs.LevelEquiv.positionsIn names r s hκ hSs νs has)
      (Term.LevelEquiv.positionsIn names r Grade.one s hκ (hSs.rename _) ν hB)

end

/-- The type of the branch of a destructor at results equal up to their levels. -/
theorem Term.LevelEquiv.branchResult {k k' : Nat} {Ψ Γ : Scope} (names : List Name)
    (B : Term k' Ψ) (κ : Universe k) (r χ : Grade) (Ss : States k Γ) {T₁ T₂ : Term k Γ}
    (hT : Term.LevelEquiv T₁ T₂) :
    Term.LevelEquiv (Term.branchResult names B κ r χ Ss T₁)
      (Term.branchResult names B κ r χ Ss T₂) :=
  Term.LevelEquiv.positionsIn names r χ κ.quality (Level.equivalence.refl κ.level)
    (States.LevelEquiv.refl Ss) _ hT

theorem Term.LevelEquiv.observed {k : Nat} {Γ : Scope} (names : List Name) (rec : Option Name)
    (r : Grade) (qs : List Quality) {ls₁ ls₂ : List (Level k)} (ps : List Grade)
    {T₁ T₂ : Term k Γ} {Ss₁ Ss₂ : States k Γ} {gs₁ gs₂ : DestructorBranches k Γ}
    (s : Quality) {l₁ l₂ : Level k} (χ : Grade) {v₁ v₂ : Term k Γ} (hl : Level.ListEquiv ls₁ ls₂)
    (hT : Term.LevelEquiv T₁ T₂) (hSs : States.LevelEquiv Ss₁ Ss₂)
    (hgs : DestructorBranches.LevelEquiv gs₁ gs₂) (hκ : l₁ ≈ l₂) (hv : Term.LevelEquiv v₁ v₂) :
    Term.LevelEquiv (Term.observed names rec r qs ls₁ ps T₁ Ss₁ gs₁ ⟨s, l₁⟩ χ v₁)
      (Term.observed names rec r qs ls₂ ps T₂ Ss₂ gs₂ ⟨s, l₂⟩ χ v₂) := by
  unfold Term.observed
  cases rec with
  | none => exact hv
  | some D =>
    cases hT with
    | inst _ _ _ _ has =>
      simp only
      rcases hSs.stateOf names D with ⟨h₁, h₂⟩ | ⟨n, ps', S₁, S₂, κs₁, κs₂, h₁, h₂, hS, hκs⟩
      · rw [h₁, h₂]; exact hv
      · rw [h₁, h₂]
        dsimp only
        rcases hS.instantiateTerms (has.varyingTerms n .nil) with
          ⟨h₁', h₂'⟩ | ⟨S₁', S₂', h₁', h₂', hS'⟩
        · rw [h₁', h₂']; exact hv
        · rw [h₁', h₂']
          exact Term.LevelEquiv.resume r D qs ps s χ hl has hSs hgs hκ hS' hκs hv
    | _ => exact hv

mutual

/-- A type equal up to its levels to an instance at the positions of a nesting is one. -/
theorem Term.LevelEquiv.instancesAt {k : Nat} {α : Type} :
    {Γ : Scope} → {T₁ T₂ : Term k Γ} → Term.LevelEquiv T₁ T₂ → {ν : Nest α} →
      T₁.InstancesAt ν → T₂.InstancesAt ν
  | _, _, _, _, .plain, _ => trivial
  | _, _, _, .inst _ _ _ _ _, .direct _, _ => trivial
  | _, _, _, .inst _ _ _ _ has, .inst _, h => InstanceArgs.LevelEquiv.instancesAt has h
  | _, _, _, .var _ _, .direct _, h | _, _, _, .var _ _, .inst _, h
  | _, _, _, .sort .., .direct _, h | _, _, _, .sort .., .inst _, h
  | _, _, _, .const .., .direct _, h | _, _, _, .const .., .inst _, h
  | _, _, _, .equality .., .direct _, h | _, _, _, .equality .., .inst _, h
  | _, _, _, .transp .., .direct _, h | _, _, _, .transp .., .inst _, h
  | _, _, _, .reflProof .., .direct _, h | _, _, _, .reflProof .., .inst _, h
  | _, _, _, .propExt .., .direct _, h | _, _, _, .propExt .., .inst _, h
  | _, _, _, .ctor .., .direct _, h | _, _, _, .ctor .., .inst _, h
  | _, _, _, .recursor .., .direct _, h | _, _, _, .recursor .., .inst _, h
  | _, _, _, .obs .., .direct _, h | _, _, _, .obs .., .inst _, h
  | _, _, _, .corec .., .direct _, h | _, _, _, .corec .., .inst _, h
  | _, _, _, .coind .., .direct _, h | _, _, _, .coind .., .inst _, h => h.elim

/-- Arguments equal up to their levels to instances at the positions of their nestings are. -/
theorem InstanceArgs.LevelEquiv.instancesAt {k : Nat} {α : Type} :
    {Γ Δ : Scope} → {as₁ as₂ : InstanceArgs k Γ Δ} → InstanceArgs.LevelEquiv as₁ as₂ →
      {νs : List (Nest α)} → as₁.InstancesAt νs → as₂.InstancesAt νs
  | _, _, _, _, .nil, [], _ | _, _, _, _, .nil, _ :: _, _ => trivial
  | _, _, _, _, .snoc _ _, [], _ => trivial
  | _, _, _, _, .snoc has hB, _ :: _, h => ⟨hB.instancesAt h.1, has.instancesAt h.2⟩

end

/-- Arguments equal up to their levels, at the parameters with a position, to instances at the
positions of their nestings are. -/
theorem InstanceArgs.instancesAt_of_levelEquiv {k : Nat} {α : Type} {Γ Δ : Scope}
    {as as' : InstanceArgs k Γ Δ} {νs : List (Nest α)} (h : as.InstancesAt νs)
    (ha : ∀ (e : Scope.Entry) (x : Var Δ e),
      Nesting.ofArgs νs x ≠ .plain → Term.LevelEquiv (as.toSubst x) (as'.toSubst x)) :
    as'.InstancesAt νs :=
  InstanceArgs.instancesAt_of_toSubst _ _ fun e x => by
    cases hx : (Nesting.ofArgs νs x) with
    | plain => trivial
    | _ =>
      rw [← hx]
      exact (ha e x (by rw [hx]; exact nofun)).instancesAt
        (InstanceArgs.instancesAt_toSubst _ _ h e x)

/-! ## Map of a Codata Type -/

namespace TypeDeclaration.AsMany

variable {k : Nat} {decl : TypeDeclaration} {qs : List Quality} {ls₁ ls₂ : List (Level k)}
  {ps : List Grade} (hI₁ : decl.AsMany qs ls₁ ps) (hI₂ : decl.AsMany qs ls₂ ps)
  (hls : Level.ListEquiv ls₁ ls₂) {Γ : Scope} {as₁ as₂ : InstanceArgs k Γ decl.scope}
  (has : InstanceArgs.LevelEquiv as₁ as₂)

include hls has

theorem mapStates_levelEquiv :
    (Ds : List Name) → States.LevelEquiv (hI₁.mapStates as₁ Ds) (hI₂.mapStates as₂ Ds)
  | [] => .nil
  | _ :: Ds => .cons (.cons _ _ (.inst _ _ _ hls (has.boundVarying _)) .nil)
      (.cons _ (hI₁.sort_levelEquiv hI₂ rfl hls).2 .nil) (mapStates_levelEquiv Ds)

theorem mapObservation_levelEquiv (c : decl.CodataCase hI₁.inst) :
    Term.LevelEquiv (hI₁.mapObservation c as₁) (hI₂.mapObservation c as₂) :=
  .obs _ _ _ _ hls (((has.boundVarying _).rename _).rename _) (Term.LevelEquiv.refl _)
    (Terms.LevelEquiv.refl _)

theorem mapResult_levelEquiv (c : decl.CodataCase hI₁.inst) :
    Term.LevelEquiv (hI₁.mapResult c as₁) (hI₂.mapResult c as₂) :=
  (Term.substLevels_levelEquiv (hls.getFin hI₁.levels hI₂.levels) c.B).subst
    (Subst.LevelEquiv.liftN _ (c.hd.obsSubst_levelEquiv
      (fun _ _ => .obs _ _ _ _ hls (((has.boundVarying _).rename _).rename _)
        (Term.LevelEquiv.refl _) (Terms.LevelEquiv.refl _))
      ((has.boundVarying _).rename _).toSubst))

end TypeDeclaration.AsMany

/-! ## Resumption -/

mutual

/-- The types of the resumptions at types equal up to their levels are equal up to their levels. -/
theorem Term.LevelEquiv.targetIn {k : Nat} (names : List Name) (r : Grade) (s : Quality)
    {l₁ l₂ : Level k} (hκ : l₁ ≈ l₂) {χ : Grade} :
    {Γ : Scope} → {Ss₁ Ss₂ : States k Γ} → States.LevelEquiv Ss₁ Ss₂ → (ν : Nest Position) →
      {T₁ T₂ : Term k Γ} → Term.LevelEquiv T₁ T₂ →
        Term.LevelEquiv (T₁.targetIn names ⟨s, l₁⟩ r χ Ss₁ ν)
          (T₂.targetIn names ⟨s, l₂⟩ r χ Ss₂ ν)
  | _, _, _, _, .plain, _, _, hT | _, _, _, _, .direct (.corec _), _, _, hT => by
    simp only [Term.targetIn]
    exact hT
  | _, _, _, hSs, .direct (.next decl νs), _, _, hT => by
    have hT' := hT
    cases hT with
    | inst _ _ _ hl has =>
      simp only [Term.targetIn]
      split
      · rename_i hI
        have hs := hI.sort_levelEquiv (hI.levelEquiv hl) rfl hl
        rw [dite_eq_left (hI.levelEquiv hl)]
        exact Term.positions_levelEquiv hs.1 hs.2 _ _ (.cons _ _ (.inst _ _ _ hl
          (InstanceArgs.LevelEquiv.positionsIn names r s hκ hSs _ has)) .nil) (.cons _ hs.2 .nil)
          (.inst _ _ _ hl (InstanceArgs.LevelEquiv.targetIn names r s hκ hSs νs has))
      · rename_i hI
        rw [dite_eq_right fun h => hI (h.levelEquiv hl.symm)]
        exact hT'
    | _ => simp only [Term.targetIn]; exact hT'
  | _, _, _, hSs, .inst νs, _, _, hT => by
    have hT' := hT
    cases hT with
    | inst _ _ _ hl has =>
      simp only [Term.targetIn]
      exact .inst _ _ _ hl (InstanceArgs.LevelEquiv.targetIn names r s hκ hSs νs has)
    | _ => simp only [Term.targetIn]; exact hT'

theorem InstanceArgs.LevelEquiv.targetIn {k : Nat} (names : List Name) (r : Grade)
    (s : Quality) {l₁ l₂ : Level k} (hκ : l₁ ≈ l₂) :
    {Γ Δ : Scope} → {Ss₁ Ss₂ : States k Γ} → States.LevelEquiv Ss₁ Ss₂ →
      (νs : List (Nest Position)) → {as₁ as₂ : InstanceArgs k Γ Δ} →
        InstanceArgs.LevelEquiv as₁ as₂ →
          InstanceArgs.LevelEquiv (InstanceArgs.targetIn names ⟨s, l₁⟩ r Ss₁ νs as₁)
            (InstanceArgs.targetIn names ⟨s, l₂⟩ r Ss₂ νs as₂)
  | _, _, _, _, _, [], _, _, h => by simp only [InstanceArgs.targetIn]; exact h
  | _, _, _, _, _, _ :: _, _, _, .nil => by simp only [InstanceArgs.targetIn]; exact .nil
  | _, _, _, _, hSs, ν :: νs, _, _, .snoc has hB => by
    simp only [InstanceArgs.targetIn]
    exact .snoc (InstanceArgs.LevelEquiv.targetIn names r s hκ hSs νs has)
      (Term.LevelEquiv.targetIn names r s hκ (hSs.rename _) ν hB)

end

mutual

/-- The resumption of terms equal up to their levels, at states, branches and types equal up to
their levels, is a term equal up to its levels to that of the first ones. -/
theorem Term.Resumed.levelEquiv {sig : Signature} {k : Nat} (hsig : sig.Distinct)
    {names : List Name} {r : Grade} {qs : List Quality} {ls₁ ls₂ : List (Level k)}
    {ps : List Grade} {s : Quality} {l₁ l₂ : Level k} (hl : Level.ListEquiv ls₁ ls₂)
    (hκ : l₁ ≈ l₂) :
    {χ : Grade} → {Γ : Scope} → {Ss₁ Ss₂ : States k Γ} → {gs₁ gs₂ : DestructorBranches k Γ} →
      {ν : Nest Position} → {T₁ T₂ t₁ t₂ w₁ : Term k Γ} →
      Term.Resumed sig names r qs ls₁ ps ⟨s, l₁⟩ χ Ss₁ gs₁ ν T₁ t₁ w₁ →
      States.LevelEquiv Ss₁ Ss₂ → DestructorBranches.LevelEquiv gs₁ gs₂ →
      Term.LevelEquiv T₁ T₂ → Term.LevelEquiv t₁ t₂ →
        ∃ w₂, Term.Resumed sig names r qs ls₂ ps ⟨s, l₂⟩ χ Ss₂ gs₂ ν T₂ t₂ w₂ ∧
          Term.LevelEquiv w₁ w₂
  | _, _, _, _, _, _, _, _, _, _, t₂, _, .plain, _, _, _, ht => ⟨t₂, .plain, ht⟩
  | χ, _, _, _, _, _, _, _, _, _, _, _, .block (D := D) hT, hSs, hgs, hTT, ht =>
    ⟨_, .block (hTT.instancesAt (ν := Nest.direct D) hT),
      Term.LevelEquiv.observed names (some D) r qs ps s χ hl hTT hSs hgs hκ ht⟩
  | _, _, _, _, _, _, _, _, _, _, _, _, .next hI has, hSs, _, hTT, ht => by
    cases hTT with
    | inst _ _ _ hls hase =>
      have hs := hI.sort_levelEquiv (hI.levelEquiv hls) rfl hls
      exact ⟨_, .next (hI.levelEquiv hls) (hase.instancesAt has),
        Term.position_levelEquiv hs.1 hs.2 _ _ (.cons _ _ (.inst _ _ _ hls
          (InstanceArgs.LevelEquiv.positionsIn names r s hκ hSs _ hase)) .nil) (.cons _ hs.2 .nil)
          (.cons ht .nil)
          (.inst _ _ _ hls (InstanceArgs.LevelEquiv.targetIn names r s hκ hSs _ hase))⟩
  | _, Γ, _, Ss₂, _, gs₂, _, _, _, _, _, _,
      .codata (decl := decl) (T := T) (E := E) (ls' := ls'₁) (as := as₁) (νs := νs) (gs' := gs'₁)
        h hI has hdir hpo hind hnest hgl hgs hgo hgt,
      hSs, hgse₀, hTT, ht => by
    cases hTT with
    | @inst _ _ _ _ _ ls'₂ _ _ as₂ hls hase =>
      have hI₂ := hI.levelEquiv hls
      have hpos := InstanceArgs.LevelEquiv.positionsIn names r s hκ hSs (Nest.sources νs) hase
      -- The branch `g` of the case `c` at the levels `ls'₂`.
      let Branch (c : decl.CodataCase hI.inst)
          (g : Term k (((Γ.extend decl.varyingParams.length).extend 1).extend c.ps₁.length)) :
          Prop :=
        (¬decl.Reaches hI.inst E c.T'.name →
          g = (Term.var₀ .zero).rename (Ren.weakenN c.ps₁.length)) ∧
        (decl.Reaches hI.inst E c.T'.name →
          Term.Resumed sig names r qs ls₂ ps ⟨s, l₂⟩ (hI.mapOwnership c)
            (((Ss₂.rename (Ren.weakenN _)).rename (Ren.weakenN 1)).rename (Ren.weakenN _))
            (((gs₂.rename (Ren.weakenN _)).rename (Ren.weakenN 1)).rename (Ren.weakenN _))
            (hI.mapNest c νs) (hI₂.mapResult c as₂)
            (hI₂.mapObservation c
              (InstanceArgs.positionsIn names ⟨s, l₂⟩ r Ss₂ (Nest.sources νs) as₂)) g)
      obtain ⟨gs'₂, hgse, hQ⟩ := DestructorBranches.LevelEquiv.exists_of_forall gs'₁
        (fun i b => ∀ c : decl.CodataCase hI.inst, c.i = i →
          ∃ g, b = ⟨decl.varyingParams.length, 1, c.ps₁.length, g⟩ ∧ Branch c g)
        (fun i n' m' a' g₁ hi => by
          obtain ⟨c, rfl⟩ := TypeDeclaration.exists_codataCase hI.inst
            (hgl ▸ DestructorBranches.lt_length_of_get hi)
          have hT' := List.mem_of_getElem?
            (TypeDeclaration.codataTypes_getElem?_of_codataCases (List.mem_of_getElem? c.hi))
          have hn := hsig.destructors_nodup ⟨h.1, hT', rfl⟩
          obtain ⟨g, hg⟩ := hgs c
          cases Option.some.inj (hi.symm.trans hg)
          suffices ∃ g₂, Term.LevelEquiv g g₂ ∧ Branch c g₂ from
            let ⟨g₂, hgg, hq⟩ := this
            ⟨g₂, hgg, fun c' hc' => by
              cases TypeDeclaration.CodataCase.ext_index hn hc'
              exact ⟨g₂, rfl, hq⟩⟩
          by_cases hn' : c.T'.name = E
          · have hT := (hdir.reaches_iff (I := hI.inst)).2 hn'
            obtain ⟨g₂, hres, hgg⟩ := Term.Resumed.levelEquiv hsig hl hκ (hgt c g hT hg)
              (((hSs.rename _).rename _).rename _) (((hgse₀.rename _).rename _).rename _)
              (hI.mapResult_levelEquiv hI₂ hls hase c)
              (hI.mapObservation_levelEquiv hI₂ hls hpos c)
            exact ⟨g₂, hgg, fun h' => absurd hT h', fun _ => hres⟩
          · have hT := fun h => hn' ((hdir.reaches_iff (I := hI.inst)).1 h)
            exact ⟨_, hgo c g hT hg ▸ .refl _, fun _ => rfl, fun h' => absurd h' hT⟩)
      have hQ' : ∀ (c : decl.CodataCase hI.inst)
          (g : Term k (((Γ.extend decl.varyingParams.length).extend 1).extend c.ps₁.length)),
          gs'₂.get c.i = some ⟨decl.varyingParams.length, 1, c.ps₁.length, g⟩ → Branch c g :=
        fun c g hg =>
        let ⟨g', hg', hq⟩ := hQ c.i _ hg c rfl
        (show g' = g by cases hg'; rfl) ▸ hq
      refine ⟨_, .codata h hI₂ (hase.instancesAt has) hdir hpo hind hnest
        (hgse.length_eq.symm.trans hgl)
          (fun c => ?_) (fun c g hT hg => (hQ' c g hg).1 hT)
          (fun c g hT hg => (hQ' c g hg).2 hT),
        .corec _ _ _ _ hls (InstanceArgs.LevelEquiv.targetIn names r s hκ hSs νs hase)
          (.cons ht .nil) (hI.mapStates_levelEquiv hI₂ hls hpos _) hgse⟩
      obtain ⟨g, hg⟩ := hgs c
      obtain ⟨g₂, hg₂, -⟩ := hgse.get hg
      exact ⟨g₂, hg₂⟩
  | _, Γ, _, Ss₂, _, gs₂, _, _, _, _, t₂, _,
      .data (decl := decl) (E := E) (qs' := qs') (ls' := ls'₁) (ps' := ps') (as := as₁) (νs := νs)
        (Cs := Cs₁) (us := us₁) h hI has hpo hCl hC hul hus hut,
      hSs, hgse₀, hTT, ht => by
    cases hTT with
    | @inst _ _ _ _ _ ls'₂ _ _ as₂ hls hase =>
      have hI₂ := hI.levelEquiv hls
      have hL := hls.getFin hI.levels hI₂.levels
      have hbv := hase.boundVarying decl.varying
      have htv := (InstanceArgs.LevelEquiv.targetIn names r s hκ hSs νs hase).boundVarying
        decl.varying
      obtain ⟨Cs₂, hCse, hCQ⟩ := Motives.LevelEquiv.exists_of_forall Cs₁
        (fun j b => ∀ T', decl.dataTypes[j]? = some T' → b = ⟨decl.varyingParams.length,
          (hI₂.typeAt T'.name
            (InstanceArgs.targetIn names ⟨s, l₂⟩ r Ss₂ νs as₂)).rename Ren.weaken⟩)
        (fun j n C₁ hj => by
          obtain ⟨T', hT'⟩ : ∃ T', decl.dataTypes[j]? = some T' :=
            ⟨_, List.getElem?_eq_getElem (hCl ▸ Motives.lt_length_of_get hj)⟩
          rw [hC j T' hT'] at hj
          cases hj
          exact ⟨_, (Term.LevelEquiv.inst _ _ _ hls htv).rename _,
            fun T'' hT'' => by rw [hT'] at hT''; cases hT''; rfl⟩)
      obtain ⟨us₂, huse, huQ⟩ := Branches.LevelEquiv.exists_of_forall us₁
        (fun i b => ∀ c : decl.DataCase, c.i = i → ∃ ws,
          b = ⟨decl.varyingParams.length, (c.con.params hI.inst).length,
            (c.con.nestResultParams hI.inst decl.names).length,
            .ctor c.T'.name qs' ls'₂ ps'
              ((((InstanceArgs.targetIn names ⟨s, l₂⟩ r Ss₂ νs as₂).boundVarying
                decl.varying).rename (Ren.weakenN _)).rename (Ren.weakenN _))
              c.con.name ws⟩ ∧
          Terms.Resumed sig names r qs ls₂ ps ⟨s, l₂⟩ decl.varying (Nest.ofArgs νs)
            (((Ss₂.rename (Ren.weakenN _)).rename (Ren.weakenN _)).rename (Ren.weakenN _))
            (((gs₂.rename (Ren.weakenN _)).rename (Ren.weakenN _)).rename (Ren.weakenN _))
            ((c.con.fields hI.inst).nest decl.names)
            ((c.con.fields hI.inst).nestIn (fun _ => none) (Nesting.ofArgs νs))
            ((((c.con.fieldsAt hI.inst hI₂.levelSubst (as₂.boundVarying decl.varying)).rename
              (Ren.weakenN (c.con.params hI.inst).length)).typesAt (Args.bound _)).rename
              (Ren.weakenN (c.con.nestResultParams hI.inst decl.names).length))
            ((Args.bound (c.con.params hI.inst)).terms.rename (Ren.weakenN _))
            (Args.bound (c.con.nestResultParams hI.inst decl.names)).terms ws)
        (fun i v n m u₁ hi => by
          obtain ⟨⟨j, T', con⟩, hc⟩ : ∃ x, decl.cases[i]? = some x :=
            ⟨_, List.getElem?_eq_getElem (hul ▸ Branches.lt_length_of_get hi)⟩
          obtain ⟨-, ws₁, hw₁⟩ := hus ⟨i, j, T', con, hc⟩
          rw [hw₁] at hi
          cases hi
          obtain ⟨ws₂, hr, hwe⟩ :=
            Terms.Resumed.levelEquiv hsig hl hκ (hut ⟨i, j, T', con, hc⟩ ws₁ hw₁)
            ((hSs.rename _).rename _ |>.rename _) ((hgse₀.rename _).rename _ |>.rename _)
            (((Constructor.fieldsAt_levelEquiv con hI.inst hL hbv).rename _).typesAt
              (Args.LevelEquiv.refl _) |>.rename _)
            (Terms.LevelEquiv.refl _) (Terms.LevelEquiv.refl _)
          exact ⟨_, .ctor _ _ _ _ hls ((htv.rename _).rename _) hwe,
            fun ⟨_, j', T'', con', hc'⟩ hi' => by
              subst hi'; rw [hc] at hc'; cases hc'; exact ⟨ws₂, rfl, hr⟩⟩)
      refine ⟨_, .data h hI₂ (hase.instancesAt has) hpo
          (hCse.length_eq.symm.trans hCl)
          (fun j T' hj => ?_) (huse.length_eq.symm.trans hul) (fun c => ?_)
          (fun c ws hw => ?_),
        .recursor _ _ _ _ _ _ _ hls
          (InstanceArgs.LevelEquiv.positionsIn names r s hκ hSs (Nest.sources νs) hase) ht
          (Level.subst_equiv hL _) hCse huse⟩
      · rcases hCse.get j with ⟨h₁, -⟩ | ⟨n, C₁, C₂, -, h₂, -⟩
        · rw [hC j T' hj] at h₁
          cases h₁
        · rw [h₂]
          exact congrArg some (hCQ j _ h₂ T' hj)
      · obtain ⟨hg, ws₁, hw₁⟩ := hus c
        obtain ⟨u₂, hu₂, -⟩ := huse.get hw₁
        obtain ⟨ws, hb, -⟩ := huQ c.i _ hu₂ c rfl
        exact ⟨(huse.grades c.i).trans hg, ws, hu₂.trans (congrArg some hb)⟩
      · obtain ⟨ws', hb, hr⟩ := huQ c.i _ hw c rfl
        simp only [Sigma.mk.injEq, heq_eq_eq, true_and, Term.ctor.injEq] at hb
        obtain ⟨-, rfl⟩ := hb
        exact hr

/-- The terms that rebuild a constructor from fields equal up to their levels, at states, branches
and types equal up to their levels, are equal up to their levels to those of the first ones. -/
theorem Terms.Resumed.levelEquiv {sig : Signature} {k : Nat} (hsig : sig.Distinct)
    {names : List Name} {r : Grade} {qs : List Quality} {ls₁ ls₂ : List (Level k)}
    {ps : List Grade} {s : Quality} {l₁ l₂ : Level k} (hl : Level.ListEquiv ls₁ ls₂)
    (hκ : l₁ ≈ l₂) {nv : Nat} {μ : Nest Position} :
    {Γ : Scope} → {Ss₁ Ss₂ : States k Γ} → {gs₁ gs₂ : DestructorBranches k Γ} →
      {ns : List (Nest Name)} → {νs : List (Nest Position)} →
      {As₁ As₂ ts₁ ts₂ ys₁ ys₂ ws₁ : Terms k Γ} →
      Terms.Resumed sig names r qs ls₁ ps ⟨s, l₁⟩ nv μ Ss₁ gs₁ ns νs As₁ ts₁ ys₁ ws₁ →
      States.LevelEquiv Ss₁ Ss₂ → DestructorBranches.LevelEquiv gs₁ gs₂ →
      Terms.LevelEquiv As₁ As₂ → Terms.LevelEquiv ts₁ ts₂ → Terms.LevelEquiv ys₁ ys₂ →
        ∃ ws₂, Terms.Resumed sig names r qs ls₂ ps ⟨s, l₂⟩ nv μ Ss₂ gs₂ ns νs As₂ ts₂ ys₂ ws₂ ∧
          Terms.LevelEquiv ws₁ ws₂
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, .nil, _, _, .nil, .nil, .nil => ⟨_, .nil, .nil⟩
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, .plain h, hSs, hgs, .cons _ hAs, .cons ht hts, hys =>
    let ⟨ws₂, hr, hw⟩ := Terms.Resumed.levelEquiv hsig hl hκ h hSs hgs hAs hts hys
    ⟨_, .plain hr, .cons ht hw⟩
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, .positioned hν hw h, hSs, hgs, .cons hA hAs,
      .cons ht hts, hys =>
    let ⟨w₂, hr₁, hw₁⟩ := Term.Resumed.levelEquiv hsig hl hκ hw hSs hgs hA ht
    let ⟨ws₂, hr, hw⟩ := Terms.Resumed.levelEquiv hsig hl hκ h hSs hgs hAs hts hys
    ⟨_, .positioned hν hr₁ hr, .cons hw₁ hw⟩
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, .recursive hΔ h, hSs, hgs, .cons hA hAs, .cons _ hts,
      .cons hy hys =>
    let ⟨ws₂, hr, hw⟩ := Terms.Resumed.levelEquiv hsig hl hκ h hSs hgs hAs hts hys
    by cases hA; exact ⟨_, .recursive hΔ hr, .cons hy hw⟩

end

/-! ## Computation

A step of reduction, a sequence of steps and a computation to a canonical term keep two terms equal
up to their levels, in a signature whose names are distinct. -/

theorem Red.levelEquiv {sig : Signature} {k : Nat} {Γ : Scope} {t t' u : Term k Γ}
    (hsig : sig.Distinct) (hr : Red sig t u) (h : Term.LevelEquiv t t') :
    ∃ u', Red sig t' u' ∧ Term.LevelEquiv u u' := by
  induction hr generalizing t' with
  | delta hd hqp hl hκ =>
    cases h with
    | const _ _ _ hls =>
      have hl' := hls.length_eq.symm.trans hl
      exact ⟨_, .delta hd hqp hl' hκ,
        (Term.substLevels_levelEquiv (hls.getFin hl hl') _).rename _⟩
  | iota hdecl hi hD hc hI hu hrs hv hq =>
    cases h with
    | recursor _ _ _ _ _ _ s hls has ht hκ hCs hus =>
      cases ht with
      | ctor _ _ _ _ _ _ hts =>
        obtain ⟨ts₂, rfl, htse⟩ := Args.exists_of_terms_levelEquiv _ hts
        have hI' := hI.levelEquiv hls
        obtain ⟨u', hu', huu⟩ := hus.get hu
        obtain ⟨rs₂, hrs₂, hrse⟩ := Terms.ResultTerms.levelEquiv hsig
          (Lifting.LevelEquiv.ofMotives _ _ _ _ hls
            (by exact Telescope.LevelEquiv.subst (has.split _).1.toSubst
                  (Telescope.substLevels_levelEquiv (hls.getFin hI.levels hI'.levels) _))
            has hκ hCs) (fun _ => rfl)
          (fun D => .recursor _ _ _ D _ _ s hls ((has.boundVarying _).rename _)
            (Term.LevelEquiv.refl _) hκ ((hCs.rename _).rename _) ((hus.rename _).rename _))
          hrs ((Constructor.fieldsAt_levelEquiv _ _ (hls.getFin hI.levels hI'.levels)
            has).typesAt htse)
          htse.terms
        obtain ⟨v', hv', hvv⟩ :=
          huu.instantiateTerms₃ (has.varyingTerms _ .nil) htse.terms hrse.terms hv
        exact ⟨v', .iota hdecl hi hD hc hI' hu' hrs₂ hv' hq, hvv⟩
  | recursor _ hq ih =>
    cases h with
    | recursor _ _ _ _ _ _ _ hl has ht hκ hCs hus =>
      obtain ⟨u', hr', hu⟩ := ih ht
      exact ⟨_, .recursor hr' hq, .recursor _ _ _ _ _ _ _ hl has hu hκ hCs hus⟩
  | beta hdecl hi hD hI hg hv hd hT hB hκ hw =>
    cases h with
    | obs _ _ _ _ _ _ ht hbs =>
      have hc := ht
      cases ht with
      | corec _ _ _ _ hls has hss hSs hgs =>
        obtain ⟨g', hg', hgg⟩ := hgs.get hg
        obtain ⟨v', hv', hvv⟩ := hgg.instantiateTerms₃ (has.varyingTerms _ .nil) hss hbs hv
        have hI' := hI.levelEquiv hls
        obtain ⟨T₂, hT₂, hTT⟩ :=
          ((Term.substLevels_levelEquiv (hls.getFin hI.levels hI'.levels) _).subst
          (Subst.LevelEquiv.liftN _ (hd.obsSubst_levelEquiv
            (fun _ _ => .obs _ _ _ _ hls (has.rename _) (hc.rename _) (Terms.LevelEquiv.refl _))
            has.toSubst))).instantiateTerms hbs hT
        obtain ⟨w₂, hw₂, hww⟩ := hw.levelEquiv hsig hls
          (Level.subst_equiv (hls.getFin hI.levels hI'.levels) _)
          hSs hgs hTT hvv
        exact ⟨_, .beta hdecl hi hD hI' hg' hv' hd hT₂ hB hκ hw₂, hww⟩
  | obs _ hT hqp hB hκ ih =>
    cases h with
    | obs _ _ _ _ hl has ht hbs =>
      obtain ⟨u', hr', hu⟩ := ih ht
      exact ⟨_, .obs hr' hT hqp hB hκ, .obs _ _ _ _ hl has hu hbs⟩
  | transp hq =>
    cases h with
    | transp _ _ _ _ _ _ _ hu => exact ⟨_, .transp hq, hu⟩

theorem RedStar.levelEquiv {sig : Signature} {k : Nat} {Γ : Scope} {t t' u : Term k Γ}
    (hsig : sig.Distinct) (hr : RedStar sig t u) (h : Term.LevelEquiv t t') :
    ∃ u', RedStar sig t' u' ∧ Term.LevelEquiv u u' := by
  induction hr generalizing t' with
  | refl => exact ⟨t', .refl _, h⟩
  | step hr _ ih =>
    obtain ⟨u₁', hr', h₁⟩ := hr.levelEquiv hsig h
    obtain ⟨u', hs', h'⟩ := ih h₁
    exact ⟨u', .step hr' hs', h'⟩

theorem Computes.levelEquiv {sig : Signature} {t t' v : Term 0 []} (hsig : sig.Distinct)
    (hc : Computes sig t v) (h : Term.LevelEquiv t t') :
    ∃ v', Computes sig t' v' ∧ Term.LevelEquiv v v' := by
  obtain ⟨v', hs, hv⟩ := hc.1.levelEquiv hsig h
  exact ⟨v', ⟨hs, hc.2.levelEquiv hv⟩, hv⟩

/-! ## Nestings

Two terms or arguments of an instance equal up to their levels have the same nesting. -/

mutual

theorem Term.LevelEquiv.nest {k : Nat} {α : Type} (mark : Name → Option α) {Γ : Scope}
    {ν : Nesting α Γ} {t₁ t₂ : Term k Γ} :
    Term.LevelEquiv t₁ t₂ → t₁.nest mark @ν = t₂.nest mark @ν
  | .var _ _ => rfl
  | .sort _ _ => rfl
  | .const _ _ _ _ => rfl
  | .inst D _ _ _ has => by
    simp only [Term.nest]
    rw [InstanceArgs.LevelEquiv.nest mark has]
  | .ctor _ _ _ _ _ _ _ => rfl
  | .recursor _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | .obs _ _ _ _ _ _ _ _ => rfl
  | .corec _ _ _ _ _ _ _ _ _ => rfl
  | .equality .. | .reflProof .. | .transp .. | .propExt .. | .coind .. => rfl

theorem InstanceArgs.LevelEquiv.nest {k : Nat} {α : Type} (mark : Name → Option α) {Γ Δ : Scope}
    {ν : Nesting α Γ} {as₁ as₂ : InstanceArgs k Γ Δ} :
    InstanceArgs.LevelEquiv as₁ as₂ → as₁.nest mark @ν = as₂.nest mark @ν
  | .nil => rfl
  | .snoc has h => by
    simp only [InstanceArgs.nest]
    rw [Term.LevelEquiv.nest mark h, InstanceArgs.LevelEquiv.nest mark has]

end

/-! ## Equality of the Canonical Terms

The relations of the sorts read the levels of the sorts and of the instances by their values, so
that they give the types whose levels change for equal ones, with the same equality of their terms,
which relates the terms whose levels change for equal ones, and with the same relation of run time.
This is proved level by level, as the partial equivalence relations are, by induction on the clauses
that give a type of the level, together with the telescopes of the fields of its constructors, so
that each kind of declaration adds the cases of its clauses. -/

/-- The equality of the terms of the types of a level relates the terms whose levels change for
equal ones. -/
def LevelRel.RelInvariant (L : LevelRel) : Prop :=
  ∀ {A : Term 0 []} {R : TermRel} {t u t' u' : Term 0 []}, L.univ A R → R t u →
    Term.LevelEquiv t t' → Term.LevelEquiv u u' → R t' u'

/-- The relations of the sorts of a level read the levels by their values. -/
structure LevelRel.LevelInvariant (L : LevelRel) : Prop where
  /-- `ty(U_n)` gives them, with the same equality of their terms. -/
  univ {A A' : Term 0 []} {R : TermRel} : L.univ A R → Term.LevelEquiv A A' → L.univ A' R
  /-- `ty(Ω_n)` gives them, with the same truth. -/
  prop {P P' : Term 0 []} {b : Prop} : L.prop P b → Term.LevelEquiv P P' → L.prop P' b
  /-- `rt(U_n)` gives them, with the same relation of run time. -/
  run {P : Program} {A A' : Term 0 []} {R : RunRel} : L.run P A R → Term.LevelEquiv A A' →
    L.run P A' R
  /-- The equality of the terms of the types of `ty(U_n)` relates the terms whose levels change for
  equal ones. -/
  rel : L.RelInvariant

theorem Term.LevelEquiv.sort_value {s : Quality} {l : Level 0} {A' : Term 0 []} {k : Nat}
    (h : Term.LevelEquiv (.sort ⟨s, l⟩) A') (hl : l.closedValue = k) :
    ∃ l', A' = .sort ⟨s, l'⟩ ∧ l'.closedValue = k := by
  cases h with
  | sort _ h => exact ⟨_, rfl, (Level.equal_closed_iff.1 h) ▸ hl⟩

/-- A type whose levels change for equal ones keeps the quality of its sort. -/
theorem Term.IsTypeOfSort.levelEquiv {sig : Signature} {v v' : Term 0 []} {s : Quality} {n : Nat}
    (h : v.IsTypeOfSort sig s n) (he : Term.LevelEquiv v v') : ∃ n', v'.IsTypeOfSort sig s n' := by
  cases h with
  | univ s' _ hv =>
    subst hv
    cases he with
    | sort _ _ => exact ⟨_, .univ s' rfl rfl⟩
  | inst h hD hI hv =>
    subst hv
    cases he with
    | inst _ _ _ hls _ =>
      exact ⟨_, .inst h hD (hI.levelEquiv hls) rfl⟩
  | equality s' hv =>
    subst hv
    cases he with
    | equality _ _ _ _ _ => exact ⟨_, .equality s' rfl⟩

/-- The sort of an instance does not depend on its arguments. -/
theorem Term.IsTypeOfSort.inst_args {sig : Signature} {Δ : Scope} {D : Name} {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} {as as' : InstanceArgs 0 [] Δ} {q : Quality} {n : Nat}
    (h : (Term.inst D qs ls ps as).IsTypeOfSort sig q n) :
    (Term.inst D qs ls ps as').IsTypeOfSort sig q n := by
  cases h with
  | inst h hD hI hv =>
    cases hv
    exact .inst h hD hI rfl
  | univ _ _ hv | equality _ hv => cases hv

/-- A type whose levels change for equal ones computes to types of sorts of the same quality. -/
theorem Term.LevelEquiv.computes_isTypeOfSort {sig : Signature} {ι : Interpretation}
    (hd : sig.Distinct) {A A' : Term 0 []} {s : Quality} (he : Term.LevelEquiv A A')
    (h : ∀ v, Computesι sig ι A v → ∃ k, v.IsTypeOfSort sig s k) :
    ∀ v', Computesι sig ι A' v' → ∃ k, v'.IsTypeOfSort sig s k := fun _ hv' =>
  have ⟨v, hv, hvv⟩ := Computes.levelEquiv hd.interpret hv' he.symm
  have ⟨_, hk⟩ := h v hv
  hk.levelEquiv hvv.symm

theorem Level.closedValue_subst_equiv {k : Nat} {ls₁ ls₂ : Fin k → Level 0}
    (h : ∀ i, ls₁ i ≈ ls₂ i) (l : Level k) :
    (l.subst ls₁).closedValue = (l.subst ls₂).closedValue :=
  Level.equal_closed_iff.1 (Level.subst_equiv h l)

/-- `(eq_d)` relates the terms equal up to the values of their levels to two terms that it relates,
for an equality of the observations that does so. -/
theorem corecRel_levelEquiv {D : Name} {S S' : ObsRel}
    (h : ∀ o₁ o₂ o₁' o₂', S o₁ o₂ → (∀ d ps, Term.LevelEquiv (o₁ d ps) (o₁' d ps)) →
      (∀ d ps, Term.LevelEquiv (o₂ d ps) (o₂' d ps)) → S' o₁' o₂')
    {v w v' w' : Term 0 []} (hc : corecRel D S v w) (hv : Term.LevelEquiv v v')
    (hw : Term.LevelEquiv w w') : corecRel D S' v' w' := by
  obtain ⟨o₁, o₂, ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩, ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩,
    hoo⟩ := hc
  cases hv with
  | corec _ _ _ _ hl₁ has₁ _ _ _ =>
    cases hw with
    | corec _ _ _ _ hl₂ has₂ _ _ _ =>
      refine ⟨_, _, ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩, ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩,
        h _ _ _ _ hoo (fun d xs => ?_) (fun d xs => ?_)⟩
      · exact .obs _ _ _ d hl₁ (has₁.rename _) (Term.LevelEquiv.rename _
          (.corec _ _ _ _ hl₁ has₁ ‹_› ‹_› ‹_›)) (Terms.LevelEquiv.refl _)
      · exact .obs _ _ _ d hl₂ (has₂.rename _) (Term.LevelEquiv.rename _
          (.corec _ _ _ _ hl₂ has₂ ‹_› ‹_› ‹_›)) (Terms.LevelEquiv.refl _)

/-- `(eq_ν)` given by a datum relates terms equal up to the values of their levels to those that it
relates, in `(eq_ν)` given by a second datum, at an instance of both supports, when the equalities
of the destructors do so for families that do so. -/
theorem CodataType.blockRel_levelEquiv_of {j g k : Nat} {Δ : Scope}
    {Ts : List (CodataType j g k Δ)} {E₁ E₂ : IndexRel (Term 0 [])}
    (hE₁ : ∀ D, Sic.Math.IsPer (E₁ D)) (hE₂ : ∀ D, Sic.Math.IsPer (E₂ D))
    {G₁ G₂ : BlockFamily → CodataType j g k Δ → Term 0 [] → ObsRel}
    (hm₁ : Family.Mono E₁ (CodataType.blockStep Ts G₁))
    (hb₂ : Family.Bisim E₂ (CodataType.blockStep Ts G₂))
    (hG : ∀ X Y : BlockFamily, X.Respects E₁ → Y.Respects E₂ →
      (∀ D b v w v' w', X D b (v, w) → Term.LevelEquiv v v' → Term.LevelEquiv w w' →
        Y D b (v', w')) →
      ∀ T ∈ Ts, ∀ A, E₁ T.name A A → E₂ T.name A A → ∀ o₁ o₂ o₁' o₂', G₁ X T A o₁ o₂ →
        (∀ d ps, Term.LevelEquiv (o₁ d ps) (o₁' d ps)) →
        (∀ d ps, Term.LevelEquiv (o₂ d ps) (o₂' d ps)) → G₂ Y T A o₁' o₂')
    {D : Name} {A : Term 0 []} (h₁ : E₁ D A A) {v w v' w' : Term 0 []}
    (h : CodataType.blockRel Ts E₁ G₁ D A v w) (hv : Term.LevelEquiv v v')
    (hw : Term.LevelEquiv w w') : CodataType.blockRel Ts E₂ G₂ D A v' w' :=
  Family.gfp_rel (fun a a' => Term.LevelEquiv a.1 a'.1 ∧ Term.LevelEquiv a.2 a'.2) hE₁ hE₂ hm₁
    hb₂
    (fun X Y hX hY hXY _ A hA₁ hA₂ ⟨_, _⟩ ⟨_, _⟩ ⟨T, hT, hD, hc⟩ ⟨hv', hw'⟩ =>
      ⟨T, hT, hD, corecRel_levelEquiv (hG X Y hX hY
        (fun D b v w v' w' h hv hw => hXY D b (v, w) (v', w') h ⟨hv, hw⟩) T hT A (hD ▸ hA₁)
        (hD ▸ hA₂)) hc hv' hw'⟩)
    h₁ h ⟨hv, hw⟩

mutual

theorem UnivRel.rel_levelEquiv {sig : Signature} {ι : Interpretation} {n : Nat}
    (hd : sig.Distinct) (ih : ∀ m, m < n → (levelRel sig ι m).LevelInvariant) {v : Term 0 []}
    {R : TermRel} {t u t' u' : Term 0 []} :
    UnivRel sig ι n (fun m _ => levelRel sig ι m) v R → R t u → Term.LevelEquiv t t' →
      Term.LevelEquiv u u' → R t' u'
  | .univ (k := k) _ hk, ⟨⟨R', h₁, h₂⟩, hr⟩, ht, hu =>
    have hL := ih k (hk ▸ Nat.lt_succ_self k)
    ⟨⟨R', hL.univ h₁ ht, hL.univ h₂ hu⟩, fun P =>
      have ⟨Q, h₁, h₂⟩ := hr P
      ⟨Q, hL.run h₁ ht, hL.run h₂ hu⟩⟩
  | .prop (k := k) _ hk, ⟨b₁, b₂, h₁, h₂, hb⟩, ht, hu =>
    have hL := ih k (hk ▸ Nat.lt_succ_self k)
    ⟨b₁, b₂, hL.prop h₁ ht, hL.prop h₂ hu, hb⟩
  | .data (decl := decl) h hI _ _ _ E hE _ S hS _ _ hm, hR, ht, hu => by
    let X : BlockFamily := fun D A a => ∀ v' w', Term.LevelEquiv a.1 v' →
      Term.LevelEquiv a.2 w' → DataType.blockRel decl.dataTypes E S D A v' w'
    have hX : X.Respects E := fun D A A' hA a =>
      forall_congr' fun v' => forall_congr' fun w' => imp_congr_right fun _ =>
        imp_congr_right fun _ => Family.lfp_respects D A A' hA (v', w')
    refine Family.lfp_least hX ?_ hR _ _ ht hu
    intro D A hA ⟨v, w⟩ hF v' w' hv' hw'
    obtain ⟨T, hT, rfl, c, hcm, ts, us, hv, hw, hcS⟩ := hF
    obtain ⟨_, _, _, _, _, rfl⟩ := hv
    obtain ⟨_, _, _, _, _, rfl⟩ := hw
    obtain ⟨ls', hI', as', rfl⟩ := hE.inst hI hA
    cases hv' with
    | ctor _ _ _ _ _ _ hts =>
      cases hw' with
      | ctor _ _ _ _ _ _ hus =>
        exact Family.lfp_closed hm T.name _ hA _ ⟨T, hT, rfl, c, hcm, _, _,
          ⟨_, _, _, _, _, rfl⟩, ⟨_, _, _, _, _, rfl⟩,
          TelRel.rel_levelEquiv hd ih (hS X hX T hT c hcm ls' hI' as' hA) _ _ _
            (hS _ Family.lfp_respects T hT c hcm ls' hI' as' hA)
            (fun _ => Nest.map_rel₃
              (r := fun (x y _ : NestLeaf) => ∀ A t u t' u', x A t u → Term.LevelEquiv t t' →
                Term.LevelEquiv u u' → y A t' u')
              (fun D A _ _ _ _ h ht hu A' hA => by
                obtain ⟨v₁, w₁, hc₁, hc₂, hX⟩ := h A' hA
                obtain ⟨v₂, hc₁', hv₂⟩ := Computes.levelEquiv hd.interpret hc₁ ht
                obtain ⟨w₂, hc₂', hw₂⟩ := Computes.levelEquiv hd.interpret hc₂ hu
                exact ⟨v₂, w₂, hc₁', hc₂', hX _ _ hv₂ hw₂⟩) _)
            hcS hts hus⟩
  | .codata (decl := decl) h hI _ _ _ E hE _ S hS _ _ hm, hR, ht, hu => by
    let Y : BlockFamily := fun D A a => ∃ a₁ a₂,
      CodataType.blockRel decl.codataTypes E S D A a₁ a₂ ∧
      Term.LevelEquiv a₁ a.1 ∧ Term.LevelEquiv a₂ a.2
    have hY : Y.Respects E := fun D A A' hA a =>
      exists_congr fun a₁ => exists_congr fun a₂ =>
        and_congr_left' (Family.gfp_respects D A A' hA (a₁, a₂))
    refine Family.gfp_greatest hY ?_ ⟨_, _, hR, ht, hu⟩
    intro D A hA ⟨v, w⟩ ⟨a₁, a₂, hg, ha₁, ha₂⟩
    obtain ⟨T, hT, rfl, hc⟩ := Family.gfp_consistent hm D A hA (a₁, a₂) hg
    obtain ⟨ls', hI', as', rfl⟩ := hE.inst hI hA
    obtain ⟨o₁, o₂, ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩, ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩,
      hS'⟩ := hc
    cases ha₁ with
    | corec _ _ _ _ hl₁ has₁ _ _ _ =>
      cases ha₂ with
      | corec _ _ _ _ hl₂ has₂ _ _ _ =>
        refine ⟨T, hT, rfl, _, _, ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩,
          ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩,
          DesRel.rel_levelEquiv hd ih (hS _ Family.gfp_respects T hT ls' hI' as' hA) _ _ _
            (hS Y hY T hT ls' hI' as' hA)
            (fun _ => Nest.map_rel₃ (fun D A _ _ _ _ h ht hu A' hA => by
              obtain ⟨v₁, w₁, hc₁, hc₂, hX⟩ := h A' hA
              obtain ⟨v₂, hc₁', hv₂⟩ := Computes.levelEquiv hd.interpret hc₁ ht
              obtain ⟨w₂, hc₂', hw₂⟩ := Computes.levelEquiv hd.interpret hc₂ hu
              exact ⟨v₂, w₂, hc₁', hc₂', v₁, w₁, hX, hv₂, hw₂⟩) _)
            hS' (fun d xs => ?_) (fun d xs => ?_)⟩
        · exact .obs _ _ _ d hl₁ (has₁.rename _) (Term.LevelEquiv.rename _ (.corec _ _ _ _ hl₁ has₁
            ‹_› ‹_› ‹_›)) (Terms.LevelEquiv.refl _)
        · exact .obs _ _ _ d hl₂ (has₂.rename _) (Term.LevelEquiv.rename _ (.corec _ _ _ _ hl₂ has₂
            ‹_› ‹_› ‹_›)) (Terms.LevelEquiv.refl _)

theorem TelRel.rel_levelEquiv {sig : Signature} {ι : Interpretation} {n : Nat}
    (hd : sig.Distinct) (ih : ∀ m, m < n → (levelRel sig ι m).LevelInvariant) {s₁ : Quality}
    {rs₁ : Nat → Nest NestLeaf} {ps : List Parameter} {Θ : Telescope 0 [] ps} {S₁ : FieldsRel}
    {ts us ts' us' : Terms 0 []} :
    TelRel sig ι n (fun m _ => levelRel sig ι m) s₁ rs₁ Θ S₁ →
      ∀ (s₂ : Quality) (rs₂ : Nat → Nest NestLeaf) (S₂ : FieldsRel),
        TelRel sig ι n (fun m _ => levelRel sig ι m) s₂ rs₂ Θ S₂ →
        (∀ i, Nest.Rel (fun x y => ∀ A t u t' u', x A t u → Term.LevelEquiv t t' →
          Term.LevelEquiv u u' → y A t' u') (rs₁ i) (rs₂ i)) →
        S₁ ts us → Terms.LevelEquiv ts ts' → Terms.LevelEquiv us us' → S₂ ts' us'
  | .nil, _, _, _, h', _, h, .nil, .nil => by cases h'; exact h
  | .cons hA hF _ hG _ hrs, _, _, _, h', hR, h, .cons ht hts, .cons hu hus => by
    have hp := levelRel_isPer_lt (ι := ι) hd n
    refine TelRel.cons_inv h' ((hR 0).eq_plain.1.2 hrs) fun _ _ hA' hF' _ hG' hresp' => ?_
    cases Computesι.det hd hA hA'
    obtain ⟨h₁, h₂⟩ := h
    have hFF := FieldRel.unique hd hp hF _ _ hF'
    have hFp := FieldRel.isPer hd hp hF
    have htt := hFp.left h₁
    have htt' := FieldRel.rel_levelEquiv hd ih hF htt (Term.LevelEquiv.refl _) ht
    exact ⟨(hFF _ _).1 (FieldRel.rel_levelEquiv hd ih hF h₁ ht hu),
      (hresp' _ _ ((hFF _ _).1 htt') _ _).1
        (TelRel.rel_levelEquiv hd ih (hG _ htt) _ _ _ (hG' _ ((hFF _ _).1 htt))
          (fun i => hR (i + 1)) h₂ hts hus)⟩
  | .nested hrs hF _ hG, _, _, _, h', hR, h, .cons ht hts, .cons hu hus => by
    refine TelRel.nested_inv h' (mt (hR 0).eq_plain.1.1 hrs) fun _ hF' _ hG' => ?_
    obtain ⟨h₁, h₂⟩ := h
    exact ⟨NestRel.rel_levelEquiv hd ih hF _ _ _ hF' (hR 0) h₁ ht hu,
      TelRel.rel_levelEquiv hd ih (hG (.sort ⟨.type, .zero⟩)) _ _ _
        (hG' (.sort ⟨.type, .zero⟩)) (fun i => hR (i + 1)) h₂ hts hus⟩
termination_by structural h _ _ _ _ _ _ _ _ => h

theorem NestRel.rel_levelEquiv {sig : Signature} {ι : Interpretation} {n : Nat}
    (hd : sig.Distinct) (ih : ∀ m, m < n → (levelRel sig ι m).LevelInvariant) {s₁ : Quality}
    {τ₁ : Nest NestLeaf} {A : Term 0 []} {F₁ : TermRel} {t u t' u' : Term 0 []} :
    NestRel sig ι n (fun m _ => levelRel sig ι m) s₁ τ₁ A F₁ →
      ∀ (s₂ : Quality) (τ₂ : Nest NestLeaf) (F₂ : TermRel),
        NestRel sig ι n (fun m _ => levelRel sig ι m) s₂ τ₂ A F₂ →
        Nest.Rel (fun x y => ∀ A t u t' u', x A t u → Term.LevelEquiv t t' →
          Term.LevelEquiv u u' → y A t' u') τ₁ τ₂ →
        F₁ t u → Term.LevelEquiv t t' → Term.LevelEquiv u u' → F₂ t' u'
  | .plain hA hF, _, _, _, h', hR, h, ht, hu => by
    cases hR
    cases h' with
    | plain hA' hF' =>
      cases Computesι.det hd hA hA'
      exact (FieldRel.unique hd (levelRel_isPer_lt hd _) hF _ _ hF' _ _).1
        (FieldRel.rel_levelEquiv hd ih hF h ht hu)
  | .direct (Y := Y) _, _, _, _, h', hR, h, ht, hu => by
    cases hR with
    | direct hr =>
      cases h' with
      | direct _ => exact hr _ _ _ _ _ h ht hu
  | .codata hD hI hA _ _ hκ _ E hE hA₀ S hS _ _ hm, _, _, _, h', hR, h, ht, hu => by
    cases hR with
    | inst hνs =>
      subst hA
      refine NestRel.codata_inv hd hD hI hκ h' fun _ _ _ E' hE' hA₀' S' hS' _ hb' _ => ?_
      obtain ⟨v₁, w₁, hc₁, hc₂, hr⟩ := h
      obtain ⟨v₂, hc₁', hv₂⟩ := Computes.levelEquiv hd.interpret hc₁ ht
      obtain ⟨w₂, hc₂', hw₂⟩ := Computes.levelEquiv hd.interpret hc₂ hu
      exact ⟨v₂, w₂, hc₁', hc₂', CodataType.blockRel_levelEquiv_of hE.isPer hE'.isPer hm
        (CodataType.BlockBisim.step hb')
        (fun X Y hX hY hXY T hT A hA₁ hA₂ o₁ o₂ o₁' o₂' hs ho₁ ho₂ => by
          obtain ⟨ls', hI', as', rfl⟩ := hE.inst hI hA₁
          exact NestDesRel.rel_levelEquiv hd ih (hS X hX T hT ls' hI' as' hA₁) _ _ _ _
            (hS' Y hY T hT ls' hI' as' hA₂)
            (Nest.marks_rel₃ _ fun D _ _ _ _ _ hx ht hu A' hA' => by
              obtain ⟨v₁, w₁, hc₁, hc₂, hX⟩ := hx A' hA'
              obtain ⟨v₂, hc₁', hv₂⟩ := Computes.levelEquiv hd.interpret hc₁ ht
              obtain ⟨w₂, hc₂', hw₂⟩ := Computes.levelEquiv hd.interpret hc₂ hu
              exact ⟨v₂, w₂, hc₁', hc₂', hXY D A' v₁ w₁ v₂ w₂ hX hv₂ hw₂⟩)
            (Nesting.ofArgs_rel₃ hνs) hs ho₁ ho₂) hA₀ hr hv₂ hw₂⟩
  | .codataProp hD hI hA _ hκ _ E hE hA₀ S hS _ _ hm, _, _, _, h', hR, h, _, _ => by
    cases hR with
    | inst hνs =>
      subst hA
      refine NestRel.codataProp_inv hd hD hI hκ h' fun _ _ E' hE' hA₀' S' hS' _ hb' _ => ?_
      exact CodataType.blockTruth_mono_of hE.isPer hE'.isPer hm hb'
        (fun X Y hX hY hXY T hT A hA₁ hA₂ o hs => by
          obtain ⟨ls', hI', as', rfl⟩ := hE.inst hI hA₁
          exact NestDesRel.rel_levelEquiv hd ih (hS X hX T hT ls' hI' as' hA₁) _ _ _ _
            (hS' Y hY T hT ls' hI' as' hA₂)
            (Nest.marks_rel₃ _ fun D _ _ _ _ _ hx _ _ A' hA' => hXY D A' () (hx A' hA'))
            (Nesting.ofArgs_rel₃ hνs) hs (fun _ _ => Term.LevelEquiv.refl _)
            (fun _ _ => Term.LevelEquiv.refl _)) hA₀ h
  | .data hD hI hA _ _ hκ _ E hE _ S hS _ hb _, _, _, _, h', hR, h, ht, hu => by
    cases hR with
    | inst hνs =>
      subst hA
      refine NestRel.data_inv hd hD hI hκ h' fun _ _ _ E' hE' hA₀' S' hS' _ _ hm' => ?_
      obtain ⟨v₁, w₁, hc₁, hc₂, hr⟩ := h
      obtain ⟨v₂, hc₁', hv₂⟩ := Computes.levelEquiv hd.interpret hc₁ ht
      obtain ⟨w₂, hc₂', hw₂⟩ := Computes.levelEquiv hd.interpret hc₂ hu
      exact ⟨v₂, w₂, hc₁', hc₂', DataType.blockRel_levelEquiv_of hE.isPer hE'.isPer hb hm'
        (fun X Y hX hY hXY T hT c hc A hA₁ hA₂ ts us ts' us' hs hts hus => by
          obtain ⟨ls', hI', as', rfl⟩ := hE.inst hI hA₁
          exact TelRel.rel_levelEquiv hd ih (hS X hX T hT c hc ls' hI' as' hA₁) _ _ _
            (hS' Y hY T hT c hc ls' hI' as' hA₂)
            (Telescope.nestInAt_rel₃ (Nest.marks_rel₃ _ fun D _ _ _ _ _ hx ht hu A' hA' => by
              obtain ⟨v₁, w₁, hc₁, hc₂, hX⟩ := hx A' hA'
              obtain ⟨v₂, hc₁', hv₂⟩ := Computes.levelEquiv hd.interpret hc₁ ht
              obtain ⟨w₂, hc₂', hw₂⟩ := Computes.levelEquiv hd.interpret hc₂ hu
              exact ⟨v₂, w₂, hc₁', hc₂', hXY D A' v₁ w₁ v₂ w₂ hX hv₂ hw₂⟩)
              (Nesting.ofArgs_rel₃ hνs) _) hs hts hus) hA₀' hr hv₂ hw₂⟩
  | .dataProp hD hI hA _ hκ _ E hE _ S hS _ hb _, _, _, _, h', hR, h, _, _ => by
    cases hR with
    | inst hνs =>
      subst hA
      refine NestRel.dataProp_inv hd hD hI hκ h' fun _ _ E' hE' hA₀' S' hS' _ _ hm' => ?_
      exact DataType.blockTruth_mono_of hE.isPer hE'.isPer hb hm'
        (fun X Y hX hY hXY T hT c hc A hA₁ hA₂ ts hs => by
          obtain ⟨ls', hI', as', rfl⟩ := hE.inst hI hA₁
          exact TelRel.rel_levelEquiv hd ih (hS X hX T hT c hc ls' hI' as' hA₁) _ _ _
            (hS' Y hY T hT c hc ls' hI' as' hA₂)
            (Telescope.nestInAt_rel₃ (Nest.marks_rel₃ _ fun D _ _ _ _ _ hx _ _ A' hA' =>
              hXY D A' () (hx A' hA')) (Nesting.ofArgs_rel₃ hνs) _)
            hs (Terms.LevelEquiv.refl _) (Terms.LevelEquiv.refl _)) hA₀' h
termination_by structural h _ _ _ _ _ _ _ _ => h

theorem NestDesRel.rel_levelEquiv {sig : Signature} {ι : Interpretation} {n : Nat}
    (hd : sig.Distinct) (ih : ∀ m, m < n → (levelRel sig ι m).LevelInvariant) {s₁ : Quality}
    {Γ : Scope} {m₁ : Name → Option NestLeaf} {ν₁ : Nesting NestLeaf Γ} {ns : List Name}
    {ds : Destructors 0 Γ ns}
    {θ : Subst 0 [] Γ} {S₁ : ObsRel} {o₁ o₂ o₁' o₂' : Observations} :
    NestDesRel sig ι n (fun m _ => levelRel sig ι m) s₁ m₁ @ν₁ ds @θ S₁ →
      ∀ (s₂ : Quality) (m₂ : Name → Option NestLeaf) (ν₂ : Nesting NestLeaf Γ)
        (S₂ : ObsRel),
        NestDesRel sig ι n (fun m _ => levelRel sig ι m) s₂ m₂ @ν₂ ds @θ S₂ →
        Nest.MarksRel₃ (fun x y _ => ∀ A t u t' u', x A t u → Term.LevelEquiv t t' →
          Term.LevelEquiv u u' → y A t' u') m₁ m₂ m₂ →
        Nesting.Rel (fun x y => ∀ A t u t' u', x A t u → Term.LevelEquiv t t' →
          Term.LevelEquiv u u' → y A t' u') @ν₁ @ν₂ →
        S₁ o₁ o₂ → (∀ d ps, Term.LevelEquiv (o₁ d ps) (o₁' d ps)) →
        (∀ d ps, Term.LevelEquiv (o₂ d ps) (o₂' d ps)) → S₂ o₁' o₂'
  | .nil, _, _, _, _, h', _, _, _, _, _ => by cases h'; trivial
  | .cons (d := d) (ps := ps) (B := B) (SΘ := SΘ) hν hΘ F hF _ hBresp _ hG _ _, _, _, _, _, h',
      hm, hR, ⟨h₁, h₂⟩, e₁, e₂ => by
    have hp := levelRel_isPer_lt (ι := ι) hd n
    have hSp := TelRel.isPer hd hp (fun _ => .plain) hΘ
    have hEp := AbstractionRel.isPer hSp
      (fun ts hts => NestRel.isPer hd hp .plain (hF ts hts)) hBresp
    have hE : ∀ f₁ f₂ f₁' f₂', AbstractionRel (ps := ps) SΘ F f₁ f₂ → Term.LevelEquiv f₁ f₁' →
        Term.LevelEquiv f₂ f₂' → AbstractionRel (ps := ps) SΘ F f₁' f₂' :=
      fun _ _ _ _ h ef₁ ef₂ ts us hts =>
        have htt := hSp.left hts
        NestRel.rel_levelEquiv hd ih (hF ts htt) _ _ _ (hF ts htt) .plain (h ts us hts)
          (ef₁.subst (Subst.LevelEquiv.refl _)) (ef₂.subst (Subst.LevelEquiv.refl _))
    have hff := hEp.left h₁
    have hff' := hE _ _ _ _ hff (Term.LevelEquiv.refl _) (e₁ d ps)
    have hB := Term.nest_marks_rel₃ hm (Nesting.liftN_rel₃ ps.length hR) B
    refine NestDesRel.cons_inv h' (hB.eq_plain.1.2 hν) fun _ hΘ' F' hF' _ _ _ hG' hresp' _ => ?_
    have hEE := AbstractionRel.unique_of_nestRel hd hp hΘ hF hΘ' hF'
    exact ⟨(hEE _ _).1 (hE _ _ _ _ h₁ (e₁ d ps) (e₂ d ps)),
      (hresp' _ _ ((hEE _ _).1 hff') _ _).1
        (NestDesRel.rel_levelEquiv hd ih (hG _ hff) _ _ _ _ (hG' _ ((hEE _ _).1 hff))
          hm (Nesting.lift_rel₃ hR) h₂ e₁ e₂)⟩
  | .nested (d := d) (ps := ps) (B := B) (SΘ := SΘ) hν hΘ F hF _ _ _ hG _, _, _, _, _, h',
      hm, hR, ⟨h₁, h₂⟩, e₁, e₂ => by
    have hp := levelRel_isPer_lt (ι := ι) hd n
    have hSp := TelRel.isPer hd hp (fun _ => .plain) hΘ
    have hB := Term.nest_marks_rel₃ hm (Nesting.liftN_rel₃ ps.length hR) B
    refine NestDesRel.nested_inv h' (mt hB.eq_plain.1.1 hν) fun _ hΘ' F' hF' _ _ _ hG' _ => ?_
    have hSS := TelRel.unique hd hp hΘ _ _ hΘ'
    exact ⟨fun ts us hts =>
        have hts' := (hSS _ _).2 hts
        have htt := hSp.left hts'
        NestRel.rel_levelEquiv hd ih (hF ts htt) _ _ _ (hF' ts ((hSS _ _).1 htt)) hB
          (h₁ ts us hts') ((e₁ d ps).subst (Subst.LevelEquiv.refl _))
          ((e₂ d ps).subst (Subst.LevelEquiv.refl _)),
      NestDesRel.rel_levelEquiv hd ih (hG (.sort ⟨.type, .zero⟩)) _ _ _ _
        (hG' (.sort ⟨.type, .zero⟩)) hm (Nesting.lift_rel₃ hR) h₂ e₁ e₂⟩
termination_by structural h _ _ _ _ _ _ _ _ => h

theorem DesRel.rel_levelEquiv {sig : Signature} {ι : Interpretation} {n : Nat}
    (hd : sig.Distinct) (ih : ∀ m, m < n → (levelRel sig ι m).LevelInvariant) {s₁ : Quality}
    {rs₁ : Nat → Nest NestLeaf} {Γ : Scope} {ns : List Name} {ds : Destructors 0 Γ ns}
    {θ : Subst 0 [] Γ} {S₁ : ObsRel} {o₁ o₂ o₁' o₂' : Observations} :
    DesRel sig ι n (fun m _ => levelRel sig ι m) s₁ rs₁ ds @θ S₁ →
      ∀ (s₂ : Quality) (rs₂ : Nat → Nest NestLeaf) (S₂ : ObsRel),
        DesRel sig ι n (fun m _ => levelRel sig ι m) s₂ rs₂ ds @θ S₂ →
        (∀ i, Nest.Rel (fun R₁ R₂ => ∀ A t u t' u', R₁ A t u → Term.LevelEquiv t t' →
          Term.LevelEquiv u u' → R₂ A t' u') (rs₁ i) (rs₂ i)) →
        S₁ o₁ o₂ → (∀ d ps, Term.LevelEquiv (o₁ d ps) (o₁' d ps)) →
        (∀ d ps, Term.LevelEquiv (o₂ d ps) (o₂' d ps)) → S₂ o₁' o₂'
  | .nil, _, _, _, h', _, _, _, _ => by cases h'; trivial
  | .cons (d := d) (ps := ps) (SΘ := SΘ) hΘ F hB hF _ hBresp _ hG _ hrs _, _, _, _, h', hR,
      ⟨h₁, h₂⟩, e₁, e₂ => by
    have hp := levelRel_isPer_lt (ι := ι) hd n
    have hSp := TelRel.isPer hd hp (fun _ => .plain) hΘ
    have hEp := AbstractionRel.isPer hSp
      (fun ts hts => have ⟨_, hv⟩ := hB ts hts; FieldRel.isPer hd hp (hF ts hts _ hv)) hBresp
    have hE : ∀ f₁ f₂ f₁' f₂', AbstractionRel (ps := ps) SΘ F f₁ f₂ → Term.LevelEquiv f₁ f₁' →
        Term.LevelEquiv f₂ f₂' → AbstractionRel (ps := ps) SΘ F f₁' f₂' :=
      fun _ _ _ _ h ef₁ ef₂ ts us hts =>
        have ⟨_, hv⟩ := hB ts (hSp.left hts)
        FieldRel.rel_levelEquiv hd ih (hF ts (hSp.left hts) _ hv) (h ts us hts)
          (ef₁.subst (Subst.LevelEquiv.refl _)) (ef₂.subst (Subst.LevelEquiv.refl _))
    have hff := hEp.left h₁
    have hff' := hE _ _ _ _ hff (Term.LevelEquiv.refl _) (e₁ d ps)
    refine DesRel.cons_inv h' ((hR 0).eq_plain.1.2 hrs) fun _ hΘ' F' _ hF' _ _ _ hG' hresp' _ => ?_
    have hEE := AbstractionRel.unique_of_fieldRel hd hp hΘ hB hF hΘ' hF'
    exact ⟨(hEE _ _).1 (hE _ _ _ _ h₁ (e₁ d ps) (e₂ d ps)),
      (hresp' _ _ ((hEE _ _).1 hff') _ _).1
        (DesRel.rel_levelEquiv hd ih (hG _ hff) _ _ _ (hG' _ ((hEE _ _).1 hff))
          (fun i => hR (i + 1)) h₂ e₁ e₂)⟩
  | .recursive (d := d) (ps := ps) hrs hΘ _ hF _ _ hG, _, _, _, h', hR, ⟨h₁, h₂⟩, e₁, e₂ => by
    refine DesRel.recursive_inv h' ((hR 0).eq_direct.1.2 ⟨_, hrs⟩)
      fun _ hrs' _ hΘ' _ hF' _ _ hG' => ?_
    have h0 := hR 0
    rw [hrs, hrs'] at h0
    cases h0 with
    | direct hr =>
      have hp := levelRel_isPer_lt (ι := ι) hd n
      have hSp := TelRel.isPer hd hp (fun _ => .plain) hΘ
      have hSS := TelRel.unique hd hp hΘ _ _ hΘ'
      exact ⟨fun ts us hts =>
          have hts' := (hSS _ _).2 hts
          have htt := hSp.left hts'
          (hF' ts ((hSS _ _).1 htt) _ _).2 (hr _ _ _ _ _ ((hF ts htt _ _).1 (h₁ ts us hts'))
            ((e₁ d ps).subst (Subst.LevelEquiv.refl _))
            ((e₂ d ps).subst (Subst.LevelEquiv.refl _))),
        DesRel.rel_levelEquiv hd ih (hG (.sort ⟨.type, .zero⟩)) _ _ _
          (hG' (.sort ⟨.type, .zero⟩)) (fun i => hR (i + 1)) h₂ e₁ e₂⟩
  | .nested (d := d) (ps := ps) hrs hΘ _ hF _ _ hG, _, _, _, h', hR, ⟨h₁, h₂⟩, e₁, e₂ => by
    refine DesRel.nested_inv h' ((hR 0).eq_inst.1.2 ⟨_, hrs⟩) fun _ hrs' _ hΘ' _ hF' _ _ hG' => ?_
    have hp := levelRel_isPer_lt (ι := ι) hd n
    have hSp := TelRel.isPer hd hp (fun _ => .plain) hΘ
    have hSS := TelRel.unique hd hp hΘ _ _ hΘ'
    exact ⟨fun ts us hts =>
        have hts' := (hSS _ _).2 hts
        have htt := hSp.left hts'
        NestRel.rel_levelEquiv hd ih (hF ts htt) _ _ _ (hF' ts ((hSS _ _).1 htt)) (hR 0)
          (h₁ ts us hts') ((e₁ d ps).subst (Subst.LevelEquiv.refl _))
          ((e₂ d ps).subst (Subst.LevelEquiv.refl _)),
      DesRel.rel_levelEquiv hd ih (hG (.sort ⟨.type, .zero⟩)) _ _ _
        (hG' (.sort ⟨.type, .zero⟩)) (fun i => hR (i + 1)) h₂ e₁ e₂⟩

theorem FieldRel.rel_levelEquiv {sig : Signature} {ι : Interpretation} {n : Nat}
    (hd : sig.Distinct) (ih : ∀ m, m < n → (levelRel sig ι m).LevelInvariant) {s : Quality}
    {v : Term 0 []} {F : TermRel} {t u t' u' : Term 0 []} :
    FieldRel sig ι n (fun m _ => levelRel sig ι m) s v F → F t u → Term.LevelEquiv t t' →
      Term.LevelEquiv u u' → F t' u'
  | .univ _ h, ⟨_, _, hct, hcu, hvw⟩, ht, hu =>
    have ⟨_, hct', hv⟩ := Computes.levelEquiv hd.interpret hct ht
    have ⟨_, hcu', hw⟩ := Computes.levelEquiv hd.interpret hcu hu
    ⟨_, _, hct', hcu', UnivRel.rel_levelEquiv hd ih h hvw hv hw⟩
  | .univBelow _ m hm h, ⟨_, _, hct, hcu, hvw⟩, ht, hu =>
    have ⟨_, hct', hv⟩ := Computes.levelEquiv hd.interpret hct ht
    have ⟨_, hcu', hw⟩ := Computes.levelEquiv hd.interpret hcu hu
    ⟨_, _, hct', hcu', (ih m hm).rel h hvw hv hw⟩
  | .prop _, h, _, _ => h
  | .propBelow _ _ _, h, _, _ => h

end

theorem UnivRel.levelEquiv {sig : Signature} {ι : Interpretation} {n : Nat}
    {v v' : Term 0 []} {R : TermRel} :
    UnivRel sig ι n (fun m _ => levelRel sig ι m) v R → Term.LevelEquiv v v' →
      UnivRel sig ι n (fun m _ => levelRel sig ι m) v' R
  | .univ hl hk, h => by
    obtain ⟨_, rfl, hl'⟩ := h.sort_value hl
    exact .univ hl' hk
  | .prop hl hk, h => by
    obtain ⟨_, rfl, hl'⟩ := h.sort_value hl
    exact .prop hl' hk
  | .data hD hI hv hs hn E hE hv₀ S hS hr hb hm, h => by
    subst hv
    have hvv := hE.levelEquiv _ _ _ _ hv₀ h
    cases h with
    | inst _ _ _ hls has =>
      have hI' := hI.levelEquiv hls
      have hls' := hls.getFin hI.levels hI'.levels
      rw [DataType.blockRel_eq hvv]
      exact .data hD hI' rfl hs
        ((Level.closedValue_subst_equiv hls' _).symm.trans hn) E
        (hE.ofListEquiv hls) ((hE.isPer _).right hvv) S hS hr hb hm
  | .codata hD hI hv hs hn E hE hv₀ S hS hr hb hm, h => by
    subst hv
    have hvv := hE.levelEquiv _ _ _ _ hv₀ h
    cases h with
    | inst _ _ _ hls has =>
      have hI' := hI.levelEquiv hls
      have hls' := hls.getFin hI.levels hI'.levels
      rw [CodataType.blockRel_eq hvv]
      exact .codata hD hI' rfl hs
        ((Level.closedValue_subst_equiv hls' _).symm.trans hn) E
        (hE.ofListEquiv hls) ((hE.isPer _).right hvv) S hS hr hb hm

mutual

theorem PropRel.levelEquiv {sig : Signature} {ι : Interpretation} {n : Nat}
    (hd : sig.Distinct) (ih : ∀ m, m < n → (levelRel sig ι m).LevelInvariant)
    {v v' : Term 0 []} {b : Prop} :
    PropRel sig ι n (fun m _ => levelRel sig ι m) v b → Term.LevelEquiv v v' →
      PropRel sig ι n (fun m _ => levelRel sig ι m) v' b
  | .data hD hI hv hs hn E hE hv₀ S hS hr hb hm, h => by
    subst hv
    have hvv := hE.levelEquiv _ _ _ _ hv₀ h
    cases h with
    | inst _ _ _ hls has =>
      have hI' := hI.levelEquiv hls
      have hls' := hls.getFin hI.levels hI'.levels
      rw [DataType.blockTruth_eq hvv]
      exact .data hD hI' rfl hs
        ((Level.closedValue_subst_equiv hls' _).symm.trans hn) E
        (hE.ofListEquiv hls) ((hE.isPer _).right hvv) S hS hr hb hm
  | .codata hD hI hv hs hn E hE hv₀ S hS hr hb hm, h => by
    subst hv
    have hvv := hE.levelEquiv _ _ _ _ hv₀ h
    cases h with
    | inst _ _ _ hls has =>
      have hI' := hI.levelEquiv hls
      have hls' := hls.getFin hI.levels hI'.levels
      rw [CodataType.blockTruth_eq hvv]
      exact .codata hD hI' rfl hs
        ((Level.closedValue_subst_equiv hls' _).symm.trans hn) E
        (hE.ofListEquiv hls) ((hE.isPer _).right hvv) S hS hr hb hm
  -- The truth `R.computed sig ι t u` of the case is a pattern of its index only once `R` is named:
  -- the application of an unnamed relation is not one.
  | .equalityUniv (R := R) hl hA hR, h => by
    cases h with
    | equality _ hl' hA' ht hu =>
      obtain ⟨_, hA'', hw⟩ := Computes.levelEquiv hd.interpret hA hA'
      have same_truth := propext ⟨fun h => FieldRel.rel_levelEquiv hd ih (.univ rfl hR) h ht hu,
        fun h => FieldRel.rel_levelEquiv hd ih (.univ rfl hR) h ht.symm hu.symm⟩
      exact same_truth ▸ .equalityUniv ((Level.equal_closed_iff.1 hl') ▸ hl) hA''
        (UnivRel.levelEquiv hR hw)
  | .equalityProp hl hA hP, h => by
    cases h with
    | equality _ hl' hA' _ _ =>
      obtain ⟨_, hA'', hw⟩ := Computes.levelEquiv hd.interpret hA hA'
      exact .equalityProp ((Level.equal_closed_iff.1 hl') ▸ hl) hA''
        (PropRel.levelEquiv hd ih hP hw)

theorem TelRel.levelEquiv {sig : Signature} {ι : Interpretation} {n : Nat}
    (hd : sig.Distinct) (ih : ∀ m, m < n → (levelRel sig ι m).LevelInvariant) {s : Quality}
    {rs rs' : Nat → Nest NestLeaf} {ps : List Parameter} {Θ Θ' : Telescope 0 [] ps}
    {S : FieldsRel} :
    TelRel sig ι n (fun m _ => levelRel sig ι m) s rs Θ S → Telescope.LevelEquiv Θ Θ' →
      (∀ i, Nest.Rel (fun x y => ∀ B B', Term.LevelEquiv B B' → x B = y B') (rs i) (rs' i)) →
      TelRel sig ι n (fun m _ => levelRel sig ι m) s rs' Θ' S
  | .nil, .nil, _ => .nil
  | .cons hA hF G hG hresp hrs, .cons _ _ h hΘ, hR =>
    have ⟨_, hA', hv⟩ := Computes.levelEquiv hd.interpret hA h
    .cons hA' (FieldRel.levelEquiv hd ih hF hv) G
      (fun a ha => TelRel.levelEquiv hd ih (hG a ha)
        (hΘ.subst₀ (Subst₀.LevelEquiv.single (Term.LevelEquiv.refl a)))
        (fun i => hR (i + 1)))
      hresp ((hR 0).eq_plain.1.2 hrs)
  | .nested hrs hF G hG, .cons _ _ hA hΘ, hR =>
    .nested (fun h => hrs ((hR 0).eq_plain.1.1 h)) (NestRel.levelEquiv hd ih hF hA (hR 0)) G
      fun a => TelRel.levelEquiv hd ih (hG a)
        (hΘ.subst₀ (Subst₀.LevelEquiv.single (Term.LevelEquiv.refl a)))
        (fun i => hR (i + 1))

theorem NestRel.levelEquiv {sig : Signature} {ι : Interpretation} {n : Nat}
    (hd : sig.Distinct) (ih : ∀ m, m < n → (levelRel sig ι m).LevelInvariant)
    {s : Quality} {τ τ' : Nest NestLeaf}
    {A A' : Term 0 []} {F : TermRel} :
    NestRel sig ι n (fun m _ => levelRel sig ι m) s τ A F → Term.LevelEquiv A A' →
      Nest.Rel (fun x y => ∀ B B', Term.LevelEquiv B B' → x B = y B') τ τ' →
      NestRel sig ι n (fun m _ => levelRel sig ι m) s τ' A' F
  | .plain hA hF, h, hτ => by
    cases hτ
    obtain ⟨_, hA', hv⟩ := Computes.levelEquiv hd.interpret hA h
    exact .plain hA' (FieldRel.levelEquiv hd ih hF hv)
  | .direct (Y := Y) hs, h, hτ => by
    cases hτ with
    | direct hr =>
      rw [hr _ _ h]
      exact .direct (hs.elim fun _ h' => h'.levelEquiv h)
  | .codata hD hI hA hadm hs hκ hn E hE hA₀ S hS hr hb hm, h, hτ => by
    subst hA
    have hAA := hE.levelEquiv _ _ _ _ hA₀ h
    cases hτ with
    | inst hνs =>
      cases h with
      | inst _ _ _ hls has =>
        have hI' := hI.levelEquiv hls
        have hls' := hls.getFin hI.levels hI'.levels
        rw [CodataType.blockRel_eq hAA]
        exact .codata hD hI' rfl hadm hs hκ
          ((Level.closedValue_subst_equiv hls' _) ▸ hn) E
          (hE.ofListEquiv hls) ((hE.isPer _).right hAA) S
          (fun X hX T hT ls' hI'' as' hA' => NestDesRel.levelEquiv hd ih
            (hS X hX T hT ls' hI'' as' hA') (Destructors.LevelEquiv.refl _)
            (Subst.LevelEquiv.refl _)
            (Nest.marks_rel₃ _ fun D _ _ hB => X.leaf_levelEquiv D hB) (Nesting.ofArgs_rel₃ hνs))
          hr hb hm
  | .codataProp hD hI hA hadm hκ hn E hE hA₀ S hS hr hb hm, h, hτ => by
    subst hA
    have hAA := hE.levelEquiv _ _ _ _ hA₀ h
    cases hτ with
    | inst hνs =>
      cases h with
      | inst _ _ _ hls has =>
        have hI' := hI.levelEquiv hls
        have hls' := hls.getFin hI.levels hI'.levels
        rw [CodataType.blockTruth_eq hAA]
        exact .codataProp hD hI' rfl hadm hκ
          ((Level.closedValue_subst_equiv hls' _) ▸ hn) E
          (hE.ofListEquiv hls) ((hE.isPer _).right hAA) S
          (fun X hX T hT ls' hI'' as' hA' => NestDesRel.levelEquiv hd ih
            (hS X hX T hT ls' hI'' as' hA') (Destructors.LevelEquiv.refl _)
            (Subst.LevelEquiv.refl _)
            (Nest.marks_rel₃ _ fun D _ _ hB => X.leaf_levelEquiv D hB) (Nesting.ofArgs_rel₃ hνs))
          hr hb hm
  | .data hD hI hA hadm hs hκ hn E hE hA₀ S hS hr hb hm, h, hτ => by
    subst hA
    have hAA := hE.levelEquiv _ _ _ _ hA₀ h
    cases hτ with
    | inst hνs =>
      cases h with
      | inst _ _ _ hls has =>
        have hI' := hI.levelEquiv hls
        have hls' := hls.getFin hI.levels hI'.levels
        rw [DataType.blockRel_eq hAA]
        exact .data hD hI' rfl hadm hs hκ
          ((Level.closedValue_subst_equiv hls' _) ▸ hn) E
          (hE.ofListEquiv hls) ((hE.isPer _).right hAA) S
          (fun X hX T hT c hc ls' hI'' as' hA' => TelRel.levelEquiv hd ih
            (hS X hX T hT c hc ls' hI'' as' hA') (Telescope.LevelEquiv.refl _)
            (Telescope.nestInAt_rel₃ (Nest.marks_rel₃ _ fun D _ _ hB =>
              X.leaf_levelEquiv D hB) (Nesting.ofArgs_rel₃ hνs) _))
          hr hb hm
  | .dataProp hD hI hA hadm hκ hn E hE hA₀ S hS hr hb hm, h, hτ => by
    subst hA
    have hAA := hE.levelEquiv _ _ _ _ hA₀ h
    cases hτ with
    | inst hνs =>
      cases h with
      | inst _ _ _ hls has =>
        have hI' := hI.levelEquiv hls
        have hls' := hls.getFin hI.levels hI'.levels
        rw [DataType.blockTruth_eq hAA]
        exact .dataProp hD hI' rfl hadm hκ
          ((Level.closedValue_subst_equiv hls' _) ▸ hn) E
          (hE.ofListEquiv hls) ((hE.isPer _).right hAA) S
          (fun X hX T hT c hc ls' hI'' as' hA' => TelRel.levelEquiv hd ih
            (hS X hX T hT c hc ls' hI'' as' hA') (Telescope.LevelEquiv.refl _)
            (Telescope.nestInAt_rel₃ (Nest.marks_rel₃ _ fun D _ _ hB =>
              X.leaf_levelEquiv D hB) (Nesting.ofArgs_rel₃ hνs) _))
          hr hb hm

theorem NestDesRel.levelEquiv {sig : Signature} {ι : Interpretation} {n : Nat}
    (hd : sig.Distinct) (ih : ∀ m, m < n → (levelRel sig ι m).LevelInvariant)
    {s : Quality} {Γ : Scope}
    {m m' : Name → Option NestLeaf} {ν ν' : Nesting NestLeaf Γ} {ns : List Name}
    {ds ds' : Destructors 0 Γ ns}
    {θ θ' : Subst 0 [] Γ} {S : ObsRel} :
    NestDesRel sig ι n (fun m _ => levelRel sig ι m) s m @ν ds @θ S →
      Destructors.LevelEquiv ds ds' → Subst.LevelEquiv θ θ' →
      Nest.MarksRel₃ (fun x y _ => ∀ B B', Term.LevelEquiv B B' → x B = y B') m m' m' →
      Nesting.Rel (fun x y => ∀ B B', Term.LevelEquiv B B' → x B = y B') @ν @ν' →
      NestDesRel sig ι n (fun m _ => levelRel sig ι m) s m' @ν' ds' @θ' S
  | .nil, .nil, _, _, _ => .nil
  | .cons (ps := ps) hν hΘ F hF hκ hBresp G hG hresp hκB,
      .cons (B₂ := B') (l₂ := l₂) _ _ _ _ _ hΘe hBe _ hds, hθ, hm, hνν =>
    have hB := Term.nest_marks_rel₃ hm (Nesting.liftN_rel₃ ps.length hνν) B'
    .cons (κ := ⟨_, l₂⟩) (hB.eq_plain.1.2 (Term.LevelEquiv.nest _ hBe ▸ hν))
      (TelRel.levelEquiv hd ih hΘ (hΘe.subst hθ) (fun _ => .plain)) F
      (fun ts hts => NestRel.levelEquiv hd ih (hF ts hts)
        (hBe.subst (Subst.LevelEquiv.append hθ (Subst.LevelEquiv.refl _))) .plain)
      hκ hBresp G
      (fun f hf => NestDesRel.levelEquiv hd ih (hG f hf) hds (hθ.snoc (Term.LevelEquiv.refl f))
        hm (Nesting.lift_rel₃ hνν))
      hresp fun ts hts => Term.LevelEquiv.computes_isTypeOfSort hd
        (hBe.subst (Subst.LevelEquiv.append hθ (Subst.LevelEquiv.refl _))) (hκB ts hts)
  | .nested (ps := ps) hν hΘ F hF hκ hBresp G hG hκB,
      .cons (B₂ := B') (l₂ := l₂) _ _ _ _ _ hΘe hBe _ hds, hθ, hm, hνν =>
    have hB := Term.nest_marks_rel₃ hm (Nesting.liftN_rel₃ ps.length hνν) B'
    .nested (κ := ⟨_, l₂⟩) (fun h => hν (Term.LevelEquiv.nest _ hBe ▸ hB.eq_plain.1.1 h))
      (TelRel.levelEquiv hd ih hΘ (hΘe.subst hθ) (fun _ => .plain)) F
      (fun ts hts => NestRel.levelEquiv hd ih (hF ts hts)
        (hBe.subst (Subst.LevelEquiv.append hθ (Subst.LevelEquiv.refl _)))
        (by rw [Term.LevelEquiv.nest _ hBe]; exact hB))
      hκ hBresp G
      (fun f => NestDesRel.levelEquiv hd ih (hG f) hds (hθ.snoc (Term.LevelEquiv.refl f))
        hm (Nesting.lift_rel₃ hνν))
      fun ts hts => (hκB ts hts).elim fun _ h =>
        h.levelEquiv (hBe.subst (Subst.LevelEquiv.append hθ (Subst.LevelEquiv.refl _)))

theorem DesRel.levelEquiv {sig : Signature} {ι : Interpretation} {n : Nat}
    (hd : sig.Distinct) (ih : ∀ m, m < n → (levelRel sig ι m).LevelInvariant)
    {s : Quality} {Γ : Scope}
    {rs rs' : Nat → Nest NestLeaf} {ns : List Name} {ds ds' : Destructors 0 Γ ns}
    {θ θ' : Subst 0 [] Γ} {S : ObsRel} :
    DesRel sig ι n (fun m _ => levelRel sig ι m) s rs ds @θ S → Destructors.LevelEquiv ds ds' →
      Subst.LevelEquiv θ θ' →
      (∀ i, Nest.Rel (fun x y => ∀ B B', Term.LevelEquiv B B' → x B = y B') (rs i) (rs' i)) →
      DesRel sig ι n (fun m _ => levelRel sig ι m) s rs' ds' @θ' S
  | .nil, .nil, _, _ => .nil
  | .recursive (Y := Y) hrs hΘ F hF hBresp G hG, .cons _ _ _ _ _ hΘe hBe _ hds, hθ, hR => by
    have h0 := hR 0
    rw [hrs] at h0
    obtain ⟨Y', hrs', hY⟩ : ∃ Y', rs' 0 = .direct Y' ∧
        ∀ B B', Term.LevelEquiv B B' → Y B = Y' B' := by
      generalize rs' 0 = o at h0
      cases h0
      exact ⟨_, rfl, ‹_›⟩
    exact .recursive hrs' (TelRel.levelEquiv hd ih hΘ (hΘe.subst hθ) (fun _ => .plain)) F
      (fun ts hts t u => by
        rw [← hY _ _ (hBe.subst (Subst.LevelEquiv.append hθ (Subst.LevelEquiv.refl _)))]
        exact hF ts hts t u)
      hBresp G
      fun f => DesRel.levelEquiv hd ih (hG f) hds (hθ.snoc (Term.LevelEquiv.refl f))
        fun i => hR (i + 1)
  | .nested hrs hΘ F hF hBresp G hG, .cons _ _ _ _ _ hΘe hBe _ hds, hθ, hR => by
    have h0 := hR 0
    rw [hrs] at h0
    obtain ⟨νs', hrs'⟩ : ∃ νs', rs' 0 = .inst νs' := by
      generalize rs' 0 = o at h0
      cases h0
      exact ⟨_, rfl⟩
    exact .nested hrs' (TelRel.levelEquiv hd ih hΘ (hΘe.subst hθ) (fun _ => .plain)) F
      (fun ts hts => NestRel.levelEquiv hd ih (hF ts hts)
        (hBe.subst (Subst.LevelEquiv.append hθ (Subst.LevelEquiv.refl _))) (hR 0))
      hBresp G
      fun f => DesRel.levelEquiv hd ih (hG f) hds (hθ.snoc (Term.LevelEquiv.refl f))
        fun i => hR (i + 1)
  | .cons hΘ F hB hF hκ hBresp G hG hresp hrs hκB, .cons (l₂ := l₂) _ _ _ _ _ hΘe hBe _ hds,
      hθ, hR =>
    .cons (κ := ⟨_, l₂⟩) (TelRel.levelEquiv hd ih hΘ (hΘe.subst hθ) (fun _ => .plain)) F
      (fun ts hts =>
        have ⟨_, hv⟩ := hB ts hts
        have ⟨v', hv', _⟩ :=
          Computes.levelEquiv hd.interpret hv
            (hBe.subst (Subst.LevelEquiv.append hθ (Subst.LevelEquiv.refl _)))
        ⟨v', hv'⟩)
      (fun ts hts _ hv' =>
        have ⟨v, hv, hvv⟩ := Computes.levelEquiv hd.interpret hv'
          (hBe.symm.subst (Subst.LevelEquiv.append (Subst.LevelEquiv.symm hθ)
            (Subst.LevelEquiv.refl _)))
        FieldRel.levelEquiv hd ih (hF ts hts v hv) hvv.symm)
      hκ hBresp G
      (fun f hf => DesRel.levelEquiv hd ih (hG f hf) hds (hθ.snoc (Term.LevelEquiv.refl f))
        fun i => hR (i + 1))
      hresp (by have h0 := hR 0; rw [hrs] at h0; generalize rs' 0 = o at h0; cases h0; rfl)
      fun ts hts => Term.LevelEquiv.computes_isTypeOfSort hd
        (hBe.subst (Subst.LevelEquiv.append hθ (Subst.LevelEquiv.refl _))) (hκB ts hts)

theorem FieldRel.levelEquiv {sig : Signature} {ι : Interpretation} {n : Nat}
    (hd : sig.Distinct) (ih : ∀ m, m < n → (levelRel sig ι m).LevelInvariant)
    {s : Quality} {v v' : Term 0 []}
    {F : TermRel} :
    FieldRel sig ι n (fun m _ => levelRel sig ι m) s v F → Term.LevelEquiv v v' →
      FieldRel sig ι n (fun m _ => levelRel sig ι m) s v' F
  | .univ hs h, hv => .univ hs (UnivRel.levelEquiv h hv)
  | .univBelow hs m hm h, hv => .univBelow hs m hm ((ih m hm).univ h hv)
  | .prop h, hv => .prop (PropRel.levelEquiv hd ih h hv)
  | .propBelow m hm h, hv => .propBelow m hm ((ih m hm).prop h hv)

end

theorem RunUnivRel.levelEquiv {sig : Signature} {ι : Interpretation} {P : Program} {n : Nat}
    {v v' : Term 0 []} {R : RunRel} :
    RunUnivRel sig ι P n (fun m _ => levelRel sig ι m) v R → Term.LevelEquiv v v' →
      RunUnivRel sig ι P n (fun m _ => levelRel sig ι m) v' R
  | .univ hl hk, h => by
    obtain ⟨_, rfl, hl'⟩ := h.sort_value hl
    exact .univ hl' hk
  | .prop hl hk, h => by
    obtain ⟨_, rfl, hl'⟩ := h.sort_value hl
    exact .prop hl' hk
  | .data hD hI hv hs hn E hE hv₀ S hS hr hb hm hq, h => by
    subst hv
    have hvv := hE.levelEquiv _ _ _ _ hv₀ h
    cases h with
    | inst _ _ _ hls has =>
      have hI' := hI.levelEquiv hls
      have hls' := hls.getFin hI.levels hI'.levels
      rw [DataType.runBlockRel_eq hvv]
      exact .data hD hI' rfl hs
        ((Level.closedValue_subst_equiv hls' _).symm.trans hn) E
        (hE.ofListEquiv hls) ((hE.isPer _).right hvv) S hS hr hb hm hq
  | .codata hD hI hv hs hn E hE hv₀ S hS hr hb hm, h => by
    subst hv
    have hvv := hE.levelEquiv _ _ _ _ hv₀ h
    cases h with
    | inst _ _ _ hls has =>
      have hI' := hI.levelEquiv hls
      have hls' := hls.getFin hI.levels hI'.levels
      rw [CodataType.runBlockRel_eq hvv]
      exact .codata hD hI' rfl hs
        ((Level.closedValue_subst_equiv hls' _).symm.trans hn) E
        (hE.ofListEquiv hls) ((hE.isPer _).right hvv) S hS hr hb hm

/-- A telescope whose levels change for equal ones has the same types of the entries that run time
uses. -/
theorem Telescope.UsedTypes.levelEquiv {sig : Signature} {ι : Interpretation}
    (hd : sig.Distinct) :
    {ps : List Parameter} → {Θ Θ' : Telescope 0 [] ps} → Telescope.LevelEquiv Θ Θ' →
      (ts : Terms 0 []) → Θ.UsedTypes sig ι ts → Θ'.UsedTypes sig ι ts
  | _, _, _, .nil, _, _ => trivial
  | _, _, _, .cons _ _ _ _, .nil, _ => trivial
  | _, _, _, .cons _ _ hA hΘ, .cons t ts, h => by
    rw [Telescope.UsedTypes] at h ⊢
    exact ⟨fun hu => hA.computes_isTypeOfSort hd (h.1 hu),
      Telescope.UsedTypes.levelEquiv hd
        (hΘ.subst₀ (Subst₀.LevelEquiv.single (Term.LevelEquiv.refl t))) ts h.2⟩

mutual

theorem RunTelRel.levelEquiv {sig : Signature} {ι : Interpretation} {P : Program} {n : Nat}
    (hd : sig.Distinct) (ih : ∀ m, m < n → (levelRel sig ι m).LevelInvariant)
    {rs rs' : Nat → Nest RunNestLeaf}
    {ps : List Parameter} {Θ Θ' : Telescope 0 [] ps} {S : RunFieldsRel} :
    RunTelRel sig ι P n (fun m _ => levelRel sig ι m) rs Θ S → Telescope.LevelEquiv Θ Θ' →
      (∀ i, Nest.Rel (fun x y => ∀ B B', Term.LevelEquiv B B' → x B = y B') (rs i) (rs' i)) →
      RunTelRel sig ι P n (fun m _ => levelRel sig ι m) rs' Θ' S
  | .nil, .nil, _ => .nil
  | .cons hA hF hR G hG hrs, .cons _ _ h hΘ, hRs =>
    have ⟨_, hA', hv⟩ := Computes.levelEquiv hd.interpret hA h
    .cons hA' (FieldRel.levelEquiv hd ih hF hv) (RunFieldRel.levelEquiv hd ih hR hv) G
      (fun a ha => RunTelRel.levelEquiv hd ih (hG a ha)
        (hΘ.subst₀ (Subst₀.LevelEquiv.single (Term.LevelEquiv.refl a)))
        (fun i => hRs (i + 1)))
      ((hRs 0).eq_plain.1.2 hrs)
  | .nested hrs hR G hG hκ, .cons _ _ hA hΘ, hRs =>
    .nested (fun h => hrs ((hRs 0).eq_plain.1.1 h)) (RunNestRel.levelEquiv hd ih hR hA (hRs 0)) G
      (fun a => RunTelRel.levelEquiv hd ih (hG a)
        (hΘ.subst₀ (Subst₀.LevelEquiv.single (Term.LevelEquiv.refl a)))
        (fun i => hRs (i + 1)))
      fun hr hp => hA.computes_isTypeOfSort hd (hκ ((hRs 0).eq_inst.1.1 hr) hp)

theorem RunNestRel.levelEquiv {sig : Signature} {ι : Interpretation} {P : Program} {n : Nat}
    (hd : sig.Distinct) (ih : ∀ m, m < n → (levelRel sig ι m).LevelInvariant)
    {τ τ' : Nest RunNestLeaf}
    {A A' : Term 0 []} {R : RunRel} :
    RunNestRel sig ι P n (fun m _ => levelRel sig ι m) τ A R → Term.LevelEquiv A A' →
      Nest.Rel (fun x y => ∀ B B', Term.LevelEquiv B B' → x B = y B') τ τ' →
      RunNestRel sig ι P n (fun m _ => levelRel sig ι m) τ' A' R
  | .plain hA hR, h, hτ => by
    cases hτ
    obtain ⟨_, hA', hv⟩ := Computes.levelEquiv hd.interpret hA h
    exact .plain hA' (RunFieldRel.levelEquiv hd ih hR hv)
  | .direct (Y := Y), h, hτ => by
    cases hτ with
    | direct hr =>
      rw [hr _ _ h]
      exact .direct
  | .codata hD hI hA hadm hκ hn E hE hA₀ S hS hr hb hm hcl, h, hτ => by
    subst hA
    have hAA := hE.levelEquiv _ _ _ _ hA₀ h
    cases hτ with
    | inst hνs =>
      cases h with
      | inst _ _ _ hls has =>
        have hI' := hI.levelEquiv hls
        have hls' := hls.getFin hI.levels hI'.levels
        rw [CodataType.runBlockRel_eq hAA]
        exact .codata hD hI' rfl hadm hκ
          ((Level.closedValue_subst_equiv hls' _) ▸ hn) E
          (hE.ofListEquiv hls) ((hE.isPer _).right hAA) S
          (fun X hX T hT ls' hI'' as' hA' => RunNestDesRel.levelEquiv hd ih
            (hS X hX T hT ls' hI'' as' hA') (Destructors.LevelEquiv.refl _)
            (Subst.LevelEquiv.refl _)
            (Nest.marks_rel₃ _ fun D _ _ hB => X.leaf_levelEquiv D hB) (Nesting.ofArgs_rel₃ hνs))
          hr hb hm
          ((Level.closedValue_subst_equiv hls' _) ▸ hcl)
  | .codataProp hD hI hA hadm hκ hn, h, hτ => by
    subst hA
    cases hτ with
    | inst hνs =>
      cases h with
      | inst _ _ _ hls has =>
        have hI' := hI.levelEquiv hls
        have hls' := hls.getFin hI.levels hI'.levels
        exact .codataProp hD hI' rfl hadm hκ
          ((Level.closedValue_subst_equiv hls' _) ▸ hn)
  | .data hD hI hA hadm hκ hn E hE hA₀ S hS hr hb hm hq, h, hτ => by
    subst hA
    have hAA := hE.levelEquiv _ _ _ _ hA₀ h
    cases hτ with
    | inst hνs =>
      cases h with
      | inst _ _ _ hls has =>
        have hI' := hI.levelEquiv hls
        have hls' := hls.getFin hI.levels hI'.levels
        rw [DataType.runBlockRel_eq hAA]
        exact .data hD hI' rfl hadm hκ
          ((Level.closedValue_subst_equiv hls' _) ▸ hn) E
          (hE.ofListEquiv hls) ((hE.isPer _).right hAA) S
          (fun X hX T hT c hc ls' hI'' as' hA' => RunTelRel.levelEquiv hd ih
            (hS X hX T hT c hc ls' hI'' as' hA') (Telescope.LevelEquiv.refl _)
            (Telescope.nestInAt_rel₃ (Nest.marks_rel₃ _ fun D _ _ hB =>
              X.leaf_levelEquiv D hB) (Nesting.ofArgs_rel₃ hνs) _))
          hr hb hm hq
  | .dataProp hD hI hA hadm hκ hn, h, hτ => by
    subst hA
    cases hτ with
    | inst hνs =>
      cases h with
      | inst _ _ _ hls has =>
        have hI' := hI.levelEquiv hls
        have hls' := hls.getFin hI.levels hI'.levels
        exact .dataProp hD hI' rfl hadm hκ
          ((Level.closedValue_subst_equiv hls' _) ▸ hn)

theorem RunNestDesRel.levelEquiv {sig : Signature} {ι : Interpretation} {P : Program} {n : Nat}
    (hd : sig.Distinct) (ih : ∀ m, m < n → (levelRel sig ι m).LevelInvariant) {D : Name} {Γ : Scope}
    {m m' : Name → Option RunNestLeaf} {ν ν' : Nesting RunNestLeaf Γ} {ns : List Name}
    {ds ds' : Destructors 0 Γ ns}
    {θ θ' : Subst 0 [] Γ} {S : RunObsRel} :
    RunNestDesRel sig ι P n (fun m _ => levelRel sig ι m) D m @ν ds @θ S →
      Destructors.LevelEquiv ds ds' → Subst.LevelEquiv θ θ' →
      Nest.MarksRel₃ (fun x y _ => ∀ B B', Term.LevelEquiv B B' → x B = y B') m m' m' →
      Nesting.Rel (fun x y => ∀ B B', Term.LevelEquiv B B' → x B = y B') @ν @ν' →
      RunNestDesRel sig ι P n (fun m _ => levelRel sig ι m) D m' @ν' ds' @θ' S
  | .nil, .nil, _, _, _ => .nil
  | .cons (ps := ps) hi hν hΘ hRΘ F R hF hR G hG hresp hκB,
      .cons (B₂ := B') (l₂ := l₂) _ _ _ _ _ hΘe hBe _ hds, hθ, hm, hνν =>
    have hB := Term.nest_marks_rel₃ hm (Nesting.liftN_rel₃ ps.length hνν) B'
    .cons (κ := ⟨_, l₂⟩) hi (hB.eq_plain.1.2 (Term.LevelEquiv.nest _ hBe ▸ hν))
      (TelRel.levelEquiv hd ih hΘ (hΘe.subst hθ) (fun _ => .plain))
      (RunTelRel.levelEquiv hd ih hRΘ (hΘe.subst hθ) (fun _ => .plain)) F R
      (fun ts hts => NestRel.levelEquiv hd ih (hF ts hts)
        (hBe.subst (Subst.LevelEquiv.append hθ (Subst.LevelEquiv.refl _))) .plain)
      (fun ts hts => RunNestRel.levelEquiv hd ih (hR ts hts)
        (hBe.subst (Subst.LevelEquiv.append hθ (Subst.LevelEquiv.refl _))) .plain)
      G
      (fun f hf => RunNestDesRel.levelEquiv hd ih (hG f hf) hds (hθ.snoc (Term.LevelEquiv.refl f))
        hm (Nesting.lift_rel₃ hνν)) hresp
      fun ts hts => Term.LevelEquiv.computes_isTypeOfSort hd
        (hBe.subst (Subst.LevelEquiv.append hθ (Subst.LevelEquiv.refl _))) (hκB ts hts)
  | .nested (ps := ps) hi hν hΘ hRΘ R hR G hG hκB, .cons (B₂ := B') _ _ _ _ _ hΘe hBe _ hds, hθ,
      hm, hνν =>
    have hB := Term.nest_marks_rel₃ hm (Nesting.liftN_rel₃ ps.length hνν) B'
    .nested hi (fun h => hν (Term.LevelEquiv.nest _ hBe ▸ hB.eq_plain.1.1 h))
      (TelRel.levelEquiv hd ih hΘ (hΘe.subst hθ) (fun _ => .plain))
      (RunTelRel.levelEquiv hd ih hRΘ (hΘe.subst hθ) (fun _ => .plain)) R
      (fun ts hts => RunNestRel.levelEquiv hd ih (hR ts hts)
        (hBe.subst (Subst.LevelEquiv.append hθ (Subst.LevelEquiv.refl _)))
        (by rw [Term.LevelEquiv.nest _ hBe]; exact hB))
      G
      (fun f => RunNestDesRel.levelEquiv hd ih (hG f) hds (hθ.snoc (Term.LevelEquiv.refl f))
        hm (Nesting.lift_rel₃ hνν))
      fun ts hts => (hκB ts hts).elim fun _ h =>
        h.levelEquiv (hBe.subst (Subst.LevelEquiv.append hθ (Subst.LevelEquiv.refl _)))

theorem RunDesRel.levelEquiv {sig : Signature} {ι : Interpretation} {P : Program} {n : Nat}
    (hd : sig.Distinct) (ih : ∀ m, m < n → (levelRel sig ι m).LevelInvariant) {D : Name} {Γ : Scope}
    {rs rs' : Nat → Nest RunNestLeaf} {ns : List Name} {ds ds' : Destructors 0 Γ ns}
    {θ θ' : Subst 0 [] Γ} {S : RunObsRel} :
    RunDesRel sig ι P n (fun m _ => levelRel sig ι m) D rs ds @θ S →
      Destructors.LevelEquiv ds ds' → Subst.LevelEquiv θ θ' →
      (∀ i, Nest.Rel (fun x y => ∀ B B', Term.LevelEquiv B B' → x B = y B') (rs i) (rs' i)) →
        RunDesRel sig ι P n (fun m _ => levelRel sig ι m) D rs' ds' @θ' S
  | .nil, .nil, _, _ => .nil
  | .recursive (Y := Y) hi hrs hRΘ R hR G hG, .cons _ _ _ _ _ hΘe hBe _ hds, hθ, hrs₂ => by
    have h0 := hrs₂ 0
    rw [hrs] at h0
    obtain ⟨Y', hrs', hY⟩ : ∃ Y', rs' 0 = .direct Y' ∧
        ∀ B B', Term.LevelEquiv B B' → Y B = Y' B' := by
      generalize rs' 0 = o at h0
      cases h0
      exact ⟨_, rfl, ‹_›⟩
    exact .recursive hi hrs'
      (RunTelRel.levelEquiv hd ih hRΘ (hΘe.subst hθ) (fun _ => .plain)) R
      (fun ts H t a => by
        rw [← hY _ _ (hBe.subst (Subst.LevelEquiv.append hθ (Subst.LevelEquiv.refl _)))]
        exact hR ts H t a)
      G fun f => RunDesRel.levelEquiv hd ih (hG f) hds (hθ.snoc (Term.LevelEquiv.refl f))
        fun i => hrs₂ (i + 1)
  | .nested hi hrs hRΘ R hR G hG, .cons _ _ _ _ _ hΘe hBe _ hds, hθ, hrs₂ => by
    have h0 := hrs₂ 0
    rw [hrs] at h0
    obtain ⟨νs', hrs'⟩ : ∃ νs', rs' 0 = .inst νs' := by
      generalize rs' 0 = o at h0
      cases h0
      exact ⟨_, rfl⟩
    exact .nested hi hrs'
      (RunTelRel.levelEquiv hd ih hRΘ (hΘe.subst hθ) (fun _ => .plain)) R
      (fun ts H bs hts => RunNestRel.levelEquiv hd ih (hR ts H bs hts)
        (hBe.subst (Subst.LevelEquiv.append hθ (Subst.LevelEquiv.refl _))) (hrs₂ 0))
      G fun f => RunDesRel.levelEquiv hd ih (hG f) hds (hθ.snoc (Term.LevelEquiv.refl f))
        fun i => hrs₂ (i + 1)
  | .cons hi hΘ hRΘ F R hB hF hR G hG hresp hrs hκB, .cons (l₂ := l₂) _ _ _ _ _ hΘe hBe _ hds,
      hθ, hrs₂ =>
    .cons (κ := ⟨_, l₂⟩) hi (TelRel.levelEquiv hd ih hΘ (hΘe.subst hθ) (fun _ => .plain))
      (RunTelRel.levelEquiv hd ih hRΘ (hΘe.subst hθ) (fun _ => .plain))
      F R
      (fun ts hts =>
        have ⟨_, hv⟩ := hB ts hts
        have ⟨v', hv', _⟩ :=
          Computes.levelEquiv hd.interpret hv
            (hBe.subst (Subst.LevelEquiv.append hθ (Subst.LevelEquiv.refl _)))
        ⟨v', hv'⟩)
      (fun ts hts _ hv' =>
        have ⟨v, hv, hvv⟩ := Computes.levelEquiv hd.interpret hv'
          (hBe.symm.subst (Subst.LevelEquiv.append (Subst.LevelEquiv.symm hθ)
            (Subst.LevelEquiv.refl _)))
        FieldRel.levelEquiv hd ih (hF ts hts v hv) hvv.symm)
      (fun ts hts _ hv' =>
        have ⟨v, hv, hvv⟩ := Computes.levelEquiv hd.interpret hv'
          (hBe.symm.subst (Subst.LevelEquiv.append (Subst.LevelEquiv.symm hθ)
            (Subst.LevelEquiv.refl _)))
        RunFieldRel.levelEquiv hd ih (hR ts hts v hv) hvv.symm)
      G (fun f hf => RunDesRel.levelEquiv hd ih (hG f hf) hds (hθ.snoc (Term.LevelEquiv.refl f))
        fun i => hrs₂ (i + 1)) hresp
      (by have h0 := hrs₂ 0; rw [hrs] at h0; generalize rs' 0 = o at h0; cases h0; rfl)
      fun ts hts => Term.LevelEquiv.computes_isTypeOfSort hd
        (hBe.subst (Subst.LevelEquiv.append hθ (Subst.LevelEquiv.refl _))) (hκB ts hts)

theorem RunFieldRel.levelEquiv {sig : Signature} {ι : Interpretation} {P : Program} {n : Nat}
    (hd : sig.Distinct) (ih : ∀ m, m < n → (levelRel sig ι m).LevelInvariant)
    {v v' : Term 0 []} {R : RunRel} :
    RunFieldRel sig ι P n (fun m _ => levelRel sig ι m) v R → Term.LevelEquiv v v' →
      RunFieldRel sig ι P n (fun m _ => levelRel sig ι m) v' R
  | .univ h, hv => .univ (RunUnivRel.levelEquiv h hv)
  | .univBelow m hm h, hv => .univBelow m hm ((ih m hm).run h hv)
  | .prop h, hv => .prop (PropRel.levelEquiv hd ih h hv)
  | .propBelow m hm h, hv => .propBelow m hm ((ih m hm).prop h hv)

end

theorem levelRel_levelInvariant {sig : Signature} {ι : Interpretation} (hd : sig.Distinct)
    (n : Nat) :
    (levelRel sig ι n).LevelInvariant :=
  have ih : ∀ m, m < n → (levelRel sig ι m).LevelInvariant :=
    fun m _ => levelRel_levelInvariant hd m
  { univ := fun h hv => levelRel_univ_iff.2 (UnivRel.levelEquiv (levelRel_univ_iff.1 h) hv)
    prop := fun h hv => levelRel_prop_iff.2 (PropRel.levelEquiv hd ih (levelRel_prop_iff.1 h) hv)
    run := fun h hv => levelRel_run_iff.2 (RunUnivRel.levelEquiv (levelRel_run_iff.1 h) hv)
    rel := fun h => UnivRel.rel_levelEquiv hd ih (levelRel_univ_iff.1 h) }
termination_by n
decreasing_by all_goals assumption

/-- The hypothesis that the laws of the graphs of the level `n` take. -/
theorem levelRel_levelInvariant_lt {sig : Signature} {ι : Interpretation} (hd : sig.Distinct)
    (n : Nat) : ∀ m, m < n → (levelRel sig ι m).LevelInvariant :=
  Nat.forall_lt (levelRel_levelInvariant hd) n

/-- The destructors at their levels are related as at the values of their levels, when they have
no recursive result. -/
theorem DesRel.atClosedValues {sig : Signature} {ι : Interpretation} {n : Nat} (hd : sig.Distinct)
    {s : Quality} {Γ : Scope} {ns : List Name} {k : Nat} {ls : Fin k → Level 0}
    {ds : Destructors k Γ ns} {θ : Subst 0 [] Γ} {S : ObsRel}
    (h : DesRel sig ι n (fun m _ => levelRel sig ι m) s (fun _ => .plain) (ds.substLevels ls) @θ
      S) :
    DesRel sig ι n (fun m _ => levelRel sig ι m) s (fun _ => .plain)
      (ds.atLevels fun i => (ls i).closedValue) @θ S :=
  h.levelEquiv hd (levelRel_levelInvariant_lt hd _)
    (Destructors.substLevels_levelEquiv
      (fun _ => Level.equivalence.symm (Level.ofNat_closedValue _))
      _)
    (Subst.LevelEquiv.refl _) fun _ => .plain

/-- `DesRel.atClosedValues` at run time. -/
theorem RunDesRel.atClosedValues {sig : Signature} {ι : Interpretation} {P : Program} {n : Nat}
    (hd : sig.Distinct) {D : Name} {Γ : Scope} {ns : List Name} {k : Nat} {ls : Fin k → Level 0}
    {ds : Destructors k Γ ns} {θ : Subst 0 [] Γ} {S : RunObsRel}
    (h : RunDesRel sig ι P n (fun m _ => levelRel sig ι m) D (fun _ => .plain)
      (ds.substLevels ls) @θ S) :
    RunDesRel sig ι P n (fun m _ => levelRel sig ι m) D (fun _ => .plain)
      (ds.atLevels fun i => (ls i).closedValue) @θ S :=
  h.levelEquiv hd (levelRel_levelInvariant_lt hd _)
    (Destructors.substLevels_levelEquiv
      (fun _ => Level.equivalence.symm (Level.ofNat_closedValue _))
      _)
    (Subst.LevelEquiv.refl _) fun _ => .plain

theorem HasEq.levelEquiv {sig : Signature} {ι : Interpretation} {v v' : Term 0 []} {R : TermRel}
    (hd : sig.Distinct) (hA : HasEq sig ι v R) (h : Term.LevelEquiv v v') : HasEq sig ι v' R :=
  match hA with
  | .univ n hn => .univ n ((levelRel_levelInvariant hd n).univ hn h)
  | .prop n b hn hR => .prop n b ((levelRel_levelInvariant hd n).prop hn h) hR

theorem HasRun.levelEquiv {sig : Signature} {ι : Interpretation} {P : Program} {v v' : Term 0 []}
    {R : RunRel} (hd : sig.Distinct) (hA : HasRun sig ι P v R) (h : Term.LevelEquiv v v') :
    HasRun sig ι P v' R :=
  match hA with
  | .univ n hn => .univ n ((levelRel_levelInvariant hd n).run hn h)
  | .prop n b hn hR => .prop n b ((levelRel_levelInvariant hd n).prop hn h) hR

theorem HasEq.rel_levelEquiv {sig : Signature} {ι : Interpretation} {v : Term 0 []} {R : TermRel}
    {t u t' u' : Term 0 []} (hd : sig.Distinct) (hA : HasEq sig ι v R) (htu : R t u)
    (ht : Term.LevelEquiv t t') (hu : Term.LevelEquiv u u') : R t' u' :=
  match hA with
  | .univ n hn => (levelRel_levelInvariant hd n).rel hn htu ht hu
  | .prop _ _ _ hR => (hR t' u').2 ((hR t u).1 htu)

theorem IsProp.levelEquiv {sig : Signature} {ι : Interpretation} {v v' : Term 0 []}
    (hd : sig.Distinct) (hA : IsProp sig ι v) (h : Term.LevelEquiv v v') : IsProp sig ι v' :=
  let ⟨n, b, hn⟩ := hA
  ⟨n, b, (levelRel_levelInvariant hd n).prop hn h⟩

/-! ## Closed Judgments

No closed judgment tells apart two terms whose levels change for equal ones. -/

theorem ComputesToProp.levelEquiv {sig : Signature} {ι : Interpretation} {A A' : Term 0 []}
    (hd : sig.Distinct) (hA : ComputesToProp sig ι A) (h : Term.LevelEquiv A A') :
    ComputesToProp sig ι A' :=
  let ⟨_, hc, hp⟩ := hA
  let ⟨_, hc', h₀⟩ := hc.levelEquiv hd.interpret h
  ⟨_, hc', hp.levelEquiv hd h₀⟩

theorem EqTypeClause.levelEquiv {sig : Signature} {ι : Interpretation} {A B A' B' : Term 0 []}
    (hd : sig.Distinct) (hAB : EqTypeClause sig ι A B) (hA : Term.LevelEquiv A A')
    (hB : Term.LevelEquiv B B') : EqTypeClause sig ι A' B' :=
  let ⟨_, _, R, hcA, hcB, hRA, hRB, hr⟩ := hAB
  let ⟨_, hcA', hA₀⟩ := hcA.levelEquiv hd.interpret hA
  let ⟨_, hcB', hB₀⟩ := hcB.levelEquiv hd.interpret hB
  ⟨_, _, R, hcA', hcB', hRA.levelEquiv hd hA₀, hRB.levelEquiv hd hB₀, fun P Q =>
    ⟨fun h => ((hr P Q).1 (h.levelEquiv hd hA₀.symm)).levelEquiv hd hB₀,
      fun h => ((hr P Q).2 (h.levelEquiv hd hB₀.symm)).levelEquiv hd hA₀⟩⟩

theorem EqTermClause.levelEquiv {sig : Signature} {ι : Interpretation} {t u A t' u' A' : Term 0 []}
    (hd : sig.Distinct) (htu : EqTermClause sig ι t u A) (ht : Term.LevelEquiv t t')
    (hu : Term.LevelEquiv u u') (hA : Term.LevelEquiv A A') : EqTermClause sig ι t' u' A' := by
  refine ⟨fun hP' => ?_, fun hP' => ?_⟩
  · obtain ⟨_, _, _, R, hcA, hct, hcu, hR, hvw⟩ :=
      htu.1 fun hP => hP' (hP.levelEquiv hd hA)
    obtain ⟨_, hcA', hA₀⟩ := hcA.levelEquiv hd.interpret hA
    obtain ⟨_, hct', hv⟩ := hct.levelEquiv hd.interpret ht
    obtain ⟨_, hcu', hw⟩ := hcu.levelEquiv hd.interpret hu
    exact ⟨_, _, _, R, hcA', hct', hcu', hR.levelEquiv hd hA₀, hR.rel_levelEquiv hd hvw hv hw⟩
  · obtain ⟨_, R, hcA, hR, htu'⟩ := htu.2 (hP'.levelEquiv hd hA.symm)
    obtain ⟨_, hcA', hA₀⟩ := hcA.levelEquiv hd.interpret hA
    exact ⟨_, R, hcA', hR.levelEquiv hd hA₀, hR.rel_levelEquiv hd htu' ht hu⟩

theorem ValidEqType₀.levelEquiv {sig : Signature} {ι : Interpretation} {A B A' B' : Term 0 []}
    (hAB : ValidEqType₀ sig ι A B) (hA : Term.LevelEquiv A A') (hB : Term.LevelEquiv B B') :
    ValidEqType₀ sig ι A' B' :=
  ⟨hAB.1, hAB.2.levelEquiv hAB.1 hA hB⟩

theorem ValidEqTerm₀.levelEquiv {sig : Signature} {ι : Interpretation} {t u A t' u' A' : Term 0 []}
    (htu : ValidEqTerm₀ sig ι t u A) (ht : Term.LevelEquiv t t') (hu : Term.LevelEquiv u u')
    (hA : Term.LevelEquiv A A') : ValidEqTerm₀ sig ι t' u' A' :=
  ⟨htu.1.levelEquiv hA hA, htu.2.levelEquiv htu.1.1 ht hu hA⟩

/-! ## Contexts and Telescopes

The meaning of a type declaration gives the fields of its constructors in the context of its
parameters at the values of its levels, while an instance gives them at its own levels: two equal
substitutions of a context are equal substitutions of the context at levels of the same values, and
two closed telescopes equal in a sort stay so when their levels and that of the sort change for
equal ones. -/

/-- Two contexts whose types are equal up to their levels. -/
inductive Context.LevelEquiv {k : Nat} : {Γ : Scope} → Context k Γ → Context k Γ → Prop where
  /-- `ε`. -/
  | empty : Context.LevelEquiv .empty .empty
  /-- `Γ, x : A`. -/
  | var {Γ : Scope} {ctx₁ ctx₂ : Context k Γ} {A₁ A₂ : Term k Γ} (h : Context.LevelEquiv ctx₁ ctx₂)
      (hA : Term.LevelEquiv A₁ A₂) : Context.LevelEquiv (ctx₁.var A₁) (ctx₂.var A₂)
  /-- `Γ, X : (Θ ⊢ A ◀ ψ)`. -/
  | secondOrder {Γ : Scope} {ps : List Parameter} {ctx₁ ctx₂ : Context k Γ}
      {Θ₁ Θ₂ : Telescope k Γ ps} {A₁ A₂ : Term k (Γ.extend ps.length)}
      (ψ : ResultOwnership Grade ps.length)
      (h : Context.LevelEquiv ctx₁ ctx₂) (hΘ : Telescope.LevelEquiv Θ₁ Θ₂)
      (hA : Term.LevelEquiv A₁ A₂) :
      Context.LevelEquiv (ctx₁.secondOrder Θ₁ A₁ ψ) (ctx₂.secondOrder Θ₂ A₂ ψ)

theorem Context.substLevels_levelEquiv {k k' : Nat} {ls₁ ls₂ : Fin k → Level k'}
    (h : ∀ i, ls₁ i ≈ ls₂ i) : {Γ : Scope} → (ctx : Context k Γ) →
      Context.LevelEquiv (ctx.substLevels ls₁) (ctx.substLevels ls₂)
  | _, .empty => .empty
  | _, .var ctx A => .var (Context.substLevels_levelEquiv h ctx) (Term.substLevels_levelEquiv h A)
  | _, .secondOrder ctx Θ A ψ => .secondOrder ψ (Context.substLevels_levelEquiv h ctx)
      (Telescope.substLevels_levelEquiv h Θ) (Term.substLevels_levelEquiv h A)

theorem Context.LevelEquiv.symm {k : Nat} {Γ : Scope} {ctx₁ ctx₂ : Context k Γ} :
    Context.LevelEquiv ctx₁ ctx₂ → Context.LevelEquiv ctx₂ ctx₁
  | .empty => .empty
  | .var h hA => .var h.symm hA.symm
  | .secondOrder ψ h hΘ hA => .secondOrder ψ h.symm hΘ.symm hA.symm

theorem Context.LevelEquiv.append {k : Nat} : {Γ : Scope} → {ps : List Parameter} →
    {ctx₁ ctx₂ : Context k Γ} → {Θ₁ Θ₂ : Telescope k Γ ps} → Context.LevelEquiv ctx₁ ctx₂ →
      Telescope.LevelEquiv Θ₁ Θ₂ → Context.LevelEquiv (ctx₁.append Θ₁) (ctx₂.append Θ₂)
  | _, _, _, _, _, _, h, .nil => h
  | _, _, _, _, _, _, h, .cons _ _ hA hΘ => Context.LevelEquiv.append (Γ := .var :: _) (h.var hA) hΘ

theorem ValidEqTelescope₀.levelEquiv {sig : Signature} {ι : Interpretation} {κ κ' : Universe 0}
    (hq : κ.quality = κ'.quality) (hl : κ.level ≈ κ'.level) :
    {ps : List Parameter} → {Θ₁ Θ₂ Θ₁' Θ₂' : Telescope 0 [] ps} →
      ValidEqTelescope₀ sig ι κ Θ₁ Θ₂ → Telescope.LevelEquiv Θ₁ Θ₁' →
        Telescope.LevelEquiv Θ₂ Θ₂' → ValidEqTelescope₀ sig ι κ' Θ₁' Θ₂'
  | [], .nil, .nil, .nil, .nil, h, _, _ => by rw [ValidEqTelescope₀] at h ⊢; exact h
  | _ :: _, .cons .., .cons .., .cons .., .cons .., h, .cons _ _ hA₁ hΘ₁, .cons _ _ hA₂ hΘ₂ => by
    rw [ValidEqTelescope₀] at h ⊢
    obtain ⟨⟨κ₁, hκ, hA⟩, hΘ⟩ := h
    refine ⟨⟨κ₁, ⟨hq ▸ hκ.1, fun ρ => (hl ρ) ▸ hκ.2 ρ⟩,
      hA.levelEquiv hA₁ hA₂ (Term.LevelEquiv.refl _)⟩, fun v₁ v₂ hv => ?_⟩
    exact ValidEqTelescope₀.levelEquiv hq hl
      (hΘ v₁ v₂ (hv.levelEquiv (Term.LevelEquiv.refl _) (Term.LevelEquiv.refl _) hA₁.symm))
      (hΘ₁.subst₀ (Subst₀.LevelEquiv.single (Term.LevelEquiv.refl _)))
      (hΘ₂.subst₀ (Subst₀.LevelEquiv.single (Term.LevelEquiv.refl _)))

end Sic.Core
