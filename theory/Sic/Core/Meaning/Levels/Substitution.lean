module

public import Sic.Core.Meaning.Interpretation
import Sic.Core.Positivity.Substitution

/-!
# Terms Equal up to Their Levels Under the Substitutions

This module states that the substitutions keep terms equal up to their levels.

Two terms that differ only by levels of the same values stay so when their variables are renamed,
when their level variables are instantiated by equal levels, and when a substitution gives each
variable terms equal up to their levels.
The reduction substitutes the terms that it copies, and the fields of an instance are the fields of
its declaration at its levels and its arguments: both keep two terms equal up to their levels by
these properties.

ADE have levels as terms, which their rules of equality and their logical relation compare as terms.
The levels of Sic are not terms, and no counterpart is needed there.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

/-! ## Renaming and Instantiation of the Level Variables

The renamings of the variables and the instantiations of the level variables by equal levels keep
the pieces of the terms equal up to their levels, and two lists of equal levels give such
instantiations, and conversely. -/

mutual

theorem Term.LevelEquiv.rename {k : Nat} {Γ Δ : Scope} (α : Ren Γ Δ) {t₁ t₂ : Term k Δ} :
    Term.LevelEquiv t₁ t₂ → Term.LevelEquiv (t₁.rename α) (t₂.rename α)
  | .var x h => .var (α x) (h.rename α)
  | .sort s h => .sort s h
  | .const f qs ps h => .const f qs ps h
  | .inst D qs ps h has => .inst D qs ps h (has.rename α)
  | .ctor D qs ps c h has hts => .ctor D qs ps c h (has.rename α) (hts.rename α)
  | .recursor r ς χ D qs ps s hl has h hκ hCs hus =>
    .recursor r ς χ D qs ps s hl (has.rename α) (h.rename α) hκ (hCs.rename α) (hus.rename α)
  | .obs D qs ps d hl has h hbs => .obs D qs ps d hl (has.rename α) (h.rename α) (hbs.rename α)
  | .corec r D qs ps hl has hss hSs hvs =>
    .corec r D qs ps hl (has.rename α) (hss.rename α) (hSs.rename α) (hvs.rename α)
  | .equality s hl hA ht hu => .equality s hl (hA.rename α) (ht.rename α) (hu.rename α)
  | .reflProof s hl hA ht => .reflProof s hl (hA.rename α) (ht.rename α)
  | .transp s hA ht hu hC hκ he hv =>
    .transp s (hA.rename α) (ht.rename α) (hu.rename α) (hC.rename (Ren.liftN 1 α)) hκ
      (he.rename α) (hv.rename α)
  | .propExt hl hP hQ hf hg =>
    .propExt hl (hP.rename α) (hQ.rename α) (hf.rename (Ren.liftN 1 α))
      (hg.rename (Ren.liftN 1 α))
  | .proj ζ hA hB he hts => .proj ζ (hA.rename α) (hB.rename α) (he.rename α) (hts.rename α)
  | .coind D qs ps hl has hu hv hAs ht hgs =>
    .coind D qs ps hl (has.rename α) (hu.rename α) (hv.rename α)
      (hAs.rename (Ren.liftN 2 (Ren.liftN _ α)))
      (ht.rename α) (hgs.rename α)

theorem Args.LevelEquiv.rename {k : Nat} {Γ Δ : Scope} {ps : List Parameter} (α : Ren Γ Δ)
    {ts₁ ts₂ : Args k Δ ps} :
    Args.LevelEquiv ts₁ ts₂ → Args.LevelEquiv (ts₁.rename α) (ts₂.rename α)
  | .nil => .nil
  | .cons h hs => .cons (h.rename α) (hs.rename α)

theorem InstanceArgs.LevelEquiv.rename {k : Nat} {Γ Δ Ξ : Scope} (α : Ren Γ Δ)
    {as₁ as₂ : InstanceArgs k Δ Ξ} :
    InstanceArgs.LevelEquiv as₁ as₂ → InstanceArgs.LevelEquiv (as₁.rename α) (as₂.rename α)
  | .nil => .nil
  | .snoc has h => .snoc (has.rename α) (h.rename (Ren.liftN _ α))

theorem Terms.LevelEquiv.rename {k : Nat} {Γ Δ : Scope} (α : Ren Γ Δ) {ts₁ ts₂ : Terms k Δ} :
    Terms.LevelEquiv ts₁ ts₂ → Terms.LevelEquiv (ts₁.rename α) (ts₂.rename α)
  | .nil => .nil
  | .cons h hs => .cons (h.rename α) (hs.rename α)

theorem Motives.LevelEquiv.rename {k : Nat} {Γ Δ : Scope} (α : Ren Γ Δ) {Cs₁ Cs₂ : Motives k Δ} :
    Motives.LevelEquiv Cs₁ Cs₂ → Motives.LevelEquiv (Cs₁.rename α) (Cs₂.rename α)
  | .nil => .nil
  | .cons h hs => .cons (h.rename (Ren.liftN 1 (Ren.liftN _ α))) (hs.rename α)

theorem Branches.LevelEquiv.rename {k : Nat} {Γ Δ : Scope} (α : Ren Γ Δ) {us₁ us₂ : Branches k Δ} :
    Branches.LevelEquiv us₁ us₂ → Branches.LevelEquiv (us₁.rename α) (us₂.rename α)
  | .nil => .nil
  | .cons (v := v) (n := n) (m := m) h hs =>
    .cons (h.rename (Ren.liftN m (Ren.liftN n (Ren.liftN v α)))) (hs.rename α)

theorem Telescope.LevelEquiv.rename {k : Nat} {Γ Δ : Scope} {ps : List Parameter} (α : Ren Γ Δ)
    {Θ₁ Θ₂ : Telescope k Δ ps} :
    Telescope.LevelEquiv Θ₁ Θ₂ → Telescope.LevelEquiv (Θ₁.rename α) (Θ₂.rename α)
  | .nil => .nil
  | .cons q p h hΘ => .cons q p (h.rename α) (hΘ.rename (Ren.lift α))

theorem States.LevelEquiv.rename {k : Nat} {Γ Δ : Scope} (α : Ren Γ Δ) {Ss₁ Ss₂ : States k Δ} :
    States.LevelEquiv Ss₁ Ss₂ → States.LevelEquiv (Ss₁.rename α) (Ss₂.rename α)
  | .nil => .nil
  | .cons h hκ hs => .cons (h.rename (Ren.liftN _ α)) hκ (hs.rename α)

theorem DestructorBranches.LevelEquiv.rename {k : Nat} {Γ Δ : Scope} (α : Ren Γ Δ)
    {vs₁ vs₂ : DestructorBranches k Δ} :
    DestructorBranches.LevelEquiv vs₁ vs₂ → DestructorBranches.LevelEquiv (vs₁.rename α)
        (vs₂.rename α)
  | .nil => .nil
  | .cons (n := n) (m := m) (a := a) h hs =>
    .cons (h.rename (Ren.liftN a (Ren.liftN m (Ren.liftN n α)))) (hs.rename α)

end

theorem Level.subst_equiv {k k' : Nat} {ls₁ ls₂ : Fin k → Level k'} (h : ∀ i, ls₁ i ≈ ls₂ i)
    (l : Level k) : l.subst ls₁ ≈ l.subst ls₂ := fun ρ => by
  rw [Level.value_subst, Level.value_subst]
  exact congrArg (l.value ·) (funext fun i => h i ρ)

theorem Universe.ListEquiv.map_subst {k k' : Nat} {ls₁ ls₂ : Fin k → Level k'}
    (h : ∀ i, ls₁ i ≈ ls₂ i) : (κs : List (Universe k)) →
      ListEquiv (κs.map (Universe.substLevels ls₁)) (κs.map (Universe.substLevels ls₂))
  | [] => .nil
  | ⟨s, l⟩ :: κs => .cons s (Level.subst_equiv h l) (ListEquiv.map_subst h κs)

theorem Level.ListEquiv.map_subst {k k' : Nat} {ls₁ ls₂ : Fin k → Level k'}
    (h : ∀ i, ls₁ i ≈ ls₂ i) :
    (ls : List (Level k)) → ListEquiv (ls.map (Level.subst ls₁)) (ls.map (Level.subst ls₂))
  | [] => .nil
  | l :: ls => .cons (Level.subst_equiv h l) (ListEquiv.map_subst h ls)

mutual

theorem Term.substLevels_levelEquiv {k k' : Nat} {Γ : Scope} {ls₁ ls₂ : Fin k → Level k'}
    (h : ∀ i, ls₁ i ≈ ls₂ i) : (t : Term k Γ) →
    Term.LevelEquiv (t.substLevels ls₁) (t.substLevels ls₂)
  | .var x ts => .var x (Args.substLevels_levelEquiv h ts)
  | .sort ⟨s, l⟩ => .sort s (Level.subst_equiv h l)
  | .const f qs ls ps => .const f qs ps (Level.ListEquiv.map_subst h ls)
  | .inst D qs ls ps as =>
    .inst D qs ps (Level.ListEquiv.map_subst h ls) (InstanceArgs.substLevels_levelEquiv h as)
  | .ctor D qs ls ps as c ts =>
    .ctor D qs ps c (Level.ListEquiv.map_subst h ls) (InstanceArgs.substLevels_levelEquiv h as)
      (Terms.substLevels_levelEquiv h ts)
  | .recursor r ς χ D qs ls ps as t ⟨s, l⟩ Cs us =>
    .recursor r ς χ D qs ps s (Level.ListEquiv.map_subst h ls)
      (InstanceArgs.substLevels_levelEquiv h as) (Term.substLevels_levelEquiv h t)
      (Level.subst_equiv h l) (Motives.substLevels_levelEquiv h Cs)
      (Branches.substLevels_levelEquiv h us)
  | .obs D qs ls ps as t d bs =>
    .obs D qs ps d (Level.ListEquiv.map_subst h ls) (InstanceArgs.substLevels_levelEquiv h as)
      (Term.substLevels_levelEquiv h t) (Terms.substLevels_levelEquiv h bs)
  | .corec r D qs ls ps as ss Ss vs =>
    .corec r D qs ps (Level.ListEquiv.map_subst h ls) (InstanceArgs.substLevels_levelEquiv h as)
      (Terms.substLevels_levelEquiv h ss) (States.substLevels_levelEquiv h Ss)
      (DestructorBranches.substLevels_levelEquiv h vs)
  | .equality s l A t u =>
    .equality s (Level.subst_equiv h l) (Term.substLevels_levelEquiv h A)
      (Term.substLevels_levelEquiv h t) (Term.substLevels_levelEquiv h u)
  | .refl s l A t =>
    .reflProof s (Level.subst_equiv h l) (Term.substLevels_levelEquiv h A)
      (Term.substLevels_levelEquiv h t)
  | .transp A t₁ t₂ C ⟨s, l⟩ t u =>
    .transp s (Term.substLevels_levelEquiv h A) (Term.substLevels_levelEquiv h t₁)
      (Term.substLevels_levelEquiv h t₂) (Term.substLevels_levelEquiv h C) (Level.subst_equiv h l)
      (Term.substLevels_levelEquiv h t) (Term.substLevels_levelEquiv h u)
  | .propExt l A B t u =>
    .propExt (Level.subst_equiv h l) (Term.substLevels_levelEquiv h A)
      (Term.substLevels_levelEquiv h B) (Term.substLevels_levelEquiv h t)
      (Term.substLevels_levelEquiv h u)
  | .proj ζ T₁ T₂ t ts =>
    .proj ζ (Term.substLevels_levelEquiv h T₁) (Term.substLevels_levelEquiv h T₂)
      (Term.substLevels_levelEquiv h t) (Terms.substLevels_levelEquiv h ts)
  | .coind D qs ls ps as t₁ t₂ _ As t gs =>
    .coind D qs ps (Level.ListEquiv.map_subst h ls) (InstanceArgs.substLevels_levelEquiv h as)
      (Term.substLevels_levelEquiv h t₁) (Term.substLevels_levelEquiv h t₂)
      (Terms.substLevels_levelEquiv h As) (Term.substLevels_levelEquiv h t)
      (DestructorBranches.substLevels_levelEquiv h gs)

theorem Args.substLevels_levelEquiv {k k' : Nat} {Γ : Scope} {ps : List Parameter}
    {ls₁ ls₂ : Fin k → Level k'} (h : ∀ i, ls₁ i ≈ ls₂ i) : (ts : Args k Γ ps) →
    Args.LevelEquiv (ts.substLevels ls₁) (ts.substLevels ls₂)
  | .nil => .nil
  | .cons t ts => .cons (Term.substLevels_levelEquiv h t) (Args.substLevels_levelEquiv h ts)

theorem InstanceArgs.substLevels_levelEquiv {k k' : Nat} {Γ Δ : Scope} {ls₁ ls₂ : Fin k → Level k'}
    (h : ∀ i, ls₁ i ≈ ls₂ i) : (as : InstanceArgs k Γ Δ) →
    InstanceArgs.LevelEquiv (as.substLevels ls₁) (as.substLevels ls₂)
  | .nil => .nil
  | .snoc as B =>
    .snoc (InstanceArgs.substLevels_levelEquiv h as) (Term.substLevels_levelEquiv h B)

theorem Terms.substLevels_levelEquiv {k k' : Nat} {Γ : Scope} {ls₁ ls₂ : Fin k → Level k'}
    (h : ∀ i, ls₁ i ≈ ls₂ i) : (ts : Terms k Γ) →
    Terms.LevelEquiv (ts.substLevels ls₁) (ts.substLevels ls₂)
  | .nil => .nil
  | .cons t ts => .cons (Term.substLevels_levelEquiv h t) (Terms.substLevels_levelEquiv h ts)

theorem Motives.substLevels_levelEquiv {k k' : Nat} {Γ : Scope} {ls₁ ls₂ : Fin k → Level k'}
    (h : ∀ i, ls₁ i ≈ ls₂ i) : (Cs : Motives k Γ) →
    Motives.LevelEquiv (Cs.substLevels ls₁) (Cs.substLevels ls₂)
  | .nil => .nil
  | .cons _ C Cs => .cons (Term.substLevels_levelEquiv h C) (Motives.substLevels_levelEquiv h Cs)

theorem Branches.substLevels_levelEquiv {k k' : Nat} {Γ : Scope} {ls₁ ls₂ : Fin k → Level k'}
    (h : ∀ i, ls₁ i ≈ ls₂ i) : (us : Branches k Γ) →
    Branches.LevelEquiv (us.substLevels ls₁) (us.substLevels ls₂)
  | .nil => .nil
  | .cons _ _ _ _ u us =>
    .cons (Term.substLevels_levelEquiv h u) (Branches.substLevels_levelEquiv h us)

theorem Telescope.substLevels_levelEquiv {k k' : Nat} {ls₁ ls₂ : Fin k → Level k'}
    (h : ∀ i, ls₁ i ≈ ls₂ i) : {Γ : Scope} → {ps : List Parameter} → (Θ : Telescope k Γ ps) →
      Telescope.LevelEquiv (Θ.substLevels ls₁) (Θ.substLevels ls₂)
  | _, _, .nil => .nil
  | _, _, .cons q p A Θ =>
    .cons q p (Term.substLevels_levelEquiv h A) (Telescope.substLevels_levelEquiv h Θ)

theorem States.substLevels_levelEquiv {k k' : Nat} {Γ : Scope} {ls₁ ls₂ : Fin k → Level k'}
    (h : ∀ i, ls₁ i ≈ ls₂ i) : (Ss : States k Γ) →
    States.LevelEquiv (Ss.substLevels ls₁) (Ss.substLevels ls₂)
  | .nil => .nil
  | .cons _ S κs Ss =>
    .cons (Telescope.substLevels_levelEquiv h S) (Universe.ListEquiv.map_subst h κs)
      (States.substLevels_levelEquiv h Ss)

theorem DestructorBranches.substLevels_levelEquiv {k k' : Nat} {Γ : Scope}
    {ls₁ ls₂ : Fin k → Level k'} (h : ∀ i, ls₁ i ≈ ls₂ i) : (vs : DestructorBranches k Γ) →
    DestructorBranches.LevelEquiv (vs.substLevels ls₁) (vs.substLevels ls₂)
  | .nil => .nil
  | .cons _ _ _ v vs =>
    .cons (Term.substLevels_levelEquiv h v) (DestructorBranches.substLevels_levelEquiv h vs)

end

theorem Destructors.substLevels_levelEquiv {k k' : Nat} {ls₁ ls₂ : Fin k → Level k'}
    (h : ∀ i, ls₁ i ≈ ls₂ i) : {Γ : Scope} → {ns : List Name} → (ds : Destructors k Γ ns) →
      Destructors.LevelEquiv (ds.substLevels ls₁) (ds.substLevels ls₂)
  | _, _, .nil => .nil
  | _, _, .cons p q ς Θ κs B ⟨s, l⟩ ψ ds =>
    .cons p q ς s ψ (Telescope.substLevels_levelEquiv h Θ) (Universe.ListEquiv.map_subst h κs)
      (Term.substLevels_levelEquiv h B)
      (Level.subst_equiv h l) (Destructors.substLevels_levelEquiv h ds)

theorem Universe.ListEquiv.append {k : Nat} {κs₁ κs₂ κs₁' κs₂' : List (Universe k)} :
    ListEquiv κs₁ κs₂ → ListEquiv κs₁' κs₂' → ListEquiv (κs₁ ++ κs₁') (κs₂ ++ κs₂')
  | .nil, h => h
  | .cons s hl h, h' => .cons s hl (h.append h')

theorem Destructors.LevelEquiv.sorts {k : Nat} : {Γ : Scope} → {ns : List Name} →
    {ds₁ ds₂ : Destructors k Γ ns} → Destructors.LevelEquiv ds₁ ds₂ →
      Universe.ListEquiv ds₁.sorts ds₂.sorts
  | _, _, _, _, .nil => .nil
  | _, _, _, _, .cons _ _ _ s _ _ hκs _ hl hds => hκs.append (.cons s hl hds.sorts)

theorem Level.ListEquiv.getFin {k : Nat} : {ls₁ ls₂ : List (Level k)} → ListEquiv ls₁ ls₂ →
    {n : Nat} → (h₁ : ls₁.length = n) → (h₂ : ls₂.length = n) → (i : Fin n) →
    ls₁.getFin h₁ i ≈ ls₂.getFin h₂ i
  | _, _, .nil, _, h₁, _, i => by subst h₁; exact i.elim0
  | _, _, .cons h hs, _, h₁, h₂, i => by
    subst h₁
    match i with
    | ⟨0, _⟩ => exact h
    | ⟨j + 1, hj⟩ => exact hs.getFin rfl (Nat.succ.inj h₂) ⟨j, Nat.lt_of_succ_lt_succ hj⟩

theorem Level.ListEquiv.of_getFin {k : Nat} : {ls₁ ls₂ : List (Level k)} → {n : Nat} →
    (h₁ : ls₁.length = n) → (h₂ : ls₂.length = n) → (∀ i, ls₁.getFin h₁ i ≈ ls₂.getFin h₂ i) →
    ListEquiv ls₁ ls₂
  | [], [], _, _, _, _ => .nil
  | [], _ :: _, _, h₁, h₂, _ => by subst h₁; cases h₂
  | _ :: _, [], _, h₁, h₂, _ => by subst h₂; cases h₁
  | _ :: _, _ :: _, _, h₁, h₂, h => by
    subst h₁
    exact .cons (h ⟨0, Nat.zero_lt_succ _⟩)
      (ListEquiv.of_getFin rfl (Nat.succ.inj h₂) fun ⟨j, hj⟩ => h ⟨j + 1, Nat.succ_lt_succ hj⟩)

/-! ## Levels Without Variables

A level without variables is equal to the numeral of its value, and two are equal when they have the
same value, so that a term at levels without variables is equal up to its levels to the term at
their values. -/

theorem Level.equal_closed_iff {l₁ l₂ : Level 0} : l₁ ≈ l₂ ↔ l₁.closedValue = l₂.closedValue :=
  ⟨fun h => h Fin.elim0, fun h ρ => by
    rw [show ρ = Fin.elim0 from funext fun i => i.elim0]
    exact h⟩

theorem Level.value_ofNat {k : Nat} (ρ : Fin k → Nat) : (n : Nat) → (Level.ofNat n).value ρ = n
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (Level.value_ofNat ρ n)

theorem Level.ofNat_closedValue (l : Level 0) : Level.ofNat l.closedValue ≈ l :=
  Level.equal_closed_iff.2 (Level.value_ofNat _ _)

/-- Relates the entries that the meaning of the signature gives at the values of their levels to the
definitions that the reduction unfolds at the levels of their instances. -/
theorem Term.substLevels_levelEquiv_atLevels {k : Nat} {Γ : Scope} (ls : Fin k → Level 0)
    (t : Term k Γ) : Term.LevelEquiv (t.substLevels ls) (t.atLevels fun i => (ls i).closedValue) :=
  Term.substLevels_levelEquiv (fun i => Level.equivalence.symm (Level.ofNat_closedValue (ls i))) t

/-! ## Substitution

A substitution that gives each variable terms equal up to their levels keeps two terms equal up to
their levels, as the fields of an instance of a declared type, which its arguments substitute, need.
-/

/-- Two values of a substitution of the first order equal up to their levels. -/
inductive Val.LevelEquiv {k : Nat} {Γ : Scope} :
    {e : Scope.Entry} → Val k Γ e → Val k Γ e → Prop where
  /-- The same variable. -/
  | var {e : Scope.Entry} (x : Var Γ e) : Val.LevelEquiv (.var x) (.var x)
  /-- Two terms equal up to their levels. -/
  | term {t₁ t₂ : Term k Γ} (h : Term.LevelEquiv t₁ t₂) : Val.LevelEquiv (.term t₁) (.term t₂)

theorem Val.LevelEquiv.rename {k : Nat} {Γ Δ : Scope} {e : Scope.Entry} (α : Ren Γ Δ)
    {v₁ v₂ : Val k Δ e} : Val.LevelEquiv v₁ v₂ → Val.LevelEquiv (v₁.rename α) (v₂.rename α)
  | .var x => .var (α x)
  | .term h => .term (h.rename α)

theorem Val.LevelEquiv.apply {k : Nat} {Γ : Scope} {e : Scope.Entry} {v₁ v₂ : Val k Γ e}
    {us₁ us₂ : Args k Γ e.params} :
    Val.LevelEquiv v₁ v₂ → Args.LevelEquiv us₁ us₂ → Term.LevelEquiv (v₁.apply us₁) (v₂.apply us₂)
  | .var y, hs => .var y hs
  | .term h, _ => h

/-- Two substitutions of the first order that give each variable values equal up to their levels. -/
def Subst₀.LevelEquiv {k : Nat} {Γ Δ : Scope} (σ₁ σ₂ : Subst₀ k Γ Δ) : Prop :=
  ∀ {e : Scope.Entry} (x : Var Δ e), Val.LevelEquiv (σ₁ x) (σ₂ x)

theorem Subst₀.LevelEquiv.lift {k : Nat} {Γ Δ : Scope} {e : Scope.Entry} {σ₁ σ₂ : Subst₀ k Γ Δ}
    (h : Subst₀.LevelEquiv σ₁ σ₂) :
    Subst₀.LevelEquiv (Subst₀.lift (e := e) σ₁) (Subst₀.lift σ₂) := by
  intro _ x
  cases x with
  | zero => exact .var _
  | succ x => exact (h x).rename _

theorem Subst₀.LevelEquiv.liftN {k : Nat} :
    {Γ Δ : Scope} → (n : Nat) → {σ₁ σ₂ : Subst₀ k Γ Δ} → Subst₀.LevelEquiv σ₁ σ₂ →
      Subst₀.LevelEquiv (Subst₀.liftN n σ₁) (Subst₀.liftN n σ₂)
  | _, _, 0, _, _, h => h
  | _, _, n + 1, _, _, h => Subst₀.LevelEquiv.liftN n (Subst₀.LevelEquiv.lift h)

theorem Subst₀.LevelEquiv.single {k : Nat} {Γ : Scope} {t₁ t₂ : Term k Γ}
    (h : Term.LevelEquiv t₁ t₂) : Subst₀.LevelEquiv (Subst₀.single t₁) (Subst₀.single t₂) := by
  intro _ x
  cases x with
  | zero => exact .term h
  | succ x => exact .var _

mutual

theorem Term.LevelEquiv.subst₀ {k : Nat} {Γ Δ : Scope} {σ₁ σ₂ : Subst₀ k Γ Δ}
    (hσ : Subst₀.LevelEquiv σ₁ σ₂) {t₁ t₂ : Term k Δ} :
    Term.LevelEquiv t₁ t₂ → Term.LevelEquiv (t₁.subst₀ σ₁) (t₂.subst₀ σ₂)
  | .var x h => by
    rw [Term.subst₀_var, Term.subst₀_var]
    exact (hσ x).apply (h.subst₀ hσ)
  | .sort s h => .sort s h
  | .const f qs ps h => .const f qs ps h
  | .inst D qs ps h has => .inst D qs ps h (has.subst₀ hσ)
  | .ctor D qs ps c h has hts => .ctor D qs ps c h (has.subst₀ hσ) (hts.subst₀ hσ)
  | .recursor r ς χ D qs ps s hl has h hκ hCs hus =>
    .recursor r ς χ D qs ps s hl (has.subst₀ hσ) (h.subst₀ hσ) hκ (hCs.subst₀ hσ) (hus.subst₀ hσ)
  | .obs D qs ps d hl has h hbs => .obs D qs ps d hl (has.subst₀ hσ) (h.subst₀ hσ) (hbs.subst₀ hσ)
  | .corec r D qs ps hl has hss hSs hvs =>
    .corec r D qs ps hl (has.subst₀ hσ) (hss.subst₀ hσ) (hSs.subst₀ hσ) (hvs.subst₀ hσ)
  | .equality s hl hA ht hu => .equality s hl (hA.subst₀ hσ) (ht.subst₀ hσ) (hu.subst₀ hσ)
  | .reflProof s hl hA ht => .reflProof s hl (hA.subst₀ hσ) (ht.subst₀ hσ)
  | .transp s hA ht hu hC hκ he hv =>
    .transp s (hA.subst₀ hσ) (ht.subst₀ hσ) (hu.subst₀ hσ)
      (hC.subst₀ (Subst₀.LevelEquiv.liftN _ hσ)) hκ (he.subst₀ hσ) (hv.subst₀ hσ)
  | .propExt hl hP hQ hf hg =>
    .propExt hl (hP.subst₀ hσ) (hQ.subst₀ hσ) (hf.subst₀ (Subst₀.LevelEquiv.liftN _ hσ))
      (hg.subst₀ (Subst₀.LevelEquiv.liftN _ hσ))
  | .proj ζ hA hB he hts => .proj ζ (hA.subst₀ hσ) (hB.subst₀ hσ) (he.subst₀ hσ) (hts.subst₀ hσ)
  | .coind D qs ps hl has hu hv hAs ht hgs =>
    .coind D qs ps hl (has.subst₀ hσ) (hu.subst₀ hσ) (hv.subst₀ hσ)
      (hAs.subst₀ (Subst₀.LevelEquiv.liftN 2 (Subst₀.LevelEquiv.liftN _ hσ)))
        (ht.subst₀ hσ) (hgs.subst₀ hσ)

theorem Args.LevelEquiv.subst₀ {k : Nat} {Γ Δ : Scope} {ps : List Parameter}
    {σ₁ σ₂ : Subst₀ k Γ Δ} (hσ : Subst₀.LevelEquiv σ₁ σ₂) {ts₁ ts₂ : Args k Δ ps} :
    Args.LevelEquiv ts₁ ts₂ → Args.LevelEquiv (ts₁.subst₀ σ₁) (ts₂.subst₀ σ₂)
  | .nil => .nil
  | .cons h hs => .cons (h.subst₀ hσ) (hs.subst₀ hσ)

theorem InstanceArgs.LevelEquiv.subst₀ {k : Nat} {Γ Δ Ξ : Scope} {σ₁ σ₂ : Subst₀ k Γ Δ}
    (hσ : Subst₀.LevelEquiv σ₁ σ₂) {as₁ as₂ : InstanceArgs k Δ Ξ} :
    InstanceArgs.LevelEquiv as₁ as₂ → InstanceArgs.LevelEquiv (as₁.subst₀ σ₁) (as₂.subst₀ σ₂)
  | .nil => .nil
  | .snoc has h => .snoc (has.subst₀ hσ) (h.subst₀ (Subst₀.LevelEquiv.liftN _ hσ))

theorem Terms.LevelEquiv.subst₀ {k : Nat} {Γ Δ : Scope} {σ₁ σ₂ : Subst₀ k Γ Δ}
    (hσ : Subst₀.LevelEquiv σ₁ σ₂) {ts₁ ts₂ : Terms k Δ} :
    Terms.LevelEquiv ts₁ ts₂ → Terms.LevelEquiv (ts₁.subst₀ σ₁) (ts₂.subst₀ σ₂)
  | .nil => .nil
  | .cons h hs => .cons (h.subst₀ hσ) (hs.subst₀ hσ)

theorem Motives.LevelEquiv.subst₀ {k : Nat} {Γ Δ : Scope} {σ₁ σ₂ : Subst₀ k Γ Δ}
    (hσ : Subst₀.LevelEquiv σ₁ σ₂) {Cs₁ Cs₂ : Motives k Δ} :
    Motives.LevelEquiv Cs₁ Cs₂ → Motives.LevelEquiv (Cs₁.subst₀ σ₁) (Cs₂.subst₀ σ₂)
  | .nil => .nil
  | .cons h hs =>
    .cons (h.subst₀ (Subst₀.LevelEquiv.liftN 1 (Subst₀.LevelEquiv.liftN _ hσ))) (hs.subst₀ hσ)

theorem Branches.LevelEquiv.subst₀ {k : Nat} {Γ Δ : Scope} {σ₁ σ₂ : Subst₀ k Γ Δ}
    (hσ : Subst₀.LevelEquiv σ₁ σ₂) {us₁ us₂ : Branches k Δ} :
    Branches.LevelEquiv us₁ us₂ → Branches.LevelEquiv (us₁.subst₀ σ₁) (us₂.subst₀ σ₂)
  | .nil => .nil
  | .cons h hs =>
    .cons (h.subst₀ (Subst₀.LevelEquiv.liftN _ (Subst₀.LevelEquiv.liftN _
      (Subst₀.LevelEquiv.liftN _ hσ)))) (hs.subst₀ hσ)

theorem Telescope.LevelEquiv.subst₀ {k : Nat} {Γ Δ : Scope} {ps : List Parameter}
    {σ₁ σ₂ : Subst₀ k Γ Δ} (hσ : Subst₀.LevelEquiv σ₁ σ₂) {Θ₁ Θ₂ : Telescope k Δ ps} :
    Telescope.LevelEquiv Θ₁ Θ₂ → Telescope.LevelEquiv (Θ₁.subst₀ σ₁) (Θ₂.subst₀ σ₂)
  | .nil => .nil
  | .cons q p h hΘ => .cons q p (h.subst₀ hσ) (hΘ.subst₀ (Subst₀.LevelEquiv.lift hσ))

theorem States.LevelEquiv.subst₀ {k : Nat} {Γ Δ : Scope} {σ₁ σ₂ : Subst₀ k Γ Δ}
    (hσ : Subst₀.LevelEquiv σ₁ σ₂) {Ss₁ Ss₂ : States k Δ} :
    States.LevelEquiv Ss₁ Ss₂ → States.LevelEquiv (Ss₁.subst₀ σ₁) (Ss₂.subst₀ σ₂)
  | .nil => .nil
  | .cons h hκ hs => .cons (h.subst₀ (Subst₀.LevelEquiv.liftN _ hσ)) hκ (hs.subst₀ hσ)

theorem DestructorBranches.LevelEquiv.subst₀ {k : Nat} {Γ Δ : Scope} {σ₁ σ₂ : Subst₀ k Γ Δ}
    (hσ : Subst₀.LevelEquiv σ₁ σ₂) {vs₁ vs₂ : DestructorBranches k Δ} :
    DestructorBranches.LevelEquiv vs₁ vs₂ → DestructorBranches.LevelEquiv (vs₁.subst₀ σ₁)
        (vs₂.subst₀ σ₂)
  | .nil => .nil
  | .cons h hs => .cons (h.subst₀ (Subst₀.LevelEquiv.liftN _ (Subst₀.LevelEquiv.liftN _
      (Subst₀.LevelEquiv.liftN _ hσ)))) (hs.subst₀ hσ)

end

theorem Term.LevelEquiv.instantiate {k : Nat} {Γ : Scope} :
    {ps : List Parameter} → {B₁ B₂ : Term k (Γ.extend ps.length)} → {ts₁ ts₂ : Args k Γ ps} →
      Term.LevelEquiv B₁ B₂ → Args.LevelEquiv ts₁ ts₂ →
        Term.LevelEquiv (B₁.instantiate ts₁) (B₂.instantiate ts₂)
  | [], _, _, .nil, .nil, hB, .nil => hB
  | _ :: ps, B₁, B₂, .cons t₁ ts₁, .cons t₂ ts₂, hB, .cons h hs => by
    show Term.LevelEquiv
      (Term.instantiate (B₁.subst₀ (Subst₀.liftN ps.length (Subst₀.single t₁))) ts₁)
      (Term.instantiate (B₂.subst₀ (Subst₀.liftN ps.length (Subst₀.single t₂))) ts₂)
    exact Term.LevelEquiv.instantiate
      (hB.subst₀ (Subst₀.LevelEquiv.liftN ps.length (Subst₀.LevelEquiv.single h))) hs

/-- Two substitutions of the second order that give each variable abstractions equal up to their
levels. -/
def Subst.LevelEquiv {k : Nat} {Γ Δ : Scope} (θ₁ θ₂ : Subst k Γ Δ) : Prop :=
  ∀ {e : Scope.Entry} (x : Var Δ e), Term.LevelEquiv (θ₁ x) (θ₂ x)

theorem Subst.LevelEquiv.lift {k : Nat} {Γ Δ : Scope} {e : Scope.Entry} {θ₁ θ₂ : Subst k Γ Δ}
    (h : Subst.LevelEquiv θ₁ θ₂) : Subst.LevelEquiv (Subst.lift (e := e) θ₁) (Subst.lift θ₂) := by
  intro _ x
  cases x with
  | zero => exact Term.LevelEquiv.refl _
  | succ x => exact (h x).rename _

theorem Subst.LevelEquiv.liftN {k : Nat} :
    {Γ Δ : Scope} → (n : Nat) → {θ₁ θ₂ : Subst k Γ Δ} → Subst.LevelEquiv θ₁ θ₂ →
      Subst.LevelEquiv (Subst.liftN n θ₁) (Subst.liftN n θ₂)
  | _, _, 0, _, _, h => h
  | _, _, n + 1, _, _, h => Subst.LevelEquiv.liftN n (Subst.LevelEquiv.lift h)

theorem InstanceArgs.LevelEquiv.toSubst {k : Nat} {Γ : Scope} :
    {Δ : Scope} → {as₁ as₂ : InstanceArgs k Γ Δ} → InstanceArgs.LevelEquiv as₁ as₂ →
      Subst.LevelEquiv as₁.toSubst as₂.toSubst
  | _, _, _, .snoc _ h, _, .zero => h
  | _, _, _, .snoc has _, _, .succ x => has.toSubst x

theorem Subst.LevelEquiv.refl {k : Nat} {Γ Δ : Scope} (θ : Subst k Γ Δ) : Subst.LevelEquiv θ θ :=
  fun x => Term.LevelEquiv.refl (θ x)

theorem Subst.LevelEquiv.snoc {k : Nat} {Γ' Γ : Scope} {e : Scope.Entry} {θ₁ θ₂ : Subst k Γ' Γ}
    (h : Subst.LevelEquiv θ₁ θ₂) {f₁ f₂ : Term k (Γ'.extend e.params.length)}
    (hf : Term.LevelEquiv f₁ f₂) : Subst.LevelEquiv (Subst.snoc (e := e) θ₁ f₁) (Subst.snoc θ₂ f₂)
  | _, .zero => hf
  | _, .succ x => h x

theorem Subst.LevelEquiv.append {k : Nat} {Γ : Scope} {n : Nat} {θ₁ θ₂ : Subst k [] Γ}
    {τ₁ τ₂ : Subst k [] (Scope.extend [] n)} (h : Subst.LevelEquiv θ₁ θ₂)
    (h' : Subst.LevelEquiv τ₁ τ₂) : Subst.LevelEquiv (Subst.append θ₁ τ₁) (Subst.append θ₂ τ₂) := by
  intro _ x
  rcases Var.cases_extend n x with ⟨y, rfl⟩ | ⟨z, rfl⟩
  · show Term.LevelEquiv (Subst.append θ₁ τ₁ (y.weakenN n)) (Subst.append θ₂ τ₂ (y.weakenN n))
    rw [Subst.append_weakenN, Subst.append_weakenN]; exact h y
  · show Term.LevelEquiv (Subst.append θ₁ τ₁ (Ren.liftN n Ren.empty z))
      (Subst.append θ₂ τ₂ (Ren.liftN n Ren.empty z))
    rw [Subst.append_liftN_empty, Subst.append_liftN_empty]; exact h' z

theorem Subst.LevelEquiv.symm {k : Nat} {Γ Δ : Scope} {θ₁ θ₂ : Subst k Γ Δ}
    (h : Subst.LevelEquiv θ₁ θ₂) : Subst.LevelEquiv θ₂ θ₁ :=
  fun x => (h x).symm

mutual

theorem Term.LevelEquiv.subst {k : Nat} {Γ Δ : Scope} {θ₁ θ₂ : Subst k Γ Δ}
    (hθ : Subst.LevelEquiv θ₁ θ₂) {t₁ t₂ : Term k Δ} :
    Term.LevelEquiv t₁ t₂ → Term.LevelEquiv (t₁.subst θ₁) (t₂.subst θ₂)
  | .var x h => (hθ x).instantiate (h.subst hθ)
  | .sort s h => .sort s h
  | .const f qs ps h => .const f qs ps h
  | .inst D qs ps h has => .inst D qs ps h (has.subst hθ)
  | .ctor D qs ps c h has hts => .ctor D qs ps c h (has.subst hθ) (hts.subst hθ)
  | .recursor r ς χ D qs ps s hl has h hκ hCs hus =>
    .recursor r ς χ D qs ps s hl (has.subst hθ) (h.subst hθ) hκ (hCs.subst hθ) (hus.subst hθ)
  | .obs D qs ps d hl has h hbs => .obs D qs ps d hl (has.subst hθ) (h.subst hθ) (hbs.subst hθ)
  | .corec r D qs ps hl has hss hSs hvs =>
    .corec r D qs ps hl (has.subst hθ) (hss.subst hθ) (hSs.subst hθ) (hvs.subst hθ)
  | .equality s hl hA ht hu => .equality s hl (hA.subst hθ) (ht.subst hθ) (hu.subst hθ)
  | .reflProof s hl hA ht => .reflProof s hl (hA.subst hθ) (ht.subst hθ)
  | .transp s hA ht hu hC hκ he hv =>
    .transp s (hA.subst hθ) (ht.subst hθ) (hu.subst hθ) (hC.subst (Subst.LevelEquiv.liftN _ hθ)) hκ
      (he.subst hθ) (hv.subst hθ)
  | .propExt hl hP hQ hf hg =>
    .propExt hl (hP.subst hθ) (hQ.subst hθ) (hf.subst (Subst.LevelEquiv.liftN _ hθ))
      (hg.subst (Subst.LevelEquiv.liftN _ hθ))
  | .proj ζ hA hB he hts => .proj ζ (hA.subst hθ) (hB.subst hθ) (he.subst hθ) (hts.subst hθ)
  | .coind D qs ps hl has hu hv hAs ht hgs =>
    .coind D qs ps hl (has.subst hθ) (hu.subst hθ) (hv.subst hθ)
      (hAs.subst (Subst.LevelEquiv.liftN 2 (Subst.LevelEquiv.liftN _ hθ)))
        (ht.subst hθ) (hgs.subst hθ)

theorem Args.LevelEquiv.subst {k : Nat} {Γ Δ : Scope} {ps : List Parameter} {θ₁ θ₂ : Subst k Γ Δ}
    (hθ : Subst.LevelEquiv θ₁ θ₂) {ts₁ ts₂ : Args k Δ ps} :
    Args.LevelEquiv ts₁ ts₂ → Args.LevelEquiv (ts₁.subst θ₁) (ts₂.subst θ₂)
  | .nil => .nil
  | .cons h hs => .cons (h.subst hθ) (hs.subst hθ)

theorem InstanceArgs.LevelEquiv.subst {k : Nat} {Γ Δ Ξ : Scope} {θ₁ θ₂ : Subst k Γ Δ}
    (hθ : Subst.LevelEquiv θ₁ θ₂) {as₁ as₂ : InstanceArgs k Δ Ξ} :
    InstanceArgs.LevelEquiv as₁ as₂ → InstanceArgs.LevelEquiv (as₁.subst θ₁) (as₂.subst θ₂)
  | .nil => .nil
  | .snoc has h => .snoc (has.subst hθ) (h.subst (Subst.LevelEquiv.liftN _ hθ))

theorem Terms.LevelEquiv.subst {k : Nat} {Γ Δ : Scope} {θ₁ θ₂ : Subst k Γ Δ}
    (hθ : Subst.LevelEquiv θ₁ θ₂) {ts₁ ts₂ : Terms k Δ} :
    Terms.LevelEquiv ts₁ ts₂ → Terms.LevelEquiv (ts₁.subst θ₁) (ts₂.subst θ₂)
  | .nil => .nil
  | .cons h hs => .cons (h.subst hθ) (hs.subst hθ)

theorem Motives.LevelEquiv.subst {k : Nat} {Γ Δ : Scope} {θ₁ θ₂ : Subst k Γ Δ}
    (hθ : Subst.LevelEquiv θ₁ θ₂) {Cs₁ Cs₂ : Motives k Δ} :
    Motives.LevelEquiv Cs₁ Cs₂ → Motives.LevelEquiv (Cs₁.subst θ₁) (Cs₂.subst θ₂)
  | .nil => .nil
  | .cons h hs =>
    .cons (h.subst (Subst.LevelEquiv.liftN 1 (Subst.LevelEquiv.liftN _ hθ))) (hs.subst hθ)

theorem Branches.LevelEquiv.subst {k : Nat} {Γ Δ : Scope} {θ₁ θ₂ : Subst k Γ Δ}
    (hθ : Subst.LevelEquiv θ₁ θ₂) {us₁ us₂ : Branches k Δ} :
    Branches.LevelEquiv us₁ us₂ → Branches.LevelEquiv (us₁.subst θ₁) (us₂.subst θ₂)
  | .nil => .nil
  | .cons h hs =>
    .cons (h.subst (Subst.LevelEquiv.liftN _ (Subst.LevelEquiv.liftN _
      (Subst.LevelEquiv.liftN _ hθ)))) (hs.subst hθ)

theorem Telescope.LevelEquiv.subst {k : Nat} {Γ Δ : Scope} {ps : List Parameter}
    {θ₁ θ₂ : Subst k Γ Δ} (hθ : Subst.LevelEquiv θ₁ θ₂) {Θ₁ Θ₂ : Telescope k Δ ps} :
    Telescope.LevelEquiv Θ₁ Θ₂ → Telescope.LevelEquiv (Θ₁.subst θ₁) (Θ₂.subst θ₂)
  | .nil => .nil
  | .cons q p h hΘ => .cons q p (h.subst hθ) (hΘ.subst (Subst.LevelEquiv.lift hθ))

theorem States.LevelEquiv.subst {k : Nat} {Γ Δ : Scope} {θ₁ θ₂ : Subst k Γ Δ}
    (hθ : Subst.LevelEquiv θ₁ θ₂) {Ss₁ Ss₂ : States k Δ} :
    States.LevelEquiv Ss₁ Ss₂ → States.LevelEquiv (Ss₁.subst θ₁) (Ss₂.subst θ₂)
  | .nil => .nil
  | .cons h hκ hs => .cons (h.subst (Subst.LevelEquiv.liftN _ hθ)) hκ (hs.subst hθ)

theorem DestructorBranches.LevelEquiv.subst {k : Nat} {Γ Δ : Scope} {θ₁ θ₂ : Subst k Γ Δ}
    (hθ : Subst.LevelEquiv θ₁ θ₂) {vs₁ vs₂ : DestructorBranches k Δ} :
    DestructorBranches.LevelEquiv vs₁ vs₂ → DestructorBranches.LevelEquiv (vs₁.subst θ₁)
        (vs₂.subst θ₂)
  | .nil => .nil
  | .cons h hs => .cons (h.subst (Subst.LevelEquiv.liftN _ (Subst.LevelEquiv.liftN _
      (Subst.LevelEquiv.liftN _ hθ)))) (hs.subst hθ)

end

/-- A substitution that agrees up to its levels with `σ'` at the variables that `p` marks is, up to
its levels, `σ'`, and is `σ` at these variables. -/
theorem Subst.exists_levelEquiv_mix {Ξ Γ : Scope} (p : ∀ {e : Scope.Entry}, Var Γ e → Bool)
    {σ σ' : Subst 0 Ξ Γ}
    (h : ∀ {e : Scope.Entry} (x : Var Γ e), p x = true → Term.LevelEquiv (σ x) (σ' x)) :
    ∃ σ'' : Subst 0 Ξ Γ, Subst.LevelEquiv σ'' σ' ∧
      ∀ {e : Scope.Entry} (x : Var Γ e), p x = true → σ x = σ'' x :=
  ⟨fun x => bif p x then σ x else σ' x,
    fun x => by
      cases hx : p x
      · simp only [hx, Bool.cond_false]
        exact Term.LevelEquiv.refl _
      · simp only [hx, Bool.cond_true]
        exact h x hx,
    fun x hx => by simp only [hx, Bool.cond_true]⟩

/-- Two substitutions that agree up to their levels at the variables that `p` marks give the same
term up to its levels to a term that avoids the other variables. -/
theorem Term.subst_levelEquiv_of_avoids {Ξ Γ : Scope} {A : Term 0 Γ}
    (p : ∀ {e : Scope.Entry}, Var Γ e → Bool) {σ σ' : Subst 0 Ξ Γ}
    (h : ∀ {e : Scope.Entry} (x : Var Γ e), p x = true → Term.LevelEquiv (σ x) (σ' x))
    (hA : ∀ {e : Scope.Entry} (x : Var Γ e), p x = false → A.Avoids x) :
    Term.LevelEquiv (A.subst σ) (A.subst σ') := by
  obtain ⟨σ'', hσ, hσ''⟩ := Subst.exists_levelEquiv_mix p h
  rw [Term.subst_eq_of_avoids (σ' := σ'') fun x => by
    cases hx : p x
    · exact .inr (hA x hx)
    · exact .inl (hσ'' x hx)]
  exact (Term.LevelEquiv.refl A).subst hσ

/-- Two substitutions that agree up to their levels at the variables that `p` marks give the same
arguments up to their levels to arguments that avoid the other variables. -/
theorem Args.subst_levelEquiv_of_avoids {Ξ Γ : Scope} {ps : List Parameter} {ts : Args 0 Γ ps}
    (p : ∀ {e : Scope.Entry}, Var Γ e → Bool) {σ σ' : Subst 0 Ξ Γ}
    (h : ∀ {e : Scope.Entry} (x : Var Γ e), p x = true → Term.LevelEquiv (σ x) (σ' x))
    (hts : ∀ {e : Scope.Entry} (x : Var Γ e), p x = false → ts.Avoids x) :
    Args.LevelEquiv (ts.subst σ) (ts.subst σ') := by
  obtain ⟨σ'', hσ, hσ''⟩ := Subst.exists_levelEquiv_mix p h
  rw [Args.subst_eq_of_avoids (σ' := σ'') fun x => by
    cases hx : p x
    · exact .inr (hts x hx)
    · exact .inl (hσ'' x hx)]
  exact (Args.LevelEquiv.refl ts).subst hσ

theorem Term.closedValues_levelEquiv {k : Nat} {Γ Δ : Scope} (L : Fin k → Level 0)
    (t : Term k Δ) {σ₁ σ₂ : Subst 0 Γ Δ} (hσ : Subst.LevelEquiv σ₁ σ₂) :
    Term.LevelEquiv ((t.substLevels L).subst σ₁)
      ((t.atLevels fun i => (L i).closedValue).subst σ₂) :=
  Term.LevelEquiv.subst hσ (Term.substLevels_levelEquiv_atLevels L t)

theorem Telescope.closedValues_levelEquiv {k : Nat} {Γ Ξ : Scope} {ps : List Parameter}
    (L : Fin k → Level 0) (Θ : Telescope k Ξ ps) {σ₁ σ₂ : Subst 0 Γ Ξ}
    (hσ : Subst.LevelEquiv σ₁ σ₂) :
    Telescope.LevelEquiv ((Θ.substLevels L).subst σ₁)
      ((Θ.atLevels fun i => (L i).closedValue).subst σ₂) :=
  Telescope.LevelEquiv.subst hσ
    (Telescope.substLevels_levelEquiv
      (fun i => Level.equivalence.symm (Level.ofNat_closedValue (L i))) Θ)

theorem Constructor.fieldsAt_levelEquiv {j g k k' : Nat} {Γ Δ : Scope} (c : Constructor j g k Δ)
    (I : Instance j g) {ls₁ ls₂ : Fin k → Level k'} {as₁ as₂ : InstanceArgs k' Γ Δ}
    (hls : ∀ i, ls₁ i ≈ ls₂ i) (has : InstanceArgs.LevelEquiv as₁ as₂) :
    Telescope.LevelEquiv (c.fieldsAt I ls₁ as₁) (c.fieldsAt I ls₂ as₂) :=
  (Telescope.substLevels_levelEquiv hls _).subst has.toSubst

/-! ## Parameters That Vary

The uniform arguments and the arguments that vary of two instances equal up to their levels are
equal up to their levels. -/

theorem InstanceArgs.LevelEquiv.split {k : Nat} {Γ : Scope} : {Δ : Scope} → (n : Nat) →
    {as₁ as₂ : InstanceArgs k Γ (Δ.extend n)} → InstanceArgs.LevelEquiv as₁ as₂ →
      InstanceArgs.LevelEquiv (as₁.split n).1 (as₂.split n).1 ∧
        Args.LevelEquiv (as₁.split n).2 (as₂.split n).2
  | _, 0, _, _, h => ⟨h, .nil⟩
  | Δ, n + 1, as₁, as₂, h => by
    have ih := InstanceArgs.LevelEquiv.split (Δ := .var :: Δ) n h
    rw [InstanceArgs.split, InstanceArgs.split]
    generalize InstanceArgs.split (Δ := .var :: Δ) n as₁ = p₁ at ih ⊢
    generalize InstanceArgs.split (Δ := .var :: Δ) n as₂ = p₂ at ih ⊢
    obtain ⟨as₁', bs₁⟩ := p₁
    obtain ⟨as₂', bs₂⟩ := p₂
    obtain ⟨h₁, h₂⟩ := ih
    cases h₁ with
    | snoc ha hB => exact ⟨ha, .cons hB h₂⟩

theorem InstanceArgs.LevelEquiv.withVarying {k : Nat} {Γ : Scope} : {Δ : Scope} → {n : Nat} →
    {as₁ as₂ : InstanceArgs k Γ Δ} → {bs₁ bs₂ : Args k Γ (List.replicate n ⟨.zero, .zero⟩)} →
      InstanceArgs.LevelEquiv as₁ as₂ → Args.LevelEquiv bs₁ bs₂ →
        InstanceArgs.LevelEquiv (as₁.withVarying bs₁) (as₂.withVarying bs₂)
  | _, 0, _, _, .nil, .nil, h, .nil => h
  | Δ, _ + 1, _, _, .cons _ _, .cons _ _, h, .cons hB hbs =>
    InstanceArgs.LevelEquiv.withVarying (Δ := .var :: Δ) (.snoc (e := .var) h hB) hbs

/-- The arguments `b̄` of the parameters that vary, beside the uniform arguments of two instances
equal up to the values of their levels, are equal up to these values. -/
theorem InstanceArgs.LevelEquiv.uniform_withVarying {decl : TypeDeclaration}
    {as as' : InstanceArgs 0 [] decl.scope} (h : InstanceArgs.LevelEquiv as as')
    (bs : Args 0 [] decl.varyingParams) :
    Subst.LevelEquiv ((as.uniform decl.varying).withVarying bs).toSubst
      ((as'.uniform decl.varying).withVarying bs).toSubst :=
  (InstanceArgs.LevelEquiv.withVarying (h.split decl.varying).1 (Args.LevelEquiv.refl bs)).toSubst

/-- The arguments that vary of two instances equal up to the values of their levels, beside the
uniform arguments of `ā`, are equal up to these values. -/
theorem InstanceArgs.LevelEquiv.withVarying_varying {decl : TypeDeclaration}
    {as as' : InstanceArgs 0 [] decl.scope} (h : InstanceArgs.LevelEquiv as as')
    (a : InstanceArgs 0 [] decl.scope) :
    Subst.LevelEquiv ((a.uniform decl.varying).withVarying (as.varying decl.varying)).toSubst
      ((a.uniform decl.varying).withVarying (as'.varying decl.varying)).toSubst :=
  (InstanceArgs.LevelEquiv.withVarying (InstanceArgs.LevelEquiv.refl (a.uniform decl.varying))
    (h.split decl.varying).2).toSubst

theorem Args.LevelEquiv.snocVarying {k : Nat} {Γ : Scope} : {n : Nat} →
    {bs₁ bs₂ : Args k Γ (List.replicate n ⟨.zero, .zero⟩)} → {t₁ t₂ : Term k Γ} →
      Args.LevelEquiv bs₁ bs₂ → Term.LevelEquiv t₁ t₂ →
        Args.LevelEquiv (bs₁.snocVarying t₁) (bs₂.snocVarying t₂)
  | 0, .nil, .nil, _, _, .nil, ht => .cons ht .nil
  | _ + 1, .cons _ _, .cons _ _, _, _, .cons hB hbs, ht =>
    .cons hB (Args.LevelEquiv.snocVarying hbs ht)

/-- Arguments equal up to their levels to those with the uniform arguments of others are equal to
these at each uniform parameter. -/
theorem InstanceArgs.LevelEquiv.toSubst_of_uniform {k : Nat} {Γ Δ : Scope} {n : Nat}
    {as as' : InstanceArgs k Γ (Δ.extend n)} {bs : Args k Γ (List.replicate n ⟨.zero, .zero⟩)}
    (h : InstanceArgs.LevelEquiv ((as.uniform n).withVarying bs) as') {e : Scope.Entry}
    (x : Var (Δ.extend n) e) (hx : x.level < Δ.length) :
    Term.LevelEquiv (as.toSubst x) (as'.toSubst x) := by
  rw [← InstanceArgs.toSubst_uniform_withVarying as bs x hx]
  exact h.toSubst x

theorem InstanceArgs.LevelEquiv.of_toSubst {k : Nat} {Γ : Scope} : {Δ : Scope} →
    {as as' : InstanceArgs k Γ Δ} →
      (∀ (e : Scope.Entry) (x : Var Δ e), Term.LevelEquiv (as.toSubst x) (as'.toSubst x)) →
        InstanceArgs.LevelEquiv as as'
  | _, .nil, .nil, _ => .nil
  | _, .snoc _ _, .snoc _ _, h =>
    .snoc (InstanceArgs.LevelEquiv.of_toSubst fun e x => h e (.succ x)) (h _ .zero)

/-- Arguments equal up to their levels at the uniform parameters where `P` holds, beside arguments
that vary equal up to their levels, are equal up to them where `P` holds. -/
theorem InstanceArgs.withVarying_toSubst_levelEquiv {k : Nat} {Γ Δ : Scope} {n : Nat}
    {as as' : InstanceArgs k Γ (Δ.extend n)} {bs bs' : Args k Γ (List.replicate n ⟨.zero, .zero⟩)}
    (hbs : Args.LevelEquiv bs bs') {e : Scope.Entry} (x : Var (Δ.extend n) e)
    (h : x.level < Δ.length → Term.LevelEquiv (as.toSubst x) (as'.toSubst x)) :
    Term.LevelEquiv (((as.uniform n).withVarying bs).toSubst x)
      (((as'.uniform n).withVarying bs').toSubst x) := by
  by_cases hx : x.level < Δ.length
  · rw [InstanceArgs.toSubst_uniform_withVarying _ _ _ hx,
      InstanceArgs.toSubst_uniform_withVarying _ _ _ hx]
    exact h hx
  · rw [InstanceArgs.toSubst_withVarying_of_le Δ.length (as.uniform n) (as'.uniform n) bs
      (fun y hy => absurd (Var.level_lt y) (Nat.not_lt.2 hy)) x (Nat.not_lt.1 hx)]
    exact ((InstanceArgs.LevelEquiv.refl _).withVarying hbs).toSubst x

/-- Arguments equal up to their levels at the parameters that vary have arguments that vary equal
up to their levels. -/
theorem InstanceArgs.varying_levelEquiv {k : Nat} {Γ Δ : Scope} {n : Nat}
    {as as' : InstanceArgs k Γ (Δ.extend n)}
    (h : ∀ (e : Scope.Entry) (x : Var (Δ.extend n) e), Δ.length ≤ x.level →
      Term.LevelEquiv (as.toSubst x) (as'.toSubst x)) :
    Args.LevelEquiv (as.varying n) (as'.varying n) := by
  have h' : InstanceArgs.LevelEquiv as ((as.uniform n).withVarying (as'.varying n)) :=
    .of_toSubst fun e x => by
      by_cases hx : x.level < Δ.length
      · rw [InstanceArgs.toSubst_uniform_withVarying _ _ _ hx]
        exact .refl _
      · rw [InstanceArgs.toSubst_withVarying_of_le Δ.length (as.uniform n) (as'.uniform n)
          (as'.varying n) (fun y hy => absurd (Var.level_lt y) (Nat.not_lt.2 hy)) x
          (Nat.not_lt.1 hx), InstanceArgs.withVarying_split]
        exact h e x (Nat.not_lt.1 hx)
  have h' := (h'.split n).2
  rwa [show (((as.uniform n).withVarying (as'.varying n)).split n).2 = as'.varying n from
    InstanceArgs.varying_withVarying _ _] at h'

theorem InstanceArgs.LevelEquiv.boundVarying {k : Nat} {Γ Δ : Scope} (n : Nat)
    {as₁ as₂ : InstanceArgs k Γ (Δ.extend n)} (h : InstanceArgs.LevelEquiv as₁ as₂) :
    InstanceArgs.LevelEquiv (as₁.boundVarying n) (as₂.boundVarying n) :=
  ((h.split n).1.rename _).withVarying (Args.LevelEquiv.refl _)

theorem InstanceArgs.LevelEquiv.varyingTerms {k : Nat} {Γ : Scope} : {Δ : Scope} → (n : Nat) →
    {as₁ as₂ : InstanceArgs k Γ Δ} → {ts₁ ts₂ : Terms k Γ} → InstanceArgs.LevelEquiv as₁ as₂ →
      Terms.LevelEquiv ts₁ ts₂ →
        Terms.LevelEquiv (as₁.varyingTerms n ts₁) (as₂.varyingTerms n ts₂)
  | _, 0, _, _, _, _, _, hts => hts
  | _, _ + 1, _, _, _, _, .nil, hts => hts
  | _, n + 1, _, _, _, _, .snoc (e := .var) ha hB, hts =>
    InstanceArgs.LevelEquiv.varyingTerms n ha (.cons hB hts)
  | _, _ + 1, _, _, _, _, .snoc (e := .secondOrder _ _) _ _, hts => hts

theorem Term.LevelEquiv.motiveAt {k : Nat} {Γ : Scope} {ps : List Parameter}
    {C₁ C₂ : Term k ((Γ.extend ps.length).extend 1)} {bs₁ bs₂ : Args k Γ ps} {t₁ t₂ : Term k Γ}
    (hC : Term.LevelEquiv C₁ C₂) (hbs : Args.LevelEquiv bs₁ bs₂) (ht : Term.LevelEquiv t₁ t₂) :
    Term.LevelEquiv (C₁.motiveAt bs₁ t₁) (C₂.motiveAt bs₂ t₂) :=
  (hC.subst₀ (Subst₀.LevelEquiv.single (ht.rename _))).instantiate hbs
end Sic.Core
