module

public import Sic.Core.Lifting.Recursion
import Sic.Core.Substitution.Composition
import Sic.Core.Substitution.Nesting
import Sic.Core.Syntax.Signature

/-!
# Nesting of the Liftings

This module states that the lifting of a codata type whose destructors are neither recursive nor
nested, and whose results do not hold the lifting, has no destructor that is recursive or nested:
the result of a destructor of the lifting is a motive, or an instance of the lifting of the type
that the result lifted is an instance of, at the arguments of the result, lifted or not, and at the
observation.
A result of the type lifted holds no type of its block, so an instance in it is the lifting itself
neither at its head nor below, and an argument that is not lifted keeps its nesting.

The result lifted is the result of a destructor substituted by the observations of the destructors
before it, which are neutral, so this substitution keeps the nesting of the result.

ADE have no declared types, and no liftings.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {k : Nat} {α : Type}

/-! ## Substitution by Neutral Abstractions

A substitution by neutral abstractions keeps the nesting of a type whose variables have no position,
since neither an observation nor a variable at arguments has one. -/

theorem Term.Neutral.nest_eq_plain {Γ : Scope} {n : Nat} {u : Term k (Γ.extend n)}
    (h : Term.Neutral n u) (mark : Name → Option α) {ν : Nesting α (Γ.extend n)}
    (hν : ∀ (e : Scope.Entry) (x : Var (Γ.extend n) e), ν x = .plain) :
    u.nest mark @ν = .plain := by
  cases h with
  | obs => rfl
  | var y us => exact hν _ _

theorem Term.Neutral.nest_instantiate {Γ : Scope} {ps : List Parameter}
    {u : Term k (Γ.extend ps.length)} (h : Term.Neutral ps.length u) (mark : Name → Option α)
    (ts : Args k Γ ps) {ν : Nesting α Γ} (hν : ∀ (e : Scope.Entry) (x : Var Γ e), ν x = .plain) :
    (u.instantiate ts).nest mark @ν = .plain := by
  rw [Term.instantiate_eq_subst₀]
  cases h with
  | obs => rw [Term.subst₀]; rfl
  | var y us =>
    rw [Term.subst₀_var, Args.toSubst₀_weakenN]
    exact hν _ y

mutual

theorem Term.nest_subst_neutral (mark : Name → Option α) :
    {Γ Δ : Scope} → {θ : Subst k Γ Δ} → {ν : Nesting α Δ} → {ν' : Nesting α Γ} →
      Subst.Neutral θ → (∀ (e : Scope.Entry) (x : Var Δ e), ν x = .plain) →
      (∀ (e : Scope.Entry) (x : Var Γ e), ν' x = .plain) → (A : Term k Δ) →
        (A.subst θ).nest mark @ν' = A.nest mark @ν
  | _, _, θ, _, _, h, hν, hν', .var x ts => by
    refine Eq.trans ?_ (hν _ x).symm
    rw [Term.subst]
    exact (h x).nest_instantiate mark _ hν'
  | _, _, _, _, _, h, hν, hν', .inst _ _ _ _ as => by
    rw [Term.subst, Term.nest, Term.nest, InstanceArgs.nest_subst_neutral mark h hν hν' as]
  | _, _, _, _, _, _, _, _, .sort _ => by rw [Term.subst]; rfl
  | _, _, _, _, _, _, _, _, .const _ _ _ _ => by rw [Term.subst]; rfl
  | _, _, _, _, _, _, _, _, .ctor _ _ _ _ _ _ _ => by rw [Term.subst]; rfl
  | _, _, _, _, _, _, _, _, .recursor _ _ _ _ _ _ _ _ _ _ _ _ => by rw [Term.subst]; rfl
  | _, _, _, _, _, _, _, _, .obs _ _ _ _ _ _ _ _ => by rw [Term.subst]; rfl
  | _, _, _, _, _, _, _, _, .corec _ _ _ _ _ _ _ _ _ => by rw [Term.subst]; rfl
  | _, _, _, _, _, _, _, _, .equality .. | _, _, _, _, _, _, _, _, .refl ..
  | _, _, _, _, _, _, _, _, .transp .. | _, _, _, _, _, _, _, _, .propExt ..
  | _, _, _, _, _, _, _, _, .coind .. => by rw [Term.subst]; rfl

theorem InstanceArgs.nest_subst_neutral (mark : Name → Option α) :
    {Γ Δ Ξ : Scope} → {θ : Subst k Γ Δ} → {ν : Nesting α Δ} → {ν' : Nesting α Γ} →
      Subst.Neutral θ → (∀ (e : Scope.Entry) (x : Var Δ e), ν x = .plain) →
      (∀ (e : Scope.Entry) (x : Var Γ e), ν' x = .plain) → (as : InstanceArgs k Δ Ξ) →
        (as.subst θ).nest mark @ν' = as.nest mark @ν
  | _, _, _, _, _, _, _, _, _, .nil => rfl
  | _, _, _, _, _, _, h, hν, hν', .snoc as B => by
    rw [InstanceArgs.subst, InstanceArgs.nest, InstanceArgs.nest,
      Term.nest_subst_neutral mark (h.liftN _) (Nesting.liftN_plain _ hν)
        (Nesting.liftN_plain _ hν') B,
      InstanceArgs.nest_subst_neutral mark h hν hν' as]

end

/-! ## Nesting of a Result Lifted

A result lifted at a nesting without position holds the lifting of a type `F` of a block neither at
its head nor below, when the result holds no type of the block and not this lifting, and the term
that it is lifted at does not either. -/

theorem Term.nest_cast_eq_plain {Γ₁ Γ₂ : Scope} (h : Γ₁ = Γ₂) (mark : Name → Option α)
    (B : Term k Γ₁)
    (hB : ∀ {ν : Nesting α Γ₁}, (∀ (e : Scope.Entry) (x : Var Γ₁ e), ν x = .plain) →
      B.nest mark @ν = .plain)
    {ν : Nesting α Γ₂} (hν : ∀ (e : Scope.Entry) (x : Var Γ₂ e), ν x = .plain) :
    (h ▸ B).nest mark @ν = .plain := by
  subst h
  exact hB hν

theorem Term.nest_rename_plain (mark : Name → Option α) {Γ Δ : Scope} (ρ : Ren Γ Δ)
    {ν : Nesting α Δ} {ν' : Nesting α Γ} (hν : ∀ (e : Scope.Entry) (x : Var Δ e), ν x = .plain)
    (hν' : ∀ (e : Scope.Entry) (x : Var Γ e), ν' x = .plain) (A : Term k Δ) :
    (A.rename ρ).nest mark @ν' = A.nest mark @ν :=
  Term.nest_rename mark ρ (fun _ x => (hν' _ _).trans (hν _ x).symm) A

theorem Nest.isPlain_iff {n : Nest α} : n.isPlain = true ↔ n = .plain := by
  cases n <;> simp [Nest.isPlain]

theorem Nest.ofArgs_eq_plain {ns : List (Nest α)} (h : Nest.ofArgs ns = .plain) :
    ns.all Nest.isPlain = true := by
  unfold Nest.ofArgs at h
  split at h
  · assumption
  · cases h

mutual

theorem Term.Lifts.nest_eq_plain {sig : Signature} {v : Lifting.Variables} {names : List Name}
    {F : Name} (hF : F ∈ names) (S : List Nat) :
    {Γ' Γ : Scope} → {ρ : Lifting k Γ' Γ} → {n : Nest Name} → {e : Term k Γ'} → {A : Term k Γ} →
      {A' : Term k Γ'} → {m : Lifting.Result k} → Term.Lifts sig v ρ n e A A' m → n = .plain →
      {ν : Nesting Name Γ} → (∀ (e : Scope.Entry) (x : Var Γ e), ν x = .plain) →
      A.nest (fun D => if D ∈ names then some D else none) @ν = .plain →
      A.nest (fun D => if D ∈ [Lifting.name F S] then some D else none) @ν = .plain →
      (∀ {ν' : Nesting Name Γ'}, (∀ (e : Scope.Entry) (x : Var Γ' e), ν' x = .plain) →
        e.nest (fun D => if D ∈ [Lifting.name F S] then some D else none) @ν' = .plain) →
      ∀ {ν' : Nesting Name Γ'}, (∀ (e : Scope.Entry) (x : Var Γ' e), ν' x = .plain) →
        A'.nest (fun D => if D ∈ [Lifting.name F S] then some D else none) @ν' = .plain
  | _, _, _, _, _, _, _, _, .var (y := y) _ _, _, _, _, _, _, _, _, hν' => hν' _ y
  | _, _, _, _, _, _, _, _, .block _, hn, _, _, _, _, _, _, _ => nomatch hn
  | _, _, _, _, _, _, _, _, .inst (D := D) (S := S') _ _ _ _ _ has _ _ _, hn, _, hν, hA₁, hA₂, he,
      _, hν' => by
    subst hn
    have hDn : D ∉ names := fun hD => by simp [Term.nest, hD] at hA₁
    have hDN : D ∉ [Lifting.name F S] := fun hD => by simp [Term.nest, hD] at hA₂
    have hL : Lifting.name D S' ∉ [Lifting.name F S] := fun h =>
      hDn ((Lifting.name_inj (List.mem_singleton.1 h)).1 ▸ hF)
    simp only [Term.nest, hDn, hDN, ↓reduceIte] at hA₁ hA₂
    simp only [Term.nest, hL, ↓reduceIte]
    unfold Nest.ofArgs
    unfold InstanceArgs.nest
    split
    · rfl
    · rename_i hne
      refine absurd ?_ hne
      rw [List.all_cons, Bool.and_eq_true]
      exact ⟨congrArg Nest.isPlain (he (Nesting.liftN_plain 0 hν')),
        InstanceArgs.Lifts.nest_eq_plain hF S has rfl hν (Nest.ofArgs_eq_plain hA₁)
          (Nest.ofArgs_eq_plain hA₂) hν'⟩

theorem InstanceArgs.Lifts.nest_eq_plain {sig : Signature} {v : Lifting.Variables}
    {names : List Name} {F : Name} (hF : F ∈ names) (S : List Nat) :
    {Γ' Γ : Scope} → {ρ : Lifting k Γ' Γ} → {ns : List (Nest Name)} → {Δ : Scope} →
      {as : InstanceArgs k Γ Δ} → {S' : List Nat} → {ms : List (Lifting.Result k)} →
      {Δ' : Scope} → {as' : InstanceArgs k Γ' Δ'} → InstanceArgs.Lifts sig v ρ ns as S' ms as' →
      ns = [] → {ν : Nesting Name Γ} → (∀ (e : Scope.Entry) (x : Var Γ e), ν x = .plain) →
      (as.nest (fun D => if D ∈ names then some D else none) @ν).all Nest.isPlain = true →
      (as.nest (fun D => if D ∈ [Lifting.name F S] then some D else none) @ν).all
        Nest.isPlain = true →
      ∀ {ν' : Nesting Name Γ'}, (∀ (e : Scope.Entry) (x : Var Γ' e), ν' x = .plain) →
        (as'.nest (fun D => if D ∈ [Lifting.name F S] then some D else none) @ν').all
          Nest.isPlain = true
  | _, _, _, _, _, _, _, _, _, _, .nil, _, _, _, _, _, _, _ => rfl
  | _, _, _, _, _, _, _, _, _, _, .lifted (B := B) has hB, hns, _, hν, h₁, h₂, _, hν' => by
    subst hns
    unfold InstanceArgs.nest at h₁ h₂
    rw [List.all_cons, Bool.and_eq_true] at h₁ h₂
    unfold InstanceArgs.nest InstanceArgs.nest
    rw [List.all_cons, List.all_cons, Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨Nest.isPlain_iff.2 (Term.nest_cast_eq_plain _ _ _
        (fun hν'' => Term.Lifts.nest_eq_plain hF S hB rfl (Nesting.liftN_plain _ hν)
          (Nest.isPlain_iff.1 h₁.1) (Nest.isPlain_iff.1 h₂.1) (fun hν₀ => hν₀ _ .zero) hν'')
        (Nesting.liftN_plain _ hν')), ?_,
      InstanceArgs.Lifts.nest_eq_plain hF S has rfl hν h₁.2 h₂.2 hν'⟩
    rw [Term.nest_rename_plain _ _ (Nesting.liftN_plain _ hν) (Nesting.liftN_plain _ hν')]
    exact h₂.1
  | _, _, _, _, _, _, _, _, _, _, .absent (B := B) has _ _, hns, _, hν, h₁, h₂, _, hν' => by
    subst hns
    unfold InstanceArgs.nest at h₁ h₂
    rw [List.all_cons, Bool.and_eq_true] at h₁ h₂
    unfold InstanceArgs.nest
    rw [List.all_cons, Bool.and_eq_true]
    refine ⟨?_, InstanceArgs.Lifts.nest_eq_plain hF S has rfl hν h₁.2 h₂.2 hν'⟩
    rw [Term.nest_rename_plain _ _ (Nesting.liftN_plain _ hν) (Nesting.liftN_plain _ hν')]
    exact h₂.1

end

/-! ## Nesting of a Lifting

The destructors of a lifting are neither recursive nor nested when those of the type lifted are not
and their results do not hold the lifting. -/

theorem Term.blockNest_cast {Γ : Scope} (names : List Name) {n m : Nat} (h : n = m)
    (B : Term k (Γ.extend n)) : (h ▸ B).blockNest names = B.blockNest names := by
  subst h
  rfl

theorem Destructors.Lifts.plain {Γ₀ : Scope} {sig : Signature} {v : Lifting.Variables}
    {κ : Universe k}
    {o : Name → (ps : List Parameter) → Term k (Γ₀.extend ps.length)}
    (ho : ∀ d ps, Term.Neutral ps.length (o d ps)) {names : List Name} {F : Name} (hF : F ∈ names)
    (S : List Nat) :
    {Γ' : Scope} → {ρ : Lifting k Γ' Γ₀} → {Ξ : Scope} → {θ : Subst k Γ₀ Ξ} → {ns : List Name} →
      {ds : Destructors k Ξ ns} → {ns' : List Name} → {ds' : Destructors k Γ' ns'} →
      Destructors.Lifts sig v κ o ρ @θ ds ds' → Subst.Neutral θ → ds.Plain names →
      ds.Plain [Lifting.name F S] → ds'.Plain [Lifting.name F S]
  | _, _, _, _, _, _, _, _, .nil, _, _, _ => fun _ hν => nomatch hν
  | _, _, _, _, _, _, _, _, .lifted (θ := θ) (B := B) hB _ h, hθ, hds, hdsN => by
    refine fun ν hν => ?_
    rcases List.mem_cons.1 hν with rfl | hν
    · rw [Term.blockNest_cast]
      have hp : ∀ {N : List Name}, B.blockNest N = .plain →
          (B.subst (Subst.liftN _ θ)).nest (fun D => if D ∈ N then some D else none)
            Nesting.plain = .plain := fun hB' =>
        (Term.nest_subst_neutral _ (hθ.liftN _) (fun _ _ => rfl) (fun _ _ => rfl) B).trans hB'
      exact Term.Lifts.nest_eq_plain hF S hB rfl (fun _ _ => rfl) (hp hds.cons_inv.1)
        (hp hdsN.cons_inv.1) (fun hν' => ((ho _ _).rename _).nest_eq_plain _ hν') fun _ _ => rfl
    · exact Destructors.Lifts.plain ho hF S h (hθ.snoc (ho _ _)) hds.cons_inv.2 hdsN.cons_inv.2 ν hν
  | _, _, _, _, _, _, _, _, .absent _ h, hθ, hds, hdsN =>
    Destructors.Lifts.plain ho hF S h (hθ.snoc (ho _ _)) hds.cons_inv.2 hdsN.cons_inv.2

theorem Destructors.Plain.substLevels {k' : Nat} {names : List Name} (ls' : Fin k → Level k') :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors k Γ ns} → ds.Plain names →
      (ds.substLevels ls').Plain names
  | _, _, .nil, _ => fun _ hν => nomatch hν
  | _, _, .cons _ _ _ _ B _ _ ds, h => fun ν hν => by
    rw [Destructors.substLevels] at hν
    rcases List.mem_cons.1 hν with rfl | hν
    · exact (Term.nest_substLevels _ ls' B).trans h.cons_inv.1
    · exact Destructors.Plain.substLevels ls' h.cons_inv.2 ν hν

/-- The lifting of a codata type `F` whose destructors are neither recursive nor nested, and whose
results do not hold this lifting, has no destructor that is recursive or nested. -/
theorem TypeDeclaration.Lifts.plain {sig : Signature} {decl : TypeDeclaration} {F : Name}
    {S : List Nat} {ns : List Name}
    {body : decl.LiftingBody S ns}
    (h : decl.Lifts sig F S body) (I : Instance (decl.sorts + 1) (decl.liftingGrades S))
    (hF : ∀ T ∈ decl.codataTypes, T.name = F → (T.body I.lifted).Plain decl.names)
    (hFL : ∀ T ∈ decl.codataTypes, T.name = F → (T.body I.lifted).Plain [Lifting.name F S]) :
    (body I).Plain [Lifting.name F S] := by
  obtain ⟨T, hT, hn, hb⟩ := h
  exact Destructors.Lifts.plain (fun _ _ => .obs ..)
    (hn ▸ TypeDeclaration.codata_name_mem_names hT : F ∈ decl.names) S (hb I)
    (InstanceArgs.identity_rename_neutral _) ((hF T hT hn).substLevels _)
    ((hFL T hT hn).substLevels _)

end Sic.Core
