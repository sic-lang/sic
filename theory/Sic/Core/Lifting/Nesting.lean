module

public import Sic.Core.Lifting
public import Sic.Core.Lifting.Neutral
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
  | _, _, _, _, _, _, _, _, .proj ..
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

theorem Args.nest_rename_plain (mark : Name → Option α) {Γ Δ : Scope} (ρ : Ren Γ Δ)
    {ν : Nesting α Δ} {ν' : Nesting α Γ} (hν : ∀ (e : Scope.Entry) (x : Var Δ e), ν x = .plain)
    (hν' : ∀ (e : Scope.Entry) (x : Var Γ e), ν' x = .plain) :
    {ps : List Parameter} → (ts : Args k Δ ps) → (ts.rename ρ).nest mark @ν' = ts.nest mark @ν
  | [], .nil => rfl
  | _ :: _, .cons t ts => by
    simp only [Args.rename, Args.nest]
    rw [Term.nest_rename_plain mark ρ hν hν' t, Args.nest_rename_plain mark ρ hν hν' ts]

/-- An instance of a lifting has no position when the instance that it lifts has none, its
lifted argument has none, and its lifted uniform arguments have none whenever the uniform
arguments of the instance have none. -/
theorem Term.nest_inst_lifted_plain {names : List Name} {F : Name} (hF : F ∈ names)
    {S : List Nat} {Γ Γ' : Scope} {decl : TypeDeclaration} {D : Name} {S' : List Nat}
    {qs qs' : List Quality} {ls ls' : List (Level k)} {ps ps' : List Sic.Grading.Grade}
    {as : InstanceArgs k Γ decl.scope} {asu : InstanceArgs k Γ decl.uniformScope}
    (hasu : as.uniform decl.varying = asu) {Δ' : Scope} {as' : InstanceArgs k Γ' Δ'}
    (ρ : Ren Γ' Γ) {ν : Nesting Name Γ} {ν' : Nesting Name Γ'}
    (hν : ∀ (e : Scope.Entry) (x : Var Γ e), ν x = .plain)
    (hν' : ∀ (e : Scope.Entry) (x : Var Γ' e), ν' x = .plain) {u : Term k Γ'}
    (hu : u.nest (Nest.marks [Lifting.name F S] id) @ν' = .plain)
    (hA₁ : (Term.inst D qs ls ps as).nest (Nest.marks names id) @ν = .plain)
    (hA₂ : (Term.inst D qs ls ps as).nest (Nest.marks [Lifting.name F S] id) @ν = .plain)
    (has : (asu.nest (Nest.marks names id) @ν).all Nest.isPlain = true →
      (asu.nest (Nest.marks [Lifting.name F S] id) @ν).all Nest.isPlain = true →
        (as'.nest (Nest.marks [Lifting.name F S] id) @ν').all Nest.isPlain = true) :
    (Term.inst (Lifting.name D S') qs' ls' ps'
        (as'.withVarying (((as.varying decl.varying).rename ρ).snocVarying u))).nest
      (Nest.marks [Lifting.name F S] id) @ν' = .plain := by
  have hDn : D ∉ names := fun hD => by simp [Term.nest, Nest.marks, hD] at hA₁
  have hDN : D ∉ [Lifting.name F S] := fun hD => by simp [Term.nest, Nest.marks, hD] at hA₂
  have hL : Lifting.name D S' ∉ [Lifting.name F S] := fun h =>
    hDn ((Lifting.name_inj (List.mem_singleton.1 h)).1 ▸ hF)
  simp only [Term.nest, Nest.marks, hDn, hDN, ↓reduceIte] at hA₁ hA₂
  simp only [Term.nest, Nest.marks, hL, ↓reduceIte]
  have h₁ := Nest.all_isPlain_of_ofArgs hA₁
  have h₂ := Nest.all_isPlain_of_ofArgs hA₂
  rw [InstanceArgs.all_nest_split _ _ _ decl.varying, Bool.and_eq_true, hasu] at h₁ h₂
  refine Nest.isPlain_iff.1 ?_
  rw [Nest.isPlain_ofArgs, InstanceArgs.nest_withVarying, Args.nest_snocVarying,
    Args.nest_rename_plain _ _ hν hν']
  simp only [List.all_append, List.all_reverse, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true]
  exact ⟨⟨h₂.1, by simp [hu, Nest.isPlain]⟩, has h₁.2 h₂.2⟩

mutual

theorem Term.Lifts.nest_eq_plain {sig : Signature} {v : Lifting.Variables} {names : List Name}
    {F : Name} (hF : F ∈ names) (S : List Nat) :
    {Γ' Γ : Scope} → {ρ : Lifting k Γ' Γ} → {n : Nest Name} → {e : Term k Γ'} → {A : Term k Γ} →
      {A' : Term k Γ'} → {m : Lifting.Result k} → Term.Lifts sig v ρ n e A A' m → n = .plain →
      {ν : Nesting Name Γ} → (∀ (e : Scope.Entry) (x : Var Γ e), ν x = .plain) →
      A.nest (Nest.marks names id) @ν = .plain →
      A.nest (Nest.marks [Lifting.name F S] id) @ν = .plain →
      (∀ {ν' : Nesting Name Γ'}, (∀ (e : Scope.Entry) (x : Var Γ' e), ν' x = .plain) →
        e.nest (Nest.marks [Lifting.name F S] id) @ν' = .plain) →
      ∀ {ν' : Nesting Name Γ'}, (∀ (e : Scope.Entry) (x : Var Γ' e), ν' x = .plain) →
        A'.nest (Nest.marks [Lifting.name F S] id) @ν' = .plain
  | _, _, _, _, _, _, _, _, .var (y := y) _ _, _, _, _, _, _, _, _, hν' => hν' _ y
  | _, _, _, _, _, _, _, _, .block _, hn, _, _, _, _, _, _, _ => nomatch hn
  | _, _, _, _, _, _, _, _, .inst _ _ _ _ hνs hasu has _ _ _ _ _ _, hn, _, hν, hA₁, hA₂, he, _,
      hν' => by
    exact Term.nest_inst_lifted_plain hF hasu _ hν hν' (he hν') hA₁ hA₂ (fun h₁ h₂ =>
      InstanceArgs.Lifts.nest_eq_plain hF S has (hνs.symm.trans (by rw [hn]; exact List.drop_nil))
        hν h₁ h₂ hν')

theorem InstanceArgs.Lifts.nest_eq_plain {sig : Signature} {v : Lifting.Variables}
    {names : List Name} {F : Name} (hF : F ∈ names) (S : List Nat) :
    {Γ' Γ : Scope} → {ρ : Lifting k Γ' Γ} → {ns : List (Nest Name)} → {Δ : Scope} →
      {as : InstanceArgs k Γ Δ} → {S' : List Nat} → {ms : List (Lifting.Result k)} →
      {Δ' : Scope} → {as' : InstanceArgs k Γ' Δ'} → InstanceArgs.Lifts sig v ρ ns as S' ms as' →
      ns = [] → {ν : Nesting Name Γ} → (∀ (e : Scope.Entry) (x : Var Γ e), ν x = .plain) →
      (as.nest (Nest.marks names id) @ν).all Nest.isPlain = true →
      (as.nest (Nest.marks [Lifting.name F S] id) @ν).all
        Nest.isPlain = true →
      ∀ {ν' : Nesting Name Γ'}, (∀ (e : Scope.Entry) (x : Var Γ' e), ν' x = .plain) →
        (as'.nest (Nest.marks [Lifting.name F S] id) @ν').all
          Nest.isPlain = true
  | _, _, _, _, _, _, _, _, _, _, .nil, _, _, _, _, _, _, _ => rfl
  | _, _, _, _, _, _, _, _, _, _, .lifted (B := B) has hB, hns, _, hν, h₁, h₂, _, hν' => by
    unfold InstanceArgs.nest at h₁ h₂
    rw [List.all_cons, Bool.and_eq_true] at h₁ h₂
    unfold InstanceArgs.nest InstanceArgs.nest
    rw [List.all_cons, List.all_cons, Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨Nest.isPlain_iff.2 (Term.nest_cast_eq_plain _ _ _
        (fun hν'' => Term.Lifts.nest_eq_plain hF S hB (by rw [hns]; rfl) (Nesting.liftN_plain _ hν)
          (Nest.isPlain_iff.1 h₁.1) (Nest.isPlain_iff.1 h₂.1) (fun hν₀ => hν₀ _ .zero) hν'')
        (Nesting.liftN_plain _ hν')), ?_,
      InstanceArgs.Lifts.nest_eq_plain hF S has (by rw [hns]; rfl) hν h₁.2 h₂.2 hν'⟩
    rw [Term.nest_rename_plain _ _ (Nesting.liftN_plain _ hν) (Nesting.liftN_plain _ hν')]
    exact h₂.1
  | _, _, _, _, _, _, _, _, _, _, .absent (B := B) has _ _, hns, _, hν, h₁, h₂, _, hν' => by
    unfold InstanceArgs.nest at h₁ h₂
    rw [List.all_cons, Bool.and_eq_true] at h₁ h₂
    unfold InstanceArgs.nest
    rw [List.all_cons, Bool.and_eq_true]
    refine ⟨?_, InstanceArgs.Lifts.nest_eq_plain hF S has (by rw [hns]; rfl) hν h₁.2 h₂.2 hν'⟩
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

/-- The substitution of the observations before a destructor is neutral when the observations and
the substitution are. -/
theorem Destructors.Pos.obsSubst_neutral {k' : Nat} {Γ' : Scope} {d : Name} {p q ς : Grade}
    {ps : List Parameter} {o : Name → (ps' : List Parameter) → Term k (Γ'.extend ps'.length)}
    (ho : ∀ d ps, Term.Neutral ps.length (o d ps)) :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors k' Γ ns} → {Ξ : Scope} →
      {Θ : Telescope k' Ξ ps} → {B : Term k' (Ξ.extend ps.length)} →
      {ψ : ResultOwnership Grade ps.length} → (hd : Destructors.Pos d p q ς ds Ξ Θ B ψ) →
      {θ : Subst k Γ' Γ} → Subst.Neutral θ → Subst.Neutral (hd.obsSubst o θ)
  | _, _, _, _, _, _, _, .here, _, hθ => hθ
  | _, _, _, _, _, _, _, .there h, _, hθ => h.obsSubst_neutral ho (hθ.snoc (ho _ _))

theorem Destructors.Lifts.plain {Γ₀ : Scope} {sig : Signature} {v : Lifting.Variables}
    {κ : Universe k}
    {o : Name → (ps : List Parameter) → Term k (Γ₀.extend ps.length)}
    (ho : ∀ d ps, Term.Neutral ps.length (o d ps)) {names : List Name} {F : Name} (hF : F ∈ names)
    (S : List Nat) :
    {Γ' : Scope} → {ρ : Lifting k Γ' Γ₀} → {Ξ : Scope} → {θ : Subst k Γ₀ Ξ} → {ns : List Name} →
      {ds : Destructors k Ξ ns} → {ns' : List Name} → {ds' : Destructors k Γ' ns'} →
      Destructors.Lifts sig v κ names o ρ @θ ds ds' → Subst.Neutral θ → ds.Plain names →
      ds.Plain [Lifting.name F S] → ds'.Plain [Lifting.name F S]
  | _, _, _, _, _, _, _, _, .nil, _, _, _ => fun _ hν => nomatch hν
  | _, _, _, _, _, _, _, _, .lifted (θ := θ) (B := B) hB _ h, hθ, hds, hdsN => by
    refine fun ν hν => ?_
    rcases List.mem_cons.1 hν with rfl | hν
    · rw [Term.blockNest_cast]
      have hp : ∀ {N : List Name}, B.blockNest N = .plain →
          (B.subst (Subst.liftN _ θ)).nest (Nest.marks N id)
            Nesting.plain = .plain := fun hB' =>
        (Term.nest_subst_neutral _ (hθ.liftN _) (fun _ _ => rfl) (fun _ _ => rfl) B).trans hB'
      exact Term.Lifts.nest_eq_plain hF S hB hds.cons_inv.1 (fun _ _ => rfl) (hp hds.cons_inv.1)
        (hp hdsN.cons_inv.1) (fun hν' => ((ho _ _).rename _).nest_eq_plain _ hν') fun _ _ => rfl
    · exact Destructors.Lifts.plain ho hF S h (hθ.snoc (ho _ _)) hds.cons_inv.2 hdsN.cons_inv.2 ν hν
  | _, _, _, _, _, _, _, _, .absent _ _ h, hθ, hds, hdsN =>
    Destructors.Lifts.plain ho hF S h (hθ.snoc (ho _ _)) hds.cons_inv.2 hdsN.cons_inv.2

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
