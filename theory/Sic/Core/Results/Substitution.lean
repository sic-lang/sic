module

public import Sic.Core.Lifting.Substitution
public import Sic.Core.Results
import Sic.Core.Results.Extension
import Sic.Core.Substitution.Levels

/-!
# Substitution of the Recursive Results

This module states that the recursive results of fields, their types and their terms, substituted,
are those of the fields substituted: the lifting of the block of a recursor lifts no variable, so
that a substitution only changes the arguments that the types of the fields keep, the instances of
the types of the block and their motives.
They are those of the fields at instantiated levels in the same way, once levels replace their level
variables.
The recursive results of the fields of a constructor follow: the types of its fields, at the
arguments of an instance substituted, are these types substituted under the fields.

ADE have no declared types, and no recursive results of this form.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {k : Nat} {sig : Signature} {v : Lifting.Variables}

/-! ## Block of a Recursor

The lifting of the block of a recursor lifts no variable, so that a substitution commutes with it.
-/

theorem Lifting.ofMotives_substitutes {Γ Δ Ξ : Scope} (θ : Subst k Γ Δ) (names : List Name)
    (qs : List Quality) (ls : List (Level k)) (ps : List Grade) {n : Nat}
    (Θ : Telescope k Δ (List.replicate n ⟨.zero, .zero⟩)) (as : InstanceArgs k Δ (Ξ.extend n))
    (l : Level k) (χ : Grade) (Cs : Motives k Δ) :
    Lifting.Substitutes θ θ (Lifting.ofMotives names qs ls ps Θ as l χ Cs)
      (Lifting.ofMotives names qs ls ps (Θ.subst θ) (as.subst θ) l χ (Cs.subst θ)) where
  ren := fun x => (Term.rename_id_of (Ren.liftN_id_of _ fun _ => rfl) (θ x)).symm
  motive := fun _ => rfl
  motive' := fun _ => rfl
  block := fun D => by
    unfold Lifting.ofMotives
    by_cases hD : D ∈ names
    · simp only [hD, ↓reduceIte]
      cases hC : Cs.get (names.idxOf D) with
      | none =>
        cases hC' : (Cs.subst θ).get (names.idxOf D) with
        | none => rfl
        | some a =>
          obtain ⟨C₀, hC₀, -⟩ := Motives.get_subst_inv θ hC'
          rw [hC] at hC₀
          cases hC₀
      | some a =>
        obtain ⟨n', C⟩ := a
        rw [Motives.get_subst θ hC]
        simp only
        split
        · rename_i hn
          subst hn
          simp only [Option.map_some]
          refine congrArg some (Lifting.BlockMotive.mk_congr _ _ _ rfl ?_ rfl)
          rw [Term.subst, InstanceArgs.boundVarying_subst]
        · rfl
    · simp only [hD, ↓reduceIte]
      rfl

/-- The lifting of the scope of the branches of a recursor substituted is the lifting of the
recursor substituted, under the parameters that vary. -/
theorem TypeDeclaration.motivesLifting_substitutes {Γ Δ : Scope} (θ : Subst k Γ Δ)
    (decl : TypeDeclaration) {qs : List Quality} {ls : List (Level k)} {ps : List Grade}
    (hI : decl.AsMany qs ls ps) (as : InstanceArgs k Δ decl.scope) (l : Level k) (χ : Grade)
    (Cs : Motives k Δ) :
    Lifting.Substitutes (Subst.liftN _ θ) (Subst.liftN _ θ)
      (decl.motivesLifting hI as l χ Cs)
      (decl.motivesLifting hI (as.subst θ) l χ (Cs.subst θ)) := by
  have h := Lifting.ofMotives_substitutes (Subst.liftN decl.varyingParams.length θ) decl.names qs
    ls ps (hI.varyingTelescope (as.boundVarying decl.varying))
    (as.boundVarying decl.varying) l χ (Cs.rename (Ren.weakenN _))
  rw [TypeDeclaration.varyingTelescope_subst, InstanceArgs.boundVarying_subst,
    Motives.subst_liftN_rename_weakenN] at h
  exact h

/-! ## Types of the Fields

The types of the fields, substituted, are the types of the fields substituted. -/

theorem Term.subst₀_liftN_rename_weakenN {Γ Δ : Scope} (n : Nat) (σ : Subst₀ k Γ Δ)
    (t : Term k Δ) :
    (t.rename (Ren.weakenN n)).subst₀ (Subst₀.liftN n σ) = (t.subst₀ σ).rename (Ren.weakenN n) :=
  (Term.subst₀_rename_of (fun _ => rfl) t).trans
    (Term.rename_subst₀_of (fun x => (Subst₀.liftN_weakenN n σ x).symm) t).symm

theorem Telescope.types_subst : {Γ Δ : Scope} → {ps : List Parameter} → (θ : Subst k Γ Δ) →
    (Θ : Telescope k Δ ps) → (Θ.subst θ).types = Θ.types.subst (Subst.liftN ps.length θ)
  | _, _, [], _, .nil => rfl
  | _, _, _ :: ps, θ, .cons _ _ A Θ => by
    show Terms.cons _ (Θ.subst (Subst.lift θ)).types = Terms.cons _ _
    rw [Telescope.types_subst (Subst.lift θ) Θ]
    exact congrArg (Terms.cons · _) (Term.subst_liftN_rename_weakenN (ps.length + 1) θ A).symm

theorem Telescope.types_subst₀ : {Γ Δ : Scope} → {ps : List Parameter} → (σ : Subst₀ k Γ Δ) →
    (Θ : Telescope k Δ ps) → (Θ.subst₀ σ).types = Θ.types.subst₀ (Subst₀.liftN ps.length σ)
  | _, _, [], _, .nil => rfl
  | _, _, _ :: ps, σ, .cons _ _ A Θ => by
    show Terms.cons _ (Θ.subst₀ (Subst₀.lift σ)).types = Terms.cons _ _
    rw [Telescope.types_subst₀ (Subst₀.lift σ) Θ]
    exact congrArg (Terms.cons · _) (Term.subst₀_liftN_rename_weakenN (ps.length + 1) σ A).symm

theorem Telescope.types_toSubst₀ : {Γ : Scope} → {ps : List Parameter} → (Θ : Telescope k Γ ps) →
    (ts : Args k Γ ps) → Θ.types.subst₀ ts.toSubst₀ = Θ.typesAt ts
  | _, [], .nil, .nil => rfl
  | _, p :: ps, .cons _ _ A Θ, .cons t ts => by
    have e₁ := Term.subst₀_rename_of (α := Ren.weakenN (ps.length + 1)) (σ' := Subst₀.id)
      (fun x => Args.toSubst₀_weakenN (Args.cons (p := p) t ts) x) A
    have e₂ : Terms.subst₀ (Δ := Scope.extend (.var :: _) ps.length)
        (Args.toSubst₀ (Args.cons (p := p) t ts))
        Θ.types = (Θ.subst₀ (Subst₀.single t)).typesAt ts := by
      rw [← Telescope.types_toSubst₀ (Θ.subst₀ (Subst₀.single t)) ts, Telescope.types_subst₀]
      exact (Terms.subst₀_subst₀_of (fun _ => rfl) Θ.types).symm
    exact (congrArg (Terms.cons · _) (e₁.trans (Term.subst₀_id A))).trans (congrArg _ e₂)

/-! ## Types of the Recursive Results

The types of the recursive results, substituted, are those of the fields substituted. -/

theorem Terms.ResultTypes.subst :
    {Δ' Δ : Scope} → {ρ : Lifting k Δ' Δ} → {ns : List (Nest Name)} → {ps : List Parameter} →
      {As xs : Terms k Δ} → {ps' : List Parameter} → {R : Telescope k Δ' ps'} → {πs : List Grade} →
      Terms.ResultTypes sig v ρ ns ps As xs R πs →
      ∀ {Γ' Γ : Scope} {θ : Subst k Γ Δ} {θ' : Subst k Γ' Δ'} {ρ' : Lifting k Γ' Γ},
        Lifting.Substitutes θ θ' ρ ρ' →
          Terms.ResultTypes sig v ρ' ns ps (As.subst θ) (xs.subst θ) (R.subst θ') πs
  | _, _, _, _, _, _, _, _, _, _, .nil, _, _, _, _, _, _ => .nil
  | _, _, _, _, _, _, _, _, _, _, .plain h, _, _, _, _, _, hs => by
    rw [Terms.subst, Terms.subst]
    exact .plain (h.subst hs)
  | _, _, _, _, _, _, _, _, _, _, .recursive (x := x) (b := b) hD h, _, _, θ, θ', _, hs => by
    rw [Terms.subst, Terms.subst, Telescope.subst, Term.motiveAt_subst,
      Args.subst_rename_comm_of hs.ren, ← InstanceArgs.varying_subst, hs.subst_rename₀ x]
    exact .recursive (b := b.subst θ θ') (by rw [hs.block, hD]; rfl) (h.subst hs.weaken)
  | _, _, _, _, _, _, _, _, _, _, .nested (x := x) hA h, _, _, _, _, _, hs => by
    have hA' := hA.subst hs
    rw [hs.subst_rename₀ x] at hA'
    rw [Terms.subst, Terms.subst, Telescope.subst]
    exact .nested hA' (h.subst hs.weaken)

/-! ## Terms of the Recursive Results

The terms of the recursive results, substituted, are those of the fields substituted. -/

theorem Term.subst_lift_liftN_rename_lift_weakenN {Γ Δ : Scope} (m p : Nat) (θ : Subst k Γ Δ)
    (t : Term k ((Δ.extend m).extend 1)) :
    (t.rename (Ren.liftN 1 (Ren.liftN m (Ren.weakenN p)))).subst
        (Subst.lift (Subst.liftN m (Subst.liftN p θ))) =
      (t.subst (Subst.lift (Subst.liftN m θ))).rename (Ren.liftN 1 (Ren.liftN m (Ren.weakenN p))) :=
  Term.subst_rename_comm_of
    (Subst.liftN_rename_comm_of 1 (Subst.liftN_rename_comm_of m fun x => Subst.liftN_weakenN p θ x))
    t

theorem InstanceArgs.liftingBound_subst {Γ Δ : Scope} (θ : Subst k Γ Δ) (decl : TypeDeclaration)
    (as : InstanceArgs k Δ decl.scope) :
    (as.liftingBound decl).subst (Subst.liftN _ θ) = (as.subst θ).liftingBound decl := by
  rw [InstanceArgs.liftingBound, InstanceArgs.liftingBound, ← InstanceArgs.boundVarying_subst,
    InstanceArgs.subst_rename_of (fun _ => rfl),
    InstanceArgs.rename_subst_of (fun x => (Subst.liftN_weakenTop θ _ x).symm)]

theorem InstanceArgs.liftingBound_substLevels {k' : Nat} {Γ : Scope} (ls' : Fin k → Level k')
    (decl : TypeDeclaration) (as : InstanceArgs k Γ decl.scope) :
    (as.liftingBound decl).substLevels ls' = (as.substLevels ls').liftingBound decl := by
  rw [InstanceArgs.liftingBound, InstanceArgs.liftingBound, InstanceArgs.substLevels_rename,
    InstanceArgs.boundVarying_substLevels]

theorem TypeDeclaration.liftingTop_subst {Γ Δ : Scope} (θ : Subst k Γ Δ) (decl : TypeDeclaration) :
    (decl.liftingTop (Γ := Δ)).subst (Subst.liftN _ θ) = decl.liftingTop (Γ := Γ) := by
  rw [TypeDeclaration.liftingTop, TypeDeclaration.liftingTop, Term.var₀, Term.subst,
    Subst.liftN_top]
  exact Var.eta_instantiate (Var.top _) _

theorem Term.NestedResult.subst {nv : Nat} :
    {Δ : Scope} → {ρ : Lifting k Δ Δ} →
      {φ : Name → Term k ((Δ.extend (List.replicate nv (⟨.zero, .zero⟩ : Parameter)).length).extend
        1)} → {n : Nest Name} →
      {A t e : Term k Δ} → Term.NestedResult sig v ρ φ n A t e →
      ∀ {Γ : Scope} {θ : Subst k Γ Δ} {ρ' : Lifting k Γ Γ}, Lifting.Substitutes θ θ ρ ρ' →
        Term.NestedResult sig v ρ' (fun E => (φ E).subst (Subst.lift (Subst.liftN _ θ))) n
          (A.subst θ) (t.subst θ) (e.subst θ)
  | _, _, φ, _, _, _, _, .block (D := D) (b := b) hD, _, θ, _, hs => by
    rw [Term.subst, Term.motiveAt_subst, ← InstanceArgs.varying_subst]
    refine Term.NestedResult.block (b := b.subst θ θ) ?_
    rw [hs.block, hD]
    rfl
  | _, _, φ, _, _, _, _,
      .inst (decl := decl) (t := t) (D := D) (qs := qs) (ls := ls) (ps := ps) (as := as)
        (gs := gs) h hn hI hνs hasu has hvn hS hL hgl hgs hgt hgp,
      _, θ, _, hs => by
    rw [Term.subst, Term.subst]
    simp only [InstanceArgs.withVarying_subst, Args.snocVarying_subst, States.subst,
      Telescope.subst]
    rw [← InstanceArgs.varying_subst]
    refine Term.NestedResult.inst h hn hI hνs (by rw [InstanceArgs.uniform_subst, hasu])
      (has.subst hs) hvn hS hL ((DestructorBranches.length_subst θ gs).trans hgl) ?_ ?_ ?_
    · intro i d hi
      obtain ⟨p, q, ς, ps₁, Ξ, Θ, B, ψ, hd, g, hg⟩ := hgs i d hi
      exact ⟨p, q, ς, ps₁, Ξ, Θ, B, ψ, hd, _, DestructorBranches.get_subst θ hg⟩
    rotate_left
    · intro i d p q ς ps₁ Ξ Θ B ψ g' hi hd hB hg'
      obtain ⟨g, hg, rfl⟩ := DestructorBranches.get_subst_inv θ hg'
      obtain ⟨Δ₀, qs', ls', ps', bs, hR, rfl⟩ := hgp i d p q ς ps₁ Ξ Θ B ψ g hi hd hB hg
      have hR' := congrArg (fun u : Term k _ => u.subst
        (Subst.liftN ps₁.length (Subst.liftN (decl.varyingParams.length + 1) θ))) hR
      rw [Term.subst_subst_of (Subst.liftN_subst_of ps₁.length
          (hd.obsSubstOf_subst (Subst.liftN _ θ) D qs ls ps (as.liftingBound decl)
            decl.liftingTop)),
        InstanceArgs.liftingBound_subst, TypeDeclaration.liftingTop_subst] at hR'
      refine ⟨Δ₀, qs', ls', ps', _, hR', ?_⟩
      refine congrArg (Term.emptyPosition _ _ _) (congrArg (Term.inst _ _ _ _)
        (?_ : InstanceArgs.subst (Subst.liftN ps₁.length
          (Subst.liftN (decl.varyingParams.length + 1) θ)) _ = _))
      rw [InstanceArgs.withVarying_subst, Args.snocVarying_subst, ← InstanceArgs.varying_subst,
        InstanceArgs.subst_liftN_rename_weakenN, InstanceArgs.subst_liftN_rename_weakenN,
        Term.observation_subst, InstanceArgs.liftingBound_subst, TypeDeclaration.liftingTop_subst]
    · intro i d p q ς ps₁ Ξ Θ B ψ g' hi hd hB hg'
      obtain ⟨g, hg, rfl⟩ := DestructorBranches.get_subst_inv θ hg'
      have ih := (hgt i d p q ς ps₁ Ξ Θ B ψ g hi hd hB hg).subst
        ((hs.liftN (decl.varyingParams.length + 1)).liftN ps₁.length)
      rw [Term.observation_subst,
        Term.subst_subst_of (Subst.liftN_subst_of ps₁.length
          (hd.obsSubstOf_subst (Subst.liftN _ θ) D qs ls ps (as.liftingBound decl)
            decl.liftingTop)),
        InstanceArgs.liftingBound_subst, TypeDeclaration.liftingTop_subst] at ih
      erw [funext fun E => Term.subst_lift_liftN_rename_lift_weakenN _ ps₁.length
        (Subst.liftN (decl.varyingParams.length + 1) θ) ((φ E).rename _)] at ih
      erw [funext fun E => congrArg (Term.rename _) (Term.subst_lift_liftN_rename_lift_weakenN _
        (decl.varyingParams.length + 1) θ (φ E))] at ih
      exact ih

theorem Terms.ResultTerms.subst {Δ : Scope} {ρ : Lifting k Δ Δ} {nv : Nat}
    {φ : Name → Term k
      ((Δ.extend (List.replicate nv (⟨.zero, .zero⟩ : Parameter)).length).extend 1)}
    {Γ : Scope} {θ : Subst k Γ Δ} {ρ' : Lifting k Γ Γ}
    (hs : Lifting.Substitutes θ θ ρ ρ') :
    {ns : List (Nest Name)} → {ps : List Parameter} → {As ts : Terms k Δ} →
      {ps' : List Parameter} → {rs : Args k Δ ps'} → Terms.ResultTerms sig v ρ φ ns ps As ts rs →
        Terms.ResultTerms sig v ρ' (fun E => (φ E).subst (Subst.lift (Subst.liftN _ θ))) ns ps
          (As.subst θ) (ts.subst θ) (rs.subst θ)
  | _, _, _, _, _, _, .nil => .nil
  | _, _, _, _, _, _, .plain h => by
    rw [Terms.subst, Terms.subst]
    exact .plain (h.subst hs)
  | _, _, _, _, _, _, .recursive (D := D) h => by
    rw [Terms.subst, Terms.subst, Args.subst, Term.motiveAt_subst, Term.subst,
      ← InstanceArgs.varying_subst]
    exact .recursive (h.subst hs)
  | _, _, _, _, _, _, .nested he h => by
    rw [Terms.subst, Terms.subst, Args.subst]
    exact .nested (he.subst hs) (h.subst hs)

/-! ## Recursive Results of a Constructor

The recursive results of the fields of a constructor, substituted, are those of the fields at the
instance substituted. -/

section

variable {j g k' : Nat} {Ξ Δ Γ : Scope} {c : Constructor j g k' Ξ} {I : Instance j g}
  {names : List Name} {ls : Fin k' → Level k} {as : InstanceArgs k Δ Ξ} {ρ : Lifting k Δ Δ}
  {ps' : List Parameter} {θ : Subst k Γ Δ} {ρ' : Lifting k Γ Γ}

theorem Constructor.ResultTypes.subst {R : Telescope k (Δ.extend (c.params I).length) ps'}
    {πs : List Grade} (h : Constructor.ResultTypes sig v c I names ls as ρ R πs)
    (hs : Lifting.Substitutes θ θ ρ ρ') :
    Constructor.ResultTypes sig v c I names ls (as.subst θ) ρ'
      (R.subst (Subst.liftN (c.params I).length θ)) πs := by
  have h' := Terms.ResultTypes.subst h (hs.liftN (c.params I).length)
  rw [← Telescope.types_subst, Constructor.fieldsAt_subst, ← Args.terms_subst,
    Args.bound_subst] at h'
  exact h'

theorem Constructor.ResultTerms.subst {nv : Nat}
    {φ : Name → Term k
      ((Δ.extend (List.replicate nv (⟨.zero, .zero⟩ : Parameter)).length).extend 1)}
    {ts : Args k Δ (c.params I)} {rs : Args k Δ ps'}
    (h : Constructor.ResultTerms sig v c I names ls as ρ φ ts rs)
    (hs : Lifting.Substitutes θ θ ρ ρ') :
    Constructor.ResultTerms sig v c I names ls (as.subst θ) ρ'
      (fun E => (φ E).subst (Subst.lift (Subst.liftN _ θ))) (ts.subst θ) (rs.subst θ) := by
  have h' := Terms.ResultTerms.subst hs h
  rw [Telescope.typesAt_subst, Constructor.fieldsAt_subst, ← Args.terms_subst] at h'
  exact h'

end

/-! ## Instantiated Levels

The recursive results of fields at instantiated levels are those of the fields at these levels. -/

theorem Lifting.ofMotives_substLevels {k' : Nat} {Γ Δ : Scope} (ls' : Fin k → Level k')
    (names : List Name) (qs : List Quality) (ls : List (Level k)) (ps : List Grade) {n : Nat}
    (Θ : Telescope k Γ (List.replicate n ⟨.zero, .zero⟩)) (as : InstanceArgs k Γ (Δ.extend n))
    (l : Level k) (χ : Grade) (Cs : Motives k Γ) :
    (Lifting.ofMotives names qs ls ps Θ as l χ Cs).substLevels ls' =
      Lifting.ofMotives names qs (ls.map (Level.subst ls')) ps (Θ.substLevels ls')
        (as.substLevels ls') (l.subst ls') χ (Cs.substLevels ls') :=
  Lifting.ext_of (fun _ => rfl) (fun _ => rfl) fun D => by
    show Option.map _ ((Lifting.ofMotives names qs ls ps Θ as l χ Cs).block D) = _
    unfold Lifting.ofMotives
    by_cases hD : D ∈ names
    · simp only [hD, ↓reduceIte]
      cases hC : Cs.get (names.idxOf D) with
      | none =>
        cases hC' : (Cs.substLevels ls').get (names.idxOf D) with
        | none => rfl
        | some a =>
          obtain ⟨C₀, hC₀, -⟩ := Motives.get_substLevels ls' hC'
          rw [hC] at hC₀
          cases hC₀
      | some a =>
        obtain ⟨n', C⟩ := a
        rw [Motives.get_substLevels_of ls' hC]
        simp only
        split
        · rename_i hn
          subst hn
          simp only [Option.map_some]
          refine congrArg some (Lifting.BlockMotive.mk_congr _ _ _ rfl ?_ rfl)
          rw [Term.substLevels, InstanceArgs.boundVarying_substLevels]
        · rfl
    · simp only [hD, ↓reduceIte]
      rfl

/-- The lifting of the scope of the branches of a recursor at instantiated levels is the lifting of
the recursor at these levels. -/
theorem TypeDeclaration.motivesLifting_substLevels {k' : Nat} {Γ : Scope} (ls' : Fin k → Level k')
    (decl : TypeDeclaration) {qs : List Quality} {ls : List (Level k)} {ps : List Grade}
    (hI : decl.AsMany qs ls ps) (as : InstanceArgs k Γ decl.scope) (l : Level k) (χ : Grade)
    (Cs : Motives k Γ) :
    (decl.motivesLifting hI as l χ Cs).substLevels ls' =
      decl.motivesLifting (hI.substLevels ls') (as.substLevels ls') (l.subst ls') χ
        (Cs.substLevels ls') := by
  unfold TypeDeclaration.motivesLifting
  rw [Lifting.ofMotives_substLevels, TypeDeclaration.varyingTelescope_substLevels,
    InstanceArgs.boundVarying_substLevels, Motives.substLevels_rename,
    ← Level.getFin_map_subst ls' ls hI.levels]

theorem Telescope.types_substLevels {k' : Nat} (ls' : Fin k → Level k') :
    {Γ : Scope} → {ps : List Parameter} → (Θ : Telescope k Γ ps) →
      (Θ.substLevels ls').types = Θ.types.substLevels ls'
  | _, [], .nil => rfl
  | _, _ :: _, .cons _ _ A Θ => by
    show Terms.cons _ (Θ.substLevels ls').types = Terms.cons _ _
    rw [Telescope.types_substLevels ls' Θ, Term.substLevels_rename]
    rfl

theorem Terms.ResultTypes.substLevels {k' : Nat} (ls' : Fin k → Level k') :
    {Δ' Δ : Scope} → {ρ : Lifting k Δ' Δ} → {ns : List (Nest Name)} → {ps : List Parameter} →
      {As xs : Terms k Δ} → {ps' : List Parameter} → {R : Telescope k Δ' ps'} → {πs : List Grade} →
      Terms.ResultTypes sig v ρ ns ps As xs R πs →
        Terms.ResultTypes sig v (ρ.substLevels ls') ns ps (As.substLevels ls')
          (xs.substLevels ls') (R.substLevels ls') πs
  | _, _, _, _, _, _, _, _, _, _, .nil => .nil
  | _, _, _, _, _, _, _, _, _, _, .plain h => by
    rw [Terms.substLevels, Terms.substLevels]
    exact .plain (h.substLevels ls')
  | _, _, ρ, _, _, _, _, _, _, _, .recursive (D := D) (x := x) (b := b) hD h => by
    have ih := h.substLevels ls'
    rw [Lifting.substLevels_weaken] at ih
    rw [Terms.substLevels, Terms.substLevels, Telescope.substLevels, Term.motiveAt_substLevels,
      Args.substLevels_rename, ← InstanceArgs.varying_substLevels, Term.substLevels_rename]
    refine .recursive (b := b.substLevels ls') ?_ ih
    show (ρ.block D).map _ = _
    rw [hD]
    rfl
  | _, _, _, _, _, _, _, _, _, _, .nested hA h => by
    have hA' := hA.substLevels ls'
    rw [Term.substLevels_rename] at hA'
    have ih := h.substLevels ls'
    rw [Lifting.substLevels_weaken] at ih
    rw [Terms.substLevels, Terms.substLevels, Telescope.substLevels]
    exact .nested hA' ih

/-- The sort of a declaration at two instances with the same levels and grades is the same. -/
theorem TypeDeclaration.AsMany.sort_congr {decl : TypeDeclaration} {qs : List Quality}
    {ls ls' : List (Level k)} {ps ps' : List Grade} (hI : decl.AsMany qs ls ps)
    (hI' : decl.AsMany qs ls' ps') (hl : ls = ls') (hp : ps = ps') : hI.sort = hI'.sort := by
  subst hl hp
  rfl

theorem Term.NestedResult.substLevels {k' : Nat} (ls' : Fin k → Level k') {nv : Nat} :
    {Γ : Scope} → {ρ : Lifting k Γ Γ} →
      {φ : Name → Term k ((Γ.extend (List.replicate nv (⟨.zero, .zero⟩ : Parameter)).length).extend
        1)} → {n : Nest Name} →
      {A t e : Term k Γ} → Term.NestedResult sig v ρ φ n A t e →
        Term.NestedResult sig v (ρ.substLevels ls') (fun E => (φ E).substLevels ls') n
          (A.substLevels ls') (t.substLevels ls') (e.substLevels ls')
  | _, ρ, φ, _, _, t, _, .block (E := E) (b := b) hE => by
    rw [Term.substLevels, Term.motiveAt_substLevels, ← InstanceArgs.varying_substLevels]
    refine Term.NestedResult.block (b := b.substLevels ls') ?_
    show (ρ.block E).map _ = _
    rw [hE]
    rfl
  | _, _, φ, _, _, _, _,
      .inst (decl := decl) (t := t) (D := D) (qs := qs) (ls := ls) (ms := ms) (ps := ps)
        (as := as) (S := S) (as' := as') (ns := ns) (body := body) (gs := gs) h hn hI hνs hasu has
        hvn hS hL hgl hgs hgt hgp => by
    simp only [Term.substLevels, InstanceArgs.withVarying_substLevels,
      Args.snocVarying_substLevels, States.substLevels, Telescope.substLevels, List.map_append,
      List.map_nil]
    rw [← Lifting.Result.levels_substLevels ls' ms,
      ← Lifting.Variables.grades_substLevels v ps ls' ms, ← InstanceArgs.varying_substLevels]
    refine Term.NestedResult.inst h hn (hI.substLevels ls') hνs
      (by rw [InstanceArgs.uniform_substLevels, hasu]) (has.substLevels ls') hvn
      hS hL ((DestructorBranches.length_substLevels ls' gs).trans hgl) ?_ ?_ ?_
    · intro i d hi
      obtain ⟨p, q, ς, ps₁, Ξ, Θ, B, ψ, hd, g, hg⟩ := hgs i d hi
      exact ⟨p, q, ς, ps₁, Ξ, Θ, B, ψ, hd, _, DestructorBranches.get_substLevels_of ls' hg⟩
    rotate_left
    · intro i d p q ς ps₁ Ξ Θ B ψ g' hi hd hB hg'
      obtain ⟨g, hg, rfl⟩ := DestructorBranches.get_substLevels ls' hg'
      obtain ⟨Δ₀, qs', ls₀, ps', bs, hR, rfl⟩ := hgp i d p q ς ps₁ Ξ Θ B ψ g hi hd hB hg
      have ho {a : Scope.Entry} (x : Var Ξ a) := hd.obsSubstOf_substLevels ls' D qs ls ps
        (as.liftingBound decl) decl.liftingTop x
      have hR' := congrArg (fun u : Term k _ => u.substLevels ls') hR
      rw [Term.substLevels_subst_of (Subst.liftN_substLevels_of _ ho),
        Term.substLevels_substLevels_getFin, InstanceArgs.liftingBound_substLevels] at hR'
      refine ⟨Δ₀, qs', ls₀.map (Level.subst ls'), ps', _, hR', ?_⟩
      have hκ : (hI.lifted D ns body v has.length_eq).sort.substLevels ls' =
          ((hI.substLevels ls').lifted D ns body v (has.substLevels ls').length_eq).sort := by
        rw [TypeDeclaration.AsMany.sort_substLevels]
        exact TypeDeclaration.AsMany.sort_congr _ _
          (by rw [List.map_append, Lifting.Result.levels_substLevels])
          (Lifting.Variables.grades_substLevels v ps ls' ms).symm
      refine (Term.emptyPosition_substLevels ls' _ _ _ _).trans ?_
      rw [hκ]
      have key : InstanceArgs.substLevels ls'
          (((as'.rename (Ren.weakenN (decl.varyingParams.length + 1))).rename
              (Ren.weakenN ps₁.length)).withVarying ((bs.varying decl.varying).snocVarying
            (decl.liftingTop.observation D qs ls ps (as.liftingBound decl) d ps₁))) =
          (((as'.substLevels ls').rename (Ren.weakenN (decl.varyingParams.length + 1))).rename
              (Ren.weakenN ps₁.length)).withVarying (((bs.substLevels ls').varying
            decl.varying).snocVarying (decl.liftingTop.observation D qs (ls.map (Level.subst ls'))
              ps ((as.substLevels ls').liftingBound decl) d ps₁)) := by
        rw [InstanceArgs.withVarying_substLevels, Args.snocVarying_substLevels,
          InstanceArgs.substLevels_rename, InstanceArgs.substLevels_rename,
          Term.observation_substLevels, InstanceArgs.liftingBound_substLevels,
          ← InstanceArgs.varying_substLevels]
        rfl
      refine (congrArg (Term.emptyPosition _ _ _) (congrArg (Term.inst _ _ _ _) key)).trans ?_
      rw [List.map_append, ← Lifting.Result.levels_substLevels ls' ms,
        ← Lifting.Variables.grades_substLevels v ps ls' ms]
    · intro i d p q ς ps₁ Ξ Θ B ψ g' hi hd hB hg'
      obtain ⟨g, hg, rfl⟩ := DestructorBranches.get_substLevels ls' hg'
      have ho {a : Scope.Entry} (x : Var Ξ a) := hd.obsSubstOf_substLevels ls' D qs ls ps
        (as.liftingBound decl) decl.liftingTop x
      have ih := (hgt i d p q ς ps₁ Ξ Θ B ψ g hi hd hB hg).substLevels ls'
      rw [Lifting.substLevels_liftN, Lifting.substLevels_liftN, Term.observation_substLevels,
        Term.substLevels_subst_of (Subst.liftN_substLevels_of _ ho),
        Term.substLevels_substLevels_getFin, InstanceArgs.liftingBound_substLevels] at ih
      simp only [Term.substLevels_rename] at ih
      exact ih

theorem Terms.ResultTerms.substLevels {k' : Nat} (ls' : Fin k → Level k') {Γ : Scope}
    {ρ : Lifting k Γ Γ} {nv : Nat}
    {φ : Name → Term k ((Γ.extend (List.replicate nv (⟨.zero, .zero⟩ : Parameter)).length).extend
      1)} :
    {ns : List (Nest Name)} → {ps : List Parameter} → {As ts : Terms k Γ} →
      {ps' : List Parameter} → {rs : Args k Γ ps'} → Terms.ResultTerms sig v ρ φ ns ps As ts rs →
        Terms.ResultTerms sig v (ρ.substLevels ls') (fun E => (φ E).substLevels ls') ns ps
          (As.substLevels ls') (ts.substLevels ls') (rs.substLevels ls')
  | _, _, _, _, _, _, .nil => .nil
  | _, _, _, _, _, _, .plain h => by
    rw [Terms.substLevels, Terms.substLevels]
    exact .plain (h.substLevels ls')
  | _, _, _, .cons t _, _, _, .recursive (D := D) h => by
    rw [Terms.substLevels, Terms.substLevels, Args.substLevels, Term.motiveAt_substLevels,
      Term.substLevels, ← InstanceArgs.varying_substLevels]
    exact .recursive (h.substLevels ls')
  | _, _, _, _, _, _, .nested he h => by
    rw [Terms.substLevels, Terms.substLevels, Args.substLevels]
    exact .nested (he.substLevels ls') (h.substLevels ls')

section

variable {j g k' k'' : Nat} {Δ Γ : Scope} {c : Constructor j g k' Δ} {I : Instance j g}
  {names : List Name} {ls : Fin k' → Level k} {as : InstanceArgs k Γ Δ} {ρ : Lifting k Γ Γ}
  {ps' : List Parameter}

theorem Constructor.ResultTypes.substLevels (ls' : Fin k → Level k'')
    {R : Telescope k (Γ.extend (c.params I).length) ps'} {πs : List Grade}
    (h : Constructor.ResultTypes sig v c I names ls as ρ R πs) :
    Constructor.ResultTypes sig v c I names (fun i => (ls i).subst ls') (as.substLevels ls')
      (ρ.substLevels ls') (R.substLevels ls') πs := by
  have h' := Terms.ResultTypes.substLevels ls' h
  rw [Lifting.substLevels_liftN, ← Telescope.types_substLevels, Constructor.fieldsAt_substLevels,
    ← Args.terms_substLevels, Args.bound_substLevels] at h'
  exact h'

theorem Constructor.ResultTerms.substLevels (ls' : Fin k → Level k'') {nv : Nat}
    {φ : Name → Term k ((Γ.extend (List.replicate nv (⟨.zero, .zero⟩ : Parameter)).length).extend
      1)} {ts : Args k Γ (c.params I)} {rs : Args k Γ ps'}
    (h : Constructor.ResultTerms sig v c I names ls as ρ φ ts rs) :
    Constructor.ResultTerms sig v c I names (fun i => (ls i).subst ls') (as.substLevels ls')
      (ρ.substLevels ls') (fun E => (φ E).substLevels ls') (ts.substLevels ls')
      (rs.substLevels ls') := by
  have h' := Terms.ResultTerms.substLevels ls' h
  rw [Telescope.typesAt_substLevels, Constructor.fieldsAt_substLevels,
    ← Args.terms_substLevels] at h'
  exact h'

end

/-! ## Recursive Results of a Recursor

The recursive results that a recursor gives the branch that it runs are kept by the substitutions
and the instantiations of the levels of the recursor. -/

section

variable {j g k' k'' : Nat} {Ξ Δ Γ : Scope} {nv : Nat} {c : Constructor j g k' (Ξ.extend nv)}
  {I : Instance j g} {names : List Name} {qs : List Quality} {ls : List (Level k)}
  {gs : List Grade} {Θ : Telescope k Δ (List.replicate nv ⟨.zero, .zero⟩)}
  {as : InstanceArgs k Δ (Ξ.extend nv)} {κ : Universe k} {Cs : Motives k Δ} {ps' : List Parameter}

theorem Constructor.ResultTerms.subst_recursorAt (θ : Subst k Γ Δ) {hl : ls.length = k'}
    {r ς χ : Grade} {us : Branches k Δ} {ts : Args k Δ (c.params I)} {rs : Args k Δ ps'}
    (h : Constructor.ResultTerms sig v c I names (ls.getFin hl) as
      (Lifting.ofMotives names qs ls gs Θ as κ.level χ Cs)
      (Term.recursorAt r ς χ qs ls gs as κ Cs us) ts rs) :
    Constructor.ResultTerms sig v c I names (ls.getFin hl) (as.subst θ)
      (Lifting.ofMotives names qs ls gs (Θ.subst θ) (as.subst θ) κ.level χ (Cs.subst θ))
      (Term.recursorAt r ς χ qs ls gs (as.subst θ) κ (Cs.subst θ) (us.subst θ)) (ts.subst θ)
      (rs.subst θ) := by
  have h' := h.subst (Lifting.ofMotives_substitutes θ names qs ls gs Θ as κ.level χ Cs)
  erw [funext fun E => Term.recursorAt_subst θ r ς χ qs ls gs as κ Cs us E] at h'
  exact h'

theorem Constructor.ResultTypes.substLevels_ofMotives (ls' : Fin k → Level k'')
    {hl : ls.length = k'} {χ : Grade} {Θ' : Telescope k Γ (List.replicate nv ⟨.zero, .zero⟩)}
    {as' : InstanceArgs k Γ (Ξ.extend nv)} {Cs' : Motives k Γ} {ps₀ : List Parameter}
    {R : Telescope k (Γ.extend (c.params I).length) ps₀} {as₀ : InstanceArgs k Γ (Ξ.extend nv)}
    {πs : List Grade}
    (h : Constructor.ResultTypes sig v c I names (ls.getFin hl) as₀
      (Lifting.ofMotives names qs ls gs Θ' as' κ.level χ Cs') R πs) :
    Constructor.ResultTypes sig v c I names
      ((ls.map (Level.subst ls')).getFin ((List.length_map _).trans hl)) (as₀.substLevels ls')
      (Lifting.ofMotives names qs (ls.map (Level.subst ls')) gs (Θ'.substLevels ls')
        (as'.substLevels ls') (κ.substLevels ls').level χ (Cs'.substLevels ls'))
      (R.substLevels ls') πs := by
  have h' := h.substLevels ls'
  rw [Lifting.ofMotives_substLevels, ← Level.getFin_map_subst ls' ls hl] at h'
  exact h'

theorem Constructor.ResultTerms.substLevels_recursorAt (ls' : Fin k → Level k'')
    {hl : ls.length = k'} {r ς χ : Grade} {us : Branches k Δ} {ts : Args k Δ (c.params I)}
    {rs : Args k Δ ps'}
    (h : Constructor.ResultTerms sig v c I names (ls.getFin hl) as
      (Lifting.ofMotives names qs ls gs Θ as κ.level χ Cs)
      (Term.recursorAt r ς χ qs ls gs as κ Cs us) ts rs) :
    Constructor.ResultTerms sig v c I names
      ((ls.map (Level.subst ls')).getFin ((List.length_map _).trans hl)) (as.substLevels ls')
      (Lifting.ofMotives names qs (ls.map (Level.subst ls')) gs (Θ.substLevels ls')
        (as.substLevels ls') (κ.substLevels ls').level χ (Cs.substLevels ls'))
      (Term.recursorAt r ς χ qs (ls.map (Level.subst ls')) gs (as.substLevels ls')
        (κ.substLevels ls') (Cs.substLevels ls') (us.substLevels ls'))
      (ts.substLevels ls') (rs.substLevels ls') := by
  have h' := h.substLevels ls'
  rw [Lifting.ofMotives_substLevels, ← Level.getFin_map_subst ls' ls hl,
    funext fun E => Term.recursorAt_substLevels ls' r ς χ qs ls gs as κ Cs us E] at h'
  exact h'

end

theorem Constructor.ResultTypes.substLevels_motivesLifting {sig sig' : Signature}
    {v : Lifting.Variables} {decl : TypeDeclaration} {k k'' : Nat} {Γ : Scope}
    {qs : List Quality} {ls : List (Level k)} {ps : List Grade}
    {hI : decl.AsMany qs ls ps}
    {as : InstanceArgs k Γ decl.scope} {κ : Universe k} {χ : Grade} {Cs : Motives k Γ}
    {con : Constructor decl.sorts decl.grades decl.levels decl.scope}
    {R : Telescope k ((Γ.extend decl.varyingParams.length).extend (con.params hI.inst).length)
      (con.nestResultParams hI.inst decl.names)} {πs : List Grade}
    (hs : ∀ decl, Entry.typeDeclaration decl ∈ sig → Entry.typeDeclaration decl ∈ sig')
    (ls' : Fin k → Level k'')
    (h : Constructor.ResultTypes sig v con hI.inst decl.names hI.levelSubst
      (as.boundVarying decl.varying)
      (decl.motivesLifting hI as κ.level χ Cs) R πs) :
    Constructor.ResultTypes sig' v con hI.inst decl.names
      (hI.substLevels ls').levelSubst ((as.substLevels ls').boundVarying decl.varying)
      (decl.motivesLifting (hI.substLevels ls') (as.substLevels ls') (κ.substLevels ls').level χ
        (Cs.substLevels ls'))
      (R.substLevels ls') πs := by
  have h' := Terms.ResultTypes.ofTypeDeclarations hs (h.substLevels ls')
  rw [TypeDeclaration.motivesLifting_substLevels, ← Level.getFin_map_subst ls' ls hI.levels] at h'
  rw [← InstanceArgs.boundVarying_substLevels]
  exact h'

theorem Constructor.ResultTypes.forall_substLevels_ofTypeDeclarations {sig sig' : Signature}
    {v : Lifting.Variables} {decl : TypeDeclaration} {k k'' : Nat} {Γ : Scope}
    {qs : List Quality} {ls : List (Level k)} {ps : List Grade}
    {hI : decl.AsMany qs ls ps}
    {as : InstanceArgs k Γ decl.scope} {κ : Universe k} {χ : Grade} {Cs : Motives k Γ}
    {Rs : (con : Constructor decl.sorts decl.grades decl.levels decl.scope) →
      Telescope k ((Γ.extend decl.varyingParams.length).extend (con.params hI.inst).length)
        (con.nestResultParams hI.inst decl.names)}
    (hs : ∀ decl, Entry.typeDeclaration decl ∈ sig → Entry.typeDeclaration decl ∈ sig')
    (ls' : Fin k → Level k'')
    (h : ∀ c : decl.DataCase,
      ∃ πs, Constructor.ResultTypes sig v c.con hI.inst decl.names hI.levelSubst
        (as.boundVarying decl.varying)
        (decl.motivesLifting hI as κ.level χ Cs) (Rs c.con) πs) :
    ∀ c : decl.DataCase,
      ∃ πs, Constructor.ResultTypes sig' v c.con hI.inst decl.names
        (hI.substLevels ls').levelSubst ((as.substLevels ls').boundVarying decl.varying)
        (decl.motivesLifting (hI.substLevels ls') (as.substLevels ls') (κ.substLevels ls').level χ
          (Cs.substLevels ls'))
        ((Rs c.con).substLevels ls') πs :=
  fun c => (h c).imp fun _ h => h.substLevels_motivesLifting hs ls'

/-! ## Contexts and Types of the Branches

The contexts of the motives and of the branches of a recursor, and the types of its branches,
substituted or at instantiated levels, are those at the arguments substituted or at the levels
instantiated. -/

namespace TypeDeclaration.AsMany

variable {k'' : Nat} {decl : TypeDeclaration} {qs : List Quality} {ls : List (Level k)}
  {ps : List Grade}

theorem motiveContext_substLevels {Γ : Scope} (hI : decl.AsMany qs ls ps)
    (ls' : Fin k → Level k'') (ctx : Context k Γ) (as : InstanceArgs k Γ decl.scope) (D : Name) :
    (hI.motiveContext ctx as D).substLevels ls' =
      (hI.substLevels ls').motiveContext (ctx.substLevels ls') (as.substLevels ls') D := by
  simp only [motiveContext, Context.substLevels, hI.typeAt_substLevels,
    Context.substLevels_append_varyingTelescope]
  rfl

theorem branchContext_substLevels {Γ : Scope} (hI : decl.AsMany qs ls ps)
    (ls' : Fin k → Level k'') (ctx : Context k Γ) (as : InstanceArgs k Γ decl.scope)
    (con : Constructor decl.sorts decl.grades decl.levels decl.scope)
    (R : Telescope k ((Γ.extend decl.varyingParams.length).extend (con.params hI.inst).length)
      (con.nestResultParams hI.inst decl.names)) :
    (hI.branchContext ctx as con R).substLevels ls' =
      (hI.substLevels ls').branchContext (ctx.substLevels ls') (as.substLevels ls') con
        (R.substLevels ls') := by
  rw [branchContext, branchContext, Context.substLevels_append, Context.substLevels_append,
    Context.substLevels_append_varyingTelescope, Constructor.fieldsAt_substLevels,
    InstanceArgs.boundVarying_substLevels, ← Level.getFin_map_subst ls' ls hI.levels]

theorem branchType_substLevels {Γ : Scope} (hI : decl.AsMany qs ls ps)
    (ls' : Fin k → Level k'') (C : Term k ((Γ.extend decl.varyingParams.length).extend 1))
    (as : InstanceArgs k Γ decl.scope) (c : decl.DataCase) :
    (hI.branchType C as c).substLevels ls' =
      (hI.substLevels ls').branchType (C.substLevels ls') (as.substLevels ls') c := by
  erw [branchType, branchType, Term.substLevels_rename, Term.atCtor_substLevels,
    InstanceArgs.boundVarying_substLevels]
  rfl

theorem branchType_subst {Γ Δ : Scope} (hI : decl.AsMany qs ls ps) (θ : Subst k Γ Δ)
    (C : Term k ((Δ.extend decl.varyingParams.length).extend 1))
    (as : InstanceArgs k Δ decl.scope) (c : decl.DataCase) :
    (hI.branchType C as c).subst
        (Subst.liftN _ (Subst.liftN _ (Subst.liftN decl.varyingParams.length θ))) =
      hI.branchType (C.subst (Subst.lift (Subst.liftN decl.varyingParams.length θ))) (as.subst θ)
        c := by
  erw [branchType, branchType, Term.subst_liftN_rename_weakenN, Term.atCtor_subst,
    InstanceArgs.boundVarying_subst]
  rfl

end TypeDeclaration.AsMany

end Sic.Core
