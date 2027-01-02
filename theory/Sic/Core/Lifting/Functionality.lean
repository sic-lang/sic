module

public import Sic.Core.Lifting
public import Sic.Core.Positivity.Nesting
import Sic.Core.Lifting.Substitution
import Sic.Core.Positivity.Substitution
import Sic.Core.Substitution.Nesting
import Sic.Core.Syntax.Signature

/-!
# Functionality of the Liftings

This module states that, in a signature whose names are distinct, a type has one lifting at most, at
a term and at its nesting, of one level: each rule reads the form of the type and its nesting, the
signature has one declaration for a name, and an argument is either lifted or kept.
The destructors of the lifting of a codata type of such a signature are thus unique too, with their
names.
The factors are functions of the result of a destructor of a lifting too, in such a signature.

ADE have no declared types, and no liftings.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {k : Nat} {sig : Signature} {v : Lifting.Variables}

/-! ## Declarations of Liftings

The declaration of a lifting determines the names of its destructors and its body. -/

theorem TypeDeclaration.lifting_destructors {decl : TypeDeclaration} {F : Name} {S : List Nat}
    {ns₁ ns₂ : List Name}
    {body₁ : decl.LiftingBody S ns₁}
    {body₂ : decl.LiftingBody S ns₂}
    (h : decl.lifting F S ns₁ body₁ = decl.lifting F S ns₂ body₂) : ns₁ = ns₂ := by
  have h' : [ns₁] = [ns₂] :=
    congrArg (fun d : TypeDeclaration => d.codataTypes.map CodataType.destructors) h
  exact (List.cons.inj h').1

theorem TypeDeclaration.lifting_body {decl : TypeDeclaration} {F : Name} {S : List Nat}
    {ns : List Name}
    {body₁ body₂ : decl.LiftingBody S ns}
    (h : decl.lifting F S ns body₁ = decl.lifting F S ns body₂) : body₁ = body₂ := by
  unfold TypeDeclaration.lifting at h
  injection h with _ _ _ _ _ _ _ _ hb
  injection hb with hb
  injection hb with hb
  injection hb with _ _ _ hb

/-! ## Distinct Motives

A lifting of scopes gives distinct variables lifted distinct motives when it lifts the parameters of
a type declaration, and keeps this property under new entries. -/

theorem Var.level_heq {Γ : Scope} {e e' : Scope.Entry} {x : Var Γ e} {y : Var Γ e'} (h : e = e')
    (hxy : HEq x y) : x.level = y.level := by
  subst h
  cases hxy
  rfl

/-- The lifting `ρ` gives distinct variables lifted distinct motives, or the same result.
The RFC names the motive of each parameter, so that distinct parameters have distinct motives.
With de Bruijn indices, the factor of a motive, which reads the variable of the motive, needs this
condition. -/
def Lifting.DistinctMotives {Γ' Γ : Scope} (ρ : Lifting k Γ' Γ) : Prop :=
  ∀ ⦃a b : Scope.Entry⦄ ⦃x : Var Γ a⦄ ⦃x' : Var Γ b⦄ ⦃y : Var Γ' a.motive⦄
    ⦃y' : Var Γ' b.motive⦄ ⦃m m' : Lifting.Result k⦄,
    ρ.motive x = some (y, m) → ρ.motive x' = some (y', m') → y.level = y'.level → m = m'

theorem Lifting.DistinctMotives.lift {Γ' Γ : Scope} {e : Scope.Entry} {ρ : Lifting k Γ' Γ}
    (h : ρ.DistinctMotives) : (ρ.lift (e := e)).DistinctMotives := by
  intro a b x x' y y' m m' hx hx' hl
  cases x with
  | zero => cases hx
  | succ x =>
    cases x' with
    | zero => cases hx'
    | succ x' =>
      obtain ⟨⟨z, n⟩, hz, he⟩ := Option.map_eq_some_iff.1 hx
      obtain ⟨⟨z', n'⟩, hz', he'⟩ := Option.map_eq_some_iff.1 hx'
      cases he
      cases he'
      exact h hz hz' hl

theorem Lifting.DistinctMotives.weaken {Γ' Γ : Scope} {e : Scope.Entry} {ρ : Lifting k Γ' Γ}
    (h : ρ.DistinctMotives) : (ρ.weaken (e := e)).DistinctMotives := by
  intro a b x x' y y' m m' hx hx' hl
  obtain ⟨⟨z, n⟩, hz, he⟩ := Option.map_eq_some_iff.1 hx
  obtain ⟨⟨z', n'⟩, hz', he'⟩ := Option.map_eq_some_iff.1 hx'
  cases he
  cases he'
  exact h hz hz' hl

theorem Lifting.DistinctMotives.liftN {Γ' Γ : Scope} :
    (n : Nat) → {ρ : Lifting k Γ' Γ} → ρ.DistinctMotives → (ρ.liftN n).DistinctMotives
  | 0, _, h => h
  | n + 1, _, h => Lifting.DistinctMotives.liftN n h.lift

theorem Lifting.DistinctMotives.cons {Δ' Δ : Scope} {e : Scope.Entry} {ρ : Lifting k Δ' Δ}
    (m : Lifting.Result k) (h : ρ.DistinctMotives) :
    (b : Bool) → (Lifting.cons (e := e) m b ρ).DistinctMotives
  | false => h.lift
  | true => by
    intro a b x x' y y' n n' hx hx' hl
    cases x with
    | zero =>
      cases x' with
      | zero =>
        cases hx
        cases hx'
        rfl
      | succ x' =>
        obtain ⟨⟨z', _⟩, -, he'⟩ := Option.map_eq_some_iff.1 hx'
        cases hx
        cases he'
        exact absurd hl (Nat.ne_of_gt (Nat.lt_of_lt_of_le z'.level_lt (Nat.le_succ _)))
    | succ x =>
      cases x' with
      | zero =>
        obtain ⟨⟨z, _⟩, -, he⟩ := Option.map_eq_some_iff.1 hx
        cases hx'
        cases he
        exact absurd hl (Nat.ne_of_lt (Nat.lt_of_lt_of_le z.level_lt (Nat.le_succ _)))
      | succ x' =>
        obtain ⟨⟨z, _⟩, hz, he⟩ := Option.map_eq_some_iff.1 hx
        obtain ⟨⟨z', _⟩, hz', he'⟩ := Option.map_eq_some_iff.1 hx'
        cases he
        cases he'
        exact h hz hz' hl

theorem Lifting.base_distinctMotives (S : List Nat) (mv : Nat → Lifting.Result k) :
    (Δ : Scope) → (Lifting.base S mv Δ).DistinctMotives
  | [] => fun _ _ x => nomatch x
  | _ :: Δ => (Lifting.base_distinctMotives S mv Δ).cons _ _

theorem TypeDeclaration.liftingScope_distinctMotives (decl : TypeDeclaration) (D : Name)
    (S : List Nat) (I : Instance (decl.sorts + 1) (decl.liftingGrades S)) :
    (decl.liftingScope D S I).DistinctMotives :=
  (Lifting.base_distinctMotives S _ decl.uniformScope).liftN (decl.varying + 1)

/-! ## Names of a Lifting

The name of a lifting is a name of its declaration. -/

theorem TypeDeclaration.name_mem_lifting_names {decl : TypeDeclaration} {F : Name} {S : List Nat}
    {ns : List Name}
    {body : decl.LiftingBody S ns} :
    Lifting.name F S ∈ Entry.names (.typeDeclaration (decl.lifting F S ns body)) := by
  simp only [Entry.names, TypeDeclaration.lifting, TypeDeclaration.liftingType,
    TypeDeclaration.names]
  exact List.mem_singleton_self _

/-! ## Factors

The factor of the result of a destructor of a lifting is unique, in a signature whose names are
distinct: an instance of a lifting reads one list of destructors, whose factors are unique by
induction.
Without block, the factor that the lifting of a type gives is the factor of this type lifted: the
motive of a variable lifted reads its factor from the lifting of the scope, and the lifting of an
instance takes its factor as a premise. -/

mutual

/-- The uniqueness of the factor.
RFC: `\mathsf{unique}_{\mathsf{factor}}` -/
theorem Term.Factor.unique (hd : sig.Distinct) :
    {k : Nat} → {Γ' Γ : Scope} → {ρ : Lifting k Γ' Γ} → ρ.DistinctMotives → {B : Term k Γ'} →
      {π₁ π₂ : Grade} → Term.Factor sig ρ B π₁ → Term.Factor sig ρ B π₂ → π₁ = π₂
  | _, _, _, _, hρ, _, _, _, .var hx₁ ts₁, h₂ => by
    generalize hB : Term.var _ ts₁ = B at h₂
    cases h₂ with
    | var hx₂ _ =>
      injection hB with _ he hy
      exact congrArg Lifting.Result.factor (hρ hx₁ hx₂ (Var.level_heq he hy))
    | inst => cases hB
    | self => cases hB
  | _, _, _, _, _, _, _, _, .inst hb₁ hdecl₁ hD₁ h₁ hqp hds₁, h₂ => by
    generalize hB : Term.inst _ _ _ _ _ = B at h₂
    cases h₂ with
    | var => cases hB
    | inst _ hdecl₂ hD₂ h₂ _ hds₂ =>
      injection hB with _ _ hn hqs _ hps _
      obtain ⟨rfl, rfl⟩ := Lifting.name_inj hn
      subst hqs hps
      obtain rfl := Entry.typeDeclaration.inj (hd.entry_unique hdecl₁ hdecl₂ hD₁ hD₂)
      have he := Entry.typeDeclaration.inj
        (hd.entry_unique h₁ h₂ TypeDeclaration.name_mem_lifting_names
          TypeDeclaration.name_mem_lifting_names)
      obtain rfl := TypeDeclaration.lifting_destructors he
      obtain rfl := TypeDeclaration.lifting_body he
      rw [Destructors.Factor.unique hd (TypeDeclaration.liftingScope_distinctMotives _ _ _ _) hds₁
        hds₂]
    | self hb₂ =>
      injection hB with _ _ hn _ _ _ _
      obtain ⟨rfl, rfl⟩ := Lifting.name_inj hn
      exact nomatch hb₁.symm.trans hb₂
  | _, _, _, _, _, _, _, _, .self hb₁, h₂ => by
    generalize hB : Term.inst _ _ _ _ _ = B at h₂
    cases h₂ with
    | var => cases hB
    | inst hb₂ =>
      injection hB with _ _ hn _ _ _ _
      obtain ⟨rfl, rfl⟩ := Lifting.name_inj hn
      exact nomatch hb₁.symm.trans hb₂
    | self hb₂ =>
      injection hB with _ _ hn _ _ _ _
      obtain ⟨rfl, rfl⟩ := Lifting.name_inj hn
      cases hb₁.symm.trans hb₂
      rfl

theorem Destructors.Factor.unique (hd : sig.Distinct) :
    {k : Nat} → {Γ' Γ : Scope} → {ρ : Lifting k Γ' Γ} → ρ.DistinctMotives → {ns : List Name} →
      {ds : Destructors k Γ' ns} → {π₁ π₂ : Option Grade} → Destructors.Factor sig ρ ds π₁ →
        Destructors.Factor sig ρ ds π₂ → π₁ = π₂
  | _, _, _, _, _, _, _, _, _, .nil, .nil => rfl
  | _, _, _, _, hρ, _, _, _, _, .cons hB₁ hds₁, .cons hB₂ hds₂ => by
    rw [Term.Factor.unique hd (hρ.liftN _) hB₁ hB₂,
      Destructors.Factor.unique hd hρ.weaken hds₁ hds₂]

end

theorem Term.Factor.unique_inst (hd : sig.Distinct) {Γ₁ Γ₂ Γ' Δ : Scope}
    {ρ₁ : Lifting k Γ' Γ₁} {ρ₂ : Lifting k Γ' Γ₂} {D : Name} {qs : List Quality}
    {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ' Δ} {π₁ π₂ : Grade}
    (h₁ : Term.Factor sig ρ₁ (.inst D qs ls ps as) π₁)
    (h₂ : Term.Factor sig ρ₂ (.inst D qs ls ps as) π₂)
    (hb : ∀ E, (ρ₁.block E).map (·.factor) = (ρ₂.block E).map (·.factor)) : π₁ = π₂ :=
  Term.Factor.unique hd (ρ := { ρ₁ with motive := fun _ => none })
    (fun _ _ _ _ _ _ _ _ hx => nomatch hx) (h₁.inst_congr _ ls as fun _ => rfl)
    (h₂.inst_congr _ ls as hb)

/-- An instance of a lifting of a type that the lifting `ρ` does not lift has the factor that it has
under `ρ` without its block motives. -/
theorem Term.Factor.of_withoutBlocks {Γ' Γ Δ : Scope} {ρ : Lifting k Γ' Γ} {F : Name}
    {S : List Nat} {qs : List Quality} {ls : List (Level k)} {ps : List Grade}
    {as : InstanceArgs k Γ' Δ} {π : Grade}
    (h : Term.Factor sig ρ.withoutBlocks (.inst (Lifting.name F S) qs ls ps as) π)
    (hb : ρ.block F = none) : Term.Factor sig ρ (.inst (Lifting.name F S) qs ls ps as) π := by
  generalize hB : Term.inst (Lifting.name F S) qs ls ps as = B at h
  cases h with
  | var => cases hB
  | inst _ hdecl hD h hqp hds =>
    injection hB with _ _ hn hqs _ hps _
    obtain ⟨rfl, rfl⟩ := Lifting.name_inj hn
    subst hqs hps
    exact .inst hb hdecl hD h hqp hds
  | self hb₁ => cases hb₁

/-- The block motive of each type that the lifting `ρ` lifts is an instance of a lifting of this
type, as the lifting of a recursive codata type gives its own type. -/
def Lifting.SelfBlocks {Γ' Γ : Scope} (ρ : Lifting k Γ' Γ) : Prop :=
  ∀ D b, ρ.block D = some b → ∃ (S : List Nat) (qs : List Quality) (ls : List (Level k))
    (ps : List Grade) (Δ : Scope)
    (as : InstanceArgs k
      ((Γ'.extend (List.replicate b.varying (⟨.zero, .zero⟩ : Parameter)).length).extend 1) Δ),
    b.motive = .inst (Lifting.name D S) qs ls ps as

theorem Lifting.selfBlocks_of_none {Γ' Γ : Scope} {ρ : Lifting k Γ' Γ}
    (hρ : ∀ D, ρ.block D = none) : ρ.SelfBlocks := fun D _ h => by
  cases (hρ D).symm.trans h

theorem Lifting.SelfBlocks.lift {Γ' Γ : Scope} {e : Scope.Entry} {ρ : Lifting k Γ' Γ}
    (hρ : ρ.SelfBlocks) : (ρ.lift (e := e)).SelfBlocks := fun D _ h => by
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨S, qs, ls, ps, Δ, as, he⟩ := hρ D b hb
  refine ⟨S, qs, ls, ps, Δ, as.rename (Ren.liftN 1 (Ren.liftN _ Ren.weaken)), ?_⟩
  show b.motive.rename _ = _
  rw [he]
  rfl

theorem Lifting.SelfBlocks.weaken {Γ' Γ : Scope} {e : Scope.Entry} {ρ : Lifting k Γ' Γ}
    (hρ : ρ.SelfBlocks) : (ρ.weaken (e := e)).SelfBlocks := fun D _ h => by
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨S, qs, ls, ps, Δ, as, he⟩ := hρ D b hb
  refine ⟨S, qs, ls, ps, Δ, as.rename (Ren.liftN 1 (Ren.liftN _ Ren.weaken)), ?_⟩
  show b.motive.rename _ = _
  rw [he]
  rfl

theorem Lifting.SelfBlocks.liftN : (n : Nat) → {Γ' Γ : Scope} → {ρ : Lifting k Γ' Γ} →
    ρ.SelfBlocks → (ρ.liftN n).SelfBlocks
  | 0, _, _, _, h => h
  | n + 1, _, _, _, h => Lifting.SelfBlocks.liftN n h.lift

/-- An instance at arguments is an instance of the same type. -/
theorem Term.instantiate_inst {Γ : Scope} {N : Name} {qs : List Quality} {ls : List (Level k)}
    {ps' : List Grade} :
    {ps : List Parameter} → (bs : Args k Γ ps) → {Δ : Scope} →
      (as : InstanceArgs k (Γ.extend ps.length) Δ) → ∃ (Δ' : Scope) (as' : InstanceArgs k Γ Δ'),
        (Term.inst N qs ls ps' as).instantiate bs = .inst N qs ls ps' as'
  | [], .nil, _, as => ⟨_, as, rfl⟩
  | _ :: _, .cons _ ts, _, _ => Term.instantiate_inst ts _

/-- The block motive of a type at its arguments that vary and at a term, an instance of a lifting of
this type, has the factor of the block motive. -/
theorem Term.Factor.self_motiveAt {Γ' Γ Δ : Scope} {ρ : Lifting k Γ' Γ} {D : Name}
    {b : Lifting.BlockMotive k Γ' Γ} (hD : ρ.block D = some b) {S : List Nat}
    {qs : List Quality} {ls : List (Level k)} {ps : List Grade}
    {as : InstanceArgs k
      ((Γ'.extend (List.replicate b.varying (⟨.zero, .zero⟩ : Parameter)).length).extend 1) Δ}
    (bs : Args k Γ' (List.replicate b.varying ⟨.zero, .zero⟩)) (u : Term k Γ') :
    Term.Factor sig ρ ((Term.inst (Lifting.name D S) qs ls ps as).motiveAt bs u) b.factor := by
  obtain ⟨Δ', as', he⟩ := Term.instantiate_inst (N := Lifting.name D S) (qs := qs) (ls := ls)
    (ps' := ps) bs (as.subst₀ (Subst₀.single (u.rename (Ren.weakenN _))))
  unfold Term.motiveAt
  show Term.Factor sig ρ (Term.instantiate (Term.inst _ _ _ _ _) bs) _
  rw [he]
  exact .self hD

theorem Term.blockNest_inst_mem {Γ Δ : Scope} {names : List Name} {D : Name} (hD : D ∈ names)
    (qs : List Quality) (ls : List (Level k)) (ps : List Grade) (as : InstanceArgs k Γ Δ) :
    (Term.inst D qs ls ps as).blockNest names = .direct D := by
  unfold Term.blockNest
  rw [Term.nest]
  simp only [Nest.marks, id, hD, ite_true]

theorem Term.Factor.cast_liftN {Γ' Γ : Scope} {ρ : Lifting k Γ' Γ} {n₁ n₂ : Nat} (h : n₁ = n₂)
    {B : Term k (Γ'.extend n₁)} {π : Grade} (hB : Term.Factor sig (ρ.liftN n₁) B π) :
    Term.Factor sig (ρ.liftN n₂) (h ▸ B) π := by
  subst h
  exact hB

/-- The lifting of a type of a declaration lifts this type only, to an instance of its lifting. -/
theorem TypeDeclaration.liftingScope_selfBlocks (decl : TypeDeclaration) (D : Name) (S : List Nat)
    (I : Instance (decl.sorts + 1) (decl.liftingGrades S)) : (decl.liftingScope D S I).SelfBlocks :=
  fun E b h => by
    simp only [TypeDeclaration.liftingScope] at h
    split at h
    · subst E
      cases h
      exact ⟨_, _, _, _, _, _, rfl⟩
    · cases h

/-- Lets the lifting of a destructor read the factor of its result from the lifting of this result,
where the lifting gives each type that it lifts an instance of a lifting of this type, and the
instances of the other types are not positions. -/
theorem Term.Lifts.factor {Γ' Γ : Scope} {ρ : Lifting k Γ' Γ} (hρ : ρ.SelfBlocks)
    {n : Nest Name} {e : Term k Γ'} {A : Term k Γ} {A' : Term k Γ'} {m : Lifting.Result k}
    (hn : ∀ (F : Name) (qs : List Quality) (ls : List (Level k)) (ps : List Grade) (Δ : Scope)
      (as : InstanceArgs k Γ Δ), A = .inst F qs ls ps as → (∀ E, n ≠ .direct E) →
        ρ.block F = none)
    (h : Term.Lifts sig v ρ n e A A' m) : Term.Factor sig ρ A' m.factor := by
  cases h with
  | var hx _ => exact .var hx _
  | block hD =>
    obtain ⟨S, qs, ls, ps, Δ, as, he⟩ := hρ _ _ hD
    rw [he]
    exact Term.Factor.self_motiveAt hD _ _
  | inst _ _ hn' _ _ _ _ _ _ _ _ _ hπ => exact hπ.of_withoutBlocks (hn _ _ _ _ _ _ rfl hn')

/-! ## Variables Lifted

A lifting under new entries, or in an extended scope, lifts the variables that it lifted before and
no other. -/

theorem Lifting.isSome_of_weaken {Γ' Γ : Scope} {e a : Scope.Entry} (ρ : Lifting k Γ' Γ)
    (x : Var Γ a) (h : ((ρ.weaken (e := e)).motive x).isSome) : (ρ.motive x).isSome := by
  rwa [show (ρ.weaken (e := e)).motive x = (ρ.motive x).map (Prod.map .succ id) from rfl,
    Option.isSome_map] at h

theorem Lifting.isSome_of_liftN {Γ' Γ : Scope} :
    (n : Nat) → (ρ : Lifting k Γ' Γ) → {a : Scope.Entry} → (y : Var (Γ.extend n) a) →
      ((ρ.liftN n).motive y).isSome → ∃ x : Var Γ a, y = x.weakenN n ∧ (ρ.motive x).isSome
  | 0, _, _, y, h => ⟨y, rfl, h⟩
  | n + 1, ρ, _, y, h => by
    obtain ⟨x, rfl, hx⟩ := Lifting.isSome_of_liftN n ρ.lift y h
    cases x with
    | zero => exact nomatch hx
    | succ x =>
      refine ⟨x, rfl, ?_⟩
      rwa [show (ρ.lift (e := .var)).motive (.succ x) = (ρ.motive x).map (Prod.map .succ id)
        from rfl, Option.isSome_map] at hx

theorem Lifting.nesting_lift {Γ' Γ : Scope} {e : Scope.Entry} (ρ : Lifting k Γ' Γ) :
    @Lifting.nesting k _ _ (ρ.lift (e := e)) = @Nesting.lift Unit _ e ρ.nesting := by
  funext a x
  cases x with
  | zero => rfl
  | succ x =>
    show (if ((ρ.motive x).map _).isSome then _ else _) = if (ρ.motive x).isSome then _ else _
    rw [Option.isSome_map]

theorem Lifting.nesting_liftN {Γ' Γ : Scope} : (n : Nat) → (ρ : Lifting k Γ' Γ) →
    @Lifting.nesting k _ _ (ρ.liftN n) = @Nesting.liftN Unit _ n ρ.nesting
  | 0, _ => rfl
  | n + 1, ρ => (Lifting.nesting_liftN n ρ.lift).trans
    (congrArg (fun Λ : Nesting Unit (.var :: Γ) => @Nesting.liftN Unit _ n @Λ)
      ρ.nesting_lift)

theorem Lifting.nesting_weaken {Γ' Γ : Scope} {e : Scope.Entry} (ρ : Lifting k Γ' Γ) :
    @Lifting.nesting k _ _ (ρ.weaken (e := e)) = @Lifting.nesting k _ _ ρ := by
  funext a x
  show (if ((ρ.motive x).map _).isSome then _ else _) = if (ρ.motive x).isSome then _ else _
  rw [Option.isSome_map]

theorem Lifting.isSome_liftN_weakenN {Γ' Γ : Scope} :
    (n : Nat) → (ρ : Lifting k Γ' Γ) → {a : Scope.Entry} → (x : Var Γ a) →
      (ρ.motive x).isSome → ((ρ.liftN n).motive (x.weakenN n)).isSome
  | 0, _, _, _, h => h
  | n + 1, ρ, _, x, h =>
    Lifting.isSome_liftN_weakenN n ρ.lift x.succ (by
      rwa [show (ρ.lift (e := .var)).motive (.succ x) = (ρ.motive x).map (Prod.map .succ id)
        from rfl, Option.isSome_map])

theorem Lifting.liftN_motive_eq_none {Γ' Γ : Scope} {ρ : Lifting k Γ' Γ}
    (hρ : ∀ {a} (x : Var Γ a), ρ.motive x = none) (n : Nat) :
    ∀ {a} (y : Var (Γ.extend n) a), (ρ.liftN n).motive y = none := fun y => by
  cases h : (ρ.liftN n).motive y with
  | none => rfl
  | some p =>
    obtain ⟨x, -, hx⟩ := Lifting.isSome_of_liftN n ρ y (by rw [h]; rfl)
    rw [hρ x] at hx
    exact nomatch hx

theorem Lifting.weaken_motive_eq_none {Γ' Γ : Scope} {ρ : Lifting k Γ' Γ}
    (hρ : ∀ {a} (x : Var Γ a), ρ.motive x = none) {e : Scope.Entry} :
    ∀ {a} (x : Var Γ a), (ρ.weaken (e := e)).motive x = none := fun x => by
  show (ρ.motive x).map _ = none
  rw [hρ x]
  rfl

/-! ## Variables That Occur in an Instance

A variable that does not occur in an instance does not occur in its arguments. -/

theorem Term.Avoids.inst_args {Γ Δ : Scope} {e : Scope.Entry} {x : Var Γ e} {D : Name}
    {qs : List Quality} {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ Δ} :
    (Term.inst D qs ls ps as).Avoids x → as.Avoids x := by
  intro ⟨A', hA'⟩
  cases A' with
  | inst D' qs' ls' ps' as' =>
    rw [Term.rename] at hA'
    injection hA' with _ hΔ _ _ _ _ has
    subst hΔ
    exact ⟨as', eq_of_heq has⟩
  | _ => simp [Term.rename] at hA'

theorem InstanceArgs.Avoids.of_snoc {Γ Δ : Scope} {e e' : Scope.Entry} {x : Var Γ e}
    {as : InstanceArgs k Γ Δ} {B : Term k (Γ.extend e'.params.length)} :
    (InstanceArgs.snoc as B).Avoids x → as.Avoids x ∧ B.Avoids (x.weakenN e'.params.length) := by
  intro ⟨as', has'⟩
  cases as' with
  | snoc as'' B'' =>
    rw [InstanceArgs.rename] at has'
    injection has' with _ _ _ has hB
    exact ⟨⟨as'', has⟩, Term.Avoids.of_liftN _ ⟨B'', hB⟩⟩

theorem InstanceArgs.Avoids.uniform {Γ Δ : Scope} {e : Scope.Entry} {x : Var Γ e} (n : Nat)
    {as : InstanceArgs k Γ (Δ.extend n)} : as.Avoids x → (as.uniform n).Avoids x :=
  fun ⟨as', has'⟩ => ⟨as'.uniform n, by rw [has', InstanceArgs.uniform_rename]⟩

/-! ## Arguments Lifted and Arguments Kept

An argument that is lifted at no position holds a position of a variable lifted, so that it is not
kept: a variable lifted has a position where it stands, and an instance without position has an
argument lifted, without position either. -/

mutual

theorem Term.Lifts.not_unlifted :
    {Γ' Γ : Scope} → {ρ : Lifting k Γ' Γ} → {n : Nest Name} → {e : Term k Γ'} → {A : Term k Γ} →
      {A' : Term k Γ'} → {m : Lifting.Result k} → Term.Lifts sig v ρ n e A A' m → n = .plain →
        ¬ A.Unlifted ρ
  | _, _, ρ, _, _, _, _, _, .var (x := x) hx _, _ => fun h => by
    have h : ρ.nesting x = .plain := h
    unfold Lifting.nesting at h
    rw [hx] at h
    exact nomatch h
  | _, _, _, _, _, _, _, _, .block _, hn => nomatch hn
  | _, _, _, _, _, _, _, _, .inst (decl := decl) _ _ _ _ hνs hasu has _ _ hS _ _ _, hn => by
    intro h
    have h := Nest.all_isPlain_of_ofArgs h
    rw [InstanceArgs.all_nest_split _ _ _ decl.varying, Bool.and_eq_true, hasu] at h
    exact has.not_unlifted (hνs.symm.trans (by rw [hn]; exact List.drop_nil)) hS h.2

theorem InstanceArgs.Lifts.not_unlifted :
    {Γ' Γ : Scope} → {ρ : Lifting k Γ' Γ} → {ns : List (Nest Name)} → {Δ : Scope} →
      {as : InstanceArgs k Γ Δ} → {S : List Nat} → {ms : List (Lifting.Result k)} → {Δ' : Scope} →
      {as' : InstanceArgs k Γ' Δ'} → InstanceArgs.Lifts sig v ρ ns as S ms as' → ns = [] →
        S ≠ [] → ¬ (as.nest (fun _ => none) ρ.nesting).all Nest.isPlain = true
  | _, _, _, _, _, _, _, _, _, _, .nil, _, hS => absurd rfl hS
  | _, _, ρ, _, _, _, _, _, _, _, .lifted (a := a) (B := B) _ hB, hn, _ => fun h => by
    rw [InstanceArgs.nest, List.all_cons, Bool.and_eq_true] at h
    refine hB.not_unlifted (by rw [hn]; rfl) ?_
    have hB : B.nest (fun _ => none) (Nesting.liftN a.params.length ρ.nesting) = .plain :=
      Nest.isPlain_iff.1 h.1
    rwa [← Lifting.nesting_liftN, ← Lifting.nesting_weaken (e := .var)] at hB
  | _, _, _, _, _, _, _, _, _, _, .absent has _ _, hn, hS => fun h => by
    rw [InstanceArgs.nest, List.all_cons, Bool.and_eq_true] at h
    exact has.not_unlifted (by rw [hn]; rfl) hS h.2

end

/-! ## Liftings That Lift No Variable

A lifting that lifts no variable lifts none under new entries either, so that two such liftings of
the arguments of an instance lift those at the same positions. -/

theorem Term.unlifted_of_none {Γ' Γ : Scope} {ρ : Lifting k Γ' Γ}
    (hρ : ∀ {a} (x : Var Γ a), ρ.motive x = none) (n : Nat) {e : Scope.Entry}
    (B : Term k (Γ.extend n)) : B.Unlifted ((ρ.liftN n).weaken (e := e)) :=
  Term.unlifted_of_motive_eq_none
    (Lifting.weaken_motive_eq_none (Lifting.liftN_motive_eq_none hρ n)) B

theorem InstanceArgs.Lifts.positions_eq {Γ₁' Γ₁ Γ₂' Γ₂ : Scope} {ρ₁ : Lifting k Γ₁' Γ₁}
    {ρ₂ : Lifting k Γ₂' Γ₂} (hρ₁ : ∀ {a} (x : Var Γ₁ a), ρ₁.motive x = none)
    (hρ₂ : ∀ {a} (x : Var Γ₂ a), ρ₂.motive x = none) :
    {ns : List (Nest Name)} → {Δ : Scope} → {as₁ : InstanceArgs k Γ₁ Δ} →
      {as₂ : InstanceArgs k Γ₂ Δ} → {S₁ S₂ : List Nat} → {ms₁ ms₂ : List (Lifting.Result k)} →
      {Δ₁' Δ₂' : Scope} → {as₁' : InstanceArgs k Γ₁' Δ₁'} → {as₂' : InstanceArgs k Γ₂' Δ₂'} →
      InstanceArgs.Lifts sig v ρ₁ ns as₁ S₁ ms₁ as₁' →
        InstanceArgs.Lifts sig v ρ₂ ns as₂ S₂ ms₂ as₂' → S₁ = S₂
  | _, _, _, _, _, _, _, _, _, _, _, _, .nil, h₂ => by
    cases h₂
    rfl
  | _, _, _, _, _, _, _, _, _, _, _, _, .lifted has₁ hB₁, h₂ => by
    cases h₂ with
    | lifted has₂ _ => rw [InstanceArgs.Lifts.positions_eq hρ₁ hρ₂ has₁ has₂]
    | absent _ _ hn =>
      exact (hB₁.not_unlifted hn (Term.unlifted_of_none hρ₁ _ _)).elim
  | _, _, _, _, _, _, _, _, _, _, _, _, .absent has₁ _ hn, h₂ => by
    cases h₂ with
    | lifted _ hB₂ =>
      exact (hB₂.not_unlifted hn (Term.unlifted_of_none hρ₂ _ _)).elim
    | absent has₂ _ _ => exact InstanceArgs.Lifts.positions_eq hρ₁ hρ₂ has₁ has₂

/-! ## Functionality

In a signature whose names are distinct, the lifting of a type and that of the arguments of an
instance are unique. -/

mutual

/-- The uniqueness of the lifting of a type.
RFC: `\mathsf{unique}_{\uparrow}` -/
theorem Term.Lifts.unique (hd : sig.Distinct) :
    {Γ' Γ : Scope} → {ρ : Lifting k Γ' Γ} → {n : Nest Name} → {e : Term k Γ'} → {A : Term k Γ} →
      {A₁ A₂ : Term k Γ'} → {m₁ m₂ : Lifting.Result k} → Term.Lifts sig v ρ n e A A₁ m₁ →
        Term.Lifts sig v ρ n e A A₂ m₂ → A₁ = A₂ ∧ m₁ = m₂
  | _, _, _, _, _, _, _, _, _, _, .var hx₁ _, h₂ => by
    cases h₂ with
    | var hx₂ _ =>
      cases hx₁.symm.trans hx₂
      exact ⟨rfl, rfl⟩
  | _, _, _, _, _, _, _, _, _, _, .block (D := D) (qs := qs) (ls := ls) (ps := ps) (as := as) hD₁,
      h₂ => by
    generalize hA : Term.inst D qs ls ps as = A at h₂
    cases h₂ with
    | block hD₂ =>
      cases hD₁.symm.trans hD₂
      injection hA with _ hΔ _ _ _ _ has
      obtain rfl := Scope.extend_inj _ hΔ
      cases eq_of_heq has
      exact ⟨rfl, rfl⟩
    | inst _ _ hn =>
      injection hA with _ _ hD
      subst hD
      exact absurd rfl (hn _)
  | _, _, _, _, _, _, _, _, _, _,
      .inst (D := D) (qs := qs) (ls := ls) (ps := ps) (as := as) h₁ hD₁ hn₁ _ hνs₁ hasu₁ has₁ _
        _ _ _ _ hπ₁,
      h₂ => by
    generalize hA : Term.inst D qs ls ps as = A at h₂
    cases h₂ with
    | var => cases hA
    | block =>
      injection hA with _ _ hD
      subst hD
      exact absurd rfl (hn₁ _)
    | inst h₂ hD₂ _ _ hνs₂ hasu₂ has₂ _ _ _ _ _ hπ₂ =>
      injection hA with _ _ hD hqs hls hps has
      subst hD hqs hls hps
      obtain rfl := Entry.typeDeclaration.inj (hd.entry_unique h₁ h₂ hD₁ hD₂)
      cases eq_of_heq has
      have hνs : _ = _ := hνs₁.symm.trans hνs₂
      have hasu : _ = _ := hasu₁.symm.trans hasu₂
      subst hνs hasu
      obtain ⟨rfl, rfl, has⟩ := InstanceArgs.Lifts.unique hd has₁ has₂
      cases has
      obtain rfl := Term.Factor.unique_inst hd hπ₁ hπ₂ fun _ => rfl
      exact ⟨rfl, rfl⟩

/-- The uniqueness of the lifting of the arguments of an instance.
RFC: `\mathsf{unique}_{\uparrow\bar a}` -/
theorem InstanceArgs.Lifts.unique (hd : sig.Distinct) :
    {Γ' Γ : Scope} → {ρ : Lifting k Γ' Γ} → {ns : List (Nest Name)} → {Δ : Scope} →
      {as : InstanceArgs k Γ Δ} → {S₁ S₂ : List Nat} → {ms₁ ms₂ : List (Lifting.Result k)} →
      {Δ₁ Δ₂ : Scope} → {as₁ : InstanceArgs k Γ' Δ₁} → {as₂ : InstanceArgs k Γ' Δ₂} →
      InstanceArgs.Lifts sig v ρ ns as S₁ ms₁ as₁ → InstanceArgs.Lifts sig v ρ ns as S₂ ms₂ as₂ →
        S₁ = S₂ ∧ ms₁ = ms₂ ∧
          (⟨Δ₁, as₁⟩ : (Δ' : Scope) × InstanceArgs k Γ' Δ') = ⟨Δ₂, as₂⟩
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, .nil, h₂ => by
    cases h₂
    exact ⟨rfl, rfl, rfl⟩
  | _, _, ρ, _, _, _, _, _, _, _, _, _, _, _, .lifted has₁ hB₁, h₂ => by
    cases h₂ with
    | lifted has₂ hB₂ =>
      obtain ⟨rfl, rfl, has⟩ := InstanceArgs.Lifts.unique hd has₁ has₂
      cases has
      obtain ⟨rfl, rfl⟩ := Term.Lifts.unique hd hB₁ hB₂
      exact ⟨rfl, rfl, rfl⟩
    | absent _ hB₂ hn =>
      exact (hB₁.not_unlifted hn (hB₂.mono (Lifting.isSome_of_weaken _))).elim
  | _, _, ρ, _, _, _, _, _, _, _, _, _, _, _, .absent has₁ hB₁ hn, h₂ => by
    cases h₂ with
    | lifted _ hB₂ =>
      exact (hB₂.not_unlifted hn (hB₁.mono (Lifting.isSome_of_weaken _))).elim
    | absent has₂ _ _ =>
      obtain ⟨rfl, rfl, has⟩ := InstanceArgs.Lifts.unique hd has₁ has₂
      cases has
      exact ⟨rfl, rfl, rfl⟩

end

/-! ## Destructors of a Lifting

In a signature whose names are distinct, the destructors of a codata type are lifted in one way at
most, at their names and at their types, so that a codata type of the signature has one lifting at
most at a set of its parameters. -/

theorem Destructors.Lifts.unique (hd : sig.Distinct) {Γ₀ : Scope} {κ : Universe k}
    {names : List Name} {o : Name → (ps : List Parameter) → Term k (Γ₀.extend ps.length)} :
    {Γ' : Scope} → {ρ : Lifting k Γ' Γ₀} → {Ξ : Scope} → {θ : Subst k Γ₀ Ξ} → {ns : List Name} →
      {ds : Destructors k Ξ ns} → {ns₁ ns₂ : List Name} → {ds₁ : Destructors k Γ' ns₁} →
      {ds₂ : Destructors k Γ' ns₂} → Destructors.Lifts sig v κ names o ρ @θ ds ds₁ →
        Destructors.Lifts sig v κ names o ρ @θ ds ds₂ →
          (⟨ns₁, ds₁⟩ : (ns : List Name) × Destructors k Γ' ns) = ⟨ns₂, ds₂⟩
  | _, _, _, _, _, _, _, _, _, _, .nil, h₂ => by
    cases h₂
    rfl
  | _, _, _, _, _, _, _, _, _, _, .lifted hB₁ _ hds₁, h₂ => by
    cases h₂ with
    | lifted hB₂ _ hds₂ =>
      obtain ⟨rfl, rfl⟩ := Term.Lifts.unique hd hB₁ hB₂
      cases Destructors.Lifts.unique hd hds₁ hds₂
      rfl
    | absent hB₂ hn _ => exact (hB₁.not_unlifted hn hB₂).elim
  | _, _, _, _, _, _, _, _, _, _, .absent hB₁ hn hds₁, h₂ => by
    cases h₂ with
    | lifted hB₂ => exact (hB₂.not_unlifted hn hB₁).elim
    | absent _ _ hds₂ => exact Destructors.Lifts.unique hd hds₁ hds₂

/-- The uniqueness of the lifting of a codata type that the signature declares: the names of its
destructors and, at these names, its body.
The type of a body depends on these names, so that the bodies are equal across the two types.
RFC: `\mathsf{unique}_{\uparrow\mathcal{D}}` -/
theorem TypeDeclaration.Lifts.unique (hd : sig.Distinct) {decl : TypeDeclaration}
    (hdecl : .typeDeclaration decl ∈ sig) {F : Name} {S : List Nat} {ns₁ ns₂ : List Name}
    {body₁ : decl.LiftingBody S ns₁} {body₂ : decl.LiftingBody S ns₂}
    (h₁ : decl.Lifts sig F S body₁) (h₂ : decl.Lifts sig F S body₂) :
    ns₁ = ns₂ ∧ HEq body₁ body₂ := by
  obtain ⟨T₁, hT₁, hn₁, h₁⟩ := h₁
  obtain ⟨T₂, hT₂, hn₂, h₂⟩ := h₂
  cases eq_of_heq (hd.hasCodataType_unique ⟨hdecl, hT₁, hn₁⟩ ⟨hdecl, hT₂, hn₂⟩).2
  have h := fun I => Destructors.Lifts.unique hd (h₁ I) (h₂ I)
  obtain rfl := congrArg Sigma.fst (h ⟨fun _ => .type, fun _ => .unrestrictedUnrestricted⟩)
  exact ⟨rfl, heq_of_eq (funext fun I => eq_of_heq (Sigma.mk.inj (h I)).2)⟩

/-! ## Liftings Away From the Block

A type lifted at a nesting that holds no type of the block does not read the block motives of the
lifting, so that it is lifted alike by any lifting of the same variables and motives. -/

theorem Lifting.withoutBlocks_lift {Γ' Γ : Scope} {e : Scope.Entry} {ρ ρ' : Lifting k Γ' Γ}
    (h : ρ.withoutBlocks = ρ'.withoutBlocks) :
    (ρ.lift (e := e)).withoutBlocks = (ρ'.lift (e := e)).withoutBlocks := by
  obtain ⟨r, m, b⟩ := ρ
  obtain ⟨r', m', b'⟩ := ρ'
  injection h with hr hm
  subst hr hm
  rfl

theorem Lifting.withoutBlocks_weaken {Γ' Γ : Scope} {e : Scope.Entry} {ρ ρ' : Lifting k Γ' Γ}
    (h : ρ.withoutBlocks = ρ'.withoutBlocks) :
    (ρ.weaken (e := e)).withoutBlocks = (ρ'.weaken (e := e)).withoutBlocks := by
  obtain ⟨r, m, b⟩ := ρ
  obtain ⟨r', m', b'⟩ := ρ'
  injection h with hr hm
  subst hr hm
  rfl

theorem Lifting.withoutBlocks_liftN : (n : Nat) → {Γ' Γ : Scope} → {ρ ρ' : Lifting k Γ' Γ} →
    ρ.withoutBlocks = ρ'.withoutBlocks → (ρ.liftN n).withoutBlocks = (ρ'.liftN n).withoutBlocks
  | 0, _, _, _, _, h => h
  | n + 1, _, _, _, _, h => Lifting.withoutBlocks_liftN n (Lifting.withoutBlocks_lift h)

theorem Term.Unlifted.of_withoutBlocks {Γ' Γ : Scope} {ρ ρ' : Lifting k Γ' Γ} {t : Term k Γ}
    (h : ρ.withoutBlocks = ρ'.withoutBlocks) (ht : t.Unlifted ρ) : t.Unlifted ρ' :=
  ht.mono fun x hx => by
    rw [show ρ.motive x = ρ'.motive x from congrArg (fun r => r.motive x) h]
    exact hx

theorem Args.Unlifted.of_withoutBlocks {Γ' Γ : Scope} {ρ ρ' : Lifting k Γ' Γ}
    {ps : List Parameter} {ts : Args k Γ ps}
    (h : ρ.withoutBlocks = ρ'.withoutBlocks) (ht : ts.Unlifted ρ) : ts.Unlifted ρ' :=
  ht.mono fun x hx => by
    rw [show ρ.motive x = ρ'.motive x from congrArg (fun r => r.motive x) h]
    exact hx

mutual

/-- A type lifted at a nesting that holds no type of the block is lifted alike by a lifting that
differs in its block motives only. -/
theorem Term.Lifts.of_withoutBlocks :
    {Γ' Γ : Scope} → {ρ ρ' : Lifting k Γ' Γ} → ρ.withoutBlocks = ρ'.withoutBlocks →
      {n : Nest Name} → {e : Term k Γ'} → {A : Term k Γ} → {A' : Term k Γ'} →
      {m : Lifting.Result k} → Term.Lifts sig v ρ n e A A' m → n = .plain →
        Term.Lifts sig v ρ' n e A A' m
  | _, _, ρ, ρ', h, _, _, _, _, _, .var hx hts, _ => by
    obtain ⟨r, mo, b⟩ := ρ
    obtain ⟨r', mo', b'⟩ := ρ'
    injection h with hr hm
    subst hr hm
    exact .var hx hts
  | _, _, _, _, _, _, _, _, _, _, .block _, hn => nomatch hn
  | _, _, ρ, ρ', h, _, _, _, _, _,
      .inst hdecl hD hn' hI hνs hasu has hv hvn hS hq hL hπ, hn => by
    have has' := InstanceArgs.Lifts.of_withoutBlocks h has
      (by rw [← hνs, hn]; exact List.drop_nil)
    obtain ⟨r, mo, b⟩ := ρ
    obtain ⟨r', mo', b'⟩ := ρ'
    injection h with hr hm
    subst hr hm
    exact .inst hdecl hD hn' hI hνs hasu has' hv hvn hS hq hL hπ

theorem InstanceArgs.Lifts.of_withoutBlocks :
    {Γ' Γ : Scope} → {ρ ρ' : Lifting k Γ' Γ} → ρ.withoutBlocks = ρ'.withoutBlocks →
      {ns : List (Nest Name)} → {Δ : Scope} → {as : InstanceArgs k Γ Δ} → {S : List Nat} →
      {ms : List (Lifting.Result k)} → {Δ' : Scope} → {as' : InstanceArgs k Γ' Δ'} →
      InstanceArgs.Lifts sig v ρ ns as S ms as' → ns = [] →
        InstanceArgs.Lifts sig v ρ' ns as S ms as'
  | _, _, _, _, _, _, _, _, _, _, _, _, .nil, _ => .nil
  | _, _, ρ, ρ', h, _, _, _, _, _, _, _, .lifted (a := a) has hB, hns => by
    have has' := InstanceArgs.Lifts.of_withoutBlocks h has (by rw [hns]; rfl)
    have hB' := Term.Lifts.of_withoutBlocks
      (Lifting.withoutBlocks_weaken (Lifting.withoutBlocks_liftN a.params.length h)) hB
      (by rw [hns]; rfl)
    obtain ⟨r, mo, b⟩ := ρ
    obtain ⟨r', mo', b'⟩ := ρ'
    injection h with hr hm
    subst hr hm
    exact .lifted has' hB'
  | _, _, ρ, ρ', h, _, _, _, _, _, _, _, .absent (a := a) (B := B) has hB hn, hns => by
    have has' := InstanceArgs.Lifts.of_withoutBlocks h has (by rw [hns]; rfl)
    have hB' : B.Unlifted (ρ'.liftN a.params.length) :=
      Term.Unlifted.of_withoutBlocks (Lifting.withoutBlocks_liftN a.params.length h) hB
    obtain ⟨r, mo, b⟩ := ρ
    obtain ⟨r', mo', b'⟩ := ρ'
    injection h with hr hm
    subst hr hm
    exact .absent has' hB' hn

end

/-- Destructors whose results hold no type of the block are lifted alike by a lifting that differs
in its block motives only. -/
theorem Destructors.Lifts.of_withoutBlocks {Γ₀ : Scope} {κ : Universe k} {names : List Name}
    {o : Name → (ps : List Parameter) → Term k (Γ₀.extend ps.length)} :
    {Γ' : Scope} → {ρ ρ' : Lifting k Γ' Γ₀} → ρ.withoutBlocks = ρ'.withoutBlocks → {Ξ : Scope} →
      {θ : Subst k Γ₀ Ξ} → {ns : List Name} → {ds : Destructors k Ξ ns} → {ns' : List Name} →
      {ds' : Destructors k Γ' ns'} → Destructors.Lifts sig v κ names o ρ @θ ds ds' →
        ds.Plain names → Destructors.Lifts sig v κ names o ρ' @θ ds ds'
  | _, _, _, _, _, _, _, _, _, _, .nil, _ => .nil
  | _, ρ, ρ', h, _, _, _, _, _, _, .lifted (ps := ps) hB hκ hds, hP => by
    have hB' := Term.Lifts.of_withoutBlocks (Lifting.withoutBlocks_liftN ps.length h) hB
      hP.cons_inv.1
    have hds' := Destructors.Lifts.of_withoutBlocks (Lifting.withoutBlocks_weaken h) hds
      hP.cons_inv.2
    obtain ⟨r, mo, b⟩ := ρ
    obtain ⟨r', mo', b'⟩ := ρ'
    injection h with hr hm
    subst hr hm
    exact .lifted hB' hκ hds'
  | _, _, _, h, _, _, _, _, _, _, .absent (ps := ps) (B := B) hB hn hds, hP =>
    .absent (Term.Unlifted.of_withoutBlocks (Lifting.withoutBlocks_liftN ps.length h) hB) hn
      (Destructors.Lifts.of_withoutBlocks h hds hP.cons_inv.2)

/-! ## Lifting of an Instance

The lifting of an instance of a declared type has one form, which gives its arguments lifted. -/

/-- The lifting of an instance of a declared type is an instance of the type that lifts it, which
the signature declares, at the arguments of this instance lifted, and is of the level of the type
joined to those of these arguments.
The instance is of a declaration of a signature that has the type declarations of that of the
lifting. -/
theorem Term.Lifts.inst_inv {sig₁ : Signature} (hd : sig.Distinct)
    (hs : ∀ decl, .typeDeclaration decl ∈ sig₁ → .typeDeclaration decl ∈ sig) {Γ' Γ : Scope}
    {ρ : Lifting k Γ' Γ} {ns : List (Nest Name)} {decl : TypeDeclaration} {D : Name}
    (hdecl : .typeDeclaration decl ∈ sig) (hD : D ∈ decl.names) {qs : List Quality}
    {ls : List (Level k)} {ps : List Grade} (hI : decl.AsMany qs ls ps)
    {as : InstanceArgs k Γ decl.scope} {e A' : Term k Γ'}
    {m : Lifting.Result k} (hL : Term.Lifts sig₁ v ρ (.inst ns) e (.inst D qs ls ps as) A' m) :
    ∃ (S : List Nat) (ms : List (Lifting.Result k)) (Δ' : Scope) (as' : InstanceArgs k Γ' Δ'),
      A' = .inst (Lifting.name D S) (qs ++ [v.quality]) (ls ++ ms.map (·.level)) (v.grades ps ms)
        (as'.withVarying (((as.varying decl.varying).rename ρ.ren).snocVarying e)) ∧
      InstanceArgs.Lifts sig₁ v ρ (ns.drop decl.varying) (as.uniform decl.varying) S ms as' ∧
      m.level = ((decl.sort hI.inst).level.subst hI.levelSubst).joins (ms.map (·.level)) ∧
      (decl.DirectCodata D ∨ v.quality = .type) ∧
      ∃ (nms : List Name) (body : decl.LiftingBody S nms),
        .typeDeclaration (decl.lifting D S nms body) ∈ sig₁ := by
  generalize hA : Term.inst D qs ls ps as = A at hL
  cases hL with
  | inst h₂ hD₂ _ _ hνs hasu has₂ _ _ _ hq hLm _ =>
    injection hA with _ _ hD' hqs hls hps has
    subst hD' hqs hls hps
    cases Entry.typeDeclaration.inj (hd.entry_unique hdecl (hs _ h₂) (n := D) hD hD₂)
    cases eq_of_heq has
    subst hνs hasu
    exact ⟨_, _, _, _, rfl, has₂, rfl, hq, _, _, hLm⟩

end Sic.Core
