module

public import Sic.Core.Nesting
public import Sic.Core.Substitution

/-!
# Liftings

This module defines the liftings of annex 13 of RFC 36: the lifting of a codata type at a set of its
parameters is a codata type declared from it, over a motive for each of these parameters and a term
`y` of the type, whose terms hold, for each observation of `y`, a term of the motive at each
position of the parameters in the result.
The recursive result of a field nested below the codata type has this type.

The factor and the ownership of a result that is a motive are variables of the lifting, one each for
the motive of each parameter, which an instance gives: the recursive result of a motive may be the
result of the recursor, of the factor `11ᵖ` and of the ownership of the results of the recursor, or,
when an instance gives the motive the lifting of another type, a corecursor of this lifting, of its
own factor and owned alone.
The lifting is a relation, as the strict positivity is, whose cases it follows: its definition reads
which parameters have a position in a type, as the nesting reads the positions of a block, and not
which occur in its terms, since an observation of the term lifted carries every parameter of the
type.
It reads the signature for the level of the sort of a declared type and for the lifting that an
instance lifted names, which the signature declares: the motive of each parameter has a level of its
own, and a type lifted lives at the level of its instance joined to the levels of its motives.
The declaration of a lifting, which reads the syntax only, is thus before the relation.
The lifting of an instance reads the factor of the instance of the lifting that it gives, so that
the factor is before the relation too.

The RFC names the variables, so that the motive of a parameter is found by its name, and a type of
the declaration is a type of its lifting as it is.

ADE have no declared types, and no liftings.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {k : Nat}

/-! ## Motives

The motive of a parameter is a second-order variable over the telescope of the parameter extended at
its end by a term of the parameter, and of the least ownership, so that its telescope, its arguments
and its scope are extended at their end. -/

/-- The ownership of a result that is the constant `χ`, without factor, whatever the `n` arguments
are. -/
def Lifting.resultOwnership (χ : Grade) (n : Nat) : ResultOwnership Grade n :=
  ⟨some χ, fun _ => none⟩

/-- The grade and the requirement of the last entry of the telescope of a motive, the term at which
the motive is a type, which a type may use as it wants and of which it requires nothing. -/
def Lifting.termParam : Parameter := ⟨.unrestrictedUnrestricted, .unrestrictedUnrestricted⟩

/-- The entry of the motive `C_Y : (Θ_Y, z : Y[Θ_Y] ⊢ κ_C)` of a parameter `Y : (Θ_Y ⊢ κ)`, whose
entry is `e`: a second-order variable over the telescope of `Y` followed by a term of `Y`, whose
result, a type, has the least ownership. -/
@[reducible] def Scope.Entry.motive (e : Scope.Entry) : Scope.Entry :=
  .secondOrder (e.params ++ [Lifting.termParam])
    (Lifting.resultOwnership .unrestrictedUnrestricted _)

/-- `(t̄, t)`: the arguments `t̄` followed by the argument `t` of one more entry. -/
def Args.snoc {Γ : Scope} {p : Parameter} :
    {ps : List Parameter} → Args k Γ ps → Term k Γ → Args k Γ (ps ++ [p])
  | [], .nil, t => .cons t .nil
  | _ :: _, .cons u us, t => .cons u (us.snoc t)

/-- `(Θ, x : A ▶ p; q ◀ r)`: the telescope `Θ` followed by one more entry, whose type `A` is in the
scope of the entries of `Θ`. -/
def Telescope.snoc {p : Parameter} (q : Grade) : {Γ : Scope} → {ps : List Parameter} →
    Telescope k Γ ps → Term k (Γ.extend ps.length) → Telescope k Γ (ps ++ [p])
  | _, [], .nil, A => .cons q p A .nil
  | _, _ :: _, .cons q' p' A' Θ, A => .cons q' p' A' (Θ.snoc q A)

theorem Scope.extend_snoc : (Γ : Scope) → (ps : List Parameter) → (p : Parameter) →
    .var :: Γ.extend ps.length = Γ.extend (ps ++ [p]).length
  | _, [], _ => rfl
  | Γ, _ :: ps, p => Scope.extend_snoc (.var :: Γ) ps p

/-! ## Liftings of Scopes

With de Bruijn indices, a lifting of scopes gives each variable of a scope its variable in the scope
of the lifting, and each variable lifted and each type of the block its motive, with what this
motive gives the results that it is the type of. -/

/-- What a type lifted gives the result of a destructor of a lifting that has this type. -/
structure Lifting.Result (k : Nat) where
  /-- The level of the sort of the type lifted. -/
  level : Level k
  /-- The factor of the recursive result, the grade that multiplies the uses of the scope by this
  result. -/
  factor : Grade
  /-- The ownership of the recursive result. -/
  ownership : Grade

/-- The grades of the results `m̄`, in order: the factor and the ownership of each. -/
def Lifting.Result.grades (ms : List (Lifting.Result k)) : List Grade :=
  ms.flatMap fun m => [m.factor, m.ownership]

/-- The motive of a type of a block, in a lifting of the scope `Γ` in the scope `Γ'`. -/
structure Lifting.BlockMotive (k : Nat) (Γ' Γ : Scope) where
  /-- The number of the parameters that vary of the block. -/
  varying : Nat
  /-- The parameters that vary `Δ_nu`, at the uniform arguments of the instances of the block. -/
  telescope : Telescope k Γ (List.replicate varying ⟨.zero, .zero⟩)
  /-- The instance `T` of the type of the block, at the new variables of the parameters that vary.
  -/
  type : Term k (Γ.extend (List.replicate varying (⟨.zero, .zero⟩ : Parameter)).length)
  /-- The motive `(x̄, z). C`, over the parameters that vary and a term of the instance. -/
  motive : Term k ((Γ'.extend
      (List.replicate varying (⟨.zero, .zero⟩ : Parameter)).length).extend 1)
  /-- The level of the sort of the motive. -/
  level : Level k
  /-- The factor of the recursive result that the motive is the type of. -/
  factor : Grade
  /-- The ownership `χ` of the recursive result that the motive is the type of. -/
  ownership : Grade

/-- The motive `b` of a type of a block in the scope `Γ'` renamed by `α`. -/
def Lifting.BlockMotive.rename {Γ'' Γ' Γ : Scope} (α : Ren Γ'' Γ')
    (b : Lifting.BlockMotive k Γ' Γ) : Lifting.BlockMotive k Γ'' Γ :=
  ⟨b.varying, b.telescope, b.type, b.motive.rename (Ren.liftN 1 (Ren.liftN _ α)), b.level,
    b.factor, b.ownership⟩

/-- The motive `b` of a type of a block in the scope `Γ'` extended by a new entry. -/
def Lifting.BlockMotive.weaken {Γ' Γ : Scope} {e : Scope.Entry} (b : Lifting.BlockMotive k Γ' Γ) :
    Lifting.BlockMotive k (e :: Γ') Γ :=
  b.rename Ren.weaken

/-- The motive `b` of a type of a block under a new entry of both scopes. -/
def Lifting.BlockMotive.lift {Γ' Γ : Scope} {e : Scope.Entry} (b : Lifting.BlockMotive k Γ' Γ) :
    Lifting.BlockMotive k (e :: Γ') (e :: Γ) :=
  ⟨b.varying, b.telescope.rename Ren.weaken, b.type.rename (Ren.liftN _ Ren.weaken),
    b.motive.rename (Ren.liftN 1 (Ren.liftN _ Ren.weaken)), b.level, b.factor, b.ownership⟩

/-- A lifting of the scope `Γ` in the scope `Γ'`.
The RFC finds the variables, their motives and the types of a block by their names. -/
structure Lifting (k : Nat) (Γ' Γ : Scope) where
  /-- The variable of `Γ'` that a variable of `Γ` is. -/
  ren : Ren Γ' Γ
  /-- The motive of a variable lifted, with the level of its sort and the factor and the ownership
  of the results that are this motive, none for the others. -/
  motive : ∀ {e : Scope.Entry}, Var Γ e → Option (Var Γ' e.motive × Lifting.Result k)
  /-- The motive of a type of the block, by its name, none for the other declared types. -/
  block : Name → Option (Lifting.BlockMotive k Γ' Γ)

namespace Lifting

/-- The lifting `ρ` under a new entry of both scopes, which is not lifted. -/
def lift {Γ' Γ : Scope} {e : Scope.Entry} (ρ : Lifting k Γ' Γ) :
    Lifting k (e :: Γ') (e :: Γ) where
  ren := Ren.lift ρ.ren
  motive := fun x =>
    match x with
    | .zero => none
    | .succ x => (ρ.motive x).map (Prod.map .succ id)
  block := fun D => (ρ.block D).map BlockMotive.lift

/-- The lifting `ρ` under `n` new variables of both scopes. -/
def liftN {Γ' Γ : Scope} : (n : Nat) → Lifting k Γ' Γ → Lifting k (Γ'.extend n) (Γ.extend n)
  | 0, ρ => ρ
  | n + 1, ρ => liftN n (lift ρ)

/-- The lifting `ρ` in the scope `Γ'` extended by a new entry. -/
def weaken {Γ' Γ : Scope} {e : Scope.Entry} (ρ : Lifting k Γ' Γ) : Lifting k (e :: Γ') Γ where
  ren := fun x => .succ (ρ.ren x)
  motive := fun x => (ρ.motive x).map (Prod.map .succ id)
  block := fun D => (ρ.block D).map BlockMotive.weaken

/-- The lifting `ρ` without the motives of the types of a block: the lifting at which the factor
of an instance of a lifting that a type lifted holds is read, which no motive of a type of a block
gives, since such an instance is not a position. -/
def withoutBlocks {Γ' Γ : Scope} (ρ : Lifting k Γ' Γ) : Lifting k Γ' Γ :=
  { ρ with block := fun _ => none }

/-- The motives that the lifting `ρ` gives the types of the block are over `n` parameters that
vary. -/
def Varying {Γ' Γ : Scope} (ρ : Lifting k Γ' Γ) (n : Nat) : Prop :=
  ∀ D b, ρ.block D = some b → b.varying = n

end Lifting

/-! ## What the Rules of the Lifting Read

The rules of the lifting read whether a variable lifted has a position in a term, and the nestings
of the arguments of an instance. -/

/-- The nestings that the lifting `ρ` gives the variables of its scope: a variable lifted has a
position, and the others have none. -/
def Lifting.nesting {Γ' Γ : Scope} (ρ : Lifting k Γ' Γ) : Nesting Unit Γ := fun x =>
  if (ρ.motive x).isSome then .direct () else .plain

/-- No variable lifted has a position in the term `t`, read as a type.
RFC: `\mathsf{nest}_{\uparrow}` -/
def Term.Unlifted {Γ' Γ : Scope} (ρ : Lifting k Γ' Γ) (t : Term k Γ) : Prop :=
  t.nest (fun _ => none) ρ.nesting = .plain

/-- No variable lifted has a position in the arguments `t̄`, read as types.
RFC: `\mathsf{nest}_{\uparrow\bar t}` -/
def Args.Unlifted {Γ' Γ : Scope} {ps : List Parameter} (ρ : Lifting k Γ' Γ) (ts : Args k Γ ps) :
    Prop :=
  ∀ ν ∈ ts.nest (fun _ => none) ρ.nesting, ν = .plain

theorem Lifting.nesting_isPlain_mono {α : Type} {Γ' Γ : Scope} {ρ : Lifting k Γ' Γ}
    {Λ : Nesting α Γ}
    (h : ∀ {e : Scope.Entry} (x : Var Γ e), Λ x ≠ .plain → (ρ.motive x).isSome) :
    ∀ (e : Scope.Entry) (x : Var Γ e), (ρ.nesting x).isPlain = true → (Λ x).isPlain = true := by
  intro e x hx
  refine Nest.isPlain_iff.2 (Decidable.byContradiction fun hΛ => ?_)
  unfold Lifting.nesting at hx
  rw [h x hΛ] at hx
  exact nomatch hx

/-- A term in which no variable lifted has a position has none at nestings whose positions are those
of variables lifted. -/
theorem Term.Unlifted.nest_eq_plain {α : Type} {Γ' Γ : Scope} {ρ : Lifting k Γ' Γ} {t : Term k Γ}
    (ht : t.Unlifted ρ) {Λ : Nesting α Γ}
    (h : ∀ {e : Scope.Entry} (x : Var Γ e), Λ x ≠ .plain → (ρ.motive x).isSome) :
    t.nest (fun _ => none) @Λ = .plain :=
  Nest.isPlain_iff.1 (Term.nest_isPlain_mono (Lifting.nesting_isPlain_mono h) t
    (Nest.isPlain_iff.2 ht))

theorem Args.Unlifted.nest_eq_plain {α : Type} {Γ' Γ : Scope} {ρ : Lifting k Γ' Γ}
    {Λ : Nesting α Γ}
    (h : ∀ {e : Scope.Entry} (x : Var Γ e), Λ x ≠ .plain → (ρ.motive x).isSome) :
    {ps : List Parameter} → {ts : Args k Γ ps} → ts.Unlifted ρ →
      ∀ ν ∈ ts.nest (fun _ => none) @Λ, ν = .plain
  | [], .nil, _, _, hν => nomatch hν
  | _ :: _, .cons _ _, ht, _, hν => by
    rcases List.mem_cons.1 hν with rfl | hν
    · exact Term.Unlifted.nest_eq_plain (ht _ (.head _)) h
    · exact Args.Unlifted.nest_eq_plain h (fun ν hν => ht ν (.tail _ hν)) _ hν

theorem Lifting.isSome_of_nesting {Γ' Γ : Scope} {ρ : Lifting k Γ' Γ} {e : Scope.Entry}
    {x : Var Γ e} (h : ρ.nesting x ≠ .plain) : (ρ.motive x).isSome := by
  unfold Lifting.nesting at h
  split at h
  · assumption
  · exact absurd rfl h

theorem Lifting.nesting_eq_plain {Γ' Γ : Scope} {ρ : Lifting k Γ' Γ}
    (hρ : ∀ {a} (x : Var Γ a), ρ.motive x = none) (e : Scope.Entry) (x : Var Γ e) :
    ρ.nesting x = .plain := by
  unfold Lifting.nesting
  rw [hρ x]
  rfl

/-- No variable has a position in a term at a lifting that lifts no variable. -/
theorem Term.unlifted_of_motive_eq_none {Γ' Γ : Scope} {ρ : Lifting k Γ' Γ}
    (hρ : ∀ {a} (x : Var Γ a), ρ.motive x = none) (t : Term k Γ) : t.Unlifted ρ :=
  Term.nest_plain (Lifting.nesting_eq_plain hρ) t

theorem Args.unlifted_of_motive_eq_none {Γ' Γ : Scope} {ρ : Lifting k Γ' Γ}
    (hρ : ∀ {a} (x : Var Γ a), ρ.motive x = none) :
    {ps : List Parameter} → (ts : Args k Γ ps) → ts.Unlifted ρ
  | [], .nil, _, hν => nomatch hν
  | _ :: _, .cons t ts, _, hν => by
    rcases List.mem_cons.1 hν with rfl | hν
    · exact Term.unlifted_of_motive_eq_none hρ t
    · exact Args.unlifted_of_motive_eq_none hρ ts _ hν

/-- A term in which no variable that the lifting `ρ` lifts has a position has none of those that a
lifting of fewer variables lifts. -/
theorem Term.Unlifted.mono {k' : Nat} {Γ₁ Γ₂ Γ : Scope} {ρ : Lifting k Γ₁ Γ}
    {ρ' : Lifting k' Γ₂ Γ} {t : Term k Γ} (ht : t.Unlifted ρ)
    (h : ∀ {e : Scope.Entry} (x : Var Γ e), (ρ'.motive x).isSome → (ρ.motive x).isSome) :
    t.nest (fun _ => none) ρ'.nesting = .plain :=
  ht.nest_eq_plain fun x hx => h x (Lifting.isSome_of_nesting hx)

theorem Args.Unlifted.mono {k' : Nat} {Γ₁ Γ₂ Γ : Scope} {ρ : Lifting k Γ₁ Γ}
    {ρ' : Lifting k' Γ₂ Γ} {ps : List Parameter} {ts : Args k Γ ps} (ht : ts.Unlifted ρ)
    (h : ∀ {e : Scope.Entry} (x : Var Γ e), (ρ'.motive x).isSome → (ρ.motive x).isSome) :
    ∀ ν ∈ ts.nest (fun _ => none) ρ'.nesting, ν = .plain :=
  ht.nest_eq_plain fun x hx => h x (Lifting.isSome_of_nesting hx)

/-- The nestings `λ̄` of the arguments of an instance whose nesting is `(λ̄)`, the last one first,
and none for the other nestings, whose arguments have no position. -/
def Nest.args {α : Type} : Nest α → List (Nest α)
  | .inst ns => ns
  | _ => []

/-! ## Variables of a Lifting

A lifting adds to the variables of its type declaration a quality, the grade of its recursor and the
requirement of its destructors, and, for each motive, a level variable and two grade variables. -/

/-- The sort and grade variables that a lifting adds to those of its type declaration, at an
instance, but those of its motives.
The level of the sort of each motive, a level variable of the lifting, and the factor and the
ownership of the results that are this motive, two grade variables of the lifting, are with the
motive. -/
structure Lifting.Variables where
  /-- The quality `s_C` of the sorts of the motives. -/
  quality : Quality
  /-- The grade `r` of the recursor that computes the terms of the lifting. -/
  recursion : Grade
  /-- The requirement `ς` of the destructors on the term that they observe. -/
  requirement : Grade

/-- The grades of an instance of a lifting, from the grades `p̄` of the instance lifted and the
results `m̄`. -/
abbrev Lifting.Variables.grades (v : Lifting.Variables) (ps : List Grade)
    (ms : List (Lifting.Result k)) : List Grade :=
  ps ++ v.recursion :: v.requirement :: Lifting.Result.grades ms

/-! ## Name and Level of a Lifting

The name of a lifting is a name of the signature that the type lifted and the positions of its
parameters lifted determine, and its level joins the level of the type lifted to those of its
motives. -/

/-- `D^Π`: the name of the lifting of the type `D` at the set `Π` of its parameters at the positions
`S`, in order, a name of the signature that `D` and `S` determine. -/
def Lifting.name (D : Name) (S : List Nat) : Name := .lifting D S

theorem Lifting.name_inj {D F : Name} {S' S : List Nat}
    (h : Lifting.name D S' = Lifting.name F S) : D = F ∧ S' = S := by
  cases h
  exact ⟨rfl, rfl⟩

/-- `l ⊔ ⨆ l̄`: the level `l` joined to each of the levels `l̄`.
RFC: `\textstyle\bigsqcup_l` -/
def Level.joins (l : Level k) (ls : List (Level k)) : Level k := ls.foldl .max l

/-! ## Parameters of a Lifting

The motive of a parameter lifted follows it in the parameters of the lifting, so that these
parameters, their scope and the lifting of this scope are defined entry by entry. -/

/-- The scope `Δ'` extended by the entry `e` of a parameter, followed by the entry of its motive if
the parameter is lifted. -/
def Scope.liftedCons (b : Bool) (e : Scope.Entry) (Δ' : Scope) : Scope :=
  match b with
  | true => e.motive :: e :: Δ'
  | false => e :: Δ'

/-- The scope of the parameters `Δ` in which each parameter at a position of `S`, the first
parameter at `0`, is followed by its motive. -/
def Scope.lifted (S : List Nat) : Scope → Scope
  | [] => []
  | e :: Δ => Scope.liftedCons (decide (Δ.length ∈ S)) e (Scope.lifted S Δ)

/-- The lifting `ρ` extended by a parameter, lifted or not, whose motive has the level, the factor
and the ownership `m` if it is. -/
def Lifting.cons {Δ' Δ : Scope} {e : Scope.Entry} (m : Lifting.Result k) :
    (b : Bool) → Lifting k Δ' Δ → Lifting k (Scope.liftedCons b e Δ') (e :: Δ)
  | true, ρ =>
    { ren := fun x =>
        match x with
        | .zero => .succ .zero
        | .succ x => .succ (.succ (ρ.ren x))
      motive := fun x =>
        match x with
        | .zero => some (.zero, m)
        | .succ x => (ρ.motive x).map (Prod.map (fun y => .succ (.succ y)) id)
      block := (ρ.lift (e := e)).weaken.block }
  | false, ρ => ρ.lift

/-- The lifting of the parameters `Δ` in their scope lifted at the positions `S`, where `mv` gives
the level, the factor and the ownership of the motive of the parameter at each position. -/
def Lifting.base (S : List Nat) (mv : Nat → Lifting.Result k) :
    (Δ : Scope) → Lifting k (Δ.lifted S) Δ
  | [] => { ren := (fun x => nomatch x), motive := (fun x => nomatch x), block := fun _ => none }
  | _ :: Δ => Lifting.cons (mv Δ.length) _ (Lifting.base S mv Δ)

/-- The context `Γ, x : A`, followed by the motive `C : (z : x ⊢ κ)` of `x` if it is lifted. -/
def Context.liftedVar {Δ' : Scope} (κ : Universe k) :
    (b : Bool) → Context k Δ' → Term k Δ' → Context k (Scope.liftedCons b .var Δ')
  | true, ctx, A =>
    .secondOrder (ps := [Lifting.termParam]) (.var ctx A)
      (.cons .unrestrictedUnrestricted Lifting.termParam (.var₀ .zero) .nil) (.sort κ)
      (Lifting.resultOwnership .unrestrictedUnrestricted _)
  | false, ctx, A => .var ctx A

/-- The context `Γ, X : (Θ ⊢ A ◀ ψ)`, followed by the motive `C : (Θ, z : X[Θ] ⊢ κ)` of `X` if it is
lifted. -/
def Context.liftedSecondOrder {Δ' : Scope} {ps : List Parameter} (κ : Universe k) :
    (b : Bool) → Context k Δ' → Telescope k Δ' ps → Term k (Δ'.extend ps.length) →
      (ψ : ResultOwnership Grade ps.length) →
        Context k (Scope.liftedCons b (.secondOrder ps ψ) Δ')
  | true, ctx, Θ, A, ψ =>
    .secondOrder (.secondOrder ctx Θ A ψ)
      ((Θ.rename Ren.weaken).snoc .unrestrictedUnrestricted (Var.eta .zero)) (.sort κ)
      (Lifting.resultOwnership .unrestrictedUnrestricted _)
  | false, ctx, Θ, A, ψ => .secondOrder ctx Θ A ψ

/-- The parameters `Δ` in which each parameter at a position of `S` is followed by its motive, a
type over the telescope of the parameter and a term of it, of the sort of the quality `s` and of the
level that `mv` gives the position.
RFC: `\mathsf{params}_{\uparrow}` -/
def Context.lifted (S : List Nat) (s : Quality) (mv : Nat → Lifting.Result k) :
    {Δ : Scope} → Context k Δ → Context k (Δ.lifted S)
  | _, .empty => .empty
  | _, .var (Γ := Δ) ctx A =>
    Context.liftedVar ⟨s, (mv Δ.length).level⟩ _ (ctx.lifted S s mv)
      (A.rename (Lifting.base S mv Δ).ren)
  | _, .secondOrder (Γ := Δ) (ps := ps) ctx Θ A ψ =>
    Context.liftedSecondOrder ⟨s, (mv Δ.length).level⟩ _ (ctx.lifted S s mv)
      (Θ.rename (Lifting.base S mv Δ).ren)
      (A.rename (Ren.liftN ps.length (Lifting.base S mv Δ).ren)) ψ

/-! ## Declaration of a Lifting

The declaration of a lifting reads the syntax only, and gives the block of one codata type over the
variables of the type declaration and those that the lifting adds, whose destructors the relation
gives. -/

/-- The number of the grade variables of the lifting of a type of the type declaration `decl` at its
parameters at the positions `S`: those of `decl`, the grade `r` of the recursor, the requirement
`ς`, and the factor `π_Y` and the ownership `χ_Y` of the results that are the motive of each
parameter `Y` of `S`. -/
abbrev TypeDeclaration.liftingGrades (decl : TypeDeclaration) (S : List Nat) : Nat :=
  decl.grades + (2 + 2 * S.length)

/-- The instance of the variables of a type declaration that an instance of the variables of its
lifting at `n` parameters holds. -/
def Instance.lifted {j g n : Nat} (I : Instance (j + 1) (g + (2 + 2 * n))) : Instance j g :=
  ⟨fun i => I.sorts i.castSucc, fun i => I.grades (i.castAdd (2 + 2 * n))⟩

theorem Lifting.Result.length_grades (ms : List (Lifting.Result k)) :
    (Lifting.Result.grades ms).length = 2 * ms.length := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    simp only [Lifting.Result.grades, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    omega

theorem Lifting.Variables.length_grades (v : Lifting.Variables) {g n : Nat} {ps : List Grade}
    {ms : List (Lifting.Result k)} (hp : ps.length = g) (hm : ms.length = n) :
    (v.grades ps ms).length = g + (2 + 2 * n) := by
  simp only [Lifting.Variables.grades, List.length_append, List.length_cons,
    Lifting.Result.length_grades, hp, hm]
  omega

theorem Instance.AsMany.lifting {j g n : Nat} {qs : List Quality} {ps : List Grade}
    (hqp : Instance.AsMany j g qs ps) (v : Lifting.Variables) {ms : List (Lifting.Result k)}
    (hm : ms.length = n) :
    Instance.AsMany (j + 1) (g + (2 + 2 * n)) (qs ++ [v.quality]) (v.grades ps ms) :=
  ⟨by rw [List.length_append, hqp.sorts]; rfl, v.length_grades hqp.grades hm⟩

/-- The sort and grade variables that a lifting adds, at an instance of its variables, but those of
its motives. -/
def Instance.liftingVariables {j g n : Nat} (I : Instance (j + 1) (g + (2 + 2 * n))) :
    Lifting.Variables :=
  ⟨I.sorts (Fin.last j), I.grades (Fin.natAdd g ⟨0, by omega⟩),
    I.grades (Fin.natAdd g ⟨1, by omega⟩)⟩

/-- The level variables of a type declaration, as level variables of its lifting, which has `n`
more. -/
def Level.lifted (n : Nat) (i : Fin k) : Level (k + n) := .var (i.castAdd n)

/-- `l_Y`: the level of the motive of the parameter at a position of `S`, a level variable of the
lifting. -/
def Lifting.motiveLevel (k : Nat) (S : List Nat) (i : Nat) : Level (k + S.length) :=
  if h : S.idxOf i < S.length then .var (Fin.natAdd k ⟨S.idxOf i, h⟩) else .zero

/-- `π_Y` (`b = 0`) or `χ_Y` (`b = 1`): the factor or the ownership of the results that are the
motive of the parameter at a position of `S`, at an instance `I` of the variables of the lifting. -/
def Lifting.motiveGrade {j g : Nat} (S : List Nat) (I : Instance j (g + (2 + 2 * S.length)))
    (b : Fin 2) (i : Nat) : Grade :=
  if h : S.idxOf i < S.length then I.grades (Fin.natAdd g ⟨2 + 2 * S.idxOf i + b, by omega⟩)
  else .unrestrictedUnrestricted

/-- The level, the factor and the ownership of the motive of the parameter at a position of `S`, in
the lifting of a type of the type declaration `decl` at the parameters at the positions `S`, at an
instance `I` of its variables. -/
def TypeDeclaration.liftingMotive (decl : TypeDeclaration) (S : List Nat)
    (I : Instance (decl.sorts + 1) (decl.liftingGrades S)) (i : Nat) :
    Lifting.Result (decl.levels + S.length) :=
  ⟨Lifting.motiveLevel decl.levels S i, Lifting.motiveGrade S I 0 i, Lifting.motiveGrade S I 1 i⟩

/-- The lifting of the uniform parameters of the type declaration `decl` in the uniform parameters
of the lifting of a type of `decl` at its parameters at the positions `S`, at an instance `I` of its
variables. -/
def TypeDeclaration.liftingUniform (decl : TypeDeclaration) (S : List Nat)
    (I : Instance (decl.sorts + 1) (decl.liftingGrades S)) :
    Lifting (decl.levels + S.length) (decl.uniformScope.lifted S) decl.uniformScope :=
  Lifting.base S (decl.liftingMotive S I) decl.uniformScope

/-- The instance `D.{s̄; l̄; p̄} ā` of the type `D` of the type declaration at its variables, among
those of its lifting, of which the parameter `y` is a term. -/
def TypeDeclaration.liftedInstance {Γ : Scope} (decl : TypeDeclaration) (D : Name) (n : Nat)
    (I : Instance decl.sorts decl.grades) (as : InstanceArgs (decl.levels + n) Γ decl.scope) :
    Term (decl.levels + n) Γ :=
  .inst D (List.ofFn I.sorts) (List.ofFn (Level.lifted n)) (List.ofFn I.grades) as

/-- `x̄. y.(T.d)(x̄)`: the observation of the parameter `y` of a lifting by the destructor `d` of
the type `D` that it lifts, in the scope of the parameters of `D` extended by `y`. -/
def TypeDeclaration.liftedObservation (decl : TypeDeclaration) (D : Name) (n : Nat)
    (I : Instance decl.sorts decl.grades) (d : Name) (ps : List Parameter) :
    Term (decl.levels + n) (Scope.extend (decl.uniformScope.extend (decl.varying + 1)) ps.length) :=
  Term.observation D (List.ofFn I.sorts) (List.ofFn (Level.lifted n)) (List.ofFn I.grades)
    ((InstanceArgs.identity decl.scope).rename (Ren.weakenTop decl.varying))
    (.var₀ (Var.top decl.varying)) d ps

/-- The sort of the lifting of a type of the type declaration `decl` at its parameters at the
positions `S`, at an instance of its variables. -/
def TypeDeclaration.liftingSort (decl : TypeDeclaration) (S : List Nat)
    (I : Instance (decl.sorts + 1) (decl.liftingGrades S)) : Universe (decl.levels + S.length) :=
  ⟨I.sorts (Fin.last decl.sorts),
    ((decl.sort I.lifted).level.subst (Level.lifted S.length)).joins
      (List.ofFn fun i : Fin S.length => .var (Fin.natAdd decl.levels i))⟩

/-- The arguments `(ā_u, x̄, z)` of the instance of the lifting of a type of the type declaration
`decl` at its parameters at the positions `S` that its motive is over: the uniform parameters of the
lifting, the new variables `x̄` of the parameters that vary of `decl` and the new variable `z` of
the term, the last one. -/
def TypeDeclaration.liftingBound (decl : TypeDeclaration) (S : List Nat) :
    InstanceArgs k
      ((((decl.uniformScope.lifted S).extend (decl.varying + 1)).extend
        decl.varyingParams.length).extend 1)
      ((decl.uniformScope.lifted S).extend (decl.varying + 1)) :=
  (((InstanceArgs.identity _).uniform (decl.varying + 1)).rename
    (fun x => .succ (Ren.weakenN decl.varyingParams.length x))).withVarying
    (Args.snocVarying ((Args.bound decl.varyingParams).rename Ren.weaken) (.var₀ .zero))

/-- The motive `x̄ z. D^Π(ā_u, x̄, z)` of the type `D` of the type declaration `decl` in the lifting
of `D` at its parameters at the positions `S`, at an instance `I` of its variables: over the
parameters that vary of `D` and a term of `D`, the lifting itself at these, in the sort of the
lifting, of the factor `ωωᵖ`, a closed form that allows any number of observations of its recursive
results whatever the grades of its destructors are, and of the ownership `11ᵖ` of a new value, a
corecursor. -/
def TypeDeclaration.liftingBlock (decl : TypeDeclaration) (D : Name) (S : List Nat)
    (I : Instance (decl.sorts + 1) (decl.liftingGrades S)) :
    Lifting.BlockMotive (decl.levels + S.length)
      ((decl.uniformScope.lifted S).extend (decl.varying + 1))
      (decl.uniformScope.extend (decl.varying + 1)) where
  varying := decl.varying
  telescope := decl.varyingTelescope I.lifted (Level.lifted S.length)
    ((InstanceArgs.identity decl.scope).rename (Ren.weakenTop decl.varying))
  type := decl.liftedInstance D S.length I.lifted
    (((InstanceArgs.identity decl.scope).rename (Ren.weakenTop decl.varying)).boundVarying
      decl.varying)
  motive := .inst (Lifting.name D S) (List.ofFn I.sorts) (List.ofFn Level.var) (List.ofFn I.grades)
    (decl.liftingBound S)
  level := (decl.liftingSort S I).level
  factor := .unrestrictedUnrestricted
  ownership := .linearLinear

/-- The lifting of the scope of the type declaration `decl`, extended by the term `y`, in the scope
of the parameters of the lifting of its type `D` at its parameters at the positions `S`, at an
instance `I` of its variables: the parameters that vary and `y` are the parameters that vary of the
lifting, none of them lifted, and `D` has the lifting itself as its motive, which a recursive
destructor of `D` lifts its result to. -/
def TypeDeclaration.liftingScope (decl : TypeDeclaration) (D : Name) (S : List Nat)
    (I : Instance (decl.sorts + 1) (decl.liftingGrades S)) :
    Lifting (decl.levels + S.length) ((decl.uniformScope.lifted S).extend (decl.varying + 1))
      (decl.uniformScope.extend (decl.varying + 1)) :=
  { (decl.liftingUniform S I).liftN (decl.varying + 1) with
    block := fun E => if E = D then some (decl.liftingBlock D S I) else none }

/-- The destructors `ns` of the lifting of the types of `decl` at its parameters at the positions
`S`, at each instance of the variables of the lifting: the body of its codata type. -/
abbrev TypeDeclaration.LiftingBody (decl : TypeDeclaration) (S : List Nat) (ns : List Name) :
    Type :=
  Instance (decl.sorts + 1) (decl.liftingGrades S) →
    Destructors (decl.levels + S.length) ((decl.uniformScope.lifted S).extend (decl.varying + 1))
      ns

/-- The number of motives of a lifting at the parameters at the positions `S` that precede the
parameter at the position `i`. -/
def Lifting.motivesBefore (S : List Nat) (i : Nat) : Nat := (List.range i).countP (· ∈ S)

/-- The position of the motive of the parameter at the position `i` in the parameters of a lifting
at the parameters at the positions `S`, among which `i` is: the motive follows its parameter, which
follows the motives of the parameters before it. -/
def Lifting.motivePosition (S : List Nat) (i : Nat) : Nat := i + Lifting.motivesBefore S i + 1

/-- `D^Π ≔ body`: the codata type of the lifting of the type `D` of `decl` at its parameters at the
positions `S`, of destructors `body`, which is strictly positive in the motive of each parameter
lifted in which `D` is. -/
def TypeDeclaration.liftingType (decl : TypeDeclaration) (D : Name) (S : List Nat)
    {ns : List Name} (body : decl.LiftingBody S ns) :
    CodataType (decl.sorts + 1) (decl.liftingGrades S) (decl.levels + S.length)
      ((decl.uniformScope.lifted S).extend (decl.varying + 1)) where
  name := Lifting.name D S
  positive := fun j => S.any fun i => Lifting.motivePosition S i == j &&
    decl.codataTypes.any fun T => T.name == D && T.positive i
  destructors := ns
  body := body

/-- The parameters of the lifting of a type `D` of the type declaration `decl` at its parameters at
the positions `S`, at an instance `I` of its variables: the uniform parameters of `decl`, each
parameter of `S` followed by its motive, then the parameters that vary of `decl` and a term `y` of
`D` at these parameters. -/
def TypeDeclaration.liftingParams (decl : TypeDeclaration) (D : Name) (S : List Nat)
    (I : Instance (decl.sorts + 1) (decl.liftingGrades S)) :
    Context (decl.levels + S.length) ((decl.uniformScope.lifted S).extend (decl.varying + 1)) :=
  Context.snocVarying
    ((((decl.params I.lifted).substLevels (Level.lifted S.length)).split decl.varying).1.lifted S
      (I.sorts (Fin.last decl.sorts)) (decl.liftingMotive S I))
    ((((decl.params I.lifted).substLevels (Level.lifted S.length)).split decl.varying).2.rename
      (decl.liftingUniform S I).ren)
    (decl.liftedInstance D S.length I.lifted
      ((InstanceArgs.identity decl.scope).rename
        ((decl.liftingUniform S I).liftN decl.varying).ren))

/-- `D^Π`: the lifting of the type `D` of the type declaration `decl` at its parameters at the
positions `S`, with the destructors `d̄'`, whose names are `ns`: a block of one codata type, over
the variables of `decl` and those that the lifting adds, whose uniform parameters are those of
`decl`, each parameter of `S` followed by its motive, and whose parameters that vary are those of
`decl` followed by a term `y` of `D` at the parameters.
Its motives are types unless `D` holds its block directly: at every instance, the result of each
destructor of `D` holds no type of the block or is an instance of `D` itself.
RFC: `\mathsf{lifting}_{\mathcal{D}}`
RFC: `\Phi_{\uparrow}` -/
def TypeDeclaration.lifting (decl : TypeDeclaration) (D : Name) (S : List Nat) (ns : List Name)
    (body : decl.LiftingBody S ns) : TypeDeclaration where
  sorts := decl.sorts + 1
  levels := decl.levels + S.length
  grades := decl.liftingGrades S
  constraint := fun I => decl.constraint I.lifted ∧
    (decl.DirectCodata D ∨ I.sorts (Fin.last decl.sorts) = .type)
  uniformScope := decl.uniformScope.lifted S
  params := decl.liftingParams D S
  varying := decl.varying + 1
  sort := decl.liftingSort S
  body := .codata [decl.liftingType D S body]

theorem Signature.hasCodataType_lifting {sig : Signature} {decl : TypeDeclaration} {F : Name}
    {S : List Nat} {ns : List Name} {body : decl.LiftingBody S ns}
    (h : .typeDeclaration (decl.lifting F S ns body) ∈ sig) :
    sig.HasCodataType (Lifting.name F S) (decl.lifting F S ns body) (decl.liftingType F S body) :=
  ⟨h, List.mem_cons_self, rfl⟩

/-- An instance of a declaration and the levels of the results of a lifting of `S` are as many as
the level variables of the lifting. -/
theorem TypeDeclaration.AsMany.length_lifted {decl : TypeDeclaration} {qs : List Quality}
    {ls : List (Level k)} {ps : List Grade} (hI : decl.AsMany qs ls ps) {S : List Nat}
    {ms : List (Lifting.Result k)} (hm : ms.length = S.length) :
    (ls ++ ms.map (·.level)).length = decl.levels + S.length := by
  rw [List.length_append, hI.levels, List.length_map, hm]

/-- The instance of a lifting at an instance of its declaration, the variables `v` and the results
`ms` of its motives. -/
theorem TypeDeclaration.AsMany.lifted {decl : TypeDeclaration} {qs : List Quality}
    {ls : List (Level k)} {ps : List Grade} (hI : decl.AsMany qs ls ps) (F : Name) {S : List Nat}
    (ns : List Name) (body : decl.LiftingBody S ns) (v : Lifting.Variables)
    {ms : List (Lifting.Result k)} (hm : ms.length = S.length) :
    (decl.lifting F S ns body).AsMany (qs ++ [v.quality]) (ls ++ ms.map (·.level))
      (v.grades ps ms) :=
  ⟨hI.toAsMany.lifting v hm, hI.length_lifted hm⟩

/-! ## Factors

The factor of the result of a destructor of a lifting is the grade that multiplies the uses of the
scope by the recursive result that this destructor observes.
The result of a destructor of a lifting is a motive, at the observation of the term lifted, of the
factor that the lifting gives this motive, or an instance of another lifting, whose recursive result
is a corecursor: an observation of it runs one branch, at the grade of its destructor, so that it
uses the scope as the meet of the grades of its destructors times their factors allows, as the usage
of a corecursor bounds its uses by those of each branch.
A lifting without destructor is never observed, and uses nothing, of the factor `00ᵖ`.
The factor reads the syntax, the liftings that the signature declares and the motives of the lifting
of the scope, and no judgment, and is a relation, as the lifting is: an instance of a lifting that
the signature does not declare has no factor when the type lifted has no motive. -/

/-- The meet of a grade and of the meet of a list of grades, the latter absent when the list is
empty: the meet of the grades of a list of destructors, of which there may be none. -/
def _root_.Sic.Grading.Grade.meetWith (p : Grade) : Option Grade → Grade
  | none => p
  | some q => p ⊓ q

theorem _root_.Sic.Grading.Grade.run_meetWith_eq_zero (p : Grade) :
    (q : Option Grade) → (p.meetWith q).run = .zero → p.run = .zero
  | none, h => h
  | some _, h => (Multiplicity.modality.zero.meet_eq_zero _ _ h).1

mutual

/-- `Σ ⊢ factor(B) = π`: the result `B` of a destructor of a lifting has the factor `π`, where `ρ`
gives the variables lifted and their motives. -/
inductive Term.Factor (sig : Signature) :
    {k : Nat} → {Γ' Γ : Scope} → Lifting k Γ' Γ → Term k Γ' → Grade → Prop where
  /-- The motive of a variable lifted, at its arguments.
  RFC: `\mathsf{factor}_X` -/
  | var {k : Nat} {Γ' Γ : Scope} {ρ : Lifting k Γ' Γ} {a : Scope.Entry} {x : Var Γ a}
      {y : Var Γ' a.motive} {m : Lifting.Result k} (hx : ρ.motive x = some (y, m))
      (ts : Args k Γ' a.motive.params) :
      Term.Factor sig ρ (.var y ts) m.factor
  /-- An instance of the lifting of the type `D` of the type declaration `decl`, a type without
  motive whose lifting the signature declares, whose destructors at this instance have the meet `π`,
  if any.
  RFC: `\mathsf{factor}_D` -/
  | inst {k : Nat} {Γ' Γ Δ : Scope} {ρ : Lifting k Γ' Γ} {decl : TypeDeclaration} {D : Name}
      {S : List Nat} {ns : List Name}
      {body : decl.LiftingBody S ns}
      {qs : List Quality} {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ' Δ}
      {π : Option Grade} (hb : ρ.block D = none) (hdecl : .typeDeclaration decl ∈ sig)
      (hD : D ∈ decl.names) (h : .typeDeclaration (decl.lifting D S ns body) ∈ sig)
      (hqp : Instance.AsMany (decl.sorts + 1) (decl.liftingGrades S) qs ps)
      (hds : Destructors.Factor sig (decl.liftingScope D S hqp.inst)
        (body hqp.inst) π) :
      Term.Factor sig ρ (.inst (Lifting.name D S) qs ls ps as) (π.getD .noneNone)
  /-- An instance of the lifting of the type `D`, at any of its parameters, when `D` has a motive,
  the result of a recursive destructor of `D` lifted, whose motive is the lifting itself: the factor
  of this motive.
  RFC: `\mathsf{factor}_T` -/
  | self {k : Nat} {Γ' Γ Δ : Scope} {ρ : Lifting k Γ' Γ} {D : Name} {S : List Nat}
      {qs : List Quality} {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ' Δ}
      {b : Lifting.BlockMotive k Γ' Γ} (hb : ρ.block D = some b) :
      Term.Factor sig ρ (.inst (Lifting.name D S) qs ls ps as) b.factor

/-- `Σ ⊢ factor(d̄) = π`: the destructors `d̄` have the meet `π` of their grades times the factors
of their results, absent when there is no destructor, where `ρ` gives the variables lifted and their
motives. -/
inductive Destructors.Factor (sig : Signature) :
    {k : Nat} → {Γ' Γ : Scope} → Lifting k Γ' Γ → {ns : List Name} → Destructors k Γ' ns →
      Option Grade → Prop where
  /-- No destructor.
  RFC: `\mathsf{factor}_{\bar d\varepsilon}` -/
  | nil {k : Nat} {Γ' Γ : Scope} {ρ : Lifting k Γ' Γ} :
      Destructors.Factor sig ρ (.nil : Destructors k Γ' []) none
  /-- A destructor, of the grade `p`, whose result has the factor `π`, followed by destructors of
  the meet `π'`.
  RFC: `\mathsf{factor}_{\bar d,}` -/
  | cons {k : Nat} {Γ' Γ : Scope} {ρ : Lifting k Γ' Γ} {d : Name} {ns : List Name}
      {ps : List Parameter} {p q ς : Grade} {Θ : Telescope k Γ' ps} {κs : List (Universe k)}
      {B : Term k (Γ'.extend ps.length)} {κ : Universe k} {ψ : ResultOwnership Grade ps.length}
      {ds : Destructors k (.secondOrder ps ψ :: Γ') ns} {π : Grade} {π' : Option Grade}
      (hB : Term.Factor sig (ρ.liftN ps.length) B π) (hds : Destructors.Factor sig ρ.weaken ds π') :
      Destructors.Factor sig ρ (.cons (d := d) p q ς Θ κs B κ ψ ds) (some ((p * π).meetWith π'))

end

/-! ## Liftings of Types

The lifting of a type turns a variable lifted and an instance of a type of the block into their
motives at the term lifted, and an instance of another declared type of which an argument is lifted
into the instance of its lifting, a new value, owned alone.
The type of the recursive result of a field nested below a codata type is the type of the field
lifted at the types of its block, each of which has the motive of the recursor: an instance of a
type of the block is lifted to this motive, as a parameter lifted is.
The lifting follows the nesting of the field, which its declaration gives: the type of the field at
an instance may hold the types of the block elsewhere, where the declaration has a parameter, and
these are not positions of the block. -/

mutual

/--
`Σ ⊢ A ↑_λ u = A' : (s_C)_l ▷ π; χ'`: the type `A'`, of the level `l`, is the type `A`, whose
nesting is `λ`, lifted at the term `u` of `A`, and the recursive result that it is the type of has
the factor `π` and the ownership `χ'`, which `m` gathers, where `ρ` gives the variables and the
types of the block lifted, their motives and what these give the results, and `v` the variables of
the lifting.
-/
inductive Term.Lifts (sig : Signature) (v : Lifting.Variables) :
    {Γ' Γ : Scope} → Lifting k Γ' Γ → Nest Name → Term k Γ' → Term k Γ → Term k Γ' →
      Lifting.Result k → Prop where
  /-- A variable lifted, at arguments in which no variable lifted has a position: its motive, at
  these arguments and at the term.
  RFC: `\uparrow_X` -/
  | var {Γ' Γ : Scope} {ρ : Lifting k Γ' Γ} {u : Term k Γ'} {a : Scope.Entry} {x : Var Γ a}
      {y : Var Γ' a.motive} {m : Lifting.Result k} {ts : Args k Γ a.params}
      (hx : ρ.motive x = some (y, m)) (hts : ts.Unlifted ρ) :
      Term.Lifts sig v ρ .plain u (.var x ts) (.var y ((ts.rename ρ.ren).snoc u)) m
  /-- An instance of a declared type, at a position that holds the type `E` of the block: the motive
  of `E` at the arguments that vary of the instance and at the term, of the factor and the ownership
  that the motive gives the recursive result.
  The nesting of a type marks an instance of `E` by the name `E` itself, or by the name that stands
  for `E` in the block, so that the rule does not compare the two names.
  The position tells that the uniform arguments of the instance are those that the motive is over,
  which a well-formed declaration ensures, so the rule does not compare them.
  RFC: `\uparrow_T` -/
  | block {Γ' Γ : Scope} {ρ : Lifting k Γ' Γ} {u : Term k Γ'} {E D : Name}
      {qs : List Quality} {ls : List (Level k)} {ps : List Grade}
      {b : Lifting.BlockMotive k Γ' Γ} {Δ : Scope} {as : InstanceArgs k Γ (Δ.extend b.varying)}
      (hE : ρ.block E = some b) :
      Term.Lifts sig v ρ (.direct E) u (.inst D qs ls ps as)
        (b.motive.motiveAt ((as.varying b.varying).rename ρ.ren) u)
        ⟨b.level, b.factor, b.ownership⟩
  /-- An instance of a declared type of which an argument at least is lifted: the instance of the
  lifting of this type at the parameters of these arguments, at these arguments lifted, at the
  arguments that vary and at the term, of the ownership `11ᵖ`, since its recursive result is a new
  value, a corecursor.
  The arguments lifted are uniform: an argument that varies has no position, of a variable lifted
  nor of a type of the block, so that the lifting is at uniform parameters.
  The uniform arguments and their nestings are named apart from the instance, so that a proof by
  recursion on the relation recurses on their lifting.
  The motives are types unless the type holds its block directly, as the constraint of the lifting
  asks: the branch of a nested destructor in a corecursor of the lifting is a term whose type is a
  type of a universe at the positions of the corecursor, which a proposition is not.
  RFC: `\uparrow_D` -/
  | inst {Γ' Γ : Scope} {ρ : Lifting k Γ' Γ} {n : Nest Name} {u : Term k Γ'}
      {decl : TypeDeclaration} {Δ' : Scope}
      {D : Name} {qs : List Quality} {ls : List (Level k)} {ms : List (Lifting.Result k)}
      {ps : List Grade}
      {as : InstanceArgs k Γ decl.scope} {S : List Nat} {as' : InstanceArgs k Γ' Δ'}
      {ns : List Name}
      {body : decl.LiftingBody S ns}
      (h : .typeDeclaration decl ∈ sig) (hD : D ∈ decl.names) (hn : ∀ E, n ≠ .direct E)
      (hI : decl.AsMany qs ls ps) {π : Grade}
      {νs : List (Nest Name)} {asu : InstanceArgs k Γ decl.uniformScope}
      (hνs : n.args.drop decl.varying = νs) (hasu : as.uniform decl.varying = asu)
      (has : InstanceArgs.Lifts sig v ρ νs asu S ms as')
      (hv : (as.varying decl.varying).Unlifted ρ)
      (hvn : ∀ ν ∈ n.args.take decl.varying, ν = .plain) (hS : S ≠ [])
      (hq : decl.DirectCodata D ∨ v.quality = .type)
      (hL : .typeDeclaration (decl.lifting D S ns body) ∈ sig)
      (hπ : Term.Factor sig ρ.withoutBlocks
        (.inst (Lifting.name D S) (qs ++ [v.quality]) (ls ++ ms.map (·.level)) (v.grades ps ms)
          (as'.withVarying (((as.varying decl.varying).rename ρ.ren).snocVarying u))) π) :
      Term.Lifts sig v ρ n u (.inst D qs ls ps as)
        (.inst (Lifting.name D S) (qs ++ [v.quality]) (ls ++ ms.map (·.level)) (v.grades ps ms)
          (as'.withVarying (((as.varying decl.varying).rename ρ.ren).snocVarying u)))
        ⟨((decl.sort hI.inst).level.subst hI.levelSubst).joins (ms.map (·.level)),
          π, .linearLinear⟩

/-- `Σ ⊢ ā ↑_λ̄ = (Π'; l̄; π̄, χ̄; ā')`: the arguments `ā'` are the arguments `ā` of an instance
lifted, whose nestings are `λ̄`, the last one first, and none for the arguments after those of `λ̄`,
`S` the positions of the parameters `Π'` whose arguments are lifted, in order, and `m̄` the levels
`l̄` of these arguments lifted and the factors `π̄` and the ownerships `χ̄` of the recursive results
that they are the types of. -/
inductive InstanceArgs.Lifts (sig : Signature) (v : Lifting.Variables) :
    {Γ' Γ : Scope} → Lifting k Γ' Γ → List (Nest Name) → {Δ : Scope} → InstanceArgs k Γ Δ →
      List Nat → List (Lifting.Result k) → {Δ' : Scope} → InstanceArgs k Γ' Δ' → Prop where
  /-- No argument.
  RFC: `\uparrow_{\bar a\varepsilon}` -/
  | nil {Γ' Γ : Scope} {ρ : Lifting k Γ' Γ} {ns : List (Nest Name)} :
      InstanceArgs.Lifts sig v ρ ns .nil [] [] .nil
  /-- An argument that is lifted, followed by its motive.
  RFC: `\uparrow_{\bar a,}` -/
  | lifted {Γ' Γ : Scope} {ρ : Lifting k Γ' Γ} {ns : List (Nest Name)} {Δ Δ' : Scope}
      {a : Scope.Entry}
      {as : InstanceArgs k Γ Δ} {S : List Nat} {ms : List (Lifting.Result k)} {m : Lifting.Result k}
      {as' : InstanceArgs k Γ' Δ'} {B : Term k (Γ.extend a.params.length)}
      {B' : Term k (.var :: Γ'.extend a.params.length)}
      (has : InstanceArgs.Lifts sig v ρ ns.tail as S ms as')
      (hB : Term.Lifts sig v (ρ.liftN a.params.length).weaken (ns.headD .plain) (.var₀ .zero) B B'
        m) :
      InstanceArgs.Lifts sig v ρ ns (.snoc as B) (S ++ [Δ.length]) (ms ++ [m])
        (.snoc (e := a.motive) (.snoc as' (B.rename (Ren.liftN a.params.length ρ.ren)))
          (Scope.extend_snoc Γ' a.params Lifting.termParam ▸ B'))
  /-- An argument in which no variable lifted has a position, and whose nesting has none either.
  RFC: `\uparrow_{\bar a\notin}` -/
  | absent {Γ' Γ : Scope} {ρ : Lifting k Γ' Γ} {ns : List (Nest Name)} {Δ Δ' : Scope}
      {a : Scope.Entry}
      {as : InstanceArgs k Γ Δ} {S : List Nat} {ms : List (Lifting.Result k)}
      {as' : InstanceArgs k Γ' Δ'}
      {B : Term k (Γ.extend a.params.length)} (has : InstanceArgs.Lifts sig v ρ ns.tail as S ms as')
      (hB : B.Unlifted (ρ.liftN a.params.length))
      (hn : ns.headD .plain = .plain) :
      InstanceArgs.Lifts sig v ρ ns (.snoc as B) S ms
        (.snoc as' (B.rename (Ren.liftN a.params.length ρ.ren)))

end

/-! ## Liftings of Destructors

The lifting has the destructors of the codata type in whose results a parameter lifted or the type
itself has a position, each at the arguments of its own, their uses scaled by the grade of the
recursor times the factor of the result lifted, which bounds the uses of the observation by the
recursor that computes its result, and its result is the result lifted at the observation of `y`.
-/

/-- The parameter `p` of an argument of a destructor, in the lifting, used `r` times more, `r` being
the grade of the recursor times the factor of the result lifted. -/
def Parameter.scale (r : Grade) (p : Parameter) : Parameter := ⟨r * p.usage, p.requirement⟩

/-- `r · Θ`: the telescope `Θ` whose entries are used `r` times more, and whose variables the types
after them use with the least grade, which states nothing: the result of a destructor of a lifting
uses its arguments more than the result that it lifts.
RFC: `\mathsf{scale}_\Theta` -/
def Telescope.scale (r : Grade) : {Γ : Scope} → {ps : List Parameter} → Telescope k Γ ps →
    Telescope k Γ (ps.map (Parameter.scale r))
  | _, _, .nil => .nil
  | _, _, .cons _ p A Θ => .cons .unrestrictedUnrestricted (p.scale r) A (Θ.scale r)

/-- `p'`: the grade of the result of a destructor of a lifting whose motives have the quality `s`,
from the grade `p` of the destructor lifted: the grade of the mode of `p`, since an observation
reads the grade of its destructor by its mode only, without use at run time when the motives are
propositions.
RFC: `\mathsf{grade}_{\uparrow}` -/
def Lifting.resultGrade (s : Quality) (p : Grade) : Grade :=
  match s with
  | .type => p.mode.grade
  | .prop => (p.mode.mul .zeroOne).grade

theorem Lifting.resultGrade_run_eq_zero :
    ∀ (s : Quality) (p : Grade), p.run = .zero → (Lifting.resultGrade s p).run = .zero := by
  decide

/--
`Σ ⊢ d̄ ↑ y = d̄'`: the destructors `d̄'` are the destructors `d̄` of a codata type lifted at the
term `y` of this type, where `κ` is the sort of the lifting, `names` the names of the types of the
block of the codata type, at whose positions the result of each destructor is lifted, `o` gives the
observation of `y` by each destructor, `θ` these observations for the destructors before `d̄`, on
which `d̄` depend, and `ρ` the variables lifted and their motives.
-/
inductive Destructors.Lifts {Γ₀ : Scope} (sig : Signature) (v : Lifting.Variables) (κ : Universe k)
    (names : List Name) (o : Name → (ps : List Parameter) → Term k (Γ₀.extend ps.length)) :
    {Γ' : Scope} → Lifting k Γ' Γ₀ → {Ξ : Scope} → Subst k Γ₀ Ξ → {ns : List Name} →
      Destructors k Ξ ns → {ns' : List Name} → Destructors k Γ' ns' → Prop where
  /-- No destructor.
  RFC: `\uparrow_{\bar d\varepsilon}` -/
  | nil {Γ' : Scope} {ρ : Lifting k Γ' Γ₀} {Ξ : Scope} {θ : Subst k Γ₀ Ξ} :
      Destructors.Lifts sig v κ names o ρ @θ .nil .nil
  /-- A destructor whose result is lifted at the observation of `y` by it, at the nesting of this
  result in the block, which the lifting has, at its arguments used `r` times the factor `π` of the
  result lifted more, of the sorts that it records, with this result lifted, whose sort is that of
  the motives at the level of the result lifted.
  RFC: `\uparrow_{\bar d|}` -/
  | lifted {Γ' : Scope} {ρ : Lifting k Γ' Γ₀} {Ξ : Scope} {θ : Subst k Γ₀ Ξ} {d : Name}
      {ns ns' : List Name} {ps : List Parameter} {p q ς : Grade} {Θ : Telescope k Ξ ps}
      {κs : List (Universe k)}
      {B : Term k (Ξ.extend ps.length)} {κ_B : Universe k} {ψ : ResultOwnership Grade ps.length}
      {ds : Destructors k (.secondOrder ps ψ :: Ξ) ns} {B' : Term k (Γ'.extend ps.length)}
      {m : Lifting.Result k}
      {ds' : Destructors k
        (.secondOrder (ps.map (Parameter.scale (v.recursion * m.factor)))
          (Lifting.resultOwnership m.ownership _) :: Γ') ns'}
      (hB : Term.Lifts sig v (ρ.liftN ps.length) (B.blockNest names)
        ((o d ps).rename (Ren.liftN ps.length ρ.ren))
        (B.subst (Subst.liftN ps.length θ)) B' m)
      (hκ : (⟨v.quality, m.level⟩ : Universe k) ≼ κ)
      (hds : Destructors.Lifts sig v κ names o ρ.weaken
        (θ.snoc (e := .secondOrder ps ψ) (o d ps)) ds ds') :
      Destructors.Lifts sig v κ names o ρ @θ (.cons (d := d) p q ς Θ κs B κ_B ψ ds)
        (.cons (d := d) (Lifting.resultGrade v.quality p) .zero v.requirement
          (((Θ.subst θ).rename ρ.ren).scale (v.recursion * m.factor)) κs
          ((List.length_map (Parameter.scale (v.recursion * m.factor))).symm ▸ B')
          ⟨v.quality, m.level⟩ (Lifting.resultOwnership m.ownership _) ds')
  /-- A destructor in whose result no variable lifted has a position, nor a type of the block, which
  the lifting does not have.
  RFC: `\uparrow_{\bar d\notin}` -/
  | absent {Γ' : Scope} {ρ : Lifting k Γ' Γ₀} {Ξ : Scope} {θ : Subst k Γ₀ Ξ} {d : Name}
      {ns ns' : List Name} {ps : List Parameter} {p q ς : Grade} {Θ : Telescope k Ξ ps}
      {κs : List (Universe k)}
      {B : Term k (Ξ.extend ps.length)} {κ_B : Universe k} {ψ : ResultOwnership Grade ps.length}
      {ds : Destructors k (.secondOrder ps ψ :: Ξ) ns} {ds' : Destructors k Γ' ns'}
      (hB : (B.subst (Subst.liftN ps.length θ)).Unlifted (ρ.liftN ps.length))
      (hn : B.blockNest names = .plain)
      (hds : Destructors.Lifts sig v κ names o ρ (θ.snoc (e := .secondOrder ps ψ) (o d ps)) ds
        ds') :
      Destructors.Lifts sig v κ names o ρ @θ (.cons (d := d) p q ς Θ κs B κ_B ψ ds) ds'

/-! ## Signatures That Hold a Lifting

A signature holds a lifting when it declares it with the destructors that the relation gives the
destructors of the type lifted. -/

/-- `Σ; 𝒟 ⊢ D ↑_Π d̄'`: the destructors `d̄'` are those of the lifting of the type `D` of the type
declaration `decl` at its parameters at the positions `S`.
RFC: `\uparrow_{\mathcal{D}}` -/
def TypeDeclaration.Lifts (sig : Signature) (decl : TypeDeclaration) (D : Name) (S : List Nat)
    {ns : List Name}
    (body : decl.LiftingBody S ns) : Prop :=
  ∃ T ∈ decl.codataTypes, T.name = D ∧
    ∀ I : Instance (decl.sorts + 1) (decl.liftingGrades S),
      Destructors.Lifts sig I.liftingVariables (decl.liftingSort S I) decl.names
        (decl.liftedObservation D S.length I.lifted) (decl.liftingScope D S I)
        ((InstanceArgs.identity decl.scope).rename (Ren.weakenTop decl.varying)).toSubst
        ((T.body I.lifted).substLevels (Level.lifted S.length)) (body I)

/-- `D^Π ∈ Σ`: the signature holds the lifting of its codata type `D` at its parameters at the
positions `S`.
RFC: `\in_{\uparrow}` -/
def Signature.HasLifting (sig : Signature) (D : Name) (S : List Nat) : Prop :=
  ∃ (decl : TypeDeclaration) (ns : List Name)
    (body : decl.LiftingBody S ns),
    .typeDeclaration decl ∈ sig ∧ decl.Lifts sig D S body ∧
      .typeDeclaration (decl.lifting D S ns body) ∈ sig

/-- The signature `sig'` has the entries of `sig`, then liftings alone: each entry that it adds is
the lifting of a codata type at some of its parameters. -/
def Signature.LiftingExtension (sig sig' : Signature) : Prop :=
  ∃ added : Signature, sig' = added ++ sig ∧
    ∀ e ∈ added, ∃ (decl : TypeDeclaration) (F : Name) (S : List Nat) (ns : List Name)
      (body : decl.LiftingBody S ns), e = .typeDeclaration (decl.lifting F S ns body)

theorem Signature.LiftingExtension.refl (sig : Signature) : sig.LiftingExtension sig :=
  ⟨[], rfl, fun _ he => nomatch he⟩

theorem Signature.LiftingExtension.trans {sig₁ sig₂ sig₃ : Signature}
    (h : sig₁.LiftingExtension sig₂) (h' : sig₂.LiftingExtension sig₃) :
    sig₁.LiftingExtension sig₃ := by
  obtain ⟨added, rfl, h⟩ := h
  obtain ⟨added', rfl, h'⟩ := h'
  exact ⟨added' ++ added, (List.append_assoc ..).symm, fun e he =>
    (List.mem_append.1 he).elim (h' e) (h e)⟩

theorem Signature.LiftingExtension.subset {sig sig' : Signature} (h : sig.LiftingExtension sig') :
    sig ⊆ sig' := by
  obtain ⟨added, rfl, -⟩ := h
  exact List.subset_append_right added sig

end Sic.Core
