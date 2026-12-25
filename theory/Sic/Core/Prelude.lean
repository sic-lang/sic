module

public import Sic.Core.Nesting
public import Sic.Core.Substitution.Rules
import Sic.Core.Substitution.Levels
import Sic.Core.Syntax.Signature

/-!
# Prelude

This module defines the prelude of annex 12 of RFC 36: three type declarations that the type system
uses for its own needs, the unit `Unit`, the pair `Pair` and the type of positions `Step`, the
packing `⟨Θ⟩` of a telescope into nested pairs, the packing `⟨t̄⟩` of its arguments and the
unpacking of a term of a packing, with the commutation of these definitions with the renamings and
the substitutions; the typing of a corecursor reads them, and the modules
`Sic/Core/Typing/Prelude.lean`, `Sic/Core/Usage/Prelude.lean` and `Sic/Core/Ownership/Prelude.lean`
give their properties.

The packing lives in a universe, whatever the sorts of the entries of the telescope, so that a
recursor on it may build a term of any sort: a data type of propositions with a constructor has
motives that are propositions.
ADE have no prelude: their pairs and their unit are types of the theory, which a program names.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

/-! ## Declarations

The prelude declares the unit, the pair and the type of positions, and a signature holds the prelude
when it holds these three declarations. -/

/-- `mk : ε : ()`, the constructor of the unit. -/
def Prelude.unitMk : Constructor 0 0 1 [] :=
  { name := "mk", params := fun _ => [], fields := fun _ => .nil, fieldSorts := fun _ => [] }

/-- `Unit ⊕ ∅ ≔ mk : ε : ()`, the type of the unit, strictly positive in no parameter. -/
def Prelude.unitType : DataType 0 0 1 [] :=
  { name := "Unit", positive := fun _ => false, constructors := [Prelude.unitMk] }

/-- `data.{; l; | ⊤} ε : U_l where Unit ⊕ ∅ ≔ mk : ε : ()`: the unit, at each level.
RFC: `\mathsf{prelude}.\mathsf{Unit}`

ADE: [`Unitʷ`][ADE], in `Definition/Untyped.agda`.

ADE: [`Unitˢ`][ADE], in `Definition/Untyped.agda`. -/
def Prelude.unit : TypeDeclaration where
  sorts := 0
  levels := 1
  grades := 0
  constraint _ := True
  uniformScope := []
  params _ := .empty
  varying := 0
  sort _ := ⟨.type, .var 0⟩
  body := .data [Prelude.unitType]

/-- The ownership of the result of the second parameter `X` of the pair, a type, which states
nothing. -/
def Prelude.pairOwnership : ResultOwnership Grade 1 :=
  ⟨some .unrestrictedUnrestricted, fun _ => none⟩

/-- The scope of the parameters of the pair, `A` and `X`, the last one first: `X` is a second-order
variable over a variable `x : A`, whose uses in `X` its grade `ωωᵖ` does not bound, since the scope
of the parameters is the same at all the instances. -/
abbrev Prelude.pairScope : Scope :=
  [.secondOrder [⟨.unrestrictedUnrestricted, .unrestrictedUnrestricted⟩] Prelude.pairOwnership,
    .var]

/-- `mk : (x : A ▶ p; ωωᵖ ◀ r, y : X[x] ▶ 11ᵖ; 00ᵖ ◀ 11ᵖ) : (s_{l₁}, U_{l₂})`, the constructor of
the pair. -/
def Prelude.pairMk : Constructor 1 2 2 Prelude.pairScope where
  name := "mk"
  params ι := [⟨ι.grades 0, ι.grades 1⟩, ⟨Grade.one, Grade.one⟩]
  fields ι := .cons .unrestrictedUnrestricted ⟨ι.grades 0, ι.grades 1⟩ (.var₀ (.succ .zero))
    (.cons Grade.zero ⟨Grade.one, Grade.one⟩
      (.var (.succ .zero) (.cons (.var₀ .zero) .nil)) .nil)
  fieldSorts ι := [⟨ι.sorts 0, .var 0⟩, ⟨.type, .var 1⟩]

/-- `Pair ⊕ {X} ≔ mk : …`, the type of the pair, strictly positive in `X` alone,
since the type of its second field depends on its first one, of type `A`. -/
def Prelude.pairType : DataType 1 2 2 Prelude.pairScope :=
  { name := "Pair", positive := (· == 1), constructors := [Prelude.pairMk] }

/-- `data.{s; l₁, l₂; p, r | s = Ω → ⌞p⌟ ≠ 11ᵐ} (A : s_{l₁},
X : (x : A ▶ ωωᵖ; ωωᵖ ◀ ωωᵖ ⊢ U_{l₂} ◀ ωωᵖ))
: U_{l₁ ⊔ l₂} where
Pair ⊕ {X} ≔ mk : (x : A ▶ p; ωωᵖ ◀ r, y : X[x] ▶ 11ᵖ; 00ᵖ ◀ 11ᵖ) : (s_{l₁}, U_{l₂})`:
the pair of a term of `A`, of any sort, used with the grade `p` and of the requirement `r`, and of a
term of `X[x]`, used once, in a universe; the constraint admits the instances where a proposition
`A` has a grade without use at run time, which the formation requires.
RFC: `\mathsf{prelude}.\mathsf{Pair}`

ADE: [`Σʷ_,_▷_▹_`][ADE], in `Definition/Untyped.agda`.

ADE: [`Σˢ_,_▷_▹_`][ADE], in `Definition/Untyped.agda`. -/
def Prelude.pair : TypeDeclaration where
  sorts := 1
  levels := 2
  grades := 2
  constraint ι := ι.sorts 0 = .prop → (ι.grades 0).mode ≠ .oneOne
  uniformScope := Prelude.pairScope
  params ι := (Context.empty.var (.sort ⟨ι.sorts 0, .var 0⟩)).secondOrder
    (.cons .unrestrictedUnrestricted ⟨.unrestrictedUnrestricted, .unrestrictedUnrestricted⟩
      (.var₀ .zero) .nil)
    (.sort ⟨.type, .var 1⟩) Prelude.pairOwnership
  varying := 0
  sort _ := ⟨.type, .max (.var 0) (.var 1)⟩
  body := .data [Prelude.pairType]

/-- The scope of the parameters of the type of positions, `A` and `B`, the last one first. -/
abbrev Prelude.stepScope : Scope := [.var, .var]

/-- `next : (x : A ▶ p; 00ᵖ ◀ 11ᵖ) : (U_{l₁})`, the constructor of a new state, which requires the
ownership of a new value, that of every packing of arguments. -/
def Prelude.stepNext : Constructor 1 3 2 Prelude.stepScope where
  name := "next"
  params ι := [⟨ι.grades 0, Grade.one⟩]
  fields ι := .cons Grade.zero ⟨ι.grades 0, Grade.one⟩ (.var₀ (.succ .zero)) .nil
  fieldSorts _ := [⟨.type, .var 0⟩]

/-- `done : (x : B ▶ q; 00ᵖ ◀ r) : (s_{l₂})`, the constructor of a term already built, which
requires the ownership `r`. -/
def Prelude.stepDone : Constructor 1 3 2 Prelude.stepScope where
  name := "done"
  params ι := [⟨ι.grades 1, ι.grades 2⟩]
  fields ι := .cons Grade.zero ⟨ι.grades 1, ι.grades 2⟩ (.var₀ .zero) .nil
  fieldSorts ι := [⟨ι.sorts 0, .var 1⟩]

/-- `Step ⊕ {A, B} ≔ next : … | done : …`, the type of positions, strictly positive in `A` and `B`.
-/
def Prelude.stepType : DataType 1 3 2 Prelude.stepScope :=
  { name := "Step", positive := fun _ => true,
    constructors := [Prelude.stepNext, Prelude.stepDone] }

/-- `data.{s; l₁, l₂; p, q, r | s = Ω → ⌞q⌟ ≠ 11ᵐ} (A : U_{l₁}, B : s_{l₂}) : U_{l₁ ⊔ l₂}
where Step ⊕ {A, B} ≔
next : (x : A ▶ p; 00ᵖ ◀ 11ᵖ) : (U_{l₁}) | done : (x : B ▶ q; 00ᵖ ◀ r) : (s_{l₂})`:
the type of the positions of a corecursor, either a new state of `A`, used with the grade `p`, of
the ownership of a new value, or a term of `B`, of any sort, already built, used with the grade `q`,
of the ownership `r`, in a universe; the constraint admits the instances where a proposition `B` has
a grade without use at run time.
RFC: `\mathsf{prelude}.\mathsf{Step}` -/
def Prelude.step : TypeDeclaration where
  sorts := 1
  levels := 2
  grades := 3
  constraint ι := ι.sorts 0 = .prop → (ι.grades 1).mode ≠ .oneOne
  uniformScope := Prelude.stepScope
  params ι := (Context.empty.var (.sort ⟨.type, .var 0⟩)).var (.sort ⟨ι.sorts 0, .var 1⟩)
  varying := 0
  sort _ := ⟨.type, .max (.var 0) (.var 1)⟩
  body := .data [Prelude.stepType]

/-- The prelude, the last declaration first.
RFC: `\mathsf{prelude}_\Sigma` -/
def Signature.prelude : Signature :=
  [.typeDeclaration Prelude.step, .typeDeclaration Prelude.pair, .typeDeclaration Prelude.unit]

/-- `Σ ∋ prelude`: the signature holds the declarations of the prelude.
RFC: `\mathsf{prelude}_\in` -/
def Signature.HasPrelude (sig : Signature) : Prop := ∀ e ∈ Signature.prelude, e ∈ sig

theorem Signature.hasPrelude_prelude : Signature.prelude.HasPrelude := fun _ h => h

/-! ## Packing

A telescope packs into the nested pairs of its entries, which end with the unit, and its arguments
into the nested pairs of their terms, instances of the data types of a signature that holds the
prelude.
The packing commutes with the renamings and the substitutions. -/

variable {k : Nat}

/-- `level_κ̄(l) = l₁ ⊔ (… ⊔ (lₙ ⊔ l))`: the level of the packing of a telescope whose entries live
in the sorts `κ̄`, of levels `l̄`, below the level `l`.
RFC: `\mathsf{level}_{\bar\kappa}` -/
def Telescope.packLevel (κs : List (Universe k)) (l : Level k) : Level k :=
  κs.foldr (fun κ l' => .max κ.level l') l

/-- The arguments `(A, x. B)` of an instance of the pair. -/
abbrev Prelude.pairArgs {Γ : Scope} (A : Term k Γ) (B : Term k (.var :: Γ)) :
    InstanceArgs k Γ Prelude.pairScope :=
  .snoc (.snoc .nil A) B

/-- `⟨Θ⟩_{κ̄; l}`: the telescope `Θ`, whose entries live in the sorts `κ̄`, packed in the universe
`U_l`, the nested pairs of its entries, with their grades and their requirements, which end with the
unit of `U_l`; the Lean takes `U_l` for a sort that `κ̄` lacks, a case that the judgment
`Σ; Γ ⊢ Θ : κ̄ ≤ l` excludes.
RFC: `\mathsf{pack}_\Theta` -/
def Telescope.pack {Γ : Scope} : {ps : List Parameter} → Telescope k Γ ps → List (Universe k) →
    Level k → Term k Γ
  | [], .nil, _, l => .inst "Unit" [] [l] [] .nil
  | _ :: _, .cons _ p A Θ, κs, l =>
    .inst "Pair" [(κs.headD ⟨.type, l⟩).quality]
      [(κs.headD ⟨.type, l⟩).level, Telescope.packLevel κs.tail l] [p.usage, p.requirement]
      (Prelude.pairArgs A (Θ.pack κs.tail l))

/-- `⟨t̄⟩_{Θ; κ̄; l}`: the arguments `t̄` of the telescope `Θ`, whose entries live in the sorts
`κ̄`, packed as a term of `⟨Θ⟩_{κ̄; l}`, the nested pairs of the arguments, which end with the unit
of `U_l`; each pair carries its instance, which the rest of the telescope, instantiated by the
arguments before it, gives.
RFC: `\mathsf{pack}_{\bar t}` -/
def Args.pack {Γ : Scope} : {ps : List Parameter} → Args k Γ ps → Telescope k Γ ps →
    List (Universe k) → Level k → Term k Γ
  | [], .nil, .nil, _, l => .ctor "Unit" [] [l] [] .nil "mk" .nil
  | _ :: _, .cons t ts, .cons _ p A Θ, κs, l =>
    .ctor "Pair" [(κs.headD ⟨.type, l⟩).quality]
      [(κs.headD ⟨.type, l⟩).level, Telescope.packLevel κs.tail l] [p.usage, p.requirement]
      (Prelude.pairArgs A (Θ.pack κs.tail l)) "mk"
      (.cons t (.cons (ts.pack (Θ.subst₀ (Subst₀.single t)) κs.tail l) .nil))

/-- `Pair.{s; l₁, l₂; p, r} (A, x. B)`: the instance of the pair at the sort `κ = s_{l₁}`. -/
abbrev Prelude.pairInst {Γ : Scope} (κ : Universe k) (l₂ : Level k) (p r : Grade) (A : Term k Γ)
    (B : Term k (.var :: Γ)) : Term k Γ :=
  .inst "Pair" [κ.quality] [κ.level, l₂] [p, r] (Prelude.pairArgs A B)

/-- The default proofs of the memberships hold for the declarations of the prelude, each of which
holds one data type. -/
theorem Signature.HasPrelude.of_mem {sig : Signature} (hpre : sig.HasPrelude)
    {decl : TypeDeclaration} {T : DataType decl.sorts decl.grades decl.levels decl.scope}
    (he : .typeDeclaration decl ∈ Signature.prelude := by simp [Signature.prelude])
    (hT : T ∈ decl.dataTypes := by exact List.mem_singleton_self _) :
    sig.HasDataType T.name decl T :=
  ⟨hpre _ he, hT, rfl⟩

theorem Signature.HasPrelude.pair {sig : Signature} (hpre : sig.HasPrelude) :
    sig.HasDataType "Pair" Prelude.pair Prelude.pairType :=
  hpre.of_mem

theorem Signature.HasPrelude.unit {sig : Signature} (hpre : sig.HasPrelude) :
    sig.HasDataType "Unit" Prelude.unit Prelude.unitType :=
  hpre.of_mem

theorem Signature.HasPrelude.step {sig : Signature} (hpre : sig.HasPrelude) :
    sig.HasDataType "Step" Prelude.step Prelude.stepType :=
  hpre.of_mem

theorem Prelude.pairSecond {Γ : Scope} (B : Term k (.var :: Γ)) :
    (B.rename (Ren.liftN 1 Ren.weaken)).instantiate
      (ps := [⟨.unrestrictedUnrestricted, .unrestrictedUnrestricted⟩])
      (.cons (Term.var₀ .zero) .nil) =
      B :=
  Term.subst₀_single_zero_rename_lift_weaken B

theorem Telescope.pack_subst : {Γ Δ : Scope} → {ps : List Parameter} → (θ : Subst k Γ Δ) →
    (Θ : Telescope k Δ ps) → (κs : List (Universe k)) → (l : Level k) →
      (Θ.pack κs l).subst θ = (Θ.subst θ).pack κs l
  | _, _, [], _, .nil, _, _ => rfl
  | _, _, _ :: _, θ, .cons _ _ A Θ, κs, l => by
    show Term.inst _ _ _ _
      (Prelude.pairArgs (A.subst θ) ((Θ.pack κs.tail l).subst (Subst.lift θ))) = _
    rw [Telescope.pack_subst (Subst.lift θ) Θ]
    rfl

theorem Telescope.pack_rename {Γ Δ : Scope} {ps : List Parameter} (α : Ren Γ Δ)
    (Θ : Telescope k Δ ps) (κs : List (Universe k)) (l : Level k) :
    (Θ.pack κs l).rename α = (Θ.rename α).pack κs l := by
  rw [Term.rename_eq_subst, Telescope.rename_eq_subst, Telescope.pack_subst]

theorem Telescope.pack_subst₀ {Γ Δ : Scope} {ps : List Parameter} (σ : Subst₀ k Γ Δ)
    (Θ : Telescope k Δ ps) (κs : List (Universe k)) (l : Level k) :
    (Θ.pack κs l).subst₀ σ = (Θ.subst₀ σ).pack κs l := by
  rw [Term.subst₀_eq_subst, Telescope.subst₀_eq_subst, Telescope.pack_subst]

theorem Args.pack_rename : {Γ Δ : Scope} → {ps : List Parameter} → (α : Ren Γ Δ) →
    (ts : Args k Δ ps) → (Θ : Telescope k Δ ps) → (κs : List (Universe k)) → (l : Level k) →
      (ts.pack Θ κs l).rename α = (ts.rename α).pack (Θ.rename α) κs l
  | _, _, [], _, .nil, .nil, _, _ => rfl
  | _, _, _ :: _, α, .cons t ts, .cons _ p A Θ, κs, l => by
    have h₁ := Args.pack_rename α ts (Θ.subst₀ (Subst₀.single t)) κs.tail l
    have h₂ := Telescope.subst₀_rename_comm_of (σ₁ := Subst₀.single t) (α₁ := α)
      (σ₂ := Subst₀.single (t.rename α)) (α₂ := Ren.lift α) (fun x => by cases x <;> rfl) Θ
    have h₃ := Telescope.pack_rename (Ren.lift α) Θ κs.tail l
    show Term.ctor _ _ _ _
      (Prelude.pairArgs (A.rename α) ((Θ.pack κs.tail l).rename (Ren.lift α))) _
      (.cons (t.rename α)
        (.cons ((ts.pack (Θ.subst₀ (Subst₀.single t)) κs.tail l).rename α) .nil)) = _
    rw [h₁, h₂, h₃]
    rfl

theorem Args.pack_subst : {Γ Δ : Scope} → {ps : List Parameter} → (θ : Subst k Γ Δ) →
    (ts : Args k Δ ps) → (Θ : Telescope k Δ ps) → (κs : List (Universe k)) → (l : Level k) →
      (ts.pack Θ κs l).subst θ = (ts.subst θ).pack (Θ.subst θ) κs l
  | _, _, [], _, .nil, .nil, _, _ => rfl
  | _, _, _ :: _, θ, .cons t ts, .cons _ p A Θ, κs, l => by
    have h₁ := Args.pack_subst θ ts (Θ.subst₀ (Subst₀.single t)) κs.tail l
    have h₂ := Telescope.subst_subst₀_of (Subst₀.Swaps.single t θ) Θ
    have h₃ := Telescope.pack_subst (Subst.lift θ) Θ κs.tail l
    show Term.ctor _ _ _ _
      (Prelude.pairArgs (A.subst θ) ((Θ.pack κs.tail l).subst (Subst.lift θ))) _
      (.cons (t.subst θ)
        (.cons ((ts.pack (Θ.subst₀ (Subst₀.single t)) κs.tail l).subst θ) .nil)) = _
    rw [h₁, h₂, h₃]
    rfl

/-! ## Unpacking

A term of a packing unpacks into the terms of the entries, by a recursor on each pair and then on
the unit, which commutes with the substitutions. -/

/-- `unpack_r t : ⟨Θ⟩_{κ̄; l} return C : κ with u`: the term `u`, over the variables of the
telescope `Θ`, at the terms that the packed term `t` holds, by a recursor on each pair, then on the
unit, each using its term with the grade `r`, with the motive `C` of the sort `κ`, which does not
depend on the term eliminated; the pair and the unit have no nested field, and these recursors carry
the ownership `11ᵖ` for the results of such fields.
RFC: `\mathsf{unpack}`

ADE: [`prodrec`][ADE], in `Definition/Untyped.agda`.

ADE: [`unitrec`][ADE], in `Definition/Untyped.agda`. -/
def Term.unpack (r : Grade) : {Γ : Scope} → {ps : List Parameter} → Term k Γ →
    Telescope k Γ ps → List (Universe k) → Level k → Universe k → Term k Γ →
    Term k (Γ.extend ps.length) →
      Term k Γ
  | _, [], t, .nil, _, l, κ, C, u =>
    .recursor r Grade.one Grade.one "Unit" [] [l] [] .nil t κ (.cons 0 (C.rename Ren.weaken) .nil)
      (.cons 0 0 0 #v[] u .nil)
  | _, _ :: ps, t, .cons _ p A Θ, κs, l, κ, C, u =>
    .recursor r Grade.one Grade.one "Pair" [(κs.headD ⟨.type, l⟩).quality]
      [(κs.headD ⟨.type, l⟩).level, Telescope.packLevel κs.tail l] [p.usage, p.requirement]
      (Prelude.pairArgs A (Θ.pack κs.tail l)) t κ (.cons 0 (C.rename Ren.weaken) .nil)
      (.cons 0 2 0 #v[] (Term.unpack r (.var₀ .zero) (Θ.rename Ren.weaken) κs.tail l κ
        (C.rename (Ren.weakenN 2)) (u.rename (Ren.liftN ps.length Ren.weaken))) .nil)

theorem Term.unpack_subst₀ (r : Grade) : {Γ Δ : Scope} → {ps : List Parameter} →
    (σ : Subst₀ k Γ Δ) → (u : Term k Δ) → (Θ : Telescope k Δ ps) → (κs : List (Universe k)) →
    (l : Level k) → (κ : Universe k) → (C : Term k Δ) → (b : Term k (Δ.extend ps.length)) →
      (Term.unpack r u Θ κs l κ C b).subst₀ σ =
        Term.unpack r (u.subst₀ σ) (Θ.subst₀ σ) κs l κ (C.subst₀ σ) (b.subst₀ (Subst₀.liftN _ σ))
  | _, _, [], σ, u, .nil, _, l, κ, C, b => by
    show Term.recursor r Grade.one Grade.one "Unit" [] [l] [] .nil (u.subst₀ σ) κ
      (.cons 0 ((C.rename Ren.weaken).subst₀ (Subst₀.lift σ)) .nil)
      (.cons 0 0 0 #v[] (b.subst₀ σ) .nil) =
      Term.recursor r Grade.one Grade.one "Unit" [] [l] [] .nil (u.subst₀ σ) κ
      (.cons 0 ((C.subst₀ σ).rename Ren.weaken) .nil) (.cons 0 0 0 #v[] (b.subst₀ σ) .nil)
    exact congrArg
      (fun X => Term.recursor r Grade.one Grade.one "Unit" [] [l] [] .nil (u.subst₀ σ) κ
        (.cons 0 X .nil) (.cons 0 0 0 #v[] (b.subst₀ σ) .nil))
      (Term.rename_weaken_subst₀_lift σ C)
  | _, _, _ :: ps, σ, u, .cons _ p A Θ, κs, l, κ, C, b => by
    show Term.recursor r Grade.one Grade.one "Pair" _ _ _
      (Prelude.pairArgs (A.subst₀ σ) ((Θ.pack κs.tail l).subst₀ (Subst₀.lift σ))) (u.subst₀ σ) κ
      (.cons 0 ((C.rename Ren.weaken).subst₀ (Subst₀.lift σ)) .nil)
      (.cons 0 2 0 #v[] ((Term.unpack r (.var₀ .zero) (Θ.rename Ren.weaken) κs.tail l κ
        (C.rename (Ren.weakenN 2)) (b.rename (Ren.liftN ps.length Ren.weaken))).subst₀
          (Subst₀.lift (Subst₀.lift σ))) .nil) = _
    have h₁ := Telescope.pack_subst₀ (Subst₀.lift σ) Θ κs.tail l
    have h₂ := Term.rename_weaken_subst₀_lift (b := .var) σ C
    have h₃ := Term.unpack_subst₀ r (Subst₀.lift (Subst₀.lift σ)) (.var₀ .zero)
      (Θ.rename Ren.weaken) κs.tail l κ (C.rename (Ren.weakenN 2))
      (b.rename (Ren.liftN ps.length Ren.weaken))
    have h₅ := (Telescope.subst₀_rename_comm_of (σ₁ := Subst₀.lift (e := .var) σ)
      (α₁ := Ren.weaken (e := .var)) (σ₂ := Subst₀.lift (e := .var) (Subst₀.lift (e := .var) σ))
      (α₂ := Ren.weaken (e := .var)) (fun _ => rfl) Θ).symm
    have h₆ := (Term.subst₀_rename_comm_of (σ₁ := σ) (α₁ := Ren.weakenN 2)
      (σ₂ := Subst₀.lift (e := .var) (Subst₀.lift (e := .var) σ)) (α₂ := Ren.weakenN 2) (fun x => by
        show _ = ((σ x).rename Ren.weaken).rename Ren.weaken
        rw [Val.rename_rename_of (α₁ := Ren.weaken) (α₂ := Ren.weaken) (α₃ := Ren.weakenN 2)
          (fun _ => rfl)]
        rfl) C).symm
    have h₇ := (Term.subst₀_rename_comm_of (σ₁ := Subst₀.liftN ps.length (Subst₀.lift σ))
      (α₁ := Ren.liftN ps.length (Ren.weaken (e := .var)))
      (σ₂ := Subst₀.liftN ps.length (Subst₀.lift (e := .var) (Subst₀.lift (e := .var) σ)))
      (α₂ := Ren.liftN ps.length (Ren.weaken (e := .var)))
      (Subst₀.liftN_rename_comm_of ps.length (fun _ => rfl)) b).symm
    show _ = Term.recursor r Grade.one Grade.one "Pair" _ _ _
      (Prelude.pairArgs (A.subst₀ σ) ((Θ.subst₀ (Subst₀.lift σ)).pack κs.tail l)) (u.subst₀ σ) κ
      (.cons 0 ((C.subst₀ σ).rename Ren.weaken) .nil)
      (.cons 0 2 0 #v[] (Term.unpack r (.var₀ .zero) ((Θ.subst₀ (Subst₀.lift σ)).rename Ren.weaken)
        κs.tail l κ ((C.subst₀ σ).rename (Ren.weakenN 2))
        ((b.subst₀ (Subst₀.liftN ps.length (Subst₀.lift σ))).rename
          (Ren.liftN ps.length Ren.weaken))) .nil)
    rw [h₁]
    let F := fun (X : Term k (.var :: _)) (Y : Term k (.var :: .var :: _)) =>
      Term.recursor r Grade.one Grade.one "Pair" [(κs.headD ⟨.type, l⟩).quality]
        [(κs.headD ⟨.type, l⟩).level, Telescope.packLevel κs.tail l] [p.usage, p.requirement]
        (Prelude.pairArgs (A.subst₀ σ) ((Θ.subst₀ (Subst₀.lift σ)).pack κs.tail l)) (u.subst₀ σ) κ
        (.cons 0 X .nil) (.cons 0 2 0 #v[] Y .nil)
    refine (congrArg (fun X => F X _) h₂).trans (congrArg (F _) (h₃.trans ?_))
    rw [h₅]
    erw [h₆, h₇]
    rfl

theorem Term.unpack_branch_instantiate (r : Grade) {Γ : Scope} {p : Parameter} {ps : List Parameter}
    (t P : Term k Γ) (Θ : Telescope k (.var :: Γ) ps) (κs : List (Universe k)) (l : Level k)
    (κ : Universe k) (C : Term k Γ) (b : Term k (Scope.extend (.var :: Γ) ps.length)) :
    (Term.unpack r (.var₀ .zero) (Θ.rename Ren.weaken) κs l κ (C.rename (Ren.weakenN 2))
      (b.rename (Ren.liftN ps.length Ren.weaken))).instantiate
        (ps := [p, ⟨Grade.one, Grade.one⟩]) (.cons t (.cons P .nil)) =
      Term.unpack r P (Θ.subst₀ (Subst₀.single t)) κs l κ C
        (b.subst₀ (Subst₀.liftN ps.length (Subst₀.single t))) := by
  show ((Term.unpack r (.var₀ .zero) (Θ.rename Ren.weaken) κs l κ (C.rename (Ren.weakenN 2))
      (b.rename (Ren.liftN ps.length Ren.weaken))).subst₀ (Subst₀.lift (Subst₀.single t))).subst₀
        (Subst₀.single P) = _
  have h₁ := (Telescope.subst₀_rename_comm_of (σ₁ := Subst₀.single t)
    (α₁ := Ren.weaken (e := .var)) (σ₂ := Subst₀.lift (e := .var) (Subst₀.single t))
    (α₂ := Ren.weaken (e := .var)) (fun _ => rfl) Θ).symm
  have h₂ : (C.rename (Ren.weakenN 2)).subst₀ (Subst₀.lift (e := .var) (Subst₀.single t)) =
      C.rename Ren.weaken :=
    (Term.subst₀_rename_of (σ := Subst₀.lift (e := .var) (Subst₀.single t)) (α := Ren.weakenN 2)
      (σ' := fun x => .var (Ren.weaken x)) (fun _ => rfl) C).trans
      (Term.subst₀_eq_rename_of (fun _ => rfl) C)
  have h₃ := (Term.subst₀_rename_comm_of (σ₁ := Subst₀.liftN ps.length (Subst₀.single t))
    (α₁ := Ren.liftN ps.length (Ren.weaken (e := .var)))
    (σ₂ := Subst₀.liftN ps.length (Subst₀.lift (e := .var) (Subst₀.single t)))
    (α₂ := Ren.liftN ps.length (Ren.weaken (e := .var)))
    (Subst₀.liftN_rename_comm_of ps.length (fun _ => rfl)) b).symm
  have h₄ : ((Θ.subst₀ (Subst₀.single t)).rename Ren.weaken).subst₀ (Subst₀.single P) =
      Θ.subst₀ (Subst₀.single t) :=
    (Telescope.subst₀_rename_of (σ := Subst₀.single P) (α := Ren.weaken) (σ' := Subst₀.id)
      (fun _ => rfl) _).trans
      (Telescope.subst₀_id_of (σ := Subst₀.id) (fun _ => rfl) _)
  have h₅ : ((b.subst₀ (Subst₀.liftN ps.length (Subst₀.single t))).rename
      (Ren.liftN ps.length Ren.weaken)).subst₀ (Subst₀.liftN ps.length (Subst₀.single P)) =
      b.subst₀ (Subst₀.liftN ps.length (Subst₀.single t)) :=
    (Term.subst₀_rename_of (σ := Subst₀.liftN ps.length (Subst₀.single P))
      (α := Ren.liftN ps.length Ren.weaken) (σ' := Subst₀.liftN ps.length Subst₀.id)
      (Subst₀.liftN_rename_of ps.length (fun _ => rfl)) _).trans
      (Term.subst₀_id_of (Subst₀.liftN_id_of ps.length (fun _ => rfl)) _)
  rw [Term.unpack_subst₀, h₁]
  erw [h₂, h₃]
  rw [Term.unpack_subst₀, h₄, Term.subst₀_single_rename_weaken]
  erw [h₅]
  rfl

theorem Term.unpack_subst (r : Grade) : {Γ Δ : Scope} → {ps : List Parameter} →
    (θ : Subst k Γ Δ) → (u : Term k Δ) → (Θ : Telescope k Δ ps) → (κs : List (Universe k)) →
    (l : Level k) → (κ : Universe k) → (C : Term k Δ) → (b : Term k (Δ.extend ps.length)) →
      (Term.unpack r u Θ κs l κ C b).subst θ =
        Term.unpack r (u.subst θ) (Θ.subst θ) κs l κ (C.subst θ) (b.subst (Subst.liftN _ θ))
  | _, _, [], θ, u, .nil, _, l, κ, C, b => by
    show Term.recursor r Grade.one Grade.one "Unit" [] [l] [] .nil (u.subst θ) κ
      (.cons 0 ((C.rename Ren.weaken).subst (Subst.lift θ)) .nil)
      (.cons 0 0 0 #v[] (b.subst θ) .nil) =
      Term.recursor r Grade.one Grade.one "Unit" [] [l] [] .nil (u.subst θ) κ
      (.cons 0 ((C.subst θ).rename Ren.weaken) .nil) (.cons 0 0 0 #v[] (b.subst θ) .nil)
    exact congrArg
      (fun X => Term.recursor r Grade.one Grade.one "Unit" [] [l] [] .nil (u.subst θ) κ
        (.cons 0 X .nil) (.cons 0 0 0 #v[] (b.subst θ) .nil))
      (Term.subst_lift_rename_weaken θ C)
  | _, _, _ :: ps, θ, u, .cons _ p A Θ, κs, l, κ, C, b => by
    show Term.recursor r Grade.one Grade.one "Pair" _ _ _
      (Prelude.pairArgs (A.subst θ) ((Θ.pack κs.tail l).subst (Subst.lift θ))) (u.subst θ) κ
      (.cons 0 ((C.rename Ren.weaken).subst (Subst.lift θ)) .nil)
      (.cons 0 2 0 #v[] ((Term.unpack r (.var₀ .zero) (Θ.rename Ren.weaken) κs.tail l κ
        (C.rename (Ren.weakenN 2)) (b.rename (Ren.liftN ps.length Ren.weaken))).subst
          (Subst.lift (Subst.lift θ))) .nil) = _
    have h₁ := Telescope.pack_subst (Subst.lift θ) Θ κs.tail l
    have h₂ := Term.subst_lift_rename_weaken (e := .var) θ C
    have h₃ := Term.unpack_subst r (Subst.lift (Subst.lift θ)) (.var₀ .zero) (Θ.rename Ren.weaken)
      κs.tail l κ (C.rename (Ren.weakenN 2)) (b.rename (Ren.liftN ps.length Ren.weaken))
    have h₅ := (Telescope.subst_lift_rename_weaken (e := .var) (Subst.lift (e := .var) θ) Θ).symm
    have h₆ := (Term.subst_liftN_rename_weakenN 2 θ C).symm
    have h₇ : (b.subst (Subst.liftN ps.length (Subst.lift (e := .var) θ))).rename
        (Ren.liftN ps.length (Ren.weaken (e := .var))) =
        (b.rename (Ren.liftN ps.length (Ren.weaken (e := .var)))).subst
          (Subst.liftN ps.length (Subst.lift (e := .var) (Subst.lift (e := .var) θ))) :=
      (Term.rename_subst_of (fun _ => rfl) b).trans
        (Term.subst_rename_of (Subst.liftN_rename_comm_of ps.length (fun _ => rfl)) b).symm
    show _ = Term.recursor r Grade.one Grade.one "Pair" _ _ _
      (Prelude.pairArgs (A.subst θ) ((Θ.subst (Subst.lift θ)).pack κs.tail l)) (u.subst θ) κ
      (.cons 0 ((C.subst θ).rename Ren.weaken) .nil)
      (.cons 0 2 0 #v[] (Term.unpack r (.var₀ .zero) ((Θ.subst (Subst.lift θ)).rename Ren.weaken)
        κs.tail l κ ((C.subst θ).rename (Ren.weakenN 2))
        ((b.subst (Subst.liftN ps.length (Subst.lift θ))).rename
          (Ren.liftN ps.length Ren.weaken))) .nil)
    rw [h₁]
    let F := fun (X : Term k (.var :: _)) (Y : Term k (.var :: .var :: _)) =>
      Term.recursor r Grade.one Grade.one "Pair" [(κs.headD ⟨.type, l⟩).quality]
        [(κs.headD ⟨.type, l⟩).level, Telescope.packLevel κs.tail l] [p.usage, p.requirement]
        (Prelude.pairArgs (A.subst θ) ((Θ.subst (Subst.lift θ)).pack κs.tail l)) (u.subst θ) κ
        (.cons 0 X .nil) (.cons 0 2 0 #v[] Y .nil)
    refine (congrArg (fun X => F X _) h₂).trans (congrArg (F _) (h₃.trans ?_))
    erw [h₅, h₆, h₇]
    rfl

/-! ### Packing of the Variables

A term over a term of a packing, at the packing of the variables of the telescope, unpacks the pair
of the first entry into this entry and the packing of the rest. -/

/-- `t[⟨x̄⟩ / z]`: the term `t`, over a term `z` of the packing of the telescope `Θ`, at the packing
of the variables of `Θ`, under them. -/
def Term.atPack {Γ : Scope} {ps : List Parameter} (t : Term k (.var :: Γ)) (Θ : Telescope k Γ ps)
    (κs : List (Universe k)) (l : Level k) : Term k (Γ.extend ps.length) :=
  (t.rename (Ren.lift (Ren.weakenN ps.length))).subst₀
    (Subst₀.single ((Args.bound ps).pack (Θ.rename (Ren.weakenN ps.length)) κs l))

theorem Term.atPack_pair {Γ : Scope} {p : Parameter} {ps : List Parameter} (q : Grade)
    (A : Term k Γ) (Θ : Telescope k (.var :: Γ) ps) (κA : Universe k) (κs : List (Universe k))
    (l : Level k) (e : Term k (.var :: Γ)) :
    ((e.atCtor "Pair" [κA.quality] [κA.level, Telescope.packLevel κs l] [p.usage, p.requirement]
      (Prelude.pairArgs A (Θ.pack κs l)) "mk"
      [⟨p.usage, p.requirement⟩, ⟨Grade.one, Grade.one⟩]).rename
        (Ren.lift (Ren.weaken (e := .var)))).atPack (Θ.rename Ren.weaken) κs l =
      (e.atPack (.cons q p A Θ) (κA :: κs) l).rename
        (Ren.liftN ps.length (Ren.weaken (e := .var))) := by
  let skipFieldsAndRest : Ren ((Scope.extend (.var :: .var :: Γ) ps.length)) Γ :=
    fun v => Var.weakenN ps.length (Var.succ (Var.succ v))
  have skipFieldsAndRest_eq : ∀ {a} (v : Var Γ a), Ren.liftN ps.length (Ren.weaken (e := .var))
      (Ren.weakenN (Γ := Γ) (ps.length + 1) v) = skipFieldsAndRest v :=
    fun v => Ren.liftN_weakenN ps.length Ren.weaken v.succ
  let MK : Term k (.var :: .var :: Γ) := .ctor "Pair" [κA.quality]
    [κA.level, Telescope.packLevel κs l] [p.usage, p.requirement]
    ((Prelude.pairArgs A (Θ.pack κs l)).rename (Ren.weakenN 2)) "mk"
    (Args.bound (Γ := Γ) [⟨p.usage, p.requirement⟩, ⟨Grade.one, Grade.one⟩]).terms
  let PK' := (Args.bound (k := k) (Γ := .var :: .var :: Γ) ps).pack
    ((Θ.rename Ren.weaken).rename (Ren.weakenN ps.length)) κs l
  let PK := (Args.bound (k := k) (Γ := Γ) (p :: ps)).pack
    ((Telescope.cons q p A Θ).rename (Ren.weakenN (ps.length + 1))) (κA :: κs) l
  have hL : ((((e.rename (Ren.lift (Ren.weakenN 2))).subst₀ (Subst₀.single MK)).rename
      (Ren.lift (Ren.weaken (e := .var)))).rename (Ren.lift (Ren.weakenN ps.length))).subst₀
        (Subst₀.single PK') =
      e.subst₀ (fun x => (((Subst₀.single MK (Ren.lift (Ren.weakenN 2) x)).rename
        (Ren.lift (Ren.weaken (e := .var)))).rename (Ren.lift (Ren.weakenN ps.length))).subst₀
          (Subst₀.single PK')) := by
    let σ₁ : Subst₀ k (.var :: .var :: .var :: Γ) (.var :: .var :: .var :: Γ) := fun x =>
      (Subst₀.single MK x).rename (Ren.lift (Ren.weaken (e := .var)))
    let σ₂ : Subst₀ k (.var :: Scope.extend (.var :: .var :: Γ) ps.length)
        (.var :: .var :: .var :: Γ) := fun x =>
      (σ₁ x).rename (Ren.lift (Ren.weakenN ps.length))
    have a₁ := Term.rename_subst₀_of (σ := Subst₀.single MK)
      (α := Ren.lift (Ren.weaken (e := .var))) (σ' := σ₁) (fun _ => rfl)
      (e.rename (Ren.lift (Ren.weakenN 2)))
    have a₂ := Term.rename_subst₀_of (σ := σ₁) (α := Ren.lift (Ren.weakenN ps.length)) (σ' := σ₂)
      (fun _ => rfl) (e.rename (Ren.lift (Ren.weakenN 2)))
    have a₃ := Term.subst₀_subst₀_of (σ := σ₂) (τ := Subst₀.single PK')
      (σ' := fun x => (σ₂ x).subst₀ (Subst₀.single PK')) (fun _ => rfl)
      (e.rename (Ren.lift (Ren.weakenN 2)))
    have a₄ := Term.subst₀_rename_of (σ := fun x => (σ₂ x).subst₀ (Subst₀.single PK'))
      (α := Ren.lift (Ren.weakenN 2))
      (σ' := fun x => (σ₂ (Ren.lift (Ren.weakenN 2) x)).subst₀ (Subst₀.single PK')) (fun _ => rfl) e
    exact (congrArg (fun t => (t.rename (Ren.lift (Ren.weakenN ps.length))).subst₀
      (Subst₀.single PK')) a₁).trans ((congrArg (·.subst₀ (Subst₀.single PK')) a₂).trans
        (a₃.trans a₄))
  have hR : ((e.rename (Ren.lift (Ren.weakenN (ps.length + 1)))).subst₀ (Subst₀.single PK)).rename
      (Ren.liftN ps.length (Ren.weaken (e := .var))) =
      e.subst₀ (fun x => (Subst₀.single PK (Ren.lift (Ren.weakenN (ps.length + 1)) x)).rename
        (Ren.liftN ps.length (Ren.weaken (e := .var)))) := by
    exact (Term.rename_subst₀_of (σ := Subst₀.single PK)
      (α := Ren.liftN ps.length (Ren.weaken (e := .var)))
      (σ' := fun x => (Subst₀.single PK x).rename (Ren.liftN ps.length (Ren.weaken (e := .var))))
      (fun _ => rfl) _).trans (Term.subst₀_rename_of (fun _ => rfl) e)
  refine hL.trans ((Term.subst₀_congr (fun x => ?_) e).trans hR.symm)
  cases x with
  | succ v =>
    show Val.var (Var.weakenN ps.length v.succ.succ) =
      Val.var (Ren.liftN ps.length (Ren.weaken (e := .var)) (Ren.weakenN (ps.length + 1) v))
    rw [skipFieldsAndRest_eq]
  | zero =>
    show Val.term _ = Val.term _
    congr 1
    let L : Ren (Scope.extend (.var :: .var :: Γ) ps.length) (Scope.extend (.var :: Γ) ps.length) :=
      fun x => Ren.liftN ps.length (Ren.weaken (e := .var) (Γ := .var :: Γ)) x
    let W' : Ren (Scope.extend (.var :: Γ) ps.length) Γ := fun x => Ren.weakenN (ps.length + 1) x
    let s₃ : Ren (.var :: .var :: .var :: Γ) Γ := fun v => v.succ.succ.succ
    let m : Ren (.var :: Scope.extend (.var :: .var :: Γ) ps.length) Γ := fun v =>
      Ren.lift (e := .var) (Ren.weakenN (Γ := .var :: .var :: Γ) ps.length) v.succ.succ.succ
    have hA : (((A.rename (Ren.weakenN 2)).rename (Ren.lift (Ren.weaken (e := .var)))).rename
        (Ren.lift (Ren.weakenN ps.length))).subst₀ (Subst₀.single PK') =
          (A.rename W').rename L := by
      have e₁ : (A.rename (Ren.weakenN 2)).rename (Ren.lift (Ren.weaken (e := .var))) =
          A.rename s₃ :=
        Term.rename_rename_of (α₁ := Ren.lift (Ren.weaken (e := .var))) (α₂ := Ren.weakenN 2)
          (fun _ => rfl) A
      have e₂ : (A.rename s₃).rename (Ren.lift (Ren.weakenN ps.length)) =
          A.rename m :=
        Term.rename_rename_of (α₁ := Ren.lift (Ren.weakenN ps.length))
          (α₂ := s₃) (fun _ => rfl) A
      have e₃ : (A.rename m).subst₀
          (Subst₀.single PK') = A.rename skipFieldsAndRest :=
        Term.subst₀_rename_eq_rename_of (fun _ => rfl) A
      exact (congrArg (fun (t : Term k (.var :: .var :: .var :: Γ)) =>
        (t.rename (Ren.lift (Ren.weakenN ps.length))).subst₀ (Subst₀.single PK')) e₁).trans
        ((congrArg (·.subst₀ (Subst₀.single PK')) e₂).trans
          (e₃.trans (Term.rename_rename_of skipFieldsAndRest_eq A).symm))
    have hB : ((((Θ.pack κs l).rename (Ren.lift (Ren.weakenN 2))).rename
        (Ren.lift (Ren.lift (Ren.weaken (e := .var))))).rename
          (Ren.lift (Ren.lift (Ren.weakenN ps.length)))).subst₀ (Subst₀.lift (Subst₀.single PK')) =
        ((Θ.rename (Ren.lift W')).pack κs l).rename (Ren.lift L) := by
      have e₁ : ((Θ.pack κs l).rename (Ren.lift (Ren.weakenN 2))).rename
          (Ren.lift (Ren.lift (Ren.weaken (e := .var)))) =
          (Θ.pack κs l).rename (Ren.lift s₃) :=
        Term.rename_rename_of (Ren.lift_comp_of (α₁ := Ren.lift (Ren.weaken (e := .var)))
          (α₂ := Ren.weakenN 2) (fun _ => rfl)) _
      have e₂ : ((Θ.pack κs l).rename (Ren.lift s₃)).rename
          (Ren.lift (Ren.lift (Ren.weakenN ps.length))) =
          (Θ.pack κs l).rename (Ren.lift m) :=
        Term.rename_rename_of (Ren.lift_comp_of (α₁ := Ren.lift (Ren.weakenN ps.length))
          (α₂ := s₃) (fun _ => rfl)) _
      have e₃ : ((Θ.pack κs l).rename (Ren.lift m)).subst₀
          (Subst₀.lift (Subst₀.single PK')) = (Θ.pack κs l).rename (Ren.lift skipFieldsAndRest) :=
        Term.subst₀_rename_eq_rename_of (fun x => by cases x <;> rfl) _
      have e₄ : ((Θ.rename (Ren.lift W')).pack κs l).rename (Ren.lift L) =
          (Θ.pack κs l).rename (Ren.lift skipFieldsAndRest) := by
        rw [← Telescope.pack_rename]
        exact Term.rename_rename_of (Ren.lift_comp_of skipFieldsAndRest_eq) _
      exact (congrArg (fun (t : Term k (.var :: .var :: .var :: .var :: Γ)) =>
        (t.rename (Ren.lift (Ren.lift (Ren.weakenN ps.length)))).subst₀
          (Subst₀.lift (Subst₀.single PK'))) e₁).trans
        ((congrArg (·.subst₀ (Subst₀.lift (Subst₀.single PK'))) e₂).trans (e₃.trans e₄.symm))
    have hT : ((Θ.rename (Ren.lift W')).subst₀
        (Subst₀.single (.var₀ (Var.weakenN ps.length .zero)))).rename L =
        (Θ.rename Ren.weaken).rename (Ren.weakenN ps.length) := by
      rw [Telescope.rename_subst₀_of (σ' := fun z =>
          (Subst₀.single (.var₀ (Var.weakenN ps.length .zero)) z).rename L) (fun _ => rfl),
        Telescope.subst₀_rename_of (σ' := fun z =>
          (Subst₀.single (.var₀ (Var.weakenN ps.length .zero)) (Ren.lift W' z)).rename L)
          (fun _ => rfl),
        Telescope.subst₀_eq_rename_of_eta (α := fun v => Var.weakenN ps.length (Ren.weaken v))
          (fun x => by
            cases x with
            | zero =>
              show Term.var₀ (Ren.liftN ps.length (Ren.weaken (e := .var) (Γ := .var :: Γ))
                (Var.weakenN ps.length .zero)) = _
              rw [Ren.liftN_weakenN]
              rfl
            | succ v =>
              show Var.eta (Ren.liftN ps.length (Ren.weaken (e := .var) (Γ := .var :: Γ))
                (Ren.weakenN (ps.length + 1) v)) = _
              rw [skipFieldsAndRest_eq]
              rfl),
        Telescope.rename_rename_of (α₁ := Ren.weakenN ps.length) (α₂ := Ren.weaken)
          (α₃ := fun v => Var.weakenN ps.length (Ren.weaken v)) (fun _ => rfl)]
    have hrest := Args.pack_rename L (Args.bound (k := k) (Γ := .var :: Γ) ps)
      ((Θ.rename (Ren.lift W')).subst₀ (Subst₀.single (.var₀ (Var.weakenN ps.length .zero)))) κs l
    rw [Args.bound_rename, hT] at hrest
    show Term.ctor _ _ _ _ _ _ _ = Term.ctor _ _ _ _ _ _ _
    congr 1
    · show InstanceArgs.snoc (.snoc .nil _) _ = InstanceArgs.snoc (.snoc .nil _) _
      congr 1
      exact congrArg (InstanceArgs.snoc (e := .var) .nil) hA
    · show Terms.cons _ (Terms.cons _ .nil) = Terms.cons _ (Terms.cons _ .nil)
      congr 1
      · show Term.var₀ (Var.weakenN ps.length (Var.succ .zero)) =
          Term.var₀ (Ren.liftN ps.length (Ren.weaken (e := .var) (Γ := .var :: Γ))
            (Var.weakenN ps.length .zero))
        rw [Ren.liftN_weakenN]
        rfl
      · congr 1
        exact hrest.symm

/-! ## Positions

The positions of a corecursor are the instances of the type of positions at the packing of its
state, which an observation resumes into the corecursor from a new state. -/

/-- The arguments `(A, B)` of an instance of the type of positions. -/
abbrev Prelude.stepArgs {Γ : Scope} (A B : Term k Γ) : InstanceArgs k Γ Prelude.stepScope :=
  .snoc (.snoc .nil A) B

/-- `Step.{s; l₁, l₂; p, q, r} (A, B)`: an instance of the type of positions. -/
abbrev Prelude.stepInst {Γ : Scope} (s : Quality) (l₁ l₂ : Level k) (p q r : Grade)
    (A B : Term k Γ) : Term k Γ :=
  .inst "Step" [s] [l₁, l₂] [p, q, r] (Prelude.stepArgs A B)

/-- `q_s`: the grade of a term already built of a position of the quality `s`, without use at run
time in a universe of propositions, as the constraint of the type of positions requires.
RFC: `q_s` -/
def Prelude.doneGrade : Quality → Grade
  | .type => Grade.one
  | .prop => Grade.noneLinear

/-- The state of the type `D` of a block, whose names are `names`, in the states `Ss` of a
corecursor, with its number of parameters that vary and the sorts of its entries. -/
def States.stateOf {Γ : Scope} (names : List Name) (Ss : States k Γ) (D : Name) :
    Option ((n : Nat) × (ps : List Parameter) × Telescope k (Γ.extend n) ps × List (Universe k)) :=
  match names.idxOf? D with
  | none => none
  | some j =>
    match Ss.get j with
    | some ⟨n, ps, S⟩ => some ⟨n, ps, S, Ss.sorts j⟩
    | none => none

/-- Each state of the states `Ss` packs at a level below `l`, so that its positions live in a
universe at the level `l`. -/
def States.LevelsLe {Γ : Scope} (Ss : States k Γ) (l : Level k) : Prop :=
  ∀ j, (Telescope.packLevel (Ss.sorts j) (Telescope.packLevel (Ss.sorts j) .zero)).Le l

/-- `Step.{s; level_κ̄(l), l'; r, q_s, χ} (⟨Θ⟩_{κ̄; l}, T)`, with `l = level_κ̄(0)`: the type of the
positions of a corecursor of the grade `r` whose state `Θ`, whose entries live in the sorts `κ̄`,
packs into a universe, and of the terms of `T`, of the sort `κ = s_{l'}`, that the ownership `χ`
requires.
RFC: `\mathsf{pos}` -/
def Term.positions {Γ : Scope} {ps : List Parameter} (κ : Universe k) (r χ : Grade)
    (S : Telescope k Γ ps) (κs : List (Universe k)) (T : Term k Γ) : Term k Γ :=
  Prelude.stepInst κ.quality (Telescope.packLevel κs (Telescope.packLevel κs .zero)) κ.level r
    (Prelude.doneGrade κ.quality) χ (S.pack κs (Telescope.packLevel κs .zero)) T

/-- `next(⟨t̄⟩)`: the position of a corecursor of the grade `r` at a new state `t̄`, the arguments
of the telescope `Θ`, whose entries live in the sorts `κ̄`, packed, at its instance `T` of the sort
`κ`, with the constant `χ` of the ownership, a term of `Term.positions κ r χ Θ κ̄ T`. -/
def Term.position {Γ : Scope} {ps : List Parameter} (κ : Universe k) (r χ : Grade)
    (S : Telescope k Γ ps) (κs : List (Universe k)) (ts : Args k Γ ps) (T : Term k Γ) : Term k Γ :=
  .ctor "Step" [κ.quality] [Telescope.packLevel κs (Telescope.packLevel κs .zero), κ.level]
    [r, Prelude.doneGrade κ.quality, χ]
    (Prelude.stepArgs (S.pack κs (Telescope.packLevel κs .zero)) T) "next"
    (.cons (ts.pack S κs (Telescope.packLevel κs .zero)) .nil)

theorem Term.position_subst {Γ Δ : Scope} {ps : List Parameter} (θ : Subst k Γ Δ) (κ : Universe k)
    (r χ : Grade) (S : Telescope k Δ ps) (κs : List (Universe k)) (ts : Args k Δ ps)
    (T : Term k Δ) :
    (Term.position κ r χ S κs ts T).subst θ =
      Term.position κ r χ (S.subst θ) κs (ts.subst θ) (T.subst θ) := by
  rw [Term.position, Term.position, ← Telescope.pack_subst, ← Args.pack_subst]
  rfl

/-- `next(⟨⟩)`: the position of a corecursor of the grade `r` whose state is empty, at its instance
`T` of the sort `κ`, with the constant `χ` of the ownership, the new state packed, a term of
`Term.positions κ r χ .nil [] T`. -/
def Term.emptyPosition {Γ : Scope} (κ : Universe k) (r χ : Grade) (T : Term k Γ) : Term k Γ :=
  Term.position κ r χ .nil [] .nil T

theorem Term.emptyPosition_subst {Γ Δ : Scope} (θ : Subst k Γ Δ) (κ : Universe k) (r χ : Grade)
    (T : Term k Δ) :
    (Term.emptyPosition κ r χ T).subst θ = Term.emptyPosition κ r χ (T.subst θ) :=
  rfl

/-- The type of the positions of the state of the type `D` of the block whose names are `names`, at
the states `Ss`, at its instance `T`, from the state of `D` at the arguments that vary of `T`, of
the sort `κ`, with the grade `r` and the constant `χ` of the ownership, or `T` itself when the
states have no such state. -/
def Term.positionAt {Γ : Scope} (names : List Name) (κ : Universe k) (r χ : Grade)
    (Ss : States k Γ) (D : Name) (T : Term k Γ) : Term k Γ :=
  match Ss.stateOf names D with
  | none => T
  | some ⟨n, _, S, κs⟩ =>
    match S.instantiateTerms (T.varyingTerms n) with
    | none => T
    | some S' => Term.positions κ r χ S' κs T

mutual

/-- `pos_λ(T)`: the type `T` whose instances of the types of the block at the positions of the
nesting `λ` are replaced by the types of their positions, `Term.positionAt`, under the variables
that the abstractions of the arguments bind.
The positions below an instance of a codata type that has a map require the ownership `11ᵖ` of
their terms already built, whatever `χ` is: an observation of the instance exposes such a term at
the ownership of its own destructor, which `χ` does not bound.
RFC: `\mathsf{pos}_\lambda` -/
def Term.positionsIn (names : List Name) (κ : Universe k) (r χ : Grade) :
    {Γ : Scope} → States k Γ → Nest Name → Term k Γ → Term k Γ
  | _, _, .plain, T => T
  | _, Ss, .direct D, T => Term.positionAt names κ r χ Ss D T
  | _, Ss, .inst νs, T =>
    match T with
    | .inst E qs ls ps as => .inst E qs ls ps (InstanceArgs.positionsIn names κ r Ss νs as)
    | T => T
termination_by structural _ _ _ T => T

/-- `pos_λ̄(ā)`: the arguments `ā` of an instance, each with the types of its positions in place of
the instances of the types of the block at the positions of its nesting, the last one first, whose
terms already built the ownership `11ᵖ` requires.
RFC: `\mathsf{pos}_{\bar\lambda}` -/
def InstanceArgs.positionsIn (names : List Name) (κ : Universe k) (r : Grade) :
    {Γ Δ : Scope} → States k Γ → List (Nest Name) → InstanceArgs k Γ Δ → InstanceArgs k Γ Δ
  | _, _, _, [], as => as
  | _, _, _, _ :: _, .nil => .nil
  | _, _, Ss, ν :: νs, .snoc (e := e) as B =>
    .snoc (InstanceArgs.positionsIn names κ r Ss νs as)
      (Term.positionsIn names κ r Grade.one (Ss.rename (Ren.weakenN e.params.length)) ν B)
termination_by structural _ _ _ _ as => as

end

/-- `pos_{Θ̄}(B, T)`: the type of the branch of a destructor whose declared result is `B` and whose
result is `T`, of the sort `κ`, at the states `Ss` of the block whose names are `names`, with the
constant `χ` of the ownership of the result: the result `T` with the types of the positions of the
states at the positions of the nesting of `B`, so that a recursive destructor gives the positions of
the state of the type of `T`, at the arguments that vary of `T`, and a nested destructor the type
that it nests through at the positions of the states of the types of the block that it holds.
RFC: `\mathsf{pos}_{\bar\Theta}` -/
def Term.branchResult {k' : Nat} {Ψ Γ : Scope} (names : List Name) (B : Term k' Ψ)
    (κ : Universe k) (r χ : Grade) (Ss : States k Γ) (T : Term k Γ) : Term k Γ :=
  T.positionsIn names κ r χ Ss (B.blockNest names)

/-- `resume(t)`: the position `t` of a corecursor of the grade `r` of the instance
`T = D.{s̄; l̄; p̄} ā` of the sort `κ`, with the states `Ss` and the branches `gs`, the state of `D`
being `Θ`, whose entries live in the sorts `κ̄`, resumed: a recursor on `t`, which unpacks a new
state into the corecursor of `T` from it, and gives a term already built itself; the type of the
positions has no nested field, and this recursor carries the ownership `11ᵖ` for the results of such
fields.
RFC: `\mathsf{resume}` -/
def Term.resume {Γ Δ : Scope} {ps' : List Parameter} (r : Grade) (D : Name) (qs : List Quality)
    (ls : List (Level k)) (ps : List Grade) (as : InstanceArgs k Γ Δ) (Ss : States k Γ)
    (gs : DestructorBranches k Γ) (κ : Universe k) (χ : Grade) (S : Telescope k Γ ps')
    (κs : List (Universe k)) (t : Term k Γ) : Term k Γ :=
  .recursor Grade.one Grade.one Grade.one "Step" [κ.quality]
    [Telescope.packLevel κs (Telescope.packLevel κs .zero), κ.level]
    [r, Prelude.doneGrade κ.quality, χ]
    (Prelude.stepArgs (S.pack κs (Telescope.packLevel κs .zero)) (.inst D qs ls ps as)) t κ
    (.cons 0 ((Term.inst D qs ls ps as).rename Ren.weaken) .nil)
    (.cons 0 1 0 #v[] (Term.unpack r (.var₀ .zero) (S.rename Ren.weaken) κs
        (Telescope.packLevel κs .zero) κ ((Term.inst D qs ls ps as).rename Ren.weaken)
        (Term.corecAt r D qs ls ps (as.rename Ren.weaken) (Ss.rename Ren.weaken)
          (gs.rename Ren.weaken) ps'))
      (.cons 0 1 0 #v[] (.var₀ .zero) .nil))

/-- The observation of a corecursor of the grade `r` of the sort `κ`, with the states `Ss` and the
branches `gs`, by a destructor whose result `T` is an instance of the type `rec` of the block whose
names are `names`, if any, and the constant of the ownership of whose result is `χ`, at the branch
`t` at the state and the arguments, resumed at the instance `T` if the destructor is recursive, from
the state of its type at the arguments that vary of `T`.
RFC: `\mathsf{resume}_B` -/
def Term.observed {Γ : Scope} (names : List Name) (rec : Option Name) (r : Grade)
    (qs : List Quality) (ls : List (Level k)) (ps : List Grade) (T : Term k Γ)
    (Ss : States k Γ) (gs : DestructorBranches k Γ) (κ : Universe k) (χ : Grade) (t : Term k Γ) :
    Term k Γ :=
  match rec, T with
  | some D, .inst _ _ _ _ as =>
    match Ss.stateOf names D with
    | none => t
    | some ⟨n, _, S, κs⟩ =>
      match S.instantiateTerms (as.varyingTerms n .nil) with
      | none => t
      | some S' => Term.resume r D qs ls ps as Ss gs κ χ S' κs t
  | _, _ => t

/-! ### Commutation of the Positions with the Substitutions

The states, the positions, the resumption and the observed terms commute with the substitutions. -/

theorem States.get_subst_eq {Γ Δ : Scope} (θ : Subst k Γ Δ) :
    (Ss : States k Δ) → (j : Nat) →
      (Ss.subst θ).get j =
        (Ss.get j).map fun x => ⟨x.1, x.2.1, x.2.2.subst (Subst.liftN x.1 θ)⟩
  | .nil, _ => rfl
  | .cons .., 0 => rfl
  | .cons _ _ _ Ss, j + 1 => States.get_subst_eq θ Ss j

theorem States.stateOf_of_get {Γ : Scope} {decl : TypeDeclaration} (h : decl.names.Nodup)
    {j : Nat} {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (hj : decl.codataTypes[j]? = some T) {Ss : States k Γ} {n : Nat} {ps : List Parameter}
    {S : Telescope k (Γ.extend n) ps} (hS : Ss.get j = some ⟨n, ps, S⟩) :
    Ss.stateOf decl.names T.name = some ⟨n, ps, S, Ss.sorts j⟩ := by
  unfold States.stateOf
  rw [TypeDeclaration.idxOf?_codataTypes h hj]
  simp only [hS]

theorem States.stateOf_subst {Γ Δ : Scope} (θ : Subst k Γ Δ) (names : List Name)
    (Ss : States k Δ) (D : Name) :
    (Ss.subst θ).stateOf names D =
      (Ss.stateOf names D).map fun x =>
        ⟨x.1, x.2.1, x.2.2.1.subst (Subst.liftN x.1 θ), x.2.2.2⟩ := by
  unfold States.stateOf
  cases names.idxOf? D with
  | none => rfl
  | some j =>
    simp only
    rw [States.get_subst_eq, States.sorts_subst]
    cases Ss.get j with
    | none => rfl
    | some x => rfl

theorem Term.positions_subst {Γ Δ : Scope} {ps : List Parameter} (θ : Subst k Γ Δ)
    (κ : Universe k) (r χ : Grade) (S : Telescope k Δ ps) (κs : List (Universe k))
    (T : Term k Δ) :
    (Term.positions κ r χ S κs T).subst θ = Term.positions κ r χ (S.subst θ) κs (T.subst θ) := by
  have h := Telescope.pack_subst θ S κs (Telescope.packLevel κs .zero)
  unfold Term.positions
  rw [← h]
  rfl

theorem Term.positionAt_subst {Γ Δ : Scope} (θ : Subst k Γ Δ) (names : List Name)
    (κ : Universe k) (r χ : Grade) (Ss : States k Δ) (D : Name) {T : Term k Δ}
    (hT : T.IsInst) :
    (Term.positionAt names κ r χ Ss D T).subst θ =
      Term.positionAt names κ r χ (Ss.subst θ) D (T.subst θ) := by
  unfold Term.positionAt
  rw [States.stateOf_subst]
  cases Ss.stateOf names D with
  | none => rfl
  | some x =>
    obtain ⟨n, ps, S, κs⟩ := x
    simp only [Option.map]
    rw [Term.varyingTerms_subst_of_isInst θ n hT, Telescope.instantiateTerms_subst]
    cases S.instantiateTerms (T.varyingTerms n) with
    | none => rfl
    | some S' => exact Term.positions_subst θ κ r χ S' κs T

mutual

theorem Term.positionsIn_subst (names : List Name) (κ : Universe k) (r χ : Grade) :
    {Γ Δ : Scope} → (θ : Subst k Γ Δ) → (Ss : States k Δ) → {ν : Nest Name} →
      {T : Term k Δ} → T.InstancesAt ν →
        (T.positionsIn names κ r χ Ss ν).subst θ =
          (T.subst θ).positionsIn names κ r χ (Ss.subst θ) ν
  | _, _, _, _, .plain, _, _ => by simp only [Term.positionsIn]
  | _, _, θ, Ss, .direct D, _, hT => by
    simp only [Term.positionsIn]
    exact Term.positionAt_subst θ names κ r χ Ss D hT
  | _, _, θ, Ss, .inst νs, .inst E qs ls ps as, hT => by
    simp only [Term.positionsIn, Term.subst]
    rw [InstanceArgs.positionsIn_subst names κ r θ Ss hT]
  | _, _, _, _, .inst _, .var .., hT
  | _, _, _, _, .inst _, .sort _, hT
  | _, _, _, _, .inst _, .const .., hT
  | _, _, _, _, .inst _, .ctor .., hT
  | _, _, _, _, .inst _, .recursor .., hT
  | _, _, _, _, .inst _, .obs .., hT
  | _, _, _, _, .inst _, .corec .., hT
  | _, _, _, _, .inst _, .equality .., hT
  | _, _, _, _, .inst _, .refl .., hT
  | _, _, _, _, .inst _, .transp .., hT
  | _, _, _, _, .inst _, .propExt .., hT | _, _, _, _, .inst _, .proj .., hT
  | _, _, _, _, .inst _, .coind .., hT => nomatch hT
termination_by structural _ _ _ _ _ T => T

theorem InstanceArgs.positionsIn_subst (names : List Name) (κ : Universe k) (r : Grade) :
    {Γ Δ Ξ : Scope} → (θ : Subst k Γ Δ) → (Ss : States k Δ) → {νs : List (Nest Name)} →
      {as : InstanceArgs k Δ Ξ} → as.InstancesAt νs →
        (InstanceArgs.positionsIn names κ r Ss νs as).subst θ =
          InstanceArgs.positionsIn names κ r (Ss.subst θ) νs (as.subst θ)
  | _, _, _, _, _, [], _, _ => by simp only [InstanceArgs.positionsIn]
  | _, _, _, _, _, _ :: _, .nil, _ => by simp only [InstanceArgs.positionsIn, InstanceArgs.subst]
  | _, _, _, θ, Ss, ν :: νs, .snoc (e := e) as B, h => by
    simp only [InstanceArgs.positionsIn, InstanceArgs.subst]
    rw [InstanceArgs.positionsIn_subst names κ r θ Ss h.2,
      Term.positionsIn_subst names κ r Grade.one (Subst.liftN _ θ) _ h.1,
      States.subst_liftN_rename_weakenN]
termination_by structural _ _ _ _ _ _ as => as

end

theorem Term.branchResult_subst {k' : Nat} {Ψ Γ Δ : Scope} (θ : Subst k Γ Δ) (names : List Name)
    (B : Term k' Ψ) (κ : Universe k) (r χ : Grade) (Ss : States k Δ) {T : Term k Δ}
    (hT : T.InstancesAt (B.blockNest names)) :
    (Term.branchResult names B κ r χ Ss T).subst θ =
      Term.branchResult names B κ r χ (Ss.subst θ) (T.subst θ) :=
  Term.positionsIn_subst names κ r χ θ Ss hT

theorem Term.resume_subst {Γ Δ Ξ : Scope} {ps' : List Parameter} (θ : Subst k Γ Δ) (r : Grade)
    (D : Name) (qs : List Quality) (ls : List (Level k)) (ps : List Grade)
    (as : InstanceArgs k Δ Ξ) (Ss : States k Δ) (gs : DestructorBranches k Δ) (κ : Universe k)
    (χ : Grade) (S : Telescope k Δ ps') (κs : List (Universe k)) (v : Term k Δ) :
    (Term.resume r D qs ls ps as Ss gs κ χ S κs v).subst θ =
      Term.resume r D qs ls ps (as.subst θ) (Ss.subst θ) (gs.subst θ) κ χ (S.subst θ) κs
        (v.subst θ) := by
  have hw : ∀ {a} (x : Var Δ a), Subst.lift (e := .var) θ (Ren.weaken x) =
      (θ x).rename (Ren.liftN a.params.length Ren.weaken) := fun _ => rfl
  have ha : (as.rename Ren.weaken).subst (Subst.lift (e := .var) θ) =
      (as.subst θ).rename Ren.weaken :=
    (InstanceArgs.subst_rename_of hw as).trans (InstanceArgs.rename_subst_of (fun _ => rfl) as).symm
  have hS : (Ss.rename Ren.weaken).subst (Subst.lift (e := .var) θ) =
      (Ss.subst θ).rename Ren.weaken :=
    (States.subst_rename_of hw Ss).trans (States.rename_subst_of (fun _ => rfl) Ss).symm
  have hg : (gs.rename Ren.weaken).subst (Subst.lift (e := .var) θ) =
      (gs.subst θ).rename Ren.weaken :=
    (DestructorBranches.subst_rename_of hw gs).trans
      (DestructorBranches.rename_subst_of (fun _ => rfl) gs).symm
  have hb := Term.corecAt_subst (Subst.lift (e := .var) θ) r D qs ls ps (as.rename Ren.weaken)
    (Ss.rename Ren.weaken) (gs.rename Ren.weaken) ps'
  rw [ha, hS, hg] at hb
  have hu := Term.unpack_subst r (Subst.lift (e := .var) θ) (.var₀ .zero) (S.rename Ren.weaken) κs
    (Telescope.packLevel κs .zero) κ ((Term.inst D qs ls ps as).rename Ren.weaken)
    (Term.corecAt r D qs ls ps (as.rename Ren.weaken) (Ss.rename Ren.weaken)
      (gs.rename Ren.weaken) ps')
  rw [hb, Telescope.subst_lift_rename_weaken, Term.subst_lift_rename_weaken] at hu
  have hp := Telescope.pack_subst θ S κs (Telescope.packLevel κs .zero)
  unfold Term.resume
  show Term.recursor _ _ _ _ _ _ _
      (Prelude.stepArgs ((S.pack κs _).subst θ) ((Term.inst D qs ls ps as).subst θ)) (v.subst θ) κ
      (.cons 0 (((Term.inst D qs ls ps as).rename Ren.weaken).subst (Subst.lift θ)) .nil)
      (.cons 0 1 0 #v[] ((Term.unpack r (.var₀ .zero) (S.rename Ren.weaken) κs
          (Telescope.packLevel κs .zero) κ ((Term.inst D qs ls ps as).rename Ren.weaken)
          (Term.corecAt r D qs ls ps (as.rename Ren.weaken) (Ss.rename Ren.weaken)
            (gs.rename Ren.weaken) ps')).subst (Subst.lift θ))
        (.cons 0 1 0 #v[] ((Term.var₀ .zero).subst (Subst.lift (e := .var) θ)) .nil)) = _
  rw [hp]
  erw [Term.subst_lift_rename_weaken, hu]
  rfl

theorem Term.observed_subst {Γ Δ : Scope} (θ : Subst k Γ Δ) (names : List Name)
    (rec : Option Name) (r : Grade) (qs : List Quality) (ls : List (Level k)) (ps : List Grade)
    {T : Term k Δ} (hT : rec ≠ none → T.IsInst) (Ss : States k Δ) (gs : DestructorBranches k Δ)
    (κ : Universe k) (χ : Grade) (v : Term k Δ) :
    (Term.observed names rec r qs ls ps T Ss gs κ χ v).subst θ =
      Term.observed names rec r qs ls ps (T.subst θ) (Ss.subst θ) (gs.subst θ) κ χ
        (v.subst θ) := by
  cases rec with
  | none => rfl
  | some D =>
    cases T
    case inst _ _ _ _ as =>
      simp only [Term.observed, Term.subst]
      rw [States.stateOf_subst]
      cases Ss.stateOf names D with
      | none => rfl
      | some x =>
        obtain ⟨n, ps', S, κs⟩ := x
        simp only [Option.map]
        have hv := InstanceArgs.varyingTerms_subst θ n as .nil
        erw [hv, Telescope.instantiateTerms_subst]
        cases S.instantiateTerms (as.varyingTerms n .nil) with
        | none => rfl
        | some S' => exact Term.resume_subst θ r D qs ls ps as Ss gs κ χ S' κs v
    all_goals exact (hT (Option.some_ne_none D)).elim

/-! ### Commutation of the Positions with the Instantiation of the Levels

The packing, the unpacking, the states, the positions, the resumption and the observed terms commute
with the instantiation of the level variables. -/

theorem Telescope.packLevel_subst {k' : Nat} (ls' : Fin k → Level k') :
    (κs : List (Universe k)) → (l : Level k) →
      (Telescope.packLevel κs l).subst ls' =
        Telescope.packLevel (κs.map (Universe.substLevels ls')) (l.subst ls')
  | [], _ => rfl
  | _ :: κs, l => congrArg (Level.max _) (Telescope.packLevel_subst ls' κs l)

theorem States.LevelsLe.subst {Γ Δ : Scope} (θ : Subst k Γ Δ) {Ss : States k Δ} {l : Level k}
    (h : Ss.LevelsLe l) : (Ss.subst θ).LevelsLe l := fun j => by
  rw [States.sorts_subst]
  exact h j

theorem States.LevelsLe.substLevels {k' : Nat} (ls' : Fin k → Level k') {Γ : Scope}
    {Ss : States k Γ} {l : Level k} (h : Ss.LevelsLe l) :
    (Ss.substLevels ls').LevelsLe (l.subst ls') := fun j => by
  have h' := Level.subst_le ls' (h j)
  rw [Telescope.packLevel_subst, Telescope.packLevel_subst] at h'
  rw [States.sorts_substLevels]
  exact h'

theorem States.LevelsLe.sort_substLevels {k' : Nat} {Γ : Scope} {Ss : States k Γ}
    {decl : TypeDeclaration} {qs : List Quality} {ls : List (Level k)} {ps : List Grade}
    (hI : decl.AsMany qs ls ps) (ls' : Fin k → Level k') (h : Ss.LevelsLe hI.sort.level) :
    (Ss.substLevels ls').LevelsLe (hI.substLevels ls').sort.level := by
  rw [← hI.sort_substLevels]
  exact h.substLevels ls'

theorem Telescope.pack_substLevels {k' : Nat} (ls' : Fin k → Level k') : {Γ : Scope} →
    {ps : List Parameter} → (Θ : Telescope k Γ ps) → (κs : List (Universe k)) → (l : Level k) →
      (Θ.pack κs l).substLevels ls' =
        (Θ.substLevels ls').pack (κs.map (Universe.substLevels ls')) (l.subst ls')
  | _, [], .nil, _, _ => rfl
  | _, _ :: _, .cons _ p A Θ, [], l => by
    have h := Telescope.pack_substLevels ls' Θ [] l
    simp only [Telescope.pack, Term.substLevels, InstanceArgs.substLevels, List.map,
      List.headD, List.tail, Telescope.packLevel, List.foldr] at h ⊢
    erw [h]
    rfl
  | _, _ :: _, .cons _ p A Θ, κ :: κs, l => by
    have h := Telescope.pack_substLevels ls' Θ κs l
    simp only [Telescope.pack, Term.substLevels, InstanceArgs.substLevels, List.map,
      List.headD, List.tail, Universe.substLevels] at h ⊢
    erw [h, Telescope.packLevel_subst]
    rfl

theorem Args.pack_substLevels {k' : Nat} (ls' : Fin k → Level k') : {Γ : Scope} →
    {ps : List Parameter} → (ts : Args k Γ ps) → (Θ : Telescope k Γ ps) →
    (κs : List (Universe k)) → (l : Level k) →
      (ts.pack Θ κs l).substLevels ls' =
        (ts.substLevels ls').pack (Θ.substLevels ls') (κs.map (Universe.substLevels ls'))
          (l.subst ls')
  | _, [], .nil, .nil, _, _ => rfl
  | _, _ :: _, .cons t ts, .cons _ p A Θ, κs, l => by
    have h₁ := Args.pack_substLevels ls' ts (Θ.subst₀ (Subst₀.single t)) κs.tail l
    have h₂ := Telescope.pack_substLevels ls' Θ κs.tail l
    rw [Telescope.substLevels_subst₀_single] at h₁
    cases κs with
    | nil =>
      simp only [Args.pack, Term.substLevels, InstanceArgs.substLevels, Terms.substLevels,
        List.map, List.headD, List.tail, Telescope.packLevel, Telescope.substLevels] at h₁ h₂ ⊢
      erw [h₁, h₂]
      rfl
    | cons κ κs =>
      simp only [Args.pack, Term.substLevels, InstanceArgs.substLevels, Terms.substLevels,
        List.map, List.headD, List.tail, Universe.substLevels, Telescope.substLevels] at h₁ h₂ ⊢
      erw [h₁, h₂, Telescope.packLevel_subst]
      rfl

/-- The packing at the level of its sorts commutes with the instantiation of the levels. -/
theorem Telescope.pack_packLevel_substLevels {k' : Nat} {Γ : Scope} {ps : List Parameter}
    (ls' : Fin k → Level k') (Θ : Telescope k Γ ps) (κs : List (Universe k)) :
    (Θ.pack κs (Telescope.packLevel κs .zero)).substLevels ls' =
      (Θ.substLevels ls').pack (κs.map (Universe.substLevels ls'))
        (Telescope.packLevel (κs.map (Universe.substLevels ls')) .zero) := by
  rw [Telescope.pack_substLevels, Telescope.packLevel_subst]
  rfl

/-- The packing of the bound variables at the level of the sorts commutes with the instantiation of
the levels. -/
theorem Args.bound_pack_packLevel_substLevels {k' : Nat} {Γ : Scope} {ps : List Parameter}
    (ls' : Fin k → Level k') (Θ : Telescope k (Γ.extend ps.length) ps)
    (κs : List (Universe k)) :
    ((Args.bound ps).pack Θ κs (Telescope.packLevel κs .zero)).substLevels ls' =
      (Args.bound ps).pack (Θ.substLevels ls') (κs.map (Universe.substLevels ls'))
        (Telescope.packLevel (κs.map (Universe.substLevels ls')) .zero) := by
  rw [Args.pack_substLevels, Args.bound_substLevels, Telescope.packLevel_subst]
  rfl

theorem Term.position_substLevels {k' : Nat} {Γ : Scope} {ps : List Parameter}
    (ls' : Fin k → Level k') (κ : Universe k) (r χ : Grade) (S : Telescope k Γ ps)
    (κs : List (Universe k)) (ts : Args k Γ ps) (T : Term k Γ) :
    (Term.position κ r χ S κs ts T).substLevels ls' =
      Term.position (κ.substLevels ls') r χ (S.substLevels ls')
        (κs.map (Universe.substLevels ls')) (ts.substLevels ls') (T.substLevels ls') := by
  have e₁ := Telescope.pack_packLevel_substLevels ls' S κs
  have e₂ : (ts.pack S κs (Telescope.packLevel κs .zero)).substLevels ls' =
      (ts.substLevels ls').pack (S.substLevels ls') (κs.map (Universe.substLevels ls'))
        (Telescope.packLevel (κs.map (Universe.substLevels ls')) .zero) := by
    rw [Args.pack_substLevels, Telescope.packLevel_subst]
    rfl
  have e₃ : (Telescope.packLevel κs (Telescope.packLevel κs .zero)).subst ls' =
      Telescope.packLevel (κs.map (Universe.substLevels ls'))
        (Telescope.packLevel (κs.map (Universe.substLevels ls')) .zero) := by
    rw [Telescope.packLevel_subst, Telescope.packLevel_subst]
    rfl
  simp only [Term.position, Term.substLevels, InstanceArgs.substLevels, Terms.substLevels, e₂,
    List.map, e₃]
  exact congrArg (fun P => Term.ctor "Step" [κ.quality] _ [r, Prelude.doneGrade κ.quality, χ]
    (Prelude.stepArgs P (T.substLevels ls')) "next" _) e₁

theorem States.stateOf_substLevels {k' : Nat} {Γ : Scope} (ls' : Fin k → Level k')
    (names : List Name) (Ss : States k Γ) (D : Name) :
    (Ss.substLevels ls').stateOf names D =
      (Ss.stateOf names D).map fun x =>
        ⟨x.1, x.2.1, x.2.2.1.substLevels ls', x.2.2.2.map (Universe.substLevels ls')⟩ := by
  unfold States.stateOf
  cases names.idxOf? D with
  | none => rfl
  | some j =>
    simp only
    rw [States.sorts_substLevels]
    rw [States.get_substLevels_eq]
    cases Ss.get j with
    | none => rfl
    | some x => rfl

theorem Term.positions_substLevels {k' : Nat} {Γ : Scope} {ps : List Parameter}
    (ls' : Fin k → Level k') (κ : Universe k) (r χ : Grade) (S : Telescope k Γ ps)
    (κs : List (Universe k)) (T : Term k Γ) :
    (Term.positions κ r χ S κs T).substLevels ls' =
      Term.positions (κ.substLevels ls') r χ (S.substLevels ls')
        (κs.map (Universe.substLevels ls')) (T.substLevels ls') := by
  simp only [Term.positions, Term.substLevels, InstanceArgs.substLevels,
    Telescope.packLevel_subst, Universe.substLevels, List.map]
  erw [Telescope.pack_substLevels, Telescope.packLevel_subst]
  rfl

theorem Term.positionAt_substLevels {k' : Nat} {Γ : Scope} (ls' : Fin k → Level k')
    (names : List Name) (κ : Universe k) (r χ : Grade) (Ss : States k Γ) (D : Name)
    (T : Term k Γ) :
    (Term.positionAt names κ r χ Ss D T).substLevels ls' =
      Term.positionAt names (κ.substLevels ls') r χ (Ss.substLevels ls') D (T.substLevels ls') := by
  unfold Term.positionAt
  rw [States.stateOf_substLevels]
  cases Ss.stateOf names D with
  | none => rfl
  | some x =>
    obtain ⟨n, ps, S, κs⟩ := x
    simp only [Option.map]
    rw [Term.varyingTerms_substLevels, Telescope.instantiateTerms_substLevels]
    cases S.instantiateTerms (T.varyingTerms n) with
    | none => rfl
    | some S' => exact Term.positions_substLevels ls' κ r χ S' κs T

mutual

theorem Term.positionsIn_substLevels {k' : Nat} (ls' : Fin k → Level k') (names : List Name)
    (κ : Universe k) (r χ : Grade) :
    {Γ : Scope} → (Ss : States k Γ) → (ν : Nest Name) → (T : Term k Γ) →
      (T.positionsIn names κ r χ Ss ν).substLevels ls' =
        (T.substLevels ls').positionsIn names (κ.substLevels ls') r χ (Ss.substLevels ls') ν
  | _, _, .plain, _ => by simp only [Term.positionsIn]
  | _, Ss, .direct D, T => by
    simp only [Term.positionsIn]
    exact Term.positionAt_substLevels ls' names κ r χ Ss D T
  | _, Ss, .inst νs, .inst E qs ls ps as => by
    simp only [Term.positionsIn, Term.substLevels]
    rw [InstanceArgs.positionsIn_substLevels ls' names κ r Ss νs as]
  | _, _, .inst _, .var .. | _, _, .inst _, .sort _ | _, _, .inst _, .const ..
  | _, _, .inst _, .ctor .. | _, _, .inst _, .recursor .. | _, _, .inst _, .obs ..
  | _, _, .inst _, .corec .. | _, _, .inst _, .equality .. | _, _, .inst _, .refl ..
  | _, _, .inst _, .transp .. | _, _, .inst _, .propExt .. | _, _, .inst _, .proj ..
  | _, _, .inst _, .coind .. => by
    simp only [Term.positionsIn, Term.substLevels]

theorem InstanceArgs.positionsIn_substLevels {k' : Nat} (ls' : Fin k → Level k')
    (names : List Name) (κ : Universe k) (r : Grade) :
    {Γ Δ : Scope} → (Ss : States k Γ) → (νs : List (Nest Name)) → (as : InstanceArgs k Γ Δ) →
      (InstanceArgs.positionsIn names κ r Ss νs as).substLevels ls' =
        InstanceArgs.positionsIn names (κ.substLevels ls') r (Ss.substLevels ls') νs
          (as.substLevels ls')
  | _, _, _, [], _ => by simp only [InstanceArgs.positionsIn]
  | _, _, _, _ :: _, .nil => by simp only [InstanceArgs.positionsIn, InstanceArgs.substLevels]
  | _, _, Ss, ν :: νs, .snoc (e := e) as B => by
    simp only [InstanceArgs.positionsIn, InstanceArgs.substLevels]
    rw [InstanceArgs.positionsIn_substLevels ls' names κ r Ss νs as,
      Term.positionsIn_substLevels ls' names κ r Grade.one _ ν B, States.substLevels_rename]

end

theorem Term.branchResult_substLevels {k'' k' : Nat} {Ψ Γ : Scope} (ls' : Fin k → Level k')
    (names : List Name) (B : Term k'' Ψ) (κ : Universe k) (r χ : Grade) (Ss : States k Γ)
    (T : Term k Γ) :
    (Term.branchResult names B κ r χ Ss T).substLevels ls' =
      Term.branchResult names B (κ.substLevels ls') r χ (Ss.substLevels ls')
        (T.substLevels ls') :=
  Term.positionsIn_substLevels ls' names κ r χ Ss _ T

theorem Term.unpack_substLevels {k' : Nat} (ls' : Fin k → Level k') (r : Grade) :
    {Γ : Scope} → {ps : List Parameter} → (u : Term k Γ) → (Θ : Telescope k Γ ps) →
    (κs : List (Universe k)) → (l : Level k) → (κ : Universe k) → (C : Term k Γ) →
    (b : Term k (Γ.extend ps.length)) →
      (Term.unpack r u Θ κs l κ C b).substLevels ls' =
        Term.unpack r (u.substLevels ls') (Θ.substLevels ls') (κs.map (Universe.substLevels ls'))
          (l.subst ls') (κ.substLevels ls') (C.substLevels ls') (b.substLevels ls')
  | _, [], u, .nil, _, l, κ, C, b => by
    simp only [Term.unpack, Term.substLevels, Motives.substLevels, Branches.substLevels,
      InstanceArgs.substLevels, Telescope.substLevels, List.map]
    erw [Term.substLevels_rename]
    rfl
  | _, _ :: ps, u, .cons _ p A Θ, κs, l, κ, C, b => by
    have ih := Term.unpack_substLevels ls' r (.var₀ .zero) (Θ.rename Ren.weaken) κs.tail l κ
      (C.rename (Ren.weakenN 2)) (b.rename (Ren.liftN ps.length Ren.weaken))
    cases κs with
    | nil =>
      simp only [Term.unpack, Term.substLevels, Motives.substLevels, Branches.substLevels,
        InstanceArgs.substLevels, Telescope.substLevels, List.map, List.headD, List.tail,
        Telescope.packLevel, List.foldr] at ih ⊢
      erw [ih, Telescope.pack_substLevels, Term.substLevels_rename, Term.substLevels_rename,
        Term.substLevels_rename, Telescope.substLevels_rename]
      rfl
    | cons κ κs =>
      simp only [Term.unpack, Term.substLevels, Motives.substLevels, Branches.substLevels,
        InstanceArgs.substLevels, Telescope.substLevels, List.map, List.headD, List.tail,
        Universe.substLevels] at ih ⊢
      erw [ih, Telescope.pack_substLevels, Telescope.packLevel_subst, Term.substLevels_rename,
        Term.substLevels_rename, Term.substLevels_rename, Telescope.substLevels_rename]
      rfl

theorem Term.resume_substLevels {k' : Nat} {Γ Δ : Scope} {ps' : List Parameter}
    (ls' : Fin k → Level k') (r : Grade) (D : Name) (qs : List Quality) (ls : List (Level k))
    (ps : List Grade) (as : InstanceArgs k Γ Δ) (Ss : States k Γ) (gs : DestructorBranches k Γ)
    (κ : Universe k) (χ : Grade) (S : Telescope k Γ ps') (κs : List (Universe k))
    (v : Term k Γ) :
    (Term.resume r D qs ls ps as Ss gs κ χ S κs v).substLevels ls' =
      Term.resume r D qs (ls.map (Level.subst ls')) ps (as.substLevels ls') (Ss.substLevels ls')
        (gs.substLevels ls') (κ.substLevels ls') χ (S.substLevels ls')
        (κs.map (Universe.substLevels ls')) (v.substLevels ls') := by
  simp only [Term.resume, Term.substLevels, Motives.substLevels, Branches.substLevels,
    InstanceArgs.substLevels, List.map, Universe.substLevels]
  erw [Term.unpack_substLevels, Term.corecAt_substLevels, Telescope.pack_substLevels,
    Telescope.packLevel_subst, Telescope.packLevel_subst, Telescope.substLevels_rename,
    Term.substLevels_rename, InstanceArgs.substLevels_rename, States.substLevels_rename,
    DestructorBranches.substLevels_rename]
  rfl

theorem Term.observed_substLevels {k' : Nat} {Γ : Scope} (ls' : Fin k → Level k')
    (names : List Name) (rec : Option Name) (r : Grade) (qs : List Quality)
    (ls : List (Level k)) (ps : List Grade) (T : Term k Γ) (Ss : States k Γ)
    (gs : DestructorBranches k Γ) (κ : Universe k) (χ : Grade) (v : Term k Γ) :
    (Term.observed names rec r qs ls ps T Ss gs κ χ v).substLevels ls' =
      Term.observed names rec r qs (ls.map (Level.subst ls')) ps (T.substLevels ls')
        (Ss.substLevels ls') (gs.substLevels ls') (κ.substLevels ls') χ (v.substLevels ls') := by
  cases rec with
  | none => rfl
  | some D =>
    cases T with
    | inst D' qs' ls'' ps' as =>
      show (Term.observed names (some D) r qs ls ps (.inst D' qs' ls'' ps' as) Ss gs κ χ
          v).substLevels ls' =
        Term.observed names (some D) r qs (ls.map (Level.subst ls')) ps
          (.inst D' qs' (ls''.map (Level.subst ls')) ps' (as.substLevels ls'))
          (Ss.substLevels ls') (gs.substLevels ls') (κ.substLevels ls') χ (v.substLevels ls')
      unfold Term.observed
      simp only
      rw [States.stateOf_substLevels]
      cases Ss.stateOf names D with
      | none => rfl
      | some x =>
        obtain ⟨n, ps'', S, κs⟩ := x
        simp only [Option.map]
        have hv := InstanceArgs.varyingTerms_substLevels ls' n as .nil
        erw [hv, Telescope.instantiateTerms_substLevels]
        cases S.instantiateTerms (as.varyingTerms n .nil) with
        | none => rfl
        | some S' => exact Term.resume_substLevels ls' r D qs ls ps as Ss gs κ χ S' κs v
    | _ => rfl

/-! ## Contexts and Types of the Branches of a Corecursor

The premises of the rules of the corecursors type the branch of each case of the block over the
state of its type and the telescope of its destructor, at the observations by the destructors
before it of the corecursor of its type from the variables of the state. -/

namespace TypeDeclaration.AsMany

variable {decl : TypeDeclaration} {qs : List Quality} {ls : List (Level k)} {ps : List Grade}
  {Γ : Scope}

/-- `[(ā_u, x̄) / Δ, c_j.T_j / d̄_ji,1]`: the uniform arguments `as` of the instance, with the
variables `x̄` of the parameters that vary, and the observations of the corecursor `c_j` of the type
of the case `c` from the variables of a state whose entries have the parameters `ps''`, by the
destructors before the destructor of the case. -/
abbrev corecObservations (hI : decl.AsMany qs ls ps) (c : decl.CodataCase hI.inst) (r : Grade)
    (as : InstanceArgs k Γ decl.scope) (Ss : States k Γ) (gs : DestructorBranches k Γ)
    (ps'' : List Parameter) :
    Subst k ((Γ.extend decl.varyingParams.length).extend ps''.length) c.Ξ :=
  c.hd.obsSubstOf c.T'.name qs ls ps
    ((as.boundVarying decl.varying).rename (Ren.weakenN ps''.length))
    (Term.corecAt r c.T'.name qs ls ps (as.boundVarying decl.varying)
      (Ss.rename (Ren.weakenN _)) (gs.rename (Ren.weakenN _)) ps'')

/-- `Γ, Θ_{Δ'_nu}, Θ_j, Θ_ji[(ā_u, x̄) / Δ, c_j.T_j / d̄_ji,1]`: the context `ctx` extended by the
parameters `Θ_{Δ'_nu}` that vary of the declaration at the instance, by the state `S'` of the type
of the case `c` and by the telescope of its destructor at the observations of the corecursor of its
type, the context of its branch. -/
abbrev corecContext (hI : decl.AsMany qs ls ps) (ctx : Context k Γ) (c : decl.CodataCase hI.inst)
    (r : Grade) (as : InstanceArgs k Γ decl.scope) (Ss : States k Γ) (gs : DestructorBranches k Γ)
    {ps'' : List Parameter} (S' : Telescope k (Γ.extend decl.varyingParams.length) ps'') :
    Context k (((Γ.extend decl.varyingParams.length).extend ps''.length).extend c.ps₁.length) :=
  ((ctx.append (hI.varyingTelescope as)).append S').append
    ((c.Θ.substLevels hI.levelSubst).subst (hI.corecObservations c r as Ss gs ps''))

/-- `pos_{Θ̄; r; χ_ji}(B_ji, B_ji[(ā_u, x̄) / Δ, c_j.T_j / d̄_ji,1] : κ')`: the result of the
destructor of the case `c` at the observations of the corecursor of its type from the variables of a
state whose entries have the parameters `ps''`, with the positions of the states, the type of its
branch. -/
abbrev corecType (hI : decl.AsMany qs ls ps) (c : decl.CodataCase hI.inst) (r : Grade)
    (as : InstanceArgs k Γ decl.scope) (Ss : States k Γ) (gs : DestructorBranches k Γ)
    (ps'' : List Parameter) :
    Term k (((Γ.extend decl.varyingParams.length).extend ps''.length).extend c.ps₁.length) :=
  Term.branchResult decl.names c.B hI.sort r (c.ψ.constant.getD .unrestrictedUnrestricted)
    (((Ss.rename (Ren.weakenN _)).rename (Ren.weakenN ps''.length)).rename
      (Ren.weakenN c.ps₁.length))
    ((c.B.substLevels hI.levelSubst).subst (Subst.liftN _ (hI.corecObservations c r as Ss gs ps'')))

end TypeDeclaration.AsMany

end Sic.Core
