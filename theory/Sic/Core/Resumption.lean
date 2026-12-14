module

public import Sic.Core.Positivity
public import Sic.Core.Prelude

/-!
# Resumption

This module defines the resumption of the branch of a destructor of a corecursor: the term that an
observation of the corecursor gives from the term of its branch, whose type holds the types of the
positions of the states of the block at the positions of the nesting of the result of the
destructor, `Term.branchResult`.
At a position, the resumption is `Term.observed`, which unpacks a new state into the corecursor or
gives a term already built; at an instance of a codata type that has a map, the
corecursor without state of this type whose branch of each destructor resumes the observation of the
term by it, at the nesting of its result.

The map of a declared type is not a term of its own: the resumption derives it from the declaration,
by the eliminators of the type, as the recursive results of the nested fields of a data type do,
`Term.NestedResult`.
The codata types that have a map have no recursive or nested destructor, so that a corecursor
without state needs a branch for their own destructors only, none of which gives positions; the
branches of the destructors of the other types of the block are never observed, and hold the term
itself.

ADE have no declared types, and no corecursor.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {k : Nat}

/--
`resume_λ(t) ⇝ t'`: the term `t'` of the type `T` that resumes the term `t` of the type `T` with
the types of the positions of the states `Ss` at the positions of the nesting `λ`, for a corecursor
of the grade `r` of the block whose names are `names`, at the instance `qs`, `ls`, `ps`, of the sort
`κ`, with the branches `gs`, and the constant `χ` of the ownership of the result, in a signature.
-/
inductive Term.Resumed (sig : Signature) (names : List Name) (r : Grade) (qs : List Quality)
    (ls : List (Level k)) (ps : List Grade) (κ : Universe k) (χ : Grade) :
    {Γ : Scope} → States k Γ → DestructorBranches k Γ → Nest Name → Term k Γ → Term k Γ →
      Term k Γ → Prop where
  /-- No position: the term itself. -/
  | plain {Γ : Scope} {Ss : States k Γ} {gs : DestructorBranches k Γ} {T t : Term k Γ} :
      Term.Resumed sig names r qs ls ps κ χ Ss gs .plain T t t
  /-- A position, which holds the type `D` of the block: the resumption of the position into the
  corecursor of `D` at the arguments of the instance `T`, `Term.observed`.
  RFC: `\mathsf{resume}` -/
  | block {Γ : Scope} {Ss : States k Γ} {gs : DestructorBranches k Γ} {T t : Term k Γ}
      {D : Name} (hT : T.IsInst) :
      Term.Resumed sig names r qs ls ps κ χ Ss gs (.direct D) T t
        (Term.observed names (some D) r qs ls ps T Ss gs κ χ t)
  /-- An instance of a codata type that has a map, whose nesting is not a position, and whose
  destructors are strictly positive in the parameters whose arguments have positions: the corecursor
  without state of this instance whose branch of each of its destructors resumes the observation of
  the term by this destructor, at the nesting of its result, whose variables are the parameters of
  the type, at the nestings of their arguments, and whose branch of each destructor of the other
  types of the block is the term. -/
  | codata {Γ : Scope} {Ss : States k Γ} {gs : DestructorBranches k Γ} {t : Term k Γ}
      {decl : TypeDeclaration} {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
      {E : Name} {qs' : List Quality} {ls' : List (Level k)} {ps' : List Grade}
      {as : InstanceArgs k Γ decl.scope} {νs : List (Nest Name)}
      {gs' : DestructorBranches k Γ}
      (h : sig.HasCodataType E decl T)
      (hqp : Instance.AsMany decl.sorts decl.grades qs' ps') (hl : ls'.length = decl.levels)
      (has : as.InstancesAt νs)
      (hpos : ∀ (e : Scope.Entry) (x : Var decl.scope e), Nesting.ofArgs νs x ≠ .plain →
        Destructors.Positive (fun _ _ => True) x (T.body hqp.inst))
      (hgl : gs'.length = decl.codataCases.length)
      (hgo : ∀ i j (T' : CodataType decl.sorts decl.grades decl.levels decl.scope) d,
        decl.codataCases[i]? = some (j, T', d) → T'.name ≠ E → gs'.get i = some ⟨0, 0, 0, t⟩)
      (hgs : ∀ i j d, decl.codataCases[i]? = some (j, T, d) →
        ∃ (p q ς : Grade) (ps₁ : List Parameter) (Ξ : Scope) (Θ : Telescope decl.levels Ξ ps₁)
          (B : Term decl.levels (Ξ.extend ps₁.length)) (ψ : ResultOwnership Grade ps₁.length)
          (_ : (T.body hqp.inst).Pos d p q ς Ξ Θ B ψ) (g : _),
        gs'.get i = some ⟨0, 0, ps₁.length, g⟩)
      (hgt : ∀ i j d (p q ς : Grade) (ps₁ : List Parameter) (Ξ : Scope)
        (Θ : Telescope decl.levels Ξ ps₁) (B : Term decl.levels (Ξ.extend ps₁.length))
        (ψ : ResultOwnership Grade ps₁.length) (g : Term k (Γ.extend ps₁.length)),
        decl.codataCases[i]? = some (j, T, d) → (hd : (T.body hqp.inst).Pos d p q ς Ξ Θ B ψ) →
        gs'.get i = some ⟨0, 0, ps₁.length, g⟩ →
        Term.Resumed sig names r qs ls ps κ χ (Ss.rename (Ren.weakenN ps₁.length))
          (gs.rename (Ren.weakenN ps₁.length))
          (B.nest (fun _ => none) (Nesting.liftN ps₁.length (hd.nesting (Nesting.ofArgs νs))))
          ((B.substLevels (ls'.getFin hl)).subst
            (Subst.liftN _ (hd.obsSubstOf E qs' ls' ps' as t)))
          (t.observation E qs' ls' ps' (InstanceArgs.positionsIn names κ r χ Ss νs as) d ps₁)
          g) :
      Term.Resumed sig names r qs ls ps κ χ Ss gs (.inst νs) (.inst E qs' ls' ps' as) t
        (.corec Grade.one E qs' ls' ps' as .nil (.cons 0 .nil [] .nil) gs')

/-- The type of a resumption is an instance at the positions of its nesting. -/
theorem Term.Resumed.instancesAt {sig : Signature} {names : List Name} {r : Grade}
    {qs : List Quality} {ls : List (Level k)} {ps : List Grade} {κ : Universe k} {χ : Grade}
    {Γ : Scope} {Ss : States k Γ} {gs : DestructorBranches k Γ} {ν : Nest Name}
    {T t w : Term k Γ} (h : Term.Resumed sig names r qs ls ps κ χ Ss gs ν T t w) :
    T.InstancesAt ν := by
  cases h with
  | plain => trivial
  | block hT => exact hT
  | codata _ _ _ has => exact has

/-- The branch of each destructor of the block of `decl` has a resumption at the nesting of its
result, in the signature `sig`, at the instance `I` of `hqp`, at the closed levels `ls`, for a
corecursor of the grade `r`, at every closed substitution of the variables of the result, every
states, branches and term, as the observation of a corecursor of the block asks. -/
def TypeDeclaration.Resumes (sig : Signature) (decl : TypeDeclaration) {qs : List Quality}
    {ps : List Grade} (hqp : Instance.AsMany decl.sorts decl.grades qs ps) {ls : List (Level 0)}
    (hl : ls.length = decl.levels) (r : Grade) : Prop :=
  ∀ {j : Nat} {T' : CodataType decl.sorts decl.grades decl.levels decl.scope},
    decl.codataTypes[j]? = some T' → ∀ {d : Name} {p q ς : Grade} {ps₁ : List Parameter}
    {Ξ : Scope} {Θ : Telescope decl.levels Ξ ps₁} {B : Term decl.levels (Ξ.extend ps₁.length)}
    {ψ : ResultOwnership Grade ps₁.length}, (T'.body hqp.inst).Pos d p q ς Ξ Θ B ψ →
    ∀ (φ : Subst 0 [] (Ξ.extend ps₁.length)) (Ss : States 0 []) (gs : DestructorBranches 0 [])
      (t : Term 0 []), ∃ w, Term.Resumed sig decl.names r qs ls ps
        ((decl.sort hqp.inst).substLevels (ls.getFin hl))
        (ψ.constant.getD .unrestrictedUnrestricted) Ss gs (B.blockNest decl.names)
        ((B.substLevels (ls.getFin hl)).subst φ) t w

end Sic.Core
