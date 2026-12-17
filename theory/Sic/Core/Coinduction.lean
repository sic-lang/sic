module

public import Sic.Core.Prelude

/-!
# Coinduction

This module defines the notations of the rule `(coind)` of annex 15 of RFC 36: the telescope and the
result of a destructor at the observations of each of the two terms by the destructors before it,
the context `Γ_ji` of the premise of its branch, which binds the variables that annex 08 gives the
branch, the types of the branch, and the cases of the block and their branches, over which the
premises of the rule quantify.

The two terms `x₁` and `x₂` are the variables of the scope `Γ, x₁, x₂`, in which the telescopes
`Θ_1ji` and `Θ_2ji` and the results `B_1ji` and `B_2ji` live; the context `Γ_ji` weakens them past
the hypothesis `y`.
The context `Γ_ji` is a relation rather than a function of the two telescopes, as the rule states it
by two premises, one for each outcome of the test whether the telescopes are the same.
Its scope adds the variables of the branch in groups, while the branch is a term over one group of
new variables, `Scope.extend` adding them one at a time: a renaming of the branch into the context
keeps each of its variables, which only the representation of the variables needs.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {k : Nat}

/-! ## Observations of the Two Terms

At the observations of the two terms `x₁` and `x₂` by the destructors before it, a destructor has
the telescope `Θ_bji` and the result `B_bji`. -/

/-- `Θ_bji = Θ_ji[ā / Δ, x_b.T_j / d̄_ji,1]`: the telescope of the destructor `d` of the codata
type `D`, at the levels `L`, at the observations of the term `x_b` of the instance
`D.{s̄; l̄; p̄} ā` by the destructors before it. -/
def Destructors.Pos.coindTelescope {k' : Nat} {Γ Δ : Scope} {d : Name} {p q ς : Grade}
    {ps' : List Parameter} {ns : List Name} {ds : Destructors k' Δ ns} {Ξ : Scope}
    {Θ : Telescope k' Ξ ps'} {B : Term k' (Ξ.extend ps'.length)}
    {ψ : ResultOwnership Grade ps'.length} (hd : Destructors.Pos d p q ς ds Ξ Θ B ψ)
    (L : Fin k' → Level k) (D : Name) (qs : List Quality) (ls : List (Level k)) (ps : List Grade)
    (as : InstanceArgs k Γ Δ) (x : Var (Γ.extend 2) .var) : Telescope k (Γ.extend 2) ps' :=
  (Θ.substLevels L).subst (hd.obsSubstOf D qs ls ps (as.rename (Ren.weakenN 2)) (.var₀ x))

/-- `B_ji[ā / Δ, x_b.T_j / d̄_ji,1]`: the result of the destructor `d` of the codata type `D`, at
the levels `L`, at the observations of the term `x_b` of the instance `D.{s̄; l̄; p̄} ā` by the
destructors before it, in the scope extended by the variables of its telescope. -/
def Destructors.Pos.coindResult {k' : Nat} {Γ Δ : Scope} {d : Name} {p q ς : Grade}
    {ps' : List Parameter} {ns : List Name} {ds : Destructors k' Δ ns} {Ξ : Scope}
    {Θ : Telescope k' Ξ ps'} {B : Term k' (Ξ.extend ps'.length)}
    {ψ : ResultOwnership Grade ps'.length} (hd : Destructors.Pos d p q ς ds Ξ Θ B ψ)
    (L : Fin k' → Level k) (D : Name) (qs : List Quality) (ls : List (Level k)) (ps : List Grade)
    (as : InstanceArgs k Γ Δ) (x : Var (Γ.extend 2) .var) :
    Term k ((Γ.extend 2).extend ps'.length) :=
  (B.substLevels L).subst
    (Subst.liftN _ (hd.obsSubstOf D qs ls ps (as.rename (Ren.weakenN 2)) (.var₀ x)))

/-! ## Context of a Branch

The context `Γ_ji` of the premise of the branch of a destructor extends the context
`Γ, x₁ : T_j, x₂ : T_j, y : A_j` by the arguments at the first term, which are those at the second
when the two telescopes are the same, and otherwise by the arguments at the second term and the
hypotheses `y_Θ` and `y_t̄`. -/

/-- The context `Γ_ji` of the premise of a branch, in the scope `Γ, x₁, x₂, y` extended by `n`
arguments: its scope and the number of variables that the branch binds after `y`, with the renaming
of the branch into the scope, and the embeddings of the arguments `z̄₁` at the first term and `z̄₂`
at the second, which also keep `Γ, x₁, x₂`. -/
structure CoindBranch (k : Nat) (Γ : Scope) (n : Nat) where
  /-- The scope of the context. -/
  scope : Scope
  /-- The context `Γ_ji`. -/
  ctx : Context k scope
  /-- The number of variables that the branch binds after `y`. -/
  arity : Nat
  /-- The renaming of the branch into the scope of the context. -/
  ren : Ren scope ((Γ.extend 3).extend arity)
  /-- The embedding of the scope `Γ, x₁, x₂, z̄₁`. -/
  emb₁ : Ren scope ((Γ.extend 2).extend n)
  /-- The embedding of the scope `Γ, x₁, x₂, z̄₂`. -/
  emb₂ : Ren scope ((Γ.extend 2).extend n)

/-- `Γ_ji = Γ, x₁ : T_j, x₂ : T_j, y : A_j, Θ_1ji`, when the two telescopes are the same: the
context `ctx` of `Γ, x₁, x₂, y` extended by the telescope `Θ`, whose variables are those of the
branch, the arguments at both terms. -/
def Context.coindSame {Γ : Scope} {ps : List Parameter} (ctx : Context k (Γ.extend 3))
    (Θ : Telescope k (Γ.extend 2) ps) : CoindBranch k Γ ps.length where
  scope := (Γ.extend 3).extend ps.length
  ctx := ctx.append (Θ.rename Ren.weaken)
  arity := ps.length
  ren := fun x => x
  emb₁ := Ren.liftN ps.length Ren.weaken
  emb₂ := Ren.liftN ps.length Ren.weaken

/-- `Γ_ji = Γ, x₁ : T_j, x₂ : T_j, y : A_j, Θ_1ji, Θ_2ji, y_Θ, y_t̄`, when the two telescopes
differ: the context `ctx` of `Γ, x₁, x₂, y` extended by the telescopes `Θ₁` and `Θ₂`, whose entries
live in the sorts `κs`, and by the hypotheses `y_Θ : ⟨Θ₁⟩ ∼ ⟨Θ₂⟩`, at the universe of the level
`l̂ = level_κ̄(0)`, and `y_t̄ : transp(U_l̂, ⟨Θ₁⟩, ⟨Θ₂⟩, x. x : U_l̂, y_Θ, ⟨z̄₁⟩) ∼ ⟨z̄₂⟩`, in
the scope whose variables `z̄₁, z̄₂, y_Θ, y_t̄` are those of the branch. -/
def Context.coindDiffer {Γ : Scope} {ps : List Parameter} (ctx : Context k (Γ.extend 3))
    (Θ₁ Θ₂ : Telescope k (Γ.extend 2) ps) (κs : List (Universe k)) : CoindBranch k Γ ps.length :=
  let n := ps.length
  let l := Telescope.packLevel κs .zero
  let w : Ren (((Γ.extend 3).extend n).extend n) (Γ.extend 3) := fun x => (x.weakenN n).weakenN n
  let P₁ := ((Θ₁.rename Ren.weaken).pack κs l).rename w
  let P₂ := ((Θ₂.rename Ren.weaken).pack κs l).rename w
  let t₁ := ((Args.bound ps).pack ((Θ₁.rename Ren.weaken).rename (Ren.weakenN n)) κs l).rename
    (Ren.weakenN n)
  let t₂ := (Args.bound ps).pack
    (((Θ₂.rename Ren.weaken).rename (Ren.weakenN n)).rename (Ren.weakenN n)) κs l
  { scope := (((Γ.extend 3).extend n).extend n).extend 2
    ctx := (((ctx.append (Θ₁.rename Ren.weaken)).append
        ((Θ₂.rename Ren.weaken).rename (Ren.weakenN n))).var
        (.equality .type (.succ l) (.sort ⟨.type, l⟩) P₁ P₂)).var
      (.equality .type l (P₂.rename Ren.weaken)
        (.transp (.sort ⟨.type, l⟩) (P₁.rename Ren.weaken) (P₂.rename Ren.weaken) (.var₀ .zero)
          ⟨.type, l⟩ (.var₀ .zero) (t₁.rename Ren.weaken))
        (t₂.rename Ren.weaken))
    arity := 2 + (n + n)
    ren := fun x => Ren.liftN 2 (Ren.extendAdd n n) (Ren.extendAdd 2 (n + n) x)
    emb₁ := fun x => ((Ren.liftN n Ren.weaken x).weakenN n).weakenN 2
    emb₂ := fun x => (Ren.liftN n (Ren.weakenN n) (Ren.liftN n Ren.weaken x)).weakenN 2 }

/-- `Γ_ji`: the branch `cb` has the context of `Γ, x₁, x₂, y` extended as the telescopes `Θ₁` and
`Θ₂` of a destructor at the two terms require, whose entries live in the sorts `κs` when they
differ. -/
inductive CoindBranch.Of {Γ : Scope} {ps : List Parameter} (ctx : Context k (Γ.extend 3))
    (Θ₁ Θ₂ : Telescope k (Γ.extend 2) ps) (κs : List (Universe k)) :
    CoindBranch k Γ ps.length → Prop where
  /-- The two telescopes are the same. -/
  | same (h : Θ₁ = Θ₂) : CoindBranch.Of ctx Θ₁ Θ₂ κs (ctx.coindSame Θ₁)
  /-- The two telescopes differ. -/
  | differ (h : Θ₁ ≠ Θ₂) : CoindBranch.Of ctx Θ₁ Θ₂ κs (ctx.coindDiffer Θ₁ Θ₂ κs)

/-- The branch `cb` at the levels `ls'`, whose context only changes. -/
def CoindBranch.substLevels {k' : Nat} {Γ : Scope} {n : Nat} (cb : CoindBranch k Γ n)
    (ls' : Fin k → Level k') : CoindBranch k' Γ n :=
  ⟨cb.scope, cb.ctx.substLevels ls', cb.arity, cb.ren, cb.emb₁, cb.emb₂⟩

/-! ## Types of a Branch

In the context `Γ_ji`, the branch of a destructor whose result is the same at the two terms proves
the observations of the two terms equal, that of a destructor whose result differs proves the
observation of the first term, cast along the hypothesis `y_B`, equal to the observation of the
second, and that of a recursive destructor proves that the relation of the type of its result
relates them. -/

namespace CoindBranch

variable {Γ : Scope} {n : Nat}

/-- The renaming that keeps the scope `Γ` in the scope of the context. -/
def outer (cb : CoindBranch k Γ n) : Ren cb.scope Γ := fun x => cb.emb₁ ((x.weakenN 2).weakenN n)

/-- `B_1ji ∼.{U; l + 1}_{s_l} B_2ji`: the type of the hypothesis `y_B` that the results `B₁` and
`B₂` at the two terms, types of the sort `κ = s_l`, are equal. -/
def resultEq (cb : CoindBranch k Γ n) (κ : Universe k) (B₁ B₂ : Term k ((Γ.extend 2).extend n)) :
    Term k cb.scope :=
  .equality .type (.succ κ.level) (.sort κ) (B₁.rename cb.emb₁) (B₂.rename cb.emb₂)

/-- `x₁.(T_j.d_ji)(z̄₁) ∼.{s; l}_{B_1ji} x₂.(T_j.d_ji)(z̄₂)`: the type of the branch of a destructor
whose result `B₁` is the same at the two terms, a type of the sort `κ = s_l`, and the observations
`o₁` and `o₂` of the two terms are equal. -/
def obsEq (cb : CoindBranch k Γ n) (κ : Universe k) (B₁ o₁ o₂ : Term k ((Γ.extend 2).extend n)) :
    Term k cb.scope :=
  .equality κ.quality κ.level (B₁.rename cb.emb₁) (o₁.rename cb.emb₁) (o₂.rename cb.emb₂)

/-- `transp(s_l, B_1ji, B_2ji, x. x : s_l, y_B, x₁.(T_j.d_ji)(z̄₁)) ∼.{s; l}_{B_2ji}
x₂.(T_j.d_ji)(z̄₂)`: the type of the branch of a destructor whose results `B₁` and `B₂` at the two
terms, types of the sort `κ = s_l`, differ, in the context extended by `y_B`, where the observation
`o₁` of the first term, cast along `y_B`, and the observation `o₂` of the second are equal. -/
def castEq (cb : CoindBranch k Γ n) (κ : Universe k)
    (B₁ B₂ o₁ o₂ : Term k ((Γ.extend 2).extend n)) : Term k (cb.scope.extend 1) :=
  .equality κ.quality κ.level ((B₂.rename cb.emb₂).rename Ren.weaken)
    (.transp (.sort κ) ((B₁.rename cb.emb₁).rename Ren.weaken)
      ((B₂.rename cb.emb₂).rename Ren.weaken) (.var₀ .zero) κ (.var₀ .zero)
      ((o₁.rename cb.emb₁).rename Ren.weaken))
    ((o₂.rename cb.emb₂).rename Ren.weaken)

/-- The renaming of a branch that also binds the hypothesis `y_B` into the scope of the context
extended by it. -/
def castRen (cb : CoindBranch k Γ n) :
    Ren (cb.scope.extend 1) ((Γ.extend 3).extend (1 + cb.arity)) :=
  fun x => Ren.lift cb.ren (Ren.extendAdd 1 cb.arity x)

/-- `A_j'[b̄ / w̄, x₁.(T_j.d_ji)(z̄₁) / x₁, x₂.(T_j.d_ji)(z̄₂) / x₂]`: the type of the branch of a
recursive destructor, the relation `A` of the type of its result, over the scope `Δ` that `ρ`
embeds, at the arguments `b̄` that vary of the result and at the observations `o₁` and `o₂` of the
two terms. -/
def relAt {Δ : Scope} {ps : List Parameter} (cb : CoindBranch k Γ n) (ρ : Ren Γ Δ)
    (A : Term k ((Δ.extend ps.length).extend 2)) (bs : Args k ((Γ.extend 2).extend n) ps)
    (o₁ o₂ : Term k ((Γ.extend 2).extend n)) : Term k cb.scope :=
  (A.rename (Ren.liftN 2 (Ren.liftN ps.length (fun x => cb.outer (ρ x))))).relationAt
    (bs.rename cb.emb₂) (o₁.rename cb.emb₁) (o₂.rename cb.emb₂)

/-- `A_j'[b̄ / w̄, transp(s_l, B_1ji, B_2ji, x. x : s_l, y_B, x₁.(T_j.d_ji)(z̄₁)) / x₁,
x₂.(T_j.d_ji)(z̄₂) / x₂]`: the type of the branch of a recursive destructor whose results `B₁` and
`B₂` at the two terms, types of the sort `κ = s_l`, differ, in the context extended by `y_B`, the
relation `A` of the type of its result, over the scope `Δ` that `ρ` embeds, at the arguments `b̄`
that vary of the result at the second term, at the observation `o₁` of the first term, cast along
`y_B`, and at the observation `o₂` of the second. -/
def castRel {Δ : Scope} {ps : List Parameter} (cb : CoindBranch k Γ n) (κ : Universe k)
    (ρ : Ren Γ Δ) (A : Term k ((Δ.extend ps.length).extend 2))
    (bs : Args k ((Γ.extend 2).extend n) ps) (B₁ B₂ o₁ o₂ : Term k ((Γ.extend 2).extend n)) :
    Term k (cb.scope.extend 1) :=
  (A.rename (Ren.liftN 2 (Ren.liftN ps.length (fun x => Ren.weaken (cb.outer (ρ x)))))).relationAt
    ((bs.rename cb.emb₂).rename Ren.weaken)
    (.transp (.sort κ) ((B₁.rename cb.emb₁).rename Ren.weaken)
      ((B₂.rename cb.emb₂).rename Ren.weaken) (.var₀ .zero) κ (.var₀ .zero)
      ((o₁.rename cb.emb₁).rename Ren.weaken))
    ((o₂.rename cb.emb₂).rename Ren.weaken)

end CoindBranch

/-! ## Cases and Branches of the Block

A premise of the rule quantifies over the cases of the block, each destructor of each type of the
block, and over the branch of each case: the relation of the type of the case and the context
`Γ_ji` of its branch. -/

/-- `d̄_j[s̄' / s̄, l̄' / l̄, p̄' / p̄] = (d̄_ji,1 | d_ji : (Θ_ji ⊢ B_ji …) | d̄_ji,2)`: the case
`i` of the block at the instance `I`, the destructor `d` of the type `T'` at the position `j` of the
block, with its decomposition among the destructors of its type.
The case depends on the instance alone, so that it is the same case at other levels and under a
substitution of the terms.
RFC: `\mathsf{coind}` -/
structure TypeDeclaration.CoindCase (decl : TypeDeclaration) (I : Instance decl.sorts decl.grades)
    where
  /-- The position `i` of the case among the cases of the block. -/
  i : Nat
  /-- The position `j` of the type of the case in the block. -/
  j : Nat
  /-- The type `T_j` of the case. -/
  T' : CodataType decl.sorts decl.grades decl.levels decl.scope
  /-- The destructor `d_ji` of the case. -/
  d : Name
  /-- The grade of the destructor. -/
  p : Grade
  /-- The grade of the observed term. -/
  q : Grade
  /-- The grade of the state. -/
  ς : Grade
  /-- The parameters of the telescope of the destructor. -/
  ps₁ : List Parameter
  /-- The scope of the destructor, after the destructors before it. -/
  Ξ : Scope
  /-- The telescope `Θ_ji` of the destructor. -/
  Θ : Telescope decl.levels Ξ ps₁
  /-- The result `B_ji` of the destructor. -/
  B : Term decl.levels (Ξ.extend ps₁.length)
  /-- The ownership of the result. -/
  ψ : ResultOwnership Grade ps₁.length
  /-- The case is the destructor `d` of the type at the position `j`. -/
  hi : decl.codataCases[i]? = some (j, T', d)
  /-- The decomposition of the destructors of the type at the destructor. -/
  hd : (T'.body I).Pos d p q ς Ξ Θ B ψ

namespace TypeDeclaration.AsMany

variable {decl : TypeDeclaration} {qs : List Quality} {ls : List (Level k)} {ps : List Grade}
  {Γ : Scope}

/-- `Γ, x₁ : T_j, x₂ : T_j`: the context `ctx` extended by the parameters that vary of the
declaration at the instance and by the two terms `x₁` and `x₂` of the type `D` of the block.
RFC: `\mathsf{coind}` -/
abbrev coindContext (hI : decl.AsMany qs ls ps) (ctx : Context k Γ)
    (as : InstanceArgs k Γ decl.scope) (D : Name) :
    Context k ((Γ.extend decl.varyingParams.length).extend 2) :=
  ((ctx.append (hI.varyingTelescope as)).var (hI.typeAt D as)).var
    ((hI.typeAt D as).rename Ren.weaken)

/-- `Θ_bji`: the telescope of the destructor of the case `c` at the observations of the term `x_b`
by the destructors before it.
RFC: `\mathsf{coind}` -/
abbrev coindTelescope (hI : decl.AsMany qs ls ps) (c : decl.CoindCase hI.inst)
    (as : InstanceArgs k Γ decl.scope)
    (x : Var ((Γ.extend decl.varyingParams.length).extend 2) .var) :
    Telescope k ((Γ.extend decl.varyingParams.length).extend 2) c.ps₁ :=
  c.hd.coindTelescope hI.levelSubst c.T'.name qs ls ps (as.boundVarying decl.varying) x

/-- `B_bji`: the result of the destructor of the case `c` at the observations of the term `x_b` by
the destructors before it.
RFC: `\mathsf{coind}` -/
abbrev coindResult (hI : decl.AsMany qs ls ps) (c : decl.CoindCase hI.inst)
    (as : InstanceArgs k Γ decl.scope)
    (x : Var ((Γ.extend decl.varyingParams.length).extend 2) .var) :
    Term k (((Γ.extend decl.varyingParams.length).extend 2).extend c.ps₁.length) :=
  c.hd.coindResult hI.levelSubst c.T'.name qs ls ps (as.boundVarying decl.varying) x

/-- `x_b.(T_j.d_ji)(z̄)`: the observation of the term `x_b` by the destructor of the case `c`, at
the variables `z̄` of its telescope.
RFC: `\mathsf{coind}` -/
abbrev coindObservation (hI : decl.AsMany qs ls ps) (c : decl.CoindCase hI.inst)
    (as : InstanceArgs k Γ decl.scope)
    (x : Var ((Γ.extend decl.varyingParams.length).extend 2) .var) :
    Term k (((Γ.extend decl.varyingParams.length).extend 2).extend c.ps₁.length) :=
  (Term.var₀ x : Term k ((Γ.extend decl.varyingParams.length).extend 2)).observation c.T'.name qs
    ls ps ((as.boundVarying decl.varying).rename (Ren.weakenN 2)) c.d c.ps₁

end TypeDeclaration.AsMany

/-- `∀ j, i. Γ_ji = …`: a case `c` of the block at the instance `hI` and the arguments `as`, the
relation `A'` of its type among the relations `As`, and the context `cb` of its branch, whose
entries live in the sorts `κΘs i` when the telescopes of the case at the two terms differ.
RFC: `\mathsf{coind}` -/
structure CoindBranchAt {Γ : Scope} (ctx : Context k Γ) {decl : TypeDeclaration}
    {qs : List Quality} {ls : List (Level k)} {ps : List Grade} (hI : decl.AsMany qs ls ps)
    (as : InstanceArgs k Γ decl.scope)
    (As : Terms k ((Γ.extend decl.varyingParams.length).extend 2))
    (κΘs : Nat → List (Universe k)) where
  /-- The case. -/
  c : decl.CoindCase hI.inst
  /-- The relation `A_j` of the type of the case. -/
  A' : Term k ((Γ.extend decl.varyingParams.length).extend 2)
  /-- The relation is the one of the type of the case. -/
  hA' : As.get c.j = some A'
  /-- The context `Γ_ji` of the branch. -/
  cb : CoindBranch k (Γ.extend decl.varyingParams.length) c.ps₁.length
  /-- The context extends `Γ, Θ_{Δ'_nu}, x₁ : T_j, x₂ : T_j, y : A_j` as the telescopes of the case
  at the two terms require. -/
  hcb : CoindBranch.Of ((hI.coindContext ctx as c.T'.name).var A')
    (hI.coindTelescope c as (.succ .zero)) (hI.coindTelescope c as .zero) (κΘs c.i) cb

end Sic.Core
