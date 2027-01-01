module

public import Sic.Core.Projections
public import Sic.Core.Results
public import Sic.Core.Resumption
public import Sic.Core.Substitution.Levels
import Sic.Core.Results.Functionality
import Sic.Core.Resumption.Functionality
import Sic.Core.Syntax.Signature

/-!
# Reduction

This module defines the weak head reduction of annex 16 of RFC 36, `Σ ⊢ t ⟶ u`, the computation of
the type theory: the meaning computes the closed terms, `Σ ⊢ t ⇓ v`, and the erasure is sound for
this computation.
The core reduces by the rule `(δ_⟶)`, which unfolds a definition whose entry records a universe
`U_l` as the sort of its type, so that a definition whose type is a proposition takes no step, the
data types by `(ι_⟶)`, which runs the branch of a constructor that a recursor eliminates, and
`(rec_⟶)`, which reduces the term that a recursor eliminates, both for a recursor whose motives are
in a universe `U_l`, so that a recursor whose motives are propositions takes no step, the codata
types by `(β_⟶)`, which runs the branch of a destructor in the corecursor that it observes, and
`(d_⟶)`, which reduces the term that an observation observes, both for a destructor whose result
the block records in a universe, so that an observation whose result is a proposition takes no
step, and the equality by the steps of the transport, for a transport whose motive is in a universe
`U_l`, so that a transport whose motive is a proposition takes no step.
A cast is a transport whose type is the sort of its motive and whose motive is its variable, the
transport of its term from its first type to its second one.
A transport that is not a cast steps to the cast of its term between the two instances of its
motive.
A cast reduces its first type, then its second one, and computes by the heads of these two types:
between two sorts it steps to its term, between two instances of a data type it reduces its term,
then casts the fields of the constructor that it finds, and between two instances of a codata type
it computes only when it is observed, as a corecursor does, an observation of it being the cast of
the observation of its term at its arguments cast back.
The proof of a cast is read by no step.
A canonical form is a sort, an instance of a declared type, a constructor applied to the terms of
its fields, a corecursor, an equality, or a cast between two instances of a codata type with the
same head.
A head normal form is a canonical form or a neutral term, stuck on a variable or on a declared
constant, which has no body to unfold, or a recursor or an observation of a neutral term, a cast
that waits for one of its types or for its term when this one is neutral, or a cast between two
canonical types whose heads differ.
Two head normal forms have the same head at a sort when they are two sorts of the same quality at
equal levels, or two instances of a declared type at the same qualities and grades, at which its
declaration has this sort and records the same sorts.

The reduction is untyped and defined on open terms, since the meaning defines the judgments from it
and the algorithm of the conversion reduces terms of a context.

ADE reduce typed terms, [`Γ ⊢ t ⇒ u ∷ A`][ADE], so that a step gives the equality of its two sides
at once, which their logical relation needs before it proves the preservation of the types; their
definitions are numbered in their context, so that two definitions never share a name, while the
names of a signature are distinct when it is well formed.
Here `Red.eqTerm`, in `Sic/Core/StepEquality.lean`, gives this equality under the premises that a
step does not hold.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

/-! ## Head Normal Forms -/

/-- The transport of the motive `C` of the sort `κ` over a type `A` is a cast: `A` is the sort `κ`,
at an equal level, and `C` its variable.
The levels are compared by their equality, as everywhere in the reduction, so that two transports
equal up to their levels take the same steps. -/
def Term.IsCast {k : Nat} {Γ : Scope} (A : Term k Γ) (C : Term k (.var :: Γ)) (κ : Universe k) :
    Prop :=
  ∃ κ₀, A = .sort κ₀ ∧ Universe.LevelEquiv κ₀ κ ∧ C = .var .zero .nil

/-- `(head_=)`: `w₁` and `w₂` have the same head at the sort `κ`: they are two sorts of the same
quality at equal levels, or two instances of a declared type at the same qualities and grades, at
which its declaration has the sort `κ` and records the same sorts, for the fields of all its
constructors, or for the arguments and the results of all its destructors.
RFC: `\mathsf{head}_=` -/
inductive Term.SameHead (sig : Signature) {k : Nat} {Γ : Scope} (κ : Universe k) :
    Term k Γ → Term k Γ → Prop where
  /-- Two sorts of the same quality at equal levels. -/
  | sort {s : Quality} {l₁ l₂ : Level k} (hl : l₁ ≈ l₂) :
      SameHead sig κ (.sort ⟨s, l₁⟩) (.sort ⟨s, l₂⟩)
  /-- Two instances of a data type. -/
  | data {decl : TypeDeclaration} {D : Name}
      {T : DataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls₁ ls₂ : List (Level k)} {ps : List Grade} {as₁ as₂ : InstanceArgs k Γ decl.scope}
      (h : sig.HasDataType D decl T) (hI₁ : decl.AsMany qs ls₁ ps) (hI₂ : decl.AsMany qs ls₂ ps)
      (hs₁ : Universe.LevelEquiv hI₁.sort κ) (hs₂ : Universe.LevelEquiv hI₂.sort κ)
      (hκ : ∀ c ∈ T.constructors, Universe.ListEquiv (c.sortsAt hI₁.inst hI₁.levelSubst)
        (c.sortsAt hI₂.inst hI₂.levelSubst)) :
      SameHead sig κ (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂)
  /-- Two instances of a codata type. -/
  | codata {decl : TypeDeclaration} {D : Name}
      {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls₁ ls₂ : List (Level k)} {ps : List Grade} {as₁ as₂ : InstanceArgs k Γ decl.scope}
      (h : sig.HasCodataType D decl T) (hI₁ : decl.AsMany qs ls₁ ps) (hI₂ : decl.AsMany qs ls₂ ps)
      (hs₁ : Universe.LevelEquiv hI₁.sort κ) (hs₂ : Universe.LevelEquiv hI₂.sort κ)
      (hκ : Universe.ListEquiv ((T.body hI₁.inst).substLevels hI₁.levelSubst).sorts
        ((T.body hI₂.inst).substLevels hI₂.levelSubst).sorts) :
      SameHead sig κ (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂)

/-- `t` is a canonical form: a sort, an instance of a declared type, a constructor, a corecursor, an
equality or a cast between two instances of a codata type with the same head.
No canonical form is neutral, as `Canonical.not_neutral` says.
RFC: `\mathsf{canonical}_t` -/
inductive Canonical (sig : Signature) {k : Nat} {Γ : Scope} : Term k Γ → Prop where
  /-- `U_l` and `Ω_l`.

  ADE: [`Uₙ`][ADE], in `Definition/Untyped/Whnf.agda`. -/
  | sort (κ : Universe k) : Canonical sig (.sort κ)
  /-- `T = D.{s̄; l̄; p̄} ā`, an instance of a declared type. -/
  | inst {Δ : Scope} (D : Name) (qs : List Quality) (ls : List (Level k)) (ps : List Grade)
      (as : InstanceArgs k Γ Δ) : Canonical sig (.inst D qs ls ps as)
  /-- `T.c(t̄)`, a constructor applied to the terms of its fields, which it does not compute.

  ADE: [`zeroₙ`][ADE], in `Definition/Untyped/Whnf.agda`.

  ADE: [`sucₙ`][ADE], in `Definition/Untyped/Whnf.agda`.

  ADE: [`prodₙ`][ADE], in `Definition/Untyped/Whnf.agda`.

  ADE: [`starₙ`][ADE], in `Definition/Untyped/Whnf.agda`. -/
  | ctor {Δ : Scope} (D : Name) (qs : List Quality) (ls : List (Level k)) (ps : List Grade)
      (as : InstanceArgs k Γ Δ) (c : Name) (ts : Terms k Γ) :
      Canonical sig (.ctor D qs ls ps as c ts)
  /-- `corec_r T from t̄ return Θ̄ with ḡ`, a corecursor, which computes only when it is observed.
  Its counterpart in ADE is for the functions.

  ADE: [`lamₙ`][ADE], in `Definition/Untyped/Whnf.agda`. -/
  | corec {Δ : Scope} (r : Grade) (D : Name) (qs : List Quality) (ls : List (Level k))
      (ps : List Grade) (as : InstanceArgs k Γ Δ) (ss : Terms k Γ) (Ss : States k Γ)
      (gs : DestructorBranches k Γ) : Canonical sig (.corec r D qs ls ps as ss Ss gs)
  /-- `t ∼.{s; l}_A u`, an equality. -/
  | equality (s : Quality) (l : Level k) (A t u : Term k Γ) :
      Canonical sig (.equality s l A t u)
  /-- `transp(U_l, T₁, T₂, x. x : U_l, e, u)`, a cast between two instances of a codata type with
  the same head, which computes only when it is observed, whatever its term. -/
  | cast {κ₀ κ : Universe k} {decl : TypeDeclaration} {D : Name}
      {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls₁ ls₂ : List (Level k)} {ps : List Grade} {as₁ as₂ : InstanceArgs k Γ decl.scope}
      {T₁ T₂ e u : Term k Γ} (hκ₀ : Universe.LevelEquiv κ₀ κ) (hκ : κ.quality = .type)
      (hT : sig.HasCodataType D decl T) (h₁ : T₁ = .inst D qs ls₁ ps as₁)
      (h₂ : T₂ = .inst D qs ls₂ ps as₂) (hh : Term.SameHead sig κ T₁ T₂) :
      Canonical sig (.transp (.sort κ₀) T₁ T₂ (.var .zero .nil) κ e u)

/-- `t` is neutral: its reduction is stuck on a variable or on a declared constant, or on a cast
between two canonical types whose heads differ.
RFC: `\mathsf{neutral}_t`

ADE: [`Neutral`][ADE], in `Definition/Untyped/Neutral.agda`. -/
inductive Neutral (sig : Signature) {k : Nat} {Γ : Scope} : Term k Γ → Prop where
  /-- `x[t̄]`: a variable, or a second-order variable applied to arguments.

  ADE: [`var`][ADE], in `Definition/Untyped/Neutral.agda`. -/
  | var {e : Scope.Entry} (x : Var Γ e) (ts : Args k Γ e.params) : Neutral sig (.var x ts)
  /-- `f.{s̄; l̄; p̄}`: a declared constant, which has no body.
  Its counterpart in ADE is for the opaque definitions.

  ADE: [`defn`][ADE], in `Definition/Untyped/Neutral.agda`. -/
  | const {c : ConstantDeclaration} {qs : List Quality} {ls : List (Level k)} {ps : List Grade}
      (h : .constantDeclaration c ∈ sig) : Neutral sig (.const c.name qs ls ps)
  /-- `rec_{r; ς; χ} T t return C̄ : κ with ū`: a recursor on a neutral term.

  ADE: [`natrecₙ`][ADE], in `Definition/Untyped/Neutral.agda`.

  ADE: [`prodrecₙ`][ADE], in `Definition/Untyped/Neutral.agda`.

  ADE: [`unitrecₙ`][ADE], in `Definition/Untyped/Neutral.agda`.

  ADE: [`emptyrecₙ`][ADE], in `Definition/Untyped/Neutral.agda`. -/
  | recursor {Δ : Scope} {r ς χ : Grade} {κ : Universe k} {D : Name} {qs : List Quality}
      {ls : List (Level k)}
      {ps : List Grade} {as : InstanceArgs k Γ Δ} {t : Term k Γ} {Cs : Motives k Γ}
      {us : Branches k Γ} (h : Neutral sig t) :
      Neutral sig (.recursor r ς χ D qs ls ps as t κ Cs us)
  /-- `t.(T.d)(t̄)`: an observation of a neutral term.

  ADE: [`fstₙ`][ADE], in `Definition/Untyped/Neutral.agda`.

  ADE: [`sndₙ`][ADE], in `Definition/Untyped/Neutral.agda`.

  ADE: [`∘ₙ`][ADE], in `Definition/Untyped/Neutral.agda`. -/
  | obs {Δ : Scope} {D : Name} {qs : List Quality} {ls : List (Level k)} {ps : List Grade}
      {as : InstanceArgs k Γ Δ} {t : Term k Γ} {d : Name} {bs : Terms k Γ} (h : Neutral sig t) :
      Neutral sig (.obs D qs ls ps as t d bs)
  /-- A cast whose first type is neutral. -/
  | castLeft {κ₀ κ : Universe k} {T₁ T₂ e u : Term k Γ} (hκ₀ : Universe.LevelEquiv κ₀ κ)
      (hκ : κ.quality = .type) (h : Neutral sig T₁) :
      Neutral sig (.transp (.sort κ₀) T₁ T₂ (.var .zero .nil) κ e u)
  /-- A cast whose first type is canonical and whose second type is neutral. -/
  | castRight {κ₀ κ : Universe k} {T₁ T₂ e u : Term k Γ} (hκ₀ : Universe.LevelEquiv κ₀ κ)
      (hκ : κ.quality = .type) (h₁ : Canonical sig T₁) (h : Neutral sig T₂) :
      Neutral sig (.transp (.sort κ₀) T₁ T₂ (.var .zero .nil) κ e u)
  /-- A cast of a neutral term between two instances of a data type with the same head. -/
  | castTerm {κ₀ κ : Universe k} {decl : TypeDeclaration} {D : Name}
      {T : DataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls₁ ls₂ : List (Level k)} {ps : List Grade} {as₁ as₂ : InstanceArgs k Γ decl.scope}
      {T₁ T₂ e u : Term k Γ} (hκ₀ : Universe.LevelEquiv κ₀ κ) (hκ : κ.quality = .type)
      (hT : sig.HasDataType D decl T) (h₁ : T₁ = .inst D qs ls₁ ps as₁)
      (h₂ : T₂ = .inst D qs ls₂ ps as₂) (hh : Term.SameHead sig κ T₁ T₂) (h : Neutral sig u) :
      Neutral sig (.transp (.sort κ₀) T₁ T₂ (.var .zero .nil) κ e u)
  /-- A cast between two canonical types whose heads differ, along a proof of an equality that is
  false. -/
  | castHeads {κ₀ κ : Universe k} {T₁ T₂ e u : Term k Γ} (hκ₀ : Universe.LevelEquiv κ₀ κ)
      (hκ : κ.quality = .type) (h₁ : Canonical sig T₁) (h₂ : Canonical sig T₂)
      (hh : ¬ Term.SameHead sig κ T₁ T₂) :
      Neutral sig (.transp (.sort κ₀) T₁ T₂ (.var .zero .nil) κ e u)

/-- `t` is a head normal form of the core.
RFC: `\mathsf{whnf}_t`

ADE: [`Whnf`][ADE], in `Definition/Untyped/Whnf.agda`. -/
inductive Whnf (sig : Signature) {k : Nat} {Γ : Scope} : Term k Γ → Prop where
  /-- A canonical form. -/
  | canonical {t : Term k Γ} (h : Canonical sig t) : Whnf sig t
  /-- A neutral term.

  ADE: [`ne`][ADE], in `Definition/Untyped/Whnf.agda`. -/
  | ne {t : Term k Γ} (h : Neutral sig t) : Whnf sig t

section

variable {sig : Signature} {k : Nat} {Γ : Scope}

theorem Whnf.sort (κ : Universe k) : Whnf (Γ := Γ) sig (.sort κ) :=
  .canonical (.sort κ)

theorem Whnf.inst {Δ : Scope} (D : Name) (qs : List Quality) (ls : List (Level k))
    (ps : List Grade) (as : InstanceArgs k Γ Δ) : Whnf sig (.inst D qs ls ps as) :=
  .canonical (.inst D qs ls ps as)

theorem Whnf.ctor {Δ : Scope} (D : Name) (qs : List Quality) (ls : List (Level k))
    (ps : List Grade) (as : InstanceArgs k Γ Δ) (c : Name) (ts : Terms k Γ) :
    Whnf sig (.ctor D qs ls ps as c ts) :=
  .canonical (.ctor D qs ls ps as c ts)

theorem Whnf.corec {Δ : Scope} (r : Grade) (D : Name) (qs : List Quality) (ls : List (Level k))
    (ps : List Grade) (as : InstanceArgs k Γ Δ) (ss : Terms k Γ) (Ss : States k Γ)
    (gs : DestructorBranches k Γ) : Whnf sig (.corec r D qs ls ps as ss Ss gs) :=
  .canonical (.corec r D qs ls ps as ss Ss gs)

theorem Whnf.equality (s : Quality) (l : Level k) (A t u : Term k Γ) :
    Whnf sig (.equality s l A t u) :=
  .canonical (.equality s l A t u)

end

/-! ## Steps -/

/-- `Σ ⊢ t ⟶ u`: `t` reduces to `u` in one step of weak head reduction.

ADE: [`_⊢_⇒_∷_`][ADE], in `Definition/Typed.agda`.

ADE: [`_⊢_⇒_`][ADE], in `Graded/Erasure/Target.agda`. -/
inductive Red (sig : Signature) {k : Nat} {Γ : Scope} : Term k Γ → Term k Γ → Prop where
  /-- A constant definition whose entry records a universe as the sort of its type, at the instance
  of its variables, unfolds to its body at this instance.
  RFC: `\delta_{\longrightarrow}`

  ADE: [`δ-red`][ADE], in `Definition/Typed.agda`. -/
  | delta {d : ConstantDefinition} {qs : List Quality} {ls : List (Level k)} {ps : List Grade}
      (h : .constantDefinition d ∈ sig) (hqp : Instance.AsMany d.sorts d.grades qs ps)
      (hl : ls.length = d.levels) (hκ : (d.sort hqp.inst).quality = .type) :
      Red sig (.const d.name qs ls ps)
        (Signature.instanceType d.body hqp.inst (ls.getFin hl))
  /-- A recursor on a constructor applied to the terms of its fields, whose motives are in a
  universe, steps to the branch of the constructor, at the arguments that vary of the recursor,
  the terms of the fields and their recursive results.
  RFC: `\iota_{\longrightarrow}`

  ADE: [`natrec-zero`][ADE], in `Definition/Typed.agda`.

  ADE: [`natrec-suc`][ADE], in `Definition/Typed.agda`.

  ADE: [`prodrec-β`][ADE], in `Definition/Typed.agda`.

  ADE: [`unitrec-β`][ADE], in `Definition/Typed.agda`. -/
  | iota {decl : TypeDeclaration} {i j : Nat}
      {T : DataType decl.sorts decl.grades decl.levels decl.scope}
      {con : Constructor decl.sorts decl.grades decl.levels decl.scope} {Δ : Scope}
      {r ς χ : Grade} {κ : Universe k}
      {D D' : Name} {qs qs' : List Quality} {ls ls' : List (Level k)} {ps ps' : List Grade}
      {as : InstanceArgs k Γ Δ} {as' : InstanceArgs k Γ decl.scope} {c : Name}
      {Cs : Motives k Γ} {us : Branches k Γ} {n m a : Nat}
      {u : Term k (((Γ.extend n).extend m).extend a)}
      {v : Term k Γ} (h : .typeDeclaration decl ∈ sig) (hi : decl.cases[i]? = some (j, T, con))
      (hD : T.name = D) (hc : con.name = c) (hI : decl.AsMany qs' ls' ps')
      {ts : Args k Γ (con.params hI.inst)} {psr : List Parameter}
      {rs : Args k Γ psr} (hu : us.get i = some ⟨n, m, a, u⟩)
      (hrs : Constructor.ResultTerms sig ⟨κ.quality, r, ς⟩ con hI.inst
        decl.names hI.levelSubst as'
        (Lifting.ofMotives decl.names qs' ls' ps' (hI.varyingTelescope as') as' κ.level χ Cs)
        (Term.recursorAt r ς χ qs' ls' ps' as' κ Cs us) ts rs)
      (hv : u.instantiateTerms₃ (as'.varyingTerms n .nil) ts.terms rs.terms = some v)
      (hκ : κ.quality = .type) :
      Red sig (.recursor r ς χ D' qs' ls' ps' as' (.ctor D qs ls ps as c ts.terms) κ Cs us) v
  /-- A recursor whose motives are in a universe reduces the term it eliminates.
  RFC: `\mathsf{rec}_{\longrightarrow}`

  ADE: [`natrec-subst`][ADE], in `Definition/Typed.agda`.

  ADE: [`prodrec-subst`][ADE], in `Definition/Typed.agda`.

  ADE: [`unitrec-subst`][ADE], in `Definition/Typed.agda`.

  ADE: [`emptyrec-subst`][ADE], in `Definition/Typed.agda`. -/
  | recursor {Δ : Scope} {r ς χ : Grade} {κ : Universe k} {D : Name} {qs : List Quality}
      {ls : List (Level k)}
      {ps : List Grade} {as : InstanceArgs k Γ Δ} {t t' : Term k Γ} {Cs : Motives k Γ}
      {us : Branches k Γ} (h : Red sig t t') (hκ : κ.quality = .type) :
      Red sig (.recursor r ς χ D qs ls ps as t κ Cs us) (.recursor r ς χ D qs ls ps as t' κ Cs us)
  /-- An observation of a corecursor, by a destructor whose result the block records in a universe
  at the instance of the corecursor, steps to the branch of the destructor, at the arguments that
  vary of the corecursor, the state and the arguments, resumed at the positions of the result of
  the destructor, `Term.Resumed`, so that a new state that the branch gives becomes the corecursor
  from it, at the instance `T'` of the result of the destructor.
  RFC: `\beta_{\longrightarrow}`

  ADE: [`β-red`][ADE], in `Definition/Typed.agda`.

  ADE: [`Σ-β₁`][ADE], in `Definition/Typed.agda`.

  ADE: [`Σ-β₂`][ADE], in `Definition/Typed.agda`. -/
  | beta {decl : TypeDeclaration} {i j : Nat}
      {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {Δ' : Scope} {r : Grade}
      {D D' : Name} {qs qs' : List Quality} {ls ls' : List (Level k)} {ps ps' : List Grade}
      {as : InstanceArgs k Γ decl.scope} {as' : InstanceArgs k Γ Δ'} {ss : Terms k Γ}
      {Ss : States k Γ} {gs : DestructorBranches k Γ} {d : Name} {bs : Terms k Γ} {n m a : Nat}
      {g : Term k (((Γ.extend n).extend m).extend a)} {v w T' : Term k Γ}
      {κ_B : Universe decl.levels} {p q ς : Grade} {ps₀ : List Parameter} {Ξ : Scope}
      {Θ : Telescope decl.levels Ξ ps₀} {B : Term decl.levels (Ξ.extend ps₀.length)}
      {ψ : ResultOwnership Grade ps₀.length}
      (h : .typeDeclaration decl ∈ sig) (hi : decl.codataCases[i]? = some (j, T, d))
      (hD : T.name = D) (hI : decl.AsMany qs ls ps)
      (hg : gs.get i = some ⟨n, m, a, g⟩)
      (hv : g.instantiateTerms₃ (as.varyingTerms n .nil) ss bs = some v)
      (hd : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ)
      (hT : ((B.substLevels hI.levelSubst).subst
        (Subst.liftN _ (hd.obsSubstOf D qs ls ps as
          (.corec r D qs ls ps as ss Ss gs)))).instantiateTerms
          bs = some T')
      (hB : (T.body hI.inst).resultSort d = some κ_B) (hκ : κ_B.quality = .type)
      (hw : Term.Resumed sig decl.names r qs ls ps hI.sort
        (((T.body hI.inst).resultConstant d).getD .unrestrictedUnrestricted) Ss gs
        (((T.body hI.inst).resultNest decl.names d).map .corec) T' v w) :
      Red sig (.obs D' qs' ls' ps' as' (.corec r D qs ls ps as ss Ss gs) d bs) w
  /-- An observation, by a destructor whose result the block of the observed type records in a
  universe at the instance that the observation carries, reduces the term it observes.
  RFC: `d_{\longrightarrow}`

  ADE: [`app-subst`][ADE], in `Definition/Typed.agda`.

  ADE: [`fst-subst`][ADE], in `Definition/Typed.agda`.

  ADE: [`snd-subst`][ADE], in `Definition/Typed.agda`. -/
  | obs {Δ : Scope} {D : Name} {qs : List Quality} {ls : List (Level k)} {ps : List Grade}
      {as : InstanceArgs k Γ Δ} {t t' : Term k Γ} {d : Name} {bs : Terms k Γ}
      {decl : TypeDeclaration} {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
      {κ_B : Universe decl.levels} (h : Red sig t t') (hT : sig.HasCodataType D decl T)
      (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
      (hB : (T.body hqp.inst).resultSort d = some κ_B) (hκ : κ_B.quality = .type) :
      Red sig (.obs D qs ls ps as t d bs) (.obs D qs ls ps as t' d bs)
  /-- A transport whose motive is in a universe and that is not a cast steps to the cast of its term
  between the two instances of its motive, along the proof of their equality that the transport of
  the reflexivity gives.
  RFC: `\mathsf{transp}_{U\longrightarrow}` -/
  | transpU {A t₁ t₂ : Term k Γ} {C : Term k (Γ.extend 1)} {κ : Universe k} {t u : Term k Γ}
      (hκ : κ.quality = .type) (hC : ¬ Term.IsCast A C κ) :
      Red sig (.transp A t₁ t₂ C κ t u)
        (.cast κ (C.subst₀ (Subst₀.single t₁)) (C.subst₀ (Subst₀.single t₂))
          (.motiveProof A t₁ t₂ C κ t) u)
  /-- A cast reduces its first type.
  RFC: `\mathsf{transp}_{T_1\longrightarrow}` -/
  | castLeft {κ₀ κ : Universe k} {T₁ T₁' T₂ e u : Term k Γ} (hκ₀ : Universe.LevelEquiv κ₀ κ)
      (hκ : κ.quality = .type) (h : Red sig T₁ T₁') :
      Red sig (.transp (.sort κ₀) T₁ T₂ (.var .zero .nil) κ e u)
        (.transp (.sort κ₀) T₁' T₂ (.var .zero .nil) κ e u)
  /-- A cast whose first type is canonical reduces its second type.
  RFC: `\mathsf{transp}_{T_2\longrightarrow}` -/
  | castRight {κ₀ κ : Universe k} {T₁ T₂ T₂' e u : Term k Γ} (hκ₀ : Universe.LevelEquiv κ₀ κ)
      (hκ : κ.quality = .type) (h₁ : Canonical sig T₁) (h : Red sig T₂ T₂') :
      Red sig (.transp (.sort κ₀) T₁ T₂ (.var .zero .nil) κ e u)
        (.transp (.sort κ₀) T₁ T₂' (.var .zero .nil) κ e u)
  /-- A cast between two instances of a data type with the same head reduces its term.
  RFC: `\mathsf{transp}_{u\longrightarrow}` -/
  | castTerm {κ₀ κ : Universe k} {decl : TypeDeclaration} {D : Name}
      {T : DataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls₁ ls₂ : List (Level k)} {ps : List Grade} {as₁ as₂ : InstanceArgs k Γ decl.scope}
      {T₁ T₂ e u u' : Term k Γ} (hκ₀ : Universe.LevelEquiv κ₀ κ) (hκ : κ.quality = .type)
      (hT : sig.HasDataType D decl T) (h₁ : T₁ = .inst D qs ls₁ ps as₁)
      (h₂ : T₂ = .inst D qs ls₂ ps as₂) (hh : Term.SameHead sig κ T₁ T₂) (h : Red sig u u') :
      Red sig (.transp (.sort κ₀) T₁ T₂ (.var .zero .nil) κ e u)
        (.transp (.sort κ₀) T₁ T₂ (.var .zero .nil) κ e u')
  /-- A cast between two sorts of the same quality at equal levels steps to its term.
  RFC: `\mathsf{transp}_{\kappa\longrightarrow}` -/
  | castSort {κ₀ κ : Universe k} {s : Quality} {l₁ l₂ : Level k} {e u : Term k Γ}
      (hκ₀ : Universe.LevelEquiv κ₀ κ) (hκ : κ.quality = .type) (hl : l₁ ≈ l₂) :
      Red sig (.transp (.sort κ₀) (.sort ⟨s, l₁⟩) (.sort ⟨s, l₂⟩) (.var .zero .nil) κ e u) u
  /-- A cast of a constructor between two instances of its data type with the same head steps to the
  constructor at the second instance, applied to the casts of its fields.
  The step asks nothing of the instance that the constructor carries, since the equality of the
  terms of a data type relates the constructors at any instance.
  RFC: `\mathsf{transp}_{c\longrightarrow}` -/
  | castCtor {κ₀ κ : Universe k} {decl : TypeDeclaration} {D D' c : Name}
      {T : DataType decl.sorts decl.grades decl.levels decl.scope}
      {con : Constructor decl.sorts decl.grades decl.levels decl.scope}
      {qs qs' : List Quality} {ls₁ ls₂ ls' : List (Level k)} {ps ps' : List Grade}
      {as₁ as₂ : InstanceArgs k Γ decl.scope} {Δ' : Scope} {as' : InstanceArgs k Γ Δ'}
      {T₁ T₂ e : Term k Γ} (hκ₀ : Universe.LevelEquiv κ₀ κ) (hκ : κ.quality = .type)
      (hT : sig.HasDataType D decl T) (hc : con ∈ T.constructors) (hn : con.name = c)
      (hI₁ : decl.AsMany qs ls₁ ps) (hI₂ : decl.AsMany qs ls₂ ps)
      (h₁ : T₁ = .inst D qs ls₁ ps as₁) (h₂ : T₂ = .inst D qs ls₂ ps as₂)
      (hh : Term.SameHead sig κ T₁ T₂) (ts : Args k Γ (con.params hI₁.inst)) :
      Red sig (.transp (.sort κ₀) T₁ T₂ (.var .zero .nil) κ e
          (.ctor D' qs' ls' ps' as' c ts.terms))
        (.ctor D qs ls₂ ps as₂ c (ts.castFields c T₁ T₂ e
          (con.fieldsAt hI₁.inst hI₁.levelSubst as₁) (con.fieldsAt hI₁.inst hI₂.levelSubst as₂)
          (con.sortsAt hI₁.inst hI₁.levelSubst)).terms)
  /-- An observation of a cast between two instances of a codata type with the same head, by a
  destructor whose result the block records in a universe at the first instance, steps to the cast
  of the observation of its term at the arguments cast back.
  The step asks nothing of the instance that the observation carries, as for the constructors.
  RFC: `\mathsf{transp}_{d\longrightarrow}` -/
  | castObs {κ₀ κ : Universe k} {decl : TypeDeclaration} {D D' d : Name}
      {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
      {qs qs' : List Quality} {ls₁ ls₂ ls' : List (Level k)} {ps ps' : List Grade}
      {as₁ as₂ : InstanceArgs k Γ decl.scope} {Δ' : Scope} {as' : InstanceArgs k Γ Δ'}
      {T₁ T₂ e u : Term k Γ} {p q ς : Grade} {ps₀ : List Parameter} {Ξ : Scope}
      {Θ : Telescope decl.levels Ξ ps₀} {B : Term decl.levels (Ξ.extend ps₀.length)}
      {ψ : ResultOwnership Grade ps₀.length} {κ_B : Universe decl.levels}
      (hκ₀ : Universe.LevelEquiv κ₀ κ) (hκ : κ.quality = .type)
      (hT : sig.HasCodataType D decl T)
      (hI₁ : decl.AsMany qs ls₁ ps) (hI₂ : decl.AsMany qs ls₂ ps)
      (h₁ : T₁ = .inst D qs ls₁ ps as₁) (h₂ : T₂ = .inst D qs ls₂ ps as₂)
      (hh : Term.SameHead sig κ T₁ T₂) (hd : (T.body hI₁.inst).Pos d p q ς Ξ Θ B ψ)
      (hB : (T.body hI₁.inst).resultSort d = some κ_B) (hκB : κ_B.quality = .type)
      (ts ts' : Args k Γ ps₀) (u' : Term k Γ)
      (hu' : u' = .transp (.sort κ₀) T₁ T₂ (.var .zero .nil) κ e u)
      (hts' : ts' = ts.castArguments d T₁ T₂ e u
        ((Θ.substLevels hI₂.levelSubst).subst (hd.obsSubstOf D qs ls₂ ps as₂ u'))
        ((Θ.substLevels hI₁.levelSubst).subst (hd.obsSubstOf D qs ls₁ ps as₁ u))
        (hd.argumentSorts.map (Universe.substLevels hI₁.levelSubst))) :
      Red sig (.obs D' qs' ls' ps' as' u' d ts.terms)
        (.cast (κ_B.substLevels hI₁.levelSubst)
          (((B.substLevels hI₁.levelSubst).subst
            (Subst.liftN _ (hd.obsSubstOf D qs ls₁ ps as₁ u))).instantiate ts')
          (((B.substLevels hI₂.levelSubst).subst
            (Subst.liftN _ (hd.obsSubstOf D qs ls₂ ps as₂ u'))).instantiate ts)
          (.proj (.result d) T₁ T₂ e (.cons u ts.terms))
          (.obs D qs ls₁ ps as₁ u d ts'.terms))

/-- `Σ ⊢ t ⟶* u`: `t` reduces to `u` in some steps.

ADE: [`_⊢_⇒*_∷_`][ADE], in `Definition/Typed.agda`. -/
inductive RedStar (sig : Signature) {k : Nat} {Γ : Scope} : Term k Γ → Term k Γ → Prop where
  /-- No step.
  RFC: `{\longrightarrow^{*}}.\mathsf{refl}` -/
  | refl (t : Term k Γ) : RedStar sig t t
  /-- A step, then the others.
  RFC: `{\longrightarrow^{*}}.\mathsf{step}` -/
  | step {t u₁ u₂ : Term k Γ} (h : Red sig t u₁) (hs : RedStar sig u₁ u₂) : RedStar sig t u₂

/-- `Σ ⊢ t ⇓ v`: the closed term `t` computes to the head normal form `v`, stuck on no variable.
RFC: `\Downarrow`

ADE: [`_⊢_↘_∷_`][ADE], in `Definition/Typed.agda`. -/
def Computes (sig : Signature) (t v : Term 0 []) : Prop :=
  RedStar sig t v ∧ Whnf sig v

theorem Whnf.computes {sig : Signature} {v : Term 0 []} (h : Whnf sig v) : Computes sig v v :=
  ⟨.refl _, h⟩

/-! ## Determinism

The reduction is deterministic and stops at the head normal forms, so that a term reduces to one
head normal form at most. -/

/-- The cast to which an observation of the cast `u'` of the term `u` steps. -/
def Term.castObservation {k : Nat} {Γ : Scope} {decl : TypeDeclaration} {d : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    {qs : List Quality} {ls₁ ls₂ : List (Level k)} {ps : List Grade}
    {p q ς : Grade} {ps₀ : List Parameter} {Ξ : Scope}
    {Θ : Telescope decl.levels Ξ ps₀} {B : Term decl.levels (Ξ.extend ps₀.length)}
    {ψ : ResultOwnership Grade ps₀.length}
    (hI₁ : decl.AsMany qs ls₁ ps) (hI₂ : decl.AsMany qs ls₂ ps) (D : Name)
    (as₁ as₂ : InstanceArgs k Γ decl.scope) (T₁ T₂ e u u' : Term k Γ)
    (κ_B : Universe decl.levels)
    (hd : (T.body hI₁.inst).Pos d p q ς Ξ Θ B ψ) (ts : Args k Γ ps₀) : Term k Γ :=
  let ts' := ts.castArguments d T₁ T₂ e u
    ((Θ.substLevels hI₂.levelSubst).subst (hd.obsSubstOf D qs ls₂ ps as₂ u'))
    ((Θ.substLevels hI₁.levelSubst).subst (hd.obsSubstOf D qs ls₁ ps as₁ u))
    (hd.argumentSorts.map (Universe.substLevels hI₁.levelSubst))
  .cast (κ_B.substLevels hI₁.levelSubst)
    (((B.substLevels hI₁.levelSubst).subst
      (Subst.liftN _ (hd.obsSubstOf D qs ls₁ ps as₁ u))).instantiate ts')
    (((B.substLevels hI₂.levelSubst).subst
      (Subst.liftN _ (hd.obsSubstOf D qs ls₂ ps as₂ u'))).instantiate ts)
    (.proj (.result d) T₁ T₂ e (.cons u ts.terms))
    (.obs D qs ls₁ ps as₁ u d ts'.terms)

/-- The cast to which an observation of a cast steps does not depend on the position at which the
destructors, of distinct names, have the destructor. -/
theorem Term.castObservation_unique {k : Nat} {Γ : Scope} {decl : TypeDeclaration} {d : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    {qs : List Quality} {ls₁ ls₂ : List (Level k)} {ps : List Grade}
    {p q ς p' q' ς' : Grade} {ps₀ ps₀' : List Parameter} {Ξ Ξ' : Scope}
    {Θ : Telescope decl.levels Ξ ps₀} {B : Term decl.levels (Ξ.extend ps₀.length)}
    {ψ : ResultOwnership Grade ps₀.length} {Θ' : Telescope decl.levels Ξ' ps₀'}
    {B' : Term decl.levels (Ξ'.extend ps₀'.length)} {ψ' : ResultOwnership Grade ps₀'.length}
    (hn : T.destructors.Nodup) (hI₁ : decl.AsMany qs ls₁ ps) (hI₂ : decl.AsMany qs ls₂ ps)
    (D : Name) (as₁ as₂ : InstanceArgs k Γ decl.scope) (T₁ T₂ e u u' : Term k Γ)
    (κ_B : Universe decl.levels) (hd : (T.body hI₁.inst).Pos d p q ς Ξ Θ B ψ)
    (hd' : (T.body hI₁.inst).Pos d p' q' ς' Ξ' Θ' B' ψ') {ts : Args k Γ ps₀} {ts' : Args k Γ ps₀'}
    (hts : ts.terms = ts'.terms) :
    Term.castObservation hI₁ hI₂ D as₁ as₂ T₁ T₂ e u u' κ_B hd ts =
      Term.castObservation hI₁ hI₂ D as₁ as₂ T₁ T₂ e u u' κ_B hd' ts' :=
  Destructors.Pos.forall_of hn
    (motive := fun {_ _ _ ps₁ _ _ _ _} hd₀ => ∀ us : Args k Γ ps₁, us.terms = ts.terms →
      Term.castObservation hI₁ hI₂ D as₁ as₂ T₁ T₂ e u u' κ_B hd ts =
        Term.castObservation hI₁ hI₂ D as₁ as₂ T₁ T₂ e u u' κ_B hd₀ us)
    hd (fun us h => by rw [Args.terms_inj h]) hd' ts' hts.symm

theorem Term.IsCast.of {k : Nat} {Γ : Scope} {κ₀ κ : Universe k} (h : Universe.LevelEquiv κ₀ κ) :
    Term.IsCast (Γ := Γ) (.sort κ₀) (.var .zero .nil) κ := ⟨κ₀, rfl, h, rfl⟩

instance {k : Nat} (κ₀ κ : Universe k) : Decidable (Universe.LevelEquiv κ₀ κ) :=
  inferInstanceAs (Decidable (_ ∧ _))

instance {k : Nat} {Γ : Scope} (A : Term k Γ) (C : Term k (.var :: Γ)) (κ : Universe k) :
    Decidable (Term.IsCast A C κ) :=
  match A with
  | .sort κ₀ =>
    if h : Universe.LevelEquiv κ₀ κ ∧ C = .var .zero .nil then .isTrue ⟨κ₀, rfl, h⟩
    else .isFalse fun ⟨_, e, h'⟩ => by cases e; exact h h'
  | .var .. | .const .. | .inst .. | .ctor .. | .recursor .. | .obs .. | .corec ..
  | .equality .. | .refl .. | .transp .. | .propExt .. | .proj .. | .coind .. =>
    .isFalse fun ⟨_, e, _⟩ => nomatch e

/-- A term is not an instance of both a data type and a codata type. -/
theorem Signature.Distinct.not_data_codata {sig : Signature} {k : Nat} {Γ : Scope}
    (hsig : sig.Distinct) {D D' : Name} {decl decl' : TypeDeclaration}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope}
    {T' : CodataType decl'.sorts decl'.grades decl'.levels decl'.scope}
    (h : sig.HasDataType D decl T) (h' : sig.HasCodataType D' decl' T') {Δ Δ' : Scope}
    {A : Term k Γ} {qs qs' ls ls' ps ps'} {as : InstanceArgs k Γ Δ} {as' : InstanceArgs k Γ Δ'}
    (e : A = .inst D qs ls ps as) (e' : A = .inst D' qs' ls' ps' as') : False := by
  subst e; cases e'; exact hsig.not_hasDataType_hasCodataType h h'

/-- Two instances of a data type with the same head at a sort have this sort, and their declaration
records the same sorts for the fields of its constructors. -/
theorem Term.SameHead.data_inv {sig : Signature} {k : Nat} {Γ : Scope}
    (hsig : sig.Distinct) {κ : Universe k} {decl : TypeDeclaration}
    {D : Name} {T : DataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
    {ls₁ ls₂ : List (Level k)} {ps : List Grade} {as₁ as₂ : InstanceArgs k Γ decl.scope}
    (hT : sig.HasDataType D decl T) (hI₁ : decl.AsMany qs ls₁ ps) (hI₂ : decl.AsMany qs ls₂ ps)
    (h : Term.SameHead sig κ (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂)) :
    Universe.LevelEquiv hI₁.sort κ ∧ Universe.LevelEquiv hI₂.sort κ ∧
      ∀ c ∈ T.constructors, Universe.ListEquiv (c.sortsAt hI₁.inst hI₁.levelSubst)
        (c.sortsAt hI₂.inst hI₂.levelSubst) := by
  generalize h₁ : Term.inst D qs ls₁ ps as₁ = T₁, h₂ : Term.inst D qs ls₂ ps as₂ = T₂ at h
  cases h with
  | sort => cases h₁
  | codata hT' => exact (hsig.not_data_codata hT hT' rfl h₁).elim
  | data hT' _ _ hs₁ hs₂ hκ =>
    simp only [Term.inst.injEq] at h₁ h₂
    obtain ⟨-, rfl, rfl, rfl, rfl, -⟩ := h₁
    obtain ⟨-, -, -, rfl, -, -⟩ := h₂
    cases (hsig.hasDataType_unique hT hT').1
    cases eq_of_heq (hsig.hasDataType_unique hT hT').2
    exact ⟨hs₁, hs₂, hκ⟩

/-- Two instances of a codata type with the same head at a sort have this sort, and their
declaration records the same sorts for the arguments and the results of its destructors. -/
theorem Term.SameHead.codata_inv {sig : Signature} {k : Nat} {Γ : Scope}
    (hsig : sig.Distinct) {κ : Universe k} {decl : TypeDeclaration}
    {D : Name} {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
    {ls₁ ls₂ : List (Level k)} {ps : List Grade} {as₁ as₂ : InstanceArgs k Γ decl.scope}
    (hT : sig.HasCodataType D decl T) (hI₁ : decl.AsMany qs ls₁ ps) (hI₂ : decl.AsMany qs ls₂ ps)
    (h : Term.SameHead sig κ (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂)) :
    Universe.LevelEquiv hI₁.sort κ ∧ Universe.LevelEquiv hI₂.sort κ ∧
      Universe.ListEquiv ((T.body hI₁.inst).substLevels hI₁.levelSubst).sorts
        ((T.body hI₂.inst).substLevels hI₂.levelSubst).sorts := by
  generalize h₁ : Term.inst D qs ls₁ ps as₁ = T₁, h₂ : Term.inst D qs ls₂ ps as₂ = T₂ at h
  cases h with
  | sort => cases h₁
  | data hT' => exact (hsig.not_data_codata hT' hT h₁ rfl).elim
  | codata hT' _ _ hs₁ hs₂ hκ =>
    simp only [Term.inst.injEq] at h₁ h₂
    obtain ⟨-, rfl, rfl, rfl, rfl, -⟩ := h₁
    obtain ⟨-, -, -, rfl, -, -⟩ := h₂
    cases (hsig.hasCodataType_unique hT hT').1
    cases eq_of_heq (hsig.hasCodataType_unique hT hT').2
    exact ⟨hs₁, hs₂, hκ⟩

/-- A canonical form is not neutral. -/
theorem Canonical.not_neutral {sig : Signature} {k : Nat} {Γ : Scope} {t : Term k Γ}
    (hsig : sig.Distinct) (hc : Canonical sig t) (hn : Neutral sig t) : False := by
  cases hc with
  | cast hκ₀ hκ hT h₁ h₂ hh =>
    cases hn with
    | castLeft _ _ h => subst h₁; cases h
    | castRight _ _ _ h => subst h₂; cases h
    | castTerm _ _ hD e => exact hsig.not_data_codata hD hT e h₁
    | castHeads _ _ _ _ h => exact h hh
  | _ => cases hn

/-- A canonical form does not reduce. -/
theorem Canonical.not_red {sig : Signature} {k : Nat} {Γ : Scope} {t u : Term k Γ}
    (hsig : sig.Distinct) (hc : Canonical sig t) (h : Red sig t u) : False := by
  cases hc with
  | cast hκ₀ hκ hT h₁ h₂ hh =>
    cases h with
    | transpU _ hC => exact hC (.of hκ₀)
    | castLeft _ _ h => subst h₁; cases h
    | castRight _ _ _ h => subst h₂; cases h
    | castTerm _ _ hD e => exact hsig.not_data_codata hD hT e h₁
    | castCtor _ _ hD _ _ _ _ e => exact hsig.not_data_codata hD hT e h₁
    | castSort => cases h₁
  | _ => cases h

theorem Neutral.not_red {sig : Signature} {k : Nat} {Γ : Scope} {t u : Term k Γ}
    (hsig : sig.Distinct) (hn : Neutral sig t) (h : Red sig t u) : False := by
  induction h with
  | @delta d _ _ _ hd =>
    generalize hx : d.name = x at hn
    cases hn with
    | const hc =>
      have he := hsig.entry_unique hc hd (n := d.name) (by simp [Entry.names, hx])
        (by simp [Entry.names])
      exact nomatch he
  | iota => cases hn with | recursor hn => exact nomatch hn
  | recursor _ _ ih => cases hn with | recursor hn => exact ih hn
  | beta => cases hn with | obs hn => exact nomatch hn
  | obs _ _ _ _ _ ih => cases hn with | obs hn => exact ih hn
  | transpU _ hC => cases hn <;> exact hC (.of ‹_›)
  | castLeft _ _ h ih =>
    cases hn with
    | castLeft _ _ hn => exact ih hn
    | castRight _ _ hc _ => exact hc.not_red hsig h
    | castTerm _ _ _ h₁ => subst h₁; cases h
    | castHeads _ _ hc => exact hc.not_red hsig h
  | castRight _ _ hc h ih =>
    cases hn with
    | castLeft _ _ hn => exact hc.not_neutral hsig hn
    | castRight _ _ _ hn => exact ih hn
    | castTerm _ _ _ _ h₂ => subst h₂; cases h
    | castHeads _ _ _ hc => exact hc.not_red hsig h
  | castTerm _ _ _ h₁ h₂ hh h ih =>
    cases hn with
    | castLeft _ _ hn => subst h₁; cases hn
    | castRight _ _ _ hn => subst h₂; cases hn
    | castTerm _ _ _ _ _ _ hn => exact ih hn
    | castHeads _ _ _ _ hn => exact hn hh
  | castSort _ _ hl =>
    cases hn with
    | castTerm _ _ _ h₁ => cases h₁
    | castLeft _ _ hn => cases hn
    | castRight _ _ _ hn => cases hn
    | castHeads _ _ _ _ hn => exact hn (.sort hl)
  | castCtor _ _ _ _ _ _ _ h₁ h₂ hh =>
    cases hn with
    | castLeft _ _ hn => subst h₁; cases hn
    | castRight _ _ _ hn => subst h₂; cases hn
    | castTerm _ _ _ _ _ _ hn => cases hn
    | castHeads _ _ _ _ hn => exact hn hh
  | castObs hκ₀ hκ hT _ _ h₁' h₂' hh _ _ _ _ _ _ hu' =>
    cases hn with
    | obs hn => subst hu'; exact (Canonical.cast hκ₀ hκ hT h₁' h₂' hh).not_neutral hsig hn

/-- A head normal form does not reduce.
RFC: `\mathsf{normal}_{\longrightarrow}`

ADE: [`whnfRedTerm`][ADE], in `Definition/Typed/Properties/Reduction.agda`. -/
theorem Whnf.not_red {sig : Signature} {k : Nat} {Γ : Scope} {t u : Term k Γ}
    (hsig : sig.Distinct) : Whnf sig t → Red sig t u → False
  | .canonical hc, h => hc.not_red hsig h
  | .ne hn, h => hn.not_red hsig h

/-- The reduction is deterministic.
RFC: `\mathsf{det}_{\longrightarrow}`

ADE: [`whrDetTerm`][ADE], in `Definition/Typed/Properties/Reduction.agda`. -/
theorem Red.det {sig : Signature} {k : Nat} {Γ : Scope} {t u₁ u₂ : Term k Γ}
    (hsig : sig.Distinct) (h₁ : Red sig t u₁) (h₂ : Red sig t u₂) : u₁ = u₂ := by
  induction h₁ generalizing u₂ with
  | @delta d₁ _ _ _ hd₁ =>
    generalize hx : d₁.name = x at h₂
    cases h₂ with
    | @delta d₂ _ _ _ hd₂ =>
      have he := hsig.entry_unique hd₁ hd₂ (n := d₁.name) (by simp [Entry.names])
        (by simp [Entry.names, hx])
      cases he
      rfl
  | iota h₁ hi₁ hD₁ hc₁ _ hu₁ hrs₁ hv₁ _ =>
    generalize hx : Term.recursor _ _ _ _ _ _ _ _ _ _ _ _ = x at h₂
    cases h₂ with
    | iota h₂ hi₂ hD₂ hc₂ _ hu₂ hrs₂ hv₂ _ =>
      simp only [Term.recursor.injEq, Term.ctor.injEq] at hx
      obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl, rfl, has, ⟨rfl, rfl, rfl, rfl, rfl, -, rfl, hts⟩,
        rfl, rfl, rfl⟩ := hx
      have hT₁ := (TypeDeclaration.mem_casesFrom (List.mem_of_getElem? hi₁)).1
      have hT₂ := (TypeDeclaration.mem_casesFrom (List.mem_of_getElem? hi₂)).1
      have he := hsig.entry_unique h₁ h₂ (TypeDeclaration.name_mem_names hT₁)
        (by rw [hD₁, ← hD₂]; exact TypeDeclaration.name_mem_names hT₂)
      cases he
      cases eq_of_heq has
      have hi := List.getElem?_inj_of_nodup_map (hsig.cases_nodup h₁) hi₁ hi₂
        (by simp only [hD₁, hD₂, hc₁, hc₂])
      subst hi
      cases Option.some.inj (hi₁.symm.trans hi₂)
      obtain rfl := Args.terms_inj hts
      cases Option.some.inj (hu₁.symm.trans hu₂)
      cases Terms.ResultTerms.unique hsig hrs₁ hrs₂
      exact Option.some.inj (hv₁.symm.trans hv₂)
    | recursor h _ =>
      simp only [Term.recursor.injEq] at hx
      obtain ⟨-, -, -, -, -, -, -, -, -, rfl, -⟩ := hx
      exact (Canonical.not_red hsig (.ctor ..) h).elim
    | _ => cases hx
  | recursor h₁ _ ih =>
    cases h₂ with
    | iota => exact (Canonical.not_red hsig (.ctor ..) h₁).elim
    | recursor h₂ _ => rw [ih h₂]
  | beta h₁ hi₁ hD₁ _ hg₁ hv₁ hd₁ hR₁ _ _ hw₁ =>
    generalize hx : Term.obs _ _ _ _ _ _ _ _ = x at h₂
    cases h₂ with
    | beta h₂ hi₂ hD₂ _ hg₂ hv₂ hd₂ hR₂ _ _ hw₂ =>
      simp only [Term.obs.injEq, Term.corec.injEq] at hx
      obtain ⟨-, -, -, -, -, -, ⟨-, rfl, rfl, rfl, rfl, rfl, has, rfl, rfl, rfl⟩, rfl, rfl⟩ := hx
      have hT₁ := (TypeDeclaration.mem_casesFrom (List.mem_of_getElem? hi₁)).1
      have hT₂ := (TypeDeclaration.mem_casesFrom (List.mem_of_getElem? hi₂)).1
      have he := hsig.entry_unique h₁ h₂ (TypeDeclaration.codata_name_mem_names hT₁)
        (by rw [hD₁, ← hD₂]; exact TypeDeclaration.codata_name_mem_names hT₂)
      cases he
      cases eq_of_heq has
      have hi := List.getElem?_inj_of_nodup_map (hsig.codataCases_nodup h₁) hi₁ hi₂
        (by simp only [hD₁, hD₂])
      subst hi
      have hg := Option.some.inj (hg₁.symm.trans hg₂)
      cases hg
      cases Option.some.inj (hv₁.symm.trans hv₂)
      rw [hi₁] at hi₂
      cases hi₂
      have hR := Destructors.Pos.forall_of (hsig.destructors_nodup ⟨h₁, hT₁, hD₁⟩)
        (motive := fun {_ _ _ _ _ _ B₀ _} hd₀ => ∀ T₀,
          ((B₀.substLevels _).subst (Subst.liftN _ (hd₀.obsSubstOf _ _ _ _ _ _))).instantiateTerms
            _ = some T₀ → T₀ = _)
        hd₁ (fun _ h => Option.some.inj (h.symm.trans hR₁)) hd₂ _ hR₂
      subst hR
      exact Term.Resumed.unique hsig hw₁ hw₂
    | obs h =>
      simp only [Term.obs.injEq] at hx
      obtain ⟨-, -, -, -, -, -, rfl, -⟩ := hx
      exact (Canonical.not_red hsig (.corec ..) h).elim
    | castObs _ _ _ _ _ _ _ _ _ _ _ _ _ _ hu' => subst hu'; cases hx
    | _ => cases hx
  | obs h₁ _ _ _ _ ih =>
    cases h₂ with
    | beta => exact (Canonical.not_red hsig (.corec ..) h₁).elim
    | obs h₂ => rw [ih h₂]
    | castObs hκ₀ hκ hT _ _ h₁' h₂' hh _ _ _ _ _ _ hu' =>
      subst hu'; exact (Canonical.not_red hsig (.cast hκ₀ hκ hT h₁' h₂' hh) h₁).elim
  | transpU _ hC => cases h₂ <;> first | rfl | exact (hC (.of ‹_›)).elim
  | castLeft hκ₀ _ h ih =>
    cases h₂ with
    | transpU _ hC => exact (hC (.of hκ₀)).elim
    | castLeft _ _ h₂ => rw [ih h₂]
    | castRight _ _ hc => exact (hc.not_red hsig h).elim
    | castSort => cases h
    | castTerm _ _ _ h₁ | castCtor _ _ _ _ _ _ _ h₁ => subst h₁; cases h
  | castRight hκ₀ _ hc h ih =>
    cases h₂ with
    | transpU _ hC => exact (hC (.of hκ₀)).elim
    | castLeft _ _ h₂ => exact (hc.not_red hsig h₂).elim
    | castRight _ _ _ h₂ => rw [ih h₂]
    | castSort => cases h
    | castTerm _ _ _ _ h₂ | castCtor _ _ _ _ _ _ _ _ h₂ => subst h₂; cases h
  | castTerm hκ₀ _ hT h₁' h₂' hh h ih =>
    cases h₂ with
    | transpU _ hC => exact (hC (.of hκ₀)).elim
    | castLeft _ _ h₂ => subst h₁'; cases h₂
    | castRight _ _ _ h₂ => subst h₂'; cases h₂
    | castTerm _ _ _ _ _ _ h₂ => rw [ih h₂]
    | castSort => cases h₁'
    | castCtor => cases h
  | castSort hκ₀ =>
    cases h₂ with
    | transpU _ hC => exact (hC (.of hκ₀)).elim
    | castLeft _ _ h₂ => cases h₂
    | castRight _ _ _ h₂ => cases h₂
    | castTerm _ _ _ h₁ | castCtor _ _ _ _ _ _ _ h₁ => cases h₁
    | castSort => rfl
  | castCtor hκ₀ _ hT hc hn hI₁ hI₂ h₁' h₂' hh ts =>
    generalize hx : Term.ctor _ _ _ _ _ _ _ = x at h₂
    cases h₂ with
    | transpU _ hC => exact (hC (.of hκ₀)).elim
    | castLeft _ _ h₂ => subst h₁'; cases h₂
    | castRight _ _ _ h₂ => subst h₂'; cases h₂
    | castTerm _ _ _ _ _ _ h₂ => subst hx; cases h₂
    | castSort => cases h₁'
    | castCtor _ _ hT' hc' hn' _ _ h₁'' h₂'' _ ts' =>
      rw [h₁'] at h₁''
      rw [h₂'] at h₂''
      simp only [Term.inst.injEq, Term.ctor.injEq] at hx h₁'' h₂''
      obtain ⟨-, rfl, rfl, rfl, rfl, has₁⟩ := h₁''
      obtain ⟨-, -, -, rfl, -, has₂⟩ := h₂''
      obtain ⟨-, -, -, -, -, -, rfl, hts⟩ := hx
      cases hsig.entry_unique hT.1 hT'.1 (hT.2.2 ▸ TypeDeclaration.name_mem_names hT.2.1)
        (hT'.2.2 ▸ TypeDeclaration.name_mem_names hT'.2.1)
      cases eq_of_heq has₁
      cases eq_of_heq has₂
      cases List.eq_of_nodup_map
        (TypeDeclaration.dataTypes_nodup (hsig.nodup hT.1)) hT.2.1 hT'.2.1
        (hT.2.2.trans hT'.2.2.symm)
      cases List.eq_of_nodup_map (hsig.constructors_nodup hT) hc hc' (hn.trans hn'.symm)
      cases Args.terms_inj hts
      rfl
  | @castObs _ _ _ D₀ _ _ _ _ _ _ _ _ _ _ as₁ as₂ _ _ T₁ T₂ e u _ _ _ _ _ _ _ _ κ_B hκ₀ hκ hT hI₁
      hI₂ h₁' h₂' hh hd hB _ ts ts' u' hu' hts' =>
    generalize hx : Args.terms _ = x at h₂
    cases h₂ with
    | beta => cases hu'
    | obs h₂ => subst hu'; exact (Canonical.not_red hsig (.cast hκ₀ hκ hT h₁' h₂' hh) h₂).elim
    | castObs _ _ hT₂ _ _ h₁'' h₂'' _ hd₂ hB₂ _ ts₂ ts₂' u₂' hu₂' hts₂' =>
      rw [hu'] at hu₂'
      simp only [Term.transp.injEq] at hu₂'
      obtain ⟨-, rfl, rfl, -, rfl, rfl, rfl⟩ := hu₂'
      rw [h₁'] at h₁''
      rw [h₂'] at h₂''
      simp only [Term.inst.injEq] at h₁'' h₂''
      obtain ⟨-, rfl, rfl, rfl, rfl, has₁⟩ := h₁''
      obtain ⟨-, -, -, rfl, -, has₂⟩ := h₂''
      cases hsig.entry_unique hT.1 hT₂.1 (hT.2.2 ▸ TypeDeclaration.codata_name_mem_names hT.2.1)
        (hT₂.2.2 ▸ TypeDeclaration.codata_name_mem_names hT₂.2.1)
      cases eq_of_heq has₁
      cases eq_of_heq has₂
      cases List.eq_of_nodup_map
        (TypeDeclaration.codataTypes_nodup (hsig.nodup hT.1)) hT.2.1 hT₂.2.1
        (hT.2.2.trans hT₂.2.2.symm)
      cases Option.some.inj (hB.symm.trans hB₂)
      subst hts' hts₂'
      have key := Term.castObservation_unique (hsig.destructors_nodup hT) hI₁ hI₂ D₀ as₁ as₂ T₁ T₂ e
        u u' κ_B hd hd₂ hx
      simp only [Term.castObservation] at key
      rw [hx] at key
      exact key

/-- Two reductions to head normal forms end on the same term.
RFC: `\mathsf{det}_{\longrightarrow^{*}}`

ADE: [`whrDet*Term`][ADE], in `Definition/Typed/Properties/Reduction.agda`. -/
theorem RedStar.det {sig : Signature} {k : Nat} {Γ : Scope} {t u₁ u₂ : Term k Γ}
    (hsig : sig.Distinct) : RedStar sig t u₁ → Whnf sig u₁ → RedStar sig t u₂ → Whnf sig u₂ →
    u₁ = u₂
  | .refl _, _, .refl _, _ => rfl
  | .refl _, hw₁, .step h _, _ => (hw₁.not_red hsig h).elim
  | .step h _, _, .refl _, hw₂ => (hw₂.not_red hsig h).elim
  | .step h₁ hs₁, hw₁, .step h₂ hs₂, hw₂ => by
    cases h₁.det hsig h₂
    exact hs₁.det hsig hw₁ hs₂ hw₂

theorem RedStar.trans {sig : Signature} {k : Nat} {Γ : Scope} {t u v : Term k Γ}
    (h₁ : RedStar sig t u) (h₂ : RedStar sig u v) : RedStar sig t v := by
  induction h₁ with
  | refl => exact h₂
  | step h _ ih => exact .step h (ih h₂)

/-- An instance of a declared type reduces to itself only.

ADE: [`whnfRed*Term`][ADE], in `Definition/Typed/Properties/Reduction.agda`. -/
theorem RedStar.inst_inv {sig : Signature} {k : Nat} {Γ Δ : Scope} {D : Name} {qs : List Quality}
    {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ Δ} {u : Term k Γ}
    (h : RedStar sig (.inst D qs ls ps as) u) : u = .inst D qs ls ps as := by
  cases h with
  | refl => rfl
  | step h _ => cases h

/-- A closed term computes to one head normal form at most.
RFC: `\mathsf{det}_{\Downarrow}` -/
theorem Computes.det {sig : Signature} {t v₁ v₂ : Term 0 []} (hsig : sig.Distinct)
    (h₁ : Computes sig t v₁) (h₂ : Computes sig t v₂) : v₁ = v₂ :=
  h₁.1.det hsig h₁.2 h₂.1 h₂.2

end Sic.Core
