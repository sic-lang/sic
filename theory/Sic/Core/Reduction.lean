module

public import Sic.Core.Results
public import Sic.Core.Resumption
public import Sic.Core.Substitution.Levels
public import Sic.Core.Syntax.LevelEquiv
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
step, and the equality by the step of the transport, which reduces a transport to its term, whatever
its proof, for a transport whose motive is in a universe `U_l`, so that a transport whose motive is
a proposition takes no step.
Every rule but the step of the transport is a rule of the equality of the terms, so that a step that
reduces no transport, at the head of a term or below a recursor or an observation, is an equality of
the terms;
the transport is equal to its term only between equal instances of its motive, `(transp_same)`, and
its step serves the meaning, in which a true equality makes these two instances equal.
A head normal form is a sort, an instance of a declared type, a constructor applied to the terms of
its fields, a corecursor, an equality, or a neutral term, stuck on a variable or on a declared
constant, which has no body to unfold, or a recursor or an observation of a neutral term.
Two head normal forms have the same head at a sort when they are two sorts of the same quality at
equal levels, or two instances of a declared type at the same qualities and grades, at which its
declaration has this sort and records the same sorts.

The reduction is untyped and defined on open terms, since the meaning defines the judgments from it
and the algorithm of the conversion reduces terms of a context.

ADE reduce typed terms, [`Γ ⊢ t ⇒ u ∷ A`][ADE], so that a step gives the equality of its two sides
at once, which their logical relation needs before it proves the preservation of the types; their
definitions are numbered in their context, so that two definitions never share a name, while the
names of a signature are distinct when it is well formed.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

/-- `t` is neutral: its reduction is stuck on a variable or on a declared constant.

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

/-- `t` is a head normal form of the core.

ADE: [`Whnf`][ADE], in `Definition/Untyped/Whnf.agda`. -/
inductive Whnf (sig : Signature) {k : Nat} {Γ : Scope} : Term k Γ → Prop where
  /-- `U_l` and `Ω_l`.

  ADE: [`Uₙ`][ADE], in `Definition/Untyped/Whnf.agda`. -/
  | sort (κ : Universe k) : Whnf sig (.sort κ)
  /-- `T = D.{s̄; l̄; p̄} ā`, an instance of a declared type. -/
  | inst {Δ : Scope} (D : Name) (qs : List Quality) (ls : List (Level k)) (ps : List Grade)
      (as : InstanceArgs k Γ Δ) : Whnf sig (.inst D qs ls ps as)
  /-- `T.c(t̄)`, a constructor applied to the terms of its fields, which it does not compute.

  ADE: [`zeroₙ`][ADE], in `Definition/Untyped/Whnf.agda`.

  ADE: [`sucₙ`][ADE], in `Definition/Untyped/Whnf.agda`.

  ADE: [`prodₙ`][ADE], in `Definition/Untyped/Whnf.agda`.

  ADE: [`starₙ`][ADE], in `Definition/Untyped/Whnf.agda`. -/
  | ctor {Δ : Scope} (D : Name) (qs : List Quality) (ls : List (Level k)) (ps : List Grade)
      (as : InstanceArgs k Γ Δ) (c : Name) (ts : Terms k Γ) :
      Whnf sig (.ctor D qs ls ps as c ts)
  /-- `corec_r T from t̄ return Θ̄ with ḡ`, a corecursor, which computes only when it is observed.
  Its counterpart in ADE is for the functions.

  ADE: [`lamₙ`][ADE], in `Definition/Untyped/Whnf.agda`. -/
  | corec {Δ : Scope} (r : Grade) (D : Name) (qs : List Quality) (ls : List (Level k))
      (ps : List Grade) (as : InstanceArgs k Γ Δ) (ss : Terms k Γ) (Ss : States k Γ)
      (gs : DestructorBranches k Γ) : Whnf sig (.corec r D qs ls ps as ss Ss gs)
  /-- `t ∼.{s; l}_A u`, an equality. -/
  | equality (s : Quality) (l : Level k) (A t u : Term k Γ) : Whnf sig (.equality s l A t u)
  /-- A neutral term.

  ADE: [`ne`][ADE], in `Definition/Untyped/Whnf.agda`. -/
  | ne {t : Term k Γ} (h : Neutral sig t) : Whnf sig t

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
      (hs₁ : Universe.ListEquiv [hI₁.sort] [κ]) (hs₂ : Universe.ListEquiv [hI₂.sort] [κ])
      (hκ : ∀ c ∈ T.constructors, Universe.ListEquiv (c.sortsAt hI₁.inst hI₁.levelSubst)
        (c.sortsAt hI₂.inst hI₂.levelSubst)) :
      SameHead sig κ (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂)
  /-- Two instances of a codata type. -/
  | codata {decl : TypeDeclaration} {D : Name}
      {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls₁ ls₂ : List (Level k)} {ps : List Grade} {as₁ as₂ : InstanceArgs k Γ decl.scope}
      (h : sig.HasCodataType D decl T) (hI₁ : decl.AsMany qs ls₁ ps) (hI₂ : decl.AsMany qs ls₂ ps)
      (hs₁ : Universe.ListEquiv [hI₁.sort] [κ]) (hs₂ : Universe.ListEquiv [hI₂.sort] [κ])
      (hκ : Universe.ListEquiv ((T.body hI₁.inst).substLevels hI₁.levelSubst).sorts
        ((T.body hI₂.inst).substLevels hI₂.levelSubst).sorts) :
      SameHead sig κ (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂)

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
  /-- A transport whose motive is in a universe, by the sort that it carries, reduces to its term,
  whatever its proof. -/
  | transp {A t₁ t₂ : Term k Γ} {C : Term k (Γ.extend 1)} {κ : Universe k} {t u : Term k Γ}
      (hκ : κ.quality = .type) :
      Red sig (.transp A t₁ t₂ C κ t u) u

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
  | transp => cases hn

/-- A head normal form does not reduce.
RFC: `\mathsf{normal}_{\longrightarrow}`

ADE: [`whnfRedTerm`][ADE], in `Definition/Typed/Properties/Reduction.agda`. -/
theorem Whnf.not_red {sig : Signature} {k : Nat} {Γ : Scope} {t u : Term k Γ}
    (hsig : sig.Distinct) : Whnf sig t → Red sig t u → False
  | .sort _, h => nomatch h
  | .inst .., h => nomatch h
  | .ctor .., h => nomatch h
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
    | delta => cases hx
    | beta => cases hx
    | obs => cases hx
    | transp => cases hx
    | recursor h _ =>
      simp only [Term.recursor.injEq] at hx
      obtain ⟨-, -, -, -, -, -, -, -, -, rfl, -⟩ := hx
      exact (Whnf.not_red hsig (.ctor ..) h).elim
  | recursor h₁ _ ih =>
    cases h₂ with
    | iota => exact (Whnf.not_red hsig (.ctor ..) h₁).elim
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
      exact (Whnf.not_red hsig (.corec ..) h).elim
    | delta => cases hx
    | iota => cases hx
    | recursor => cases hx
    | transp => cases hx
  | obs h₁ _ _ _ _ ih =>
    cases h₂ with
    | beta => exact (Whnf.not_red hsig (.corec ..) h₁).elim
    | obs h₂ => rw [ih h₂]
  | transp =>
    cases h₂
    rfl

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

/-- A closed term computes to one head normal form at most.
RFC: `\mathsf{det}_{\Downarrow}` -/
theorem Computes.det {sig : Signature} {t v₁ v₂ : Term 0 []} (hsig : sig.Distinct)
    (h₁ : Computes sig t v₁) (h₂ : Computes sig t v₂) : v₁ = v₂ :=
  h₁.1.det hsig h₁.2 h₂.1 h₂.2

end Sic.Core
