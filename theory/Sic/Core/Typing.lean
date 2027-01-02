module

public import Sic.Core.Coinduction
public import Sic.Core.Lifting.Conditions
public import Sic.Core.Results
public import Sic.Core.Resumption
public import Sic.Core.Substitution.Closed
public import Sic.Core.Substitution.Levels

/-!
# Typing

This module defines the judgments of typing and of equality of annex 15 of RFC 36, with those of the
signatures, of their entries and of the contexts, of the arguments of telescopes and of instances,
and of the telescopes and the destructors in a sort.

Typing and equality carry no grade, and no rule has a premise of the usage or of the ownership: the
usage and the ownership of the entries of the signature are their own judgments, `⊢ Σ ▶` and
`⊢ Σ ◀`, which `Sic/Core/Usage.lean` and `Sic/Core/Ownership.lean` define.
An entry of the signature is checked for each instance of its sort and grade variables, once with
its level variables, so that its rules quantify over the instances.
A type declaration is checked only at the instances that its constraint admits.
A variable `x` is fresh in its context by construction, being a de Bruijn index, so that the
conditions `x ∉ Γ` disappear.
The condition that the names of a signature are fresh remains.

ADE have no second-order variables, no constants, no sorts of propositions and no declarations, and
their typing has a context of definitions instead of a signature.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

/-! ## Judgments

The judgments are mutually inductive, since their rules have premises of one another. -/

mutual

/-- `⊢ Σ`: the signature is well formed.

ADE: [`»_`][ADE], in `Definition/Typed.agda`. -/
inductive WfSig : Signature → Prop where
  /-- The empty signature.
  RFC: `\mathsf{sig}_\varnothing` -/
  | empty : WfSig []
  /-- A constant definition, whose name is fresh and not that of a lifting, which the signature
  could then never declare.
  RFC: `\mathsf{sig}_{\mathsf{def}}` -/
  | constantDefinition {sig : Signature} {d : ConstantDefinition}
      (h : WfConstantDefinition sig d)
      (fresh : ∀ e ∈ sig, d.name ∉ e.names)
      (hL : ∀ F S, Lifting.name F S ≠ d.name) : WfSig (.constantDefinition d :: sig)
  /-- A constant declaration, whose name is fresh and not that of a lifting, which the signature
  could then never declare.
  RFC: `\mathsf{sig}_{\mathsf{decl}}` -/
  | constantDeclaration {sig : Signature} {c : ConstantDeclaration}
      (h : WfConstantDeclaration sig c)
      (fresh : ∀ e ∈ sig, c.name ∉ e.names)
      (hL : ∀ F S, Lifting.name F S ≠ c.name) : WfSig (.constantDeclaration c :: sig)
  /-- A type declaration, whose names of types are distinct, and none of them the name of a lifting.
  RFC: `\mathsf{sig}_{\mathsf{data}}`
  RFC: `\mathsf{sig}_{\mathsf{codata}}` -/
  | typeDeclaration {sig : Signature} {decl : TypeDeclaration}
      (h : WfTypeDeclaration sig decl) (hn : decl.names.Nodup)
      (hL : ∀ F S, Lifting.name F S ∉ decl.names) :
      WfSig (.typeDeclaration decl :: sig)
  /-- The lifting of a liftable codata type of a block of the signature, with the destructors of
  this type lifted.
  RFC: `\mathsf{sig}_{\mathsf{lift}}` -/
  | lifting {sig : Signature} {decl : TypeDeclaration} {F : Name} {S : List Nat} {ns : List Name}
      {body : decl.LiftingBody S ns}
      (h : WfTypeDeclaration sig (decl.lifting F S ns body)) (hd : .typeDeclaration decl ∈ sig)
      (hF : decl.LiftableCodata sig F) (hl : decl.Lifts sig F S body) :
      WfSig (.typeDeclaration (decl.lifting F S ns body) :: sig)

/--
`Σ ⊢ f.{s̄; l̄; p̄} : A : κ ▶ m ◀ p ≔ t`: for each instance of the sort and grade variables, the
type `A` is a type of the sort `κ` that the entry records and the body `t` a term of it, both in the
empty context.
-/
inductive WfConstantDefinition : Signature → ConstantDefinition → Prop where
  /-- The rule.
  RFC: `\mathsf{def}` -/
  | intro {sig : Signature} {d : ConstantDefinition}
      (hA : ∀ ι, HasType sig .empty (d.type ι) (.sort (d.sort ι)))
      (ht : ∀ ι, HasType sig .empty (d.body ι) (d.type ι)) :
      WfConstantDefinition sig d

/-- `Σ ⊢ f.{s̄; l̄; p̄} : A : κ ▶ m ◀ p`: for each instance of the sort and grade variables, the
type `A` is a type of the sort `κ` that the entry records, in the empty context. -/
inductive WfConstantDeclaration : Signature → ConstantDeclaration → Prop where
  /-- The rule.
  RFC: `\mathsf{decl}` -/
  | intro {sig : Signature} {c : ConstantDeclaration}
      (hA : ∀ ι, HasType sig .empty (c.type ι) (.sort (c.sort ι))) :
      WfConstantDeclaration sig c

/-- `Σ ⊢ Γ`: the context is well formed.

ADE: [`_»⊢_`][ADE], in `Definition/Typed.agda`. -/
inductive WfCtx : Signature → {k : Nat} → {Γ : Scope} → Context k Γ → Prop where
  /-- The empty context, in a well-formed signature.
  RFC: `\mathsf{ctx}_\varepsilon` -/
  | empty {sig : Signature} {k : Nat} (h : WfSig sig) : WfCtx sig (.empty : Context k [])
  /-- A variable, whose type is a type in the context.
  RFC: `\mathsf{ctx}_x` -/
  | var {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ} {A : Term k Γ}
      (h : WfType sig ctx A) : WfCtx sig (ctx.var A)
  /-- A second-order variable, whose type is a type in the context extended by its telescope.
  RFC: `\mathsf{ctx}_X` -/
  | secondOrder {sig : Signature} {k : Nat} {Γ : Scope} {ps : List Parameter}
      {ψ : ResultOwnership Grade ps.length}
      {ctx : Context k Γ} {Θ : Telescope k Γ ps} {A : Term k (Γ.extend ps.length)}
      (h : WfType sig (ctx.append Θ) A) : WfCtx sig (ctx.secondOrder Θ A ψ)

/-- `Σ; Γ ⊢ A`: `A` is a type.

ADE: [`_⊢_`][ADE], in `Definition/Typed.agda`. -/
inductive WfType : Signature → {k : Nat} → {Γ : Scope} → Context k Γ → Term k Γ → Prop where
  /-- A term of a universe is a type.
  RFC: `U_{\mathsf{type}}`

  ADE: [`univ`][ADE], in `Definition/Typed.agda`. -/
  | univType {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ} {A : Term k Γ}
      {l : Level k} (h : HasType sig ctx A (.sort ⟨.type, l⟩)) : WfType sig ctx A
  /-- A proposition is a type.
  RFC: `\Omega_{\mathsf{type}}` -/
  | propType {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ} {A : Term k Γ}
      {l : Level k} (h : HasType sig ctx A (.sort ⟨.prop, l⟩)) : WfType sig ctx A

/-- `Σ; Γ ⊢ A ≡ B`: `A` and `B` are equal types.

ADE: [`_⊢_≡_`][ADE], in `Definition/Typed.agda`. -/
inductive EqType : Signature → {k : Nat} → {Γ : Scope} → Context k Γ → Term k Γ → Term k Γ →
    Prop where
  /-- The equality of types is reflexive.
  RFC: `\mathsf{refl}_{\mathsf{type}}` -/
  | refl {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ} {A : Term k Γ}
      (h : WfType sig ctx A) : EqType sig ctx A A
  /-- The equality of types is symmetric.
  RFC: `\mathsf{sym}_{\mathsf{type}}` -/
  | symm {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ} {A B : Term k Γ}
      (h : EqType sig ctx A B) : EqType sig ctx B A
  /-- The equality of types is transitive.
  RFC: `\mathsf{trans}_{\mathsf{type}}` -/
  | trans {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ} {A₁ A₂ A₃ : Term k Γ}
      (h₁ : EqType sig ctx A₁ A₂) (h₂ : EqType sig ctx A₂ A₃) : EqType sig ctx A₁ A₃
  /-- Equal terms of a universe are equal types.
  RFC: `U_{\mathsf{type}\equiv}`

  ADE: [`univ`][ADE], in `Definition/Typed.agda`. -/
  | univType {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ} {A B : Term k Γ}
      {l : Level k} (h : EqTerm sig ctx A B (.sort ⟨.type, l⟩)) : EqType sig ctx A B
  /-- Equal propositions are equal types.
  RFC: `\Omega_{\mathsf{type}\equiv}` -/
  | propType {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ} {A B : Term k Γ}
      {l : Level k} (h : EqTerm sig ctx A B (.sort ⟨.prop, l⟩)) : EqType sig ctx A B

/-- `Σ; Γ ⊢ t : A`: `t` is a term of type `A`.

ADE: [`_⊢_∷_`][ADE], in `Definition/Typed.agda`. -/
inductive HasType : Signature → {k : Nat} → {Γ : Scope} → Context k Γ → Term k Γ → Term k Γ →
    Prop where
  /-- A variable has the type of its declaration.
  RFC: `\mathsf{var}`

  ADE: [`var`][ADE], in `Definition/Typed.agda`. -/
  | var {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ} {x : Var Γ .var} {A : Term k Γ}
      (hctx : WfCtx sig ctx) (hx : ctx.VarIn x A) : HasType sig ctx (.var₀ x) A
  /-- An application of a second-order variable to arguments of its telescope has its type, in which
  the arguments are substituted for the variables of the telescope.
  RFC: `\mathsf{var}_X` -/
  | secondOrder {sig : Signature} {k : Nat} {Γ : Scope} {ps : List Parameter}
      {ψ : ResultOwnership Grade ps.length} {ctx : Context k Γ} {X : Var Γ (.secondOrder ps ψ)}
      {Θ : Telescope k Γ ps} {A : Term k (Γ.extend ps.length)} {ts : Args k Γ ps}
      (hX : ctx.SecondOrderIn X Θ A) (hts : HasArgs sig ctx ts Θ) :
      HasType sig ctx (.var X ts) (A.instantiate ts)
  /-- A constant, defined or declared, at an instance of its variables, has its type at this
  instance.
  Its counterpart in ADE is for the definitions.
  RFC: `f`

  ADE: [`defn`][ADE], in `Definition/Typed.agda`. -/
  | const {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ} {f : Name} {j k' g : Nat}
      {m : Mode} {p : Grade} {A : Instance j g → Term k' []} {κ : Instance j g → Universe k'}
      {qs : List Quality} {ls : List (Level k)}
      {ps : List Grade} (hctx : WfCtx sig ctx) (h : sig.HasConstant f j k' g m p A κ)
      (hqp : Instance.AsMany j g qs ps) (hl : ls.length = k') :
      HasType sig ctx (.const f qs ls ps)
        (Signature.instanceType A hqp.inst (ls.getFin hl))
  /-- A universe is in the universe above its level.
  RFC: `U`

  ADE: [`Uⱼ`][ADE], in `Definition/Typed.agda`. -/
  | univ {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ} {l : Level k}
      (hctx : WfCtx sig ctx) : HasType sig ctx (.sort ⟨.type, l⟩) (.sort ⟨.type, .succ l⟩)
  /-- A universe of propositions is in the universe above its level.
  RFC: `\Omega` -/
  | prop {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ} {l : Level k}
      (hctx : WfCtx sig ctx) : HasType sig ctx (.sort ⟨.prop, l⟩) (.sort ⟨.type, .succ l⟩)
  /-- An instance of a declared type is in the sort of its type declaration.
  RFC: `D` -/
  | inst {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ} {decl : TypeDeclaration}
      {D : Name} {qs : List Quality} {ls : List (Level k)} {ps : List Grade}
      {as : InstanceArgs k Γ decl.scope} (h : sig.HasDeclaredType D decl)
      (hI : decl.AsMany qs ls ps) (hadm : decl.constraint hI.inst)
      (has : HasInstanceArgs sig ctx as hI.params) :
      HasType sig ctx (.inst D qs ls ps as)
        (.sort hI.sort)
  /-- The equality of two terms of a type is a proposition at the level of the sort of this type.
  RFC: `\sim`

  ADE: [`Idⱼ`][ADE], in `Definition/Typed.agda`. -/
  | equality {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ} {s : Quality}
      {l : Level k} {A t u : Term k Γ} (hA : HasType sig ctx A (.sort ⟨s, l⟩))
      (ht : HasType sig ctx t A) (hu : HasType sig ctx u A) :
      HasType sig ctx (.equality s l A t u) (.sort ⟨.prop, l⟩)
  /-- The proof by reflexivity of the equality of a term of a type with itself.
  RFC: `\mathsf{refl}_\sim`

  ADE: [`rflⱼ`][ADE], in `Definition/Typed.agda`. -/
  | reflProof {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ} {s : Quality}
      {l : Level k} {A t : Term k Γ} (hA : HasType sig ctx A (.sort ⟨s, l⟩))
      (ht : HasType sig ctx t A) : HasType sig ctx (.refl s l A t) (.equality s l A t t)
  /-- The transport of a term of the motive at the first of two terms of a type of a sort, along a
  proof of their equality, is a term of the motive at the second, the motive being a type of the
  sort that the transport carries.
  The motive of its counterpart in ADE also binds the proof.
  RFC: `\mathsf{transp}`

  ADE: [`Jⱼ`][ADE], in `Definition/Typed.agda`. -/
  | transp {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ} {s : Quality}
      {l : Level k} {κ : Universe k} {A t₁ t₂ t u : Term k Γ} {C : Term k (.var :: Γ)}
      (hA : HasType sig ctx A (.sort ⟨s, l⟩)) (ht₁ : HasType sig ctx t₁ A)
      (ht₂ : HasType sig ctx t₂ A) (hC : HasType sig (ctx.var A) C (.sort κ))
      (ht : HasType sig ctx t (.equality s l A t₁ t₂))
      (hu : HasType sig ctx u (C.subst₀ (Subst₀.single t₁))) :
      HasType sig ctx (.transp A t₁ t₂ C κ t u) (C.subst₀ (Subst₀.single t₂))
  /-- The proof by extensionality of the equality of two propositions that imply each other.
  RFC: `\mathsf{propext}` -/
  | propExt {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ} {l : Level k}
      {A B : Term k Γ} {t u : Term k (.var :: Γ)} (hA : HasType sig ctx A (.sort ⟨.prop, l⟩))
      (hB : HasType sig ctx B (.sort ⟨.prop, l⟩))
      (ht : HasType sig (ctx.var A) t (B.rename Ren.weaken))
      (hu : HasType sig (ctx.var B) u (A.rename Ren.weaken)) :
      HasType sig ctx (.propExt l A B t u) (.equality .type (.succ l) (.sort ⟨.prop, l⟩) A B)
  /-- The projection at the field `i` of a constructor of the proof `t` of the equality of two
  instances of a data type of a universe, at the same qualities and grades.
  It is over the fields before `i` at the first instance, and proves the type of the field at them
  equal to its type at the second instance at their casts, each along the projection at its own
  field.
  The sorts that the declaration records for the field `i` and for those before it are the same at
  the two instances.
  RFC: `\mathsf{proj}_c` -/
  | projField {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ} {decl : TypeDeclaration}
      {D : Name} {T : DataType decl.sorts decl.grades decl.levels decl.scope}
      {con : Constructor decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls₁ ls₂ : List (Level k)} {ps : List Grade} {as₁ as₂ : InstanceArgs k Γ decl.scope}
      {l : Level k} {t : Term k Γ} {i : Nat} {κ : Universe k}
      (h : sig.HasDataType D decl T) (hc : con ∈ T.constructors)
      (hI₁ : decl.AsMany qs ls₁ ps) (hI₂ : decl.AsMany qs ls₂ ps)
      (hadm : decl.constraint hI₁.inst)
      (has₁ : HasInstanceArgs sig ctx as₁ hI₁.params)
      (has₂ : HasInstanceArgs sig ctx as₂ hI₂.params)
      (hl₁ : Universe.LevelEquiv hI₁.sort ⟨.type, l⟩)
      (hl₂ : Universe.LevelEquiv hI₂.sort ⟨.type, l⟩)
      (ht : HasType sig ctx t (.equality .type (.succ l) (.sort ⟨.type, l⟩)
        (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂)))
      (hκ : Universe.ListEquiv ((con.sortsAt hI₁.inst hI₁.levelSubst).take (i + 1))
        ((con.sortsAt hI₂.inst hI₂.levelSubst).take (i + 1)))
      (hκi : (con.sortsAt hI₁.inst hI₁.levelSubst)[i]? = some κ)
      {A₁ A₂ : Term k (Γ.extend ((con.params hI₁.inst).take i).length)}
      (hA₁ : (con.fieldsAt hI₁.inst hI₁.levelSubst as₁).entry i = some A₁)
      (hA₂ : (con.fieldsAt hI₂.inst hI₂.levelSubst as₂).entry i = some A₂)
      {ts : Args k Γ ((con.params hI₁.inst).take i)}
      (hts : HasArgs sig ctx ts ((con.fieldsAt hI₁.inst hI₁.levelSubst as₁).before i)) :
      HasType sig ctx
        (.proj (.field con.name i) (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂) t ts.terms)
        (.equality .type (.succ κ.level) (.sort κ) (A₁.instantiate ts)
          (A₂.instantiate (ts.castFields con.name (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂) t
            ((con.fieldsAt hI₁.inst hI₁.levelSubst as₁).before i)
            ((con.fieldsAt hI₂.inst hI₂.levelSubst as₂).before i)
            ((con.sortsAt hI₁.inst hI₁.levelSubst).take i))))
  /-- The projection at the argument `i` of a destructor of the proof `t` of the equality of two
  instances of a codata type of a universe, at the same qualities and grades, and at a term `u` of
  the first instance, whose cast `u'` the destructors before it observe at the second.
  It goes in the opposite direction: it is over the arguments before `i` at the second instance, and
  proves the type of the argument at them equal to its type at the first instance at their casts
  back, each along the projection at its own argument.
  The sorts that the declaration records for the argument `i` and for those before it are the same
  at the two instances.
  RFC: `\mathsf{proj}_{d.i}` -/
  | projArgument {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ}
      {decl : TypeDeclaration} {D : Name}
      {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls₁ ls₂ : List (Level k)} {ps : List Grade} {as₁ as₂ : InstanceArgs k Γ decl.scope}
      {l : Level k} {t u u' : Term k Γ} {d : Name} {p q ς : Grade} {ps' : List Parameter}
      {Ξ : Scope} {Θ : Telescope decl.levels Ξ ps'} {B : Term decl.levels (Ξ.extend ps'.length)}
      {ψ : ResultOwnership Grade ps'.length} {i : Nat} {κ : Universe k}
      (h : sig.HasCodataType D decl T)
      (hI₁ : decl.AsMany qs ls₁ ps) (hI₂ : decl.AsMany qs ls₂ ps)
      (hadm : decl.constraint hI₁.inst)
      (has₁ : HasInstanceArgs sig ctx as₁ hI₁.params)
      (has₂ : HasInstanceArgs sig ctx as₂ hI₂.params)
      (hl₁ : Universe.LevelEquiv hI₁.sort ⟨.type, l⟩)
      (hl₂ : Universe.LevelEquiv hI₂.sort ⟨.type, l⟩)
      (hd : (T.body hI₁.inst).Pos d p q ς Ξ Θ B ψ)
      (ht : HasType sig ctx t (.equality .type (.succ l) (.sort ⟨.type, l⟩)
        (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂)))
      (hu : HasType sig ctx u (.inst D qs ls₁ ps as₁))
      (hu' : u' = .cast ⟨.type, l⟩ (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂) t u)
      (hκ : Universe.ListEquiv ((hd.argumentSortsAt hI₁).take (i + 1))
        ((hd.argumentSortsAt hI₂).take (i + 1)))
      (hκi : (hd.argumentSortsAt hI₁)[i]? = some κ)
      {A₁ A₂ : Term k (Γ.extend (ps'.take i).length)}
      (hA₁ : (hd.argumentsAt D hI₁ as₁ u).entry i = some A₁)
      (hA₂ : (hd.argumentsAt D hI₂ as₂ u').entry i = some A₂) {ts : Args k Γ (ps'.take i)}
      (hts : HasArgs sig ctx ts ((hd.argumentsAt D hI₂ as₂ u').before i)) :
      HasType sig ctx
        (.proj (.argument d i) (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂) t (.cons u ts.terms))
        (.equality .type (.succ κ.level) (.sort κ) (A₂.instantiate ts)
          (A₁.instantiate (ts.castArguments d (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂) t u
            ((hd.argumentsAt D hI₂ as₂ u').before i) ((hd.argumentsAt D hI₁ as₁ u).before i)
            ((hd.argumentSortsAt hI₁).take i))))
  /-- The projection at the result of a destructor of the proof `t` of the equality of two instances
  of a codata type of a universe, at the same qualities and grades, and at a term `u` of the first
  instance, whose cast `u'` the destructors before it observe at the second.
  It is over all the arguments at the second instance, and proves the result at the first instance,
  at their casts back, equal to the result at the second instance at them.
  The sorts that the declaration records for the arguments and for the result are the same at the
  two instances.
  RFC: `\mathsf{proj}_d` -/
  | projResult {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ} {decl : TypeDeclaration}
      {D : Name} {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls₁ ls₂ : List (Level k)} {ps : List Grade} {as₁ as₂ : InstanceArgs k Γ decl.scope}
      {l : Level k} {t u u' : Term k Γ} {d : Name} {p q ς : Grade} {ps' : List Parameter}
      {Ξ : Scope} {Θ : Telescope decl.levels Ξ ps'} {B : Term decl.levels (Ξ.extend ps'.length)}
      {ψ : ResultOwnership Grade ps'.length} (h : sig.HasCodataType D decl T)
      (hI₁ : decl.AsMany qs ls₁ ps) (hI₂ : decl.AsMany qs ls₂ ps)
      (hadm : decl.constraint hI₁.inst)
      (has₁ : HasInstanceArgs sig ctx as₁ hI₁.params)
      (has₂ : HasInstanceArgs sig ctx as₂ hI₂.params)
      (hl₁ : Universe.LevelEquiv hI₁.sort ⟨.type, l⟩)
      (hl₂ : Universe.LevelEquiv hI₂.sort ⟨.type, l⟩)
      (hd : (T.body hI₁.inst).Pos d p q ς Ξ Θ B ψ)
      (ht : HasType sig ctx t (.equality .type (.succ l) (.sort ⟨.type, l⟩)
        (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂)))
      (hu : HasType sig ctx u (.inst D qs ls₁ ps as₁))
      (hu' : u' = .cast ⟨.type, l⟩ (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂) t u)
      (hκ : Universe.ListEquiv (hd.argumentSortsAt hI₁) (hd.argumentSortsAt hI₂))
      (hκB : Universe.LevelEquiv (hd.sortAt hI₁) (hd.sortAt hI₂)) {ts : Args k Γ ps'}
      (hts : HasArgs sig ctx ts (hd.argumentsAt D hI₂ as₂ u')) :
      HasType sig ctx
        (.proj (.result d) (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂) t (.cons u ts.terms))
        (.equality .type (.succ (hd.sortAt hI₁).level) (.sort (hd.sortAt hI₁))
          ((hd.resultAt D hI₁ as₁ u).instantiate
            (ts.castArguments d (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂) t u
              (hd.argumentsAt D hI₂ as₂ u') (hd.argumentsAt D hI₁ as₁ u)
              (hd.argumentSortsAt hI₁)))
          ((hd.resultAt D hI₂ as₂ u').instantiate ts))
  /-- The proof by coinduction of the equality of two terms of a codata type, by a relation over two
  terms `x₁` and `x₂` of each type of the block and a branch for each case of the block.
  The branch of a destructor is typed in the context `Γ_ji` that `CoindBranch.Of` gives, which binds
  the arguments at the second term and the hypotheses of the equality of the telescopes and of the
  arguments when the telescope of the destructor differs at the observations of `x₁` and of `x₂` by
  the destructors before it, and also the hypothesis of the equality of the results when its result
  differs.
  The positions `h'` of the type of the terms in the block, `j` of a type and `i` of a case give the
  relations and the branches, as the order of the declaration does.
  RFC: `\mathsf{coind}` -/
  | coind {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ} {decl : TypeDeclaration}
      {D : Name} {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ decl.scope} {l' : Level k}
      {t₁ t₂ t : Term k Γ} {As : Terms k ((Γ.extend decl.varyingParams.length).extend 2)}
        {gs : DestructorBranches k Γ} {h' : Nat}
      {A : Term k ((Γ.extend decl.varyingParams.length).extend 2)} {κs : Nat → Universe k}
      (h : sig.HasCodataType D decl T)
      (hI : decl.AsMany qs ls ps) (hadm : decl.constraint hI.inst)
      (hpre : (∃ c : decl.CodataCase hI.inst,
          hI.coindTelescope c as (.succ .zero) ≠ hI.coindTelescope c as .zero) → sig.HasPrelude)
      (has : HasInstanceArgs sig ctx as hI.params)
      (hh : decl.codataTypes[h']? = some T) (hA : As.get h' = some A)
      (hAl : As.length = decl.codataTypes.length)
      (hAt : ∀ j T' A', decl.codataTypes[j]? = some T' → As.get j = some A' →
        HasType sig (hI.coindContext ctx as T'.name) A' (.sort ⟨.prop, l'⟩))
      (ht₁ : HasType sig ctx t₁ (.inst D qs ls ps as))
      (ht₂ : HasType sig ctx t₂ (.inst D qs ls ps as))
      (ht : HasType sig ctx t (A.relationAt (as.varying decl.varying) t₁ t₂))
      (hΘt : ∀ c : decl.CodataCase hI.inst,
        hI.coindTelescope c as (.succ .zero) ≠ hI.coindTelescope c as .zero →
        WfTelescopeSorts sig (hI.coindContext ctx as c.T'.name)
          (hI.coindTelescope c as (.succ .zero)) (hI.coindSorts c)
          (Telescope.packLevel (hI.coindSorts c) .zero))
      (hgl : gs.length = decl.codataCases.length)
      (hgs : ∀ b : CoindBranchAt ctx hI as As,
        (hI.coindResult b.c as (.succ .zero)).rename b.cb.emb₁ =
          (hI.coindResult b.c as .zero).rename b.cb.emb₂ →
        ∃ g, gs.get b.c.i = some ⟨decl.varyingParams.length, 3, b.cb.arity, g⟩)
      (hgsB : ∀ b : CoindBranchAt ctx hI as As,
        (hI.coindResult b.c as (.succ .zero)).rename b.cb.emb₁ ≠
          (hI.coindResult b.c as .zero).rename b.cb.emb₂ →
        ∃ g, gs.get b.c.i = some ⟨decl.varyingParams.length, 3, 1 + b.cb.arity, g⟩)
      (hBt : ∀ b : CoindBranchAt ctx hI as As, b.c.B.blockName decl.names = none →
        HasType sig b.cb.ctx ((hI.coindResult b.c as (.succ .zero)).rename b.cb.emb₁)
          (.sort (κs b.c.i)))
      (hBt₂ : ∀ b : CoindBranchAt ctx hI as As, b.c.B.blockName decl.names = none →
        (hI.coindResult b.c as (.succ .zero)).rename b.cb.emb₁ ≠
          (hI.coindResult b.c as .zero).rename b.cb.emb₂ →
        HasType sig b.cb.ctx ((hI.coindResult b.c as .zero).rename b.cb.emb₂)
          (.sort (κs b.c.i)))
      (hgt : ∀ (b : CoindBranchAt ctx hI as As)
          (g : Term k (((Γ.extend decl.varyingParams.length).extend 3).extend b.cb.arity)),
        b.c.B.blockName decl.names = none →
        (hI.coindResult b.c as (.succ .zero)).rename b.cb.emb₁ =
          (hI.coindResult b.c as .zero).rename b.cb.emb₂ →
        gs.get b.c.i = some ⟨decl.varyingParams.length, 3, b.cb.arity, g⟩ →
        HasType sig b.cb.ctx (g.rename b.cb.ren)
          (b.cb.obsEq (κs b.c.i) (hI.coindResult b.c as (.succ .zero))
            (hI.coindObservation b.c as (.succ .zero)) (hI.coindObservation b.c as .zero)))
      (hgtB : ∀ (b : CoindBranchAt ctx hI as As)
          (g : Term k (((Γ.extend decl.varyingParams.length).extend 3).extend (1 + b.cb.arity))),
        b.c.B.blockName decl.names = none →
        (hI.coindResult b.c as (.succ .zero)).rename b.cb.emb₁ ≠
          (hI.coindResult b.c as .zero).rename b.cb.emb₂ →
        gs.get b.c.i = some ⟨decl.varyingParams.length, 3, 1 + b.cb.arity, g⟩ →
        HasType sig (b.cb.ctx.var (b.cb.resultEq (κs b.c.i)
            (hI.coindResult b.c as (.succ .zero)) (hI.coindResult b.c as .zero)))
          (g.rename b.cb.castRen)
          (b.cb.castEq (κs b.c.i) (hI.coindResult b.c as (.succ .zero))
            (hI.coindResult b.c as .zero) (hI.coindObservation b.c as (.succ .zero))
            (hI.coindObservation b.c as .zero)))
      (hgr : ∀ (b : CoindBranchAt ctx hI as As) (D' : Name) (j' : Nat)
          (A'' : Term k ((Γ.extend decl.varyingParams.length).extend 2))
          (qsR : List Quality) (lsR : List (Level k)) (psR : List Grade)
          (asR : InstanceArgs k
            (((Γ.extend decl.varyingParams.length).extend 2).extend b.c.ps₁.length) decl.scope)
          (g : Term k (((Γ.extend decl.varyingParams.length).extend 3).extend b.cb.arity)),
        b.c.B.blockName decl.names = some D' → decl.names.idxOf? D' = some j' →
        As.get j' = some A'' → hI.coindResult b.c as .zero = .inst D' qsR lsR psR asR →
        (hI.coindResult b.c as (.succ .zero)).rename b.cb.emb₁ =
          (hI.coindResult b.c as .zero).rename b.cb.emb₂ →
        gs.get b.c.i = some ⟨decl.varyingParams.length, 3, b.cb.arity, g⟩ →
        HasType sig b.cb.ctx (g.rename b.cb.ren)
          (b.cb.relAt (Ren.weakenN _) A'' (asR.varying decl.varying)
            (hI.coindObservation b.c as (.succ .zero)) (hI.coindObservation b.c as .zero)))
      (hgrB : ∀ (b : CoindBranchAt ctx hI as As) (D' : Name) (j' : Nat)
          (A'' : Term k ((Γ.extend decl.varyingParams.length).extend 2))
          (qsR : List Quality) (lsR : List (Level k)) (psR : List Grade)
          (asR : InstanceArgs k
            (((Γ.extend decl.varyingParams.length).extend 2).extend b.c.ps₁.length) decl.scope)
          (g : Term k (((Γ.extend decl.varyingParams.length).extend 3).extend (1 + b.cb.arity))),
        b.c.B.blockName decl.names = some D' → decl.names.idxOf? D' = some j' →
        As.get j' = some A'' → hI.coindResult b.c as .zero = .inst D' qsR lsR psR asR →
        (hI.coindResult b.c as (.succ .zero)).rename b.cb.emb₁ ≠
          (hI.coindResult b.c as .zero).rename b.cb.emb₂ →
        gs.get b.c.i = some ⟨decl.varyingParams.length, 3, 1 + b.cb.arity, g⟩ →
        HasType sig (b.cb.ctx.var (b.cb.resultEq hI.sort
            (hI.coindResult b.c as (.succ .zero)) (hI.coindResult b.c as .zero)))
          (g.rename b.cb.castRen)
          (b.cb.castRel hI.sort (Ren.weakenN _) A'' (asR.varying decl.varying)
            (hI.coindResult b.c as (.succ .zero)) (hI.coindResult b.c as .zero)
            (hI.coindObservation b.c as (.succ .zero)) (hI.coindObservation b.c as .zero))) :
      HasType sig ctx (.coind D qs ls ps as t₁ t₂ decl.varyingParams.length As t gs)
        (.equality hI.sort.quality
          hI.sort.level
          (.inst D qs ls ps as) t₁ t₂)
  /-- A constructor of a data type, applied to arguments of its fields, is a term of the instance
  that it carries.
  RFC: `c` -/
  | ctor {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ} {decl : TypeDeclaration}
      {D : Name} {T : DataType decl.sorts decl.grades decl.levels decl.scope}
      {con : Constructor decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ decl.scope}
      (h : sig.HasDataType D decl T) (hc : con ∈ T.constructors)
      (hI : decl.AsMany qs ls ps) (hadm : decl.constraint hI.inst)
      (has : HasInstanceArgs sig ctx as hI.params)
      {ts : Args k Γ (con.params hI.inst)}
      (hts : HasArgs sig ctx ts (con.fieldsAt hI.inst hI.levelSubst as)) :
      HasType sig ctx (.ctor D qs ls ps as con.name ts.terms) (.inst D qs ls ps as)
  /-- A recursor on a term of a data type, with a motive for each type of the block and a branch for
  each case of the block, has the motive of the type of the term at the term.
  The motives on a block of propositions that has a constructor are propositions.
  The positions `h'` of the type of the term in the block, `j` of a type and `i` of a case give the
  motives and the branches, as the order of the declaration does.
  RFC: `\mathsf{rec}`

  ADE: [`natrecⱼ`][ADE], in `Definition/Typed.agda`.

  ADE: [`prodrecⱼ`][ADE], in `Definition/Typed.agda`.

  ADE: [`unitrecⱼ`][ADE], in `Definition/Typed.agda`.

  ADE: [`emptyrecⱼ`][ADE], in `Definition/Typed.agda`. -/
  | recursor {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ} {decl : TypeDeclaration}
      {D : Name} {T : DataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ decl.scope} {r ς χ : Grade}
      {t : Term k Γ} {Cs : Motives k Γ} {us : Branches k Γ} {κ : Universe k} {h' : Nat}
      {C : Term k ((Γ.extend decl.varyingParams.length).extend 1)} (h : sig.HasDataType D decl T)
      (hI : decl.AsMany qs ls ps) (hadm : decl.constraint hI.inst)
      (has : HasInstanceArgs sig ctx as hI.params)
      (ht : HasType sig ctx t (.inst D qs ls ps as)) (hh : decl.dataTypes[h']? = some T)
      (hC : Cs.get h' = some ⟨decl.varyingParams.length, C⟩)
        (hCl : Cs.length = decl.dataTypes.length)
      (hCs : ∀ j T', decl.dataTypes[j]? = some T' → ∃ C', Cs.get j =
        some ⟨decl.varyingParams.length, C'⟩)
      (hCt : ∀ j T' C', decl.dataTypes[j]? = some T' → Cs.get j =
        some ⟨decl.varyingParams.length, C'⟩ →
        HasType sig (hI.motiveContext ctx as T'.name) C' (.sort κ))
      (hul : us.length = decl.cases.length)
      (hus : ∀ c : decl.DataCase,
        ∃ u, us.get c.i = some ⟨decl.varyingParams.length, (c.con.params hI.inst).length,
          (c.con.nestResultParams hI.inst decl.names).length, u⟩)
      {Rs : (con : Constructor decl.sorts decl.grades decl.levels decl.scope) →
        Telescope k ((Γ.extend decl.varyingParams.length).extend (con.params hI.inst).length)
          (con.nestResultParams hI.inst decl.names)}
      (hRs : ∀ c : decl.DataCase,
        ∃ πs, Constructor.ResultTypes sig ⟨κ.quality, r, ς⟩ c.con hI.inst decl.names
          hI.levelSubst (as.boundVarying decl.varying)
          (decl.motivesLifting hI as κ.level χ Cs) (Rs c.con) πs)
      (hut : ∀ (c : decl.DataCase) C' u, Cs.get c.j = some ⟨decl.varyingParams.length, C'⟩ →
        us.get c.i = some
          ⟨decl.varyingParams.length, (c.con.params hI.inst).length,
            (c.con.nestResultParams hI.inst decl.names).length, u⟩ →
        HasType sig (hI.branchContext ctx as c.con (Rs c.con)) u (hI.branchType C' as c))
      (hκ : (decl.sort hI.inst).quality = .prop → decl.cases ≠ [] →
        κ.quality = .prop) :
      HasType sig ctx (.recursor r ς χ D qs ls ps as t κ Cs us)
        (C.motiveAt (as.varying decl.varying) t)
  /-- An observation of a term of a codata type by one of its destructors, applied to arguments of
  its telescope, has the result of the destructor at the observations of the term by the destructors
  before it and at the arguments.
  RFC: `d`

  ADE: [`_∘ⱼ_`][ADE], in `Definition/Typed.agda`.

  ADE: [`fstⱼ`][ADE], in `Definition/Typed.agda`.

  ADE: [`sndⱼ`][ADE], in `Definition/Typed.agda`. -/
  | obs {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ} {decl : TypeDeclaration}
      {D : Name} {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ decl.scope} {t : Term k Γ}
      {d : Name} {p q ς : Grade} {ps' : List Parameter} {Ξ : Scope}
      {Θ : Telescope decl.levels Ξ ps'} {B : Term decl.levels (Ξ.extend ps'.length)}
      {ψ : ResultOwnership Grade ps'.length} {bs : Args k Γ ps'} (h : sig.HasCodataType D decl T)
      (hI : decl.AsMany qs ls ps) (hadm : decl.constraint hI.inst)
      (hd : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ)
      (has : HasInstanceArgs sig ctx as hI.params)
      (ht : HasType sig ctx t (.inst D qs ls ps as))
      (hbs : HasArgs sig ctx bs ((Θ.substLevels hI.levelSubst).subst
        (hd.obsSubstOf D qs ls ps as t))) :
      HasType sig ctx (.obs D qs ls ps as t d bs.terms)
        (((B.substLevels hI.levelSubst).subst
          (Subst.liftN _ (hd.obsSubstOf D qs ls ps as t))).instantiate bs)
  /-- A corecursor from a state, with a state for each type of the block and a branch for each case
  of the block, is a term of the instance that it carries.
  The branch of a destructor is a term of its result over the variables of the state of its type and
  those of its telescope, at the observations by the destructors before it of the corecursor of its
  type from these variables.
  The type of positions needs the prelude when a destructor is recursive or nested, and the states
  pack below the level of the block when a destructor is nested, so that the type that it nests
  through holds their positions.
  The positions `h'` of the type of the corecursor in the block, `j` of a type and `i` of a case
  give the states and the branches, as the order of the declaration does.
  RFC: `\mathsf{corec}` -/
  | corec {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ} {decl : TypeDeclaration}
      {D : Name} {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ decl.scope} {r : Grade}
      {Ss : States k Γ} {gs : DestructorBranches k Γ} {h' : Nat}
      {ps' : List Parameter} {S : Telescope k (Γ.extend decl.varyingParams.length) ps'}
        {ss : Args k Γ ps'}
      (h : sig.HasCodataType D decl T)
      (hI : decl.AsMany qs ls ps) (hadm : decl.constraint hI.inst)
      (hpre : decl.HasPositions hI.inst → sig.HasPrelude)
      (hlev : decl.HasNested hI.inst →
        Ss.LevelsLe hI.sort.level)
      (has : HasInstanceArgs sig ctx as hI.params)
      (hh : decl.codataTypes[h']? = some T)
        (hS : Ss.get h' = some ⟨decl.varyingParams.length, ps', S⟩)
      (hss : HasArgs sig ctx ss (S.subst₀ (as.varying decl.varying).toSubst₀))
        (hSl : Ss.length = decl.codataTypes.length)
      (hSs : ∀ j T', decl.codataTypes[j]? = some T' →
        ∃ (ps'' : List Parameter) (S' : Telescope k (Γ.extend decl.varyingParams.length) ps''),
          Ss.get j = some ⟨decl.varyingParams.length, ps'', S'⟩)
      (hSt : ∀ j T' (ps'' : List Parameter)
        (S' : Telescope k (Γ.extend decl.varyingParams.length) ps''),
        decl.codataTypes[j]? = some T' → Ss.get j = some ⟨decl.varyingParams.length, ps'', S'⟩ →
        WfTelescopeSorts sig (ctx.append (hI.varyingTelescope as)) S'
          (Ss.sorts j) (Telescope.packLevel (Ss.sorts j) .zero))
      (hgl : gs.length = decl.codataCases.length)
      (hgs : ∀ (c : decl.CodataCase hI.inst) (ps'' : List Parameter)
        (S' : Telescope k (Γ.extend decl.varyingParams.length) ps''),
        Ss.get c.j = some ⟨decl.varyingParams.length, ps'', S'⟩ →
        ∃ g, gs.get c.i = some ⟨decl.varyingParams.length, ps''.length, c.ps₁.length, g⟩)
      (hgt : ∀ (c : decl.CodataCase hI.inst) (ps'' : List Parameter)
        (S' : Telescope k (Γ.extend decl.varyingParams.length) ps'')
        (g : Term k (((Γ.extend decl.varyingParams.length).extend ps''.length).extend
          c.ps₁.length)),
        Ss.get c.j = some ⟨decl.varyingParams.length, ps'', S'⟩ →
        gs.get c.i = some ⟨decl.varyingParams.length, ps''.length, c.ps₁.length, g⟩ →
        HasType sig (hI.corecContext ctx c r as Ss gs S') g
          (hI.corecType c r as Ss gs ps'')) :
      HasType sig ctx (.corec r D qs ls ps as ss.terms Ss gs) (.inst D qs ls ps as)
  /-- A term has every type equal to its own.
  RFC: `\mathsf{conv}`

  ADE: [`conv`][ADE], in `Definition/Typed.agda`. -/
  | conv {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ} {t A B : Term k Γ}
      (ht : HasType sig ctx t A) (h : EqType sig ctx A B) : HasType sig ctx t B

/-- `Σ; Γ ⊢ t ≡ u : A`: `t` and `u` are equal terms of type `A`.

ADE: [`_⊢_≡_∷_`][ADE], in `Definition/Typed.agda`. -/
inductive EqTerm : Signature → {k : Nat} → {Γ : Scope} → Context k Γ → Term k Γ → Term k Γ →
    Term k Γ → Prop where
  /-- The equality of terms is reflexive.
  RFC: `\mathsf{refl}` -/
  | refl {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ} {t A : Term k Γ}
      (h : HasType sig ctx t A) : EqTerm sig ctx t t A
  /-- The equality of terms is symmetric.
  RFC: `\mathsf{sym}` -/
  | symm {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ} {t u A : Term k Γ}
      (h : EqTerm sig ctx t u A) : EqTerm sig ctx u t A
  /-- The equality of terms is transitive.
  RFC: `\mathsf{trans}` -/
  | trans {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ} {t₁ t₂ t₃ A : Term k Γ}
      (h₁ : EqTerm sig ctx t₁ t₂ A) (h₂ : EqTerm sig ctx t₂ t₃ A) : EqTerm sig ctx t₁ t₃ A
  /-- An equality holds at every type equal to its own.
  RFC: `\mathsf{conv}_\equiv` -/
  | conv {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ} {t u A B : Term k Γ}
      (h : EqTerm sig ctx t u A) (hA : EqType sig ctx A B) : EqTerm sig ctx t u B
  /-- Two proofs of a proposition are equal.
  RFC: `\mathsf{irr}` -/
  | irr {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ} {t u A : Term k Γ}
      {l : Level k} (ht : HasType sig ctx t A) (hu : HasType sig ctx u A)
      (hA : HasType sig ctx A (.sort ⟨.prop, l⟩)) : EqTerm sig ctx t u A
  /-- Equal arguments give equal applications of a second-order variable.
  RFC: `\mathsf{var}_{X\equiv}` -/
  | secondOrder {sig : Signature} {k : Nat} {Γ : Scope} {ps : List Parameter}
      {ψ : ResultOwnership Grade ps.length} {ctx : Context k Γ} {X : Var Γ (.secondOrder ps ψ)}
      {Θ : Telescope k Γ ps} {A : Term k (Γ.extend ps.length)}
      {ts us : Args k Γ ps} (hX : ctx.SecondOrderIn X Θ A) (hts : EqArgs sig ctx ts us Θ) :
      EqTerm sig ctx (.var X ts) (.var X us) (A.instantiate ts)
  /-- A constant definition, at an instance of its variables, unfolds to its body at this instance.
  RFC: `\delta`

  ADE: [`δ-red`][ADE], in `Definition/Typed.agda`. -/
  | delta {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ} {d : ConstantDefinition}
      {qs : List Quality} {ls : List (Level k)} {ps : List Grade} (hctx : WfCtx sig ctx)
      (h : .constantDefinition d ∈ sig) (hqp : Instance.AsMany d.sorts d.grades qs ps)
      (hl : ls.length = d.levels) :
      EqTerm sig ctx (.const d.name qs ls ps)
        (Signature.instanceType d.body hqp.inst (ls.getFin hl))
        (Signature.instanceType d.type hqp.inst (ls.getFin hl))
  /-- Two instances of a constant at equal levels are equal.
  RFC: `f_\equiv` -/
  | const {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ} {f : Name} {j k' g : Nat}
      {m : Mode} {p : Grade} {A : Instance j g → Term k' []} {κ : Instance j g → Universe k'}
      {qs : List Quality} {ls₁ ls₂ : List (Level k)} {ps : List Grade} (hctx : WfCtx sig ctx)
      (h : sig.HasConstant f j k' g m p A κ)
      (hqp : Instance.AsMany j g qs ps) (hl₁ : ls₁.length = k') (hl₂ : ls₂.length = k')
      (hls : ∀ i, ls₁.getFin hl₁ i ≈ ls₂.getFin hl₂ i) :
      EqTerm sig ctx (.const f qs ls₁ ps) (.const f qs ls₂ ps)
        (Signature.instanceType A hqp.inst (ls₁.getFin hl₁))
  /-- Universes at equal levels are equal.
  RFC: `U_\equiv`

  ADE: [`U-cong`][ADE], in `Definition/Typed.agda`. -/
  | univ {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ} {l₁ l₂ : Level k}
      (hctx : WfCtx sig ctx) (hl : l₁ ≈ l₂) :
      EqTerm sig ctx (.sort ⟨.type, l₁⟩) (.sort ⟨.type, l₂⟩) (.sort ⟨.type, .succ l₁⟩)
  /-- Universes of propositions at equal levels are equal.
  RFC: `\Omega_\equiv` -/
  | prop {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ} {l₁ l₂ : Level k}
      (hctx : WfCtx sig ctx) (hl : l₁ ≈ l₂) :
      EqTerm sig ctx (.sort ⟨.prop, l₁⟩) (.sort ⟨.prop, l₂⟩) (.sort ⟨.type, .succ l₁⟩)
  /-- Two instances of a declared type with equal arguments at equal levels are equal.
  RFC: `D_\equiv` -/
  | inst {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ} {decl : TypeDeclaration}
      {D : Name} {qs : List Quality} {ls₁ ls₂ : List (Level k)} {ps : List Grade}
      {as₁ as₂ : InstanceArgs k Γ decl.scope} (h : sig.HasDeclaredType D decl)
      (hI₁ : decl.AsMany qs ls₁ ps) (hI₂ : decl.AsMany qs ls₂ ps)
      (hadm : decl.constraint hI₁.inst)
      (has : EqInstanceArgs sig ctx as₁ as₂ hI₁.params)
      (hls : ∀ i, hI₁.levelSubst i ≈ hI₂.levelSubst i) :
      EqTerm sig ctx (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂)
        (.sort hI₁.sort)
  /-- Two equalities of equal terms of equal types, at equal levels, are equal.
  RFC: `\sim_\equiv`

  ADE: [`Id-cong`][ADE], in `Definition/Typed.agda`. -/
  | equality {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ} {s : Quality}
      {l₁ l₂ : Level k} {A₁ A₂ t₁ t₂ u₁ u₂ : Term k Γ}
      (hA : EqTerm sig ctx A₁ A₂ (.sort ⟨s, l₁⟩)) (ht : EqTerm sig ctx t₁ t₂ A₁)
      (hu : EqTerm sig ctx u₁ u₂ A₁) (hl : l₁ ≈ l₂) :
      EqTerm sig ctx (.equality s l₁ A₁ t₁ u₁) (.equality s l₂ A₂ t₂ u₂) (.sort ⟨.prop, l₁⟩)
  /-- Two transports of equal terms, along equal proofs of the equality of equal terms of equal
  types, with equal motives of the sort `κ` that both carry, are equal.
  The motive of its counterpart in ADE also binds the proof.
  RFC: `\mathsf{transp}_\equiv`

  ADE: [`J-cong`][ADE], in `Definition/Typed.agda`. -/
  | transp {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ} {s : Quality}
      {l : Level k} {κ : Universe k} {A A' t₁ t₁' t₂ t₂' t t' u u' : Term k Γ}
      {C C' : Term k (.var :: Γ)} (hA : EqTerm sig ctx A A' (.sort ⟨s, l⟩))
      (ht₁ : EqTerm sig ctx t₁ t₁' A) (ht₂ : EqTerm sig ctx t₂ t₂' A)
      (hC : EqTerm sig (ctx.var A) C C' (.sort κ))
      (ht : EqTerm sig ctx t t' (.equality s l A t₁ t₂))
      (hu : EqTerm sig ctx u u' (C.subst₀ (Subst₀.single t₁))) :
      EqTerm sig ctx (.transp A t₁ t₂ C κ t u) (.transp A' t₁' t₂' C' κ t' u')
        (C.subst₀ (Subst₀.single t₂))
  /-- A transport between two equal instances of its motive, of the sort that it carries, those at
  the two terms of the equality, is its term.
  RFC: `\mathsf{transp}_\mathsf{same}` -/
  | transpSame {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ} {s : Quality}
      {l : Level k} {κ : Universe k} {A t₁ t₂ t u : Term k Γ} {C : Term k (.var :: Γ)}
      (hA : HasType sig ctx A (.sort ⟨s, l⟩)) (ht₁ : HasType sig ctx t₁ A)
      (ht₂ : HasType sig ctx t₂ A) (hC : HasType sig (ctx.var A) C (.sort κ))
      (ht : HasType sig ctx t (.equality s l A t₁ t₂))
      (hu : HasType sig ctx u (C.subst₀ (Subst₀.single t₁)))
      (hCC : EqTerm sig ctx (C.subst₀ (Subst₀.single t₁)) (C.subst₀ (Subst₀.single t₂)) (.sort κ)) :
      EqTerm sig ctx (.transp A t₁ t₂ C κ t u) u (C.subst₀ (Subst₀.single t₂))
  /-- A transport whose motive is in a universe is the cast of its term between the two instances of
  its motive, along the proof of their equality that the transport of the reflexivity gives.
  RFC: `\mathsf{transp}_U` -/
  | transpU {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ} {s : Quality}
      {l l' : Level k} {A t₁ t₂ t u : Term k Γ} {C : Term k (.var :: Γ)}
      (hA : HasType sig ctx A (.sort ⟨s, l⟩)) (ht₁ : HasType sig ctx t₁ A)
      (ht₂ : HasType sig ctx t₂ A) (hC : HasType sig (ctx.var A) C (.sort ⟨.type, l'⟩))
      (ht : HasType sig ctx t (.equality s l A t₁ t₂))
      (hu : HasType sig ctx u (C.subst₀ (Subst₀.single t₁))) :
      EqTerm sig ctx (.transp A t₁ t₂ C ⟨.type, l'⟩ t u)
        (.cast ⟨.type, l'⟩ (C.subst₀ (Subst₀.single t₁)) (C.subst₀ (Subst₀.single t₂))
          (.motiveProof A t₁ t₂ C ⟨.type, l'⟩ t) u)
        (C.subst₀ (Subst₀.single t₂))
  /-- The cast of a constructor between two instances of its data type in a universe, at the same
  qualities and grades, is the constructor at the second instance applied to the casts of its
  fields, each along the projection at its own field.
  The sorts that the declaration records for the fields are the same at the two instances.
  RFC: `\mathsf{transp}_c` -/
  | castCtor {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ} {decl : TypeDeclaration}
      {D : Name} {T : DataType decl.sorts decl.grades decl.levels decl.scope}
      {con : Constructor decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls₁ ls₂ : List (Level k)} {ps : List Grade} {as₁ as₂ : InstanceArgs k Γ decl.scope}
      {l : Level k} {t : Term k Γ}
      (h : sig.HasDataType D decl T) (hc : con ∈ T.constructors)
      (hI₁ : decl.AsMany qs ls₁ ps) (hI₂ : decl.AsMany qs ls₂ ps)
      (hadm : decl.constraint hI₁.inst)
      (has₁ : HasInstanceArgs sig ctx as₁ hI₁.params)
      (has₂ : HasInstanceArgs sig ctx as₂ hI₂.params)
      (hl₁ : Universe.LevelEquiv hI₁.sort ⟨.type, l⟩)
      (hl₂ : Universe.LevelEquiv hI₂.sort ⟨.type, l⟩)
      (ht : HasType sig ctx t (.equality .type (.succ l) (.sort ⟨.type, l⟩)
        (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂)))
      (hκ : Universe.ListEquiv (con.sortsAt hI₁.inst hI₁.levelSubst)
        (con.sortsAt hI₂.inst hI₂.levelSubst))
      {ts : Args k Γ (con.params hI₁.inst)}
      (hts : HasArgs sig ctx ts (con.fieldsAt hI₁.inst hI₁.levelSubst as₁)) :
      EqTerm sig ctx
        (.cast ⟨.type, l⟩ (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂) t
          (.ctor D qs ls₁ ps as₁ con.name ts.terms))
        (.ctor D qs ls₂ ps as₂ con.name
          (ts.castFields con.name (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂) t
            (con.fieldsAt hI₁.inst hI₁.levelSubst as₁) (con.fieldsAt hI₂.inst hI₂.levelSubst as₂)
            (con.sortsAt hI₁.inst hI₁.levelSubst)).terms)
        (.inst D qs ls₂ ps as₂)
  /-- The observation of the cast `u'` of a term `u` between two instances of its codata type in a
  universe, at the same qualities and grades, is the cast of the observation of `u` at the casts of
  the arguments back, along the projection at the result of the destructor.
  The sorts that the declaration records for the arguments and for the result are the same at the
  two instances.
  RFC: `\mathsf{transp}_d` -/
  | castObs {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ} {decl : TypeDeclaration}
      {D : Name} {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls₁ ls₂ : List (Level k)} {ps : List Grade} {as₁ as₂ : InstanceArgs k Γ decl.scope}
      {l : Level k} {t u u' : Term k Γ} {d : Name} {p q ς : Grade} {ps' : List Parameter}
      {Ξ : Scope} {Θ : Telescope decl.levels Ξ ps'} {B : Term decl.levels (Ξ.extend ps'.length)}
      {ψ : ResultOwnership Grade ps'.length} (h : sig.HasCodataType D decl T)
      (hI₁ : decl.AsMany qs ls₁ ps) (hI₂ : decl.AsMany qs ls₂ ps)
      (hadm : decl.constraint hI₁.inst)
      (has₁ : HasInstanceArgs sig ctx as₁ hI₁.params)
      (has₂ : HasInstanceArgs sig ctx as₂ hI₂.params)
      (hl₁ : Universe.LevelEquiv hI₁.sort ⟨.type, l⟩)
      (hl₂ : Universe.LevelEquiv hI₂.sort ⟨.type, l⟩)
      (hd : (T.body hI₁.inst).Pos d p q ς Ξ Θ B ψ)
      (ht : HasType sig ctx t (.equality .type (.succ l) (.sort ⟨.type, l⟩)
        (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂)))
      (hu : HasType sig ctx u (.inst D qs ls₁ ps as₁))
      (hu' : u' = .cast ⟨.type, l⟩ (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂) t u)
      (hκ : Universe.ListEquiv (hd.argumentSortsAt hI₁) (hd.argumentSortsAt hI₂))
      (hκB : Universe.LevelEquiv (hd.sortAt hI₁) (hd.sortAt hI₂)) {ts ts' : Args k Γ ps'}
      (hts : HasArgs sig ctx ts (hd.argumentsAt D hI₂ as₂ u'))
      (hts' : ts' = ts.castArguments d (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂) t u
        (hd.argumentsAt D hI₂ as₂ u') (hd.argumentsAt D hI₁ as₁ u) (hd.argumentSortsAt hI₁)) :
      EqTerm sig ctx (.obs D qs ls₂ ps as₂ u' d ts.terms)
        (.cast (hd.sortAt hI₁) ((hd.resultAt D hI₁ as₁ u).instantiate ts')
          ((hd.resultAt D hI₂ as₂ u').instantiate ts)
          (.proj (.result d) (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂) t (.cons u ts.terms))
          (.obs D qs ls₁ ps as₁ u d ts'.terms))
        ((hd.resultAt D hI₂ as₂ u').instantiate ts)
  /-- Two applications of the same constructor at equal arguments of its fields are equal.
  RFC: `c_\equiv` -/
  | ctor {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ} {decl : TypeDeclaration}
      {D : Name} {T : DataType decl.sorts decl.grades decl.levels decl.scope}
      {con : Constructor decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls₁ ls₂ : List (Level k)} {ps : List Grade} {as₁ as₂ : InstanceArgs k Γ decl.scope}
      (h : sig.HasDataType D decl T) (hc : con ∈ T.constructors)
      (hI₁ : decl.AsMany qs ls₁ ps) (hI₂ : decl.AsMany qs ls₂ ps)
      (hadm : decl.constraint hI₁.inst)
      (has : EqInstanceArgs sig ctx as₁ as₂ hI₁.params)
      (hls : ∀ i, hI₁.levelSubst i ≈ hI₂.levelSubst i)
      {ts us : Args k Γ (con.params hI₁.inst)}
      (hts : EqArgs sig ctx ts us (con.fieldsAt hI₁.inst hI₁.levelSubst as₁)) :
      EqTerm sig ctx (.ctor D qs ls₁ ps as₁ con.name ts.terms)
        (.ctor D qs ls₂ ps as₂ con.name us.terms) (.inst D qs ls₁ ps as₁)
  /-- Two recursors on equal terms, with equal motives and equal branches, are equal when they give
  the results of their nested fields the same ownerships.
  The branches are equal in the context of the recursive results of the first recursor.
  RFC: `\mathsf{rec}_\equiv`

  ADE: [`natrec-cong`][ADE], in `Definition/Typed.agda`.

  ADE: [`prodrec-cong`][ADE], in `Definition/Typed.agda`.

  ADE: [`unitrec-cong`][ADE], in `Definition/Typed.agda`.

  ADE: [`emptyrec-cong`][ADE], in `Definition/Typed.agda`. -/
  | recursor {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ} {decl : TypeDeclaration}
      {D : Name} {T : DataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls₁ ls₂ : List (Level k)} {ps : List Grade} {as₁ as₂ : InstanceArgs k Γ decl.scope}
      {r ς χ : Grade} {t₁ t₂ : Term k Γ} {Cs₁ Cs₂ : Motives k Γ} {us₁ us₂ : Branches k Γ}
      {κ : Universe k} {h' : Nat} {C₁ : Term k ((Γ.extend decl.varyingParams.length).extend 1)}
        (h : sig.HasDataType D decl T)
      (hI₁ : decl.AsMany qs ls₁ ps) (hI₂ : decl.AsMany qs ls₂ ps)
      (hadm : decl.constraint hI₁.inst)
      (has : EqInstanceArgs sig ctx as₁ as₂ hI₁.params)
      (hls : ∀ i, hI₁.levelSubst i ≈ hI₂.levelSubst i)
      (ht : EqTerm sig ctx t₁ t₂ (.inst D qs ls₁ ps as₁)) (hh : decl.dataTypes[h']? = some T)
      (hC : Cs₁.get h' = some ⟨decl.varyingParams.length, C₁⟩)
        (hCl₁ : Cs₁.length = decl.dataTypes.length)
      (hCl₂ : Cs₂.length = decl.dataTypes.length)
      (hCs₁ : ∀ j T', decl.dataTypes[j]? = some T' → ∃ C', Cs₁.get j =
        some ⟨decl.varyingParams.length, C'⟩)
      (hCs₂ : ∀ j T', decl.dataTypes[j]? = some T' → ∃ C', Cs₂.get j =
        some ⟨decl.varyingParams.length, C'⟩)
      (hCt : ∀ j T' C₁' C₂', decl.dataTypes[j]? = some T' → Cs₁.get j =
        some ⟨decl.varyingParams.length, C₁'⟩ →
        Cs₂.get j = some ⟨decl.varyingParams.length, C₂'⟩ →
        EqTerm sig (hI₁.motiveContext ctx as₁ T'.name) C₁' C₂' (.sort κ))
      (hul₁ : us₁.length = decl.cases.length) (hul₂ : us₂.length = decl.cases.length)
      (hus₁ : ∀ c : decl.DataCase,
        ∃ u, us₁.get c.i = some ⟨decl.varyingParams.length, (c.con.params hI₁.inst).length,
          (c.con.nestResultParams hI₁.inst decl.names).length, u⟩)
      (hus₂ : ∀ c : decl.DataCase,
        ∃ u, us₂.get c.i = some ⟨decl.varyingParams.length, (c.con.params hI₁.inst).length,
          (c.con.nestResultParams hI₁.inst decl.names).length, u⟩)
      (hes : us₁.grades = us₂.grades)
      {Rs₁ Rs₂ : (con : Constructor decl.sorts decl.grades decl.levels decl.scope) →
        Telescope k ((Γ.extend decl.varyingParams.length).extend (con.params hI₁.inst).length)
          (con.nestResultParams hI₁.inst decl.names)}
      (hRs₁ : ∀ c : decl.DataCase,
        ∃ πs, Constructor.ResultTypes sig ⟨κ.quality, r, ς⟩ c.con hI₁.inst decl.names
          hI₁.levelSubst (as₁.boundVarying decl.varying)
          (decl.motivesLifting hI₁ as₁ κ.level χ Cs₁)
          (Rs₁ c.con) πs)
      (hRs₂ : ∀ c : decl.DataCase,
        ∃ πs, Constructor.ResultTypes sig ⟨κ.quality, r, ς⟩ c.con hI₁.inst decl.names
          hI₂.levelSubst (as₂.boundVarying decl.varying)
          (decl.motivesLifting hI₂ as₂ κ.level χ Cs₂)
          (Rs₂ c.con) πs)
      (hut : ∀ (c : decl.DataCase) C' u₁ u₂,
        Cs₁.get c.j = some ⟨decl.varyingParams.length, C'⟩ →
        us₁.get c.i = some
          ⟨decl.varyingParams.length, (c.con.params hI₁.inst).length,
            (c.con.nestResultParams hI₁.inst decl.names).length, u₁⟩ →
        us₂.get c.i = some
          ⟨decl.varyingParams.length, (c.con.params hI₁.inst).length,
            (c.con.nestResultParams hI₁.inst decl.names).length, u₂⟩ →
        EqTerm sig (hI₁.branchContext ctx as₁ c.con (Rs₁ c.con)) u₁ u₂
          (hI₁.branchType C' as₁ c))
      (hκ : (decl.sort hI₁.inst).quality = .prop → decl.cases ≠ [] →
        κ.quality = .prop) :
      EqTerm sig ctx (.recursor r ς χ D qs ls₁ ps as₁ t₁ κ Cs₁ us₁)
        (.recursor r ς χ D qs ls₂ ps as₂ t₂ κ Cs₂ us₂) (C₁.motiveAt (as₁.varying decl.varying) t₁)
  /-- Two observations by the same destructor of equal terms, at equal arguments of its telescope,
  are equal.
  RFC: `d_\equiv`

  ADE: [`app-cong`][ADE], in `Definition/Typed.agda`.

  ADE: [`fst-cong`][ADE], in `Definition/Typed.agda`.

  ADE: [`snd-cong`][ADE], in `Definition/Typed.agda`. -/
  | obs {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ} {decl : TypeDeclaration}
      {D : Name} {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls₁ ls₂ : List (Level k)} {ps : List Grade} {as₁ as₂ : InstanceArgs k Γ decl.scope}
      {t₁ t₂ : Term k Γ} {d : Name} {p q ς : Grade} {ps' : List Parameter} {Ξ : Scope}
      {Θ : Telescope decl.levels Ξ ps'} {B : Term decl.levels (Ξ.extend ps'.length)}
      {ψ : ResultOwnership Grade ps'.length} {bs₁ bs₂ : Args k Γ ps'}
      (h : sig.HasCodataType D decl T)
      (hI₁ : decl.AsMany qs ls₁ ps) (hI₂ : decl.AsMany qs ls₂ ps)
      (hadm : decl.constraint hI₁.inst)
      (hd : (T.body hI₁.inst).Pos d p q ς Ξ Θ B ψ)
      (has : EqInstanceArgs sig ctx as₁ as₂ hI₁.params)
      (hls : ∀ i, hI₁.levelSubst i ≈ hI₂.levelSubst i)
      (ht : EqTerm sig ctx t₁ t₂ (.inst D qs ls₁ ps as₁))
      (hbs : EqArgs sig ctx bs₁ bs₂ ((Θ.substLevels hI₁.levelSubst).subst
        (hd.obsSubstOf D qs ls₁ ps as₁ t₁))) :
      EqTerm sig ctx (.obs D qs ls₁ ps as₁ t₁ d bs₁.terms) (.obs D qs ls₂ ps as₂ t₂ d bs₂.terms)
        (((B.substLevels hI₁.levelSubst).subst
          (Subst.liftN _ (hd.obsSubstOf D qs ls₁ ps as₁ t₁))).instantiate
            bs₁)
  /-- Two corecursors of the same type, from equal states, with equal states and equal branches, are
  equal.
  The branches are equal as `(corec)` types them, at the observations of the first corecursor.
  RFC: `\mathsf{corec}_\equiv`

  ADE: [`prod-cong`][ADE], in `Definition/Typed.agda`. -/
  | corec {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ} {decl : TypeDeclaration}
      {D : Name} {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls₁ ls₂ : List (Level k)} {ps : List Grade} {as₁ as₂ : InstanceArgs k Γ decl.scope}
      {r : Grade} {Ss₁ Ss₂ : States k Γ} {gs₁ gs₂ : DestructorBranches k Γ}
      {h' : Nat} {ps' : List Parameter}
        {S₁ S₂ : Telescope k (Γ.extend decl.varyingParams.length) ps'} {ss₁ ss₂ : Args k Γ ps'}
      (h : sig.HasCodataType D decl T)
      (hI₁ : decl.AsMany qs ls₁ ps) (hI₂ : decl.AsMany qs ls₂ ps)
      (hadm : decl.constraint hI₁.inst)
      (hpre : decl.HasPositions hI₁.inst → sig.HasPrelude)
      (hlev : decl.HasNested hI₁.inst →
        Ss₁.LevelsLe hI₁.sort.level)
      (has : EqInstanceArgs sig ctx as₁ as₂ hI₁.params)
      (hls : ∀ i, hI₁.levelSubst i ≈ hI₂.levelSubst i)
      (hh : decl.codataTypes[h']? = some T)
        (hS₁ : Ss₁.get h' = some ⟨decl.varyingParams.length, ps', S₁⟩)
      (hS₂ : Ss₂.get h' = some ⟨decl.varyingParams.length, ps', S₂⟩)
        (hss : EqArgs sig ctx ss₁ ss₂ (S₁.subst₀ (as₁.varying decl.varying).toSubst₀))
      (hSl₁ : Ss₁.length = decl.codataTypes.length) (hSl₂ : Ss₂.length = decl.codataTypes.length)
      (hSs : ∀ j T', decl.codataTypes[j]? = some T' →
        ∃ (ps'' : List Parameter) (S₁' S₂' : Telescope k (Γ.extend decl.varyingParams.length) ps''),
          Ss₁.get j = some ⟨decl.varyingParams.length, ps'', S₁'⟩ ∧ Ss₂.get j =
            some ⟨decl.varyingParams.length, ps'', S₂'⟩)
      (hSk : ∀ j, Ss₁.sorts j = Ss₂.sorts j)
      (hSt : ∀ j T' (ps'' : List Parameter)
        (S₁' : Telescope k (Γ.extend decl.varyingParams.length) ps''),
        decl.codataTypes[j]? = some T' → Ss₁.get j = some ⟨decl.varyingParams.length, ps'', S₁'⟩ →
        WfTelescopeSorts sig (ctx.append (hI₁.varyingTelescope as₁)) S₁'
          (Ss₁.sorts j) (Telescope.packLevel (Ss₁.sorts j) .zero))
      (hSe : ∀ j T' (ps'' : List Parameter)
        (S₁' S₂' : Telescope k (Γ.extend decl.varyingParams.length) ps''),
        decl.codataTypes[j]? = some T' → Ss₁.get j = some ⟨decl.varyingParams.length, ps'', S₁'⟩ →
        Ss₂.get j = some ⟨decl.varyingParams.length, ps'', S₂'⟩ →
        EqTelescope sig (ctx.append (hI₁.varyingTelescope as₁)) S₁' S₂'
          ⟨.type, Telescope.packLevel (Ss₁.sorts j) .zero⟩)
      (hgl₁ : gs₁.length = decl.codataCases.length) (hgl₂ : gs₂.length = decl.codataCases.length)
      (hgs : ∀ (c : decl.CodataCase hI₁.inst) (ps'' : List Parameter)
        (S₁' : Telescope k (Γ.extend decl.varyingParams.length) ps''),
        Ss₁.get c.j = some ⟨decl.varyingParams.length, ps'', S₁'⟩ →
        ∃ g₁ g₂, gs₁.get c.i = some ⟨decl.varyingParams.length, ps''.length, c.ps₁.length, g₁⟩ ∧
          gs₂.get c.i = some ⟨decl.varyingParams.length, ps''.length, c.ps₁.length, g₂⟩)
      (hgt : ∀ (c : decl.CodataCase hI₁.inst) (ps'' : List Parameter)
        (S₁' : Telescope k (Γ.extend decl.varyingParams.length) ps'')
        (g₁ g₂ : Term k (((Γ.extend decl.varyingParams.length).extend
          ps''.length).extend c.ps₁.length)),
        Ss₁.get c.j = some ⟨decl.varyingParams.length, ps'', S₁'⟩ →
        gs₁.get c.i = some ⟨decl.varyingParams.length, ps''.length, c.ps₁.length, g₁⟩ →
        gs₂.get c.i = some ⟨decl.varyingParams.length, ps''.length, c.ps₁.length, g₂⟩ →
        EqTerm sig (hI₁.corecContext ctx c r as₁ Ss₁ gs₁ S₁') g₁ g₂
          (hI₁.corecType c r as₁ Ss₁ gs₁ ps'')) :
      EqTerm sig ctx (.corec r D qs ls₁ ps as₁ ss₁.terms Ss₁ gs₁)
        (.corec r D qs ls₂ ps as₂ ss₂.terms Ss₂ gs₂) (.inst D qs ls₁ ps as₁)
  /-- A recursor on a constructor applied to arguments of its fields is equal to the branch of the
  constructor at these arguments and at their recursive results, the recursors on those of their
  terms whose types are of the block.
  RFC: `\iota`

  ADE: [`natrec-zero`][ADE], in `Definition/Typed.agda`.

  ADE: [`natrec-suc`][ADE], in `Definition/Typed.agda`.

  ADE: [`prodrec-β`][ADE], in `Definition/Typed.agda`.

  ADE: [`unitrec-β`][ADE], in `Definition/Typed.agda`. -/
  | iota {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ} {decl : TypeDeclaration}
      {D : Name} {T : DataType decl.sorts decl.grades decl.levels decl.scope}
      {con : Constructor decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ decl.scope} {r ς χ : Grade}
      {Cs : Motives k Γ} {us : Branches k Γ} {κ : Universe k} {i j : Nat}
      {C : Term k ((Γ.extend decl.varyingParams.length).extend 1)} (h : sig.HasDataType D decl T)
        (hc : con ∈ T.constructors)
      (hI : decl.AsMany qs ls ps) (hadm : decl.constraint hI.inst)
      {u : Term k (((Γ.extend decl.varyingParams.length).extend (con.params hI.inst).length).extend
        (con.nestResultParams hI.inst decl.names).length)}
      (has : HasInstanceArgs sig ctx as hI.params)
      {ts : Args k Γ (con.params hI.inst)}
      (hts : HasArgs sig ctx ts (con.fieldsAt hI.inst hI.levelSubst as))
      (hi : decl.cases[i]? = some (j, T, con)) (hC : Cs.get j = some ⟨decl.varyingParams.length, C⟩)
      (hu : us.get i = some ⟨decl.varyingParams.length, (con.params hI.inst).length,
        (con.nestResultParams hI.inst decl.names).length, u⟩)
      {rs : Args k Γ (con.nestResultParams hI.inst decl.names)}
      (hrs : Constructor.ResultTerms sig ⟨κ.quality, r, ς⟩ con hI.inst decl.names
        hI.levelSubst as
        (Lifting.ofMotives decl.names qs ls ps (hI.varyingTelescope as)
          as κ.level χ Cs)
        (Term.recursorAt r ς χ qs ls ps as κ Cs us) ts rs)
      (hCl : Cs.length = decl.dataTypes.length)
      (hCs : ∀ j T', decl.dataTypes[j]? = some T' → ∃ C', Cs.get j =
        some ⟨decl.varyingParams.length, C'⟩)
      (hCt : ∀ j T' C', decl.dataTypes[j]? = some T' → Cs.get j =
        some ⟨decl.varyingParams.length, C'⟩ →
        HasType sig (hI.motiveContext ctx as T'.name) C' (.sort κ))
      (hul : us.length = decl.cases.length)
      (hus : ∀ c : decl.DataCase,
        ∃ u, us.get c.i = some ⟨decl.varyingParams.length, (c.con.params hI.inst).length,
          (c.con.nestResultParams hI.inst decl.names).length, u⟩)
      {Rs : (con : Constructor decl.sorts decl.grades decl.levels decl.scope) →
        Telescope k ((Γ.extend decl.varyingParams.length).extend (con.params hI.inst).length)
          (con.nestResultParams hI.inst decl.names)}
      (hRs : ∀ c : decl.DataCase,
        ∃ πs, Constructor.ResultTypes sig ⟨κ.quality, r, ς⟩ c.con hI.inst decl.names
          hI.levelSubst (as.boundVarying decl.varying)
          (decl.motivesLifting hI as κ.level χ Cs) (Rs c.con) πs)
      (hut : ∀ (c : decl.DataCase) C' u, Cs.get c.j = some ⟨decl.varyingParams.length, C'⟩ →
        us.get c.i = some
          ⟨decl.varyingParams.length, (c.con.params hI.inst).length,
            (c.con.nestResultParams hI.inst decl.names).length, u⟩ →
        HasType sig (hI.branchContext ctx as c.con (Rs c.con)) u (hI.branchType C' as c))
      (hκ : (decl.sort hI.inst).quality = .prop → decl.cases ≠ [] →
        κ.quality = .prop) :
      EqTerm sig ctx (.recursor r ς χ D qs ls ps as (.ctor D qs ls ps as con.name ts.terms) κ Cs us)
        (((u.instantiate ((rs.rename (Ren.weakenN _)).rename (Ren.weakenN _))).instantiate
          (ts.rename (Ren.weakenN _))).instantiate (as.varying decl.varying))
        (C.motiveAt (as.varying decl.varying) (.ctor D qs ls ps as con.name ts.terms))
  /-- A term over a term of a data type with a single constructor whose fields have no recursive
  result is equal to the recursor on this term whose branch is the term at the constructor applied
  to its fields.
  Its counterpart in ADE is for the unit type with η-equality.
  RFC: `\eta_c`

  ADE: [`unitrec-β-η`][ADE], in `Definition/Typed.agda`. -/
  | etaCtor {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ} {decl : TypeDeclaration}
      {D : Name} {T : DataType decl.sorts decl.grades decl.levels decl.scope}
      {con : Constructor decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ decl.scope} {r ς χ : Grade}
      {t : Term k Γ} {Cs : Motives k Γ} {us : Branches k Γ} {κ : Universe k} {i j : Nat}
      {C e : Term k ((Γ.extend decl.varyingParams.length).extend 1)} (h : sig.HasDataType D decl T)
      (hc : T.constructors = [con])
      (hI : decl.AsMany qs ls ps) (hadm : decl.constraint hI.inst)
      (hr : ∀ ν ∈ (con.fields hI.inst).nest decl.names, ν = .plain)
      (has : HasInstanceArgs sig ctx as hI.params)
      (ht : HasType sig ctx t (.inst D qs ls ps as))
      (he : HasType sig (hI.motiveContext ctx as D) e C)
      (hi : decl.cases[i]? = some (j, T, con)) (hC : Cs.get j = some ⟨decl.varyingParams.length, C⟩)
      (hu : us.get i = some ⟨decl.varyingParams.length, (con.params hI.inst).length, 0,
        e.atCtor T.name qs ls ps (as.boundVarying decl.varying) con.name (con.params hI.inst)⟩)
      (hCl : Cs.length = decl.dataTypes.length)
      (hCs : ∀ j T', decl.dataTypes[j]? = some T' → ∃ C', Cs.get j =
        some ⟨decl.varyingParams.length, C'⟩)
      (hCt : ∀ j T' C', decl.dataTypes[j]? = some T' → Cs.get j =
        some ⟨decl.varyingParams.length, C'⟩ →
        HasType sig (hI.motiveContext ctx as T'.name) C' (.sort κ))
      (hul : us.length = decl.cases.length)
      (hus : ∀ c : decl.DataCase,
        ∃ u, us.get c.i = some ⟨decl.varyingParams.length, (c.con.params hI.inst).length,
          (c.con.nestResultParams hI.inst decl.names).length, u⟩)
      {Rs : (con : Constructor decl.sorts decl.grades decl.levels decl.scope) →
        Telescope k ((Γ.extend decl.varyingParams.length).extend (con.params hI.inst).length)
          (con.nestResultParams hI.inst decl.names)}
      (hRs : ∀ c : decl.DataCase,
        ∃ πs, Constructor.ResultTypes sig ⟨κ.quality, r, ς⟩ c.con hI.inst decl.names
          hI.levelSubst (as.boundVarying decl.varying)
          (decl.motivesLifting hI as κ.level χ Cs) (Rs c.con) πs)
      (hut : ∀ (c : decl.DataCase) C' u, Cs.get c.j = some ⟨decl.varyingParams.length, C'⟩ →
        us.get c.i = some
          ⟨decl.varyingParams.length, (c.con.params hI.inst).length,
            (c.con.nestResultParams hI.inst decl.names).length, u⟩ →
        HasType sig (hI.branchContext ctx as c.con (Rs c.con)) u (hI.branchType C' as c))
      (hκ : (decl.sort hI.inst).quality = .prop → decl.cases ≠ [] →
        κ.quality = .prop) :
      EqTerm sig ctx (e.motiveAt (as.varying decl.varying) t)
        (.recursor r ς χ D qs ls ps as t κ Cs us) (C.motiveAt (as.varying decl.varying) t)
  /-- An observation of a corecursor by a destructor of its type, applied to arguments of its
  telescope, is equal to the branch of the destructor at the state and at the arguments.
  RFC: `\beta`

  ADE: [`β-red`][ADE], in `Definition/Typed.agda`.

  ADE: [`Σ-β₁`][ADE], in `Definition/Typed.agda`.

  ADE: [`Σ-β₂`][ADE], in `Definition/Typed.agda`. -/
  | beta {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ} {decl : TypeDeclaration}
      {D : Name} {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ decl.scope} {r : Grade}
      {Ss : States k Γ} {gs : DestructorBranches k Γ} {h' i : Nat}
      {ps' : List Parameter}
      {S : Telescope k (Γ.extend decl.varyingParams.length) ps'} {ss : Args k Γ ps'} {d : Name}
        {p q ς : Grade} {ps₀ : List Parameter}
      {Ξ₀ : Scope} {Θ₀ : Telescope decl.levels Ξ₀ ps₀}
      {B₀ : Term decl.levels (Ξ₀.extend ps₀.length)}
      {ψ₀ : ResultOwnership Grade ps₀.length}
        {g : Term k (((Γ.extend decl.varyingParams.length).extend ps'.length).extend ps₀.length)}
      {bs : Args k Γ ps₀} {w : Term k Γ} (h : sig.HasCodataType D decl T)
      (hI : decl.AsMany qs ls ps) (hadm : decl.constraint hI.inst)
      (hpre : decl.HasPositions hI.inst → sig.HasPrelude)
      (hlev : decl.HasNested hI.inst →
        Ss.LevelsLe hI.sort.level)
      (has : HasInstanceArgs sig ctx as hI.params)
      (hh : decl.codataTypes[h']? = some T)
        (hS : Ss.get h' = some ⟨decl.varyingParams.length, ps', S⟩)
      (hss : HasArgs sig ctx ss (S.subst₀ (as.varying decl.varying).toSubst₀))
        (hi : decl.codataCases[i]? = some (h', T, d))
      (hd : (T.body hI.inst).Pos d p q ς Ξ₀ Θ₀ B₀ ψ₀)
      (hg : gs.get i = some ⟨decl.varyingParams.length, ps'.length, ps₀.length, g⟩)
      (hbs : HasArgs sig ctx bs ((Θ₀.substLevels hI.levelSubst).subst
        (hd.obsSubstOf D qs ls ps as (Term.corec r D qs ls ps as ss.terms Ss gs))))
      (hSl : Ss.length = decl.codataTypes.length)
      (hSs : ∀ j T', decl.codataTypes[j]? = some T' →
        ∃ (ps'' : List Parameter) (S' : Telescope k (Γ.extend decl.varyingParams.length) ps''),
          Ss.get j = some ⟨decl.varyingParams.length, ps'', S'⟩)
      (hSt : ∀ j T' (ps'' : List Parameter)
        (S' : Telescope k (Γ.extend decl.varyingParams.length) ps''),
        decl.codataTypes[j]? = some T' → Ss.get j = some ⟨decl.varyingParams.length, ps'', S'⟩ →
        WfTelescopeSorts sig (ctx.append (hI.varyingTelescope as)) S'
          (Ss.sorts j) (Telescope.packLevel (Ss.sorts j) .zero))
      (hgl : gs.length = decl.codataCases.length)
      (hgs : ∀ (c : decl.CodataCase hI.inst) (ps'' : List Parameter)
        (S' : Telescope k (Γ.extend decl.varyingParams.length) ps''),
        Ss.get c.j = some ⟨decl.varyingParams.length, ps'', S'⟩ →
        ∃ g, gs.get c.i = some ⟨decl.varyingParams.length, ps''.length, c.ps₁.length, g⟩)
      (hgt : ∀ (c : decl.CodataCase hI.inst) (ps'' : List Parameter)
        (S' : Telescope k (Γ.extend decl.varyingParams.length) ps'')
        (g : Term k (((Γ.extend decl.varyingParams.length).extend ps''.length).extend
          c.ps₁.length)),
        Ss.get c.j = some ⟨decl.varyingParams.length, ps'', S'⟩ →
        gs.get c.i = some ⟨decl.varyingParams.length, ps''.length, c.ps₁.length, g⟩ →
        HasType sig (hI.corecContext ctx c r as Ss gs S') g
          (hI.corecType c r as Ss gs ps''))
      (hw : Term.Resumed sig decl.names r qs ls ps
        hI.sort
        (ψ₀.constant.getD .unrestrictedUnrestricted) Ss gs
        ((B₀.blockNest decl.names).map .corec)
        (((B₀.substLevels hI.levelSubst).subst
          (Subst.liftN _ (hd.obsSubstOf D qs ls ps as
            (Term.corec r D qs ls ps as ss.terms Ss gs)))).instantiate bs)
        (((g.instantiate
          ((bs.rename (Ren.weakenN _)).rename (Ren.weakenN ps'.length))).instantiate
          (ss.rename (Ren.weakenN _))).instantiate (as.varying decl.varying)) w) :
      EqTerm sig ctx (.obs D qs ls ps as (.corec r D qs ls ps as ss.terms Ss gs) d bs.terms) w
        (((B₀.substLevels hI.levelSubst).subst
          (Subst.liftN _ (hd.obsSubstOf D qs ls ps as
            (Term.corec r D qs ls ps as ss.terms Ss gs)))).instantiate bs)
  /-- Two terms of a codata type without recursive or nested destructor whose observations by each
  destructor are equal are equal.
  The premise `hr` is not needed by the soundness: comparing two terms by their observations ends
  only when no observation gives a term of the block again.
  RFC: `\eta_d`

  ADE: [`η-eq`][ADE], in `Definition/Typed.agda`.

  ADE: [`Σ-η`][ADE], in `Definition/Typed.agda`.

  ADE: [`η-unit`][ADE], in `Definition/Typed.agda`. -/
  | etaObs {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ} {decl : TypeDeclaration}
      {D : Name} {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ decl.scope} {t u : Term k Γ}
      (h : sig.HasCodataType D decl T)
      (hI : decl.AsMany qs ls ps) (hadm : decl.constraint hI.inst)
      (hr : (T.body hI.inst).Plain decl.names)
      (has : HasInstanceArgs sig ctx as hI.params)
      (ht : HasType sig ctx t (.inst D qs ls ps as)) (hu : HasType sig ctx u (.inst D qs ls ps as))
      (hobs : ∀ (d : Name) (p q ς : Grade) (ps' : List Parameter) (Ξ : Scope)
        (Θ : Telescope decl.levels Ξ ps') (B : Term decl.levels (Ξ.extend ps'.length))
        (ψ : ResultOwnership Grade ps'.length) (hd : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ),
        EqTerm sig (ctx.append ((Θ.substLevels hI.levelSubst).subst
          (hd.obsSubstOf D qs ls ps as t)))
          (t.observation D qs ls ps as d ps') (u.observation D qs ls ps as d ps')
          ((B.substLevels hI.levelSubst).subst
            (Subst.liftN _ (hd.obsSubstOf D qs ls ps as t)))) :
      EqTerm sig ctx t u (.inst D qs ls ps as)

/-- `Σ; Γ ⊢ t̄ : Θ`: the arguments are typed by the telescope, whose grades the typing ignores. -/
inductive HasArgs : Signature → {k : Nat} → {Γ : Scope} → {ps : List Parameter} → Context k Γ →
    Args k Γ ps → Telescope k Γ ps → Prop where
  /-- No argument for the empty telescope.
  RFC: `\mathsf{tel}_\varepsilon` -/
  | nil {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ} (hctx : WfCtx sig ctx) :
      HasArgs sig ctx .nil .nil
  /-- The first argument, of the type of the first entry, and the others, of the telescope that it
  instantiates.
  RFC: `\mathsf{tel}_{,}` -/
  | cons {sig : Signature} {k : Nat} {Γ : Scope} {ps : List Parameter} {ctx : Context k Γ}
      {q : Grade} {p : Parameter}
      {t A : Term k Γ} {ts : Args k Γ ps} {Θ : Telescope k (.var :: Γ) ps}
      (ht : HasType sig ctx t A) (hts : HasArgs sig ctx ts (Θ.subst₀ (Subst₀.single t))) :
      HasArgs sig ctx (.cons t ts) (.cons q p A Θ)

/-- `Σ; Γ ⊢ t̄ ≡ ū : Θ`: the arguments are equal, typed by the telescope. -/
inductive EqArgs : Signature → {k : Nat} → {Γ : Scope} → {ps : List Parameter} → Context k Γ →
    Args k Γ ps → Args k Γ ps → Telescope k Γ ps → Prop where
  /-- No argument for the empty telescope.
  RFC: `\mathsf{tel}_{\varepsilon\equiv}` -/
  | nil {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ} (hctx : WfCtx sig ctx) :
      EqArgs sig ctx .nil .nil .nil
  /-- The first arguments, equal at the type of the first entry, and the others, equal in the
  telescope that the first argument instantiates.
  RFC: `\mathsf{tel}_{,\equiv}` -/
  | cons {sig : Signature} {k : Nat} {Γ : Scope} {ps : List Parameter} {ctx : Context k Γ}
      {q : Grade} {p : Parameter}
      {t u A : Term k Γ} {ts us : Args k Γ ps} {Θ : Telescope k (.var :: Γ) ps}
      (ht : EqTerm sig ctx t u A) (hts : EqArgs sig ctx ts us (Θ.subst₀ (Subst₀.single t))) :
      EqArgs sig ctx (.cons t ts) (.cons u us) (.cons q p A Θ)

/-- `Σ; Γ ⊢ ā : Δ`: the arguments of an instance are typed by its parameters. -/
inductive HasInstanceArgs : Signature → {k : Nat} → {Γ Δ : Scope} → Context k Γ →
    InstanceArgs k Γ Δ → Context k Δ → Prop where
  /-- No argument for the empty parameters.
  RFC: `\mathsf{arg}_\varepsilon` -/
  | nil {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ} (hctx : WfCtx sig ctx) :
      HasInstanceArgs sig ctx .nil .empty
  /-- The arguments of the parameters before a variable, and the argument of its type, which they
  instantiate.
  RFC: `\mathsf{arg}_x` -/
  | var {sig : Signature} {k : Nat} {Γ Δ : Scope} {ctx : Context k Γ} {as : InstanceArgs k Γ Δ}
      {params : Context k Δ} {a : Term k Γ} {A : Term k Δ}
      (has : HasInstanceArgs sig ctx as params) (ha : HasType sig ctx a (A.subst as.toSubst)) :
      HasInstanceArgs sig ctx (.snoc (e := .var) as a) (params.var A)
  /-- The arguments of the parameters before a second-order variable, and the abstraction for it, a
  term of its type under the variables of its telescope, which they instantiate.
  RFC: `\mathsf{arg}_X` -/
  | secondOrder {sig : Signature} {k : Nat} {Γ Δ : Scope} {ps : List Parameter}
      {ψ : ResultOwnership Grade ps.length} {ctx : Context k Γ}
      {as : InstanceArgs k Γ Δ} {params : Context k Δ} {Θ : Telescope k Δ ps}
      {A : Term k (Δ.extend ps.length)} {B : Term k (Γ.extend ps.length)}
      (has : HasInstanceArgs sig ctx as params)
      (hB : HasType sig (ctx.append (Θ.subst as.toSubst)) B
        (A.subst (Subst.liftN _ as.toSubst))) :
      HasInstanceArgs sig ctx (.snoc (e := .secondOrder ps ψ) as B)
        (params.secondOrder Θ A ψ)

/-- `Σ; Γ ⊢ ā₁ ≡ ā₂ : Δ`: the arguments of two instances are equal, typed by the parameters. -/
inductive EqInstanceArgs : Signature → {k : Nat} → {Γ Δ : Scope} → Context k Γ →
    InstanceArgs k Γ Δ → InstanceArgs k Γ Δ → Context k Δ → Prop where
  /-- No argument for the empty parameters.
  RFC: `\mathsf{arg}_{\varepsilon\equiv}` -/
  | nil {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ} (hctx : WfCtx sig ctx) :
      EqInstanceArgs sig ctx .nil .nil .empty
  /-- Equal arguments of the parameters before a variable, and equal arguments of its type, which
  the first ones instantiate.
  RFC: `\mathsf{arg}_{x\equiv}` -/
  | var {sig : Signature} {k : Nat} {Γ Δ : Scope} {ctx : Context k Γ}
      {as₁ as₂ : InstanceArgs k Γ Δ} {params : Context k Δ} {a₁ a₂ : Term k Γ} {A : Term k Δ}
      (has : EqInstanceArgs sig ctx as₁ as₂ params)
      (ha : EqTerm sig ctx a₁ a₂ (A.subst as₁.toSubst)) :
      EqInstanceArgs sig ctx (.snoc (e := .var) as₁ a₁) (.snoc (e := .var) as₂ a₂) (params.var A)
  /-- Equal arguments of the parameters before a second-order variable, and equal abstractions for
  it, under the variables of its telescope, which the first ones instantiate.
  RFC: `\mathsf{arg}_{X\equiv}` -/
  | secondOrder {sig : Signature} {k : Nat} {Γ Δ : Scope} {ps : List Parameter}
      {ψ : ResultOwnership Grade ps.length} {ctx : Context k Γ}
      {as₁ as₂ : InstanceArgs k Γ Δ} {params : Context k Δ} {Θ : Telescope k Δ ps}
      {A : Term k (Δ.extend ps.length)} {B₁ B₂ : Term k (Γ.extend ps.length)}
      (has : EqInstanceArgs sig ctx as₁ as₂ params)
      (hB : EqTerm sig (ctx.append (Θ.subst as₁.toSubst)) B₁ B₂
        (A.subst (Subst.liftN _ as₁.toSubst))) :
      EqInstanceArgs sig ctx (.snoc (e := .secondOrder ps ψ) as₁ B₁)
        (.snoc (e := .secondOrder ps ψ) as₂ B₂) (params.secondOrder Θ A ψ)

/-- `Σ; Γ ⊢ Θ : κ`: the telescope lives in the sort `κ`. -/
inductive WfTelescope : Signature → {k : Nat} → {Γ : Scope} → {ps : List Parameter} → Context k Γ →
    Telescope k Γ ps → Universe k → Prop where
  /-- The empty telescope lives in every sort.
  RFC: `\mathsf{tel}_{\kappa\varepsilon}` -/
  | nil {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ} {κ : Universe k}
      (hctx : WfCtx sig ctx) : WfTelescope sig ctx .nil κ
  /-- The first entry, whose type lives in a sort that `κ₂` bounds, with a grade without use at run
  time if it is a proposition, and the others.
  RFC: `\mathsf{tel}_{\kappa,}` -/
  | cons {sig : Signature} {k : Nat} {Γ : Scope} {ps : List Parameter} {ctx : Context k Γ}
      {q : Grade}
      {p : Parameter} {A : Term k Γ} {Θ : Telescope k (.var :: Γ) ps} {κ₁ κ₂ : Universe k}
      (hA : HasType sig ctx A (.sort κ₁)) (hκ : κ₁ ≼ κ₂) (hΘ : WfTelescope sig (ctx.var A) Θ κ₂)
      (hp : κ₁.quality = .prop → p.usage.mode ≠ .oneOne) :
      WfTelescope sig ctx (.cons q p A Θ) κ₂

/-- `Σ; Γ ⊢ Θ : κ̄ ≤ l`: the types of the telescope `Θ` live in the sorts `κ̄`, one for each entry,
whose levels are below `l`.
The packing of `Θ` needs the sort of each entry, which the telescope does not give. -/
inductive WfTelescopeSorts : Signature → {k : Nat} → {Γ : Scope} → {ps : List Parameter} →
    Context k Γ → Telescope k Γ ps → List (Universe k) → Level k → Prop where
  /-- The empty telescope, of no sort, below every level.
  RFC: `\mathsf{tel}_{\bar\kappa\varepsilon}` -/
  | nil {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ} {l : Level k}
      (hctx : WfCtx sig ctx) : WfTelescopeSorts sig ctx .nil [] l
  /-- The first entry, whose type lives in the sort `κ` of a level below `l`, with a grade without
  use at run time if it is a proposition, and the others.
  RFC: `\mathsf{tel}_{\bar\kappa,}` -/
  | cons {sig : Signature} {k : Nat} {Γ : Scope} {ps : List Parameter} {ctx : Context k Γ}
      {q : Grade} {p : Parameter} {A : Term k Γ} {Θ : Telescope k (.var :: Γ) ps} {κ : Universe k}
      {κs : List (Universe k)} {l : Level k} (hA : HasType sig ctx A (.sort κ))
      (hl : κ.level ≤ l) (hΘ : WfTelescopeSorts sig (ctx.var A) Θ κs l)
      (hp : κ.quality = .prop → p.usage.mode ≠ .oneOne) :
      WfTelescopeSorts sig ctx (.cons q p A Θ) (κ :: κs) l

/-- `Σ; Γ ⊢ Θ₁ ≡ Θ₂ : κ`: the telescopes are equal in the sort `κ`. -/
inductive EqTelescope : Signature → {k : Nat} → {Γ : Scope} → {ps : List Parameter} →
    Context k Γ → Telescope k Γ ps → Telescope k Γ ps → Universe k → Prop where
  /-- The empty telescope is equal to itself in every sort.
  RFC: `\mathsf{tel}_{\kappa\varepsilon\equiv}` -/
  | nil {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ} {κ : Universe k}
      (hctx : WfCtx sig ctx) : EqTelescope sig ctx .nil .nil κ
  /-- The first entries, with the same grades, whose types are equal types of a sort that `κ₂`
  bounds, with a grade without use at run time if they are propositions, and the others, equal in
  the context extended by the first entry of the first telescope.
  RFC: `\mathsf{tel}_{\kappa,\equiv}` -/
  | cons {sig : Signature} {k : Nat} {Γ : Scope} {ps : List Parameter} {ctx : Context k Γ}
      {q : Grade} {p : Parameter} {A₁ A₂ : Term k Γ} {Θ₁ Θ₂ : Telescope k (.var :: Γ) ps}
      {κ₁ κ₂ : Universe k} (hA : EqTerm sig ctx A₁ A₂ (.sort κ₁)) (hκ : κ₁ ≼ κ₂)
      (hΘ : EqTelescope sig (ctx.var A₁) Θ₁ Θ₂ κ₂)
      (hp : κ₁.quality = .prop → p.usage.mode ≠ .oneOne) :
      EqTelescope sig ctx (.cons q p A₁ Θ₁) (.cons q p A₂ Θ₂) κ₂

/--
`Σ; Γ ⊢_{𝒟; Π} Θ : κ̄ ≼ κ`: the fields `Θ` of a constructor of the block of data types `decl`, at
the instance `ι` of its sort and grade variables, live in the sorts `κ̄`, one for each field, which
the sort `κ` bounds, in the context `Γ` of the parameters extended by the fields before them that
are neither recursive nor nested and have no position, where `ā` are the parameters themselves and
`Λ` gives the nestings of the variables, those of the parameters `Π` in which the type is strictly
positive.
A field has a position when a parameter of `Π` has one in its type, a field whose type is an
instance of a type of the block is recursive, and a field whose nesting is that of an instance is
nested.
The fields after a field with a position do not depend on it, as the destructors after a destructor
whose result has a position, so that a field with a position may change with its parameter while
the others stay.
The fields are checked in the signature `Σ`, which the block does not extend, so that the types of
the block occur only in the recursive and the nested fields.
The RFC writes the parameters themselves as the variables `x̄_Δ`, the same under every field.
The Lean carries them as the arguments `ā` of the parameters in the scope of the fields, the
identity renamed under the fields before, since de Bruijn indices shift under each field.
-/
inductive WfFields : Signature → (decl : TypeDeclaration) → Instance decl.sorts decl.grades →
    {Γ : Scope} → Nesting Nat Γ → InstanceArgs decl.levels Γ decl.scope → Context decl.levels Γ →
    {ps : List Parameter} →
    Telescope decl.levels Γ ps → List (Universe decl.levels) → Universe decl.levels → Prop where
  /-- No field.
  RFC: `\mathsf{fields}_\varepsilon` -/
  | nil {sig : Signature} {decl : TypeDeclaration} {ι : Instance decl.sorts decl.grades}
      {Γ : Scope} {ν : Nesting Nat Γ} {as : InstanceArgs decl.levels Γ decl.scope}
      {ctx : Context decl.levels Γ}
      {κ : Universe decl.levels}
      (hctx : WfCtx sig ctx) : WfFields sig decl ι @ν as ctx .nil [] κ
  /-- A first field whose type has no position, of the sort `κ₁`, and the others, in the context
  extended by it.
  RFC: `\mathsf{fields}_{,}` -/
  | cons {sig : Signature} {decl : TypeDeclaration} {ι : Instance decl.sorts decl.grades}
      {Γ : Scope} {ν : Nesting Nat Γ} {as : InstanceArgs decl.levels Γ decl.scope}
      {ctx : Context decl.levels Γ}
      {ps : List Parameter} {q : Grade} {p : Parameter} {A : Term decl.levels Γ}
      {Θ : Telescope decl.levels (.var :: Γ) ps} {κ₁ κ : Universe decl.levels}
      {κs : List (Universe decl.levels)}
      (hn : A.blockNest decl.names = .plain) (hA : HasType sig ctx A (.sort κ₁)) (hκ : κ₁ ≼ κ)
      (hν : A.nest (fun _ => none) @ν = .plain)
      (hΘ : WfFields sig decl ι (Nesting.lift @ν) (as.rename Ren.weaken) (ctx.var A) Θ κs κ)
      (hp : κ₁.quality = .prop → p.usage.mode ≠ .oneOne) :
      WfFields sig decl ι @ν as ctx (.cons q p A Θ) (κ₁ :: κs) κ
  /-- A first field whose type has a position, of the sort `κ₁`, and the others, which do not depend
  on it, in the same context.
  RFC: `\mathsf{fields}_\Pi` -/
  | positioned {sig : Signature} {decl : TypeDeclaration} {ι : Instance decl.sorts decl.grades}
      {Γ : Scope} {ν : Nesting Nat Γ} {as : InstanceArgs decl.levels Γ decl.scope}
      {ctx : Context decl.levels Γ} {ps : List Parameter} {q : Grade} {p : Parameter}
      {A : Term decl.levels Γ} {Θ : Telescope decl.levels Γ ps} {κ₁ κ : Universe decl.levels}
      {κs : List (Universe decl.levels)}
      (hn : A.blockNest decl.names = .plain) (hν : A.nest (fun _ => none) @ν ≠ .plain)
      (hA : HasType sig ctx A (.sort κ₁)) (hκ : κ₁ ≼ κ)
      (hΘ : WfFields sig decl ι @ν as ctx Θ κs κ)
      (hp : κ₁.quality = .prop → p.usage.mode ≠ .oneOne) :
      WfFields sig decl ι @ν as ctx (.cons q p A (Θ.rename Ren.weaken)) (κ₁ :: κs) κ
  /-- A first field that is recursive, a type `D` of the block at the instance of the block, at the
  uniform parameters and at arguments `b̄` of the parameters that vary, typed in the context, of the
  sort `κ` of the block, and the others, which do not depend on it, in the same context.
  RFC: `\mathsf{fields}_{\mathsf{rec}}` -/
  | recursive {sig : Signature} {decl : TypeDeclaration} {ι : Instance decl.sorts decl.grades}
      {Γ : Scope} {ν : Nesting Nat Γ} {as : InstanceArgs decl.levels Γ decl.scope}
      {ctx : Context decl.levels Γ}
      {ps : List Parameter} {q : Grade} {p : Parameter} {D : Name} {Θ : Telescope decl.levels Γ ps}
      {κ : Universe decl.levels} {κs : List (Universe decl.levels)}
      {bs : Args decl.levels Γ decl.varyingParams} (hD : D ∈ decl.names)
      (hbs : HasArgs sig ctx bs (decl.varyingTelescope ι Level.var as))
      (hΘ : WfFields sig decl ι @ν as ctx Θ κs κ)
      (hp : κ.quality = .prop → p.usage.mode ≠ .oneOne) :
      WfFields sig decl ι @ν as ctx
        (.cons q p (decl.blockInstance ι D ((as.uniform decl.varying).withVarying bs))
          (Θ.rename Ren.weaken)) (κ :: κs) κ
  /-- A first field that is nested, a type `A₀` at the abstractions `x̄. D(ā_u, x̄)` of the types
  of the block in place of its type variables `X̄`, one for each type of the block, second-order
  variables over the parameters that vary at the uniform arguments, in each of which `A₀` is
  strictly positive as the type of a nested field, whose head may be an instance of a liftable
  codata type, of the sort `κ₁`, and the others, which do not depend on it, in the same context.
  RFC: `\mathsf{fields}_\lambda` -/
  | nested {sig : Signature} {decl : TypeDeclaration} {ι : Instance decl.sorts decl.grades}
      {Γ : Scope} {ν : Nesting Nat Γ} {as : InstanceArgs decl.levels Γ decl.scope}
      {ctx : Context decl.levels Γ}
      {ps : List Parameter} {q : Grade} {p : Parameter}
      {A₀ : Term decl.levels (Γ.extendBy (.family decl.varyingParams) decl.names.length)}
      {Θ : Telescope decl.levels Γ ps} {κ₁ κ : Universe decl.levels}
      {κs : List (Universe decl.levels)} {νs : List (Nest Name)}
      (hn : (A₀.subst (decl.blockFamilies ι as)).blockNest decl.names = .inst νs)
      (hA₀ : HasType sig
        (ctx.blockVariables (decl.varyingTelescope ι Level.var as) κ decl.names.length) A₀
        (.sort κ₁))
      (hκ : κ₁ ≼ κ) (hq : κ.quality = .type)
      (hpos : ∀ {e : Scope.Entry}
        (z : Var (Scope.extendBy [] (.family decl.varyingParams) decl.names.length) e),
        Term.NestedPositive sig decl (Ren.liftBy _ _ Ren.empty z) A₀)
      (hpre : sig.HasPrelude) (hΘ : WfFields sig decl ι @ν as ctx Θ κs κ)
      (hp : κ₁.quality = .prop → p.usage.mode ≠ .oneOne) :
      WfFields sig decl ι @ν as ctx
        (.cons q p (A₀.subst (decl.blockFamilies ι as)) (Θ.rename Ren.weaken)) (κ₁ :: κs) κ

/--
`Σ; Γ ⊢_{𝒟; Π} d̄ : κ`: the destructors `d̄` of a codata type of the block `decl`, at the instance
`ι` of its sort and grade variables, live in the sort `κ = s_l`, the arguments of each in the sorts
that it records, below the level `l`, whatever the quality `s`, in the context `Γ` of the
parameters extended by the destructors before them that are not recursive and whose results have no
position, where `ā` are the parameters themselves and `Λ` gives the nestings of the variables, those
of the parameters `Π` in which the type is strictly positive.
The result of a destructor has a position when a parameter of `Π` has one in it, at its head or
below instances of declared types, a destructor whose result is an instance of a type of the block
is recursive, and one whose result holds types of the block below declared types that have a map is
nested.
The arguments and the results are checked in the signature `Σ`, which the block does not extend, so
that the types of the block occur only as the results of the recursive destructors, or in those of
the nested destructors, at the second-order variables that stand for them.
The RFC writes the parameters themselves as the variables `x̄_Δ`.
The Lean carries them as the arguments `ā` of the parameters, renamed under the destructors before
and under the arguments, as for the fields.
-/
inductive WfDestructors : Signature → (decl : TypeDeclaration) → Instance decl.sorts decl.grades →
    {Γ : Scope} → {ns : List Name} → Nesting Nat Γ → InstanceArgs decl.levels Γ decl.scope →
    Context decl.levels Γ → Destructors decl.levels Γ ns → Universe decl.levels → Prop where
  /-- No destructor lives in every sort.
  RFC: `\bar d_{\kappa\varepsilon}` -/
  | nil {sig : Signature} {decl : TypeDeclaration} {ι : Instance decl.sorts decl.grades}
      {Γ : Scope} {ν : Nesting Nat Γ} {as : InstanceArgs decl.levels Γ decl.scope}
      {ctx : Context decl.levels Γ} {κ : Universe decl.levels} (hctx : WfCtx sig ctx) :
      WfDestructors sig decl ι @ν as ctx .nil κ
  /-- A first destructor that is neither recursive nor nested and whose result has no position, of
  the sort `κ₁` that it records, and the others, in the context extended by it.
  RFC: `\bar d_{\kappa|}` -/
  | cons {sig : Signature} {decl : TypeDeclaration} {ι : Instance decl.sorts decl.grades}
      {Γ : Scope} {ν : Nesting Nat Γ} {as : InstanceArgs decl.levels Γ decl.scope} {d : Name}
      {ns : List Name} {ps : List Parameter} {ctx : Context decl.levels Γ} {p q ς : Grade}
      {Θ : Telescope decl.levels Γ ps} {κs : List (Universe decl.levels)}
      {B : Term decl.levels (Γ.extend ps.length)}
      {ψ : ResultOwnership Grade ps.length}
      {ds : Destructors decl.levels (.secondOrder ps ψ :: Γ) ns}
      {κ₁ κ : Universe decl.levels} (hn : B.blockNest decl.names = .plain)
      (hν : B.nest (fun _ => none) (Nesting.liftN ps.length @ν) = .plain)
      (hΘ : WfTelescopeSorts sig ctx Θ κs κ.level)
      (hB : HasType sig (ctx.append Θ) B (.sort κ₁)) (hκ : κ₁ ≼ κ)
      (hp : κ₁.quality = .prop → p.mode ≠ .oneOne)
      (hds : WfDestructors sig decl ι (Nesting.lift @ν) (as.rename Ren.weaken)
        (ctx.secondOrder Θ B ψ) ds κ) :
      WfDestructors sig decl ι @ν as ctx (.cons (d := d) p q ς Θ κs B κ₁ ψ ds) κ
  /-- A first destructor that is neither recursive nor nested and whose result has a position, of
  the sort `κ₁` that it records, and the others, which do not depend on it, in the same context.
  RFC: `\bar d_{\kappa\lambda}` -/
  | nested {sig : Signature} {decl : TypeDeclaration} {ι : Instance decl.sorts decl.grades}
      {Γ : Scope} {ν : Nesting Nat Γ} {as : InstanceArgs decl.levels Γ decl.scope} {d : Name}
      {ns : List Name} {ps : List Parameter} {ctx : Context decl.levels Γ} {p q ς : Grade}
      {Θ : Telescope decl.levels Γ ps} {κs : List (Universe decl.levels)}
      {B : Term decl.levels (Γ.extend ps.length)}
      {ψ : ResultOwnership Grade ps.length} {ds : Destructors decl.levels Γ ns}
      {κ₁ κ : Universe decl.levels} (hn : B.blockNest decl.names = .plain)
      (hν : B.nest (fun _ => none) (Nesting.liftN ps.length @ν) ≠ .plain)
      (hΘ : WfTelescopeSorts sig ctx Θ κs κ.level)
      (hB : HasType sig (ctx.append Θ) B (.sort κ₁)) (hκ : κ₁ ≼ κ)
      (hp : κ₁.quality = .prop → p.mode ≠ .oneOne)
      (hds : WfDestructors sig decl ι @ν as ctx ds κ) :
      WfDestructors sig decl ι @ν as ctx (.cons (d := d) p q ς Θ κs B κ₁ ψ (ds.rename Ren.weaken)) κ
  /-- A first destructor that is recursive, whose result is a type `D` of the block at the instance
  of the block, at the uniform parameters and at arguments `b̄` of the parameters that vary, typed
  in the context extended by its telescope, of the sort `κ` of the block that it records, and the
  others, which do not depend on it, in the same context.
  RFC: `\bar d_{\kappa\mathsf{rec}}` -/
  | recursive {sig : Signature} {decl : TypeDeclaration} {ι : Instance decl.sorts decl.grades}
      {Γ : Scope} {ν : Nesting Nat Γ} {as : InstanceArgs decl.levels Γ decl.scope} {d : Name}
      {ns : List Name} {ps : List Parameter} {ctx : Context decl.levels Γ} {p q ς : Grade}
      {Θ : Telescope decl.levels Γ ps} {κs : List (Universe decl.levels)}
      {ψ : ResultOwnership Grade ps.length} {D : Name}
      {ds : Destructors decl.levels Γ ns} {κ : Universe decl.levels}
      {bs : Args decl.levels (Γ.extend ps.length) decl.varyingParams} (hD : D ∈ decl.names)
      (hΘ : WfTelescopeSorts sig ctx Θ κs κ.level)
      (hbs : HasArgs sig (ctx.append Θ) bs
        (decl.varyingTelescope ι Level.var (as.rename (Ren.weakenN ps.length))))
      (hp : κ.quality = .prop → p.mode ≠ .oneOne)
      (hds : WfDestructors sig decl ι @ν as ctx ds κ) :
      WfDestructors sig decl ι @ν as ctx
        (.cons (d := d) p q ς Θ κs (decl.blockInstance ι D
          (((as.rename (Ren.weakenN ps.length)).uniform decl.varying).withVarying bs)) κ ψ
          (ds.rename Ren.weaken)) κ
  /-- A first destructor that is nested, whose result is a type `A₀` at the abstractions
  `x̄. D(ā_u, x̄)` of the types of the block in place of its type variables `X̄`, one for each type
  of the block, second-order variables over the parameters that vary at the uniform arguments, after
  the arguments of the destructor, in each of which `A₀` is strictly positive below declared types
  that have a map, of the sort `κ₁` that it records, and the others, which do not depend on it, in
  the same context, as for a nested field.
  RFC: `\bar d_{\kappa\lambda\mathcal{D}}` -/
  | nestedBlock {sig : Signature} {decl : TypeDeclaration} {ι : Instance decl.sorts decl.grades}
      {Γ : Scope} {ν : Nesting Nat Γ} {as : InstanceArgs decl.levels Γ decl.scope} {d : Name}
      {ns : List Name} {ps : List Parameter} {ctx : Context decl.levels Γ} {p q ς : Grade}
      {Θ : Telescope decl.levels Γ ps} {κs : List (Universe decl.levels)}
      {A₀ : Term decl.levels
        ((Γ.extend ps.length).extendBy (.family decl.varyingParams) decl.names.length)}
      {ψ : ResultOwnership Grade ps.length} {ds : Destructors decl.levels Γ ns}
      {κ₁ κ : Universe decl.levels} {νs : List (Nest Name)}
      (hn : (A₀.subst (decl.blockFamilies ι (as.rename (Ren.weakenN ps.length)))).blockNest
        decl.names = .inst νs)
      (hΘ : WfTelescopeSorts sig ctx Θ κs κ.level)
      (hA₀ : HasType sig
        ((ctx.append Θ).blockVariables
          (decl.varyingTelescope ι Level.var (as.rename (Ren.weakenN ps.length))) κ
          decl.names.length) A₀ (.sort κ₁))
      (hκ : κ₁ ≼ κ) (hq : κ.quality = .type)
      (hpos : ∀ {e : Scope.Entry}
        (z : Var (Scope.extendBy [] (.family decl.varyingParams) decl.names.length) e),
        Term.Positive (sig.MapsIn decl) (Ren.liftBy _ _ Ren.empty z) A₀)
      (hpre : sig.HasPrelude) (hp : κ₁.quality = .prop → p.mode ≠ .oneOne)
      (hds : WfDestructors sig decl ι @ν as ctx ds κ) :
      WfDestructors sig decl ι @ν as ctx
        (.cons (d := d) p q ς Θ κs
          (A₀.subst (decl.blockFamilies ι (as.rename (Ren.weakenN ps.length)))) κ₁ ψ
          (ds.rename Ren.weaken)) κ

/--
`Σ ⊢ 𝒟`: the type declaration is well formed.
No entry of the signature introduces the name of one of its types, so that an instance of a type of
this name is an instance of the block.
The strict positivity reads the parameters that the types of the block itself declare, for its
recursive fields and destructors.
It also reads those at which a type of the signature has a map.
The parameters in which a type is strictly positive are uniform, since a lifting gives a motive to a
parameter at the instance of the type, which a parameter that varies does not have.
The levels of a block of codata types are bounded, as the existence of its liftings asks, while a
data type has no lifting.
The destructors of a block of codata types are also uniform over the instances of the block, which
the RFC does not ask, since a declaration there is one expression over its variables.
-/
inductive WfTypeDeclaration : Signature → TypeDeclaration → Prop where
  /-- A block of data types.
  RFC: `\mathsf{data}` -/
  | data {sig : Signature} {decl : TypeDeclaration} {Ts : List (DataType decl.sorts decl.grades
      decl.levels decl.scope)} (hb : decl.body = .data Ts)
      (hadm : ∃ ι, decl.constraint ι) (hΔ : ∀ ι, decl.constraint ι → WfCtx sig (decl.params ι))
      (hΘ : ∀ ι, decl.constraint ι → ∀ T ∈ decl.dataTypes, ∀ c ∈ T.constructors,
        WfFields sig decl ι (Nesting.ofPositive T.positive) (.identity decl.scope) (decl.params ι)
          (c.fields ι) (c.fieldSorts ι) (decl.sort ι))
      (hp : ∀ ι, decl.constraint ι → ∀ T ∈ decl.dataTypes, ∀ {e : Scope.Entry}
        (x : Var decl.scope e), T.positive x.level → ∀ c ∈ T.constructors,
          (c.fields ι).Positive (sig.MapsIn decl) x)
      (hc : ∀ T ∈ decl.dataTypes, (T.constructors.map (·.name)).Nodup)
      (fresh : ∀ e ∈ sig, ∀ D ∈ decl.names, D ∉ e.names)
      (hu : ∀ T ∈ decl.dataTypes, ∀ i < decl.scope.length, T.positive i →
        i + decl.varying < decl.scope.length) :
      WfTypeDeclaration sig decl
  /-- A block of codata types.
  RFC: `\mathsf{codata}` -/
  | codata {sig : Signature} {decl : TypeDeclaration} {Ts : List (CodataType decl.sorts
      decl.grades decl.levels decl.scope)} (hb : decl.body = .codata Ts)
      (hadm : ∃ ι, decl.constraint ι) (hΔ : ∀ ι, decl.constraint ι → WfCtx sig (decl.params ι))
      (hd : ∀ ι, decl.constraint ι → ∀ T ∈ decl.codataTypes,
        WfDestructors sig decl ι (Nesting.ofPositive T.positive) (.identity decl.scope)
          (decl.params ι) (T.body ι) (decl.sort ι))
      (hp : ∀ ι, decl.constraint ι → ∀ T ∈ decl.codataTypes, ∀ {e : Scope.Entry}
        (x : Var decl.scope e), T.positive x.level →
          (T.body ι).Positive (sig.MapsIn decl) x)
      (hc : ∀ T ∈ decl.codataTypes, T.destructors.Nodup)
      (fresh : ∀ e ∈ sig, ∀ D ∈ decl.names, D ∉ e.names)
      (hu : ∀ T ∈ decl.codataTypes, ∀ i < decl.scope.length, T.positive i →
        i + decl.varying < decl.scope.length)
      (hl : decl.LevelsBounded sig) (huniform : decl.UniformDestructors) :
      WfTypeDeclaration sig decl

end

/-- A telescope whose types live in sorts of levels below `l` lives in the universe of the level
`l`, since a universe bounds the sorts of both qualities. -/
theorem WfTelescopeSorts.wfTelescope {sig : Signature} {k : Nat} :
    {Γ : Scope} → {ps : List Parameter} → {ctx : Context k Γ} → {Θ : Telescope k Γ ps} →
      {κs : List (Universe k)} → {l : Level k} → WfTelescopeSorts sig ctx Θ κs l →
      WfTelescope sig ctx Θ ⟨.type, l⟩
  | _, _, _, _, _, _, .nil hctx => .nil hctx
  | _, _, _, _, _, _, .cons hA hl hΘ hp => .cons hA ⟨nofun, hl⟩ hΘ.wfTelescope hp

end Sic.Core
