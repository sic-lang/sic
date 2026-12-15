module

public import Sic.Core.Coinduction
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
  /-- A constant definition, whose name is fresh.
  RFC: `\mathsf{sig}_{\mathsf{def}}` -/
  | constantDefinition {sig : Signature} {d : ConstantDefinition}
      (h : WfConstantDefinition sig d)
      (fresh : ∀ e ∈ sig, d.name ∉ e.names) : WfSig (.constantDefinition d :: sig)
  /-- A constant declaration, whose name is fresh.
  RFC: `\mathsf{sig}_{\mathsf{decl}}` -/
  | constantDeclaration {sig : Signature} {c : ConstantDeclaration}
      (h : WfConstantDeclaration sig c)
      (fresh : ∀ e ∈ sig, c.name ∉ e.names) : WfSig (.constantDeclaration c :: sig)
  /-- A type declaration, whose names of types are distinct, and none of them the name of a lifting.
  RFC: `\mathsf{sig}_{\mathsf{data}}`
  RFC: `\mathsf{sig}_{\mathsf{codata}}` -/
  | typeDeclaration {sig : Signature} {decl : TypeDeclaration}
      (h : WfTypeDeclaration sig decl) (hn : decl.names.Nodup)
      (hL : ∀ F S, Lifting.name F S ∉ decl.names) :
      WfSig (.typeDeclaration decl :: sig)
  /-- The lifting of a codata type of a block of the signature, with the destructors of this type
  lifted.
  RFC: `\mathsf{sig}_{\mathsf{lift}}` -/
  | lifting {sig : Signature} {decl : TypeDeclaration} {F : Name} {S : List Nat} {ns : List Name}
      {body : decl.LiftingBody S ns}
      (h : WfTypeDeclaration sig (decl.lifting F S ns body)) (hd : .typeDeclaration decl ∈ sig)
      (hl : decl.Lifts sig F S body) :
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
      (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl : ls.length = decl.levels)
      (hadm : decl.constraint hqp.inst)
      (has : HasInstanceArgs sig ctx as
        ((decl.params hqp.inst).substLevels (ls.getFin hl))) :
      HasType sig ctx (.inst D qs ls ps as)
        (.sort ((decl.sort hqp.inst).substLevels (ls.getFin hl)))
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
        {κΘs : Nat → List (Universe k)}
      (h : sig.HasCodataType D decl T)
      (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl : ls.length = decl.levels)
      (hadm : decl.constraint hqp.inst)
      (hpre : (∃ (i j : Nat) (T' : CodataType decl.sorts decl.grades decl.levels decl.scope)
          (d : Name) (p q ς : Grade) (ps₁ : List Parameter) (Ξ : Scope)
          (Θ : Telescope decl.levels Ξ ps₁) (B : Term decl.levels (Ξ.extend ps₁.length))
          (ψ : ResultOwnership Grade ps₁.length) (hd : (T'.body hqp.inst).Pos d p q ς Ξ Θ B ψ),
        decl.codataCases[i]? = some (j, T', d) ∧
          hd.coindTelescope (ls.getFin hl) T'.name qs ls ps
            (as.boundVarying decl.varying) (.succ .zero) ≠
            hd.coindTelescope (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying) .zero)
              → sig.HasPrelude)
      (has : HasInstanceArgs sig ctx as
        ((decl.params hqp.inst).substLevels (ls.getFin hl)))
      (hh : decl.codataTypes[h']? = some T) (hA : As.get h' = some A)
      (hAl : As.length = decl.codataTypes.length)
      (hAt : ∀ j T' A', decl.codataTypes[j]? = some T' → As.get j = some A' →
        HasType sig (((ctx.append (decl.varyingTelescope hqp.inst (ls.getFin hl) as)).var
            (.inst T'.name qs ls ps (as.boundVarying decl.varying))).var
          ((Term.inst T'.name qs ls ps (as.boundVarying decl.varying)).rename Ren.weaken)) A'
            (.sort ⟨.prop, l'⟩))
      (ht₁ : HasType sig ctx t₁ (.inst D qs ls ps as))
      (ht₂ : HasType sig ctx t₂ (.inst D qs ls ps as))
      (ht : HasType sig ctx t (A.relationAt (as.varying decl.varying) t₁ t₂))
      (hΘt : ∀ (i j : Nat) (T' : CodataType decl.sorts decl.grades decl.levels decl.scope)
          (d : Name) (p q ς : Grade) (ps₁ : List Parameter) (Ξ : Scope)
          (Θ : Telescope decl.levels Ξ ps₁) (B : Term decl.levels (Ξ.extend ps₁.length))
          (ψ : ResultOwnership Grade ps₁.length),
        decl.codataCases[i]? = some (j, T', d) →
        (hd : (T'.body hqp.inst).Pos d p q ς Ξ Θ B ψ) →
        hd.coindTelescope (ls.getFin hl) T'.name qs ls ps
          (as.boundVarying decl.varying) (.succ .zero) ≠
          hd.coindTelescope (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying) .zero →
        WfTelescopeSorts sig (((ctx.append (decl.varyingTelescope hqp.inst (ls.getFin hl) as)).var
            (.inst T'.name qs ls ps (as.boundVarying decl.varying))).var
            ((Term.inst T'.name qs ls ps (as.boundVarying decl.varying)).rename Ren.weaken))
          (hd.coindTelescope (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying)
            (.succ .zero)) (κΘs i)
          (Telescope.packLevel (κΘs i) .zero))
      (hgl : gs.length = decl.codataCases.length)
      (hgs : ∀ (i j : Nat) (T' : CodataType decl.sorts decl.grades decl.levels decl.scope)
          (d : Name) (p q ς : Grade) (ps₁ : List Parameter) (Ξ : Scope)
          (Θ : Telescope decl.levels Ξ ps₁) (B : Term decl.levels (Ξ.extend ps₁.length))
          (ψ : ResultOwnership Grade ps₁.length)
            (A' : Term k ((Γ.extend decl.varyingParams.length).extend 2))
          (cb : CoindBranch k (Γ.extend decl.varyingParams.length) ps₁.length),
        decl.codataCases[i]? = some (j, T', d) → As.get j = some A' →
        (hd : (T'.body hqp.inst).Pos d p q ς Ξ Θ B ψ) →
        CoindBranch.Of ((((ctx.append (decl.varyingTelescope hqp.inst (ls.getFin hl) as)).var
            (.inst T'.name qs ls ps (as.boundVarying decl.varying))).var
            ((Term.inst T'.name qs ls ps (as.boundVarying decl.varying)).rename Ren.weaken)).var A')
          (hd.coindTelescope (ls.getFin hl) T'.name qs ls ps
            (as.boundVarying decl.varying) (.succ .zero))
          (hd.coindTelescope (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying)
            .zero) (κΘs i) cb →
        (hd.coindResult (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying)
          (.succ .zero)).rename cb.emb₁ =
          (hd.coindResult (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying)
            .zero).rename cb.emb₂ →
        ∃ g, gs.get i = some ⟨decl.varyingParams.length, 3, cb.arity, g⟩)
      (hgsB : ∀ (i j : Nat) (T' : CodataType decl.sorts decl.grades decl.levels decl.scope)
          (d : Name) (p q ς : Grade) (ps₁ : List Parameter) (Ξ : Scope)
          (Θ : Telescope decl.levels Ξ ps₁) (B : Term decl.levels (Ξ.extend ps₁.length))
          (ψ : ResultOwnership Grade ps₁.length)
            (A' : Term k ((Γ.extend decl.varyingParams.length).extend 2))
          (cb : CoindBranch k (Γ.extend decl.varyingParams.length) ps₁.length),
        decl.codataCases[i]? = some (j, T', d) → As.get j = some A' →
        (hd : (T'.body hqp.inst).Pos d p q ς Ξ Θ B ψ) →
        CoindBranch.Of ((((ctx.append (decl.varyingTelescope hqp.inst (ls.getFin hl) as)).var
            (.inst T'.name qs ls ps (as.boundVarying decl.varying))).var
            ((Term.inst T'.name qs ls ps (as.boundVarying decl.varying)).rename Ren.weaken)).var A')
          (hd.coindTelescope (ls.getFin hl) T'.name qs ls ps
            (as.boundVarying decl.varying) (.succ .zero))
          (hd.coindTelescope (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying)
            .zero) (κΘs i) cb →
        (hd.coindResult (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying)
          (.succ .zero)).rename cb.emb₁ ≠
          (hd.coindResult (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying)
            .zero).rename cb.emb₂ →
        ∃ g, gs.get i = some ⟨decl.varyingParams.length, 3, 1 + cb.arity, g⟩)
      (hBt : ∀ (i j : Nat) (T' : CodataType decl.sorts decl.grades decl.levels decl.scope)
          (d : Name) (p q ς : Grade) (ps₁ : List Parameter) (Ξ : Scope)
          (Θ : Telescope decl.levels Ξ ps₁) (B : Term decl.levels (Ξ.extend ps₁.length))
          (ψ : ResultOwnership Grade ps₁.length)
            (A' : Term k ((Γ.extend decl.varyingParams.length).extend 2))
          (cb : CoindBranch k (Γ.extend decl.varyingParams.length) ps₁.length),
        decl.codataCases[i]? = some (j, T', d) → As.get j = some A' →
        (hd : (T'.body hqp.inst).Pos d p q ς Ξ Θ B ψ) →
        CoindBranch.Of ((((ctx.append (decl.varyingTelescope hqp.inst (ls.getFin hl) as)).var
            (.inst T'.name qs ls ps (as.boundVarying decl.varying))).var
            ((Term.inst T'.name qs ls ps (as.boundVarying decl.varying)).rename Ren.weaken)).var A')
          (hd.coindTelescope (ls.getFin hl) T'.name qs ls ps
            (as.boundVarying decl.varying) (.succ .zero))
          (hd.coindTelescope (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying)
            .zero) (κΘs i) cb →
        B.blockName decl.names = none →
        HasType sig cb.ctx
          ((hd.coindResult (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying)
            (.succ .zero)).rename cb.emb₁)
          (.sort (κs i)))
      (hBt₂ : ∀ (i j : Nat) (T' : CodataType decl.sorts decl.grades decl.levels decl.scope)
          (d : Name) (p q ς : Grade) (ps₁ : List Parameter) (Ξ : Scope)
          (Θ : Telescope decl.levels Ξ ps₁) (B : Term decl.levels (Ξ.extend ps₁.length))
          (ψ : ResultOwnership Grade ps₁.length)
            (A' : Term k ((Γ.extend decl.varyingParams.length).extend 2))
          (cb : CoindBranch k (Γ.extend decl.varyingParams.length) ps₁.length),
        decl.codataCases[i]? = some (j, T', d) → As.get j = some A' →
        (hd : (T'.body hqp.inst).Pos d p q ς Ξ Θ B ψ) →
        CoindBranch.Of ((((ctx.append (decl.varyingTelescope hqp.inst (ls.getFin hl) as)).var
            (.inst T'.name qs ls ps (as.boundVarying decl.varying))).var
            ((Term.inst T'.name qs ls ps (as.boundVarying decl.varying)).rename Ren.weaken)).var A')
          (hd.coindTelescope (ls.getFin hl) T'.name qs ls ps
            (as.boundVarying decl.varying) (.succ .zero))
          (hd.coindTelescope (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying)
            .zero) (κΘs i) cb →
        B.blockName decl.names = none →
        (hd.coindResult (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying)
          (.succ .zero)).rename cb.emb₁ ≠
          (hd.coindResult (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying)
            .zero).rename cb.emb₂ →
        HasType sig cb.ctx
          ((hd.coindResult (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying)
            .zero).rename cb.emb₂)
          (.sort (κs i)))
      (hgt : ∀ (i j : Nat) (T' : CodataType decl.sorts decl.grades decl.levels decl.scope)
          (d : Name) (p q ς : Grade) (ps₁ : List Parameter) (Ξ : Scope)
          (Θ : Telescope decl.levels Ξ ps₁) (B : Term decl.levels (Ξ.extend ps₁.length))
          (ψ : ResultOwnership Grade ps₁.length)
            (A' : Term k ((Γ.extend decl.varyingParams.length).extend 2))
          (cb : CoindBranch k (Γ.extend decl.varyingParams.length) ps₁.length)
            (g : Term k (((Γ.extend decl.varyingParams.length).extend 3).extend cb.arity)),
        decl.codataCases[i]? = some (j, T', d) → As.get j = some A' →
        (hd : (T'.body hqp.inst).Pos d p q ς Ξ Θ B ψ) →
        CoindBranch.Of ((((ctx.append (decl.varyingTelescope hqp.inst (ls.getFin hl) as)).var
            (.inst T'.name qs ls ps (as.boundVarying decl.varying))).var
            ((Term.inst T'.name qs ls ps (as.boundVarying decl.varying)).rename Ren.weaken)).var A')
          (hd.coindTelescope (ls.getFin hl) T'.name qs ls ps
            (as.boundVarying decl.varying) (.succ .zero))
          (hd.coindTelescope (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying)
            .zero) (κΘs i) cb →
        B.blockName decl.names = none →
        (hd.coindResult (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying)
          (.succ .zero)).rename cb.emb₁ =
          (hd.coindResult (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying)
            .zero).rename cb.emb₂ →
        gs.get i = some ⟨decl.varyingParams.length, 3, cb.arity, g⟩ →
        HasType sig cb.ctx (g.rename cb.ren)
          (cb.obsEq (κs i)
            (hd.coindResult (ls.getFin hl) T'.name qs ls ps
              (as.boundVarying decl.varying) (.succ .zero))
            ((Term.var₀ (.succ .zero) : Term k
              ((Γ.extend decl.varyingParams.length).extend 2)).observation T'.name qs ls ps
              ((as.boundVarying decl.varying).rename (Ren.weakenN 2)) d ps₁)
            ((Term.var₀ .zero : Term k ((Γ.extend decl.varyingParams.length).extend 2)).observation
              T'.name qs ls ps
              ((as.boundVarying decl.varying).rename (Ren.weakenN 2)) d ps₁)))
      (hgtB : ∀ (i j : Nat) (T' : CodataType decl.sorts decl.grades decl.levels decl.scope)
          (d : Name) (p q ς : Grade) (ps₁ : List Parameter) (Ξ : Scope)
          (Θ : Telescope decl.levels Ξ ps₁) (B : Term decl.levels (Ξ.extend ps₁.length))
          (ψ : ResultOwnership Grade ps₁.length)
            (A' : Term k ((Γ.extend decl.varyingParams.length).extend 2))
          (cb : CoindBranch k (Γ.extend decl.varyingParams.length) ps₁.length)
            (g : Term k (((Γ.extend decl.varyingParams.length).extend 3).extend (1 + cb.arity))),
        decl.codataCases[i]? = some (j, T', d) → As.get j = some A' →
        (hd : (T'.body hqp.inst).Pos d p q ς Ξ Θ B ψ) →
        CoindBranch.Of ((((ctx.append (decl.varyingTelescope hqp.inst (ls.getFin hl) as)).var
            (.inst T'.name qs ls ps (as.boundVarying decl.varying))).var
            ((Term.inst T'.name qs ls ps (as.boundVarying decl.varying)).rename Ren.weaken)).var A')
          (hd.coindTelescope (ls.getFin hl) T'.name qs ls ps
            (as.boundVarying decl.varying) (.succ .zero))
          (hd.coindTelescope (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying)
            .zero) (κΘs i) cb →
        B.blockName decl.names = none →
        (hd.coindResult (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying)
          (.succ .zero)).rename cb.emb₁ ≠
          (hd.coindResult (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying)
            .zero).rename cb.emb₂ →
        gs.get i = some ⟨decl.varyingParams.length, 3, 1 + cb.arity, g⟩ →
        HasType sig (cb.ctx.var (cb.resultEq (κs i)
            (hd.coindResult (ls.getFin hl) T'.name qs ls ps
              (as.boundVarying decl.varying) (.succ .zero))
            (hd.coindResult (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying) .zero)))
          (g.rename cb.castRen)
          (cb.castEq (κs i)
            (hd.coindResult (ls.getFin hl) T'.name qs ls ps
              (as.boundVarying decl.varying) (.succ .zero))
            (hd.coindResult (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying) .zero)
            ((Term.var₀ (.succ .zero) : Term k
              ((Γ.extend decl.varyingParams.length).extend 2)).observation T'.name qs ls ps
              ((as.boundVarying decl.varying).rename (Ren.weakenN 2)) d ps₁)
            ((Term.var₀ .zero : Term k ((Γ.extend decl.varyingParams.length).extend 2)).observation
              T'.name qs ls ps
              ((as.boundVarying decl.varying).rename (Ren.weakenN 2)) d ps₁)))
      (hgr : ∀ (i j : Nat) (T' : CodataType decl.sorts decl.grades decl.levels decl.scope)
          (d : Name) (p q ς : Grade) (ps₁ : List Parameter) (Ξ : Scope)
          (Θ : Telescope decl.levels Ξ ps₁) (B : Term decl.levels (Ξ.extend ps₁.length))
          (ψ : ResultOwnership Grade ps₁.length)
            (A' : Term k ((Γ.extend decl.varyingParams.length).extend 2)) (D' : Name) (j' : Nat)
          (A'' : Term k ((Γ.extend decl.varyingParams.length).extend 2))
            (cb : CoindBranch k (Γ.extend decl.varyingParams.length) ps₁.length)
          (qsR : List Quality) (lsR : List (Level k)) (psR : List Grade)
          (asR : InstanceArgs k (((Γ.extend decl.varyingParams.length).extend 2).extend ps₁.length)
            decl.scope) (g : Term k
              (((Γ.extend decl.varyingParams.length).extend 3).extend cb.arity)),
        decl.codataCases[i]? = some (j, T', d) → As.get j = some A' →
        (hd : (T'.body hqp.inst).Pos d p q ς Ξ Θ B ψ) →
        CoindBranch.Of ((((ctx.append (decl.varyingTelescope hqp.inst (ls.getFin hl) as)).var
            (.inst T'.name qs ls ps (as.boundVarying decl.varying))).var
            ((Term.inst T'.name qs ls ps (as.boundVarying decl.varying)).rename Ren.weaken)).var A')
          (hd.coindTelescope (ls.getFin hl) T'.name qs ls ps
            (as.boundVarying decl.varying) (.succ .zero))
          (hd.coindTelescope (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying)
            .zero) (κΘs i) cb →
        B.blockName decl.names = some D' → decl.names.idxOf? D' = some j' →
        As.get j' = some A'' →
          hd.coindResult (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying) .zero =
          .inst D' qsR lsR psR asR →
        (hd.coindResult (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying)
          (.succ .zero)).rename cb.emb₁ =
          (hd.coindResult (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying)
            .zero).rename cb.emb₂ →
        gs.get i = some ⟨decl.varyingParams.length, 3, cb.arity, g⟩ →
        HasType sig cb.ctx (g.rename cb.ren)
          (cb.relAt (Ren.weakenN _) A'' (asR.varying decl.varying)
            ((Term.var₀ (.succ .zero) : Term k
              ((Γ.extend decl.varyingParams.length).extend 2)).observation T'.name qs ls ps
              ((as.boundVarying decl.varying).rename (Ren.weakenN 2)) d ps₁)
            ((Term.var₀ .zero : Term k ((Γ.extend decl.varyingParams.length).extend 2)).observation
              T'.name qs ls ps
              ((as.boundVarying decl.varying).rename (Ren.weakenN 2)) d ps₁)))
      (hgrB : ∀ (i j : Nat) (T' : CodataType decl.sorts decl.grades decl.levels decl.scope)
          (d : Name) (p q ς : Grade) (ps₁ : List Parameter) (Ξ : Scope)
          (Θ : Telescope decl.levels Ξ ps₁) (B : Term decl.levels (Ξ.extend ps₁.length))
          (ψ : ResultOwnership Grade ps₁.length)
            (A' : Term k ((Γ.extend decl.varyingParams.length).extend 2)) (D' : Name) (j' : Nat)
          (A'' : Term k ((Γ.extend decl.varyingParams.length).extend 2))
            (cb : CoindBranch k (Γ.extend decl.varyingParams.length) ps₁.length)
          (qsR : List Quality) (lsR : List (Level k)) (psR : List Grade)
          (asR : InstanceArgs k (((Γ.extend decl.varyingParams.length).extend 2).extend ps₁.length)
            decl.scope) (g : Term k
              (((Γ.extend decl.varyingParams.length).extend 3).extend (1 + cb.arity))),
        decl.codataCases[i]? = some (j, T', d) → As.get j = some A' →
        (hd : (T'.body hqp.inst).Pos d p q ς Ξ Θ B ψ) →
        CoindBranch.Of ((((ctx.append (decl.varyingTelescope hqp.inst (ls.getFin hl) as)).var
            (.inst T'.name qs ls ps (as.boundVarying decl.varying))).var
            ((Term.inst T'.name qs ls ps (as.boundVarying decl.varying)).rename Ren.weaken)).var A')
          (hd.coindTelescope (ls.getFin hl) T'.name qs ls ps
            (as.boundVarying decl.varying) (.succ .zero))
          (hd.coindTelescope (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying)
            .zero) (κΘs i) cb →
        B.blockName decl.names = some D' → decl.names.idxOf? D' = some j' →
        As.get j' = some A'' →
          hd.coindResult (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying) .zero =
          .inst D' qsR lsR psR asR →
        (hd.coindResult (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying)
          (.succ .zero)).rename cb.emb₁ ≠
          (hd.coindResult (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying)
            .zero).rename cb.emb₂ →
        gs.get i = some ⟨decl.varyingParams.length, 3, 1 + cb.arity, g⟩ →
        HasType sig (cb.ctx.var (cb.resultEq ((decl.sort hqp.inst).substLevels (ls.getFin hl))
            (hd.coindResult (ls.getFin hl) T'.name qs ls ps
              (as.boundVarying decl.varying) (.succ .zero))
            (hd.coindResult (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying) .zero)))
          (g.rename cb.castRen)
          (cb.castRel ((decl.sort hqp.inst).substLevels (ls.getFin hl)) (Ren.weakenN _) A''
            (asR.varying decl.varying)
            (hd.coindResult (ls.getFin hl) T'.name qs ls ps
              (as.boundVarying decl.varying) (.succ .zero))
            (hd.coindResult (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying) .zero)
            ((Term.var₀ (.succ .zero) : Term k
              ((Γ.extend decl.varyingParams.length).extend 2)).observation T'.name qs ls ps
              ((as.boundVarying decl.varying).rename (Ren.weakenN 2)) d ps₁)
            ((Term.var₀ .zero : Term k ((Γ.extend decl.varyingParams.length).extend 2)).observation
              T'.name qs ls ps
              ((as.boundVarying decl.varying).rename (Ren.weakenN 2)) d ps₁))) :
      HasType sig ctx (.coind D qs ls ps as t₁ t₂ decl.varyingParams.length As t gs)
        (.equality ((decl.sort hqp.inst).substLevels (ls.getFin hl)).quality
          ((decl.sort hqp.inst).substLevels (ls.getFin hl)).level
          (.inst D qs ls ps as) t₁ t₂)
  /-- A constructor of a data type, applied to arguments of its fields, is a term of the instance
  that it carries.
  RFC: `c` -/
  | ctor {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ} {decl : TypeDeclaration}
      {D : Name} {T : DataType decl.sorts decl.grades decl.levels decl.scope}
      {con : Constructor decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ decl.scope}
      (h : sig.HasDataType D decl T) (hc : con ∈ T.constructors)
      (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl : ls.length = decl.levels)
      (hadm : decl.constraint hqp.inst)
      (has : HasInstanceArgs sig ctx as
        ((decl.params hqp.inst).substLevels (ls.getFin hl)))
      {ts : Args k Γ (con.params hqp.inst)}
      (hts : HasArgs sig ctx ts (con.fieldsAt hqp.inst (ls.getFin hl) as)) :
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
      (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
      (hl : ls.length = decl.levels)
      (hadm : decl.constraint hqp.inst)
      (has : HasInstanceArgs sig ctx as
        ((decl.params hqp.inst).substLevels (ls.getFin hl)))
      (ht : HasType sig ctx t (.inst D qs ls ps as)) (hh : decl.dataTypes[h']? = some T)
      (hC : Cs.get h' = some ⟨decl.varyingParams.length, C⟩)
        (hCl : Cs.length = decl.dataTypes.length)
      (hCs : ∀ j T', decl.dataTypes[j]? = some T' → ∃ C', Cs.get j =
        some ⟨decl.varyingParams.length, C'⟩)
      (hCt : ∀ j T' C', decl.dataTypes[j]? = some T' → Cs.get j =
        some ⟨decl.varyingParams.length, C'⟩ →
        HasType sig
          ((ctx.append (decl.varyingTelescope hqp.inst (ls.getFin hl) as)).var
            (.inst T'.name qs ls ps (as.boundVarying decl.varying))) C' (.sort κ))
      (hul : us.length = decl.cases.length)
      (hus : ∀ i j T' con, decl.cases[i]? = some (j, T', con) →
        ∃ u, us.get i = some ⟨decl.varyingParams.length, (con.params hqp.inst).length,
          (con.nestResultParams hqp.inst decl.names).length, u⟩)
      {Rs : (con : Constructor decl.sorts decl.grades decl.levels decl.scope) →
        Telescope k ((Γ.extend decl.varyingParams.length).extend (con.params hqp.inst).length)
          (con.nestResultParams hqp.inst decl.names)}
      (hRs : ∀ (i : Nat) j T' con, decl.cases[i]? = some (j, T', con) →
        ∃ πs, Constructor.ResultTypes sig ⟨κ.quality, r, ς⟩ con hqp.inst decl.names
          (ls.getFin hl) (as.boundVarying decl.varying)
          (decl.motivesLifting hqp.inst qs ls ps hl as κ.level χ Cs) (Rs con) πs)
      (hut : ∀ i j T' con C' u, decl.cases[i]? = some (j, T', con) → Cs.get j =
        some ⟨decl.varyingParams.length, C'⟩ →
        us.get i = some
          ⟨decl.varyingParams.length, (con.params hqp.inst).length,
            (con.nestResultParams hqp.inst decl.names).length, u⟩ →
        HasType sig (((ctx.append (decl.varyingTelescope hqp.inst (ls.getFin hl) as)).append
            (con.fieldsAt hqp.inst (ls.getFin hl) (as.boundVarying decl.varying))).append (Rs con))
          u ((C'.atCtor T'.name qs ls ps (as.boundVarying decl.varying) con.name
            (con.params hqp.inst)).rename
            (Ren.weakenN _)))
      (hκ : (decl.sort hqp.inst).quality = .prop → decl.cases ≠ [] →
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
      (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl : ls.length = decl.levels)
      (hadm : decl.constraint hqp.inst)
      (hd : (T.body hqp.inst).Pos d p q ς Ξ Θ B ψ)
      (has : HasInstanceArgs sig ctx as
        ((decl.params hqp.inst).substLevels (ls.getFin hl)))
      (ht : HasType sig ctx t (.inst D qs ls ps as))
      (hbs : HasArgs sig ctx bs ((Θ.substLevels (ls.getFin hl)).subst
        (hd.obsSubstOf D qs ls ps as t))) :
      HasType sig ctx (.obs D qs ls ps as t d bs.terms)
        (((B.substLevels (ls.getFin hl)).subst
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
      (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl : ls.length = decl.levels)
      (hadm : decl.constraint hqp.inst)
      (hpre : decl.HasPositions hqp.inst → sig.HasPrelude)
      (hlev : decl.HasNested hqp.inst →
        Ss.LevelsLe ((decl.sort hqp.inst).substLevels (ls.getFin hl)).level)
      (has : HasInstanceArgs sig ctx as
        ((decl.params hqp.inst).substLevels (ls.getFin hl)))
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
        WfTelescopeSorts sig (ctx.append (decl.varyingTelescope hqp.inst (ls.getFin hl) as)) S'
          (Ss.sorts j) (Telescope.packLevel (Ss.sorts j) .zero))
      (hgl : gs.length = decl.codataCases.length)
      (hgs : ∀ i j T' d (ps'' : List Parameter)
        (S' : Telescope k (Γ.extend decl.varyingParams.length) ps''),
        decl.codataCases[i]? = some (j, T', d) → Ss.get j =
          some ⟨decl.varyingParams.length, ps'', S'⟩ →
        ∀ (p q ς : Grade) (ps₁ : List Parameter) (Ξ : Scope) (Θ : Telescope decl.levels Ξ ps₁)
          (B : Term decl.levels (Ξ.extend ps₁.length)) (ψ : ResultOwnership Grade ps₁.length),
        (T'.body hqp.inst).Pos d p q ς Ξ Θ B ψ →
        ∃ g, gs.get i = some ⟨decl.varyingParams.length, ps''.length, ps₁.length, g⟩)
      (hgt : ∀ i j T' d (ps'' : List Parameter)
        (S' : Telescope k (Γ.extend decl.varyingParams.length) ps'') (p q ς : Grade)
        (ps₁ : List Parameter) (Ξ : Scope) (Θ : Telescope decl.levels Ξ ps₁)
        (B : Term decl.levels (Ξ.extend ps₁.length)) (ψ : ResultOwnership Grade ps₁.length)
        (g : Term k (((Γ.extend decl.varyingParams.length).extend ps''.length).extend ps₁.length)),
        decl.codataCases[i]? = some (j, T', d) → Ss.get j =
          some ⟨decl.varyingParams.length, ps'', S'⟩ →
        (hd : (T'.body hqp.inst).Pos d p q ς Ξ Θ B ψ) →
        gs.get i = some ⟨decl.varyingParams.length, ps''.length, ps₁.length, g⟩ →
        HasType sig (((ctx.append (decl.varyingTelescope hqp.inst (ls.getFin hl) as)).append
          S').append ((Θ.substLevels (ls.getFin hl)).subst
          (hd.obsSubstOf T'.name qs ls ps
            ((as.boundVarying decl.varying).rename (Ren.weakenN ps''.length))
            (Term.corecAt r T'.name qs ls ps (as.boundVarying decl.varying)
              (Ss.rename (Ren.weakenN _)) (gs.rename (Ren.weakenN _)) ps'')))) g
          (Term.branchResult decl.names B
            ((decl.sort hqp.inst).substLevels (ls.getFin hl)) r
            (ψ.constant.getD .unrestrictedUnrestricted)
            (((Ss.rename (Ren.weakenN _)).rename (Ren.weakenN ps''.length)).rename
              (Ren.weakenN ps₁.length))
            ((B.substLevels (ls.getFin hl)).subst (Subst.liftN _
              (hd.obsSubstOf T'.name qs ls ps
                ((as.boundVarying decl.varying).rename (Ren.weakenN ps''.length))
                (Term.corecAt r T'.name qs ls ps (as.boundVarying decl.varying)
              (Ss.rename (Ren.weakenN _)) (gs.rename (Ren.weakenN _)) ps'')))))) :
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
      (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl₁ : ls₁.length = decl.levels)
      (hl₂ : ls₂.length = decl.levels)
      (hadm : decl.constraint hqp.inst)
      (has : EqInstanceArgs sig ctx as₁ as₂
        ((decl.params hqp.inst).substLevels (ls₁.getFin hl₁)))
      (hls : ∀ i, ls₁.getFin hl₁ i ≈ ls₂.getFin hl₂ i) :
      EqTerm sig ctx (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂)
        (.sort ((decl.sort hqp.inst).substLevels (ls₁.getFin hl₁)))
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
  /-- Two applications of the same constructor at equal arguments of its fields are equal.
  RFC: `c_\equiv` -/
  | ctor {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ} {decl : TypeDeclaration}
      {D : Name} {T : DataType decl.sorts decl.grades decl.levels decl.scope}
      {con : Constructor decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls₁ ls₂ : List (Level k)} {ps : List Grade} {as₁ as₂ : InstanceArgs k Γ decl.scope}
      (h : sig.HasDataType D decl T) (hc : con ∈ T.constructors)
      (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl₁ : ls₁.length = decl.levels)
      (hl₂ : ls₂.length = decl.levels)
      (hadm : decl.constraint hqp.inst)
      (has : EqInstanceArgs sig ctx as₁ as₂
        ((decl.params hqp.inst).substLevels (ls₁.getFin hl₁)))
      (hls : ∀ i, ls₁.getFin hl₁ i ≈ ls₂.getFin hl₂ i)
      {ts us : Args k Γ (con.params hqp.inst)}
      (hts : EqArgs sig ctx ts us (con.fieldsAt hqp.inst (ls₁.getFin hl₁) as₁)) :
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
      (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl₁ : ls₁.length = decl.levels)
      (hl₂ : ls₂.length = decl.levels)
      (hadm : decl.constraint hqp.inst)
      (has : EqInstanceArgs sig ctx as₁ as₂
        ((decl.params hqp.inst).substLevels (ls₁.getFin hl₁)))
      (hls : ∀ i, ls₁.getFin hl₁ i ≈ ls₂.getFin hl₂ i)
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
        EqTerm sig
          ((ctx.append (decl.varyingTelescope hqp.inst (ls₁.getFin hl₁) as₁)).var
            (.inst T'.name qs ls₁ ps (as₁.boundVarying decl.varying))) C₁' C₂' (.sort κ))
      (hul₁ : us₁.length = decl.cases.length) (hul₂ : us₂.length = decl.cases.length)
      (hus₁ : ∀ i j T' con, decl.cases[i]? = some (j, T', con) →
        ∃ u, us₁.get i = some ⟨decl.varyingParams.length, (con.params hqp.inst).length,
          (con.nestResultParams hqp.inst decl.names).length, u⟩)
      (hus₂ : ∀ i j T' con, decl.cases[i]? = some (j, T', con) →
        ∃ u, us₂.get i = some ⟨decl.varyingParams.length, (con.params hqp.inst).length,
          (con.nestResultParams hqp.inst decl.names).length, u⟩)
      (hes : us₁.grades = us₂.grades)
      {Rs₁ Rs₂ : (con : Constructor decl.sorts decl.grades decl.levels decl.scope) →
        Telescope k ((Γ.extend decl.varyingParams.length).extend (con.params hqp.inst).length)
          (con.nestResultParams hqp.inst decl.names)}
      (hRs₁ : ∀ (i : Nat) j T' con, decl.cases[i]? = some (j, T', con) →
        ∃ πs, Constructor.ResultTypes sig ⟨κ.quality, r, ς⟩ con hqp.inst decl.names
          (ls₁.getFin hl₁) (as₁.boundVarying decl.varying)
          (decl.motivesLifting hqp.inst qs ls₁ ps hl₁ as₁ κ.level χ Cs₁)
          (Rs₁ con) πs)
      (hRs₂ : ∀ (i : Nat) j T' con, decl.cases[i]? = some (j, T', con) →
        ∃ πs, Constructor.ResultTypes sig ⟨κ.quality, r, ς⟩ con hqp.inst decl.names
          (ls₂.getFin hl₂) (as₂.boundVarying decl.varying)
          (decl.motivesLifting hqp.inst qs ls₂ ps hl₂ as₂ κ.level χ Cs₂)
          (Rs₂ con) πs)
      (hut : ∀ i j T' con C' u₁ u₂, decl.cases[i]? = some (j, T', con) → Cs₁.get j =
        some ⟨decl.varyingParams.length, C'⟩ →
        us₁.get i = some
          ⟨decl.varyingParams.length, (con.params hqp.inst).length,
            (con.nestResultParams hqp.inst decl.names).length, u₁⟩ →
        us₂.get i = some
          ⟨decl.varyingParams.length, (con.params hqp.inst).length,
            (con.nestResultParams hqp.inst decl.names).length, u₂⟩ →
        EqTerm sig
          (((ctx.append (decl.varyingTelescope hqp.inst (ls₁.getFin hl₁) as₁)).append
            (con.fieldsAt hqp.inst (ls₁.getFin hl₁)
              (as₁.boundVarying decl.varying))).append (Rs₁ con)) u₁
          u₂
          ((C'.atCtor T'.name qs ls₁ ps (as₁.boundVarying decl.varying) con.name
            (con.params hqp.inst)).rename
            (Ren.weakenN _)))
      (hκ : (decl.sort hqp.inst).quality = .prop → decl.cases ≠ [] →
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
      (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl₁ : ls₁.length = decl.levels)
      (hl₂ : ls₂.length = decl.levels)
      (hadm : decl.constraint hqp.inst)
      (hd : (T.body hqp.inst).Pos d p q ς Ξ Θ B ψ)
      (has : EqInstanceArgs sig ctx as₁ as₂
        ((decl.params hqp.inst).substLevels (ls₁.getFin hl₁)))
      (hls : ∀ i, ls₁.getFin hl₁ i ≈ ls₂.getFin hl₂ i)
      (ht : EqTerm sig ctx t₁ t₂ (.inst D qs ls₁ ps as₁))
      (hbs : EqArgs sig ctx bs₁ bs₂ ((Θ.substLevels (ls₁.getFin hl₁)).subst
        (hd.obsSubstOf D qs ls₁ ps as₁ t₁))) :
      EqTerm sig ctx (.obs D qs ls₁ ps as₁ t₁ d bs₁.terms) (.obs D qs ls₂ ps as₂ t₂ d bs₂.terms)
        (((B.substLevels (ls₁.getFin hl₁)).subst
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
      (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl₁ : ls₁.length = decl.levels)
      (hl₂ : ls₂.length = decl.levels)
      (hadm : decl.constraint hqp.inst)
      (hpre : decl.HasPositions hqp.inst → sig.HasPrelude)
      (hlev : decl.HasNested hqp.inst →
        Ss₁.LevelsLe ((decl.sort hqp.inst).substLevels (ls₁.getFin hl₁)).level)
      (has : EqInstanceArgs sig ctx as₁ as₂
        ((decl.params hqp.inst).substLevels (ls₁.getFin hl₁)))
      (hls : ∀ i, ls₁.getFin hl₁ i ≈ ls₂.getFin hl₂ i)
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
        WfTelescopeSorts sig (ctx.append (decl.varyingTelescope hqp.inst (ls₁.getFin hl₁) as₁)) S₁'
          (Ss₁.sorts j) (Telescope.packLevel (Ss₁.sorts j) .zero))
      (hSe : ∀ j T' (ps'' : List Parameter)
        (S₁' S₂' : Telescope k (Γ.extend decl.varyingParams.length) ps''),
        decl.codataTypes[j]? = some T' → Ss₁.get j = some ⟨decl.varyingParams.length, ps'', S₁'⟩ →
        Ss₂.get j = some ⟨decl.varyingParams.length, ps'', S₂'⟩ →
        EqTelescope sig (ctx.append (decl.varyingTelescope hqp.inst (ls₁.getFin hl₁) as₁)) S₁' S₂'
          ⟨.type, Telescope.packLevel (Ss₁.sorts j) .zero⟩)
      (hgl₁ : gs₁.length = decl.codataCases.length) (hgl₂ : gs₂.length = decl.codataCases.length)
      (hgs : ∀ i j T' d (ps'' : List Parameter)
        (S₁' : Telescope k (Γ.extend decl.varyingParams.length) ps''),
        decl.codataCases[i]? = some (j, T', d) → Ss₁.get j =
          some ⟨decl.varyingParams.length, ps'', S₁'⟩ →
        ∀ (p q ς : Grade) (ps₁ : List Parameter) (Ξ : Scope) (Θ : Telescope decl.levels Ξ ps₁)
          (B : Term decl.levels (Ξ.extend ps₁.length)) (ψ : ResultOwnership Grade ps₁.length),
        (T'.body hqp.inst).Pos d p q ς Ξ Θ B ψ →
        ∃ g₁ g₂, gs₁.get i = some ⟨decl.varyingParams.length, ps''.length, ps₁.length, g₁⟩ ∧
          gs₂.get i = some ⟨decl.varyingParams.length, ps''.length, ps₁.length, g₂⟩)
      (hgt : ∀ i j T' d (ps'' : List Parameter)
        (S₁' : Telescope k (Γ.extend decl.varyingParams.length) ps'') (p q ς : Grade)
        (ps₁ : List Parameter) (Ξ : Scope) (Θ : Telescope decl.levels Ξ ps₁)
        (B : Term decl.levels (Ξ.extend ps₁.length)) (ψ : ResultOwnership Grade ps₁.length)
        (g₁ g₂ : Term k (((Γ.extend decl.varyingParams.length).extend
          ps''.length).extend ps₁.length)),
        decl.codataCases[i]? = some (j, T', d) → Ss₁.get j =
          some ⟨decl.varyingParams.length, ps'', S₁'⟩ →
        (hd : (T'.body hqp.inst).Pos d p q ς Ξ Θ B ψ) →
        gs₁.get i = some ⟨decl.varyingParams.length, ps''.length, ps₁.length, g₁⟩ →
        gs₂.get i = some ⟨decl.varyingParams.length, ps''.length, ps₁.length, g₂⟩ →
        EqTerm sig (((ctx.append (decl.varyingTelescope hqp.inst (ls₁.getFin hl₁) as₁)).append
          S₁').append ((Θ.substLevels (ls₁.getFin hl₁)).subst
          (hd.obsSubstOf T'.name qs ls₁ ps
            ((as₁.boundVarying decl.varying).rename (Ren.weakenN ps''.length))
            (Term.corecAt r T'.name qs ls₁ ps (as₁.boundVarying decl.varying)
              (Ss₁.rename (Ren.weakenN _)) (gs₁.rename (Ren.weakenN _)) ps'')))) g₁ g₂
          (Term.branchResult decl.names B
            ((decl.sort hqp.inst).substLevels (ls₁.getFin hl₁)) r
            (ψ.constant.getD .unrestrictedUnrestricted)
            (((Ss₁.rename (Ren.weakenN _)).rename (Ren.weakenN ps''.length)).rename
              (Ren.weakenN ps₁.length))
            ((B.substLevels (ls₁.getFin hl₁)).subst (Subst.liftN _
              (hd.obsSubstOf T'.name qs ls₁ ps
                ((as₁.boundVarying decl.varying).rename (Ren.weakenN ps''.length))
                (Term.corecAt r T'.name qs ls₁ ps (as₁.boundVarying decl.varying)
              (Ss₁.rename (Ren.weakenN _)) (gs₁.rename (Ren.weakenN _)) ps'')))))) :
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
      (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl : ls.length = decl.levels)
      (hadm : decl.constraint hqp.inst)
      {u : Term k (((Γ.extend decl.varyingParams.length).extend (con.params hqp.inst).length).extend
        (con.nestResultParams hqp.inst decl.names).length)}
      (has : HasInstanceArgs sig ctx as
        ((decl.params hqp.inst).substLevels (ls.getFin hl)))
      {ts : Args k Γ (con.params hqp.inst)}
      (hts : HasArgs sig ctx ts (con.fieldsAt hqp.inst (ls.getFin hl) as))
      (hi : decl.cases[i]? = some (j, T, con)) (hC : Cs.get j = some ⟨decl.varyingParams.length, C⟩)
      (hu : us.get i = some ⟨decl.varyingParams.length, (con.params hqp.inst).length,
        (con.nestResultParams hqp.inst decl.names).length, u⟩)
      {rs : Args k Γ (con.nestResultParams hqp.inst decl.names)}
      (hrs : Constructor.ResultTerms sig ⟨κ.quality, r, ς⟩ con hqp.inst decl.names
        (ls.getFin hl) as
        (Lifting.ofMotives decl.names qs ls ps (decl.varyingTelescope hqp.inst (ls.getFin hl) as)
          as κ.level χ Cs)
        (Term.recursorAt r ς χ qs ls ps as κ Cs us) ts rs)
      (hCl : Cs.length = decl.dataTypes.length)
      (hCs : ∀ j T', decl.dataTypes[j]? = some T' → ∃ C', Cs.get j =
        some ⟨decl.varyingParams.length, C'⟩)
      (hCt : ∀ j T' C', decl.dataTypes[j]? = some T' → Cs.get j =
        some ⟨decl.varyingParams.length, C'⟩ →
        HasType sig
          ((ctx.append (decl.varyingTelescope hqp.inst (ls.getFin hl) as)).var
            (.inst T'.name qs ls ps (as.boundVarying decl.varying))) C' (.sort κ))
      (hul : us.length = decl.cases.length)
      (hus : ∀ i j T' con, decl.cases[i]? = some (j, T', con) →
        ∃ u, us.get i = some ⟨decl.varyingParams.length, (con.params hqp.inst).length,
          (con.nestResultParams hqp.inst decl.names).length, u⟩)
      {Rs : (con : Constructor decl.sorts decl.grades decl.levels decl.scope) →
        Telescope k ((Γ.extend decl.varyingParams.length).extend (con.params hqp.inst).length)
          (con.nestResultParams hqp.inst decl.names)}
      (hRs : ∀ (i : Nat) j T' con, decl.cases[i]? = some (j, T', con) →
        ∃ πs, Constructor.ResultTypes sig ⟨κ.quality, r, ς⟩ con hqp.inst decl.names
          (ls.getFin hl) (as.boundVarying decl.varying)
          (decl.motivesLifting hqp.inst qs ls ps hl as κ.level χ Cs) (Rs con) πs)
      (hut : ∀ i j T' con C' u, decl.cases[i]? = some (j, T', con) → Cs.get j =
        some ⟨decl.varyingParams.length, C'⟩ →
        us.get i = some
          ⟨decl.varyingParams.length, (con.params hqp.inst).length,
            (con.nestResultParams hqp.inst decl.names).length, u⟩ →
        HasType sig (((ctx.append (decl.varyingTelescope hqp.inst (ls.getFin hl) as)).append
            (con.fieldsAt hqp.inst (ls.getFin hl) (as.boundVarying decl.varying))).append (Rs con))
          u ((C'.atCtor T'.name qs ls ps (as.boundVarying decl.varying) con.name
            (con.params hqp.inst)).rename
            (Ren.weakenN _)))
      (hκ : (decl.sort hqp.inst).quality = .prop → decl.cases ≠ [] →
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
      (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl : ls.length = decl.levels)
      (hadm : decl.constraint hqp.inst)
      (hr : ∀ ν ∈ (con.fields hqp.inst).nest decl.names, ν = .plain)
      (has : HasInstanceArgs sig ctx as
        ((decl.params hqp.inst).substLevels (ls.getFin hl)))
      (ht : HasType sig ctx t (.inst D qs ls ps as))
      (he : HasType sig ((ctx.append (decl.varyingTelescope hqp.inst (ls.getFin hl) as)).var
        (.inst D qs ls ps (as.boundVarying decl.varying))) e C)
      (hi : decl.cases[i]? = some (j, T, con)) (hC : Cs.get j = some ⟨decl.varyingParams.length, C⟩)
      (hu : us.get i = some ⟨decl.varyingParams.length, (con.params hqp.inst).length, 0,
        e.atCtor T.name qs ls ps (as.boundVarying decl.varying) con.name (con.params hqp.inst)⟩)
      (hCl : Cs.length = decl.dataTypes.length)
      (hCs : ∀ j T', decl.dataTypes[j]? = some T' → ∃ C', Cs.get j =
        some ⟨decl.varyingParams.length, C'⟩)
      (hCt : ∀ j T' C', decl.dataTypes[j]? = some T' → Cs.get j =
        some ⟨decl.varyingParams.length, C'⟩ →
        HasType sig
          ((ctx.append (decl.varyingTelescope hqp.inst (ls.getFin hl) as)).var
            (.inst T'.name qs ls ps (as.boundVarying decl.varying))) C' (.sort κ))
      (hul : us.length = decl.cases.length)
      (hus : ∀ i j T' con, decl.cases[i]? = some (j, T', con) →
        ∃ u, us.get i = some ⟨decl.varyingParams.length, (con.params hqp.inst).length,
          (con.nestResultParams hqp.inst decl.names).length, u⟩)
      {Rs : (con : Constructor decl.sorts decl.grades decl.levels decl.scope) →
        Telescope k ((Γ.extend decl.varyingParams.length).extend (con.params hqp.inst).length)
          (con.nestResultParams hqp.inst decl.names)}
      (hRs : ∀ (i : Nat) j T' con, decl.cases[i]? = some (j, T', con) →
        ∃ πs, Constructor.ResultTypes sig ⟨κ.quality, r, ς⟩ con hqp.inst decl.names
          (ls.getFin hl) (as.boundVarying decl.varying)
          (decl.motivesLifting hqp.inst qs ls ps hl as κ.level χ Cs) (Rs con) πs)
      (hut : ∀ i j T' con C' u, decl.cases[i]? = some (j, T', con) → Cs.get j =
        some ⟨decl.varyingParams.length, C'⟩ →
        us.get i = some
          ⟨decl.varyingParams.length, (con.params hqp.inst).length,
            (con.nestResultParams hqp.inst decl.names).length, u⟩ →
        HasType sig (((ctx.append (decl.varyingTelescope hqp.inst (ls.getFin hl) as)).append
            (con.fieldsAt hqp.inst (ls.getFin hl) (as.boundVarying decl.varying))).append (Rs con))
          u ((C'.atCtor T'.name qs ls ps (as.boundVarying decl.varying) con.name
            (con.params hqp.inst)).rename
            (Ren.weakenN _)))
      (hκ : (decl.sort hqp.inst).quality = .prop → decl.cases ≠ [] →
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
      (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl : ls.length = decl.levels)
      (hadm : decl.constraint hqp.inst)
      (hpre : decl.HasPositions hqp.inst → sig.HasPrelude)
      (hlev : decl.HasNested hqp.inst →
        Ss.LevelsLe ((decl.sort hqp.inst).substLevels (ls.getFin hl)).level)
      (has : HasInstanceArgs sig ctx as
        ((decl.params hqp.inst).substLevels (ls.getFin hl)))
      (hh : decl.codataTypes[h']? = some T)
        (hS : Ss.get h' = some ⟨decl.varyingParams.length, ps', S⟩)
      (hss : HasArgs sig ctx ss (S.subst₀ (as.varying decl.varying).toSubst₀))
        (hi : decl.codataCases[i]? = some (h', T, d))
      (hd : (T.body hqp.inst).Pos d p q ς Ξ₀ Θ₀ B₀ ψ₀)
      (hg : gs.get i = some ⟨decl.varyingParams.length, ps'.length, ps₀.length, g⟩)
      (hbs : HasArgs sig ctx bs ((Θ₀.substLevels (ls.getFin hl)).subst
        (hd.obsSubstOf D qs ls ps as (Term.corec r D qs ls ps as ss.terms Ss gs))))
      (hSl : Ss.length = decl.codataTypes.length)
      (hSs : ∀ j T', decl.codataTypes[j]? = some T' →
        ∃ (ps'' : List Parameter) (S' : Telescope k (Γ.extend decl.varyingParams.length) ps''),
          Ss.get j = some ⟨decl.varyingParams.length, ps'', S'⟩)
      (hSt : ∀ j T' (ps'' : List Parameter)
        (S' : Telescope k (Γ.extend decl.varyingParams.length) ps''),
        decl.codataTypes[j]? = some T' → Ss.get j = some ⟨decl.varyingParams.length, ps'', S'⟩ →
        WfTelescopeSorts sig (ctx.append (decl.varyingTelescope hqp.inst (ls.getFin hl) as)) S'
          (Ss.sorts j) (Telescope.packLevel (Ss.sorts j) .zero))
      (hgl : gs.length = decl.codataCases.length)
      (hgs : ∀ i j T' d (ps'' : List Parameter)
        (S' : Telescope k (Γ.extend decl.varyingParams.length) ps''),
        decl.codataCases[i]? = some (j, T', d) → Ss.get j =
          some ⟨decl.varyingParams.length, ps'', S'⟩ →
        ∀ (p q ς : Grade) (ps₁ : List Parameter) (Ξ : Scope) (Θ : Telescope decl.levels Ξ ps₁)
          (B : Term decl.levels (Ξ.extend ps₁.length)) (ψ : ResultOwnership Grade ps₁.length),
        (T'.body hqp.inst).Pos d p q ς Ξ Θ B ψ →
        ∃ g, gs.get i = some ⟨decl.varyingParams.length, ps''.length, ps₁.length, g⟩)
      (hgt : ∀ i j T' d (ps'' : List Parameter)
        (S' : Telescope k (Γ.extend decl.varyingParams.length) ps'') (p q ς : Grade)
        (ps₁ : List Parameter) (Ξ : Scope) (Θ : Telescope decl.levels Ξ ps₁)
        (B : Term decl.levels (Ξ.extend ps₁.length)) (ψ : ResultOwnership Grade ps₁.length)
        (g : Term k (((Γ.extend decl.varyingParams.length).extend ps''.length).extend ps₁.length)),
        decl.codataCases[i]? = some (j, T', d) → Ss.get j =
          some ⟨decl.varyingParams.length, ps'', S'⟩ →
        (hd : (T'.body hqp.inst).Pos d p q ς Ξ Θ B ψ) →
        gs.get i = some ⟨decl.varyingParams.length, ps''.length, ps₁.length, g⟩ →
        HasType sig (((ctx.append (decl.varyingTelescope hqp.inst (ls.getFin hl) as)).append
          S').append ((Θ.substLevels (ls.getFin hl)).subst
          (hd.obsSubstOf T'.name qs ls ps
            ((as.boundVarying decl.varying).rename (Ren.weakenN ps''.length))
            (Term.corecAt r T'.name qs ls ps (as.boundVarying decl.varying)
              (Ss.rename (Ren.weakenN _)) (gs.rename (Ren.weakenN _)) ps'')))) g
          (Term.branchResult decl.names B
            ((decl.sort hqp.inst).substLevels (ls.getFin hl)) r
            (ψ.constant.getD .unrestrictedUnrestricted)
            (((Ss.rename (Ren.weakenN _)).rename (Ren.weakenN ps''.length)).rename
              (Ren.weakenN ps₁.length))
            ((B.substLevels (ls.getFin hl)).subst (Subst.liftN _
              (hd.obsSubstOf T'.name qs ls ps
                ((as.boundVarying decl.varying).rename (Ren.weakenN ps''.length))
                (Term.corecAt r T'.name qs ls ps (as.boundVarying decl.varying)
              (Ss.rename (Ren.weakenN _)) (gs.rename (Ren.weakenN _)) ps''))))))
      (hw : Term.Resumed sig decl.names r qs ls ps
        ((decl.sort hqp.inst).substLevels (ls.getFin hl))
        (ψ₀.constant.getD .unrestrictedUnrestricted) Ss gs (B₀.blockNest decl.names)
        (((B₀.substLevels (ls.getFin hl)).subst
          (Subst.liftN _ (hd.obsSubstOf D qs ls ps as
            (Term.corec r D qs ls ps as ss.terms Ss gs)))).instantiate bs)
        (((g.instantiate
          ((bs.rename (Ren.weakenN _)).rename (Ren.weakenN ps'.length))).instantiate
          (ss.rename (Ren.weakenN _))).instantiate (as.varying decl.varying)) w) :
      EqTerm sig ctx (.obs D qs ls ps as (.corec r D qs ls ps as ss.terms Ss gs) d bs.terms) w
        (((B₀.substLevels (ls.getFin hl)).subst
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
      (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl : ls.length = decl.levels)
      (hadm : decl.constraint hqp.inst)
      (hr : (T.body hqp.inst).Plain decl.names)
      (has : HasInstanceArgs sig ctx as
        ((decl.params hqp.inst).substLevels (ls.getFin hl)))
      (ht : HasType sig ctx t (.inst D qs ls ps as)) (hu : HasType sig ctx u (.inst D qs ls ps as))
      (hobs : ∀ (d : Name) (p q ς : Grade) (ps' : List Parameter) (Ξ : Scope)
        (Θ : Telescope decl.levels Ξ ps') (B : Term decl.levels (Ξ.extend ps'.length))
        (ψ : ResultOwnership Grade ps'.length) (hd : (T.body hqp.inst).Pos d p q ς Ξ Θ B ψ),
        EqTerm sig (ctx.append ((Θ.substLevels (ls.getFin hl)).subst
          (hd.obsSubstOf D qs ls ps as t)))
          (t.observation D qs ls ps as d ps') (u.observation D qs ls ps as d ps')
          ((B.substLevels (ls.getFin hl)).subst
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
`Σ; Γ ⊢_{𝒟; Π} Θ : κ`: the fields `Θ` of a constructor of the block of data types `decl`, at the
instance `ι` of its sort and grade variables, live in the sort `κ`, in the context `Γ` of the
parameters extended by the fields before them that are neither recursive nor nested and have no
position, where `ā` are the parameters themselves and `Λ` gives the nestings of the variables,
those of the parameters `Π` in which the type is strictly positive.
A field has a position when a parameter of `Π` occurs in it, a field whose type is an instance of a
type of the block is recursive, and a field whose nesting is that of an instance is nested.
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
    Telescope decl.levels Γ ps → Universe decl.levels → Prop where
  /-- No field.
  RFC: `\mathsf{fields}_\varepsilon` -/
  | nil {sig : Signature} {decl : TypeDeclaration} {ι : Instance decl.sorts decl.grades}
      {Γ : Scope} {ν : Nesting Nat Γ} {as : InstanceArgs decl.levels Γ decl.scope}
      {ctx : Context decl.levels Γ}
      {κ : Universe decl.levels}
      (hctx : WfCtx sig ctx) : WfFields sig decl ι @ν as ctx .nil κ
  /-- A first field whose type has no position, and the others, in the context extended by it.
  RFC: `\mathsf{fields}_{,}` -/
  | cons {sig : Signature} {decl : TypeDeclaration} {ι : Instance decl.sorts decl.grades}
      {Γ : Scope} {ν : Nesting Nat Γ} {as : InstanceArgs decl.levels Γ decl.scope}
      {ctx : Context decl.levels Γ}
      {ps : List Parameter} {q : Grade} {p : Parameter} {A : Term decl.levels Γ}
      {Θ : Telescope decl.levels (.var :: Γ) ps} {κ₁ κ : Universe decl.levels}
      (hn : A.blockNest decl.names = .plain) (hA : HasType sig ctx A (.sort κ₁)) (hκ : κ₁ ≼ κ)
      (hν : A.nest (fun _ => none) @ν = .plain)
      (hΘ : WfFields sig decl ι (Nesting.lift @ν) (as.rename Ren.weaken) (ctx.var A) Θ κ)
      (hp : κ₁.quality = .prop → p.usage.mode ≠ .oneOne) :
      WfFields sig decl ι @ν as ctx (.cons q p A Θ) κ
  /-- A first field whose type has a position, and the others, which do not depend on it, in the
  same context. -/
  | positioned {sig : Signature} {decl : TypeDeclaration} {ι : Instance decl.sorts decl.grades}
      {Γ : Scope} {ν : Nesting Nat Γ} {as : InstanceArgs decl.levels Γ decl.scope}
      {ctx : Context decl.levels Γ} {ps : List Parameter} {q : Grade} {p : Parameter}
      {A : Term decl.levels Γ} {Θ : Telescope decl.levels Γ ps} {κ₁ κ : Universe decl.levels}
      (hn : A.blockNest decl.names = .plain) (hν : A.nest (fun _ => none) @ν ≠ .plain)
      (hA : HasType sig ctx A (.sort κ₁)) (hκ : κ₁ ≼ κ) (hΘ : WfFields sig decl ι @ν as ctx Θ κ)
      (hp : κ₁.quality = .prop → p.usage.mode ≠ .oneOne) :
      WfFields sig decl ι @ν as ctx (.cons q p A (Θ.rename Ren.weaken)) κ
  /-- A first field that is recursive, a type `D` of the block at the instance of the block, at the
  uniform parameters and at arguments `b̄` of the parameters that vary, typed in the context, and
  the others, which do not depend on it, in the same context.
  RFC: `\mathsf{fields}_{\mathsf{rec}}` -/
  | recursive {sig : Signature} {decl : TypeDeclaration} {ι : Instance decl.sorts decl.grades}
      {Γ : Scope} {ν : Nesting Nat Γ} {as : InstanceArgs decl.levels Γ decl.scope}
      {ctx : Context decl.levels Γ}
      {ps : List Parameter} {q : Grade} {p : Parameter} {D : Name} {Θ : Telescope decl.levels Γ ps}
      {κ : Universe decl.levels} {bs : Args decl.levels Γ decl.varyingParams} (hD : D ∈ decl.names)
      (hbs : HasArgs sig ctx bs (decl.varyingTelescope ι Level.var as))
      (hΘ : WfFields sig decl ι @ν as ctx Θ κ) (hp : κ.quality = .prop → p.usage.mode ≠ .oneOne) :
      WfFields sig decl ι @ν as ctx
        (.cons q p (decl.blockInstance ι D ((as.uniform decl.varying).withVarying bs))
          (Θ.rename Ren.weaken)) κ
  /-- A first field that is nested, a type `A₀` at the abstractions `x̄. D(ā_u, x̄)` of the types
  of the block in place of its type variables `X̄`, one for each type of the block, second-order
  variables over the parameters that vary at the uniform arguments, in each of which `A₀` is
  strictly positive, and the others, which do not depend on it, in the same context.
  RFC: `\mathsf{fields}_\lambda` -/
  | nested {sig : Signature} {decl : TypeDeclaration} {ι : Instance decl.sorts decl.grades}
      {Γ : Scope} {ν : Nesting Nat Γ} {as : InstanceArgs decl.levels Γ decl.scope}
      {ctx : Context decl.levels Γ}
      {ps : List Parameter} {q : Grade} {p : Parameter}
      {A₀ : Term decl.levels (Γ.extendBy (.family decl.varyingParams) decl.names.length)}
      {Θ : Telescope decl.levels Γ ps} {κ₁ κ : Universe decl.levels} {νs : List (Nest Name)}
      (hn : (A₀.subst (decl.blockFamilies ι as)).blockNest decl.names = .inst νs)
      (hA₀ : HasType sig
        (ctx.blockVariables (decl.varyingTelescope ι Level.var as) κ decl.names.length) A₀
        (.sort κ₁))
      (hκ : κ₁ ≼ κ) (hq : κ.quality = .type)
      (hpos : ∀ {e : Scope.Entry}
        (z : Var (Scope.extendBy [] (.family decl.varyingParams) decl.names.length) e),
        Term.Positive (sig.PositiveIn decl) (Ren.liftBy _ _ Ren.empty z) A₀)
      (hpre : sig.HasPrelude) (hΘ : WfFields sig decl ι @ν as ctx Θ κ)
      (hp : κ₁.quality = .prop → p.usage.mode ≠ .oneOne) :
      WfFields sig decl ι @ν as ctx
        (.cons q p (A₀.subst (decl.blockFamilies ι as)) (Θ.rename Ren.weaken)) κ

/--
`Σ; Γ ⊢_{𝒟; Π} d̄ : κ`: the destructors `d̄` of a codata type of the block `decl`, at the instance
`ι` of its sort and grade variables, live in the sort `κ = s_l`, in the context `Γ` of the
parameters extended by the destructors before them that are not recursive and whose results have no
position, where `ā` are the parameters themselves and `Λ` gives the nestings of the variables, those
of the parameters `Π` in which the type is strictly positive.
The result of a destructor has a position when a parameter of `Π` occurs in it, below instances of
declared types, a destructor whose result is an instance of a type of the block is recursive, and
one whose result holds types of the block below declared types that have a map is nested.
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
      {Θ : Telescope decl.levels Γ ps} {B : Term decl.levels (Γ.extend ps.length)}
      {ψ : ResultOwnership Grade ps.length}
      {ds : Destructors decl.levels (.secondOrder ps ψ :: Γ) ns}
      {κ₁ κ : Universe decl.levels} (hn : B.blockNest decl.names = .plain)
      (hν : B.nest (fun _ => none) (Nesting.liftN ps.length @ν) = .plain)
      (hΘ : WfTelescope sig ctx Θ ⟨.type, κ.level⟩)
      (hB : HasType sig (ctx.append Θ) B (.sort κ₁)) (hκ : κ₁ ≼ κ)
      (hp : κ₁.quality = .prop → p.mode ≠ .oneOne)
      (hds : WfDestructors sig decl ι (Nesting.lift @ν) (as.rename Ren.weaken)
        (ctx.secondOrder Θ B ψ) ds κ) :
      WfDestructors sig decl ι @ν as ctx (.cons (d := d) p q ς Θ B κ₁ ψ ds) κ
  /-- A first destructor that is neither recursive nor nested and whose result has a position, of
  the sort `κ₁` that it records, and the others, which do not depend on it, in the same context.
  RFC: `\bar d_{\kappa\lambda}` -/
  | nested {sig : Signature} {decl : TypeDeclaration} {ι : Instance decl.sorts decl.grades}
      {Γ : Scope} {ν : Nesting Nat Γ} {as : InstanceArgs decl.levels Γ decl.scope} {d : Name}
      {ns : List Name} {ps : List Parameter} {ctx : Context decl.levels Γ} {p q ς : Grade}
      {Θ : Telescope decl.levels Γ ps} {B : Term decl.levels (Γ.extend ps.length)}
      {ψ : ResultOwnership Grade ps.length} {ds : Destructors decl.levels Γ ns}
      {κ₁ κ : Universe decl.levels} (hn : B.blockNest decl.names = .plain)
      (hν : B.nest (fun _ => none) (Nesting.liftN ps.length @ν) ≠ .plain)
      (hΘ : WfTelescope sig ctx Θ ⟨.type, κ.level⟩)
      (hB : HasType sig (ctx.append Θ) B (.sort κ₁)) (hκ : κ₁ ≼ κ)
      (hp : κ₁.quality = .prop → p.mode ≠ .oneOne)
      (hds : WfDestructors sig decl ι @ν as ctx ds κ) :
      WfDestructors sig decl ι @ν as ctx (.cons (d := d) p q ς Θ B κ₁ ψ (ds.rename Ren.weaken)) κ
  /-- A first destructor that is recursive, whose result is a type `D` of the block at the instance
  of the block, at the uniform parameters and at arguments `b̄` of the parameters that vary, typed
  in the context extended by its telescope, of the sort `κ` of the block that it records, and the
  others, which do not depend on it, in the same context.
  RFC: `\bar d_{\kappa\mathsf{rec}}` -/
  | recursive {sig : Signature} {decl : TypeDeclaration} {ι : Instance decl.sorts decl.grades}
      {Γ : Scope} {ν : Nesting Nat Γ} {as : InstanceArgs decl.levels Γ decl.scope} {d : Name}
      {ns : List Name} {ps : List Parameter} {ctx : Context decl.levels Γ} {p q ς : Grade}
      {Θ : Telescope decl.levels Γ ps} {ψ : ResultOwnership Grade ps.length} {D : Name}
      {ds : Destructors decl.levels Γ ns} {κ : Universe decl.levels}
      {bs : Args decl.levels (Γ.extend ps.length) decl.varyingParams} (hD : D ∈ decl.names)
      (hΘ : WfTelescope sig ctx Θ ⟨.type, κ.level⟩)
      (hbs : HasArgs sig (ctx.append Θ) bs
        (decl.varyingTelescope ι Level.var (as.rename (Ren.weakenN ps.length))))
      (hp : κ.quality = .prop → p.mode ≠ .oneOne)
      (hds : WfDestructors sig decl ι @ν as ctx ds κ) :
      WfDestructors sig decl ι @ν as ctx
        (.cons (d := d) p q ς Θ (decl.blockInstance ι D
          (((as.rename (Ren.weakenN ps.length)).uniform decl.varying).withVarying bs)) κ ψ
          (ds.rename Ren.weaken)) κ
  /-- A first destructor that is nested, whose result is a type `A₀` at the abstractions
  `x̄. D(ā_u, x̄)` of the types of the block in place of its type variables `X̄`, one for each type
  of the block, second-order variables over the parameters that vary at the uniform arguments, after
  the arguments of the destructor, in each of which `A₀` is strictly positive below declared types
  that have a map, of the sort `κ₁` that it records, and the others, which do not depend on it, in
  the same context, as for a nested field. -/
  | nestedBlock {sig : Signature} {decl : TypeDeclaration} {ι : Instance decl.sorts decl.grades}
      {Γ : Scope} {ν : Nesting Nat Γ} {as : InstanceArgs decl.levels Γ decl.scope} {d : Name}
      {ns : List Name} {ps : List Parameter} {ctx : Context decl.levels Γ} {p q ς : Grade}
      {Θ : Telescope decl.levels Γ ps}
      {A₀ : Term decl.levels
        ((Γ.extend ps.length).extendBy (.family decl.varyingParams) decl.names.length)}
      {ψ : ResultOwnership Grade ps.length} {ds : Destructors decl.levels Γ ns}
      {κ₁ κ : Universe decl.levels} {νs : List (Nest Name)}
      (hn : (A₀.subst (decl.blockFamilies ι (as.rename (Ren.weakenN ps.length)))).blockNest
        decl.names = .inst νs)
      (hΘ : WfTelescope sig ctx Θ ⟨.type, κ.level⟩)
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
        (.cons (d := d) p q ς Θ
          (A₀.subst (decl.blockFamilies ι (as.rename (Ren.weakenN ps.length)))) κ₁ ψ
          (ds.rename Ren.weaken)) κ

/--
`Σ ⊢ 𝒟`: the type declaration is well formed.
No entry of the signature introduces the name of one of its types, so that an instance of a type of
this name is an instance of the block.
The strict positivity reads the parameters that the types of the block itself declare, for its
recursive fields and destructors, and those that the codata types of the signature without recursive
or nested destructor declare.
The parameters in which a type is strictly positive are uniform, since a lifting gives a motive to a
parameter at the instance of the type, which a parameter that varies does not have.
-/
inductive WfTypeDeclaration : Signature → TypeDeclaration → Prop where
  /-- A block of data types.
  RFC: `\mathsf{data}` -/
  | data {sig : Signature} {decl : TypeDeclaration} {Ts : List (DataType decl.sorts decl.grades
      decl.levels decl.scope)} (hb : decl.body = .data Ts)
      (hadm : ∃ ι, decl.constraint ι) (hΔ : ∀ ι, decl.constraint ι → WfCtx sig (decl.params ι))
      (hΘ : ∀ ι, decl.constraint ι → ∀ T ∈ decl.dataTypes, ∀ c ∈ T.constructors,
        WfFields sig decl ι (Nesting.ofPositive T.positive) (.identity decl.scope) (decl.params ι)
          (c.fields ι) (decl.sort ι))
      (hp : ∀ ι, decl.constraint ι → ∀ T ∈ decl.dataTypes, ∀ {e : Scope.Entry}
        (x : Var decl.scope e), T.positive x.level → ∀ c ∈ T.constructors,
          (c.fields ι).Positive (sig.PositiveIn decl) x)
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
          (T.body ι).Positive (sig.PositiveIn decl) x)
      (hc : ∀ T ∈ decl.codataTypes, T.destructors.Nodup)
      (fresh : ∀ e ∈ sig, ∀ D ∈ decl.names, D ∉ e.names)
      (hu : ∀ T ∈ decl.codataTypes, ∀ i < decl.scope.length, T.positive i →
        i + decl.varying < decl.scope.length) :
      WfTypeDeclaration sig decl

end

end Sic.Core
