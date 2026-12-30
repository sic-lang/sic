module

public import Sic.Core.Reduction
public import Sic.Core.Typing
import Sic.Core.Syntax.Signature
import Sic.Core.Typing.Inversion
import Sic.Core.Typing.Prelude
import Sic.Core.Typing.Presuppositions

/-!
# Equality of the Steps

This module relates the reduction of annex 16 of RFC 36 to the equality of the terms of its
annex 15: the two terms of a step are equal terms when the premises of the rule of the equality
that the step follows hold.
A type checker decides the equality by reducing, and the reduction reads no typing, so that its
steps give an equality only under these premises.

`StepPremises` gives the premises, from the term that steps alone, and `Red.eqTerm` the equality.
The rule of a step at the head of a term is the one that computes this head, and the rule of a step
below a recursor, an observation or a cast is the one that equates two of them, at the step of its
part.
The proof is by induction on the step: at each step, the premises of any other rule fail by the form
of the term that steps, and the names of the signature, which are distinct, make the declaration of
the premises the one of the step.

ADE reduce typed terms, so that each of their steps holds these premises itself.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

/-! ## Premises of the Steps -/

/-- The premises, for the term `t` that steps, of the rule of the equality that its step follows,
where `A` is the type of the conclusion of this rule: those that the step does not give.

Each case is for the steps at one form of `t`, at the instance that `t` carries.
A constructor that is eliminated or cast, and an observation that a corecursor or a cast computes,
carry the instance of their recursor, of their corecursor or of their cast, as the rule writes them,
while the step reads no instance there.
A case repeats the conditions of its step that say which part of `t` steps, so that a term
that steps has the premises of no other step than its own.
A part of `t` that a step below a recursor, an observation or a cast leaves as it is is equal to
itself, as the rule that equates two of them asks. -/
inductive StepPremises (sig : Signature) {k : Nat} {Γ : Scope} (ctx : Context k Γ) :
    Term k Γ → Term k Γ → Prop where
  /-- The premise of `(δ)`, for the unfolding of a constant: the context is well formed. -/
  | delta {d : ConstantDefinition} {qs : List Quality} {ls : List (Level k)} {ps : List Grade}
      (hctx : WfCtx sig ctx) (h : .constantDefinition d ∈ sig)
      (hqp : Instance.AsMany d.sorts d.grades qs ps) (hl : ls.length = d.levels) :
      StepPremises sig ctx (.const d.name qs ls ps)
        (Signature.instanceType d.type hqp.inst (ls.getFin hl))
  /-- The premises of `(ι)`, for a recursor on a constructor of the same instance: this instance and
  the terms of the fields are typed, the recursor has a typed motive for each type of the block and
  a typed branch for each case of the block, over recursive results that have types, and its motives
  are propositions when it eliminates a block of propositions that has a constructor. -/
  | iota {decl : TypeDeclaration} {D : Name}
      {T : DataType decl.sorts decl.grades decl.levels decl.scope}
      {con : Constructor decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ decl.scope} {r ς χ : Grade}
      {Cs : Motives k Γ} {us : Branches k Γ} {κ : Universe k} {i j : Nat}
      {C : Term k ((Γ.extend decl.varyingParams.length).extend 1)} (h : sig.HasDataType D decl T)
      (hI : decl.AsMany qs ls ps) (hadm : decl.constraint hI.inst)
      (has : HasInstanceArgs sig ctx as hI.params)
      {ts : Args k Γ (con.params hI.inst)}
      (hts : HasArgs sig ctx ts (con.fieldsAt hI.inst hI.levelSubst as))
      (hi : decl.cases[i]? = some (j, T, con)) (hC : Cs.get j = some ⟨decl.varyingParams.length, C⟩)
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
      (hκ : (decl.sort hI.inst).quality = .prop → decl.cases ≠ [] → κ.quality = .prop) :
      StepPremises sig ctx
        (.recursor r ς χ D qs ls ps as (.ctor D qs ls ps as con.name ts.terms) κ Cs us)
        (C.motiveAt (as.varying decl.varying) (.ctor D qs ls ps as con.name ts.terms))
  /-- The premises of `(rec_≡)`, for a recursor that reduces its term `t`: those of the step of `t`
  at the instance of the recursor, and this instance, a motive for each type of the block and a
  branch for each case of the block, over recursive results that have types, equal to themselves;
  its motives are propositions when it eliminates a block of propositions that has a constructor. -/
  | recursor {decl : TypeDeclaration} {D : Name}
      {T : DataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ decl.scope} {r ς χ : Grade}
      {t : Term k Γ} {Cs : Motives k Γ} {us : Branches k Γ} {κ : Universe k} {h' : Nat}
      {C : Term k ((Γ.extend decl.varyingParams.length).extend 1)} (h : sig.HasDataType D decl T)
      (hI : decl.AsMany qs ls ps) (hadm : decl.constraint hI.inst)
      (has : EqInstanceArgs sig ctx as as hI.params)
      (ht : StepPremises sig ctx t (.inst D qs ls ps as)) (hh : decl.dataTypes[h']? = some T)
      (hC : Cs.get h' = some ⟨decl.varyingParams.length, C⟩)
      (hCl : Cs.length = decl.dataTypes.length)
      (hCs : ∀ j T', decl.dataTypes[j]? = some T' → ∃ C', Cs.get j =
        some ⟨decl.varyingParams.length, C'⟩)
      (hCt : ∀ j T' C', decl.dataTypes[j]? = some T' → Cs.get j =
        some ⟨decl.varyingParams.length, C'⟩ →
        EqTerm sig (hI.motiveContext ctx as T'.name) C' C' (.sort κ))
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
        EqTerm sig (hI.branchContext ctx as c.con (Rs c.con)) u u (hI.branchType C' as c))
      (hκ : (decl.sort hI.inst).quality = .prop → decl.cases ≠ [] → κ.quality = .prop) :
      StepPremises sig ctx (.recursor r ς χ D qs ls ps as t κ Cs us)
        (C.motiveAt (as.varying decl.varying) t)
  /-- The premises of `(β)`, for an observation of a corecursor of the same instance: this instance,
  the state and the arguments of the observation are typed, and the corecursor has a typed state for
  each type of the block and a typed branch for each case of the block, with the prelude when a
  destructor has positions, and its states at levels below that of the block when a destructor is
  nested. -/
  | beta {decl : TypeDeclaration} {D : Name}
      {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ decl.scope} {r : Grade}
      {Ss : States k Γ} {gs : DestructorBranches k Γ} {h' : Nat} {ps' : List Parameter}
      {S : Telescope k (Γ.extend decl.varyingParams.length) ps'} {ss : Args k Γ ps'} {d : Name}
      {p q ς : Grade} {ps₀ : List Parameter} {Ξ : Scope} {Θ : Telescope decl.levels Ξ ps₀}
      {B : Term decl.levels (Ξ.extend ps₀.length)} {ψ : ResultOwnership Grade ps₀.length}
      {bs : Args k Γ ps₀} (h : sig.HasCodataType D decl T)
      (hI : decl.AsMany qs ls ps) (hadm : decl.constraint hI.inst)
      (hpre : decl.HasPositions hI.inst → sig.HasPrelude)
      (hlev : decl.HasNested hI.inst → Ss.LevelsLe hI.sort.level)
      (has : HasInstanceArgs sig ctx as hI.params)
      (hh : decl.codataTypes[h']? = some T)
      (hS : Ss.get h' = some ⟨decl.varyingParams.length, ps', S⟩)
      (hss : HasArgs sig ctx ss (S.subst₀ (as.varying decl.varying).toSubst₀))
      (hd : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ)
      (hbs : HasArgs sig ctx bs
        (hd.argumentsAt D hI as (.corec r D qs ls ps as ss.terms Ss gs)))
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
        HasType sig (hI.corecContext ctx c r as Ss gs S') g (hI.corecType c r as Ss gs ps'')) :
      StepPremises sig ctx
        (.obs D qs ls ps as (.corec r D qs ls ps as ss.terms Ss gs) d bs.terms)
        ((hd.resultAt D hI as (.corec r D qs ls ps as ss.terms Ss gs)).instantiate bs)
  /-- The premises of `(d_≡)`, for an observation that reduces its term `t`: those of the step of
  `t` at the instance of the observation, and this instance and the arguments equal to themselves.
  -/
  | obs {decl : TypeDeclaration} {D : Name}
      {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ decl.scope} {t : Term k Γ}
      {d : Name} {p q ς : Grade} {ps' : List Parameter} {Ξ : Scope}
      {Θ : Telescope decl.levels Ξ ps'} {B : Term decl.levels (Ξ.extend ps'.length)}
      {ψ : ResultOwnership Grade ps'.length} {bs : Args k Γ ps'} (h : sig.HasCodataType D decl T)
      (hI : decl.AsMany qs ls ps) (hadm : decl.constraint hI.inst)
      (hd : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ)
      (has : EqInstanceArgs sig ctx as as hI.params)
      (ht : StepPremises sig ctx t (.inst D qs ls ps as))
      (hbs : EqArgs sig ctx bs bs (hd.argumentsAt D hI as t)) :
      StepPremises sig ctx (.obs D qs ls ps as t d bs.terms)
        ((hd.resultAt D hI as t).instantiate bs)
  /-- The premises of `(transp_U)`, for a transport that is not a cast: its type, its two terms, its
  motive, its proof and its term are typed. -/
  | transpU {s : Quality} {l : Level k} {κ : Universe k} {A t₁ t₂ t u : Term k Γ}
      {C : Term k (.var :: Γ)} (hcast : ¬ Term.IsCast A C κ)
      (hA : HasType sig ctx A (.sort ⟨s, l⟩)) (ht₁ : HasType sig ctx t₁ A)
      (ht₂ : HasType sig ctx t₂ A) (hC : HasType sig (ctx.var A) C (.sort κ))
      (ht : HasType sig ctx t (.equality s l A t₁ t₂))
      (hu : HasType sig ctx u (C.subst₀ (Subst₀.single t₁))) :
      StepPremises sig ctx (.transp A t₁ t₂ C κ t u) (C.subst₀ (Subst₀.single t₂))
  /-- The premises of `(transp_≡)`, for a cast that reduces its first type: those of the step of
  this type at the sort of the cast, and the other parts equal to themselves. -/
  | castLeft {s : Quality} {l : Level k} {κ₀ κ : Universe k} {T₁ T₂ e u : Term k Γ}
      (hκ₀ : Universe.LevelEquiv κ₀ κ)
      (hA : EqTerm sig ctx (.sort κ₀) (.sort κ₀) (.sort ⟨s, l⟩))
      (hT₁ : StepPremises sig ctx T₁ (.sort κ₀)) (hT₂ : EqTerm sig ctx T₂ T₂ (.sort κ₀))
      (hC : EqTerm sig (ctx.var (.sort κ₀)) (.var .zero .nil) (.var .zero .nil) (.sort κ))
      (he : EqTerm sig ctx e e (.equality s l (.sort κ₀) T₁ T₂)) (hu : EqTerm sig ctx u u T₁) :
      StepPremises sig ctx (.transp (.sort κ₀) T₁ T₂ (.var .zero .nil) κ e u) T₂
  /-- The premises of `(transp_≡)`, for a cast that reduces its second type, its first one being
  canonical: those of the step of this type at the sort of the cast, and the other parts equal to
  themselves. -/
  | castRight {s : Quality} {l : Level k} {κ₀ κ : Universe k} {T₁ T₂ e u : Term k Γ}
      (hκ₀ : Universe.LevelEquiv κ₀ κ) (hc : Canonical sig T₁)
      (hA : EqTerm sig ctx (.sort κ₀) (.sort κ₀) (.sort ⟨s, l⟩))
      (hT₁ : EqTerm sig ctx T₁ T₁ (.sort κ₀)) (hT₂ : StepPremises sig ctx T₂ (.sort κ₀))
      (hC : EqTerm sig (ctx.var (.sort κ₀)) (.var .zero .nil) (.var .zero .nil) (.sort κ))
      (he : EqTerm sig ctx e e (.equality s l (.sort κ₀) T₁ T₂)) (hu : EqTerm sig ctx u u T₁) :
      StepPremises sig ctx (.transp (.sort κ₀) T₁ T₂ (.var .zero .nil) κ e u) T₂
  /-- The premises of `(transp_≡)`, for a cast between two instances of a data type that reduces its
  term `u`: those of the step of `u` at the first instance, and the other parts equal to themselves.
  -/
  | castTerm {s : Quality} {l : Level k} {κ₀ κ : Universe k} {decl : TypeDeclaration} {D : Name}
      {T : DataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls₁ ls₂ : List (Level k)} {ps : List Grade} {as₁ as₂ : InstanceArgs k Γ decl.scope}
      {T₁ T₂ e u : Term k Γ} (hκ₀ : Universe.LevelEquiv κ₀ κ) (h : sig.HasDataType D decl T)
      (h₁ : T₁ = .inst D qs ls₁ ps as₁) (h₂ : T₂ = .inst D qs ls₂ ps as₂)
      (hA : EqTerm sig ctx (.sort κ₀) (.sort κ₀) (.sort ⟨s, l⟩))
      (hT₁ : EqTerm sig ctx T₁ T₁ (.sort κ₀)) (hT₂ : EqTerm sig ctx T₂ T₂ (.sort κ₀))
      (hC : EqTerm sig (ctx.var (.sort κ₀)) (.var .zero .nil) (.var .zero .nil) (.sort κ))
      (he : EqTerm sig ctx e e (.equality s l (.sort κ₀) T₁ T₂)) (hu : StepPremises sig ctx u T₁) :
      StepPremises sig ctx (.transp (.sort κ₀) T₁ T₂ (.var .zero .nil) κ e u) T₂
  /-- The premises of `(transp_same)`, for a cast between two sorts: the sort of the cast, the two
  sorts, the motive, the proof and the term are typed.
  The step gives the equality of the two sorts, since their levels are equal. -/
  | castSort {s : Quality} {l : Level k} {κ₀ κ κ₁ κ₂ : Universe k} {e u : Term k Γ}
      (hκ₀ : Universe.LevelEquiv κ₀ κ)
      (hA : HasType sig ctx (.sort κ₀) (.sort ⟨s, l⟩)) (hT₁ : HasType sig ctx (.sort κ₁) (.sort κ₀))
      (hT₂ : HasType sig ctx (.sort κ₂) (.sort κ₀))
      (hC : HasType sig (ctx.var (.sort κ₀)) (.var .zero .nil) (.sort κ))
      (he : HasType sig ctx e (.equality s l (.sort κ₀) (.sort κ₁) (.sort κ₂)))
      (hu : HasType sig ctx u (.sort κ₁)) :
      StepPremises sig ctx (.transp (.sort κ₀) (.sort κ₁) (.sort κ₂) (.var .zero .nil) κ e u)
        (.sort κ₂)
  /-- The premises of `(transp_c)`, for a cast between two instances of a data type of a constructor
  of the first instance: the two instances, the proof of their equality and the terms of the fields
  are typed.
  The step gives the sorts of the two instances and those of their fields, since the two instances
  have the same head. -/
  | castCtor {κ₀ κ : Universe k} {decl : TypeDeclaration} {D : Name}
      {T : DataType decl.sorts decl.grades decl.levels decl.scope}
      {con : Constructor decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls₁ ls₂ : List (Level k)} {ps : List Grade} {as₁ as₂ : InstanceArgs k Γ decl.scope}
      {e : Term k Γ} (hκ₀ : Universe.LevelEquiv κ₀ κ) (h : sig.HasDataType D decl T)
      (hc : con ∈ T.constructors) (hI₁ : decl.AsMany qs ls₁ ps) (hI₂ : decl.AsMany qs ls₂ ps)
      (hadm : decl.constraint hI₁.inst) (has₁ : HasInstanceArgs sig ctx as₁ hI₁.params)
      (has₂ : HasInstanceArgs sig ctx as₂ hI₂.params)
      (he : HasType sig ctx e (.equality .type (.succ κ.level) (.sort κ)
        (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂)))
      {ts : Args k Γ (con.params hI₁.inst)}
      (hts : HasArgs sig ctx ts (con.fieldsAt hI₁.inst hI₁.levelSubst as₁)) :
      StepPremises sig ctx
        (.transp (.sort κ₀) (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂) (.var .zero .nil) κ e
          (.ctor D qs ls₁ ps as₁ con.name ts.terms))
        (.inst D qs ls₂ ps as₂)
  /-- The premises of `(transp_d)`, for an observation, at the second instance, of the cast `u'` of
  a term `u` between two instances of a codata type: the two instances, the proof of their
  equality, the term `u` and the arguments of the observation are typed.
  The type of the cast is the sort `κ` of its motive itself, as the rule writes it, rather than a
  sort at an equal level, since the types of the arguments and of the result hold the cast `u'`.
  The step gives the sorts of the two instances and those of the arguments and of the result, since
  the two instances have the same head. -/
  | castObs {κ : Universe k} {decl : TypeDeclaration} {D : Name}
      {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls₁ ls₂ : List (Level k)} {ps : List Grade} {as₁ as₂ : InstanceArgs k Γ decl.scope}
      {e u u' : Term k Γ} {d : Name} {p q ς : Grade} {ps' : List Parameter} {Ξ : Scope}
      {Θ : Telescope decl.levels Ξ ps'} {B : Term decl.levels (Ξ.extend ps'.length)}
      {ψ : ResultOwnership Grade ps'.length} (h : sig.HasCodataType D decl T)
      (hI₁ : decl.AsMany qs ls₁ ps) (hI₂ : decl.AsMany qs ls₂ ps)
      (hadm : decl.constraint hI₁.inst) (has₁ : HasInstanceArgs sig ctx as₁ hI₁.params)
      (has₂ : HasInstanceArgs sig ctx as₂ hI₂.params)
      (hd : (T.body hI₁.inst).Pos d p q ς Ξ Θ B ψ)
      (he : HasType sig ctx e (.equality .type (.succ κ.level) (.sort κ)
        (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂)))
      (hu : HasType sig ctx u (.inst D qs ls₁ ps as₁))
      (hu' : u' = .cast κ (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂) e u) {ts : Args k Γ ps'}
      (hts : HasArgs sig ctx ts (hd.argumentsAt D hI₂ as₂ u')) :
      StepPremises sig ctx (.obs D qs ls₂ ps as₂ u' d ts.terms)
        ((hd.resultAt D hI₂ as₂ u').instantiate ts)

/-! ## Equality of the Two Terms of a Step -/

section

variable {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ}

theorem StepPremises.wfCtx {t A : Term k Γ} (h : StepPremises sig ctx t A) : WfCtx sig ctx := by
  cases h with
  | delta h => exact h
  | iota _ _ _ h | beta _ _ _ _ _ h | castCtor _ _ _ _ _ _ h | castObs _ _ _ _ h =>
    exact contextPresuppositions.hasInstanceArgs h
  | recursor _ _ _ h | obs _ _ _ _ h => exact contextPresuppositions.eqInstanceArgs h
  | transpU _ h | castSort _ h => exact contextPresuppositions.hasType h
  | castLeft _ h | castRight _ _ h | castTerm _ _ _ _ h => exact contextPresuppositions.eqTerm h

theorem StepPremises.distinct {t A : Term k Γ} (h : StepPremises sig ctx t A) : sig.Distinct :=
  (presuppositions.wfCtx h.wfCtx).distinct

/-- A canonical form does not step, and has the premises of no step. -/
theorem StepPremises.not_canonical {t A : Term k Γ} (h : StepPremises sig ctx t A)
    (hc : Canonical sig t) : False := by
  have hsig := h.distinct
  cases hc with
  | cast hκ₀ _ hT h₁ h₂ =>
    cases h with
    | transpU hC => exact hC (.of hκ₀)
    | castLeft _ _ h => subst h₁; cases h
    | castRight _ _ _ _ h => subst h₂; cases h
    | castTerm _ hD e => exact hsig.not_data_codata hD hT e h₁
    | castSort => cases h₁
    | castCtor _ hD => exact hsig.not_data_codata hD hT rfl h₁
  | _ => cases h

/-- A cast whose type is the sort of its motive up to its level is the cast at this sort. -/
theorem EqTerm.castLevel {κ₀ κ : Universe k} {T₁ T₂ e u : Term k Γ}
    (hκ : Universe.LevelEquiv κ₀ κ) (hT₁ : HasType sig ctx T₁ (.sort κ))
    (hT₂ : HasType sig ctx T₂ (.sort κ))
    (he : HasType sig ctx e (.equality .type (.succ κ.level) (.sort κ) T₁ T₂))
    (hu : HasType sig ctx u T₁) :
    EqTerm sig ctx (.transp (.sort κ₀) T₁ T₂ (.var .zero .nil) κ e u) (.cast κ T₁ T₂ e u) T₂ := by
  have hctx := contextPresuppositions.hasType hu
  have hS := EqTerm.sort hctx hκ
  have hS' := EqType.sort hctx hκ.symm
  have hctx' : WfCtx sig (ctx.var (.sort κ₀)) := .var (.univType (.sort hctx κ₀))
  refine .transp (C := .var .zero .nil) (C' := .var .zero .nil) hS (.refl (.conv hT₁ hS'))
    (.refl (.conv hT₂ hS')) (.refl (.conv (.var hctx' .zero) (.sort hctx' hκ)))
    (.refl (.conv he ?_)) (.refl hu)
  exact .propType (.equality (.sort hctx hκ.symm) (.refl hT₁) (.refl hT₂)
    fun ρ => congrArg (· + 1) (hκ.symm.2 ρ))

/-- The two terms of a step are equal terms, under the premises of the rule of the equality that
the step follows.

ADE: [`subsetTerm`][ADE], in `Definition/Typed/Properties/Reduction.agda`. -/
theorem Red.eqTerm {t u A : Term k Γ} (h : Red sig t u) (hp : StepPremises sig ctx t A) :
    EqTerm sig ctx t u A := by
  have hsig := hp.distinct
  induction h generalizing A with
  | @delta d _ _ _ hd =>
    generalize hx : d.name = x at hp
    cases hp with
    | @delta d₂ _ _ _ hctx hd₂ hqp hl =>
      cases hsig.entry_unique hd hd₂ (n := d.name) (by simp [Entry.names])
        (by simp [Entry.names, hx])
      rw [← hx]
      exact .delta hctx hd hqp hl
  | iota h hi hD hc _ hu hrs hv _ =>
    generalize hx : Term.recursor _ _ _ _ _ _ _ _ _ _ _ _ = x at hp
    cases hp with
    | recursor _ _ _ _ ht =>
      simp only [Term.recursor.injEq] at hx
      obtain ⟨-, -, -, -, -, -, -, -, -, rfl, -⟩ := hx
      cases ht
    | iota h₂ hI hadm has hts hi₂ hC hCl hCs hCt hul hus hRs hut hκ =>
      simp only [Term.recursor.injEq, Term.ctor.injEq] at hx
      obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl, rfl, has', ⟨rfl, rfl, rfl, rfl, -, -, hc', hts'⟩,
        rfl, rfl, rfl⟩ := hx
      have hT := (TypeDeclaration.mem_casesFrom (List.mem_of_getElem? hi)).1
      have hT₂ := TypeDeclaration.mem_casesFrom (List.mem_of_getElem? hi₂)
      cases (hsig.hasDataType_unique ⟨h, hT, hD⟩ h₂).1
      cases eq_of_heq has'
      cases List.getElem?_inj_of_nodup_map (hsig.cases_nodup h) hi hi₂
        (by simp only [hD, h₂.2.2, hc, hc'])
      cases Option.some.inj (hi.symm.trans hi₂)
      cases Args.terms_inj hts'
      cases hrs.params_eq
      obtain ⟨u', hu'⟩ := hus ⟨_, _, _, _, hi⟩
      cases Option.some.inj (hu.symm.trans hu')
      rw [InstanceArgs.varyingTerms_varyingParams, Term.instantiateTerms₃_terms] at hv
      cases Option.some.inj hv
      exact .iota h₂ hT₂.2 hI hadm has hts hi hC hu hrs hCl hCs hCt hul hus hRs hut hκ
    | _ => cases hx
  | recursor _ _ ih =>
    cases hp with
    | iota => exact (Canonical.not_red hsig (.ctor ..) ‹_›).elim
    | recursor h hI hadm has ht hh hC hCl hCs hCt hul hus hRs hut hκ =>
      refine .recursor h hI hI hadm has (fun _ => Level.equivalence.refl _) (ih ht) hh hC hCl
        hCl hCs hCs (fun j T' C₁ C₂ hT' h₁ h₂ => ?_) hul hul hus hus rfl hRs hRs
        (fun c C' u₁ u₂ hC' h₁ h₂ => ?_) hκ
      · cases Option.some.inj (h₁.symm.trans h₂)
        exact hCt j T' _ hT' h₁
      · cases Option.some.inj (h₁.symm.trans h₂)
        exact hut c C' _ hC' h₁
  | beta h hi hD _ hg hv hd hR _ _ hw =>
    generalize hx : Term.obs _ _ _ _ _ _ _ _ = x at hp
    cases hp with
    | obs _ _ _ _ _ ht =>
      simp only [Term.obs.injEq] at hx
      obtain ⟨-, -, -, -, -, -, rfl, -⟩ := hx
      cases ht
    | castObs _ _ _ _ _ _ _ _ _ hu' => subst hu'; cases hx
    | beta hT₂ hI hadm hpre hlev has hh hS hss hd₂ hbs hSl hSs hSt hgl hgs hgt =>
      simp only [Term.obs.injEq, Term.corec.injEq] at hx
      obtain ⟨-, rfl, -, -, -, -, ⟨-, rfl, rfl, rfl, rfl, rfl, has', rfl, rfl, rfl⟩, rfl, rfl⟩ := hx
      have hT := (TypeDeclaration.mem_casesFrom (List.mem_of_getElem? hi)).1
      cases (hsig.hasCodataType_unique ⟨h, hT, hD⟩ hT₂).1
      cases eq_of_heq (hsig.hasCodataType_unique ⟨h, hT, hD⟩ hT₂).2
      cases eq_of_heq has'
      have hn := hsig.destructors_nodup hT₂
      cases List.getElem?_inj_of_nodup_map (TypeDeclaration.codataTypes_nodup (hsig.nodup h))
        (TypeDeclaration.codataTypes_getElem?_of_codataCases (List.mem_of_getElem? hi)) hh rfl
      obtain ⟨g', hg'⟩ := hgs ⟨_, _, _, _, _, _, _, _, _, _, _, _, hi, hd₂⟩ _ _ hS
      cases Option.some.inj (hg.symm.trans hg')
      rw [InstanceArgs.varyingTerms_varyingParams, Term.instantiateTerms₃_terms] at hv
      cases Option.some.inj hv
      have hR₂ := Destructors.Pos.forall_of hn
        (motive := fun {_ _ _ _ _ _ B₀ _} hd₀ => ∀ T₀,
          ((B₀.substLevels _).subst (Subst.liftN _ (hd₀.obsSubstOf _ _ _ _ _ _))).instantiateTerms
            _ = some T₀ → T₀ = _)
        hd (fun _ h => Option.some.inj (h.symm.trans hR)) hd₂ _ (Term.instantiateTerms_terms _ _)
      rw [hd₂.resultConstant hn, hd₂.resultNest _ hn, ← hR₂] at hw
      exact .beta hT₂ hI hadm hpre hlev has hh hS hss hi hd₂ hg hbs hSl hSs hSt hgl hgs hgt hw
    | _ => cases hx
  | obs h _ _ _ _ ih =>
    cases hp with
    | beta => exact (Canonical.not_red hsig (.corec ..) h).elim
    | obs hT hI hadm hd has ht hbs =>
      exact .obs hT hI hI hadm hd has (fun _ => Level.equivalence.refl _) (ih ht) hbs
    | castObs hT _ _ _ _ _ _ _ _ hu' =>
      subst hu'
      cases h with
      | transpU _ hC => exact (hC (.of (.refl _))).elim
      | castLeft _ _ h | castRight _ _ _ h => cases h
      | castTerm _ _ hD e | castCtor _ _ hD _ _ _ _ e =>
        exact (hsig.not_data_codata hD hT e rfl).elim
  | @transpU _ _ _ _ κ _ _ hκ hcast =>
    cases hp with
    | transpU _ hA ht₁ ht₂ hC ht hu =>
      obtain ⟨_, l'⟩ := κ
      cases hκ
      exact .transpU hA ht₁ ht₂ hC ht hu
    | _ => exact (hcast (.of ‹_›)).elim
  | castLeft hκ₀ _ h ih =>
    cases hp with
    | transpU hcast => exact (hcast (.of hκ₀)).elim
    | castLeft _ hA hT₁ hT₂ hC he hu =>
      exact .transp (C := .var .zero .nil) (C' := .var .zero .nil) hA (ih hT₁) hT₂ hC he hu
    | castRight _ hc => exact (hc.not_red hsig h).elim
    | castTerm _ _ e => subst e; cases h
    | castSort | castCtor => cases h
  | castRight hκ₀ _ hc h ih =>
    cases hp with
    | transpU hcast => exact (hcast (.of hκ₀)).elim
    | castLeft _ _ hT₁ => exact (hT₁.not_canonical hc).elim
    | castRight _ _ hA hT₁ hT₂ hC he hu =>
      exact .transp (C := .var .zero .nil) (C' := .var .zero .nil) hA hT₁ (ih hT₂) hC he hu
    | castTerm _ _ _ e => subst e; cases h
    | castSort | castCtor => cases h
  | castTerm hκ₀ _ _ e₁ e₂ _ h ih =>
    cases hp with
    | transpU hcast => exact (hcast (.of hκ₀)).elim
    | castLeft _ _ hT₁ => subst e₁; cases hT₁
    | castRight _ _ _ _ hT₂ => subst e₂; cases hT₂
    | castTerm _ _ _ _ hA hT₁ hT₂ hC he hu =>
      exact .transp (C := .var .zero .nil) (C' := .var .zero .nil) hA hT₁ hT₂ hC he (ih hu)
    | castSort => cases e₁
    | castCtor => cases h
  | castSort hκ₀ _ hl =>
    cases hp with
    | transpU hcast => exact (hcast (.of hκ₀)).elim
    | castLeft _ _ hT₁ => cases hT₁
    | castRight _ _ _ _ hT₂ => cases hT₂
    | castTerm _ _ e => cases e
    | castSort _ hA hT₁ hT₂ hC he hu =>
      have hctx := contextPresuppositions.hasType hA
      exact .transpSame (C := .var .zero .nil) hA hT₁ hT₂ hC he hu
        (.conv (.sort hctx ⟨rfl, hl⟩) (hT₁.sort_inv.trans (.sort hctx hκ₀)))
  | @castCtor _ κ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hκ₀ hκ hT hc hn hI₁ hI₂ e₁ e₂ hh ts =>
    generalize hx : Term.ctor _ _ _ _ _ _ _ = x at hp
    cases hp with
    | transpU hcast => exact (hcast (.of hκ₀)).elim
    | castLeft _ _ hT₁ => subst e₁; cases hT₁
    | castRight _ _ _ _ hT₂ => subst e₂; cases hT₂
    | castTerm _ _ _ _ _ _ _ _ _ hu => subst hx; cases hu
    | castSort => cases e₁
    | castCtor _ hT' hc' _ _ hadm has₁ has₂ he hts =>
      simp only [Term.inst.injEq, Term.ctor.injEq] at hx e₁ e₂
      obtain ⟨-, rfl, rfl, rfl, rfl, has₁'⟩ := e₁
      obtain ⟨-, -, -, rfl, -, has₂'⟩ := e₂
      obtain ⟨-, -, -, -, -, -, hn', hts'⟩ := hx
      cases (hsig.hasDataType_unique hT hT').1
      cases eq_of_heq (hsig.hasDataType_unique hT hT').2
      cases eq_of_heq has₁'
      cases eq_of_heq has₂'
      cases List.eq_of_nodup_map (hsig.constructors_nodup hT) hc hc' (hn.trans hn')
      cases Args.terms_inj hts'
      subst hn
      obtain ⟨_, l⟩ := κ
      cases hκ
      obtain ⟨hl₁, hl₂, hκs⟩ := hh.data_inv hsig hT hI₁ hI₂
      have hctx := contextPresuppositions.hasInstanceArgs has₁
      have hT₁ := HasType.inst hT.hasDeclaredType hI₁ hadm has₁
      have hT₂ := HasType.inst hT.hasDeclaredType hI₂ hadm has₂
      exact (EqTerm.castLevel hκ₀ (.conv hT₁ (.sort hctx hl₁)) (.conv hT₂ (.sort hctx hl₂)) he
        (.ctor hT hc hI₁ hadm has₁ hts)).trans
        (.castCtor hT hc hI₁ hI₂ hadm has₁ has₂ hl₁ hl₂ he (hκs _ hc) hts)
  | @castObs _ κ _ _ _ _ _ _ _ _ _ _ _ _ as₁ as₂ _ _ _ _ e u _ _ _ _ _ _ _ _ _ hκ₀ hκ hT hI₁
      hI₂ e₁ e₂ hh hd hB _ ts ts' u' hu' hts' =>
    generalize hx : Term.obs _ _ _ _ _ _ _ _ = x at hp
    cases hp with
    | beta =>
      simp only [Term.obs.injEq] at hx
      obtain ⟨-, -, -, -, -, -, h, -⟩ := hx
      cases hu'.symm.trans h
    | obs _ _ _ _ _ ht =>
      simp only [Term.obs.injEq] at hx
      obtain ⟨-, -, -, -, -, -, rfl, -⟩ := hx
      subst hu'
      exact (ht.not_canonical (.cast hκ₀ hκ hT e₁ e₂ hh)).elim
    | castObs hT₂ _ _ hadm has₁ has₂ hd₂ he hu hu₂ hts =>
      simp only [Term.obs.injEq] at hx
      obtain ⟨-, rfl, rfl, rfl, rfl, has', hu₁, rfl, htt⟩ := hx
      subst hu₁
      simp only [hu', Term.transp.injEq, Term.sort.injEq] at hu₂
      obtain ⟨rfl, rfl, rfl, -, rfl, rfl, rfl⟩ := hu₂
      simp only [Term.inst.injEq] at e₁ e₂
      obtain ⟨-, rfl, rfl, rfl, rfl, has₁'⟩ := e₁
      obtain ⟨-, -, -, rfl, -, has₂'⟩ := e₂
      cases (hsig.hasCodataType_unique hT hT₂).1
      cases eq_of_heq (hsig.hasCodataType_unique hT hT₂).2
      cases eq_of_heq has₁'
      cases eq_of_heq has₂'
      have hn := hsig.destructors_nodup hT
      obtain ⟨hl₁, hl₂, hκs⟩ := hh.codata_inv hsig hT hI₁ hI₂
      cases Option.some.inj (hB.symm.trans (hd₂.resultSort hn))
      subst hts'
      have key D T₁ T₂ κ_B :=
        Term.castObservation_unique hn hI₁ hI₂ D as₁ as₂ T₁ T₂ e u u' κ_B hd hd₂ htt
      simp only [Term.castObservation] at key
      rw [key]
      obtain ⟨_, l⟩ := κ
      cases hκ
      exact .castObs hT hI₁ hI₂ hadm has₁ has₂ hl₁ hl₂ hd₂ he hu hu'
        (hd₂.argumentSorts_equiv hκs) (hd₂.sort_equiv hκs) hts rfl
    | _ => cases hx

end

end Sic.Core
