module

public import Sic.Core.Nesting.Binding
public import Sic.Core.Resumption.Positivity
public import Sic.Core.Soundness.Corecursors.NestedMaps.Sources
import Sic.Core.Meaning.Levels
import Sic.Core.Meaning.Uniqueness.Per
import Sic.Core.Positivity.Substitution
import Sic.Core.Soundness.Closed
import Sic.Core.Soundness.Corecursors.CodataMaps
import Sic.Core.Soundness.DeclaredTypes
import Sic.Core.Soundness.Substitution
import Sic.Core.Substitution.Nesting
import Sic.Core.Syntax.Signature

/-!
# Composed Resumption Along a Nesting

This module defines the resumption of a closed term along the nesting of its type by what each
position does, as a relation of its observations and of its fields, and states that two resumptions
along the same nesting compose, and that the resumptions of related terms are related by the graph
of the nestings of annex 21 of RFC 36.
The map of a codata type resumes the result of a destructor that holds, below another declared type,
both a position of its arguments and a type of its own block in two passes, one for each kind of
position, whose middle type is neither that of the term nor that of the result: the two passes of
each side compose before the two sides are related, which reads only the types of the result and
those of the terms resumed.

ADE have no declared types, and no nesting.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading
open Sic.Math (IsPer)

variable {sig : Signature} {ι : Interpretation}

/-! ## Composed Resumption -/

/-- What a resumption does at each position: at the position `b` of a type `A`, the terms that it
takes and those that it gives for them. -/
abbrev ResumeAction (β : Type) : Type := β → Term 0 [] → Term 0 [] → Term 0 [] → Prop

/-- The observations `f`, at which the types of the results are read, are equal to `o` at each
destructor whose result has no position, and the type of the result computes to a proposition when
the sort of the destructor is one of propositions. -/
def Observed (sig : Signature) (ι : Interpretation) {β : Type} (m : Name → Option β) {Γ : Scope}
    (ν : Nesting β Γ) {ns : List Name} (ds : Destructors 0 Γ ns) (θ : Subst 0 [] Γ)
    (f o : Observations) : Prop :=
  ∀ (d : Name) (p q ς : Grade) (ps : List Parameter) (Ξ : Scope) (Θ : Telescope 0 Ξ ps)
    (B : Term 0 (Ξ.extend ps.length)) (ψ : ResultOwnership Grade ps.length)
    (hpos : ds.Pos d p q ς Ξ Θ B ψ),
    B.nest m (Nesting.liftN ps.length (hpos.nesting @ν)) = .plain → ∀ ts us : Args 0 [] ps,
    EqSubst sig ι (Context.empty.append (Θ.subst (hpos.obsSubst f θ))) ts.toSubst us.toSubst →
    ValidEqTerm₀ sig ι ((f d ps).subst ts.toSubst) ((o d ps).subst us.toSubst)
        (B.subst (Subst.append (hpos.obsSubst f θ) ts.toSubst)) ∧
      (hpos.sort.quality = .prop →
        ComputesToProp sig ι (B.subst (Subst.append (hpos.obsSubst f θ) ts.toSubst)))

/-- The type `A` is a proposition when its nesting `ν` has a position. -/
def PropAtPositions (sig : Signature) {β : Type} (ν : Nest β) (A : Term 0 []) : Prop :=
  ν ≠ .plain → ∃ n, A.IsTypeOfSort sig .prop n

/-- The sort of each destructor is one of propositions. -/
def Destructors.AllProps {Γ : Scope} {ns : List Name} (ds : Destructors 0 Γ ns) : Prop :=
  ∀ (d : Name) (p q ς : Grade) (ps : List Parameter) (Ξ : Scope) (Θ : Telescope 0 Ξ ps)
    (B : Term 0 (Ξ.extend ps.length)) (ψ : ResultOwnership Grade ps.length)
    (hpos : ds.Pos d p q ς Ξ Θ B ψ), hpos.sort.quality = .prop

/-- The nestings `q` of the types at the positions of a nesting, beside those of the instances of
the block of an instance whose arguments have the nestings `λ̄`, whose arguments have the same. -/
abbrev innerBase {β : Type} (q : β → Nest Name) (νs : List (Nest β)) : β ⊕ Name → Nest Name :=
  Sum.elim q fun _ => Nest.ofArgs (Nest.bindList q νs)

/-- The destructors are strictly positive in the variables with a position in the nestings `Λ`, at
which the nestings of their results are those at the nestings `ν`, whose positions `q` replaces. -/
def DesPositions {β : Type} (q : β → Nest Name) (m : Name → Option β) {Γ : Scope}
    (ν : Nesting β Γ) (Λ : Nesting Name Γ) {ns : List Name} (ds : Destructors 0 Γ ns) : Prop :=
  (∀ (e : Scope.Entry) (x : Var Γ e), Λ x ≠ .plain → ds.Positive (fun _ _ => True) x) ∧
    ∀ i, ds.nestInAt (fun _ => none) @Λ i = (ds.nestInAt m @ν i).bind q

/-- The fields are strictly positive in the variables with a position in the nestings `Λ`, at which
the nestings of their types are those at the nestings `ν`, whose positions `q` replaces. -/
def TelPositions {β : Type} (q : β → Nest Name) (m : Name → Option β) {Γ : Scope}
    (ν : Nesting β Γ) (Λ : Nesting Name Γ) {ps : List Parameter} (Θ : Telescope 0 Γ ps) : Prop :=
  (∀ (e : Scope.Entry) (x : Var Γ e), Λ x ≠ .plain → Θ.Positive (fun _ _ => True) x) ∧
    ∀ i, Θ.nestInAt (fun _ => none) @Λ i = (Θ.nestInAt m @ν i).bind q

section

variable {decl : TypeDeclaration} {qs : List Quality} {ls ls' : List (Level 0)} {ps : List Grade}

/-- The positions of the arguments `ā'` of an instance, whose nestings are `λ̄`, hold instances, and
the results of the destructors of the type `T` of its block have those that these nestings give. -/
def CodataPositions {β : Type} (q : β → Nest Name) (νs : List (Nest β)) (hI : decl.AsMany qs ls ps)
    (T : CodataType decl.sorts decl.grades decl.levels decl.scope) (hI' : decl.AsMany qs ls' ps)
    (as' : InstanceArgs 0 [] decl.scope) : Prop :=
  DesPositions (innerBase q νs) (Nest.marks decl.names .inr) (innerNesting νs)
    (Nesting.ofArgs (Nest.bindList q νs)) ((T.body hI.inst).substLevels hI'.levelSubst) ∧
    as'.InstancesAt (Nest.bindList q νs)

/-- The positions of the arguments `ā'` of an instance, whose nestings are `λ̄`, hold instances, and
the fields of the constructors of the type `T` of its block have those that these nestings give. -/
def DataPositions {β : Type} (q : β → Nest Name) (νs : List (Nest β)) (hI : decl.AsMany qs ls ps)
    (T : DataType decl.sorts decl.grades decl.levels decl.scope) (hI' : decl.AsMany qs ls' ps)
    (as' : InstanceArgs 0 [] decl.scope) : Prop :=
  (∀ c ∈ T.constructors,
    TelPositions (innerBase q νs) (Nest.marks decl.names .inr) (innerNesting νs)
      (Nesting.ofArgs (Nest.bindList q νs)) ((c.fields hI.inst).substLevels hI'.levelSubst)) ∧
    as'.InstancesAt (Nest.bindList q νs)

end

mutual

/-- The term `w` resumes the term `t` of the type `A` along the nesting `λ`, whose positions the
action `a` resumes: a term without position is kept, unless its type is a proposition, and a term of
an instance with positions is resumed at each of its observations, or at each of its fields, where
the types of the block of the instance have an action of their own, `Z`.
The type `A` is that of `w`, and not that of `t`: the types of the observations and of the fields
are read at any observations and at any terms equal to those of `t`, so that a resumption of `w`
reads the same types, and two resumptions compose, `Res.comp`.
The proposition `k` asks that the positions of the instances have the nestings that `q` gives them
in the block of a corecursor, which the resumption of related terms reads on one side only. -/
inductive Res (sig : Signature) (ι : Interpretation) (k : Prop) :
    {β : Type} → (β → Nest Name) → ResumeAction β → Nest β → Term 0 [] → Term 0 [] → Term 0 [] →
      Prop where
  /-- No position: a term that computes alike, or any term of a proposition. -/
  | plain {β : Type} {q : β → Nest Name} {a : ResumeAction β} {A t w : Term 0 []}
      (h : ComputesToProp sig ι A ∨ Term.Alike sig ι w t) : Res sig ι k q a .plain A t w
  /-- A position, which the action resumes. -/
  | direct {β : Type} {q : β → Nest Name} {a : ResumeAction β} {b : β} {A t w : Term 0 []}
      (h : a b A t w) : Res sig ι k q a (.direct b) A t w
  /-- An instance of a codata type of a sort of types: the action `Z` of its block relates only
  corecursors to corecursors, whose observations are resumed at each destructor. -/
  | codata {β : Type} {q : β → Nest Name} {a : ResumeAction β} {νs : List (Nest β)}
      {A t w : Term 0 []} {decl : TypeDeclaration} {D : Name}
      {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls : List (Level 0)} {ps : List Grade} {as : InstanceArgs 0 [] decl.scope}
      (h : sig.HasCodataType D decl T) (hI : decl.AsMany qs ls ps)
      (hA : A = .inst D qs ls ps as) (hκ : hI.sort.quality = .type)
      (Z : ResumeAction Name) (hZ : Z D A t w)
      (hl : ∀ D A A' x x' y y', Term.LevelEquiv A A' → Term.Alike sig ι x x' →
        Term.Alike sig ι y y' → Z D A x y → Z D A' x' y')
      (hk : k → ∀ T' ∈ decl.codataTypes, ∀ (l : List (Level 0)) (hI' : decl.AsMany qs l ps)
        (as' : InstanceArgs 0 [] decl.scope) (x y : Term 0 []),
        Z T'.name (.inst T'.name qs l ps as') x y →
        CodataPositions q νs hI T' hI' as')
      (hv : ∀ T' ∈ decl.codataTypes, ∀ A x y v o, Z T'.name A x y → Computesι sig ι x v →
        v.CorecObservations T'.name o →
        ∃ v' o', Computesι sig ι y v' ∧ v'.CorecObservations T'.name o')
      (step : ∀ T' ∈ decl.codataTypes, ∀ (l : List (Level 0)) (hI' : decl.AsMany qs l ps)
        (as' : InstanceArgs 0 [] decl.scope) (x y v v' : Term 0 []) (o o' : Observations),
        Z T'.name (.inst T'.name qs l ps as') x y →
        Computesι sig ι x v → Computesι sig ι y v' →
        v.CorecObservations T'.name o → v'.CorecObservations T'.name o' →
        ∀ f : Observations, Observed sig ι (Nest.marks decl.names .inr) (innerNesting νs)
          ((T'.body hI.inst).substLevels hI'.levelSubst) as'.toSubst f o →
        ∀ (d : Name) (p q' ς : Grade) (ps' : List Parameter) (Ξ : Scope) (Θ : Telescope 0 Ξ ps')
          (B : Term 0 (Ξ.extend ps'.length)) (ψ : ResultOwnership Grade ps'.length)
          (hpos : ((T'.body hI.inst).substLevels hI'.levelSubst).Pos d p q' ς Ξ Θ B ψ)
          (ts₀ ts : Args 0 [] ps'),
        EqSubst sig ι (Context.empty.append (Θ.subst (hpos.obsSubst f as'.toSubst))) ts₀.toSubst
          ts.toSubst →
        (hpos.sort.quality = .prop → PropAtPositions sig
          (B.nest (Nest.marks decl.names .inr)
            (Nesting.liftN ps'.length (hpos.nesting (innerNesting νs))))
          (B.subst (Subst.append (hpos.obsSubst f as'.toSubst) ts₀.toSubst))) →
        Res sig ι k (innerBase q νs) (Sum.elim a Z)
          (B.nest (Nest.marks decl.names .inr)
            (Nesting.liftN ps'.length (hpos.nesting (innerNesting νs))))
          (B.subst (Subst.append (hpos.obsSubst f as'.toSubst) ts₀.toSubst))
          ((o d ps').subst ts.toSubst) ((o' d ps').subst ts.toSubst)) :
      Res sig ι k q a (.inst νs) A t w
  /-- An instance of a proposition declared as a codata type: at the instances of its block that `Z`
  holds of, any observations are resumed by some, that `O` relates to them. -/
  | codataProp {β : Type} {q : β → Nest Name} {a : ResumeAction β} {νs : List (Nest β)}
      {A t w : Term 0 []} {decl : TypeDeclaration} {D : Name}
      {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls : List (Level 0)} {ps : List Grade} {as : InstanceArgs 0 [] decl.scope}
      (h : sig.HasCodataType D decl T) (hI : decl.AsMany qs ls ps)
      (hA : A = .inst D qs ls ps as) (hκ : hI.sort.quality = .prop)
      (Z : Name → Term 0 [] → Prop) (hZ : Z D A)
      (hl : ∀ D A A', Term.LevelEquiv A A' → Z D A → Z D A')
      (hk : k → ∀ T' ∈ decl.codataTypes, ∀ (l : List (Level 0)) (hI' : decl.AsMany qs l ps)
        (as' : InstanceArgs 0 [] decl.scope), Z T'.name (.inst T'.name qs l ps as') →
        CodataPositions q νs hI T' hI' as')
      (O : Term 0 [] → Observations → Observations → Prop)
      (hO : ∀ T' ∈ decl.codataTypes, ∀ (l : List (Level 0)) (_ : decl.AsMany qs l ps)
        (as' : InstanceArgs 0 [] decl.scope), Z T'.name (.inst T'.name qs l ps as') →
        ∀ o, ∃ o', O (.inst T'.name qs l ps as') o o')
      (step : ∀ T' ∈ decl.codataTypes, ∀ (l : List (Level 0)) (hI' : decl.AsMany qs l ps)
        (as' : InstanceArgs 0 [] decl.scope), Z T'.name (.inst T'.name qs l ps as') →
        ∀ o o' : Observations, O (.inst T'.name qs l ps as') o o' →
        ((T'.body hI.inst).substLevels hI'.levelSubst).AllProps → ∀ f : Observations,
        Observed sig ι (Nest.marks decl.names .inr) (innerNesting νs)
          ((T'.body hI.inst).substLevels hI'.levelSubst) as'.toSubst f o →
        ∀ (d : Name) (p q' ς : Grade) (ps' : List Parameter) (Ξ : Scope) (Θ : Telescope 0 Ξ ps')
          (B : Term 0 (Ξ.extend ps'.length)) (ψ : ResultOwnership Grade ps'.length)
          (hpos : ((T'.body hI.inst).substLevels hI'.levelSubst).Pos d p q' ς Ξ Θ B ψ)
          (ts₀ ts : Args 0 [] ps'),
        EqSubst sig ι (Context.empty.append (Θ.subst (hpos.obsSubst f as'.toSubst))) ts₀.toSubst
          ts.toSubst →
        (hpos.sort.quality = .prop → PropAtPositions sig
          (B.nest (Nest.marks decl.names .inr)
            (Nesting.liftN ps'.length (hpos.nesting (innerNesting νs))))
          (B.subst (Subst.append (hpos.obsSubst f as'.toSubst) ts₀.toSubst))) →
        Res sig ι k (innerBase q νs) (Sum.elim a fun D A _ _ => Z D A)
          (B.nest (Nest.marks decl.names .inr)
            (Nesting.liftN ps'.length (hpos.nesting (innerNesting νs))))
          (B.subst (Subst.append (hpos.obsSubst f as'.toSubst) ts₀.toSubst))
          ((o d ps').subst ts.toSubst) ((o' d ps').subst ts.toSubst)) :
      Res sig ι k q a (.inst νs) A t w
  /-- An instance of a data type of a sort of types: the action `Z` of its block relates to a
  constructor the same one, whose fields are resumed. -/
  | data {β : Type} {q : β → Nest Name} {a : ResumeAction β} {νs : List (Nest β)}
      {A t w : Term 0 []} {decl : TypeDeclaration} {D : Name}
      {T : DataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls : List (Level 0)} {ps : List Grade} {as : InstanceArgs 0 [] decl.scope}
      (h : sig.HasDataType D decl T) (hI : decl.AsMany qs ls ps)
      (hA : A = .inst D qs ls ps as) (hκ : hI.sort.quality = .type)
      (Z : ResumeAction Name) (hZ : Z D A t w)
      (hl : ∀ D A A' x x' y y', Term.LevelEquiv A A' → Term.Alike sig ι x x' →
        Term.Alike sig ι y y' → Z D A x y → Z D A' x' y')
      (hk : k → ∀ T' ∈ decl.dataTypes, ∀ (l : List (Level 0)) (hI' : decl.AsMany qs l ps)
        (as' : InstanceArgs 0 [] decl.scope) (x y : Term 0 []),
        Z T'.name (.inst T'.name qs l ps as') x y →
        DataPositions q νs hI T' hI' as')
      (hv : ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors, ∀ (l : List (Level 0))
        (_ : decl.AsMany qs l ps) (as' : InstanceArgs 0 [] decl.scope) (x y v : Term 0 [])
        (ts : Terms 0 []), Z T'.name (.inst T'.name qs l ps as') x y → Computesι sig ι x v →
        v.IsCtor T'.name c.name ts → ts.length = (c.params hI.inst).length →
        ∃ v' ws, Computesι sig ι y v' ∧ v'.IsCtor T'.name c.name ws ∧ ws.length = ts.length)
      (step : ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors, ∀ (l : List (Level 0))
        (hI' : decl.AsMany qs l ps) (as' : InstanceArgs 0 [] decl.scope) (x y v v' : Term 0 [])
        (ts ws : Terms 0 []),
        Z T'.name (.inst T'.name qs l ps as') x y → Computesι sig ι x v → Computesι sig ι y v' →
        v.IsCtor T'.name c.name ts → v'.IsCtor T'.name c.name ws →
        ts.length = (c.params hI.inst).length →
          ResFields sig ι k False (innerBase q νs) (Sum.elim a Z) (Nest.marks decl.names .inr)
            (innerNesting νs) ((c.fields hI.inst).substLevels hI'.levelSubst) as'.toSubst ts ws) :
      Res sig ι k q a (.inst νs) A t w
  /-- An instance of a proposition declared as a data type: at the instances of its block that `Z`
  holds of, any terms of the fields of a constructor are resumed by some, that `W` relates to
  them. -/
  | dataProp {β : Type} {q : β → Nest Name} {a : ResumeAction β} {νs : List (Nest β)}
      {A t w : Term 0 []} {decl : TypeDeclaration} {D : Name}
      {T : DataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls : List (Level 0)} {ps : List Grade} {as : InstanceArgs 0 [] decl.scope}
      (h : sig.HasDataType D decl T) (hI : decl.AsMany qs ls ps)
      (hA : A = .inst D qs ls ps as) (hκ : hI.sort.quality = .prop)
      (Z : Name → Term 0 [] → Prop) (hZ : Z D A)
      (hl : ∀ D A A', Term.LevelEquiv A A' → Z D A → Z D A')
      (hk : k → ∀ T' ∈ decl.dataTypes, ∀ (l : List (Level 0)) (hI' : decl.AsMany qs l ps)
        (as' : InstanceArgs 0 [] decl.scope),
        Z T'.name (.inst T'.name qs l ps as') →
        DataPositions q νs hI T' hI' as')
      (W : Term 0 [] → Name → Terms 0 [] → Terms 0 [] → Prop)
      (hW : ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors, ∀ (l : List (Level 0))
        (_ : decl.AsMany qs l ps) (as' : InstanceArgs 0 [] decl.scope) (ts : Terms 0 []),
        Z T'.name (.inst T'.name qs l ps as') → ts.length = (c.params hI.inst).length →
        ∃ ws, ws.length = ts.length ∧ W (.inst T'.name qs l ps as') c.name ts ws)
      (step : ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors, ∀ (l : List (Level 0))
        (hI' : decl.AsMany qs l ps) (as' : InstanceArgs 0 [] decl.scope) (ts ws : Terms 0 []),
        Z T'.name (.inst T'.name qs l ps as') → W (.inst T'.name qs l ps as') c.name ts ws →
        ts.length = (c.params hI.inst).length →
          ResFields sig ι k True (innerBase q νs) (Sum.elim a fun D A _ _ => Z D A)
            (Nest.marks decl.names .inr) (innerNesting νs)
            ((c.fields hI.inst).substLevels hI'.levelSubst) as'.toSubst ts ws) :
      Res sig ι k q a (.inst νs) A t w

/-- The terms `w̄` resume the terms `t̄` of the fields one by one, `Res`, at the types read at any
terms equal to `t̄` at the fields whose types have no position.
The proposition `s` says that the types with a position are propositions, as those of the fields of
a proposition are. -/
inductive ResFields (sig : Signature) (ι : Interpretation) (k : Prop) : Prop →
    {β : Type} → (β → Nest Name) → ResumeAction β → (Name → Option β) → {Γ : Scope} →
      Nesting β Γ → {ps : List Parameter} → Telescope 0 Γ ps → Subst 0 [] Γ → Terms 0 [] →
      Terms 0 [] → Prop where
  /-- No field. -/
  | nil {s : Prop} {β : Type} {q : β → Nest Name} {a : ResumeAction β} {m : Name → Option β}
      {Γ : Scope} {ν : Nesting β Γ} {θ : Subst 0 [] Γ} :
      ResFields sig ι k s q a m @ν .nil @θ .nil .nil
  /-- A field, whose term is resumed, followed by fields resumed at any such term of it. -/
  | cons {s : Prop} {β : Type} {q : β → Nest Name} {a : ResumeAction β} {m : Name → Option β}
      {Γ : Scope} {ν : Nesting β Γ} {θ : Subst 0 [] Γ} {q' : Grade} {p : Parameter}
      {ps : List Parameter}
      {A : Term 0 Γ} {Θ : Telescope 0 (.var :: Γ) ps} {t w : Term 0 []} {ts ws : Terms 0 []}
      (h : (s → PropAtPositions sig (A.nest m @ν) (A.subst θ)) →
        Res sig ι k q a (A.nest m @ν) (A.subst θ) t w)
      (hs : ∀ b, (A.nest m @ν = .plain → ValidEqTerm₀ sig ι b t (A.subst θ)) →
        ResFields sig ι k s q a m (Nesting.lift @ν) Θ (Subst.snoc (e := .var) θ b) ts ws) :
      ResFields sig ι k s q a m @ν (.cons q' p A Θ) @θ (.cons t ts) (.cons w ws)

end

/-! ## Composition of Two Resumptions -/

/-- The observations `o'` resume the observations `o` at each destructor, at the types read at the
observations `f` by the destructors before it. -/
def DesSteps (sig : Signature) (ι : Interpretation) (k : Prop) {β : Type}
    (q : β → Nest Name) (a : ResumeAction β) (m : Name → Option β) {Γ : Scope} (ν : Nesting β Γ)
    {ns : List Name} (ds : Destructors 0 Γ ns) (θ : Subst 0 [] Γ) (f o o' : Observations) : Prop :=
  ∀ (d : Name) (p q' ς : Grade) (ps : List Parameter) (Ξ : Scope) (Θ : Telescope 0 Ξ ps)
    (B : Term 0 (Ξ.extend ps.length)) (ψ : ResultOwnership Grade ps.length)
    (hpos : ds.Pos d p q' ς Ξ Θ B ψ) (ts₀ ts : Args 0 [] ps),
    EqSubst sig ι (Context.empty.append (Θ.subst (hpos.obsSubst f θ))) ts₀.toSubst ts.toSubst →
    (hpos.sort.quality = .prop → PropAtPositions sig
      (B.nest m (Nesting.liftN ps.length (hpos.nesting @ν)))
      (B.subst (Subst.append (hpos.obsSubst f θ) ts₀.toSubst))) →
    Res sig ι k q a (B.nest m (Nesting.liftN ps.length (hpos.nesting @ν)))
      (B.subst (Subst.append (hpos.obsSubst f θ) ts₀.toSubst))
      ((o d ps).subst ts.toSubst) ((o' d ps).subst ts.toSubst)

theorem Res.plain_inv {k : Prop} {β : Type} {q : β → Nest Name} {a : ResumeAction β} {ν : Nest β}
    {A t w : Term 0 []} (h : Res sig ι k q a ν A t w) (hν : ν = .plain) :
    ComputesToProp sig ι A ∨ Term.Alike sig ι w t := by
  cases h <;> cases hν
  assumption

theorem ValidEqTerm₀.resumed_right (hd : sig.Distinct) {b t w A : Term 0 []}
    (h : ValidEqTerm₀ sig ι b t A) (hw : ComputesToProp sig ι A ∨ Term.Alike sig ι w t) :
    ValidEqTerm₀ sig ι b w A :=
  (h.symm.congr_computes hd (hw.imp_right fun h z => (h z).symm)).symm

/-- The observations equal to `o` at the destructors whose results have no position are equal there
to the observations that resume `o`. -/
theorem Observed.resumed (hd : sig.Distinct) {k : Prop} {β : Type} {q : β → Nest Name}
    {a : ResumeAction β} {m : Name → Option β} {Γ : Scope} {ν : Nesting β Γ} {ns : List Name}
    {ds : Destructors 0 Γ ns} {θ : Subst 0 [] Γ} {f o o' : Observations}
    (h : Observed sig ι m @ν ds @θ f o) (hr : DesSteps sig ι k q a m @ν ds @θ f o o') :
    Observed sig ι m @ν ds @θ f o' := by
  intro d p q ς ps Ξ Θ B ψ hpos hB ts us hts
  obtain ⟨h₁, h₂⟩ := h d p q ς ps Ξ Θ B ψ hpos hB ts us hts
  exact ⟨h₁.resumed_right hd ((hr d p q ς ps Ξ Θ B ψ hpos ts us hts
    fun _ h => absurd hB h).plain_inv hB), h₂⟩

mutual

/-- Two resumptions along the same nesting compose, when their actions compose at each position: the
types of both are those of the target, so that the second reads those of the first. -/
theorem Res.comp (hd : sig.Distinct) {k k' : Prop}
    {β : Type} {q q₂ : β → Nest Name} {a a' a'' : ResumeAction β} {ν : Nest β}
    {A t u w : Term 0 []}
    (ha : ∀ b A x y z, a b A x y → a' b A y z → a'' b A x z) :
    Res sig ι k q a ν A t u → Res sig ι k' q₂ a' ν A u w → Res sig ι k q a'' ν A t w
  | .plain h, h' => by
    refine .plain ?_
    rcases h with h | h
    · exact .inl h
    · exact (h'.plain_inv rfl).imp_right fun h' z => (h' z).trans (h z)
  | .direct h, h' => by
    cases h' with
    | direct h' => exact .direct (ha _ _ _ _ _ h h')
  | .codata hT hI hA hκ Z hZ hl hk hv step, h' => by
    cases h' with
    | data hT' _ hA' => exact (hd.inst_data_codata hT' hT (hA'.symm.trans hA)).elim
    | dataProp hT' _ hA' => exact (hd.inst_data_codata hT' hT (hA'.symm.trans hA)).elim
    | codataProp hT' _ hA' hκ' =>
      obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.codataInst_unique hT hT' (hA.symm.trans hA')
      exact nomatch hκ.symm.trans hκ'
    | codata hT' _ hA' _ Z' hZ' hl' _ hv' step' =>
      obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.codataInst_unique hT hT' (hA.symm.trans hA')
      refine .codata hT hI hA hκ (fun D A x z => ∃ y, Z D A x y ∧ Z' D A y z) ⟨u, hZ, hZ'⟩
        (fun D A A' x x' z z' hA hx hz ⟨y, h, h'⟩ =>
          ⟨y, hl _ _ _ _ _ _ _ hA hx (fun _ => .rfl) h,
            hl' _ _ _ _ _ _ _ hA (fun _ => .rfl) hz h'⟩)
        (fun h T' hT' l hI' as' x z ⟨y, hxy, _⟩ => hk h T' hT' l hI' as' x y hxy)
        (fun T' hT' A x z v o ⟨y, hxy, hyz⟩ hx ho =>
          have ⟨_, _, hy, ho'⟩ := hv T' hT' A x y v o hxy hx ho
          hv' T' hT' A y z _ _ hyz hy ho') ?_
      rintro T' hT' l hIl as' x z v v₂ o o₂ ⟨y, hxy, hyz⟩ hx hz ho ho₂ f hf d p q ς ps' Ξ Θ B ψ hpos
        ts₀ ts hts hs
      obtain ⟨v₁, o₁, hy, ho₁⟩ := hv T' hT' _ x y _ _ hxy hx ho
      refine Res.comp hd ?_ (step T' hT' l hIl as' x y v v₁ o o₁ hxy hx hy ho ho₁ f hf d p q ς ps'
        Ξ Θ B ψ hpos ts₀ ts hts hs)
        (step' T' hT' l hIl as' y z v₁ v₂ o₁ o₂ hyz hy hz ho₁ ho₂ f (hf.resumed hd
          (step T' hT' l hIl as' x y v v₁ o o₁ hxy hx hy ho ho₁ f hf)) d p q ς ps' Ξ Θ
          B ψ hpos ts₀ ts hts hs)
      rintro (b | D) A x y z h h'
      · exact ha b A x y z h h'
      · exact ⟨y, h, h'⟩
  | .codataProp hT hI hA hκ Z hZ hl hk O hO step, h' => by
    cases h' with
    | data hT' _ hA' => exact (hd.inst_data_codata hT' hT (hA'.symm.trans hA)).elim
    | dataProp hT' _ hA' => exact (hd.inst_data_codata hT' hT (hA'.symm.trans hA)).elim
    | codata hT' _ hA' hκ' =>
      obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.codataInst_unique hT hT' (hA.symm.trans hA')
      exact nomatch hκ.symm.trans hκ'
    | codataProp hT' _ hA' _ Z' hZ' hl' _ O' hO' step' =>
      obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.codataInst_unique hT hT' (hA.symm.trans hA')
      refine .codataProp hT hI hA hκ (fun D A => Z D A ∧ Z' D A) ⟨hZ, hZ'⟩
        (fun D A A' hA ⟨h, h'⟩ => ⟨hl _ _ _ hA h, hl' _ _ _ hA h'⟩)
        (fun h T' hT' l hI' as' hz => hk h T' hT' l hI' as' hz.1)
        (fun A o o₂ => ∃ o₁, O A o o₁ ∧ O' A o₁ o₂) (fun T' hT' l hI' as' hz o =>
          have ⟨o₁, h₁⟩ := hO T' hT' l hI' as' hz.1 o
          have ⟨o₂, h₂⟩ := hO' T' hT' l hI' as' hz.2 o₁
          ⟨o₂, o₁, h₁, h₂⟩) ?_
      rintro T' hT' l hIl as' ⟨hz, hz'⟩ o o₂ ⟨o₁, h₁, h₂⟩ hq f hf d p q ς ps' Ξ Θ B ψ hpos ts₀ ts
        hts hs
      refine Res.comp hd ?_
        (step T' hT' l hIl as' hz o o₁ h₁ hq f hf d p q ς ps' Ξ Θ B ψ hpos ts₀ ts hts hs)
        (step' T' hT' l hIl as' hz' o₁ o₂ h₂ hq f (hf.resumed hd
          (step T' hT' l hIl as' hz o o₁ h₁ hq f hf)) d p q ς ps' Ξ Θ B ψ hpos ts₀ ts hts hs)
      rintro (b | D) A x y z h h'
      · exact ha b A x y z h h'
      · exact ⟨h, h'⟩
  | .data hT hI hA hκ Z hZ hl hk hv step, h' => by
    cases h' with
    | codata hT' _ hA' => exact (hd.inst_data_codata hT hT' (hA.symm.trans hA')).elim
    | codataProp hT' _ hA' => exact (hd.inst_data_codata hT hT' (hA.symm.trans hA')).elim
    | dataProp hT' _ hA' hκ' =>
      obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.dataInst_unique hT hT' (hA.symm.trans hA')
      exact nomatch hκ.symm.trans hκ'
    | data hT' _ hA' _ Z' hZ' hl' _ hv' step' =>
      obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.dataInst_unique hT hT' (hA.symm.trans hA')
      refine .data hT hI hA hκ (fun D A x z => ∃ y, Z D A x y ∧ Z' D A y z) ⟨u, hZ, hZ'⟩
        (fun D A A' x x' z z' hA hx hz ⟨y, h, h'⟩ =>
          ⟨y, hl _ _ _ _ _ _ _ hA hx (fun _ => .rfl) h,
            hl' _ _ _ _ _ _ _ hA (fun _ => .rfl) hz h'⟩)
        (fun h T' hT' l hI' as' x z ⟨y, hxy, _⟩ => hk h T' hT' l hI' as' x y hxy)
        (fun T' hT' c hc l hI' as' x z v ts ⟨y, hxy, hyz⟩ hx hts hn =>
          have ⟨v₁, us, hy, hus, hu⟩ := hv T' hT' c hc l hI' as' x y v ts hxy hx hts hn
          have ⟨v₂, ws, hz, hws, hw⟩ := hv' T' hT' c hc l hI' as' y z v₁ us hyz hy hus (hu.trans hn)
          ⟨v₂, ws, hz, hws, hw.trans hu⟩) ?_
      rintro T' hT' c hc l hIl as' x z v v₂ ts ws ⟨y, hxy, hyz⟩ hx hz hts hws hn
      obtain ⟨v₁, us, hy, hus, hu⟩ := hv T' hT' c hc l hIl as' x y v ts hxy hx hts hn
      refine ResFields.comp hd ?_ (step T' hT' c hc l hIl as' x y v v₁ ts us hxy hx hy hts hus hn)
        (step' T' hT' c hc l hIl as' y z v₁ v₂ us ws hyz hy hz hus hws (hu.trans hn))
      rintro (b | D) A x y z h h'
      · exact ha b A x y z h h'
      · exact ⟨y, h, h'⟩
  | .dataProp hT hI hA hκ Z hZ hl hk W hW step, h' => by
    cases h' with
    | codata hT' _ hA' => exact (hd.inst_data_codata hT hT' (hA.symm.trans hA')).elim
    | codataProp hT' _ hA' => exact (hd.inst_data_codata hT hT' (hA.symm.trans hA')).elim
    | data hT' _ hA' hκ' =>
      obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.dataInst_unique hT hT' (hA.symm.trans hA')
      exact nomatch hκ.symm.trans hκ'
    | dataProp hT' _ hA' _ Z' hZ' hl' _ W' hW' step' =>
      obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.dataInst_unique hT hT' (hA.symm.trans hA')
      refine .dataProp hT hI hA hκ (fun D A => Z D A ∧ Z' D A) ⟨hZ, hZ'⟩
        (fun D A A' hA ⟨h, h'⟩ => ⟨hl _ _ _ hA h, hl' _ _ _ hA h'⟩)
        (fun h T' hT' l hI' as' hz => hk h T' hT' l hI' as' hz.1)
        (fun A c ts ws => ∃ us, us.length = ts.length ∧ W A c ts us ∧ W' A c us ws)
        (fun T' hT' c hc l hI' as' ts hz hn =>
          have ⟨us, hu, h₁⟩ := hW T' hT' c hc l hI' as' ts hz.1 hn
          have ⟨ws, hw, h₂⟩ := hW' T' hT' c hc l hI' as' us hz.2 (hu.trans hn)
          ⟨ws, hw.trans hu, us, hu, h₁, h₂⟩) ?_
      rintro T' hT' c hc l hIl as' ts ws ⟨hz, hz'⟩ ⟨us, hu, h₁, h₂⟩ hn
      refine ResFields.comp hd ?_ (step T' hT' c hc l hIl as' ts us hz h₁ hn)
        (step' T' hT' c hc l hIl as' us ws hz' h₂ (hu.trans hn))
      rintro (b | D) A x y z h h'
      · exact ha b A x y z h h'
      · exact ⟨h, h'⟩
termination_by structural h _ => h

/-- Two resumptions of the fields compose, when their actions compose at each position. -/
theorem ResFields.comp (hd : sig.Distinct) {k k' s : Prop}
    {β : Type} {q q₂ : β → Nest Name} {a a' a'' : ResumeAction β} {m : Name → Option β} {Γ : Scope}
    {ν : Nesting β Γ} {ps : List Parameter} {Θ : Telescope 0 Γ ps} {θ : Subst 0 [] Γ}
    {ts us ws : Terms 0 []}
    (ha : ∀ b A x y z, a b A x y → a' b A y z → a'' b A x z) :
    ResFields sig ι k s q a m @ν Θ @θ ts us → ResFields sig ι k' s q₂ a' m @ν Θ @θ us ws →
      ResFields sig ι k s q a'' m @ν Θ @θ ts ws
  | .nil, h' => by
    cases h'
    exact .nil
  | .cons h hs, h' => by
    cases h' with
    | cons h' hs' =>
      exact .cons (fun hp => (h hp).comp hd ha (h' hp)) fun b hb => ResFields.comp hd ha (hs b hb)
        (hs' b fun hν => (hb hν).resumed_right hd ((h fun _ h => absurd hν h).plain_inv hν))
termination_by structural h _ => h

end

/-- The two passes of a map at the result of a destructor are one resumption: the first pass resumes
the positions of the arguments, and gives the types of the block new states, by `next`, which the
second one resumes into the corecursor of the map, keeping the positions of the arguments. -/
theorem Res.two_passes (hd : sig.Distinct) {k k' : Prop} {β : Type} {q q' : β ⊕ Name → Nest Name}
    {a : ResumeAction β} {next map : ResumeAction Name} {ν : Nest (β ⊕ Name)} {A t u w : Term 0 []}
    (ha : ∀ b A x y z, a b A x y → Term.Alike sig ι z y → a b A x z)
    (h₁ : Res sig ι k q (Sum.elim a next) ν A t u)
    (h₂ : Res sig ι k' q' (Sum.elim (fun _ _ y z => Term.Alike sig ι z y)
      fun D A y z => ∀ x, next D A x y → map D A x z) ν A u w) :
    Res sig ι k q (Sum.elim a map) ν A t w :=
  h₁.comp hd (by
    rintro (b | D) A x y z h h'
    · exact ha b A x y z h h'
    · exact h' x h) h₂

/-! ## Terms Related at the Types of the Positions -/

theorem Term.positionsIn_ofArgs_inst_inv {names : List Name} {κ : Universe 0} {r χ : Grade}
    {Ss : States 0 []} {νs : List (Nest Name)} {A : Term 0 []} {Δ : Scope} {D : Name}
    {qs : List Quality} {ls : List (Level 0)} {ps : List Grade} {as₀ : InstanceArgs 0 [] Δ}
    (h : A.positionsIn names κ r χ Ss (Nest.ofArgs νs) = .inst D qs ls ps as₀) :
    ∃ as : InstanceArgs 0 [] Δ, A = .inst D qs ls ps as ∧
      as₀ = InstanceArgs.positionsIn names κ r Ss νs as := by
  cases A with
  | inst D' qs' ls' ps' as' =>
    rw [Term.positionsIn_ofArgs_inst] at h
    cases h
    exact ⟨as', rfl, rfl⟩
  | _ =>
    unfold Nest.ofArgs at h
    split at h <;> simp only [Term.positionsIn] at h <;> exact nomatch h

section Related

variable (sig ι) (names : List Name) (κ : Universe 0) (r : Grade) (Ss : States 0 [])

/-- At each position `b` of a type `A`, the relation `R` relates the terms that the actions `a₁` and
`a₂` give for two terms related at the nesting `σ b` of the type that `A` becomes at the types of
the positions of the states, `Term.positionsIn` at the nesting `q b`, and relates any two terms when
`A` is a proposition. -/
def RelatesResumptions {β : Type} (q : β → Nest Name) (σ : β → Nest NestLeaf)
    (a₁ a₂ : ResumeAction β) (R : β → NestLeaf) : Prop :=
  ∀ b A x₁ x₂ y₁ y₂,
    NestEq sig ι (σ b) (A.positionsIn names κ r Grade.one Ss (q b)) x₁ x₂ →
    a₁ b A x₁ y₁ → a₂ b A x₂ y₂ → R b A y₁ y₂ ∧ ∀ k, A.IsTypeOfSort sig .prop k → ∀ y y', R b A y y'

/-- `DesSource`, at types read in the target of a resumption, whose positions `q` gives the types of
the positions of the states: the positions `σ` relate the results at these types. -/
def DesSourceAt {β : Type} (q : β → Nest Name) (σ : β → Nest NestLeaf) (m : Name → Option β)
    {Γ : Scope} (ν : Nesting β Γ) {ns : List Name} (ds : Destructors 0 Γ ns) (θ : Subst 0 [] Γ)
    (o₁ o₂ : Observations) : Prop :=
  ∀ (d : Name) (p q' ς : Grade) (ps : List Parameter) (Ξ : Scope) (Θ : Telescope 0 Ξ ps)
    (B : Term 0 (Ξ.extend ps.length)) (ψ : ResultOwnership Grade ps.length)
    (hpos : ds.Pos d p q' ς Ξ Θ B ψ) (ts us : Args 0 [] ps),
    EqSubst sig ι (Context.empty.append (Θ.subst (hpos.obsSubst o₁ θ))) ts.toSubst us.toSubst →
    NestEq sig ι ((B.nest m (Nesting.liftN ps.length (hpos.nesting @ν))).bind σ)
        ((B.subst (Subst.append (hpos.obsSubst o₁ θ) ts.toSubst)).positionsIn names κ r Grade.one Ss
          ((B.nest m (Nesting.liftN ps.length (hpos.nesting @ν))).bind q))
        ((o₁ d ps).subst ts.toSubst) ((o₂ d ps).subst us.toSubst) ∧
      (B.nest m (Nesting.liftN ps.length (hpos.nesting @ν)) = .plain →
        ValidEqTerm₀ sig ι ((o₁ d ps).subst ts.toSubst) ((o₁ d ps).subst us.toSubst)
            (B.subst (Subst.append (hpos.obsSubst o₁ θ) ts.toSubst)) ∧
          (hpos.sort.quality = .prop →
            ComputesToProp sig ι (B.subst (Subst.append (hpos.obsSubst o₁ θ) ts.toSubst))))

/-- `TelSource`, at types read in the target of a resumption, whose positions `q` gives the types of
the positions of the states: the positions `σ` relate the fields at these types. -/
def TelSourceAt {β : Type} (q : β → Nest Name) (σ : β → Nest NestLeaf) (m : Name → Option β) :
    {Γ : Scope} → Nesting β Γ → {ps : List Parameter} → Telescope 0 Γ ps → Subst 0 [] Γ →
      Terms 0 [] → Terms 0 [] → Prop
  | _, _, [], .nil, _, .nil, .nil => True
  | _, ν, _ :: _, .cons _ _ A Θ, θ, .cons t ts, .cons u us =>
    NestEq sig ι ((A.nest m @ν).bind σ) ((A.subst θ).positionsIn names κ r Grade.one Ss
        ((A.nest m @ν).bind q)) t u ∧
      (A.nest m @ν = .plain → ValidEqTerm₀ sig ι t t (A.subst θ)) ∧
      TelSourceAt q σ m (Nesting.lift @ν) Θ (Subst.snoc (e := .var) θ t) ts us
  | _, _, _, _, _, _, _ => False

variable {sig ι names κ r Ss}

/-- The results of destructors strictly positive in the variables with a position are related at the
types of the positions of the states in place of these variables. -/
theorem DesSource.sourceAt {β : Type} {q : β → Nest Name} {σ : β → Nest NestLeaf}
    {m : Name → Option β} {m₀ : Name → Option NestLeaf} {Γ : Scope} {ν : Nesting β Γ}
    {τ₀ : Nesting NestLeaf Γ} {Λ : Nesting Name Γ} {ns : List Name} {ds : Destructors 0 Γ ns}
    {θ θ₀ : Subst 0 [] Γ} {o₁ o₂ : Observations}
    (h : DesSource sig ι m₀ @τ₀ ds @θ₀ o₁ o₂) (hm : Nest.MarksBind σ m m₀)
    (hν : ∀ (e : Scope.Entry) (x : Var Γ e), (ν x).bind σ = τ₀ x)
    (hds : DesPositions q m @ν @Λ ds)
    (hθ : Subst.PositionsOf names κ r Grade.one Ss Λ θ θ₀) :
    DesSourceAt sig ι names κ r Ss q σ m @ν ds @θ o₁ o₂ := by
  intro d p q' ς ps Ξ Θ B ψ hpos ts us hts
  have hB := hpos.nest_of_nestInAt (Nest.bind q) hds.2
  have hτ := Term.nest_bind σ hm (Nesting.liftN_bind σ ps.length (hpos.nesting_bind σ hν)) B
  have hφ := hpos.positionsOf o₁ hθ
  have hΘ : Θ.subst (hpos.obsSubst o₁ θ₀) = Θ.subst (hpos.obsSubst o₁ θ) :=
    Telescope.subst_eq_of_avoids fun {e} y => by
      by_cases hy : hpos.nesting @Λ y = .plain
      · have he := (hφ e y).2
        dsimp only at he
        rw [he, hy, Term.positionsIn_plain]
        exact .inl rfl
      · exact .inr (hpos.avoids hds.1 e y hy)
  have hB' := Term.subst_positionsOf Level.var B (hφ.append ts.toSubst) (hpos.positive hds.1)
  rw [Term.substLevels_var, hB] at hB'
  obtain ⟨h₁, h₂⟩ := h d p q' ς ps Ξ Θ B ψ hpos ts us (hΘ ▸ hts)
  rw [← hτ, hB'] at h₁
  refine ⟨h₁, fun hp => ?_⟩
  rw [hB', hp] at h₂
  simp only [Nest.bind, Term.positionsIn_plain] at h₂
  exact h₂ (by rw [← hτ, hp]; rfl)

theorem DesSourceAt.observed_left {β : Type} {q : β → Nest Name} {σ : β → Nest NestLeaf}
    {m : Name → Option β} {Γ : Scope} {ν : Nesting β Γ} {ns : List Name} {ds : Destructors 0 Γ ns}
    {θ : Subst 0 [] Γ} {o₁ o₂ : Observations}
    (h : DesSourceAt sig ι names κ r Ss q σ m @ν ds @θ o₁ o₂) :
    Observed sig ι m @ν ds @θ o₁ o₁ := fun d p q' ς ps Ξ Θ B ψ hpos hp ts us hts =>
  (h d p q' ς ps Ξ Θ B ψ hpos ts us hts).2 hp

theorem DesSourceAt.observed_right (hd : sig.Distinct) {β : Type} {q : β → Nest Name}
    {σ : β → Nest NestLeaf}
    {m : Name → Option β} {Γ : Scope} {ν : Nesting β Γ} {ns : List Name} {ds : Destructors 0 Γ ns}
    {θ : Subst 0 [] Γ} {o₁ o₂ : Observations}
    (h : DesSourceAt sig ι names κ r Ss q σ m @ν ds @θ o₁ o₂) :
    Observed sig ι m @ν ds @θ o₁ o₂ := fun d p q' ς ps Ξ Θ B ψ hpos hp ts us hts => by
  obtain ⟨h₁, h₂⟩ := h d p q' ς ps Ξ Θ B ψ hpos ts us hts
  rw [hp] at h₁
  simp only [Nest.bind, Term.positionsIn_plain] at h₁
  exact ⟨(NestEq.plain_iff hd).1 h₁, (h₂ hp).2⟩

/-- The fields strictly positive in the variables with a position are related at the types of the
positions of the states in place of these variables. -/
theorem TelSource.sourceAt {β : Type} {q : β → Nest Name} {σ : β → Nest NestLeaf}
    {m : Name → Option β} {m₀ : Name → Option NestLeaf} (hm : Nest.MarksBind σ m m₀) :
    {ps : List Parameter} → {Γ : Scope} → {ν : Nesting β Γ} →
    {τ₀ : Nesting NestLeaf Γ} → {Λ : Nesting Name Γ} → {Θ : Telescope 0 Γ ps} →
    {θ θ₀ : Subst 0 [] Γ} → {ts us : Terms 0 []} →
    TelSource sig ι m₀ @τ₀ Θ @θ₀ ts us →
    (∀ (e : Scope.Entry) (x : Var Γ e), (ν x).bind σ = τ₀ x) →
    TelPositions q m @ν @Λ Θ → Subst.PositionsOf names κ r Grade.one Ss Λ θ θ₀ →
    TelSourceAt sig ι names κ r Ss q σ m @ν Θ @θ ts us
  | [], _, _, _, _, .nil, _, _, ts, us, h, _, _, _ => by
    cases ts <;> cases us <;> first | trivial | exact h.elim
  | _ :: _, _, ν, _, Λ, .cons _ _ A Θ, θ, θ₀, ts, us, h, hν, hΘ, hθ => by
    cases ts with
    | nil => exact h.elim
    | cons t ts =>
    cases us with
    | nil => exact h.elim
    | cons u us =>
    obtain ⟨h₁, h₂, h₃⟩ := h
    have hA : A.nest (fun _ => none) @Λ = (A.nest m @ν).bind q := hΘ.2 0
    have hτ := Term.nest_bind σ hm hν A
    have hA' := Term.subst_positionsOf Level.var A hθ fun e x hx => (hΘ.1 e x hx).cons_inv.1
    rw [Term.substLevels_var, hA] at hA'
    rw [← hτ, hA'] at h₁
    refine ⟨h₁, fun hp => ?_, ?_⟩
    · have h₂ := h₂ (by rw [← hτ, hp]; rfl)
      rw [hA', hp] at h₂
      simpa only [Nest.bind, Term.positionsIn_plain] using h₂
    · exact TelSource.sourceAt hm h₃ (Nesting.lift_bind σ hν)
        ⟨fun e x hx => by
          cases x with
          | zero => exact absurd rfl hx
          | succ x => exact (hΘ.1 e x hx).cons_inv.2, fun i => hΘ.2 (i + 1)⟩
        (hθ.snoc (e₀ := .var) t)

theorem NestRel.prop_all {n : Nat} {A : Term 0 []} {F : TermRel}
    (hF : NestRel sig ι n (fun m _ => levelRel sig ι m) .prop .plain A F) {t u : Term 0 []}
    (h : F t u) (x y : Term 0 []) : F x y := by
  cases hF with
  | plain hA hF =>
    cases hF with
    | univ hs _ | univBelow hs _ _ _ => exact nomatch hs
    | prop _ | propBelow _ _ _ => exact h

theorem TelSource.length_eq {m : Name → Option NestLeaf} :
    {ps : List Parameter} → {Γ : Scope} → {ν : Nesting NestLeaf Γ} → {Θ : Telescope 0 Γ ps} →
      {θ : Subst 0 [] Γ} → {ts us : Terms 0 []} → TelSource sig ι m @ν Θ @θ ts us →
      ts.length = ps.length
  | [], _, _, .nil, _, ts, us, h => by
    cases ts <;> cases us <;> first | rfl | exact h.elim
  | _ :: _, _, _, .cons _ _ _ _, _, ts, us, h => by
    cases ts with
    | nil => exact h.elim
    | cons t ts =>
    cases us with
    | nil => exact h.elim
    | cons u us => exact congrArg (· + 1) (TelSource.length_eq h.2.2)

theorem TelSource.length_eq_right {m : Name → Option NestLeaf} :
    {ps : List Parameter} → {Γ : Scope} → {ν : Nesting NestLeaf Γ} → {Θ : Telescope 0 Γ ps} →
      {θ : Subst 0 [] Γ} → {ts us : Terms 0 []} → TelSource sig ι m @ν Θ @θ ts us →
      us.length = ps.length
  | [], _, _, .nil, _, ts, us, h => by
    cases ts <;> cases us <;> first | rfl | exact h.elim
  | _ :: _, _, _, .cons _ _ _ _, _, ts, us, h => by
    cases ts with
    | nil => exact h.elim
    | cons t ts =>
    cases us with
    | nil => exact h.elim
    | cons u us => exact congrArg (· + 1) (TelSource.length_eq_right h.2.2)

/-! ## Resumption at an Instance of a Declared Type -/

theorem innerNesting_map {β γ : Type} {Δ : Scope} (g : β ⊕ Name → γ) (νs : List (Nest β))
    (e : Scope.Entry) (x : Var Δ e) :
    (innerNesting νs x).map g = Nesting.ofArgs (Nest.mapList (fun b => g (.inl b)) νs) x := by
  rw [innerNesting, Nesting.map, Nest.map_map, Nesting.ofArgs_map]

theorem innerNesting_bind {β γ : Type} {Δ : Scope} (g : β ⊕ Name → Nest γ) (νs : List (Nest β))
    (e : Scope.Entry) (x : Var Δ e) :
    (innerNesting νs x).bind g = Nesting.ofArgs (Nest.bindList (fun b => g (.inl b)) νs) x := by
  rw [innerNesting, Nesting.map, Nest.map_bind, Nesting.ofArgs_bind]

section

variable {decl : TypeDeclaration} {D : Name} {qs : List Quality} {ls : List (Level 0)}
  {ps : List Grade} {k : Prop} {β : Type} {q : β → Nest Name} {a : ResumeAction β}
  {νs : List (Nest β)} {as : InstanceArgs 0 [] decl.scope} {t w : Term 0 []}

theorem Term.IsTypeOfSort.inst_not_prop (hd : sig.Distinct) (h : .typeDeclaration decl ∈ sig)
    (hD : D ∈ decl.names) (hI : decl.AsMany qs ls ps) (hκ : hI.sort.quality = .type)
    {n : Nat} (h' : (Term.inst D qs ls ps as).IsTypeOfSort sig .prop n) : False :=
  nomatch hκ.symm.trans ((Term.IsTypeOfSort.inst h hD hI rfl).unique hd h').1

/-- The resumption at an instance of a codata type of a sort of types: its action, whose
observations are resumed. -/
theorem Res.codata_inv (hd : sig.Distinct)
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} (h : sig.HasCodataType D decl T)
    (hI : decl.AsMany qs ls ps) (hκ : hI.sort.quality = .type)
    (hr : Res sig ι k q a (.inst νs) (.inst D qs ls ps as) t w) :
    ∃ Z : ResumeAction Name, Z D (.inst D qs ls ps as) t w ∧
      (∀ D A A' x x' y y', Term.LevelEquiv A A' → Term.Alike sig ι x x' →
        Term.Alike sig ι y y' → Z D A x y → Z D A' x' y') ∧
      (k → ∀ T' ∈ decl.codataTypes, ∀ (l : List (Level 0)) (hI' : decl.AsMany qs l ps)
        (as' : InstanceArgs 0 [] decl.scope) (x y : Term 0 []),
        Z T'.name (.inst T'.name qs l ps as') x y →
        CodataPositions q νs hI T' hI' as') ∧
      (∀ T' ∈ decl.codataTypes, ∀ A x y v o, Z T'.name A x y → Computesι sig ι x v →
        v.CorecObservations T'.name o →
        ∃ v' o', Computesι sig ι y v' ∧ v'.CorecObservations T'.name o') ∧
      ∀ T' ∈ decl.codataTypes, ∀ (l : List (Level 0)) (hI' : decl.AsMany qs l ps)
        (as' : InstanceArgs 0 [] decl.scope) (x y v v' : Term 0 []) (o o' : Observations),
        Z T'.name (.inst T'.name qs l ps as') x y →
        Computesι sig ι x v → Computesι sig ι y v' →
        v.CorecObservations T'.name o → v'.CorecObservations T'.name o' →
        ∀ f : Observations, Observed sig ι (Nest.marks decl.names .inr) (innerNesting νs)
          ((T'.body hI.inst).substLevels hI'.levelSubst) as'.toSubst f o →
        DesSteps sig ι k (innerBase q νs) (Sum.elim a Z) (Nest.marks decl.names .inr)
          (innerNesting νs) ((T'.body hI.inst).substLevels hI'.levelSubst) as'.toSubst f o o' := by
  cases hr with
  | data h' _ hA | dataProp h' _ hA => exact (hd.inst_data_codata h' h hA.symm).elim
  | codataProp h' _ hA hκ' =>
    obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.codataInst_unique h h' hA
    exact nomatch hκ.symm.trans hκ'
  | codata h' _ hA _ Z hZ hl hk hv step =>
    obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.codataInst_unique h h' hA
    exact ⟨Z, hZ, hl, hk, hv, step⟩

/-- The resumption at an instance of a proposition declared as a codata type: the instances that it
reaches, any observations at which are resumed by some. -/
theorem Res.codataProp_inv (hd : sig.Distinct)
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} (h : sig.HasCodataType D decl T)
    (hI : decl.AsMany qs ls ps) (hκ : hI.sort.quality = .prop)
    (hr : Res sig ι k q a (.inst νs) (.inst D qs ls ps as) t w) :
    ∃ Z : Name → Term 0 [] → Prop, Z D (.inst D qs ls ps as) ∧
      (∀ D A A', Term.LevelEquiv A A' → Z D A → Z D A') ∧
      (k → ∀ T' ∈ decl.codataTypes, ∀ (l : List (Level 0)) (hI' : decl.AsMany qs l ps)
        (as' : InstanceArgs 0 [] decl.scope), Z T'.name (.inst T'.name qs l ps as') →
        CodataPositions q νs hI T' hI' as') ∧
      ∀ T' ∈ decl.codataTypes, ∀ (l : List (Level 0)) (hI' : decl.AsMany qs l ps)
        (as' : InstanceArgs 0 [] decl.scope), Z T'.name (.inst T'.name qs l ps as') →
        ((T'.body hI.inst).substLevels hI'.levelSubst).AllProps →
        ∀ o, ∃ o', ∀ f : Observations,
          Observed sig ι (Nest.marks decl.names .inr) (innerNesting νs)
          ((T'.body hI.inst).substLevels hI'.levelSubst) as'.toSubst f o →
        DesSteps sig ι k (innerBase q νs) (Sum.elim a fun D A _ _ => Z D A)
          (Nest.marks decl.names .inr) (innerNesting νs)
          ((T'.body hI.inst).substLevels hI'.levelSubst) as'.toSubst f o o' := by
  cases hr with
  | data h' _ hA | dataProp h' _ hA => exact (hd.inst_data_codata h' h hA.symm).elim
  | codata h' _ hA hκ' =>
    obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.codataInst_unique h h' hA
    exact nomatch hκ.symm.trans hκ'
  | codataProp h' _ hA _ Z hZ hl hk O hO step =>
    obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.codataInst_unique h h' hA
    exact ⟨Z, hZ, hl, hk, fun T' hT' l hI' as' hz hq o =>
      have ⟨o', ho⟩ := hO T' hT' l hI' as' hz o
      ⟨o', step T' hT' l hI' as' hz o o' ho hq⟩⟩

/-- The resumption at an instance of a data type of a sort of types: its action, whose constructors
are resumed to the same ones. -/
theorem Res.data_inv (hd : sig.Distinct)
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} (h : sig.HasDataType D decl T)
    (hI : decl.AsMany qs ls ps) (hκ : hI.sort.quality = .type)
    (hr : Res sig ι k q a (.inst νs) (.inst D qs ls ps as) t w) :
    ∃ Z : ResumeAction Name, Z D (.inst D qs ls ps as) t w ∧
      (∀ D A A' x x' y y', Term.LevelEquiv A A' → Term.Alike sig ι x x' →
        Term.Alike sig ι y y' → Z D A x y → Z D A' x' y') ∧
      (k → ∀ T' ∈ decl.dataTypes, ∀ (l : List (Level 0)) (hI' : decl.AsMany qs l ps)
        (as' : InstanceArgs 0 [] decl.scope) (x y : Term 0 []),
        Z T'.name (.inst T'.name qs l ps as') x y →
        DataPositions q νs hI T' hI' as') ∧
      ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors, ∀ (l : List (Level 0))
        (hI' : decl.AsMany qs l ps) (as' : InstanceArgs 0 [] decl.scope) (x y v : Term 0 [])
        (ts : Terms 0 []), Z T'.name (.inst T'.name qs l ps as') x y → Computesι sig ι x v →
        v.IsCtor T'.name c.name ts → ts.length = (c.params hI.inst).length →
        ∃ v' ws, Computesι sig ι y v' ∧ v'.IsCtor T'.name c.name ws ∧
          ResFields sig ι k False (innerBase q νs) (Sum.elim a Z) (Nest.marks decl.names .inr)
            (innerNesting νs) ((c.fields hI.inst).substLevels hI'.levelSubst) as'.toSubst ts
            ws := by
  cases hr with
  | codata h' _ hA | codataProp h' _ hA => exact (hd.inst_data_codata h h' hA).elim
  | dataProp h' _ hA hκ' =>
    obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.dataInst_unique h h' hA
    exact nomatch hκ.symm.trans hκ'
  | data h' _ hA _ Z hZ hl hk hv step =>
    obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.dataInst_unique h h' hA
    exact ⟨Z, hZ, hl, hk, fun T' hT' c hc l hI' as' x y v ts hz hx hts hn =>
      have ⟨v', ws, hy, hws, _⟩ := hv T' hT' c hc l hI' as' x y v ts hz hx hts hn
      ⟨v', ws, hy, hws, step T' hT' c hc l hI' as' x y v v' ts ws hz hx hy hts hws hn⟩⟩

/-- The resumption at an instance of a proposition declared as a data type: the instances that it
reaches, any terms of the fields at which are resumed by some. -/
theorem Res.dataProp_inv (hd : sig.Distinct)
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} (h : sig.HasDataType D decl T)
    (hI : decl.AsMany qs ls ps) (hκ : hI.sort.quality = .prop)
    (hr : Res sig ι k q a (.inst νs) (.inst D qs ls ps as) t w) :
    ∃ Z : Name → Term 0 [] → Prop, Z D (.inst D qs ls ps as) ∧
      (∀ D A A', Term.LevelEquiv A A' → Z D A → Z D A') ∧
      (k → ∀ T' ∈ decl.dataTypes, ∀ (l : List (Level 0)) (hI' : decl.AsMany qs l ps)
        (as' : InstanceArgs 0 [] decl.scope),
        Z T'.name (.inst T'.name qs l ps as') →
        DataPositions q νs hI T' hI' as') ∧
      ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors, ∀ (l : List (Level 0))
        (hI' : decl.AsMany qs l ps) (as' : InstanceArgs 0 [] decl.scope) (ts : Terms 0 []),
        Z T'.name (.inst T'.name qs l ps as') → ts.length = (c.params hI.inst).length →
        ∃ ws, ResFields sig ι k True (innerBase q νs) (Sum.elim a fun D A _ _ => Z D A)
            (Nest.marks decl.names .inr) (innerNesting νs)
            ((c.fields hI.inst).substLevels hI'.levelSubst) as'.toSubst ts ws := by
  cases hr with
  | codata h' _ hA | codataProp h' _ hA => exact (hd.inst_data_codata h h' hA).elim
  | data h' _ hA hκ' =>
    obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.dataInst_unique h h' hA
    exact nomatch hκ.symm.trans hκ'
  | dataProp h' _ hA _ Z hZ hl hk W hW step =>
    obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.dataInst_unique h h' hA
    exact ⟨Z, hZ, hl, hk, fun T' hT' c hc l hI' as' ts hz hn =>
      have ⟨ws, _, hw⟩ := hW T' hT' c hc l hI' as' ts hz hn
      ⟨ws, step T' hT' c hc l hI' as' ts ws hz hw hn⟩⟩

end

/-! ## Related Resumptions -/

/-- A type with a position that a sort of propositions holds is a proposition. -/
theorem NestRel.propAtPositions {n : Nat} {below : LevelRel.Below n} {β : Type} {R : β → NestLeaf}
    {ν : Nest β} {A : Term 0 []} {F : TermRel} (h : NestRel sig ι n below .prop (ν.map R) A F) :
    PropAtPositions sig ν A := fun hν => by
  generalize hτ : ν.map R = τ at h
  generalize hs : Quality.prop = s at h
  cases h with
  | plain => exact absurd (Nest.map_eq_plain.1 hτ) hν
  | direct h => exact hs ▸ h
  | codata _ _ _ _ h | data _ _ _ _ h => exact nomatch hs.trans h
  | codataProp h hI hA _ hκ =>
    subst hA
    exact ⟨_, hs ▸ hκ ▸ Term.IsTypeOfSort.inst h.1
      (h.2.2 ▸ TypeDeclaration.codata_name_mem_names h.2.1) hI rfl⟩
  | dataProp h hI hA _ hκ =>
    subst hA
    exact ⟨_, hs ▸ hκ ▸ Term.IsTypeOfSort.inst h.1
      (h.2.2 ▸ TypeDeclaration.name_mem_names h.2.1) hI rfl⟩

/-- The sorts of the destructors in a sort of propositions are such sorts, when the observations by
the destructors whose results have no position are equal to themselves. -/
theorem NestDesRel.allProps (hd : sig.Distinct) {n : Nat} {s : Quality}
    {mR : Name → Option NestLeaf} : {Γ : Scope} → {νR : Nesting NestLeaf Γ} → {ns : List Name} →
    {ds : Destructors 0 Γ ns} → {θ : Subst 0 [] Γ} → {G : ObsRel} →
    NestDesRel sig ι n (fun m _ => levelRel sig ι m) s mR @νR ds @θ G → s = .prop →
    ∀ {β : Type} {R : β → NestLeaf} {m : Name → Option β} {ν : Nesting β Γ} {o : Observations},
      (mR = fun D => (m D).map R) → (∀ (e : Scope.Entry) (x : Var Γ e), νR x = (ν x).map R) →
      Observed sig ι m @ν ds @θ o o → ds.AllProps
  | _, _, _, _, _, _, .nil, _, _, _, _, _, _, _, _, _ => fun _ _ _ _ _ _ _ _ _ hpos => nomatch hpos
  | _, _, _, _, _, _, .cons (ps := ps) hB hΘ F hF hκ _ G hG _ _, hs, _, R, m, _, o, hmR, hν, ho =>
      fun d p q ς ps' Ξ Θ B ψ hpos => by
    cases hpos with
    | here => exact hκ hs
    | there hpos =>
      have hB' := Nest.map_eq_plain.1 ((Term.nest_map R m
        (Nesting.liftN_map R ps.length fun e x => (hν e x).symm) _).trans
          ((congrArg (fun m => Term.nest m _ _) hmR).symm.trans hB))
      refine NestDesRel.allProps hd (hG _ fun ts us hts => ?_) hs hmR
        (fun e x => (Nesting.lift_map R (fun e x => (hν e x).symm) e x).symm)
        (fun d p q ς ps' Ξ Θ B ψ hpos => ho d p q ς ps' Ξ Θ B ψ (.there hpos))
        d p q ς ps' Ξ Θ B ψ hpos
      have htt := (hΘ.isPer hd (levelRel_isPer_lt hd n) (fun _ => .plain)).left hts
      exact (NestRel.plain_validEqTerm_iff hd (hF ts htt) _ _).2
        (ho _ _ _ _ _ _ _ _ _ .here hB' ts us ((hΘ.eqSubst_iff_plain hd ts us).1 hts)).1
  | _, _, _, _, _, _, .nested _ _ _ _ hκ _ G hG _, hs, _, R, _, _, o, hmR, hν, ho =>
      fun d p q ς ps' Ξ Θ B ψ hpos => by
    cases hpos with
    | here => exact hκ hs
    | there hpos =>
      exact NestDesRel.allProps hd (hG (o _ _)) hs hmR
        (fun e x => (Nesting.lift_map R (fun e x => (hν e x).symm) e x).symm)
        (fun d p q ς ps' Ξ Θ B ψ hpos => ho d p q ς ps' Ξ Θ B ψ (.there hpos))
        d p q ς ps' Ξ Θ B ψ hpos

mutual

/-- The resumptions `w₁` and `w₂` of two terms along the nesting `ν` of the type `A` are related by
the relation `F` of `A` at this nesting, whose positions hold `R`, when the terms are related at the
types of the positions, `NestEq`, and the actions of the resumptions relate what they give at each
position; at a proposition, `F` relates any terms.
At an instance of a codata type, the proof is a coinduction on the pairs of terms that the actions
of the block give, and at one of a data type, an induction on the source. -/
theorem NestRel.related (hd : sig.Distinct) {n : Nat} {s : Quality} {τ : Nest NestLeaf}
    {A : Term 0 []} {F : TermRel} :
    NestRel sig ι n (fun m _ => levelRel sig ι m) s τ A F →
    ∀ {β : Type} {q q₂ : β → Nest Name} {σ : β → Nest NestLeaf} {a₁ a₂ : ResumeAction β}
      {R : β → NestLeaf} {k' : Prop} {ν : Nest β} {t₁ t₂ w₁ w₂ : Term 0 []},
      RelatesResumptions sig ι names κ r Ss q σ a₁ a₂ R → τ = ν.map R →
      NestEq sig ι (ν.bind σ) (A.positionsIn names κ r Grade.one Ss (ν.bind q)) t₁ t₂ →
      Res sig ι True q a₁ ν A t₁ w₁ → Res sig ι k' q₂ a₂ ν A t₂ w₂ →
      F w₁ w₂ ∧ (s = .prop → ∀ x y, F x y)
  | .plain hA hF, _, _, _, _, _, _, _, _, ν, _, _, _, _, _, hν, ht, h₁, h₂ => by
    cases ν <;> cases hν
    simp only [Nest.bind, Term.positionsIn_plain] at ht
    have hF' := NestRel.plain hA hF
    have hw := (((NestEq.plain_iff hd).1 ht).resumed_right hd (h₂.plain_inv rfl)).symm.resumed_right
      hd (h₁.plain_inv rfl)
    have hw := (NestRel.plain_validEqTerm_iff hd hF' _ _).2 hw.symm
    exact ⟨hw, fun hs => by subst hs; exact NestRel.prop_all hF' hw⟩
  | .direct (Y := Y) hs, _, _, _, _, _, _, _, _, ν, _, _, _, _, hT, hν, ht, h₁, h₂ => by
    cases ν <;> cases hν
    cases h₁ with
    | direct h₁ =>
    cases h₂ with
    | direct h₂ =>
    obtain ⟨h, h'⟩ := hT _ _ _ _ _ _ ht h₁ h₂
    refine ⟨h, fun hs' => ?_⟩
    obtain ⟨k, hk⟩ := hs
    exact h' k (hs' ▸ hk)
  | .codata (decl := decl) (D := D) (qs := qs) (ps := ps) h hI hA _ hs hκ _ E hE hA₀ S hS _ hb hm,
      β, q, q₂, σ, a₁, a₂, R, k', ν, t₁, t₂, w₁, w₂, hT, hν, ht, h₁, h₂ => by
    subst hA
    cases ν with
    | plain | direct => cases hν
    | inst νs =>
    have hν' := Nest.inst.inj hν
    refine ⟨?_, fun hs' => nomatch hs.symm.trans hs'⟩
    obtain ⟨Z₁, hZ₁, hl₁, hk₁, hv₁, st₁⟩ := h₁.codata_inv hd h hI hκ
    obtain ⟨Z₂, hZ₂, hl₂, -, hv₂, st₂⟩ := h₂.codata_inv hd h hI hκ
    simp only [Nest.bind] at ht
    rw [Term.positionsIn_ofArgs_inst] at ht
    obtain ⟨X₀, hX₀, hc⟩ := ht.codata_inv hd h hI hκ
    rw [← Term.positionsIn_ofArgs_inst names κ r Grade.one] at hX₀
    let p : Term 0 [] → Term 0 [] := fun b =>
      b.positionsIn names κ r Grade.one Ss (Nest.ofArgs (Nest.bindList q νs))
    have hp : ∀ {A A' : Term 0 []}, Term.LevelEquiv A A' → Term.LevelEquiv (p A) (p A') :=
      Term.LevelEquiv.positionsIn names r Grade.one κ.quality (Level.equivalence.refl κ.level)
        (States.LevelEquiv.refl Ss) (Nest.ofArgs (Nest.bindList q νs))
    -- The terms of the source, at the instance of a term of the target, are resumed.
    have hZ : ∀ D b x₁ x₂ z₁ z₂, TermRel.computed sig ι (fun v w => X₀ D (p b) (v, w)) x₁ x₂ →
        Z₁ D b x₁ z₁ → Z₂ D b x₂ z₂ → ∃ T' ∈ decl.codataTypes, ∃ (ls' : List (Level 0))
        (hI' : decl.AsMany qs ls' ps) (as' : InstanceArgs 0 [] decl.scope),
        T'.name = D ∧ b = .inst T'.name qs ls' ps as' ∧
        ∃ v₁ v₂ o₁ o₂ v₁' v₂' u₁ u₂, Computesι sig ι x₁ v₁ ∧ Computesι sig ι x₂ v₂ ∧
          v₁.CorecObservations T'.name o₁ ∧ v₂.CorecObservations T'.name o₂ ∧
          Computesι sig ι z₁ v₁' ∧ Computesι sig ι z₂ v₂' ∧
          v₁'.CorecObservations T'.name u₁ ∧ v₂'.CorecObservations T'.name u₂ ∧
          DesSource sig ι (Nest.marks decl.names (BlockFamily.leaf sig ι X₀))
            (Nesting.ofArgs (Nest.bindList σ νs))
            ((T'.body hI.inst).substLevels hI'.levelSubst)
            (InstanceArgs.positionsIn names κ r Ss (Nest.bindList q νs) as').toSubst o₁ o₂ := by
      rintro D b x₁ x₂ z₁ z₂ ⟨v₁, v₂, hx₁, hx₂, hx⟩ hz₁ hz₂
      obtain ⟨T', hT', ls', hI', as₀, rfl, hb₀, o₁, o₂, ho₁, ho₂, hs⟩ := hc _ _ _ _ hx
      obtain ⟨as', rfl, rfl⟩ := Term.positionsIn_ofArgs_inst_inv hb₀
      obtain ⟨v₁', u₁, hz₁', hu₁⟩ := hv₁ T' hT' _ _ _ _ _ hz₁ hx₁ ho₁
      obtain ⟨v₂', u₂, hz₂', hu₂⟩ := hv₂ T' hT' _ _ _ _ _ hz₂ hx₂ ho₂
      exact ⟨T', hT', ls', hI', as', rfl, rfl, v₁, v₂, o₁, o₂, v₁', v₂', u₁, u₂, hx₁, hx₂, ho₁,
        ho₂, hz₁', hz₂', hu₁, hu₂, hs⟩
    let Q : BlockFamily := fun D b a => ∃ x₁ x₂ z₁ z₂,
      TermRel.computed sig ι (fun v w => X₀ D (p b) (v, w)) x₁ x₂ ∧ Z₁ D b x₁ z₁ ∧ Z₂ D b x₂ z₂ ∧
        Computesι sig ι z₁ a.1 ∧ Computesι sig ι z₂ a.2
    let X : BlockFamily := fun D c a => ∃ b, Q D b a ∧ IndexRel.Near E D b c
    have hX : X.Respects E := IndexRel.Near.exists_respects hE.isPer Q
    have hT' : RelatesResumptions sig ι names κ r Ss (innerBase q νs)
        (Sum.elim σ fun D => .direct (BlockFamily.leaf sig ι X₀ D)) (Sum.elim a₁ Z₁)
        (Sum.elim a₂ Z₂) (Sum.elim R (BlockFamily.leaf sig ι X)) := by
      rintro (b | D) A x₁ x₂ y₁ y₂ hx hy₁ hy₂
      · exact hT b A x₁ x₂ y₁ y₂ hx hy₁ hy₂
      · have hx := hx.direct_inv
        refine ⟨fun A' hA' => ?_, fun n hn => ?_⟩
        · have hx := hx _ (hp hA')
          have hy₁ := hl₁ _ _ _ _ _ _ _ hA' (fun _ => .rfl) (fun _ => .rfl) hy₁
          have hy₂ := hl₂ _ _ _ _ _ _ _ hA' (fun _ => .rfl) (fun _ => .rfl) hy₂
          obtain ⟨T', _, _, _, _, rfl, _, _, _, _, _, v₁, v₂, _, _, _, _, _, _, hv₁, hv₂, -⟩ :=
            hZ _ _ _ _ _ _ hx hy₁ hy₂
          exact ⟨v₁, v₂, hv₁, hv₂, A', ⟨_, _, _, _, hx, hy₁, hy₂, hv₁, hv₂⟩, .inl rfl⟩
        · obtain ⟨T', hT', _, hI', _, rfl, rfl, -⟩ := hZ _ _ _ _ _ _ (hx _ (.refl _)) hy₁ hy₂
          exact (Term.IsTypeOfSort.inst_not_prop hd h.1
              (TypeDeclaration.codata_name_mem_names hT') hI' hκ hn).elim
    obtain ⟨T', _, _, _, _, rfl, _, _, _, _, _, v₁, v₂, _, _, _, _, _, _, hv₁, hv₂, -⟩ :=
      hZ _ _ _ _ _ _ hX₀ hZ₁ hZ₂
    refine ⟨v₁, v₂, hv₁, hv₂, Family.gfp_near (Q := Q) hE.isPer (CodataType.BlockBisim.step hb) ?_
      ⟨_, _, _, _, hX₀, hZ₁, hZ₂, hv₁, hv₂⟩⟩
    rintro _ b hb' ⟨y₁, y₂⟩ ⟨x₁, x₂, z₁, z₂, hx, hz₁, hz₂, hy₁, hy₂⟩
    obtain ⟨T', hT'', ls', hI', as', rfl, rfl, v₁, v₂, o₁, o₂, _, _, u₁, u₂, hx₁, hx₂, ho₁, ho₂,
      hz₁', hz₂', hu₁, hu₂, hs⟩ := hZ _ _ _ _ _ _ hx hz₁ hz₂
    cases Computesι.det hd hy₁ hz₁'
    cases Computesι.det hd hy₂ hz₂'
    obtain ⟨hpos, hin⟩ := hk₁ trivial T' hT'' ls' hI' as' _ _ hz₁
    have hs' := hs.sourceAt (ν := innerNesting νs) (m := Nest.marks decl.names .inr)
      (q := innerBase q νs) (σ := Sum.elim σ fun D => .direct (BlockFamily.leaf sig ι X₀ D))
      (Nest.marksBind_marks _ fun _ => rfl) (innerNesting_bind _ νs) hpos
      (InstanceArgs.positionsOf_toSubst Ss _ as' hin)
    refine ⟨T', hT'', rfl, u₁, u₂, hu₁, hu₂, ?_⟩
    exact (NestDesRel.related hd (hS X hX T' hT'' ls' hI' as' hb') hT'
      (Nest.marks_map _ (Sum.elim R (BlockFamily.leaf sig ι X)) .inr).symm
      (fun e x => hν' ▸ (innerNesting_map (Sum.elim R (BlockFamily.leaf sig ι X)) νs e x).symm) hs'
      (st₁ T' hT'' ls' hI' as' _ _ _ _ _ _ hz₁ hx₁ hz₁' ho₁ hu₁ o₁ hs'.observed_left)
      (st₂ T' hT'' ls' hI' as' _ _ _ _ _ _ hz₂ hx₂ hz₂' ho₂ hu₂ o₁ (hs'.observed_right hd))).1
  | .codataProp (decl := decl) (D := D) (qs := qs) (ps := ps) h hI hA _ hκ _ E hE hA₀ S hS hr hb hm,
      β, q, q₂, σ, a₁, a₂, R, k', ν, t₁, t₂, w₁, w₂, hT, hν, ht, h₁, h₂ => by
    subst hA
    cases ν with
    | plain | direct => cases hν
    | inst νs =>
    have hν' := Nest.inst.inj hν
    suffices h : CodataType.blockTruth decl.codataTypes E S D _ from ⟨h, fun _ _ _ => h⟩
    obtain ⟨Z₁, hZ₁, hl₁, hk₁, st₁⟩ := h₁.codataProp_inv hd h hI hκ
    obtain ⟨Z₂, hZ₂, hl₂, -, st₂⟩ := h₂.codataProp_inv hd h hI hκ
    simp only [Nest.bind] at ht
    rw [Term.positionsIn_ofArgs_inst] at ht
    obtain ⟨X₀, hX₀, hc⟩ := ht.codataProp_inv hd h hI hκ
    rw [← Term.positionsIn_ofArgs_inst names κ r Grade.one] at hX₀
    let p : Term 0 [] → Term 0 [] := fun b =>
      b.positionsIn names κ r Grade.one Ss (Nest.ofArgs (Nest.bindList q νs))
    have hp : ∀ {A A' : Term 0 []}, Term.LevelEquiv A A' → Term.LevelEquiv (p A) (p A') :=
      Term.LevelEquiv.positionsIn names r Grade.one κ.quality (Level.equivalence.refl κ.level)
        (States.LevelEquiv.refl Ss) (Nest.ofArgs (Nest.bindList q νs))
    let Q : BlockTruths := fun D b _ => X₀ D (p b) () ∧ Z₁ D b ∧ Z₂ D b
    let X : BlockTruths := fun D c a => ∃ b, Q D b a ∧ IndexRel.Near E D b c
    have hX : X.Respects E := IndexRel.Near.exists_respects hE.isPer Q
    have hT' : RelatesResumptions sig ι names κ r Ss (innerBase q νs)
        (Sum.elim σ fun D => .direct (BlockTruths.leaf X₀ D)) (Sum.elim a₁ fun D A _ _ => Z₁ D A)
        (Sum.elim a₂ fun D A _ _ => Z₂ D A) (Sum.elim R (BlockTruths.leaf X)) := by
      rintro (b | D) A x₁ x₂ y₁ y₂ hx hy₁ hy₂
      · exact hT b A x₁ x₂ y₁ y₂ hx hy₁ hy₂
      · have hx := hx.direct_inv
        have h : BlockTruths.leaf X D A y₁ y₂ := fun A' hA' => ⟨A', ⟨hx _ (hp hA'),
          hl₁ _ _ _ hA' hy₁, hl₂ _ _ _ hA' hy₂⟩, .inl rfl⟩
        exact ⟨h, fun _ _ _ _ => h⟩
    refine Family.gfp_near (Q := Q) hE.isPer (CodataType.BlockBisim.truthStep hb) ?_
      ⟨hX₀, hZ₁, hZ₂⟩
    rintro _ b hb' _ ⟨hx, hz₁, hz₂⟩
    obtain ⟨T', hT'', ls', hI', as₀, rfl, hb₀, o, hs⟩ := hc _ _ hx
    obtain ⟨as', rfl, rfl⟩ := Term.positionsIn_ofArgs_inst_inv hb₀
    obtain ⟨hpos, hin⟩ := hk₁ trivial T' hT'' ls' hI' as' hz₁
    have hs' := hs.sourceAt (ν := innerNesting νs) (m := Nest.marks decl.names .inr)
      (q := innerBase q νs) (σ := Sum.elim σ fun D => .direct (BlockTruths.leaf X₀ D))
      (Nest.marksBind_marks _ fun _ => rfl) (innerNesting_bind _ νs) hpos
      (InstanceArgs.positionsOf_toSubst Ss _ as' hin)
    have hmR := (Nest.marks_map decl.names (Sum.elim R (BlockTruths.leaf X)) .inr).symm
    have hνR := fun (e : Scope.Entry) (x : Var decl.scope e) =>
      hν' ▸ (innerNesting_map (Sum.elim R (BlockTruths.leaf X)) νs e x).symm
    have hq := (hS X hX T' hT'' ls' hI' as' hb').allProps hd rfl hmR hνR hs'.observed_left
    obtain ⟨u₁, st₁⟩ := st₁ T' hT'' ls' hI' as' hz₁ hq o
    obtain ⟨u₂, st₂⟩ := st₂ T' hT'' ls' hI' as' hz₂ hq o
    exact ⟨T', hT'', rfl, u₁, (NestDesRel.related hd (hS X hX T' hT'' ls' hI' as' hb') hT' hmR hνR
      hs' (st₁ o hs'.observed_left) (st₂ o hs'.observed_left)).2 rfl⟩
  | .data (decl := decl) (D := D) (qs := qs) (ls := ls) (ps := ps) (as := as) h hI hA _ hs hκ
      _ E hE hA₀ S hS hr hb hm,
      β, q, q₂, σ, a₁, a₂, R, k', ν, t₁, t₂, w₁, w₂, hT, hν, ht, h₁, h₂ => by
    subst hA
    cases ν with
    | plain | direct => cases hν
    | inst νs =>
    have hν' := Nest.inst.inj hν
    refine ⟨?_, fun hs' => nomatch hs.symm.trans hs'⟩
    obtain ⟨Z₁, hZ₁, hl₁, hk₁, st₁⟩ := h₁.data_inv hd h hI hκ
    obtain ⟨Z₂, hZ₂, hl₂, -, st₂⟩ := h₂.data_inv hd h hI hκ
    simp only [Nest.bind] at ht
    rw [Term.positionsIn_ofArgs_inst] at ht
    obtain ⟨v, w, hv, hw, hc⟩ := ht.data_inv hd h hI hκ
    let p : Term 0 [] → Term 0 [] := fun b =>
      b.positionsIn names κ r Grade.one Ss (Nest.ofArgs (Nest.bindList q νs))
    have hp : ∀ {A A' : Term 0 []}, Term.LevelEquiv A A' → Term.LevelEquiv (p A) (p A') :=
      Term.LevelEquiv.positionsIn names r Grade.one κ.quality (Level.equivalence.refl κ.level)
        (States.LevelEquiv.refl Ss) (Nest.ofArgs (Nest.bindList q νs))
    let L := Family.lfp E (DataType.blockStep decl.dataTypes S)
    let X : BlockFamily := fun D b a => E D b b → L D b a
    have hXL : X.restrict E = L.restrict E := funext fun D => funext fun b => funext fun a =>
      propext ⟨fun h => ⟨h.1, h.2 h.1⟩, fun h => ⟨h.1, fun _ => h.2⟩⟩
    have hX : X.Respects E := fun D b b' hb' a =>
      ⟨fun h _ => (Family.lfp_respects D b b' hb' a).1 (h ((hE.isPer D).left hb')),
        fun h _ => (Family.lfp_respects D b b' hb' a).2 (h ((hE.isPer D).right hb'))⟩
    -- The canonical terms of the source, at the instance of a term of the target, are resumed.
    let C : BlockFamily := fun D' β a => ∀ b, β = p b → ∀ x₁ x₂ y₁ y₂, Computesι sig ι x₁ a.1 →
      Computesι sig ι x₂ a.2 → Z₁ D' b x₁ y₁ → Z₂ D' b x₂ y₂ →
      (∃ T' ∈ decl.dataTypes, ∃ (ls' : List (Level 0)) (_ : decl.AsMany qs ls' ps)
        (as' : InstanceArgs 0 [] decl.scope), T'.name = D' ∧ b = .inst T'.name qs ls' ps as') ∧
        TermRel.computed sig ι (fun v w => X D' b (v, w)) y₁ y₂
    have hC : C D (.inst D qs ls ps (InstanceArgs.positionsIn names κ r Ss (Nest.bindList q νs) as))
        (v, w) := by
      refine hc C fun X₀ hX₀ T' hT'' c hc' ls' hI' as₀ ts us v w hvc hwc hs b hb₀ x₁ x₂ y₁ y₂ hx₁
        hx₂ hz₁ hz₂ => ?_
      obtain ⟨as', rfl, rfl⟩ := Term.positionsIn_ofArgs_inst_inv hb₀.symm
      refine ⟨⟨T', hT'', ls', hI', as', rfl, rfl⟩, ?_⟩
      obtain ⟨v', ws₁, hv', hws₁, st₁⟩ := st₁ T' hT'' c hc' ls' hI' as' _ _ _ _ hz₁ hx₁ hvc
        hs.length_eq
      obtain ⟨w', ws₂, hw', hws₂, st₂⟩ := st₂ T' hT'' c hc' ls' hI' as' _ _ _ _ hz₂ hx₂ hwc
        hs.length_eq_right
      obtain ⟨hpos, hin⟩ := hk₁ trivial T' hT'' ls' hI' as' _ _ hz₁
      have hT' : RelatesResumptions sig ι names κ r Ss (innerBase q νs)
          (Sum.elim σ fun D => .direct (BlockFamily.leaf sig ι X₀ D)) (Sum.elim a₁ Z₁)
          (Sum.elim a₂ Z₂) (Sum.elim R (BlockFamily.leaf sig ι X)) := by
        rintro (b | D) A x₁ x₂ y₁ y₂ hx hy₁ hy₂
        · exact hT b A x₁ x₂ y₁ y₂ hx hy₁ hy₂
        · have hx := hx.direct_inv
          refine ⟨fun A' hA' => ?_, fun n hn => ?_⟩
          · obtain ⟨_, _, hx₁, hx₂, hx⟩ := hx _ (hp hA')
            exact (hX₀ _ _ _ hx A' rfl x₁ x₂ y₁ y₂ hx₁ hx₂
              (hl₁ _ _ _ _ _ _ _ hA' (fun _ => .rfl) (fun _ => .rfl) hy₁)
              (hl₂ _ _ _ _ _ _ _ hA' (fun _ => .rfl) (fun _ => .rfl) hy₂)).2
          · obtain ⟨_, _, hx₁, hx₂, hx⟩ := hx _ (.refl _)
            obtain ⟨⟨T', hT', _, hI', _, rfl, rfl⟩, -⟩ :=
              hX₀ _ _ _ hx A rfl x₁ x₂ y₁ y₂ hx₁ hx₂ hy₁ hy₂
            exact (Term.IsTypeOfSort.inst_not_prop hd h.1
              (TypeDeclaration.name_mem_names hT') hI' hκ hn).elim
      have hs' := hs.sourceAt (ν := innerNesting νs) (m := Nest.marks decl.names .inr)
        (q := innerBase q νs) (σ := Sum.elim σ fun D => .direct (BlockFamily.leaf sig ι X₀ D))
        (Nest.marksBind_marks _ fun _ => rfl) (innerNesting_bind _ νs) (hpos c hc')
        (InstanceArgs.positionsOf_toSubst Ss _ as' hin)
      refine ⟨v', w', hv', hw', fun hb' => ?_⟩
      refine Family.lfp_closed hm _ _ hb' _ ⟨T', hT'', rfl, c, hc', ws₁, ws₂, hws₁, hws₂, ?_⟩
      refine (hr L Family.lfp_respects T' hT'' c hc' _ hb' _ _).2 (hXL ▸
        (hr X hX T' hT'' c hc' _ hb' _ _).1 ?_)
      exact (TelRel.related hd (hS X hX T' hT'' c hc' ls' hI' as' hb') False.elim hT' rfl
        (fun i => by
          rw [Telescope.nestInAt_substLevels, Telescope.nestInAt_map _ _ (innerNesting_map _ νs),
            Nest.marks_map, hν']
          rfl) hs' st₁ st₂).1
    obtain ⟨-, v', w', hv', hw', hx⟩ := hC _ (Term.positionsIn_ofArgs_inst ..).symm _ _ _ _ hv hw
      hZ₁ hZ₂
    exact ⟨v', w', hv', hw', hx hA₀⟩
  | .dataProp (decl := decl) (D := D) (qs := qs) (ls := ls) (ps := ps) (as := as) h hI hA _ hκ
      _ E hE hA₀ S hS hr hb hm,
      β, q, q₂, σ, a₁, a₂, R, k', ν, t₁, t₂, w₁, w₂, hT, hν, ht, h₁, h₂ => by
    subst hA
    cases ν with
    | plain | direct => cases hν
    | inst νs =>
    have hν' := Nest.inst.inj hν
    suffices h : DataType.blockTruth decl.dataTypes E S D _ from ⟨h, fun _ _ _ => h⟩
    obtain ⟨Z₁, hZ₁, hl₁, hk₁, st₁⟩ := h₁.dataProp_inv hd h hI hκ
    obtain ⟨Z₂, hZ₂, hl₂, -, st₂⟩ := h₂.dataProp_inv hd h hI hκ
    simp only [Nest.bind] at ht
    rw [Term.positionsIn_ofArgs_inst] at ht
    have hc := ht.dataProp_inv hd h hI hκ
    let p : Term 0 [] → Term 0 [] := fun b =>
      b.positionsIn names κ r Grade.one Ss (Nest.ofArgs (Nest.bindList q νs))
    have hp : ∀ {A A' : Term 0 []}, Term.LevelEquiv A A' → Term.LevelEquiv (p A) (p A') :=
      Term.LevelEquiv.positionsIn names r Grade.one κ.quality (Level.equivalence.refl κ.level)
        (States.LevelEquiv.refl Ss) (Nest.ofArgs (Nest.bindList q νs))
    let L := Family.lfp E (DataType.blockTruthStep decl.dataTypes S)
    let X : BlockTruths := fun D b a => E D b b → L D b a
    have hXL : X.restrict E = L.restrict E := funext fun D => funext fun b => funext fun a =>
      propext ⟨fun h => ⟨h.1, h.2 h.1⟩, fun h => ⟨h.1, fun _ => h.2⟩⟩
    have hX : X.Respects E := fun D b b' hb' a =>
      ⟨fun h _ => (Family.lfp_respects D b b' hb' a).1 (h ((hE.isPer D).left hb')),
        fun h _ => (Family.lfp_respects D b b' hb' a).2 (h ((hE.isPer D).right hb'))⟩
    let C : BlockTruths := fun D' β _ => ∀ b, β = p b → Z₁ D' b → Z₂ D' b → X D' b ()
    have hC : C D (.inst D qs ls ps (InstanceArgs.positionsIn names κ r Ss (Nest.bindList q νs) as))
        () := by
      refine hc C fun X₀ hX₀ T' hT'' c hc' ls' hI' as₀ ts hs b hb₀ hz₁ hz₂ hb' => ?_
      obtain ⟨as', rfl, rfl⟩ := Term.positionsIn_ofArgs_inst_inv hb₀.symm
      obtain ⟨ws₁, st₁⟩ := st₁ T' hT'' c hc' ls' hI' as' ts hz₁ hs.length_eq
      obtain ⟨ws₂, st₂⟩ := st₂ T' hT'' c hc' ls' hI' as' ts hz₂ hs.length_eq
      obtain ⟨hpos, hin⟩ := hk₁ trivial T' hT'' ls' hI' as' hz₁
      have hT' : RelatesResumptions sig ι names κ r Ss (innerBase q νs)
          (Sum.elim σ fun D => .direct (BlockTruths.leaf X₀ D)) (Sum.elim a₁ fun D A _ _ => Z₁ D A)
          (Sum.elim a₂ fun D A _ _ => Z₂ D A) (Sum.elim R (BlockTruths.leaf X)) := by
        rintro (b | D) A x₁ x₂ y₁ y₂ hx hy₁ hy₂
        · exact hT b A x₁ x₂ y₁ y₂ hx hy₁ hy₂
        · have hx := hx.direct_inv
          have h : BlockTruths.leaf X D A y₁ y₂ := fun A' hA' => hX₀ _ _ _ (hx _ (hp hA'))
            A' rfl (hl₁ _ _ _ hA' hy₁) (hl₂ _ _ _ hA' hy₂)
          exact ⟨h, fun _ _ _ _ => h⟩
      have hs' := hs.sourceAt (ν := innerNesting νs) (m := Nest.marks decl.names .inr)
        (q := innerBase q νs) (σ := Sum.elim σ fun D => .direct (BlockTruths.leaf X₀ D))
        (Nest.marksBind_marks _ fun _ => rfl) (innerNesting_bind _ νs) (hpos c hc')
        (InstanceArgs.positionsOf_toSubst Ss _ as' hin)
      refine Family.lfp_closed hm _ _ hb' _ ⟨T', hT'', rfl, c, hc', ws₁, ?_⟩
      refine (hr L Family.lfp_respects T' hT'' c hc' _ hb' _ _).2 (hXL ▸
        (hr X hX T' hT'' c hc' _ hb' _ _).1 ?_)
      exact (TelRel.related hd (hS X hX T' hT'' c hc' ls' hI' as' hb') (fun _ => rfl) hT' rfl
        (fun i => by
          rw [Telescope.nestInAt_substLevels, Telescope.nestInAt_map _ _ (innerNesting_map _ νs),
            Nest.marks_map, hν']
          rfl) hs' st₁ st₂).2 rfl
    exact hC _ (Term.positionsIn_ofArgs_inst ..).symm hZ₁ hZ₂ hA₀
termination_by structural h => h

/-- The resumptions of two observations are related by the equality `G` of the destructors, when the
observations are related at each destructor at the types of the positions, `DesSourceAt`; in a sort
of propositions, `G` relates that of the first observation to itself. -/
theorem NestDesRel.related (hd : sig.Distinct) {n : Nat} {s : Quality}
    {mR : Name → Option NestLeaf} {Γ : Scope} {νR : Nesting NestLeaf Γ} {ns : List Name}
    {ds : Destructors 0 Γ ns} {θ : Subst 0 [] Γ} {G : ObsRel} :
    NestDesRel sig ι n (fun m _ => levelRel sig ι m) s mR @νR ds @θ G →
    ∀ {β : Type} {q q₂ : β → Nest Name} {σ : β → Nest NestLeaf} {a₁ a₂ : ResumeAction β}
      {R : β → NestLeaf} {k' : Prop} {m : Name → Option β} {ν : Nesting β Γ}
      {o₁ o₂ u₁ u₂ : Observations},
      RelatesResumptions sig ι names κ r Ss q σ a₁ a₂ R → (mR = fun D => (m D).map R) →
      (∀ (e : Scope.Entry) (x : Var Γ e), νR x = (ν x).map R) →
      DesSourceAt sig ι names κ r Ss q σ m @ν ds @θ o₁ o₂ →
      DesSteps sig ι True q a₁ m @ν ds @θ o₁ o₁ u₁ →
      DesSteps sig ι k' q₂ a₂ m @ν ds @θ o₁ o₂ u₂ →
      G u₁ u₂ ∧ (s = .prop → G u₁ u₁)
  | .nil, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => ⟨trivial, fun _ => trivial⟩
  | .cons (κ := κ₀) (d := d) (ps := ps) hB hΘ F hF hκ hBresp G hG hresp _, β, q, q₂, σ, a₁, a₂,
      R, k', m, ν, o₁, o₂, u₁, u₂, hT, hmR, hν, ht, h₁, h₂ => by
    have hB' := Nest.map_eq_plain.1 ((Term.nest_map R m
      (Nesting.liftN_map R ps.length fun e x => (hν e x).symm) _).trans
        ((congrArg (fun m => Term.nest m _ _) hmR).symm.trans hB))
    have key : ∀ ts us : Args 0 [] ps, _ → F ts.terms ((o₁ d ps).subst ts.toSubst)
          ((o₁ d ps).subst us.toSubst) ∧ F ts.terms ((o₁ d ps).subst ts.toSubst)
          ((u₁ d ps).subst us.toSubst) ∧ F ts.terms ((u₁ d ps).subst ts.toSubst)
          ((u₂ d ps).subst us.toSubst) ∧
          (s = .prop → F ts.terms ((u₁ d ps).subst ts.toSubst) ((u₁ d ps).subst us.toSubst)) :=
      fun ts us hts => by
      have hts' := (hΘ.eqSubst_iff_plain hd ts us).1 hts
      have htt := ((hΘ.isPer hd (levelRel_isPer_lt hd n) (fun _ => .plain)).left hts)
      have htt' := (hΘ.eqSubst_iff_plain hd ts ts).1 htt
      have hF' := hF ts htt
      have iff := NestRel.plain_validEqTerm_iff hd hF'
      have hu := (ht _ _ _ _ _ _ _ _ _ .here ts us hts').2 hB'
      have ho := ht.observed_right hd _ _ _ _ _ _ _ _ _ .here hB' ts us hts'
      have hr₁ := (h₁ _ _ _ _ _ _ _ _ _ .here ts ts htt' fun _ h => absurd hB' h).plain_inv hB'
      have hr₁' := (h₁ _ _ _ _ _ _ _ _ _ .here ts us hts' fun _ h => absurd hB' h).plain_inv hB'
      have hr₂ := (h₂ _ _ _ _ _ _ _ _ _ .here ts us hts' fun _ h => absurd hB' h).plain_inv hB'
      have h₃ := (iff _ _).2 ((ho.1.resumed_right hd hr₂).symm.resumed_right hd hr₁).symm
      refine ⟨(iff _ _).2 hu.1, (iff _ _).2 (hu.1.resumed_right hd hr₁'), h₃, fun hs => ?_⟩
      subst hs
      rw [hκ rfl] at hF'
      exact NestRel.prop_all hF' h₃ _ _
    have h₀ : AbstractionRel _ F (o₁ d ps) (o₁ d ps) := fun ts us hts => (key ts us hts).1
    have h₀' : AbstractionRel _ F (o₁ d ps) (u₁ d ps) := fun ts us hts => (key ts us hts).2.1
    have ih := NestDesRel.related hd (hG _ h₀) hT hmR
      (fun e x => (Nesting.lift_map R (fun e x => (hν e x).symm) e x).symm)
      (fun d p q ς ps' Ξ Θ B ψ hpos => ht d p q ς ps' Ξ Θ B ψ (.there hpos))
      (fun d p q ς ps' Ξ Θ B ψ hpos => h₁ d p q ς ps' Ξ Θ B ψ (.there hpos))
      (fun d p q ς ps' Ξ Θ B ψ hpos => h₂ d p q ς ps' Ξ Θ B ψ (.there hpos))
    exact ⟨⟨fun ts us hts => (key ts us hts).2.2.1, (hresp _ _ h₀' _ _).1 ih.1⟩,
      fun hs => ⟨fun ts us hts => (key ts us hts).2.2.2 hs, (hresp _ _ h₀' _ _).1 (ih.2 hs)⟩⟩
  | .nested (κ := κ₀) (d := d) (ps := ps) hB hΘ F hF hκ hBresp G hG hκB, β, q, q₂, σ, a₁, a₂, R,
      k', m, ν, o₁, o₂, u₁, u₂, hT, hmR, hν, ht, h₁, h₂ => by
    have key : ∀ ts us : Args 0 [] ps, _ → _ := fun ts us hts =>
      have hts' := (hΘ.eqSubst_iff_plain hd ts us).1 hts
      have htt := ((hΘ.isPer hd (levelRel_isPer_lt hd n) (fun _ => .plain)).left hts)
      have htt' := (hΘ.eqSubst_iff_plain hd ts ts).1 htt
      NestRel.related hd (hF ts htt) hT ((congrArg (fun m => Term.nest m _ _) hmR).trans
          (Term.nest_map R m (Nesting.liftN_map R ps.length fun e x => (hν e x).symm) _).symm)
        (ht _ _ _ _ _ _ _ _ _ .here ts us hts').1
        (h₁ _ _ _ _ _ _ _ _ _ .here ts ts htt' fun hq _ => hq ▸ hκB ts htt)
        (h₂ _ _ _ _ _ _ _ _ _ .here ts us hts' fun hq _ => hq ▸ hκB ts htt)
    have ih := NestDesRel.related hd (hG (o₁ d ps)) hT hmR
      (fun e x => (Nesting.lift_map R (fun e x => (hν e x).symm) e x).symm)
      (fun d p q ς ps' Ξ Θ B ψ hpos => ht d p q ς ps' Ξ Θ B ψ (.there hpos))
      (fun d p q ς ps' Ξ Θ B ψ hpos => h₁ d p q ς ps' Ξ Θ B ψ (.there hpos))
      (fun d p q ς ps' Ξ Θ B ψ hpos => h₂ d p q ς ps' Ξ Θ B ψ (.there hpos))
    exact ⟨⟨fun ts us hts => (key ts us hts).1, ih.1⟩, fun hs =>
      ⟨fun ts us hts => (key ts us hts).2 (hκ hs) _ _, ih.2 hs⟩⟩
termination_by structural h => h

/-- The resumptions of the terms of two instances of the fields are related by the equality `S` of
the fields, when the terms are related at each field at the types of the positions, `TelSourceAt`;
in a sort of propositions, `S` relates those of the first terms to themselves. -/
theorem TelRel.related (hd : sig.Distinct) {n : Nat} {s : Quality} {rs : Nat → Nest NestLeaf}
    {ps : List Parameter} {Θ₀ : Telescope 0 [] ps} {S : FieldsRel} :
    TelRel sig ι n (fun m _ => levelRel sig ι m) s rs Θ₀ S →
    ∀ {β : Type} {q q₂ : β → Nest Name} {σ : β → Nest NestLeaf} {a₁ a₂ : ResumeAction β}
      {R : β → NestLeaf} {k' p : Prop} {m : Name → Option β} {Γ : Scope} {ν : Nesting β Γ}
      {Θ : Telescope 0 Γ ps} {θ : Subst 0 [] Γ} {ts us ws₁ ws₂ : Terms 0 []},
      (p → s = .prop) → RelatesResumptions sig ι names κ r Ss q σ a₁ a₂ R → Θ₀ = Θ.subst θ →
      (∀ i, rs i = (Θ.nestInAt m @ν i).map R) →
      TelSourceAt sig ι names κ r Ss q σ m @ν Θ @θ ts us →
      ResFields sig ι True p q a₁ m @ν Θ @θ ts ws₁ →
      ResFields sig ι k' p q₂ a₂ m @ν Θ @θ us ws₂ →
      S ws₁ ws₂ ∧ (s = .prop → S ws₁ ws₁)
  | .nil, _, _, _, _, _, _, _, _, _, _, _, _, Θ, _, ts, us, _, _, _, _, _, _, ht, h₁, h₂ => by
    cases Θ
    cases h₁
    cases h₂
    exact ⟨trivial, fun _ => trivial⟩
  | .cons hA hF G hG hresp hrs, _, _, _, _, _, _, _, _, _, _, _, _, Θ, θ, _, _, _, _, hp, hT, hΘ,
      hr, ht, h₁, h₂ => by
    cases Θ with
    | cons _ _ A Θ =>
    simp only [Telescope.subst, Telescope.cons.injEq] at hΘ
    obtain ⟨-, hΘA, hΘ⟩ := hΘ
    cases h₁ with
    | @cons _ _ _ _ _ _ _ _ _ _ _ _ _ t w₁ ts ws₁ h₁ hs₁ =>
    cases h₂ with
    | @cons _ _ _ _ _ _ _ _ _ _ _ _ _ u w₂ us ws₂ h₂ hs₂ =>
    obtain ⟨ht₁, ht₂, ht₃⟩ := ht
    have hν : A.nest _ _ = .plain := Nest.map_eq_plain.1 ((hr 0).symm.trans hrs)
    have h₁ := h₁ fun _ h => absurd hν h
    have h₂ := h₂ fun _ h => absurd hν h
    have hF' := NestRel.plain (hΘA ▸ hA) hF
    have htt := ht₂ hν
    rw [hν] at ht₁
    simp only [Nest.bind, Term.positionsIn_plain] at ht₁
    have htu := (NestEq.plain_iff hd).1 ht₁
    have iff := NestRel.plain_validEqTerm_iff hd hF'
    have htw := htt.resumed_right hd (h₁.plain_inv hν)
    have hw := (iff _ _).2 ((htu.resumed_right hd (h₂.plain_inv hν)).symm.resumed_right hd
      (h₁.plain_inv hν)).symm
    have ih := TelRel.related hd (hG t ((iff _ _).2 htt)) hp hT
      (hΘ ▸ Telescope.subst_lift_single_snoc θ t Θ) (fun i => hr (i + 1)) ht₃ (hs₁ t fun _ => htt)
      (hs₂ t fun _ => htu)
    have hG'' := hresp _ _ ((iff _ _).2 htw)
    refine ⟨⟨hw, (hG'' _ _).1 ih.1⟩, fun hs => ⟨?_, (hG'' _ _).1 (ih.2 hs)⟩⟩
    subst hs
    exact NestRel.prop_all hF' hw _ _
  | .nested hrs hF G hG, _, _, _, _, _, _, _, _, _, _, _, _, Θ, θ, _, _, _, _, hp, hT, hΘ, hr, ht,
      h₁, h₂ => by
    cases Θ with
    | cons _ _ A Θ =>
    simp only [Telescope.subst, Telescope.cons.injEq] at hΘ
    obtain ⟨-, hΘA, hΘ⟩ := hΘ
    cases h₁ with
    | @cons _ _ _ _ _ _ _ _ _ _ _ _ _ t w₁ ts ws₁ h₁ hs₁ =>
    cases h₂ with
    | @cons _ _ _ _ _ _ _ _ _ _ _ _ _ u w₂ us ws₂ h₂ hs₂ =>
    obtain ⟨ht₁, ht₂, ht₃⟩ := ht
    have hν : A.nest _ _ ≠ .plain := fun h => hrs ((hr 0).trans (congrArg _ h))
    have hA : _ → PropAtPositions _ _ _ := fun h =>
      NestRel.propAtPositions (hp h ▸ hr 0 ▸ hΘA ▸ hF)
    have hw := NestRel.related hd hF hT (hr 0) (hΘA ▸ ht₁) (hΘA ▸ h₁ hA) (hΘA ▸ h₂ hA)
    have ih := TelRel.related hd (hG t) hp hT
      (hΘ ▸ Telescope.subst_lift_single_snoc θ t Θ)
      (fun i => hr (i + 1)) ht₃ (hs₁ t fun h => absurd h hν) (hs₂ t fun h => absurd h hν)
    exact ⟨⟨hw.1, ih.1⟩, fun hs => ⟨hw.2 hs _ _, ih.2 hs⟩⟩
termination_by structural h => h

end

end Related

end Sic.Core
