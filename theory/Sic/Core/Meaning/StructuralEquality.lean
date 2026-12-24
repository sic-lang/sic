module

public import Sic.Core.Meaning.Equality

/-!
# Structural Equality of the Types

This module defines the structural equality of the closed canonical types of annex 21 of RFC 36:
two propositions are equal when they have the same truth, and two types of a universe when they are
two sorts of the same quality at levels of the same value, or two instances of the same declared
type at the same qualities and grades, at which the declaration records the same sorts, whose
fields, or whose arguments and results of destructors, have equal types at equal terms.
A recursive field of an instance is an instance of a type of its block, which the equality compares
in turn, as it compares a nested field by the declaration of its type, so that the equality of the
types of a universe is a greatest relation, by an unfolding that reads a relation `S` given for the
types of its level and the equalities of the levels below for the others.

The unfolding compares what follows an entry of a telescope, or a destructor, at the equal terms of
the type of the first side only.
It says nothing of what follows an entry whose type has no term at the first side, so that a
relation contained in its unfolding need not be symmetric, nor relate types with the same terms: in
`codata T (B) = { tail : T B | head : B }`, the instance `T Empty` has no term, so that no
abstraction for `tail` leads to the comparison of the results of `head`, and the pair of `T Empty`
and `T Unit` alone is contained in its unfolding.
The equality is thus the greatest symmetric relation contained in its unfolding, which is the
greatest relation contained in its unfolding read at both sides.

It is defined at each level after the graph of the equality of the terms of this level, which its
unfolding reads, and after the relations of the levels below, `Sic/Core/Meaning.lean` tying them.

The formalization of the logical relation by Pujet relates two types by the graph that gives them
their terms, in a relation that has no counterpart of this equality of closed canonical types, since
its types are not declared.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

/-! ## Recorded Sorts of the Destructors -/

/-- `κ̄_d̄`: the sorts that the destructors record, in order, those of the arguments of each
destructor, then that of its result. -/
def Destructors.sorts {k : Nat} : {Γ : Scope} → {ns : List Name} → Destructors k Γ ns →
    List (Universe k)
  | _, _, .nil => []
  | _, _, .cons _ _ _ _ κs _ κ _ ds => κs ++ κ :: ds.sorts

/-! ## Unfolding

The unfoldings of the structural equality of the types of `U_n`, given the relations `below` of the
levels below `n` and a relation `S` between the closed canonical types of `U_n`. -/

/-- `(struct_Ω)`: two propositions of a universe, whose graph is `P`, have the same truth.
RFC: `\mathsf{struct}_\Omega` -/
def PropStruct (P : Term 0 [] → Prop → Prop) (v w : Term 0 []) : Prop :=
  ∃ b₁ b₂, P v b₁ ∧ P w b₂ ∧ (b₁ ↔ b₂)

/-- `S[κ]`: the relation between the closed canonical types of the sort `κ`, which is `S` at `U_n`
and the structural equality of its sort otherwise.
A sort whose level is above `n` relates no types: a declaration records none for the entries of its
instances in `U_n`.
RFC: `\mathsf{struct}_{[\kappa]}` -/
inductive StructAt (sig : Signature) (ι : Interpretation) (n : Nat) (below : LevelRel.Below n)
    (S : TermRel) (κ : Universe 0) (v w : Term 0 []) : Prop where
  /-- Two types of `U_n`. -/
  | univ (hs : κ.quality = .type) (hn : κ.level.closedValue = n) (h : S v w)
  /-- Two types of `U_m`, for `m < n`. -/
  | univBelow (hs : κ.quality = .type) (hm : κ.level.closedValue < n)
      (h : (below _ hm).struct v w)
  /-- Two propositions of `Ω_n`. -/
  | prop (hs : κ.quality = .prop) (hn : κ.level.closedValue = n)
      (h : PropStruct (PropRel sig ι n below) v w)
  /-- Two propositions of `Ω_m`, for `m < n`. -/
  | propBelow (hs : κ.quality = .prop) (hm : κ.level.closedValue < n)
      (h : PropStruct (below _ hm).prop v w)

/-- `S[κ]_⇓`: two closed types that compute to canonical types that `S[κ]` relates.
RFC: `\mathsf{struct}_\Downarrow` -/
def StructAt.Computed (sig : Signature) (ι : Interpretation) (n : Nat) (below : LevelRel.Below n)
    (S : TermRel) (κ : Universe 0) (A B : Term 0 []) : Prop :=
  ∃ v w, Computesι sig ι A v ∧ Computesι sig ι B w ∧ StructAt sig ι n below S κ v w

/--
`unfold^Θ_n(S)`: two closed telescopes, at the sorts `κ̄` that a declaration records for their
entries, have the same grades and related types, each entry at the equal terms of the entries before
it.
The equality of the terms of an entry is read in the graph of a sort that the sort of its quality at
the level `n` bounds, which its recorded sort is, by `S[κ]`.
-/
inductive TelStruct (sig : Signature) (ι : Interpretation) (n : Nat) (below : LevelRel.Below n)
    (S : TermRel) : List (Universe 0) → {ps : List Parameter} → Telescope 0 [] ps →
      Telescope 0 [] ps → Prop where
  /-- `(struct_Θε)`: two empty telescopes.
  RFC: `\mathsf{struct}_{\Theta\varepsilon}` -/
  | nil : TelStruct sig ι n below S [] .nil .nil
  /-- `(struct_Θ,)`: two first types that `S` relates at the sort of their entry, and rests that the
  unfolding relates at each pair of equal terms of the first type of the first telescope.
  RFC: `\mathsf{struct}_{\Theta,}` -/
  | cons {κ : Universe 0} {κs : List (Universe 0)} {q : Grade} {p : Parameter} {ps : List Parameter}
      {A₁ A₂ v : Term 0 []} {Θ₁ Θ₂ : Telescope 0 [.var] ps} {F : TermRel}
      (hA : StructAt.Computed sig ι n below S κ A₁ A₂) (hv : Computesι sig ι A₁ v)
      (hF : FieldRel sig ι n below κ.quality v F)
      (hΘ : ∀ a₁ a₂, F a₁ a₂ → TelStruct sig ι n below S κs (Θ₁.subst₀ (Subst₀.single a₁))
        (Θ₂.subst₀ (Subst₀.single a₂))) :
      TelStruct sig ι n below S (κ :: κs) (.cons q p A₁ Θ₁) (.cons q p A₂ Θ₂)

/--
`unfold^d̄_n(S)`: two sequences of closed destructors have the same names, grades and ownerships, and
related arguments and results, each destructor at the equal abstractions for the destructors before
it.
The Lean carries the closed substitutions of the scopes of the destructors, as `DesRel` does.
-/
inductive DesStruct (sig : Signature) (ι : Interpretation) (n : Nat) (below : LevelRel.Below n)
    (S : TermRel) : {Γ : Scope} → {ns : List Name} → Destructors 0 Γ ns → Destructors 0 Γ ns →
      Subst 0 [] Γ → Subst 0 [] Γ → Prop where
  /-- `(struct_d̄ε)`: no destructor.
  RFC: `\mathsf{struct}_{\bar d\varepsilon}` -/
  | nil {Γ : Scope} {θ₁ θ₂ : Subst 0 [] Γ} : DesStruct sig ι n below S .nil .nil @θ₁ @θ₂
  /-- `(struct_d̄|)`: two first destructors whose arguments the unfolding relates, whose results `S`
  relates at the sort that the first one records, at equal arguments, and destructors after them that
  the unfolding relates at each pair of abstractions that the first destructor of the first side
  relates.
  RFC: `\mathsf{struct}_{\bar d|}` -/
  | cons {Γ : Scope} {d : Name} {ns : List Name} {ps : List Parameter} {p q ς : Grade}
      {Θ₁ Θ₂ : Telescope 0 Γ ps} {κs₁ κs₂ : List (Universe 0)} {B₁ B₂ : Term 0 (Γ.extend ps.length)}
      {κ₁ κ₂ : Universe 0} {ψ : ResultOwnership Grade ps.length}
      {ds₁ ds₂ : Destructors 0 (.secondOrder ps ψ :: Γ) ns} {θ₁ θ₂ : Subst 0 [] Γ} {G : FieldsRel}
      (hΘ : TelStruct sig ι n below S κs₁ (Θ₁.subst θ₁) (Θ₂.subst θ₂))
      (hG : TelRel sig ι n below .type (fun _ => .plain) (Θ₁.subst θ₁) G)
      (hB : ∀ ts us : Args 0 [] ps, G ts.terms us.terms → StructAt.Computed sig ι n below S κ₁
        (B₁.subst (Subst.append θ₁ ts.toSubst)) (B₂.subst (Subst.append θ₂ us.toSubst)))
      (F : Terms 0 [] → TermRel)
      (hF : ∀ ts : Args 0 [] ps, G ts.terms ts.terms → ∃ v,
        Computesι sig ι (B₁.subst (Subst.append θ₁ ts.toSubst)) v ∧
          FieldRel sig ι n below κ₁.quality v (F ts.terms))
      (hds : ∀ f₁ f₂, AbstractionRel G F f₁ f₂ →
        DesStruct sig ι n below S ds₁ ds₂ (Subst.snoc θ₁ f₁) (Subst.snoc θ₂ f₂)) :
      DesStruct sig ι n below S (.cons (d := d) p q ς Θ₁ κs₁ B₁ κ₁ ψ ds₁)
        (.cons (d := d) p q ς Θ₂ κs₂ B₂ κ₂ ψ ds₂) @θ₁ @θ₂

/--
`unfold_n(S)`: two closed canonical types of `U_n` have the same construction, whose types `S`
relates.
-/
inductive UnivStruct (sig : Signature) (ι : Interpretation) (n : Nat) (below : LevelRel.Below n)
    (S : TermRel) : Term 0 [] → Term 0 [] → Prop where
  /-- `(struct_κ)`: two sorts of the same quality at levels of the same value.
  RFC: `\mathsf{struct}_\kappa` -/
  | sort {s : Quality} {l₁ l₂ : Level 0} (hl : l₁.closedValue = l₂.closedValue)
      (hn : l₁.closedValue + 1 = n) :
      UnivStruct sig ι n below S (.sort ⟨s, l₁⟩) (.sort ⟨s, l₂⟩)
  /-- `(struct_D)`, for two instances of a data type, at the same qualities and grades, whose
  constructors record the same sorts and have related fields.
  RFC: `\mathsf{struct}_D` -/
  | data {decl : TypeDeclaration} {D : Name}
      {T : DataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls₁ ls₂ : List (Level 0)} {ps : List Grade} {as₁ as₂ : InstanceArgs 0 [] decl.scope}
      (h : sig.HasDataType D decl T) (hI₁ : decl.AsMany qs ls₁ ps) (hI₂ : decl.AsMany qs ls₂ ps)
      (h₁ : ∃ R, UnivRel sig ι n below (.inst D qs ls₁ ps as₁) R)
      (h₂ : ∃ R, UnivRel sig ι n below (.inst D qs ls₂ ps as₂) R)
      (hκ : ∀ c ∈ T.constructors, Universe.ListEquiv (c.sortsAt hI₁.inst hI₁.levelSubst)
        (c.sortsAt hI₂.inst hI₂.levelSubst))
      (hΘ : ∀ c ∈ T.constructors, TelStruct sig ι n below S (c.sortsAt hI₁.inst hI₁.levelSubst)
        (c.fieldsAt hI₁.inst hI₁.levelSubst as₁) (c.fieldsAt hI₂.inst hI₂.levelSubst as₂)) :
      UnivStruct sig ι n below S (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂)
  /-- `(struct_D)`, for two instances of a codata type, at the same qualities and grades, whose
  destructors record the same sorts and are related.
  RFC: `\mathsf{struct}_D` -/
  | codata {decl : TypeDeclaration} {D : Name}
      {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls₁ ls₂ : List (Level 0)} {ps : List Grade} {as₁ as₂ : InstanceArgs 0 [] decl.scope}
      (h : sig.HasCodataType D decl T) (hI₁ : decl.AsMany qs ls₁ ps) (hI₂ : decl.AsMany qs ls₂ ps)
      (h₁ : ∃ R, UnivRel sig ι n below (.inst D qs ls₁ ps as₁) R)
      (h₂ : ∃ R, UnivRel sig ι n below (.inst D qs ls₂ ps as₂) R)
      (hκ : Universe.ListEquiv ((T.body hI₁.inst).substLevels hI₁.levelSubst).sorts
        ((T.body hI₂.inst).substLevels hI₂.levelSubst).sorts)
      (hds : DesStruct sig ι n below S ((T.body hI₁.inst).substLevels hI₁.levelSubst)
        ((T.body hI₂.inst).substLevels hI₂.levelSubst) as₁.toSubst as₂.toSubst) :
      UnivStruct sig ι n below S (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂)

/-! ## Structural Equality -/

/-- `(struct_ν)`: the structural equality of the types of `U_n`, the greatest symmetric relation
contained in its unfolding.
The RFC takes the greatest relation contained in its unfolding, without the symmetry, which the
header of this module shows to be needed.
RFC: `\mathsf{struct}_\nu` -/
def StructRel (sig : Signature) (ι : Interpretation) (n : Nat) (below : LevelRel.Below n) :
    TermRel :=
  fun v w => ∃ S : TermRel, (∀ {v w}, S v w → S w v) ∧
    (∀ {v w}, S v w → UnivStruct sig ι n below S v w) ∧ S v w

end Sic.Core
