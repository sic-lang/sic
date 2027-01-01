module

public import Sic.Core.Erasure
public import Sic.Core.Results
public import Sic.Grading.GradeSet
import Sic.Core.Erasure.Occurrences
import Sic.Math.Nat

/-!
# Single Use of a Set of Variables

This module defines when a term uses a set of variables once, as annex 19 of RFC 36 does, and proves
that such a term holds one of them in its erasure, except below two terms.
`t.Once sig μ hΓ X` reads the term alone, with the grades that the signature and the syntax carry,
as the erasure does: along each branch of `t`, one use of one variable of `X`.
The mode `μ`, `01ᵐ` or `11ᵐ`, chooses the axis, the uses in total or at run time, and its set `S^μ`
holds the positions that this axis does not count, those that the erasure by `S^μ` removes.

A recursive result of a branch counts as the variable.
The recursor hands the variables of its scope over to each recursion, so that a branch that uses its
recursive result once and leaves the variable gives the use to the recursion that this result stands
for.
It counts only when its factor counts a use, since a result of factor `0` holds no use of the scope.

A variable of `X` then occurs in the erasure of the term, except below two terms, which take a use
that no occurrence shows:

- a recursor each of whose branches uses a recursive result, of which a recursor on a block without
  constructor, which has no branch, is the simplest;
- the corecursor of a block without destructor, which no observation runs.

In the first, when no variable of `X` occurs in it, no run reaches the use that a recursive result
stands for, either because the recursion ends in no branch that uses the variable or because nothing
can observe the result, and a block without constructor runs no branch.
A block of this kind may still have closed terms, as one whose only constructor has a field of
functions of an empty type into the block, whose recursive result is a function that nothing can
call.
These reasons are about the runs and the closed terms, and this module does not prove them.
In the second, the term keeps the variable in a value that nothing reads.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading Sic.Math

/-! ## Sets of Variables

A branch reads the variables of its scope above its new ones, and the variables of its recursive
results among them, the last one first. -/

/-- The variables of the set `X` of the scope `Γ`, in the scope of a branch, which extends `Γ` by
`v`, `a` and `b` new variables. -/
def Scope.outer {Γ : Scope} (X : Set (Fin Γ.length)) (v a b : Nat) :
    Set (Fin (((Γ.extend v).extend a).extend b).length) :=
  { y | ∃ x, x ∈ X ∧ (y : Nat) = x + (v + a + b) }

/-- `counted_μ(z̄, π̄)`: the variables `z̄` of the recursive results of a branch, the `b` last
variables of its scope, whose factors `π̄`, given by `πs` in order, count a use on the axis of `μ`,
those that are not in `S^μ`.
RFC: `\mathsf{counted}_m` -/
def Scope.results (Γ : Scope) (μ : Mode) (πs : List Grade) (v a b : Nat) :
    Set (Fin (((Γ.extend v).extend a).extend b).length) :=
  { y | ∃ j π, πs[j]? = some π ∧ π ∉ μ.erased ∧ (y : Nat) + (j + 1) = b }

/-! ## Absence

The rules of the single use put the variables that they leave out of a part in the erasure of this
part, from which they are absent. -/

/-- `X` is absent from the erasure of the term by `S^μ`. -/
def Term.Absent (sig : Signature) (μ : Mode) {k : Nat} {Γ : Scope} (hΓ : Γ.FirstOrder)
    (X : Set (Fin Γ.length)) (t : Term k Γ) : Prop :=
  (t.erase sig μ.erased hΓ).Absent X

/-- `X` is absent from the erasure by `S^μ` of the terms, at their parameters `ps`, which removes
each term whose grade is in `S^μ`. -/
def Terms.Absent (sig : Signature) (μ : Mode) {k : Nat} {Γ : Scope} (hΓ : Γ.FirstOrder)
    (X : Set (Fin Γ.length)) (ts : Terms k Γ) (ps : List Parameter) : Prop :=
  (ts.erase sig μ.erased hΓ ps).Absent X

/-! ## Single Use

The rules follow the parts that the erasure by `S^μ` keeps. -/

mutual

/-- `once_μ(X, t)`: on the axis of the mode `μ`, `01ᵐ` or `11ᵐ`, the term `t` uses one variable of
`X` once.
A sort, a constant, an instance, an equality and a proof of an equality have no rule, since they use
no variable. -/
inductive Term.Once (sig : Signature) (μ : Mode) : {k : Nat} → {Γ : Scope} → Γ.FirstOrder →
    Set (Fin Γ.length) → Term k Γ → Prop where
  /-- A variable of `X`.
  RFC: `\mathsf{once}_t.x` -/
  | var {k : Nat} {Γ : Scope} {hΓ : Γ.FirstOrder} {X : Set (Fin Γ.length)} {x : Var Γ .var}
      {ts : Args k Γ []} (hx : x.toFin ∈ X) : Term.Once sig μ hΓ X (.var x ts)
  /-- A constructor one of whose fields, of a grade that is not in `S^μ`, uses `X` once, `X` being
  absent from the others that the erasure keeps.
  RFC: `\mathsf{once}_t.c` -/
  | ctor {k : Nat} {Γ Δ : Scope} {hΓ : Γ.FirstOrder} {X : Set (Fin Γ.length)} {D c : Name}
      {qs : List Quality} {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ Δ}
      {ts : Terms k Γ} {i : Nat} {fs : List Parameter} (hi : sig.constructorCase D c = some i)
      (hf : sig.fieldParams D c qs ps = some fs) (hts : Terms.Once sig μ hΓ X ts fs) :
      Term.Once sig μ hΓ X (.ctor D qs ls ps as c ts)
  /-- An observation whose term uses `X` once, `X` being absent from the arguments
  that the erasure keeps.
  RFC: `\mathsf{once}_t.\mathsf{obs}` -/
  | obs {k : Nat} {Γ Δ : Scope} {hΓ : Γ.FirstOrder} {X : Set (Fin Γ.length)} {D d : Name}
      {qs : List Quality} {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ Δ}
      {t : Term k Γ} {bs : Terms k Γ} {i : Nat}
      {fs : Σ ps : List Parameter, ResultOwnership Grade ps.length × Grade}
      (hi : sig.destructorCase D d = some i) (hf : sig.argumentParams D d qs ps = some fs)
      (ht : Term.Once sig μ hΓ X t) (hbs : Terms.Absent sig μ hΓ X bs fs.1) :
      Term.Once sig μ hΓ X (.obs D qs ls ps as t d bs)
  /-- An observation one of whose arguments, of a grade that is not in `S^μ`, uses `X` once, `X`
  being absent from the term and from the others that the erasure keeps.
  RFC: `\mathsf{once}_t.\mathsf{args}` -/
  | arg {k : Nat} {Γ Δ : Scope} {hΓ : Γ.FirstOrder} {X : Set (Fin Γ.length)} {D d : Name}
      {qs : List Quality} {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ Δ}
      {t : Term k Γ} {bs : Terms k Γ} {i : Nat}
      {fs : Σ ps : List Parameter, ResultOwnership Grade ps.length × Grade}
      (hi : sig.destructorCase D d = some i) (hf : sig.argumentParams D d qs ps = some fs)
      (ht : Term.Absent sig μ hΓ X t) (hbs : Terms.Once sig μ hΓ X bs fs.1) :
      Term.Once sig μ hΓ X (.obs D qs ls ps as t d bs)
  /-- A transport whose term `u`, to which it erases, uses `X` once.
  RFC: `\mathsf{once}_t.\mathsf{transp}` -/
  | transp {k : Nat} {Γ : Scope} {hΓ : Γ.FirstOrder} {X : Set (Fin Γ.length)}
      {A t₁ t₂ t u : Term k Γ} {C : Term k (Γ.extend 1)} {κ : Universe k}
      (hu : Term.Once sig μ hΓ X u) : Term.Once sig μ hΓ X (.transp A t₁ t₂ C κ t u)
  /-- A recursor of a grade that is not in `S^μ` whose term uses `X` once, `X` being absent from
  every branch.
  RFC: `\mathsf{once}_t.\mathsf{rec}` -/
  | recursor {k : Nat} {Γ Δ : Scope} {hΓ : Γ.FirstOrder} {X : Set (Fin Γ.length)}
      {r ς χ : Grade} {D : Name} {qs : List Quality} {ls : List (Level k)} {ps : List Grade}
      {as : InstanceArgs k Γ Δ} {t : Term k Γ} {κ : Universe k} {Cs : Motives k Γ}
      {us : Branches k Γ} (hr : r ∉ μ.erased) (ht : Term.Once sig μ hΓ X t)
      (hus : ∀ i v a b (u : Term k (((Γ.extend v).extend a).extend b)),
        us.get i = some ⟨v, a, b, u⟩ →
        Term.Absent sig μ (((hΓ.extend v).extend a).extend b) (Scope.outer X v a b) u) :
      Term.Once sig μ hΓ X (.recursor r ς χ D qs ls ps as t κ Cs us)
  /-- A recursor each of whose branches uses once `X` or its recursive results, `X` being absent
  from the term unless `r` is in `S^μ`, since the erasure then removes the term.
  The factors `πs i` of the recursive results of the branch `i` are those that `Usage.recursor`
  reads, by the same premise.
  RFC: `\mathsf{once}_t.\mathsf{with}` -/
  | branches {k : Nat} {Γ : Scope} {hΓ : Γ.FirstOrder} {X : Set (Fin Γ.length)}
      {decl : TypeDeclaration} {D : Name}
      {T : DataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ decl.scope} {r ς χ : Grade}
      {κ : Universe k} {t : Term k Γ} {Cs : Motives k Γ} {us : Branches k Γ}
      {πs : Nat → List Grade}
      (h : sig.HasDataType D decl T) (hI : decl.AsMany qs ls ps)
      (hul : us.length = decl.cases.length)
      (hR : ∀ c : decl.DataCase,
        ∃ R : Telescope k
            ((Γ.extend decl.varyingParams.length).extend (c.con.params hI.inst).length)
            (c.con.nestResultParams hI.inst decl.names),
          Constructor.ResultTypes sig ⟨κ.quality, r, ς⟩ c.con hI.inst decl.names
            hI.levelSubst (as.boundVarying decl.varying)
            (decl.motivesLifting hI as κ.level χ Cs) R (πs c.i))
      (ht : r ∉ μ.erased → Term.Absent sig μ hΓ X t)
      (hus : ∀ i v a b (u : Term k (((Γ.extend v).extend a).extend b)),
        us.get i = some ⟨v, a, b, u⟩ →
        Term.Once sig μ (((hΓ.extend v).extend a).extend b)
          (Scope.outer X v a b ∪ Scope.results Γ μ (πs i) v a b) u) :
      Term.Once sig μ hΓ X (.recursor r ς χ D qs ls ps as t κ Cs us)
  /-- A corecursor one entry of whose state, used with a grade that is not in `S^μ`, uses `X` once,
  `X` being absent from the others and from the branches, among those that the erasure keeps.
  RFC: `\mathsf{once}_t.\mathsf{from}` -/
  | corec {k : Nat} {Γ Δ : Scope} {hΓ : Γ.FirstOrder} {X : Set (Fin Γ.length)} {r : Grade}
      {D : Name} {qs : List Quality} {ls : List (Level k)} {ps : List Grade}
      {as : InstanceArgs k Γ Δ} {ss : Terms k Γ} {Ss : States k Γ} {gs : DestructorBranches k Γ}
      {n : Nat} {ps' : List Parameter} {S : Telescope k (Γ.extend n) ps'} {qs' : List Grade}
      (hS : (sig.position D).bind Ss.get = some ⟨n, ps', S⟩)
      (hq : sig.destructorGrades D qs ps = some qs')
      (hss : Terms.Once sig μ hΓ X ss (ps'.map fun p => ⟨r * p.usage, p.requirement⟩))
      (hgs : ∀ i v b c (g : Term k (((Γ.extend v).extend b).extend c)) p,
        gs.get i = some ⟨v, b, c, g⟩ → qs'[i]? = some p → p ∉ μ.erased →
        Term.Absent sig μ (((hΓ.extend v).extend b).extend c) (Scope.outer X v b c) g) :
      Term.Once sig μ hΓ X (.corec r D qs ls ps as ss Ss gs)
  /-- A corecursor each of whose branches, of a destructor of a grade that is not in `S^μ`, uses `X`
  once, `X` being absent from the entries of the state that the erasure keeps.
  RFC: `\mathsf{once}_t.\mathsf{with}_{\bar g}` -/
  | cobranches {k : Nat} {Γ Δ : Scope} {hΓ : Γ.FirstOrder} {X : Set (Fin Γ.length)} {r : Grade}
      {D : Name} {qs : List Quality} {ls : List (Level k)} {ps : List Grade}
      {as : InstanceArgs k Γ Δ} {ss : Terms k Γ} {Ss : States k Γ} {gs : DestructorBranches k Γ}
      {n : Nat} {ps' : List Parameter} {S : Telescope k (Γ.extend n) ps'} {qs' : List Grade}
      (hS : (sig.position D).bind Ss.get = some ⟨n, ps', S⟩)
      (hq : sig.destructorGrades D qs ps = some qs')
      (hss : Terms.Absent sig μ hΓ X ss (ps'.map fun p => ⟨r * p.usage, p.requirement⟩))
      (hp : ∀ i v b c (g : Term k (((Γ.extend v).extend b).extend c)),
        gs.get i = some ⟨v, b, c, g⟩ → ∃ p, qs'[i]? = some p ∧ p ∉ μ.erased)
      (hgs : ∀ i v b c (g : Term k (((Γ.extend v).extend b).extend c)),
        gs.get i = some ⟨v, b, c, g⟩ →
        Term.Once sig μ (((hΓ.extend v).extend b).extend c) (Scope.outer X v b c) g) :
      Term.Once sig μ hΓ X (.corec r D qs ls ps as ss Ss gs)

/-- `once_{μ; p̄ ◀ r̄}(X, t̄)`: one of the terms, whose parameter among `ps` has a grade that
is not in `S^μ`, uses `X` once, `X` being absent from the others that the erasure keeps. -/
inductive Terms.Once (sig : Signature) (μ : Mode) : {k : Nat} → {Γ : Scope} → Γ.FirstOrder →
    Set (Fin Γ.length) → Terms k Γ → List Parameter → Prop where
  /-- The first term.
  RFC: `\mathsf{once}_{\bar t}.t` -/
  | head {k : Nat} {Γ : Scope} {hΓ : Γ.FirstOrder} {X : Set (Fin Γ.length)} {t : Term k Γ}
      {ts : Terms k Γ} {p : Parameter} {ps : List Parameter} (hp : p.usage ∉ μ.erased)
      (ht : Term.Once sig μ hΓ X t) (hts : Terms.Absent sig μ hΓ X ts ps) :
      Terms.Once sig μ hΓ X (.cons t ts) (p :: ps)
  /-- One of the others.
  RFC: `\mathsf{once}_{\bar t}.\bar t` -/
  | tail {k : Nat} {Γ : Scope} {hΓ : Γ.FirstOrder} {X : Set (Fin Γ.length)} {t : Term k Γ}
      {ts : Terms k Γ} {p : Parameter} {ps : List Parameter}
      (ht : p.usage ∉ μ.erased → Term.Absent sig μ hΓ X t) (hts : Terms.Once sig μ hΓ X ts ps) :
      Terms.Once sig μ hΓ X (.cons t ts) (p :: ps)

end

/-! ## Uses without Occurrence

Two terms take a use of a variable that no occurrence shows. -/

/-- `drop_μ(t)`: the term is one of the two that take a use without an occurrence. -/
inductive Term.IsDrop (sig : Signature) (μ : Mode) : {k : Nat} → {Γ : Scope} → Γ.FirstOrder →
    Term k Γ → Prop where
  /-- A recursor each of whose branches uses a recursive result whose factor counts a use: a
  variable of `counted_μ(z̄, π̄)` occurs in the erasure of the branch.
  A recursor on a block without constructor, which has no branch, is one.
  RFC: `\mathsf{drop}_t.\mathsf{rec}` -/
  | recursor {k : Nat} {Γ : Scope} {hΓ : Γ.FirstOrder} {decl : TypeDeclaration} {D : Name}
      {T : DataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ decl.scope} {r ς χ : Grade}
      {κ : Universe k} {t : Term k Γ} {Cs : Motives k Γ} {us : Branches k Γ}
      {πs : Nat → List Grade}
      (h : sig.HasDataType D decl T) (hI : decl.AsMany qs ls ps)
      (hul : us.length = decl.cases.length)
      (hR : ∀ c : decl.DataCase,
        ∃ R : Telescope k
            ((Γ.extend decl.varyingParams.length).extend (c.con.params hI.inst).length)
            (c.con.nestResultParams hI.inst decl.names),
          Constructor.ResultTypes sig ⟨κ.quality, r, ς⟩ c.con hI.inst decl.names
            hI.levelSubst (as.boundVarying decl.varying)
            (decl.motivesLifting hI as κ.level χ Cs) R (πs c.i))
      (hus : ∀ i v a b (u : Term k (((Γ.extend v).extend a).extend b)),
        us.get i = some ⟨v, a, b, u⟩ →
        ∃ y, y ∈ Scope.results Γ μ (πs i) v a b ∧
          (u.erase sig μ.erased (((hΓ.extend v).extend a).extend b)).Occurs y) :
      Term.IsDrop sig μ hΓ (.recursor r ς χ D qs ls ps as t κ Cs us)
  /-- The corecursor of a block without destructor, which has no branch.
  RFC: `\mathsf{drop}_t.\mathsf{corec}` -/
  | corec {k : Nat} {Γ Δ : Scope} {hΓ : Γ.FirstOrder} {r : Grade} {D : Name} {qs : List Quality}
      {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ Δ} {ss : Terms k Γ}
      {Ss : States k Γ} : Term.IsDrop sig μ hΓ (.corec r D qs ls ps as ss Ss .nil)

mutual

/-- `drops_μ(t)`: the term, or a part of it that its erasure by `S^μ` keeps, is one of the two that
take a use without an occurrence. -/
inductive Term.HasDrop (sig : Signature) (μ : Mode) : {k : Nat} → {Γ : Scope} → Γ.FirstOrder →
    Term k Γ → Prop where
  /-- The term itself.
  RFC: `\mathsf{drops}_t.\mathsf{drop}` -/
  | here {k : Nat} {Γ : Scope} {hΓ : Γ.FirstOrder} {t : Term k Γ} (h : Term.IsDrop sig μ hΓ t) :
      Term.HasDrop sig μ hΓ t
  /-- In a field of a constructor.
  RFC: `\mathsf{drops}_t.c` -/
  | ctor {k : Nat} {Γ Δ : Scope} {hΓ : Γ.FirstOrder} {D c : Name} {qs : List Quality}
      {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ Δ} {ts : Terms k Γ} {i : Nat}
      {fs : List Parameter} (hi : sig.constructorCase D c = some i)
      (hf : sig.fieldParams D c qs ps = some fs) (h : Terms.HasDrop sig μ hΓ ts fs) :
      Term.HasDrop sig μ hΓ (.ctor D qs ls ps as c ts)
  /-- In the term of an observation.
  RFC: `\mathsf{drops}_t.\mathsf{obs}` -/
  | obs {k : Nat} {Γ Δ : Scope} {hΓ : Γ.FirstOrder} {D d : Name} {qs : List Quality}
      {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ Δ} {t : Term k Γ}
      {bs : Terms k Γ} {i : Nat} (hi : sig.destructorCase D d = some i)
      (h : Term.HasDrop sig μ hΓ t) : Term.HasDrop sig μ hΓ (.obs D qs ls ps as t d bs)
  /-- In an argument of an observation.
  RFC: `\mathsf{drops}_t.\mathsf{args}` -/
  | arg {k : Nat} {Γ Δ : Scope} {hΓ : Γ.FirstOrder} {D d : Name} {qs : List Quality}
      {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ Δ} {t : Term k Γ}
      {bs : Terms k Γ} {i : Nat}
      {fs : Σ ps : List Parameter, ResultOwnership Grade ps.length × Grade}
      (hi : sig.destructorCase D d = some i) (hf : sig.argumentParams D d qs ps = some fs)
      (h : Terms.HasDrop sig μ hΓ bs fs.1) : Term.HasDrop sig μ hΓ (.obs D qs ls ps as t d bs)
  /-- In the term `u` of a transport.
  RFC: `\mathsf{drops}_t.\mathsf{transp}` -/
  | transp {k : Nat} {Γ : Scope} {hΓ : Γ.FirstOrder} {A t₁ t₂ t u : Term k Γ}
      {C : Term k (Γ.extend 1)} {κ : Universe k} (h : Term.HasDrop sig μ hΓ u) :
      Term.HasDrop sig μ hΓ (.transp A t₁ t₂ C κ t u)
  /-- In the term of a recursor of a grade that is not in `S^μ`.
  RFC: `\mathsf{drops}_t.\mathsf{rec}` -/
  | recursor {k : Nat} {Γ Δ : Scope} {hΓ : Γ.FirstOrder} {r ς χ : Grade} {D : Name}
      {qs : List Quality} {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ Δ}
      {t : Term k Γ} {κ : Universe k} {Cs : Motives k Γ} {us : Branches k Γ}
      (hr : r ∉ μ.erased) (h : Term.HasDrop sig μ hΓ t) :
      Term.HasDrop sig μ hΓ (.recursor r ς χ D qs ls ps as t κ Cs us)
  /-- In a branch of a recursor.
  RFC: `\mathsf{drops}_t.\mathsf{with}` -/
  | branch {k : Nat} {Γ Δ : Scope} {hΓ : Γ.FirstOrder} {r ς χ : Grade} {D : Name}
      {qs : List Quality} {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ Δ}
      {t : Term k Γ} {κ : Universe k} {Cs : Motives k Γ} {us : Branches k Γ} {i v a b : Nat}
      {u : Term k (((Γ.extend v).extend a).extend b)} (hu : us.get i = some ⟨v, a, b, u⟩)
      (h : Term.HasDrop sig μ (((hΓ.extend v).extend a).extend b) u) :
      Term.HasDrop sig μ hΓ (.recursor r ς χ D qs ls ps as t κ Cs us)
  /-- In an entry of the state of a corecursor.
  RFC: `\mathsf{drops}_t.\mathsf{from}` -/
  | corec {k : Nat} {Γ Δ : Scope} {hΓ : Γ.FirstOrder} {r : Grade} {D : Name} {qs : List Quality}
      {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ Δ} {ss : Terms k Γ}
      {Ss : States k Γ} {gs : DestructorBranches k Γ} {n : Nat} {ps' : List Parameter}
      {S : Telescope k (Γ.extend n) ps'} (hS : (sig.position D).bind Ss.get = some ⟨n, ps', S⟩)
      (h : Terms.HasDrop sig μ hΓ ss (ps'.map fun p => ⟨r * p.usage, p.requirement⟩)) :
      Term.HasDrop sig μ hΓ (.corec r D qs ls ps as ss Ss gs)
  /-- In a branch of a corecursor whose destructor has a grade that is not in `S^μ`.
  RFC: `\mathsf{drops}_t.\mathsf{with}_{\bar g}` -/
  | cobranch {k : Nat} {Γ Δ : Scope} {hΓ : Γ.FirstOrder} {r : Grade} {D : Name}
      {qs : List Quality} {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ Δ}
      {ss : Terms k Γ} {Ss : States k Γ} {gs : DestructorBranches k Γ} {qs' : List Grade}
      {i v b c : Nat} {g : Term k (((Γ.extend v).extend b).extend c)} {p : Grade}
      (hq : sig.destructorGrades D qs ps = some qs') (hg : gs.get i = some ⟨v, b, c, g⟩)
      (hi : qs'[i]? = some p) (hp : p ∉ μ.erased)
      (h : Term.HasDrop sig μ (((hΓ.extend v).extend b).extend c) g) :
      Term.HasDrop sig μ hΓ (.corec r D qs ls ps as ss Ss gs)

/-- `drops_{μ; p̄ ◀ r̄}(t̄)`: one of the terms, whose parameter among `ps` has a grade that is not
in `S^μ`, takes a use without an occurrence in a part that its erasure keeps. -/
inductive Terms.HasDrop (sig : Signature) (μ : Mode) : {k : Nat} → {Γ : Scope} → Γ.FirstOrder →
    Terms k Γ → List Parameter → Prop where
  /-- In the first term.
  RFC: `\mathsf{drops}_{\bar t}.t` -/
  | head {k : Nat} {Γ : Scope} {hΓ : Γ.FirstOrder} {t : Term k Γ} {ts : Terms k Γ} {p : Parameter}
      {ps : List Parameter} (hp : p.usage ∉ μ.erased) (h : Term.HasDrop sig μ hΓ t) :
      Terms.HasDrop sig μ hΓ (.cons t ts) (p :: ps)
  /-- In the others.
  RFC: `\mathsf{drops}_{\bar t}.\bar t` -/
  | tail {k : Nat} {Γ : Scope} {hΓ : Γ.FirstOrder} {t : Term k Γ} {ts : Terms k Γ} {p : Parameter}
      {ps : List Parameter} (h : Terms.HasDrop sig μ hΓ ts ps) :
      Terms.HasDrop sig μ hΓ (.cons t ts) (p :: ps)

end

/-! ## Occurrences

A term that uses a set of variables once holds one of them in its erasure, except below the two
terms that take a use without an occurrence. -/

mutual

/-- A term that uses `X` once holds a variable of `X` in its erasure by `S^μ`, or a part that this
erasure keeps is one of the two terms that take a use without an occurrence.
Each branch of a recursor that uses `X` once by its branches holds a variable of `X`, which then
occurs in the recursor, or such a part, or a recursive result: when none gives one of the first two,
all of them hold a recursive result, and the recursor is itself one of the two terms.
RFC: `\mathsf{once}_{\mathsf{occurs}}` -/
theorem Term.Once.occurs {sig : Signature} {μ : Mode} {k : Nat} {Γ : Scope} {hΓ : Γ.FirstOrder}
    {X : Set (Fin Γ.length)} {t : Term k Γ} : Term.Once sig μ hΓ X t →
      (∃ x, x ∈ X ∧ (t.erase sig μ.erased hΓ).Occurs x) ∨ Term.HasDrop sig μ hΓ t
  | .var (x := x) hx => .inl ⟨x.toFin, hx, .var⟩
  | .ctor hi hf hts => by
    rcases Terms.Once.occurs hts with ⟨x, hx, ho⟩ | hd
    · refine .inl ⟨x, hx, ?_⟩
      simp only [Term.erase, hi, hf, Option.getD_some]
      exact .ctor ho
    · exact .inr (.ctor hi hf hd)
  | .obs hi _ ht _ => by
    rcases Term.Once.occurs ht with ⟨x, hx, ho⟩ | hd
    · refine .inl ⟨x, hx, ?_⟩
      simp only [Term.erase, hi]
      exact .obs ho
    · exact .inr (.obs hi hd)
  | .arg hi hf _ hbs => by
    rcases Terms.Once.occurs hbs with ⟨x, hx, ho⟩ | hd
    · refine .inl ⟨x, hx, ?_⟩
      simp only [Term.erase, hi, hf, Option.getD_some]
      exact .arg ho
    · exact .inr (.arg hi hf hd)
  | .transp hu => by
    rcases Term.Once.occurs hu with ho | hd
    · exact .inl ho
    · exact .inr (.transp hd)
  | .recursor hr ht _ => by
    rcases Term.Once.occurs ht with ⟨x, hx, ho⟩ | hd
    · refine .inl ⟨x, hx, ?_⟩
      simp only [Term.erase, hr, ↓reduceIte]
      exact .recursor ho
    · exact .inr (.recursor hr hd)
  | .branches (us := us) (πs := πs) h hI hul hR _ hus => by
    refine (Nat.forall_or_of_forall_lt (P := fun i => ∀ v a b u, us.get i = some ⟨v, a, b, u⟩ →
      ∃ y, y ∈ Scope.results Γ μ (πs i) v a b ∧
        (u.erase sig μ.erased (((hΓ.extend v).extend a).extend b)).Occurs y)
      us.length fun i _ => ?_).elim (fun hb => .inr (.here (.recursor h hI hul hR
        fun i v a b u hu => hb i (Branches.lt_length_of_get hu) v a b u hu))) id
    cases hu : us.get i with
    | none => exact .inl fun _ _ _ _ h => nomatch h
    | some w =>
      obtain ⟨v, a, b, u⟩ := w
      rcases Term.Once.occurs (hus i v a b u hu) with ⟨y, ⟨x, hx, hy⟩ | hy, ho⟩ | hd
      · refine .inr (.inl ⟨x, hx, ?_⟩)
        rw [Term.erase]
        exact .branch (Branches.erase_occurs hΓ _ us _ _ hu hy ho)
      · refine .inl fun _ _ _ _ h => ?_
        cases h
        exact ⟨y, hy, ho⟩
      · exact .inr (.inr (.branch hu hd))
  | .corec hS _ hss _ => by
    rcases Terms.Once.occurs hss with ⟨x, hx, ho⟩ | hd
    · refine .inl ⟨x, hx, ?_⟩
      simp only [Term.erase, hS, Option.elim]
      exact .corec ho
    · exact .inr (.corec hS hd)
  | .cobranches (gs := .nil) _ _ _ _ _ => .inr (.here .corec)
  | .cobranches (gs := .cons v b c g gs) _ hq _ hp hgs => by
    obtain ⟨p, hi, hpS⟩ := hp 0 v b c g rfl
    rcases Term.Once.occurs (hgs 0 v b c g rfl) with ⟨y, ⟨x, hx, hy⟩, ho⟩ | hd
    · refine .inl ⟨x, hx, ?_⟩
      simp only [Term.erase, hq, Option.getD_some]
      exact .cobranch (DestructorBranches.erase_occurs hΓ _ _ _ _ rfl hi hpS hy ho)
    · exact .inr (.cobranch hq rfl hi hpS hd)

theorem Terms.Once.occurs {sig : Signature} {μ : Mode} {k : Nat} {Γ : Scope} {hΓ : Γ.FirstOrder}
    {X : Set (Fin Γ.length)} {ts : Terms k Γ} {ps : List Parameter} :
    Terms.Once sig μ hΓ X ts ps →
      (∃ x, x ∈ X ∧ (ts.erase sig μ.erased hΓ ps).Occurs x) ∨ Terms.HasDrop sig μ hΓ ts ps
  | .head hp ht _ => by
    rcases Term.Once.occurs ht with ⟨x, hx, ho⟩ | hd
    · refine .inl ⟨x, hx, ?_⟩
      simp only [Terms.erase, hp, ↓reduceIte]
      exact .head ho
    · exact .inr (.head hp hd)
  | .tail _ hts => by
    rcases Terms.Once.occurs hts with ⟨x, hx, ho⟩ | hd
    · exact .inl ⟨x, hx, .tail ho⟩
    · exact .inr (.tail hd)

end

end Sic.Core
