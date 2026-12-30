module

public import Sic.Core.Usage.Absence
import Sic.Core.Erasure.Renaming
import Sic.Core.Results.Functionality
import Sic.Core.Syntax.Signature
import Sic.Core.Usage.Inversion

/-!
# Single Use of the Permissions

This module defines when a term uses a set of variables once, and proves that a term uses once each
variable whose grade allows one use, neither fewer nor more, at run time or in total.
`t.Once sig μ hΓ X` reads the term alone, with the grades that the signature and the syntax carry,
as the erasure does: along each path that a run of `t` takes, one use of one variable of `X`.
The mode `μ`, `01ᵐ` or `11ᵐ`, chooses the axis, the uses in total or at run time, and its set `S^μ`
holds the positions that this axis does not count, those that the erasure by `S^μ` removes.

A recursive result of a branch counts as the variable.
The recursor hands the variables of its scope over to each recursion, so that a branch that uses its
recursive result once and leaves the variable gives the use to the recursion on a field, which runs
the branches again on this field.
It counts only when its factor counts a use, since a result of factor `0` runs no recursion.

A variable of `X` then occurs in the erasure of the term, except below two terms, which take a use
that no occurrence shows:

- a recursor each of whose branches uses a recursive result, of which a recursor on a block without
  constructor, which has no branch, is the simplest;
- the corecursor of a block without destructor, which no observation runs.

In the first, each run of a branch hands the use over to a recursion on a part of the term, so that
no run reaches the use that the last recursive result stands for, and a block without constructor
runs no branch.
This reason is about the runs, and this module does not prove it.
A block of this kind may have closed terms, as one whose only constructor has a field of functions
of an empty type into the block, which a recursion observes at no argument.
In the second, the term keeps the variable in a value that nothing reads.
The usage gives both terms at every bound in the image of the mode, so that it sees no difference
between a use that they take and none.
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

/-- `Z`: the variables of the recursive results of a branch, the `b` last variables of its scope,
whose factors, given by `πs` in order, count a use on the axis of `μ`, those that are not in
`S^μ`. -/
def Scope.results (Γ : Scope) (μ : Mode) (πs : List Grade) (v a b : Nat) :
    Set (Fin (((Γ.extend v).extend a).extend b).length) :=
  { y | ∃ j π, πs[j]? = some π ∧ π ∉ μ.erased ∧ (y : Nat) + (j + 1) = b }

/-! ## Absence

The rules of the single use put the variables that they leave out of a part in the erasure of this
part, from which they are absent. -/

/-- No variable of `X` occurs in the erasure of the term by `S^μ`. -/
def Term.Absent (sig : Signature) (μ : Mode) {k : Nat} {Γ : Scope} (hΓ : Γ.FirstOrder)
    (X : Set (Fin Γ.length)) (t : Term k Γ) : Prop :=
  ∀ x, x ∈ X → ¬ (t.erase sig μ.erased hΓ).Occurs x

/-- No variable of `X` occurs in the erasure by `S^μ` of the terms, at their parameters `ps`, which
removes each term whose grade is in `S^μ`. -/
def Terms.Absent (sig : Signature) (μ : Mode) {k : Nat} {Γ : Scope} (hΓ : Γ.FirstOrder)
    (X : Set (Fin Γ.length)) (ts : Terms k Γ) (ps : List Parameter) : Prop :=
  ∀ x, x ∈ X → ¬ (ts.erase sig μ.erased hΓ ps).Occurs x

/-! ## Single Use

The rules follow the parts that the erasure by `S^μ` keeps. -/

mutual

/-- `once(X, t)`: on the axis of the mode `μ`, `01ᵐ` or `11ᵐ`, the term `t` uses one variable of `X`
once.
A sort, a constant, an instance, an equality and a proof of an equality have no rule, since they use
no variable. -/
inductive Term.Once (sig : Signature) (μ : Mode) : {k : Nat} → {Γ : Scope} → Γ.FirstOrder →
    Set (Fin Γ.length) → Term k Γ → Prop where
  /-- A variable of `X`. -/
  | var {k : Nat} {Γ : Scope} {hΓ : Γ.FirstOrder} {X : Set (Fin Γ.length)} {x : Var Γ .var}
      {ts : Args k Γ []} (hx : x.toFin ∈ X) : Term.Once sig μ hΓ X (.var x ts)
  /-- A constructor one of whose fields, of a grade that is not in `S^μ`, uses `X` once, `X` being
  absent from the others. -/
  | ctor {k : Nat} {Γ Δ : Scope} {hΓ : Γ.FirstOrder} {X : Set (Fin Γ.length)} {D c : Name}
      {qs : List Quality} {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ Δ}
      {ts : Terms k Γ} {i : Nat} {fs : List Parameter} (hi : sig.constructorCase D c = some i)
      (hf : sig.fieldParams D c qs ps = some fs) (hts : Terms.Once sig μ hΓ X ts fs) :
      Term.Once sig μ hΓ X (.ctor D qs ls ps as c ts)
  /-- An observation whose term uses `X` once, `X` being absent from the arguments. -/
  | obs {k : Nat} {Γ Δ : Scope} {hΓ : Γ.FirstOrder} {X : Set (Fin Γ.length)} {D d : Name}
      {qs : List Quality} {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ Δ}
      {t : Term k Γ} {bs : Terms k Γ} {i : Nat}
      {fs : Σ ps : List Parameter, ResultOwnership Grade ps.length × Grade}
      (hi : sig.destructorCase D d = some i) (hf : sig.argumentParams D d qs ps = some fs)
      (ht : Term.Once sig μ hΓ X t) (hbs : Terms.Absent sig μ hΓ X bs fs.1) :
      Term.Once sig μ hΓ X (.obs D qs ls ps as t d bs)
  /-- An observation one of whose arguments, of a grade that is not in `S^μ`, uses `X` once, `X`
  being absent from the term and from the others. -/
  | arg {k : Nat} {Γ Δ : Scope} {hΓ : Γ.FirstOrder} {X : Set (Fin Γ.length)} {D d : Name}
      {qs : List Quality} {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ Δ}
      {t : Term k Γ} {bs : Terms k Γ} {i : Nat}
      {fs : Σ ps : List Parameter, ResultOwnership Grade ps.length × Grade}
      (hi : sig.destructorCase D d = some i) (hf : sig.argumentParams D d qs ps = some fs)
      (ht : Term.Absent sig μ hΓ X t) (hbs : Terms.Once sig μ hΓ X bs fs.1) :
      Term.Once sig μ hΓ X (.obs D qs ls ps as t d bs)
  /-- A transport whose term `u`, to which it erases, uses `X` once. -/
  | transp {k : Nat} {Γ : Scope} {hΓ : Γ.FirstOrder} {X : Set (Fin Γ.length)}
      {A t₁ t₂ t u : Term k Γ} {C : Term k (Γ.extend 1)} {κ : Universe k}
      (hu : Term.Once sig μ hΓ X u) : Term.Once sig μ hΓ X (.transp A t₁ t₂ C κ t u)
  /-- A recursor of a grade that is not in `S^μ` whose term uses `X` once, `X` being absent from
  every branch. -/
  | recursor {k : Nat} {Γ Δ : Scope} {hΓ : Γ.FirstOrder} {X : Set (Fin Γ.length)}
      {r ς χ : Grade} {D : Name} {qs : List Quality} {ls : List (Level k)} {ps : List Grade}
      {as : InstanceArgs k Γ Δ} {t : Term k Γ} {κ : Universe k} {Cs : Motives k Γ}
      {us : Branches k Γ} (hr : r ∉ μ.erased) (ht : Term.Once sig μ hΓ X t)
      (hus : ∀ i v a b (u : Term k (((Γ.extend v).extend a).extend b)),
        us.get i = some ⟨v, a, b, u⟩ →
        Term.Absent sig μ (((hΓ.extend v).extend a).extend b) (Scope.outer X v a b) u) :
      Term.Once sig μ hΓ X (.recursor r ς χ D qs ls ps as t κ Cs us)
  /-- A recursor each of whose branches uses once `X` or its recursive results, `X` being absent
  from the term.
  The factors `πs i` of the recursive results of the branch `i` are those that `Usage.recursor`
  reads, by the same premise. -/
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
  `X` being absent from the others and from every branch that the erasure keeps. -/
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
  once, `X` being absent from the state. -/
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

/-- `once(X, t̄)`: one of the terms, whose parameter among `ps` has a grade that is not in `S^μ`,
uses `X` once, `X` being absent from the others. -/
inductive Terms.Once (sig : Signature) (μ : Mode) : {k : Nat} → {Γ : Scope} → Γ.FirstOrder →
    Set (Fin Γ.length) → Terms k Γ → List Parameter → Prop where
  /-- The first term. -/
  | head {k : Nat} {Γ : Scope} {hΓ : Γ.FirstOrder} {X : Set (Fin Γ.length)} {t : Term k Γ}
      {ts : Terms k Γ} {p : Parameter} {ps : List Parameter} (hp : p.usage ∉ μ.erased)
      (ht : Term.Once sig μ hΓ X t) (hts : Terms.Absent sig μ hΓ X ts ps) :
      Terms.Once sig μ hΓ X (.cons t ts) (p :: ps)
  /-- One of the others. -/
  | tail {k : Nat} {Γ : Scope} {hΓ : Γ.FirstOrder} {X : Set (Fin Γ.length)} {t : Term k Γ}
      {ts : Terms k Γ} {p : Parameter} {ps : List Parameter}
      (ht : p.usage ∉ μ.erased → Term.Absent sig μ hΓ X t) (hts : Terms.Once sig μ hΓ X ts ps) :
      Terms.Once sig μ hΓ X (.cons t ts) (p :: ps)

end

/-! ## Uses without Occurrence

Two terms take a use of a variable that no occurrence shows. -/

/-- The term is one of the two that take a use without an occurrence. -/
inductive Term.IsDrop (sig : Signature) (μ : Mode) : {k : Nat} → {Γ : Scope} → Γ.FirstOrder →
    Term k Γ → Prop where
  /-- A recursor each of whose branches uses a recursive result whose factor counts a use: a
  variable of `Z` occurs in the erasure of the branch.
  A recursor on a block without constructor, which has no branch, is one. -/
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
  /-- The corecursor of a block without destructor, which has no branch. -/
  | corec {k : Nat} {Γ Δ : Scope} {hΓ : Γ.FirstOrder} {r : Grade} {D : Name} {qs : List Quality}
      {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ Δ} {ss : Terms k Γ}
      {Ss : States k Γ} : Term.IsDrop sig μ hΓ (.corec r D qs ls ps as ss Ss .nil)

mutual

/-- The term, or a part of it that its erasure by `S^μ` keeps, is one of the two that take a use
without an occurrence. -/
inductive Term.HasDrop (sig : Signature) (μ : Mode) : {k : Nat} → {Γ : Scope} → Γ.FirstOrder →
    Term k Γ → Prop where
  /-- The term itself. -/
  | here {k : Nat} {Γ : Scope} {hΓ : Γ.FirstOrder} {t : Term k Γ} (h : Term.IsDrop sig μ hΓ t) :
      Term.HasDrop sig μ hΓ t
  /-- In a field of a constructor. -/
  | ctor {k : Nat} {Γ Δ : Scope} {hΓ : Γ.FirstOrder} {D c : Name} {qs : List Quality}
      {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ Δ} {ts : Terms k Γ} {i : Nat}
      {fs : List Parameter} (hi : sig.constructorCase D c = some i)
      (hf : sig.fieldParams D c qs ps = some fs) (h : Terms.HasDrop sig μ hΓ ts fs) :
      Term.HasDrop sig μ hΓ (.ctor D qs ls ps as c ts)
  /-- In the term of an observation. -/
  | obs {k : Nat} {Γ Δ : Scope} {hΓ : Γ.FirstOrder} {D d : Name} {qs : List Quality}
      {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ Δ} {t : Term k Γ}
      {bs : Terms k Γ} {i : Nat} (hi : sig.destructorCase D d = some i)
      (h : Term.HasDrop sig μ hΓ t) : Term.HasDrop sig μ hΓ (.obs D qs ls ps as t d bs)
  /-- In an argument of an observation. -/
  | arg {k : Nat} {Γ Δ : Scope} {hΓ : Γ.FirstOrder} {D d : Name} {qs : List Quality}
      {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ Δ} {t : Term k Γ}
      {bs : Terms k Γ} {i : Nat}
      {fs : Σ ps : List Parameter, ResultOwnership Grade ps.length × Grade}
      (hi : sig.destructorCase D d = some i) (hf : sig.argumentParams D d qs ps = some fs)
      (h : Terms.HasDrop sig μ hΓ bs fs.1) : Term.HasDrop sig μ hΓ (.obs D qs ls ps as t d bs)
  /-- In the term `u` of a transport. -/
  | transp {k : Nat} {Γ : Scope} {hΓ : Γ.FirstOrder} {A t₁ t₂ t u : Term k Γ}
      {C : Term k (Γ.extend 1)} {κ : Universe k} (h : Term.HasDrop sig μ hΓ u) :
      Term.HasDrop sig μ hΓ (.transp A t₁ t₂ C κ t u)
  /-- In the term of a recursor of a grade that is not in `S^μ`. -/
  | recursor {k : Nat} {Γ Δ : Scope} {hΓ : Γ.FirstOrder} {r ς χ : Grade} {D : Name}
      {qs : List Quality} {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ Δ}
      {t : Term k Γ} {κ : Universe k} {Cs : Motives k Γ} {us : Branches k Γ}
      (hr : r ∉ μ.erased) (h : Term.HasDrop sig μ hΓ t) :
      Term.HasDrop sig μ hΓ (.recursor r ς χ D qs ls ps as t κ Cs us)
  /-- In a branch of a recursor. -/
  | branch {k : Nat} {Γ Δ : Scope} {hΓ : Γ.FirstOrder} {r ς χ : Grade} {D : Name}
      {qs : List Quality} {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ Δ}
      {t : Term k Γ} {κ : Universe k} {Cs : Motives k Γ} {us : Branches k Γ} {i v a b : Nat}
      {u : Term k (((Γ.extend v).extend a).extend b)} (hu : us.get i = some ⟨v, a, b, u⟩)
      (h : Term.HasDrop sig μ (((hΓ.extend v).extend a).extend b) u) :
      Term.HasDrop sig μ hΓ (.recursor r ς χ D qs ls ps as t κ Cs us)
  /-- In an entry of the state of a corecursor. -/
  | corec {k : Nat} {Γ Δ : Scope} {hΓ : Γ.FirstOrder} {r : Grade} {D : Name} {qs : List Quality}
      {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ Δ} {ss : Terms k Γ}
      {Ss : States k Γ} {gs : DestructorBranches k Γ} {n : Nat} {ps' : List Parameter}
      {S : Telescope k (Γ.extend n) ps'} (hS : (sig.position D).bind Ss.get = some ⟨n, ps', S⟩)
      (h : Terms.HasDrop sig μ hΓ ss (ps'.map fun p => ⟨r * p.usage, p.requirement⟩)) :
      Term.HasDrop sig μ hΓ (.corec r D qs ls ps as ss Ss gs)
  /-- In a branch of a corecursor whose destructor has a grade that is not in `S^μ`. -/
  | cobranch {k : Nat} {Γ Δ : Scope} {hΓ : Γ.FirstOrder} {r : Grade} {D : Name}
      {qs : List Quality} {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ Δ}
      {ss : Terms k Γ} {Ss : States k Γ} {gs : DestructorBranches k Γ} {qs' : List Grade}
      {i v b c : Nat} {g : Term k (((Γ.extend v).extend b).extend c)} {p : Grade}
      (hq : sig.destructorGrades D qs ps = some qs') (hg : gs.get i = some ⟨v, b, c, g⟩)
      (hi : qs'[i]? = some p) (hp : p ∉ μ.erased)
      (h : Term.HasDrop sig μ (((hΓ.extend v).extend b).extend c) g) :
      Term.HasDrop sig μ hΓ (.corec r D qs ls ps as ss Ss gs)

/-- One of the terms, whose parameter among `ps` has a grade that is not in `S^μ`, takes a use
without an occurrence in a part that its erasure keeps. -/
inductive Terms.HasDrop (sig : Signature) (μ : Mode) : {k : Nat} → {Γ : Scope} → Γ.FirstOrder →
    Terms k Γ → List Parameter → Prop where
  /-- In the first term. -/
  | head {k : Nat} {Γ : Scope} {hΓ : Γ.FirstOrder} {t : Term k Γ} {ts : Terms k Γ} {p : Parameter}
      {ps : List Parameter} (hp : p.usage ∉ μ.erased) (h : Term.HasDrop sig μ hΓ t) :
      Terms.HasDrop sig μ hΓ (.cons t ts) (p :: ps)
  /-- In the others. -/
  | tail {k : Nat} {Γ : Scope} {hΓ : Γ.FirstOrder} {t : Term k Γ} {ts : Terms k Γ} {p : Parameter}
      {ps : List Parameter} (h : Terms.HasDrop sig μ hΓ ts ps) :
      Terms.HasDrop sig μ hΓ (.cons t ts) (p :: ps)

end

/-! ## Occurrences

A term that uses a set of variables once holds one of them in its erasure, except below the two
terms that take a use without an occurrence. -/

/-- A variable above the parameters that vary, which occurs in the erasure of the body of a branch,
occurs in the erasure of the branch, which drops these parameters. -/
theorem Target.Occurs.drop {Γ : Scope} {v a b : Nat}
    {M : Target (((Γ.extend v).extend a).extend b).length} {x : Fin Γ.length}
    {y : Fin (((Γ.extend v).extend a).extend b).length} (hy : (y : Nat) = x + (v + a + b))
    (h : M.Occurs y) :
    ((Scope.length_extend_extend (Γ.extend v) a b ▸ M).rename
      ((TargetRen.drop Γ v).lift (a + b))).Occurs (x.addNat (a + b)) := by
  rw [Target.rename_cast]
  refine Target.Occurs.rename ?_ h
  have hv : v + (x : Nat) < (Γ.extend v).length := by
    have := Scope.length_extend Γ v
    omega
  have hd : TargetRen.drop Γ v ⟨v + x, hv⟩ = some x := by
    simp only [TargetRen.drop, Nat.not_lt.2 (Nat.le_add_right v x), ↓reduceDIte,
      Nat.add_sub_cancel_left]
  rw [← TargetRen.lift_addNat hd]
  exact congrArg _ (Fin.ext (by simp only [Fin.val_cast, Fin.val_addNat]; omega))

/-- A variable of the scope occurs in the erasure of the branches of a recursor when it occurs in
the erasure of the body of one, the converse of `Branches.occurs_erase`. -/
theorem Branches.erase_occurs {sig : Signature} {S : Set Grade} [DecidablePred (· ∈ S)] {k : Nat}
    {Γ : Scope} (hΓ : Γ.FirstOrder) {x : Fin Γ.length} (r : Grade) : (us : Branches k Γ) →
      (ws : List (List RecursiveResult)) → (fs : List (List Parameter)) → {i v a b : Nat} →
        {u : Term k (((Γ.extend v).extend a).extend b)} → us.get i = some ⟨v, a, b, u⟩ →
          {y : Fin (((Γ.extend v).extend a).extend b).length} → (y : Nat) = x + (v + a + b) →
            (u.erase sig S (((hΓ.extend v).extend a).extend b)).Occurs y →
              (us.erase sig S hΓ r ws fs).Occurs x
  | .nil, _, _, _, _, _, _, _, hu, _, _, _ => nomatch hu
  | .cons _ _ _ _ _ _, _, _, 0, _, _, _, _, hu, _, hy, h => by
    cases hu
    exact .head (Target.Occurs.drop hy h)
  | .cons _ _ _ _ _ us, ws, fs, _ + 1, _, _, _, _, hu, _, hy, h =>
    .tail (Branches.erase_occurs hΓ r us ws.tail fs.tail hu hy h)

/-- A variable of the scope occurs in the erasure of the branches of a corecursor when it occurs in
the erasure of the body of one whose grade is not erased, the converse of
`DestructorBranches.occurs_erase`. -/
theorem DestructorBranches.erase_occurs {sig : Signature} {S : Set Grade}
    [DecidablePred (· ∈ S)] {k : Nat} {Γ : Scope} (hΓ : Γ.FirstOrder) {x : Fin Γ.length} :
    (vs : DestructorBranches k Γ) → (ps : List Grade) → (ks : List Resumption) →
      (pss : List (List Parameter ×
        Σ ps : List Parameter, ResultOwnership Grade ps.length × Grade)) →
      {i v b c : Nat} → {g : Term k (((Γ.extend v).extend b).extend c)} → {p : Grade} →
        vs.get i = some ⟨v, b, c, g⟩ → ps[i]? = some p → p ∉ S →
          {y : Fin (((Γ.extend v).extend b).extend c).length} → (y : Nat) = x + (v + b + c) →
            (g.erase sig S (((hΓ.extend v).extend b).extend c)).Occurs y →
              (vs.erase sig S hΓ ps ks pss).Occurs x
  | .nil, _, _, _, _, _, _, _, _, _, hg, _, _, _, _, _ => nomatch hg
  | .cons .., [], _, _, _, _, _, _, _, _, _, hp, _, _, _, _ => by simp at hp
  | .cons _ _ _ _ _, _ :: _, _, _, 0, _, _, _, _, _, hg, hp, hpS, _, hy, h => by
    cases hg
    cases hp
    simp only [DestructorBranches.erase, hpS, ↓reduceIte]
    exact .head (Target.Occurs.drop hy h)
  | .cons _ _ _ _ vs, _ :: ps, ks, pss, _ + 1, _, _, _, _, _, hg, hp, hpS, _, hy, h =>
    .tail (DestructorBranches.erase_occurs hΓ vs ps ks.tail pss.tail hg hp hpS hy h)

/-- When every position below `n` satisfies `P` or gives `Q`, all satisfy `P`, or `Q` holds. -/
theorem forall_or_of_forall_lt {P : Nat → Prop} {Q : Prop} : (n : Nat) →
    (∀ i, i < n → P i ∨ Q) → (∀ i, i < n → P i) ∨ Q
  | 0, _ => .inl fun _ h => nomatch h
  | n + 1, h => by
    rcases forall_or_of_forall_lt n fun i hi => h i (Nat.lt_succ_of_lt hi) with h₁ | hQ
    · rcases h n (Nat.lt_succ_self n) with hn | hQ
      · refine .inl fun i hi => ?_
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact h₁ i hi
        · exact hn
      · exact .inr hQ
    · exact .inr hQ

mutual

/-- A term that uses `X` once holds a variable of `X` in its erasure by `S^μ`, or a part that this
erasure keeps is one of the two terms that take a use without an occurrence.
Each branch of a recursor that uses `X` once by its branches holds a variable of `X`, which then
occurs in the recursor, or such a part, or a recursive result: when none gives one of the first two,
all of them hold a recursive result, and the recursor is itself one of the two terms. -/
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
    refine (forall_or_of_forall_lt (P := fun i => ∀ v a b u, us.get i = some ⟨v, a, b, u⟩ →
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

/-! ## Vectors with a Single Use

A vector of grades allows one use of a set of variables when it allows one use of a variable of the
set and none of the others, or none of them.
The operations by which the rules of usage add and scale the vectors carry these properties to their
parts. -/

/-- The vector `γ` allows one use of one variable of `X` on the axis of `μ`, and none of the
others. -/
def _root_.Sic.Grading.GradeVector.AllowsOne {n : Nat} (μ : Mode) (γ : GradeVector n)
    (X : Set (Fin n)) : Prop :=
  ∃ x, x ∈ X ∧ μ.count (γ x) = .one ∧ ∀ y, y ∈ X → y ≠ x → γ y ∈ μ.erased

/-- The vector `γ` allows no use of the variables of `X` on the axis of `μ`. -/
def _root_.Sic.Grading.GradeVector.AllowsNone {n : Nat} (μ : Mode) (γ : GradeVector n)
    (X : Set (Fin n)) : Prop :=
  ∀ y, y ∈ X → γ y ∈ μ.erased

theorem _root_.Sic.Grading.GradeVector.AllowsOne.le {n : Nat} {μ : Mode} {γ δ : GradeVector n}
    {X : Set (Fin n)} (hle : δ ≤ᶜ γ) : δ.AllowsOne μ X → γ.AllowsOne μ X
  | ⟨x, hx, h, hX⟩ => ⟨x, hx, Mode.count_eq_one_of_le μ _ _ (hle x) h, fun y hy hne =>
    μ.erasesUncounted.le _ _ (hle y) (hX y hy hne)⟩

theorem _root_.Sic.Grading.GradeVector.AllowsNone.le {n : Nat} {μ : Mode} {γ δ : GradeVector n}
    {X : Set (Fin n)} (hle : δ ≤ᶜ γ) (h : δ.AllowsNone μ X) : γ.AllowsNone μ X :=
  fun y hy => μ.erasesUncounted.le _ _ (hle y) (h y hy)

/-- A sum that allows one use of `X` has one part that allows it, the other one allowing none. -/
theorem _root_.Sic.Grading.GradeVector.AllowsOne.of_add {n : Nat} {μ : Mode} {γ δ : GradeVector n}
    {X : Set (Fin n)} (h : GradeVector.AllowsOne μ (γ +ᶜ δ) X) :
    (γ.AllowsOne μ X ∧ δ.AllowsNone μ X) ∨ (γ.AllowsNone μ X ∧ δ.AllowsOne μ X) := by
  obtain ⟨x, hx, h, hX⟩ := h
  have h₁ : ∀ y, y ∈ X → y ≠ x → γ y ∈ μ.erased := fun y hy hne =>
    μ.erasesUncounted.add _ _ (hX y hy hne)
  have h₂ : ∀ y, y ∈ X → y ≠ x → δ y ∈ μ.erased := fun y hy hne =>
    μ.erasesUncounted.add _ (γ y) (Grade.modality.semiring.add_comm (γ y) _ ▸ hX y hy hne)
  have all : ∀ {ζ : GradeVector n}, ζ x ∈ μ.erased → (∀ y, y ∈ X → y ≠ x → ζ y ∈ μ.erased) →
      ζ.AllowsNone μ X := fun h₀ h y hy =>
    if e : y = x then e ▸ h₀ else h y hy e
  rcases Mode.count_add_eq_one μ (γ x) (δ x) h with ⟨h, h₀⟩ | ⟨h₀, h⟩
  · exact .inl ⟨⟨x, hx, h, h₁⟩, all h₀ h₂⟩
  · exact .inr ⟨all h₀ h₁, ⟨x, hx, h, h₂⟩⟩

theorem _root_.Sic.Grading.GradeVector.AllowsOne.of_smul {n : Nat} {μ : Mode} {r : Grade}
    {γ : GradeVector n} {X : Set (Fin n)} (h : GradeVector.AllowsOne μ (r ·ᶜ γ) X) :
    r ∉ μ.erased ∧ γ.AllowsOne μ X := by
  obtain ⟨x, hx, h, hX⟩ := h
  obtain ⟨hr, h⟩ := Mode.count_mul_eq_one μ r (γ x) h
  have hr := Mode.not_mem_erased_of_count μ r hr
  exact ⟨hr, x, hx, h, fun y hy hne => μ.erasesUncounted.mul _ _ hr (hX y hy hne)⟩

theorem _root_.Sic.Grading.GradeVector.AllowsNone.of_smul {n : Nat} {μ : Mode} {r : Grade}
    {γ : GradeVector n} {X : Set (Fin n)} (hr : r ∉ μ.erased)
    (h : GradeVector.AllowsNone μ (r ·ᶜ γ) X) : γ.AllowsNone μ X :=
  fun y hy => μ.erasesUncounted.mul _ _ hr (h y hy)

/-! ## Grades of a Branch

The vector of grades of a branch gives the variables of the scope, those of the fields and those of
the recursive results the grades that the rule of the recursor gives them, and one use of the bound
of a recursor is one use of the variable by the branch or one use of one recursive result. -/

theorem _root_.Sic.Grading.GradeVector.extendParams₃_outer {Γ : Scope} (γ : GradeVector Γ.length)
    (r₀ r₁ r₂ : Grade) (ps₀ ps₁ ps₂ : List Parameter) {x : Fin Γ.length}
    {y : Fin (((Γ.extend ps₀.length).extend ps₁.length).extend ps₂.length).length}
    (hy : (y : Nat) = x + (ps₀.length + ps₁.length + ps₂.length)) :
    ((γ.extendParams r₀ ps₀).extendParams r₁ ps₁).extendParams r₂ ps₂ y = γ x := by
  rw [← GradeVector.extendParams_extendParams_extendParams_addNat γ r₀ r₁ r₂ ps₀ ps₁ ps₂ x]
  exact congrArg _ (Fin.ext hy)

theorem _root_.Sic.Grading.GradeVector.extendResults_outer {Γ : Scope} (γ : GradeVector Γ.length)
    (r : Grade) (vs : List Parameter) (g e : Nat → Grade) (ns : List (Nest Name))
    (ps : List Parameter) {x : Fin Γ.length}
    {y : Fin (((Γ.extend vs.length).extend ps.length).extend
      (Telescope.nestResultParams ns ps).length).length}
    (hy : (y : Nat) =
      x + (vs.length + ps.length + (Telescope.nestResultParams ns ps).length)) :
    ((γ.extendParams r vs).extendGrades g ps).extendResults e ns ps y = γ x := by
  rw [← GradeVector.extendParams_extendGrades_extendResults_addNat γ r vs g e ns ps x]
  exact congrArg _ (Fin.ext hy)

/-- The variable of the field at the position `l`, the first one at `0`, has the grade `g l`. -/
theorem _root_.Sic.Grading.GradeVector.extendResults_field {Γ : Scope} (γ : GradeVector Γ.length)
    (g e : Nat → Grade) (ns : List (Nest Name)) (ps : List Parameter) {l : Nat} (hl : l < ps.length)
    {y : Fin ((Γ.extend ps.length).extend (Telescope.nestResultParams ns ps).length).length}
    (hy : (y : Nat) + (l + 1) = ps.length + (Telescope.nestResultParams ns ps).length) :
    (γ.extendGrades g ps).extendResults e ns ps y = g l := by
  have hlen := Scope.length_extend Γ ps.length
  have he : y = ((⟨ps.length - 1 - l, by omega⟩ : Fin (Γ.extend ps.length).length).addNat
      (Telescope.nestResultParams ns ps).length).cast (Scope.length_extend _ _).symm :=
    Fin.ext (by simp only [Fin.val_cast, Fin.val_addNat]; omega)
  rw [he, GradeVector.extendResults_addNat, GradeVector.extendGrades_lt _ _ _ _ (by
    dsimp only
    omega)]
  congr 1
  dsimp only
  omega

/-- The variable of the recursive result at the position `j`, the first one at `0`, has the grade of
`es` at this position. -/
theorem _root_.Sic.Grading.GradeVector.extendResults_result {Γ : Scope} (γ : GradeVector Γ.length)
    (ns : List (Nest Name)) (ps : List Parameter) (es : List Grade) {j : Nat}
    {y : Fin (Γ.extend (Telescope.nestResultParams ns ps).length).length}
    (hy : (y : Nat) + (j + 1) = (Telescope.nestResultParams ns ps).length) :
    γ.extendResults (Telescope.resultGrades ns es) ns ps y = es.getD j Grade.zero := by
  rw [GradeVector.extendResults_resultGrades, GradeVector.extendGrades_lt _ _ _ _ (by omega)]
  congr 1
  omega

/-- The sum of the grades of the recursive results, read at the positions of their fields, is that
of their list. -/
theorem Telescope.resultSum_resultGrades : (ns : List (Nest Name)) → (ps : List Parameter) →
    (es : List Grade) → ns.length = ps.length →
      es.length = (Telescope.nestResultParams ns ps).length →
        Telescope.resultSum (Telescope.resultGrades ns es) ns = es.foldr (· + ·) Grade.zero
  | [], [], [], _, _ => rfl
  | .plain :: ns, _ :: ps, es, h, he =>
    Telescope.resultSum_resultGrades ns ps es (Nat.succ.inj h) he
  | .direct _ :: ns, _ :: ps, e :: es, h, he | .inst _ :: ns, _ :: ps, e :: es, h, he =>
    congrArg (e + ·)
      (Telescope.resultSum_resultGrades ns ps es (Nat.succ.inj h) (Nat.succ.inj he))

/-- A field has one recursive result at most. -/
theorem Telescope.nestPositions_inj : (ns : List (Nest Name)) → {o j j' l : Nat} →
    (Telescope.nestPositions ns o)[j]? = some l → (Telescope.nestPositions ns o)[j']? = some l →
      j = j'
  | [], _, _, _, _, h, _ => nomatch h
  | .plain :: ns, _, _, _, _, h, h' => Telescope.nestPositions_inj ns h h'
  | .direct _ :: ns, _, j, j', _, h, h' | .inst _ :: ns, _, j, j', _, h, h' => by
    rw [Telescope.nestPositions_cons rfl] at h h'
    cases j with
    | zero =>
      cases j' with
      | zero => rfl
      | succ _ =>
        cases h
        exact absurd (Telescope.le_of_mem_nestPositions (List.mem_of_getElem? h')) (by omega)
    | succ _ =>
      cases j' with
      | zero =>
        cases h'
        exact absurd (Telescope.le_of_mem_nestPositions (List.mem_of_getElem? h)) (by omega)
      | succ _ => exact congrArg (· + 1) (Telescope.nestPositions_inj ns h h')

/-- The field at a position without recursive result has no grade for one. -/
theorem Telescope.resultGrades_of_not_mem : (ns : List (Nest Name)) → (es : List Grade) →
    (o l : Nat) → o + l ∉ Telescope.nestPositions ns o →
      Telescope.resultGrades ns es l = Grade.zero
  | [], _, _, _, _ | .plain :: _, _, _, 0, _ => rfl
  | .plain :: ns, es, o, l + 1, h => by
    rw [Telescope.nestPositions_plain, show o + (l + 1) = o + 1 + l by omega] at h
    exact Telescope.resultGrades_of_not_mem ns es (o + 1) l h
  | .direct _ :: ns, es, o, l, h | .inst _ :: ns, es, o, l, h => by
    rw [Telescope.nestPositions_cons rfl] at h
    cases l with
    | zero => exact absurd List.mem_cons_self h
    | succ l =>
      rw [show o + (l + 1) = o + 1 + l by omega] at h
      cases es with
      | nil => exact Telescope.resultGrades_nil _ _
      | cons e es =>
        exact Telescope.resultGrades_of_not_mem ns es (o + 1) l fun hm =>
          h (List.mem_cons_of_mem _ hm)

/-- A branch of a recursor whose bound `δ` allows one use of `X` allows one use of `X` or of its
recursive results.
The bound is below the uses `δ₁` of the branch plus itself times the grades of the recursive
results, so that its one use is one of the branch, which then uses no result that counts, or one of
a single result, which the branch then uses once, leaving the variable. -/
theorem _root_.Sic.Grading.GradeVector.AllowsOne.branch {Γ : Scope} {μ : Mode}
    {δ δ₁ : GradeVector Γ.length} {X : Set (Fin Γ.length)} (r : Grade) (vs : List Parameter)
    (g : Nat → Grade) {ns : List (Nest Name)} {ps : List Parameter} {es πs : List Grade}
    (hns : ns.length = ps.length) (hes : es.length = (Telescope.nestResultParams ns ps).length)
    (hπs : πs.length = (Telescope.nestResultParams ns ps).length)
    (hδ : δ ≤ᶜ δ₁ +ᶜ Telescope.resultSum (Telescope.resultGrades ns
      (List.zipWith (· * ·) es πs)) ns ·ᶜ δ) (h : δ.AllowsOne μ X) :
    (((δ₁.extendParams r vs).extendGrades g ps).extendResults (Telescope.resultGrades ns es) ns
      ps).AllowsOne μ (Scope.outer X vs.length ps.length (Telescope.nestResultParams ns ps).length ∪
        Scope.results Γ μ πs vs.length ps.length (Telescope.nestResultParams ns ps).length) := by
  obtain ⟨x, hx, hx₁, hX⟩ := h
  have hlen := Scope.length_extend_extend_extend Γ vs.length ps.length
    (Telescope.nestResultParams ns ps).length
  rw [Telescope.resultSum_resultGrades ns ps _ hns
    (by rw [List.length_zipWith, hes, hπs, Nat.min_self])] at hδ
  have hzip : ∀ {j : Nat} {π : Grade}, πs[j]? = some π →
      ∃ e, es[j]? = some e ∧ (List.zipWith (· * ·) es πs)[j]? = some (e * π) := fun {j π} hπ => by
    have hj : j < es.length := by
      have := (List.getElem?_eq_some_iff.1 hπ).1
      omega
    exact ⟨es[j], List.getElem?_eq_getElem hj, by
      rw [List.getElem?_zipWith, List.getElem?_eq_getElem hj, hπ]⟩
  have hresult : ∀ {j : Nat} {e : Grade}, es[j]? = some e →
      es.getD j Grade.zero = e := fun he => by
    rw [List.getD_eq_getElem?_getD, he]
    rfl
  have h₀ : ∀ y, y ∈ X → y ≠ x → δ₁ y ∈ μ.erased := fun y hy hne =>
    μ.erasesUncounted.add _ _ (μ.erasesUncounted.le _ _ (hδ y) (hX y hy hne))
  rcases Mode.count_add_eq_one μ _ _ (Mode.count_eq_one_of_le μ _ _ (hδ x) hx₁) with
    ⟨h₁, hS⟩ | ⟨h₁, hS⟩
  · have hS := Mode.mem_erased_of_mul (Mode.not_mem_erased_of_count μ _ hx₁) hS
    refine ⟨⟨x + (vs.length + ps.length + (Telescope.nestResultParams ns ps).length),
      by have := x.isLt; omega⟩, .inl ⟨x, hx, rfl⟩, ?_, ?_⟩
    · rw [GradeVector.extendResults_outer δ₁ r vs g _ ns ps rfl]
      exact h₁
    · rintro y (⟨x', hx', hy⟩ | ⟨j, π, hπ, hπμ, hy⟩) hne
      · rw [GradeVector.extendResults_outer δ₁ r vs g _ ns ps hy]
        exact h₀ x' hx' fun e => hne (Fin.ext (by rw [hy, e]))
      · obtain ⟨e, he, hz⟩ := hzip hπ
        rw [GradeVector.extendResults_result _ ns ps es hy, hresult he]
        exact Mode.mem_erased_of_mul hπμ (Mode.mem_erased_of_foldr hS hz)
  · obtain ⟨j, e', he', h₂, hothers⟩ :=
      Mode.exists_count_of_foldr (Mode.count_mul_eq_one μ _ _ hS).1
    obtain ⟨hj, -⟩ := List.getElem?_eq_some_iff.1 he'
    rw [List.length_zipWith] at hj
    obtain ⟨e, he, hz⟩ := hzip (List.getElem?_eq_getElem (show j < πs.length by omega))
    obtain rfl := Option.some.inj (he'.symm.trans hz)
    obtain ⟨h₂, hπ⟩ := Mode.count_mul_eq_one μ _ _ h₂
    refine ⟨⟨(Telescope.nestResultParams ns ps).length - (j + 1), by omega⟩,
      .inr ⟨j, _, List.getElem?_eq_getElem (by omega), Mode.not_mem_erased_of_count μ _ hπ,
        by dsimp only; omega⟩, ?_, ?_⟩
    · rw [GradeVector.extendResults_result _ ns ps es (j := j) (by dsimp only; omega), hresult he]
      exact h₂
    · rintro y (⟨x', hx', hy⟩ | ⟨j', π, hπ', hπμ, hy⟩) hne
      · rw [GradeVector.extendResults_outer δ₁ r vs g _ ns ps hy]
        exact if e : x' = x then e ▸ h₁ else h₀ x' hx' e
      · obtain ⟨e₁, he₁, hz₁⟩ := hzip hπ'
        rw [GradeVector.extendResults_result _ ns ps es hy, hresult he₁]
        exact Mode.mem_erased_of_mul hπμ (hothers j' _ (fun ej => hne (Fin.ext (by
          dsimp only
          omega))) hz₁)

/-! ## Single Use of the Permissions

A term uses once each set of variables of which its grades allow one use, on each axis that its mode
counts. -/

/-- The modes that count the uses that `μ` counts count no grade of `S^μ`. -/
theorem _root_.Sic.Grading.Mode.countNone (μ : Mode) :
    ModesCountNone { m | m ·ᵐ μ = μ } μ.erased where
  grade := (by decide : ∀ μ m : Mode, m ·ᵐ μ = μ → m.grade ∉ μ.erased) μ
  mode := (by decide : ∀ μ m : Mode, m ·ᵐ μ = μ → ∀ p : Grade, p ∉ μ.erased → (m ⊙ p) ·ᵐ μ = μ) μ

/-- A term checked in a mode that counts the uses that `μ` counts, whose grades allow no use of `X`,
has no variable of `X` in its erasure. -/
theorem Usage.absent_set {sig : Signature} (hd : sig.Distinct) {k : Nat} {Γ : Scope}
    {γ : GradeVector Γ.length} {m μ : Mode} {t : Term k Γ} {X : Set (Fin Γ.length)}
    (hm : m ·ᵐ μ = μ) (hΓ : Γ.FirstOrder) (h : Usage sig γ m t) (hX : γ.AllowsNone μ X) :
    Term.Absent sig μ hΓ X t :=
  fun x hx => Usage.absent_in hd μ.erasesUncounted μ.countNone hm hΓ h (hX x hx)

theorem UsageArgs.absent_set {sig : Signature} (hd : sig.Distinct) {k : Nat} {Γ : Scope}
    {γ : GradeVector Γ.length} {m μ : Mode} {r : Grade} {ps : List Parameter} {ts : Args k Γ ps}
    {X : Set (Fin Γ.length)} (hm : m ·ᵐ μ = μ) (hΓ : Γ.FirstOrder)
    (h : UsageArgs sig γ (m ⊙ r) ts) (hX : GradeVector.AllowsNone μ (r ·ᶜ γ) X) :
    Terms.Absent sig μ hΓ X ts.terms (ps.map fun p => ⟨r * p.usage, p.requirement⟩) :=
  fun x hx => UsageArgs.absent_mul_in hd μ.erasesUncounted μ.countNone hm hΓ rfl h (hX x hx)

theorem Parameter.map_one_mul (ps : List Parameter) :
    (ps.map fun p => (⟨Grade.one * p.usage, p.requirement⟩ : Parameter)) = ps := by
  have h : (fun p : Parameter => (⟨Grade.one * p.usage, p.requirement⟩ : Parameter)) = id :=
    funext fun p => by rw [Grade.modality.semiring.one_mul]; rfl
  rw [h, List.map_id]

theorem _root_.Sic.Grading.GradeVector.one_smul {n : Nat} (γ : GradeVector n) :
    Grade.one ·ᶜ γ = γ :=
  funext fun x => Grade.modality.semiring.one_mul (γ x)

mutual

/-- The single use of a set of variables, of which the grades of the term allow one use: the
induction reads the sets, since a branch of a recursor uses the variable or a recursive result. -/
theorem Usage.once_in {sig : Signature} (hd : sig.Distinct) {k : Nat} {Γ : Scope}
    {γ : GradeVector Γ.length} {m μ : Mode} {t : Term k Γ} {X : Set (Fin Γ.length)}
    (hm : m ·ᵐ μ = μ) (hΓ : Γ.FirstOrder) :
    Usage sig γ m t → γ.AllowsOne μ X → Term.Once sig μ hΓ X t
  | .var (e := .secondOrder ..) (x := y) _, _ => nomatch hΓ _ y.mem
  | .var (e := .var) (x := y) .nil, ⟨x, hx, h, _⟩ => by
    by_cases e : x = y.toFin
    · exact .var (e ▸ hx)
    · simp only [GradeVector.add, GradeVector.update, e, ↓reduceIte] at h
      exact absurd h (Mode.count_zero_ne_one μ)
  | .const .., ⟨_, _, h, _⟩ | .sort, ⟨_, _, h, _⟩ | .inst .., ⟨_, _, h, _⟩
  | .equality .., ⟨_, _, h, _⟩ | .reflProof .., ⟨_, _, h, _⟩ | .propExt .., ⟨_, _, h, _⟩
  | .proj .., ⟨_, _, h, _⟩ | .coind .., ⟨_, _, h, _⟩ => absurd h (Mode.count_zero_ne_one μ)
  | .ctor h hc hqp hts, hX => by
    obtain ⟨i, hi⟩ := hd.constructorCase_of_mem h hc
    have hts := UsageArgs.once_mul_in hd hm hΓ (Mode.odot_one m) (r := .one) hts hX
    rw [Parameter.map_one_mul] at hts
    exact .ctor hi (hd.fieldParams h hc hqp) hts
  | .recursor (γ := γ₁) (δ := δ) (δs := δs) (r := r) (πs := πs) (decl := decl) h hI _ ht hul hus
      hR hu _ hχ _ _ _, hX => by
    have hcase : ∀ {i v a b u}, Branches.get _ i = some ⟨v, a, b, u⟩ → ∃ c : decl.DataCase,
        c.i = i := fun {i _ _ _ _} hget => by
      obtain ⟨⟨j, T', con⟩, hc⟩ : ∃ c, decl.cases[i]? = some c :=
        ⟨_, List.getElem?_eq_getElem (hul ▸ Branches.lt_length_of_get hget)⟩
      exact ⟨⟨i, j, T', con, hc⟩, rfl⟩
    rcases hX.of_add with ⟨hγ, hδ⟩ | ⟨hγ, hδ⟩
    · obtain ⟨hr, hγ⟩ := hγ.of_smul
      refine .recursor hr (Usage.once_in hd (μ.countNone.mode m hm r hr) hΓ ht hγ)
        fun i v a b u hget => ?_
      obtain ⟨c, rfl⟩ := hcase hget
      obtain ⟨u', hu'⟩ := hus c
      cases Option.some.inj (hget.symm.trans hu')
      refine Usage.absent_set hd hm _ (hu c u' hu') ?_
      rintro y ⟨x, hx, hy⟩
      rw [GradeVector.extendResults_outer _ _ _ _ _ _ _ hy]
      exact μ.erasesUncounted.add _ _ (hδ.le (hχ c) x hx)
    · refine .branches h hI hul hR
        (fun hr => Usage.absent_set hd (μ.countNone.mode m hm r hr) hΓ ht (hγ.of_smul hr))
        fun i v a b u hget => ?_
      obtain ⟨c, rfl⟩ := hcase hget
      obtain ⟨u', hu'⟩ := hus c
      cases Option.some.inj (hget.symm.trans hu')
      obtain ⟨_, hR⟩ := hR c
      exact Usage.once_in hd hm _ (hu c u' hu') (hδ.branch _ _ _
        (Telescope.length_nest decl.names (c.con.fields hI.inst))
        (by rw [List.length_map, Branches.length_grades hget])
        (Terms.ResultTypes.length_factors hR) (hχ c))
  | .obs (γ := γ₁) (δ := δ) (ps' := ps') h hqp hpos ht hbs _, hX => by
    obtain ⟨i, hi⟩ := hd.destructorCase_of_pos h hpos
    have hbs' : UsageArgs sig δ (m ⊙ .one) _ := (Mode.odot_one m).symm ▸ hbs
    rcases hX.of_add with ⟨hγ, hδ⟩ | ⟨hγ, hδ⟩
    · have hbs := UsageArgs.absent_set hd hm hΓ hbs' (δ.one_smul.symm ▸ hδ)
      rw [Parameter.map_one_mul] at hbs
      exact .obs hi (hd.argumentParams h hqp hpos) (Usage.once_in hd hm hΓ ht hγ) hbs
    · have hbs := UsageArgs.once_mul_in hd hm hΓ (Mode.odot_one m) (r := .one) hbs hδ
      rw [Parameter.map_one_mul] at hbs
      exact .arg hi (hd.argumentParams h hqp hpos) (Usage.absent_set hd hm hΓ ht hγ) hbs
  | .corec (decl := decl) (D := D) (r := r) (Ss := Ss) (ps' := ps') (S := S) h hqp hh
      hS₀ _ hss hgl _ hSs hgs hgu hδ₁ _ _, hX => by
    obtain ⟨qs', hq, -⟩ := hd.destructorGrades h hqp
    have hS : (sig.position D).bind Ss.get = some ⟨_, ps', S⟩ := by
      rw [hd.position h hh, Option.bind_some, hS₀]
    rcases hX.of_add with ⟨hγ, hδ⟩ | ⟨hγ, hδ⟩
    · obtain ⟨hr, hγ⟩ := hγ.of_smul
      refine .corec hS hq
        (UsageArgs.once_mul_in hd (μ.countNone.mode m hm r hr) hΓ rfl hss hγ)
        fun i v b c g p hget hp hpμ => ?_
      obtain ⟨c, ps'', S', g', rfl, hSj, hg, hpg, -⟩ :=
        hd.corecCase h hqp hSs hgl hgs (DestructorBranches.lt_length_of_get hget)
      rw [hq, Option.getD_some, hp] at hpg
      cases hpg
      cases Option.some.inj (hget.symm.trans hg)
      refine Usage.absent_set hd (μ.countNone.mode m hm c.p hpμ) _ (hgu c ps'' S' g' hSj hg) ?_
      rintro y ⟨x, hx, hy⟩
      rw [GradeVector.extendParams₃_outer _ _ _ _ _ _ _ hy]
      exact (hδ.le (hδ₁ c)).of_smul hpμ x hx
    · refine .cobranches hS hq (UsageArgs.absent_set hd hm hΓ hss hγ)
        (fun i v b c g hget => ?_) fun i v b c g hget => ?_
      · obtain ⟨c, ps'', S', g', rfl, -, -, hpg, -⟩ :=
          hd.corecCase h hqp hSs hgl hgs (DestructorBranches.lt_length_of_get hget)
        rw [hq, Option.getD_some] at hpg
        exact ⟨c.p, hpg, (hδ.le (hδ₁ c)).of_smul.1⟩
      · obtain ⟨c, ps'', S', g', rfl, hSj, hg, -⟩ :=
          hd.corecCase h hqp hSs hgl hgs (DestructorBranches.lt_length_of_get hget)
        cases Option.some.inj (hget.symm.trans hg)
        obtain ⟨hp, ⟨x, hx, hx₁, hX⟩⟩ := (hδ.le (hδ₁ c)).of_smul
        have hlen := Scope.length_extend_extend_extend Γ decl.varyingParams.length ps''.length
          c.ps₁.length
        refine Usage.once_in hd (μ.countNone.mode m hm c.p hp) _ (hgu c ps'' S' g' hSj hg)
          ⟨⟨x + (decl.varyingParams.length + ps''.length + c.ps₁.length),
            by have := x.isLt; omega⟩, ⟨x, hx, rfl⟩, ?_, ?_⟩
        · rw [GradeVector.extendParams₃_outer _ _ _ _ _ _ _ rfl]
          exact hx₁
        · rintro y ⟨x', hx', hy⟩ hne
          rw [GradeVector.extendParams₃_outer _ _ _ _ _ _ _ hy]
          exact hX x' hx' fun e => hne (Fin.ext (by rw [hy, e]))
  | .transp _ _ _ _ _ hu, hX => .transp (Usage.once_in hd hm hΓ hu hX)
  | .sub h hle, hX => Usage.once_in hd hm hΓ h (hX.le hle)

theorem UsageArgs.once_mul_in {sig : Signature} (hd : sig.Distinct) {k : Nat} {Γ : Scope}
    {m m' μ : Mode} {r : Grade} (hm : m' ·ᵐ μ = μ) (hΓ : Γ.FirstOrder) (hr : m ⊙ r = m')
    {ps : List Parameter} {γ : GradeVector Γ.length} {ts : Args k Γ ps} {X : Set (Fin Γ.length)} :
    UsageArgs sig γ m' ts → γ.AllowsOne μ X →
      Terms.Once sig μ hΓ X ts.terms (ps.map fun p => ⟨r * p.usage, p.requirement⟩)
  | .nil, ⟨_, _, h, _⟩ => absurd h (Mode.count_zero_ne_one μ)
  | .cons (p := p) ht hts, hX => by
    have ⟨hmμ, hrμ⟩ := factors μ m r (hr ▸ hm)
    rcases hX.of_add with ⟨hγ, hδ⟩ | ⟨hγ, hδ⟩
    · obtain ⟨hp, hγ⟩ := hγ.of_smul
      exact .head (fun h => hp (μ.erasesUncounted.mul _ _ hrμ h))
        (Usage.once_in hd (μ.countNone.mode m' hm _ hp) hΓ ht hγ)
        (UsageArgs.absent_set hd hmμ hΓ (hr ▸ hts) fun y hy =>
          μ.erasesUncounted.factor _ _ (.inr (hδ y hy)))
    · refine .tail (fun hrp => ?_) (UsageArgs.once_mul_in hd hm hΓ hr hts hδ)
      have hp : p.usage ∉ μ.erased := fun h => hrp (μ.erasesUncounted.factor _ _ (.inr h))
      exact Usage.absent_set hd (μ.countNone.mode m' hm _ hp) hΓ ht (hγ.of_smul hp)
where
  factors : ∀ μ m : Mode, ∀ r : Grade, (m ⊙ r) ·ᵐ μ = μ → m ·ᵐ μ = μ ∧ r ∉ μ.erased := by decide

end

/-- A term checked in a mode that counts the uses that `μ` counts uses once, on the axis
of `μ`, each variable whose grade allows one use there.
The hypothesis `hx` holds of no variable in the mode `00ᵐ`, which counts no use, so that `μ` is
`01ᵐ`, in the modes `01ᵐ` and `11ᵐ`, or `11ᵐ`, in the mode `11ᵐ`. -/
theorem Usage.once {sig : Signature} (hd : sig.Distinct) {k : Nat} {Γ : Scope}
    {γ : GradeVector Γ.length} {m μ : Mode} {t : Term k Γ} (hm : m ·ᵐ μ = μ) (hΓ : Γ.FirstOrder)
    {x : Fin Γ.length} (h : Usage sig γ m t) (hx : μ.count (γ x) = .one) :
    Term.Once sig μ hΓ { y | y = x } t :=
  Usage.once_in hd hm hΓ h ⟨x, rfl, hx, fun _ hy hne => absurd hy hne⟩

/-- A branch of a recursor uses once each field of which the recursor allows one
use, the field at the position `l` of the constructor, whose grade in the branch is `r` times that
of its parameter `p`.
The use is one of the variable of the field, or one of its recursive result, when it has one whose
factor counts a use: the recursion on the field uses it. -/
theorem Usage.once_field {sig : Signature} (hd : sig.Distinct) {k : Nat} {Γ : Scope}
    {γ : GradeVector Γ.length} {m μ : Mode} (hm : m ·ᵐ μ = μ) (hΓ : Γ.FirstOrder)
    {decl : TypeDeclaration} {D : Name} {T : DataType decl.sorts decl.grades decl.levels decl.scope}
    {qs : List Quality} {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ decl.scope}
    {r ς χ : Grade} {κ : Universe k} {t : Term k Γ} {Cs : Motives k Γ} {us : Branches k Γ}
    (h : Usage sig γ m (.recursor r ς χ D qs ls ps as t κ Cs us))
    (hT : sig.HasDataType D decl T) (hI : decl.AsMany qs ls ps) (c : decl.DataCase)
    {R : Telescope k ((Γ.extend decl.varyingParams.length).extend (c.con.params hI.inst).length)
      (c.con.nestResultParams hI.inst decl.names)} {πs : List Grade}
    (hR : Constructor.ResultTypes sig ⟨κ.quality, r, ς⟩ c.con hI.inst decl.names hI.levelSubst
      (as.boundVarying decl.varying) (decl.motivesLifting hI as κ.level χ Cs) R πs)
    {l : Nat} {p : Parameter} (hp : (c.con.params hI.inst)[l]? = some p)
    (hl : μ.count (r * p.usage) = .one) {v a b : Nat}
    {u : Term k (((Γ.extend v).extend a).extend b)} (hu : us.get c.i = some ⟨v, a, b, u⟩) :
    Term.Once sig μ (((hΓ.extend v).extend a).extend b)
      ({ y | (y : Nat) + (l + 1) = a + b } ∪
        { y | ∃ j π, (Telescope.nestPositions ((c.con.fields hI.inst).nest decl.names) 0)[j]? =
          some l ∧ πs[j]? = some π ∧ π ∉ μ.erased ∧ (y : Nat) + (j + 1) = b }) u := by
  obtain ⟨hI', _, _, δs, gs, πs', -, -, -, hR', hub, hg, -, -, -, hus⟩ :=
    Usage.inv_recursor hd hT h rfl
  obtain ⟨u', hu'⟩ := hus c
  cases Option.some.inj (hu.symm.trans hu')
  obtain ⟨R', hR'⟩ := hR' c
  obtain ⟨-, hπ⟩ := Terms.ResultTypes.unique hd hR hR'
  subst hπ
  have hlt : l < (c.con.params hI.inst).length := (List.getElem?_eq_some_iff.1 hp).1
  have hns : ((c.con.fields hI.inst).nest decl.names).length = (c.con.params hI.inst).length :=
    Telescope.length_nest _ _
  have hπs : (πs' c.i).length = (c.con.nestResultParams hI.inst decl.names).length :=
    Terms.ResultTypes.length_factors hR
  have hes : ((us.grades c.i).map (m.grade * ·)).length =
      (c.con.nestResultParams hI.inst decl.names).length := by
    rw [List.length_map, Branches.length_grades hu']
  have hpos : (Telescope.nestPositions ((c.con.fields hI.inst).nest decl.names) 0).length =
      (c.con.nestResultParams hI.inst decl.names).length :=
    Telescope.length_nestPositions _ _ hns 0
  have hlen := Scope.length_extend_extend_extend Γ decl.varyingParams.length
    (c.con.params hI.inst).length (c.con.nestResultParams hI.inst decl.names).length
  refine Usage.once_in hd hm _ (hub c _ hu') ?_
  have hfield := fun (y : Fin _) (hy : (y : Nat) + (l + 1) = (c.con.params hI.inst).length +
      (c.con.nestResultParams hI.inst decl.names).length) => GradeVector.extendResults_field
    ((δs c.i).extendParams (m.grade * r) decl.varyingParams) (gs c.i)
    (Telescope.resultGrades ((c.con.fields hI.inst).nest decl.names)
      ((us.grades c.i).map (m.grade * ·))) ((c.con.fields hI.inst).nest decl.names)
    (c.con.params hI.inst) hlt (y := y) hy
  -- The grade of the result at the position `j` of the results, that of the field `l`, and what its
  -- uses count for the field.
  have hresult : ∀ {j : Nat} {π : Grade},
      (Telescope.nestPositions ((c.con.fields hI.inst).nest decl.names) 0)[j]? = some l →
      (πs' c.i)[j]? = some π → ∃ e, Telescope.resultGrades ((c.con.fields hI.inst).nest decl.names)
          (List.zipWith (· * ·) ((us.grades c.i).map (m.grade * ·)) (πs' c.i)) l = e * π ∧
        ∀ y : Fin _, (y : Nat) + (j + 1) = (c.con.nestResultParams hI.inst decl.names).length →
          ((((δs c.i).extendParams (m.grade * r) decl.varyingParams).extendGrades (gs c.i)
            (c.con.params hI.inst)).extendResults
              (Telescope.resultGrades ((c.con.fields hI.inst).nest decl.names)
                ((us.grades c.i).map (m.grade * ·))) ((c.con.fields hI.inst).nest decl.names)
              (c.con.params hI.inst)) y = e := fun {j π} hj hπ => by
    have hj' : j < ((us.grades c.i).map (m.grade * ·)).length := by
      have := (List.getElem?_eq_some_iff.1 hπ).1
      omega
    refine ⟨_, (Telescope.resultGrades_of_index hj (List.getElem?_eq_getElem hj') hπ).2,
      fun y hy => ?_⟩
    rw [GradeVector.extendResults_result _ _ _ _ hy, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hj']
    rfl
  have hc : ∀ μ m : Mode, ∀ q : Grade, m ·ᵐ μ = μ → μ.count q = .one →
      μ.count (m.grade * q) = .one := by decide
  have h₁ := Mode.count_eq_one_of_le μ _ _ (hg c l p hp)
    (Grade.modality.semiring.mul_assoc _ r _ ▸ hc μ m _ hm hl)
  have hr := Mode.not_mem_erased_of_count μ r (Mode.count_mul_eq_one μ _ _ hl).1
  rcases Mode.count_add_eq_one μ _ _ h₁ with ⟨h₁, h₀⟩ | ⟨h₀, h₁⟩
  · refine ⟨⟨(c.con.params hI.inst).length - (l + 1) +
      (c.con.nestResultParams hI.inst decl.names).length, by omega⟩,
      .inl (by simp only [Set.mem_ofPred]; omega), ?_, ?_⟩
    · rw [hfield _ (by
        show _ - (l + 1) + _ + (l + 1) = _
        omega)]
      exact h₁
    · rintro y (hy | ⟨j, π, hj, hπ, hπμ, hy⟩) hne
      · exact absurd (Fin.ext (by simp only [Set.mem_ofPred] at hy; dsimp only; omega)) hne
      · obtain ⟨e, he, hV⟩ := hresult hj hπ
        rw [hV y hy]
        exact Mode.mem_erased_of_mul hπμ (he ▸ Mode.mem_erased_of_mul hr h₀)
  · have h₁ := (Mode.count_mul_eq_one μ _ _ h₁).1
    by_cases hm : 0 + l ∈ Telescope.nestPositions ((c.con.fields hI.inst).nest decl.names) 0
    · rw [Nat.zero_add] at hm
      obtain ⟨j, hj⟩ := List.getElem?_of_mem hm
      have hjl := (List.getElem?_eq_some_iff.1 hj).1
      have hπ := List.getElem?_eq_getElem (show j < (πs' c.i).length by omega)
      obtain ⟨e, he, hV⟩ := hresult hj hπ
      rw [he] at h₁
      obtain ⟨h₁, hπ₁⟩ := Mode.count_mul_eq_one μ _ _ h₁
      refine ⟨⟨(c.con.nestResultParams hI.inst decl.names).length - (j + 1), by omega⟩,
        .inr ⟨j, _, hj, hπ, Mode.not_mem_erased_of_count μ _ hπ₁, by dsimp only; omega⟩, ?_, ?_⟩
      · rw [hV _ (by dsimp only; omega)]
        exact h₁
      · rintro y (hy | ⟨j', π, hj', -, -, hy⟩) hne
        · rw [hfield y hy]
          exact h₀
        · obtain rfl := Telescope.nestPositions_inj _ hj hj'
          exact absurd (Fin.ext (by dsimp only; omega)) hne
    · rw [Telescope.resultGrades_of_not_mem _ _ 0 l hm] at h₁
      exact absurd h₁ (Mode.count_zero_ne_one μ)

/-! ## Uses of the Two Terms

The two terms that take a use without an occurrence are used at every bound in the image of the
mode: their usage states nothing else of the bound.
None of these uses is an occurrence, since the same terms are used at the bound `𝟘ᶜ`. -/

/-- A recursor each of whose branches uses no variable of the scope, and whose
recursive results count the grade of the mode at least, is used at every bound in the image of the
mode.
Such a bound `δ` may hold a use of a variable of the scope, which each recursion hands over to the
next one.
A recursor on a block without constructor has no branch, and satisfies the hypothesis `hπ` of the
branches. -/
theorem Usage.drop_rec {sig : Signature} {k : Nat} {Γ : Scope} {decl : TypeDeclaration} {D : Name}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
    {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ decl.scope} {r ς χ : Grade}
    {κ : Universe k} {t : Term k Γ} {Cs : Motives k Γ} {us : Branches k Γ} {m : Mode}
    {γ : GradeVector Γ.length} {gs : Nat → Nat → Grade} {πs : Nat → List Grade}
    (h : sig.HasDataType D decl T) (hI : decl.AsMany qs ls ps)
    (hC : ∀ j n (C : Term k ((Γ.extend n).extend 1)), Cs.get j = some ⟨n, C⟩ →
      Usage sig 𝟘ᶜ .zeroZero C)
    (ht : Usage sig γ (m ⊙ r) t) (hul : us.length = decl.cases.length)
    (hus : ∀ c : decl.DataCase,
      ∃ u, us.get c.i = some ⟨decl.varyingParams.length, (c.con.params hI.inst).length,
        (c.con.nestResultParams hI.inst decl.names).length, u⟩)
    (hR : ∀ c : decl.DataCase,
      ∃ R : Telescope k ((Γ.extend decl.varyingParams.length).extend (c.con.params hI.inst).length)
          (c.con.nestResultParams hI.inst decl.names),
        Constructor.ResultTypes sig ⟨κ.quality, r, ς⟩ c.con hI.inst decl.names hI.levelSubst
          (as.boundVarying decl.varying) (decl.motivesLifting hI as κ.level χ Cs) R (πs c.i))
    (hu : ∀ (c : decl.DataCase) u,
      us.get c.i = some ⟨decl.varyingParams.length, (c.con.params hI.inst).length,
        (c.con.nestResultParams hI.inst decl.names).length, u⟩ →
      Usage sig (((GradeVector.extendParams (Γ := Γ) 𝟘ᶜ (m.grade * r)
          decl.varyingParams).extendGrades (gs c.i) (c.con.params hI.inst)).extendResults
        (Telescope.resultGrades ((c.con.fields hI.inst).nest decl.names)
          ((us.grades c.i).map (m.grade * ·)))
        ((c.con.fields hI.inst).nest decl.names) (c.con.params hI.inst)) m u)
    (hg : ∀ (c : decl.DataCase) l (p : Parameter), (c.con.params hI.inst)[l]? = some p →
      m.grade * r * p.usage ≤ gs c.i l +
        (Telescope.resultGrades ((c.con.fields hI.inst).nest decl.names)
          (List.zipWith (· * ·) ((us.grades c.i).map (m.grade * ·)) (πs c.i)) l) * r)
    (hπ : ∀ c : decl.DataCase,
      m.grade ≤ Telescope.resultSum
        (Telescope.resultGrades ((c.con.fields hI.inst).nest decl.names)
          (List.zipWith (· * ·) ((us.grades c.i).map (m.grade * ·)) (πs c.i)))
        ((c.con.fields hI.inst).nest decl.names))
    (hr : m = .oneOne → (∃ T' ∈ decl.dataTypes, 2 ≤ T'.constructors.length) → r.mode = .oneOne)
    (hprop : (decl.sort hI.inst).quality = .prop → decl.cases ≠ [] → m ≠ .oneOne)
    {δ : GradeVector Γ.length} (hδ : δ ≤ᶜ m.grade ·ᶜ δ) :
    Usage sig ((r ·ᶜ γ) +ᶜ δ) m (.recursor r ς χ D qs ls ps as t κ Cs us) :=
  .recursor (δs := fun _ => 𝟘ᶜ) h hI hC ht hul hus hR hu hg (fun c x => by
    show δ x ≤ Grade.zero + _ * δ x
    rw [Grade.modality.semiring.zero_add]
    exact Grade.le_trans _ _ _ (hδ x) (mul_le _ _ _ (hπ c))) hδ hr hprop
where
  mul_le : ∀ p q r : Grade, p ≤ q → p * r ≤ q * r := by decide

/-- The corecursor of a block without destructor is used at every bound in the image
of the mode.
Such a bound `δ` may hold a use of a variable of the scope, which no observation reads. -/
theorem Usage.drop_corec {sig : Signature} {k : Nat} {Γ : Scope} {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
    {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ decl.scope} {r : Grade}
    {Ss : States k Γ} {h' : Nat} {ps' : List Parameter}
    {S : Telescope k (Γ.extend decl.varyingParams.length) ps'} {ss : Args k Γ ps'} {m : Mode}
    {γ : GradeVector Γ.length} (hcases : decl.codataCases = [])
    (h : sig.HasCodataType D decl T) (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (hh : decl.codataTypes[h']? = some T)
    (hS : Ss.get h' = some ⟨decl.varyingParams.length, ps', S⟩)
    (hSu : ∀ j n (ps'' : List Parameter) (S' : Telescope k (Γ.extend n) ps''),
      Ss.get j = some ⟨n, ps'', S'⟩ → UsageTelescope sig 𝟘ᶜ .zeroZero S')
    (hss : UsageArgs sig γ (m ⊙ r) ss) (hSl : Ss.length = decl.codataTypes.length)
    (hSs : ∀ j T', decl.codataTypes[j]? = some T' →
      ∃ (ps'' : List Parameter) (S' : Telescope k (Γ.extend decl.varyingParams.length) ps''),
        Ss.get j = some ⟨decl.varyingParams.length, ps'', S'⟩)
    {δ : GradeVector Γ.length} (hδ : δ ≤ᶜ m.grade ·ᶜ δ) :
    Usage sig ((r ·ᶜ γ) +ᶜ δ) m (.corec r D qs ls ps as ss.terms Ss .nil) :=
  have none : ∀ c : decl.CodataCase hqp.inst, False := fun c => by
    have := c.hi
    rw [hcases] at this
    exact nomatch this
  .corec (δs := fun _ => 𝟘ᶜ) h hqp hh hS hSu hss (hcases ▸ rfl) hSl hSs (fun c => (none c).elim)
    (fun c => (none c).elim) (fun c => (none c).elim) (fun c => (none c).elim) hδ

/-- A term used at every bound in the image of its mode has no occurrence for this bound: a variable
of which its other uses `ζ` count none does not occur in its erasure, whatever the bound holds. -/
theorem Usage.not_occurs_of_drop {sig : Signature} (hd : sig.Distinct) {k : Nat} {Γ : Scope}
    {ζ : GradeVector Γ.length} {m μ : Mode} {t : Term k Γ} (hm : m ·ᵐ μ = μ) (hΓ : Γ.FirstOrder)
    (h : ∀ δ : GradeVector Γ.length, δ ≤ᶜ m.grade ·ᶜ δ → Usage sig (ζ +ᶜ δ) m t)
    {x : Fin Γ.length} (hx : ζ x ∈ μ.erased) : ¬ (t.erase sig μ.erased hΓ).Occurs x :=
  Usage.absent_in hd μ.erasesUncounted μ.countNone hm hΓ
    (h 𝟘ᶜ fun _ => (by decide : ∀ m : Mode, Grade.zero ≤ m.grade * Grade.zero) m) (by
      show ζ x + Grade.zero ∈ μ.erased
      rw [Grade.modality.semiring.add_comm, Grade.modality.semiring.zero_add]
      exact hx)

end Sic.Core
