module

public import Sic.Core.Soundness.Corecursors.NestedMaps
public import Sic.Core.Soundness.Corecursors.NestedMaps.ReadsAs
import Sic.Core.Positivity.Substitution

/-!
# Arguments of the Instances of a Resumption

This module reads the arguments of the instances that the reduction reaches in the resumption of a
map in place of those of the instances of the type of the resumption, with arguments that vary, and
so the types of the results of the destructors.

ADE have no declared types, and no nesting.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

section

variable {β : Type} {q : β → Nest Name} {g : β → Nest Position}
  {S : β → Term 0 [] → Term 0 [] → Prop}

/-- Arguments equal to `ā` at the uniform parameters and to `ā'` at the parameters without position
are read as those of `b̄` at the uniform parameters and those of `ā'` at the others, when `b̄` are
read as `ā`. -/
theorem InstanceArgs.ReadsAs.withVarying (hS : Term.RespectsLevels S)
    (hq : ∀ b, q b = .plain → g b = .plain) {Δ : Scope} {n : Nat} {νs : List (Nest β)}
    {as bs a a' : InstanceArgs 0 [] (Δ.extend n)}
    (hu : ∀ (e : Scope.Entry) (x : Var (Δ.extend n) e),
      Nesting.ofArgs (Nest.bindList q νs) x ≠ .plain → x.level < Δ.length)
    (h : InstanceArgs.ReadsAs q g S νs as bs)
    (ha : ∀ (e : Scope.Entry) (x : Var (Δ.extend n) e), x.level < Δ.length →
      Term.LevelEquiv (a.toSubst x) (as.toSubst x))
    (ha' : ∀ (e : Scope.Entry) (x : Var (Δ.extend n) e),
      Nesting.ofArgs (Nest.bindList q νs) x = .plain →
        Term.LevelEquiv (a.toSubst x) (a'.toSubst x)) :
    Subst.ReadsAs q g S (Nesting.ofArgs νs) a.toSubst
      ((bs.uniform n).withVarying (a'.varying n)).toSubst := by
  intro e x
  by_cases hx : x.level < Δ.length
  · dsimp only
    rw [InstanceArgs.toSubst_uniform_withVarying _ _ _ hx]
    exact (InstanceArgs.ReadsAs.toSubst νs as bs h e x).congr hS (ha e x hx).symm (.refl _)
  · have hp : Nesting.ofArgs (Nest.bindList q νs) x = .plain :=
      Decidable.byContradiction fun hp => hx (hu e x hp)
    have hb : (Nesting.ofArgs νs x).bind q = .plain := (Nesting.ofArgs_bind q νs e x).trans hp
    refine .of_plain (fun _ => ?_) (Nest.bind_plain_of hq _ hb)
    have he := InstanceArgs.toSubst_withVarying_of_le Δ.length (bs.uniform n) (a'.uniform n)
      (a'.varying n) (fun y hy => absurd (Var.level_lt y) (Nat.not_lt.2 hy)) x (Nat.not_lt.1 hx)
    dsimp only
    rw [he, InstanceArgs.withVarying_split]
    exact ha' e x hp

/-- The result of a destructor strictly positive in the variables with a position, at two
substitutions read alike, are read alike along its nesting. -/
theorem DesPositions.readsAs (hS : Term.RespectsLevels S) {m : Name → Option β}
    (hm : Term.MarksReadAs q g S m) {Γ : Scope} {ν : Nesting β Γ} {Λ : Nesting Name Γ}
    {ns : List Name} {ds : Destructors 0 Γ ns} (hds : DesPositions q m @ν @Λ ds)
    (hν : ∀ (e : Scope.Entry) (x : Var Γ e), (ν x).bind q = Λ x) {d : Name} {p q' ς : Grade}
    {ps : List Parameter} {Ξ : Scope} {Θ : Telescope 0 Ξ ps} {B : Term 0 (Ξ.extend ps.length)}
    {ψ : ResultOwnership Grade ps.length} (hpos : ds.Pos d p q' ς Ξ Θ B ψ) {θ θ' : Subst 0 [] Γ}
    (h : Subst.ReadsAs q g S @ν θ θ') (o : Observations) (us : Args 0 [] ps) :
    Term.ReadsAs q g S (B.nest m (Nesting.liftN ps.length (hpos.nesting @ν)))
      (B.subst (Subst.append (hpos.obsSubst o θ) us.toSubst))
      (B.subst (Subst.append (hpos.obsSubst o θ') us.toSubst)) := by
  have hb := Nesting.liftN_bind q ps.length (hpos.nesting_bind q hν)
  have h := Term.ReadsAs.of_subst (L := Level.var) (L' := Level.var)
    (fun _ => Level.equivalence.refl _) hS hm B ((hpos.readsAs o h).append us.toSubst)
    (fun e x hx => hpos.positive hds.1 e x (hb e x ▸ hx))
    ((hpos.nest_of_nestInAt (Nest.bind q) hds.2).symm.trans
      (congrArg (fun Λ' : Nesting Name _ => B.nest (fun _ => none) @Λ')
        (funext fun e => funext fun x => (hb e x).symm)))
  rwa [Term.substLevels_var] at h

end

end Sic.Core
