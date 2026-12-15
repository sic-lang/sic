module

public import Sic.Core.Meaning.Equality.Indices
public import Sic.Core.Meaning.Levels.Substitution
public import Sic.Core.Soundness.Signature
import Sic.Core.Positivity.Substitution
import Sic.Core.Soundness.DeclaredTypes
import Sic.Core.Soundness.Levels
import Sic.Core.Soundness.Substitution

/-!
# Instances of a Block at the Arguments That Vary

This module gives the relation between the instances of the types of a block whose uniform
arguments are fixed, at arguments of the parameters that vary that are equal beside other uniform
arguments, which the readings of a data type at the nestings of its arguments take as the relation
between the instances of its block.
The uniform arguments of the instances may hold positions, and are then not equal to themselves, so
that the equality of the arguments that vary is read beside the uniform arguments of the plain
instances, which are.

ADE have no declared types, and no nesting.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

/-! ## Arguments of the Parameters That Vary

The uniform arguments followed by arguments of the parameters that vary give a variable of the
uniform parameters its uniform argument, and the others the argument that varies. -/

/-- Two uniform arguments followed by arguments of the parameters that vary give the same
abstraction to a variable below a level under which the uniform arguments agree. -/
theorem InstanceArgs.toSubst_withVarying_of_lt {k : Nat} {Γ : Scope} (m : Nat) :
    {Δ : Scope} → {n : Nat} → (as as' : InstanceArgs k Γ Δ) →
      (bs bs' : Args k Γ (List.replicate n ⟨.zero, .zero⟩)) →
      (∀ {e : Scope.Entry} (y : Var Δ e), y.level < m → as.toSubst y = as'.toSubst y) →
      m ≤ Δ.length → ∀ {e : Scope.Entry} (x : Var (Δ.extend n) e), x.level < m →
        (as.withVarying bs).toSubst x = (as'.withVarying bs').toSubst x
  | _, 0, _, _, .nil, .nil, h, _, _, x, hx => h x hx
  | Δ, n + 1, as, as', .cons B bs, .cons B' bs', h, hm, _, x, hx =>
    InstanceArgs.toSubst_withVarying_of_lt m (Δ := .var :: Δ) (.snoc (e := .var) as B)
      (.snoc (e := .var) as' B') bs bs'
      (fun y hy => match y, hy with
        | .zero, hy => absurd hy (Nat.not_lt.2 hm)
        | .succ y, hy => h y hy)
      (Nat.le_succ_of_le hm) x hx

/-- Two uniform arguments followed by the same arguments of the parameters that vary give the same
abstraction to a variable from a level from which the uniform arguments agree. -/
theorem InstanceArgs.toSubst_withVarying_of_le {k : Nat} {Γ : Scope} (m : Nat) :
    {Δ : Scope} → {n : Nat} → (as as' : InstanceArgs k Γ Δ) →
      (bs : Args k Γ (List.replicate n ⟨.zero, .zero⟩)) →
      (∀ {e : Scope.Entry} (y : Var Δ e), m ≤ y.level → as.toSubst y = as'.toSubst y) →
      ∀ {e : Scope.Entry} (x : Var (Δ.extend n) e), m ≤ x.level →
        (as.withVarying bs).toSubst x = (as'.withVarying bs).toSubst x
  | _, 0, _, _, .nil, h, _, x, hx => h x hx
  | Δ, n + 1, as, as', .cons B bs, h, _, x, hx =>
    InstanceArgs.toSubst_withVarying_of_le m (Δ := .var :: Δ) (.snoc (e := .var) as B)
      (.snoc (e := .var) as' B) bs
      (fun y hy => match y, hy with
        | .zero, _ => rfl
        | .succ y, hy => h y hy) x hx

/-- Arguments of the parameters that vary equal up to their levels after some uniform arguments are
so after any uniform arguments. -/
theorem Subst.LevelEquiv.withVarying {k : Nat} {Γ Δ : Scope} {n : Nat}
    {a c : InstanceArgs k Γ Δ} {bs bs' : Args k Γ (List.replicate n ⟨.zero, .zero⟩)}
    (h : Subst.LevelEquiv (a.withVarying bs).toSubst (a.withVarying bs').toSubst) :
    Subst.LevelEquiv (c.withVarying bs).toSubst (c.withVarying bs').toSubst := fun x => by
  have hlow : ∀ {e : Scope.Entry} (y : Var Δ e), Δ.length ≤ y.level → c.toSubst y = a.toSubst y :=
    fun y hy => absurd (Var.level_lt y) (Nat.not_lt.2 hy)
  show Term.LevelEquiv ((c.withVarying bs).toSubst x) ((c.withVarying bs').toSubst x)
  rcases Nat.lt_or_ge x.level Δ.length with hx | hx
  · rw [InstanceArgs.toSubst_withVarying_of_lt Δ.length c c bs bs' (fun _ _ => rfl)
      (Nat.le_refl _) x hx]
    exact Term.LevelEquiv.refl _
  · rw [InstanceArgs.toSubst_withVarying_of_le Δ.length c a bs hlow x hx,
      InstanceArgs.toSubst_withVarying_of_le Δ.length c a bs' hlow x hx]
    exact h x

/-! ## The Relation Between the Instances

The relation relates two instances of a type of the block whose uniform arguments are those of `a₁'`
and of `a₂'`, at arguments of the parameters that vary that are equal beside the uniform arguments
of `a₁` and of `a₂`, up to the values of the levels. -/

section

variable {sig : Signature} {ι : Interpretation} {decl : TypeDeclaration} {qs : List Quality}
  {ls : List (Level 0)} {ps : List Grade}

/-- The relation between the closed instances of the types of the block of `decl` whose uniform
arguments are those of `a₁'` and of `a₂'`, at arguments of the parameters that vary equal beside the
uniform arguments of `a₁` and of `a₂`, at the values of the levels `ls`, up to these values. -/
def TypeDeclaration.varyingRel (sig : Signature) (ι : Interpretation) (decl : TypeDeclaration)
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl : ls.length = decl.levels)
    (a₁ a₁' a₂ a₂' : InstanceArgs 0 [] decl.scope) : IndexRel (Term 0 []) :=
  fun D B₁ B₂ => ∃ bs₁ bs₂ : Args 0 [] decl.varyingParams,
    EqSubst sig ι ((decl.params hqp.inst).atLevels fun i => (ls.getFin hl i).closedValue)
      ((a₁.uniform decl.varying).withVarying bs₁).toSubst
      ((a₂.uniform decl.varying).withVarying bs₂).toSubst ∧
    Term.LevelEquiv (((decl.blockInstance hqp.inst D (.identity decl.scope)).atLevels
      fun i => (ls.getFin hl i).closedValue).subst
        ((a₁'.uniform decl.varying).withVarying bs₁).toSubst) B₁ ∧
    Term.LevelEquiv (((decl.blockInstance hqp.inst D (.identity decl.scope)).atLevels
      fun i => (ls.getFin hl i).closedValue).subst
        ((a₂'.uniform decl.varying).withVarying bs₂).toSubst) B₂

variable {hqp : Instance.AsMany decl.sorts decl.grades qs ps} {hl : ls.length = decl.levels}

/-- Two instances of the block at the same uniform arguments that are the same instance up to the
values of its levels are at arguments of the parameters that vary equal up to their levels, after
any uniform arguments. -/
theorem TypeDeclaration.varying_levelEquiv {a c : InstanceArgs 0 [] decl.scope} {D : Name}
    {B : Term 0 []} {bs bs' : Args 0 [] decl.varyingParams}
    (h : Term.LevelEquiv (((decl.blockInstance hqp.inst D (.identity decl.scope)).atLevels
      fun i => (ls.getFin hl i).closedValue).subst
        ((a.uniform decl.varying).withVarying bs).toSubst) B)
    (h' : Term.LevelEquiv (((decl.blockInstance hqp.inst D (.identity decl.scope)).atLevels
      fun i => (ls.getFin hl i).closedValue).subst
        ((a.uniform decl.varying).withVarying bs').toSubst) B) :
    Subst.LevelEquiv ((c.uniform decl.varying).withVarying bs).toSubst
      ((c.uniform decl.varying).withVarying bs').toSubst := by
  obtain ⟨_, _, rfl, -, hσ⟩ := decl.blockInstance_atLevels_subst_inv hqp hl h
  obtain ⟨_, _, he, -, hσ'⟩ := decl.blockInstance_atLevels_subst_inv hqp hl h'
  obtain ⟨-, -, -, -, -, he⟩ := Term.inst.inj he
  cases he
  exact Subst.LevelEquiv.withVarying fun x => (hσ x).trans (hσ' x).symm

/-- The relation, read from the second side to the first one. -/
theorem TypeDeclaration.varyingRel.swap
    (hctx : ValidCtx₀ sig ι ((decl.params hqp.inst).atLevels fun i => (ls.getFin hl i).closedValue))
    {a₁ a₁' a₂ a₂' : InstanceArgs 0 [] decl.scope} {D : Name} {B₁ B₂ : Term 0 []}
    (h : decl.varyingRel sig ι hqp hl a₁ a₁' a₂ a₂' D B₁ B₂) :
    decl.varyingRel sig ι hqp hl a₂ a₂' a₁ a₁' D B₂ B₁ :=
  let ⟨bs₁, bs₂, hE, h₁, h₂⟩ := h
  ⟨bs₂, bs₁, hE.symm hctx, h₂, h₁⟩

/-- Two pairs of instances that the relation relates, which share an instance, compose. -/
theorem TypeDeclaration.varyingRel.trans
    (hctx : ValidCtx₀ sig ι ((decl.params hqp.inst).atLevels fun i => (ls.getFin hl i).closedValue))
    {a₁ a₁' a₂ a₂' a₃ a₃' : InstanceArgs 0 [] decl.scope} {D : Name} {B₁ B₂ B₃ : Term 0 []}
    (h : decl.varyingRel sig ι hqp hl a₁ a₁' a₂ a₂' D B₁ B₂)
    (h' : decl.varyingRel sig ι hqp hl a₂ a₂' a₃ a₃' D B₂ B₃) :
    decl.varyingRel sig ι hqp hl a₁ a₁' a₃ a₃' D B₁ B₃ :=
  let ⟨bs₁, _, hE, h₁, h₂⟩ := h
  let ⟨_, bs₃, hE', h₂', h₃⟩ := h'
  ⟨bs₁, bs₃, (hE.levelEquiv_right (varying_levelEquiv h₂ h₂')).trans hctx hE', h₁, h₃⟩

/-- The relation relates the instances equal up to the values of their levels to those that it
relates. -/
theorem TypeDeclaration.varyingRel.levelEquiv {a₁ a₁' a₂ a₂' : InstanceArgs 0 [] decl.scope}
    {D : Name} {B₁ B₂ B₁' B₂' : Term 0 []}
    (h : decl.varyingRel sig ι hqp hl a₁ a₁' a₂ a₂' D B₁ B₂) (h₁ : Term.LevelEquiv B₁ B₁')
    (h₂ : Term.LevelEquiv B₂ B₂') : decl.varyingRel sig ι hqp hl a₁ a₁' a₂ a₂' D B₁' B₂' :=
  let ⟨bs₁, bs₂, hE, e₁, e₂⟩ := h
  ⟨bs₁, bs₂, hE, e₁.trans h₁, e₂.trans h₂⟩

/-- The relation at the same uniform arguments on both sides is the datum of the clauses of a
block. -/
theorem TypeDeclaration.varyingRel_indexData
    (hctx : ValidCtx₀ sig ι ((decl.params hqp.inst).atLevels fun i => (ls.getFin hl i).closedValue))
    (a a' : InstanceArgs 0 [] decl.scope) :
    decl.IndexData qs ls ps (decl.varyingRel sig ι hqp hl a a' a a') where
  isPer _ := ⟨fun h => h.swap hctx, fun h h' => h.trans hctx h'⟩
  support _ _ := fun ⟨_, _, _, h₁, _⟩ => by
    obtain ⟨ls', as', rfl, hls, -⟩ := decl.blockInstance_atLevels_subst_inv hqp hl h₁
    exact ⟨ls', as', hls.symm, rfl⟩
  levelEquiv _ _ _ _ h hB := h.levelEquiv (Term.LevelEquiv.refl _) hB

/-- The relation across the two sides relates the classes of the relation of the first side to
those of the second one, one to one. -/
theorem TypeDeclaration.varyingRel_matches
    (hctx : ValidCtx₀ sig ι ((decl.params hqp.inst).atLevels fun i => (ls.getFin hl i).closedValue))
    (a₁ a₁' a₂ a₂' : InstanceArgs 0 [] decl.scope) :
    IndexRel.Matches (decl.varyingRel sig ι hqp hl a₁ a₁' a₁ a₁')
      (decl.varyingRel sig ι hqp hl a₂ a₂' a₂ a₂') (decl.varyingRel sig ι hqp hl a₁ a₁' a₂ a₂') :=
  fun _ _ _ h _ _ =>
    ⟨fun h' => h.trans hctx (h'.swap hctx), fun h' => (h.swap hctx).trans hctx h',
      fun h₁ h₂ => ((h₁.swap hctx).trans hctx h).trans hctx h₂⟩

/-- An instance of the support of the relation of the first side is related to an instance of the
second side, when the uniform arguments of the two sides are equal. -/
theorem TypeDeclaration.varyingRel_exists
    (hctx : ValidCtx₀ sig ι ((decl.params hqp.inst).atLevels fun i => (ls.getFin hl i).closedValue))
    {a₁ a₁' a₂ a₂' : InstanceArgs 0 [] decl.scope}
    (hu : EqSubst sig ι
      (((decl.params hqp.inst).atLevels fun i => (ls.getFin hl i).closedValue).split
        decl.varying).1 (a₁.uniform decl.varying).toSubst (a₂.uniform decl.varying).toSubst)
    {D : Name} {B : Term 0 []} (h : decl.varyingRel sig ι hqp hl a₁ a₁' a₁ a₁' D B B) :
    ∃ C, decl.varyingRel sig ι hqp hl a₁ a₁' a₂ a₂' D B C := by
  obtain ⟨bs, _, hE, h₁, -⟩ := h
  have hv := (EqSubst.split_varying decl.varying _ (hE.left hctx)).2
  rw [InstanceArgs.uniform_withVarying, InstanceArgs.varying_withVarying] at hv
  exact ⟨_, bs, bs, EqSubst.withVarying decl.varying _ hu hv, h₁, Term.LevelEquiv.refl _⟩

end

end Sic.Core
