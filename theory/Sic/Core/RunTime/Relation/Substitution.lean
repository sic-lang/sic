module

public import Sic.Core.RunTime.Relation
import Sic.Core.Meaning.Judgments
import Sic.Core.RunTime.Relation.Computation
import Sic.Core.Soundness.Closed
import Sic.Core.Soundness.Substitution

/-!
# Substitutions at Run Time

This module gives the closed substitutions of a context extended by a telescope at run time: a
substitution of the context and its addresses, as a vector of grades requires, followed by arguments
of the telescope related to their addresses at grades `p̄`, stand for the context extended by the
telescope, its variables at the grades `p̄`, the addresses of the arguments, the last one first,
before those of the context.
The branches of a recursor extend the context of the recursor by the fields of their constructor and
by their recursive results, at the grades of their variables.

ADE extend their substitutions one variable at a time, in
`Graded/Erasure/LogicalRelation/Hidden.agda`.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {k : Nat}

theorem Subst.append_cons {Γ : Scope} {p : Parameter} {ps : List Parameter} (σ : Subst k [] Γ)
    (t : Term k []) (ts : Args k [] ps) :
    @Eq (Subst k [] (Γ.extend (ps.length + 1)))
      (Subst.append σ (Args.toSubst (ps := p :: ps) (.cons t ts)))
      (Subst.append (Γ := .var :: Γ) (Subst.append (n := 1) σ (Subst.closedSingle t))
        ts.toSubst) := by
  funext a x
  rcases Var.cases_extend (Γ := .var :: Γ) ps.length x with ⟨y, rfl⟩ | ⟨z, rfl⟩
  · refine Eq.trans ?_ (Subst.append_weakenN (Γ := .var :: Γ) _ _ y).symm
    cases y with
    | zero =>
      have e : (Var.weakenN (Γ := .var :: Γ) ps.length (Var.zero (Γ := Γ)) :
          Var (Γ.extend (ps.length + 1)) .var) =
          Ren.liftN (ps.length + 1) (Ren.empty (Γ := Γ))
            (Var.weakenN (Γ := [.var]) ps.length .zero) :=
        (Ren.liftN_weakenN (Γ := .var :: Γ) (Δ := [.var]) ps.length (Ren.lift Ren.empty) .zero).symm
      refine (congrArg (Subst.append (n := ps.length + 1) σ
        (Args.toSubst (ps := p :: ps) (.cons t ts))) e).trans ?_
      exact (Subst.append_liftN_empty (n := ps.length + 1) σ
        (Args.toSubst (ps := p :: ps) (.cons t ts))
        (Var.weakenN (Γ := [.var]) ps.length .zero)).trans
        (Subst.append_weakenN (Subst.closedSingle t) ts.toSubst .zero)
    | succ y => exact Subst.append_weakenN (n := ps.length + 1) σ _ y
  · refine Eq.trans ?_ (Subst.append_liftN_empty (Γ := .var :: Γ) _ _ z).symm
    have e : (Ren.liftN ps.length (Ren.empty (Γ := .var :: Γ)) z :
        Var (Γ.extend (ps.length + 1)) a) =
        Ren.liftN (ps.length + 1) (Ren.empty (Γ := Γ))
          (Ren.liftN ps.length (Ren.empty (Γ := [.var])) z) :=
      (Ren.liftN_comp_of ps.length (α₁ := Ren.lift Ren.empty) (α₂ := Ren.empty)
        (α₃ := Ren.empty) (fun y => nomatch y) z).symm
    refine (congrArg (Subst.append (n := ps.length + 1) σ
      (Args.toSubst (ps := p :: ps) (.cons t ts))) e).trans ?_
    exact (Subst.append_liftN_empty (n := ps.length + 1) σ
      (Args.toSubst (ps := p :: ps) (.cons t ts))
      (Ren.liftN ps.length (Ren.empty (Γ := [.var])) z)).trans
      (Subst.append_liftN_empty (Subst.closedSingle t) ts.toSubst z)

theorem RunsAsSubst.append {sig : Signature} {ι : Interpretation} {P : Program} {H : Heap} :
    {Γ : Scope} → {ps : List Parameter} → (ctx : Context 0 Γ) → (Θ : Telescope 0 Γ ps) →
      {γ : GradeVector Γ.length} → {g : Nat → Grade} → {σ : Subst 0 [] Γ} → {E : List Nat} →
      {ts : Args 0 [] ps} → {bs : List Nat} → RunsAsSubst sig ι P H ctx γ σ E →
      RunsAsArgs sig ι P H g ts bs (Θ.subst σ) →
      RunsAsSubst sig ι P H (ctx.append Θ) (γ.extendGrades g ps) (Subst.append σ ts.toSubst)
        (bs.reverse ++ E)
  | _, [], _, .nil, _, _, _, _, .nil, [], hσ, _ => hσ
  | _, [], _, .nil, _, _, _, _, .nil, _ :: _, _, h => (h : False).elim
  | _, _ :: _, _, .cons _ _ _ _, _, _, _, _, .cons _ _, [], _, h => (h : False).elim
  | Γ, p :: ps, ctx, .cons _ _ A Θ, γ, g, σ, E, .cons t ts, b :: bs, hσ, h => by
    obtain ⟨ht, hts⟩ := h
    have hσ₁ : RunsAsSubst sig ι P H (ctx.var A) (γ ∙ g 0)
        (Subst.append (n := 1) σ (Subst.closedSingle t)) (b :: E) :=
      ⟨b, E, rfl, hσ, ht⟩
    have hΘ := Telescope.subst_lift_single σ t Θ
    have ih := RunsAsSubst.append (ctx.var A) Θ hσ₁ (hΘ ▸ hts)
    rw [Subst.append_cons, List.reverse_cons, List.append_assoc]
    exact ih

/-- The types of the entries of a closed telescope are terms of universes, each at every term of the
types of the entries before it.
Each entry has its own universe, rather than one universe bounding them all, as in
`ValidEqTelescope₀`, since the context of a branch, which gives these types, gives one universe to
each of its entries. -/
def Telescope.ValidSorts₀ (sig : Signature) (ι : Interpretation) :
    {ps : List Parameter} → Telescope 0 [] ps → Prop
  | [], .nil => True
  | _ :: _, .cons _ _ A Θ => (∃ κ, ValidTerm₀ sig ι A (.sort κ)) ∧
      ∀ v, ValidTerm₀ sig ι v A → Telescope.ValidSorts₀ sig ι (Θ.subst₀ (Subst₀.single v))

/-- Arguments of a telescope at a closed substitution of its context, related to their addresses,
are related to them at an equal substitution, at which the types of the telescope are equal types of
sorts. -/
theorem RunsAsArgs.telescope {sig : Signature} {ι : Interpretation} {P : Program}
    (hd : sig.Distinct) {H : Heap} :
    {Γ : Scope} → {ps : List Parameter} → {ctx : Context 0 Γ} → {Θ : Telescope 0 Γ ps} →
      ValidCtx₀ sig ι (ctx.append Θ) → {σ₁ σ₂ : Subst 0 [] Γ} → EqSubst sig ι ctx σ₁ σ₂ →
      {g : Nat → Grade} → {ts : Args 0 [] ps} → {bs : List Nat} →
      EqSubst sig ι (Context.empty.append (Θ.subst σ₁)) ts.toSubst ts.toSubst →
      Telescope.ValidSorts₀ sig ι (Θ.subst σ₂) →
      RunsAsArgs sig ι P H g ts bs (Θ.subst σ₁) → RunsAsArgs sig ι P H g ts bs (Θ.subst σ₂)
  | _, [], _, .nil, _, _, _, _, _, .nil, _, _, _, h => h
  | _, _ :: _, _, .cons _ _ _ _, _, _, _, _, _, .cons _ _, [], _, _, h => (h : False).elim
  | _, _ :: _, ctx, .cons q p A Θ, hV, σ₁, σ₂, hσ, _, .cons t ts, _ :: _, hts, hS, h => by
    have hA := ((validCtx₀_var ctx A).1 (ValidCtx₀.append_left (Θ := Θ) hV)).2 σ₁ σ₂ hσ
    obtain ⟨h, hs⟩ := h
    obtain ⟨ht, hts⟩ := EqSubst.args_cons_iff.1 hts
    obtain ⟨⟨_, hAκ⟩, hS⟩ := hS
    have hS := hS t (ValidEqTerm₀.conv ht hA)
    refine ⟨fun hg => (h hg).conv hd hA.2 hAκ, ?_⟩
    rw [Telescope.subst_lift_single_snoc] at hts hs hS ⊢
    exact RunsAsArgs.telescope hd (ctx := ctx.var A) hV
      ((EqSubst.var_iff ctx A (Subst.snoc (e := .var) σ₁ t) (Subst.snoc (e := .var) σ₂ t)).2
        ⟨hσ, ht⟩) hts hS hs

/-- The cells `cs` of the variables of a telescope, the last one first, before those of the context,
bind their addresses `bs` at the grades `g` of the variables, when each variable that the grades
count at run time has its cell. -/
theorem Heap.BindsAt.extendGrades {H : Heap} :
    {Γ : Scope} → {ps : List Parameter} → {γ : GradeVector Γ.length} → {g : Nat → Grade} →
      {E V cs bs : List Nat} → H.BindsAt γ E V → cs.length = ps.length → bs.length = ps.length →
      (∀ l c b, cs[l]? = some c → bs[l]? = some b → g l ∉ Mode.oneOne.erased →
        ∃ π, H[c]? = some (.cell π b)) →
      H.BindsAt (γ.extendGrades g ps) (cs.reverse ++ E) (bs.reverse ++ V)
  | _, [], _, _, _, _, [], [], h, _, _, _ => h
  | _, [], _, _, _, _, _ :: _, _, _, hc, _, _ => nomatch hc
  | _, [], _, _, _, _, [], _ :: _, _, _, hb, _ => nomatch hb
  | _, _ :: _, _, _, _, _, [], _, _, hc, _, _ => nomatch hc
  | _, _ :: _, _, _, _, _, _ :: _, [], _, _, hb, _ => nomatch hb
  | Γ, _ :: ps, γ, g, E, V, c :: cs, b :: bs, h, hc, hb, hn => by
    have ih := Heap.BindsAt.extendGrades (Γ := .var :: Γ) (ps := ps) (g := fun l => g (l + 1))
      (h.cons (hn 0 c b rfl rfl)) (Nat.succ.inj hc) (Nat.succ.inj hb)
      fun l c' b' => hn (l + 1) c' b'
    rw [List.reverse_cons, List.reverse_cons, List.append_assoc, List.append_assoc]
    exact ih

/-- The cells that a binding allocates bind their addresses at every grade. -/
theorem Heap.Binds.cell {H : Heap} {cs bs : List Nat} (h : H.Binds cs bs) {l c b : Nat}
    (hc : cs[l]? = some c) (hb : bs[l]? = some b) : ∃ π, H[c]? = some (.cell π b) := by
  obtain ⟨c', π, hc', hcell⟩ := h.getElem? hb
  rw [hc] at hc'
  cases hc'
  exact ⟨π, hcell⟩

/-! ## Grades of the Parameters

The scope of a branch gives the parameters that vary grades that the erasure does not keep. -/

/-- The variables of the parameters that vary have the grade `00ᵖ` in the scope of a branch, which
the erasure does not keep. -/
theorem Parameter.grades_varyingParams_erased (decl : TypeDeclaration) (r : Grade) (l : Nat) :
    r * Parameter.grades decl.varyingParams l ∈ Mode.oneOne.erased := by
  have h : Parameter.grades decl.varyingParams l = Grade.zero := by
    unfold Parameter.grades
    rw [List.map_replicate, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl
  rw [h]
  exact (by decide : ∀ r : Grade, r * Grade.zero ∈ Mode.oneOne.erased) r

end Sic.Core
