module

public import Sic.Core.Positivity
import Sic.Core.Positivity.Substitution
import Sic.Core.Substitution.Nesting

/-!
# Strict Positivity and Nesting

This module proves how the strict positivity of annex 15 of RFC 36 relates the occurrences of a
variable to the nesting of a type.

The strict positivity reads one variable, and the nesting the nestings of all the variables of the
scope: the properties hold for each variable whose nesting has a position.

ADE have no declared types, and neither strict positivity nor nesting.
-/

@[expose] public section

namespace Sic.Core

variable {k : Nat} {α : Type}

/-! ## Variables That Do Not Occur in the Arguments of an Instance

A variable does not occur in the arguments of an instance that are the renaming of arguments of the
scope without it, as for a term. -/

/-- The variable `x` does not occur in the arguments `ā` of an instance, which are arguments of the
scope without `x`. -/
def InstanceArgs.Avoids {Γ Δ : Scope} {e : Scope.Entry} (as : InstanceArgs k Γ Δ) (x : Var Γ e) :
    Prop :=
  ∃ as' : InstanceArgs k (Scope.remove Γ x) Δ, as = as'.rename x.skip

theorem Term.Avoids.liftN :
    (n : Nat) → {Γ : Scope} → {e : Scope.Entry} → {x : Var Γ e} → {B : Term k (Γ.extend n)} →
      B.Avoids (x.weakenN n) →
      ∃ B' : Term k ((Scope.remove Γ x).extend n), B = B'.rename (Ren.liftN n x.skip)
  | 0, _, _, _, _, h => h
  | n + 1, Γ, _, x, _, h => Term.Avoids.liftN n (Γ := .var :: Γ) (x := .succ x) h

theorem Term.Avoids.of_liftN :
    (n : Nat) → {Γ : Scope} → {e : Scope.Entry} → {x : Var Γ e} → {B : Term k (Γ.extend n)} →
      (∃ B' : Term k ((Scope.remove Γ x).extend n), B = B'.rename (Ren.liftN n x.skip)) →
      B.Avoids (x.weakenN n)
  | 0, _, _, _, _, h => h
  | n + 1, Γ, _, x, _, h => Term.Avoids.of_liftN n (Γ := .var :: Γ) (x := .succ x) h

theorem InstanceArgs.Avoids.snoc {Γ Δ : Scope} {e e' : Scope.Entry} {x : Var Γ e}
    {as : InstanceArgs k Γ Δ} {B : Term k (Γ.extend e'.params.length)} (has : as.Avoids x)
    (hB : B.Avoids (x.weakenN e'.params.length)) : (InstanceArgs.snoc as B).Avoids x := by
  obtain ⟨as', rfl⟩ := has
  obtain ⟨B', rfl⟩ := Term.Avoids.liftN _ hB
  exact ⟨.snoc as' B', by rw [InstanceArgs.rename]⟩

/-! ## Types Without Position

A variable whose nesting has a position does not occur in a type that is strictly positive in it and
whose nesting has no position, since the variable itself has its nesting, and an instance of a
declared type the nesting of its arguments, whatever the parameters in which the type is declared
strictly positive. -/

mutual

theorem Term.Positive.avoids {marks : Name → Nat → Prop} {mark : Name → Option α} {Γ : Scope}
    {e : Scope.Entry} {x : Var Γ e} {ν : Nesting α Γ} (hν : ν x ≠ .plain) {A : Term k Γ} :
    Term.Positive marks x A → A.nest mark @ν = .plain → A.Avoids x
  | .absent h, _ => h
  | .var _, hA => by
    rw [Term.nest] at hA
    exact absurd hA hν
  | .inst (D := D) (qs := qs) (ls := ls) (ps := ps) h, hA => by
    rw [Term.nest] at hA
    split at hA
    · exact nomatch hA
    · obtain ⟨as', rfl⟩ := InstanceArgs.Positive.avoids hν h (Nest.all_isPlain_of_ofArgs hA)
      exact ⟨.inst D qs ls ps as', by rw [Term.rename]⟩
termination_by structural h _ => h

theorem InstanceArgs.Positive.avoids {marks : Name → Nat → Prop} {mark : Name → Option α}
    {head : Nat → Prop} {Γ Δ : Scope} {e : Scope.Entry} {x : Var Γ e} {ν : Nesting α Γ}
    (hν : ν x ≠ .plain) {as : InstanceArgs k Γ Δ} :
    InstanceArgs.Positive marks head x as → (as.nest mark @ν).all Nest.isPlain = true → as.Avoids x
  | .nil, _ => ⟨.nil, by rw [InstanceArgs.rename]⟩
  | .positive _ has hB, h => by
    rw [InstanceArgs.nest, List.all_cons, Bool.and_eq_true] at h
    exact (InstanceArgs.Positive.avoids hν has h.2).snoc
      (Term.Positive.avoids (ν := Nesting.liftN _ @ν) (by rwa [Nesting.liftN_weakenN]) hB
        (Nest.isPlain_iff.1 h.1))
  | .absent has hB, h => by
    rw [InstanceArgs.nest, List.all_cons, Bool.and_eq_true] at h
    exact (InstanceArgs.Positive.avoids hν has h.2).snoc hB
termination_by structural h _ => h

end

mutual

/-- A variable at a position does not occur in a type that is strictly positive in it and whose
nesting does not hold the position. -/
theorem Term.Positive.avoids_of_not_holds {marks : Name → Nat → Prop} {Γ : Scope}
    {e : Scope.Entry} {x : Var Γ e} {ν : Nesting α Γ} {a : α} (hν : ν x = .direct a)
    {A : Term k Γ} : Term.Positive marks x A → ¬ (A.nest (fun _ => none) @ν).Holds a → A.Avoids x
  | .absent h, _ => h
  | .var _, hA => by
    rw [Term.nest, hν] at hA
    exact absurd .direct hA
  | .inst (D := D) (qs := qs) (ls := ls) (ps := ps) h, hA => by
    rw [Term.nest] at hA
    obtain ⟨as', rfl⟩ := InstanceArgs.Positive.avoids_of_not_holds hν h fun ν hν h =>
      hA (h.ofArgs hν)
    exact ⟨.inst D qs ls ps as', by rw [Term.rename]⟩
termination_by structural h _ => h

theorem InstanceArgs.Positive.avoids_of_not_holds {marks : Name → Nat → Prop} {head : Nat → Prop}
    {Γ Δ : Scope} {e : Scope.Entry} {x : Var Γ e} {ν : Nesting α Γ} {a : α} (hν : ν x = .direct a)
    {as : InstanceArgs k Γ Δ} :
    InstanceArgs.Positive marks head x as →
      (∀ τ ∈ as.nest (fun _ => none) @ν, ¬ τ.Holds a) → as.Avoids x
  | .nil, _ => ⟨.nil, by rw [InstanceArgs.rename]⟩
  | .positive _ has hB, h => by
    rw [InstanceArgs.nest] at h
    exact (InstanceArgs.Positive.avoids_of_not_holds hν has fun τ hτ =>
      h τ (List.mem_cons_of_mem _ hτ)).snoc
      (Term.Positive.avoids_of_not_holds (ν := Nesting.liftN _ @ν) (by rwa [Nesting.liftN_weakenN])
        hB (h _ List.mem_cons_self))
  | .absent has hB, h => by
    rw [InstanceArgs.nest] at h
    exact (InstanceArgs.Positive.avoids_of_not_holds hν has fun τ hτ =>
      h τ (List.mem_cons_of_mem _ hτ)).snoc hB
termination_by structural h _ => h

end

theorem InstanceArgs.Positive.of_avoids {marks : Name → Nat → Prop} {head : Nat → Prop} {Γ : Scope}
    {e : Scope.Entry} {x : Var Γ e} :
    {Δ : Scope} → {as : InstanceArgs k Γ Δ} → as.Avoids x → InstanceArgs.Positive marks head x as
  | _, _, ⟨.nil, h⟩ => by
    rw [h, InstanceArgs.rename]
    exact .nil
  | _, _, ⟨.snoc as' B', h⟩ => by
    rw [h, InstanceArgs.rename]
    exact .absent (InstanceArgs.Positive.of_avoids ⟨as', rfl⟩) (Term.Avoids.of_liftN _ ⟨B', rfl⟩)

theorem Term.Positive.var_args {marks : Name → Nat → Prop} {Γ : Scope} {e e' : Scope.Entry}
    {y : Var Γ e'} {x : Var Γ e} {ts : Args k Γ e.params} :
    Term.Positive marks y (.var x ts) → ts.Avoids y
  | .absent h => h.var_args
  | .var h => h

theorem Term.Positive.inst_args {marks : Name → Nat → Prop} {Γ Δ : Scope} {e : Scope.Entry}
    {x : Var Γ e} {D : Name} {qs : List Quality} {ls : List (Level k)} {ps : List Grading.Grade}
    {as : InstanceArgs k Γ Δ} :
    Term.Positive marks x (.inst D qs ls ps as) → InstanceArgs.Positive marks (marks D) x as
  | .inst h => h
  | .absent ⟨A', hA'⟩ => by
    cases A' with
    | inst D' qs' ls' ps' as' =>
      rw [Term.rename] at hA'
      obtain ⟨hΔ, -, -, -, -, has⟩ := Term.inst.inj hA'
      subst hΔ
      cases has
      exact .of_avoids ⟨as', rfl⟩
    | _ => simp [Term.rename] at hA'

mutual

/-- A type strictly positive in a variable at two marks is so at the types that both mark. -/
theorem Term.Positive.and {marks marks' : Name → Nat → Prop} :
    {Γ : Scope} → {e : Scope.Entry} → {x : Var Γ e} → {A : Term k Γ} →
      Term.Positive marks x A → Term.Positive marks' x A →
        Term.Positive (fun D i => marks D i ∧ marks' D i) x A
  | _, _, _, _, .absent h, _ => .absent h
  | _, _, _, _, .var h, _ => .var h
  | _, _, _, _, .inst h, h' => .inst (InstanceArgs.Positive.and h h'.inst_args)

theorem InstanceArgs.Positive.and {marks marks' : Name → Nat → Prop} {head head' : Nat → Prop} :
    {Γ Δ : Scope} → {e : Scope.Entry} → {x : Var Γ e} → {as : InstanceArgs k Γ Δ} →
      InstanceArgs.Positive marks head x as → InstanceArgs.Positive marks' head' x as →
        InstanceArgs.Positive (fun D i => marks D i ∧ marks' D i) (fun i => head i ∧ head' i) x as
  | _, _, _, _, _, .nil, _ => .nil
  | _, _, _, _, _, .positive hm has hB, .positive hm' has' hB' =>
    .positive ⟨hm, hm'⟩ (InstanceArgs.Positive.and has has') (Term.Positive.and hB hB')
  | _, _, _, _, _, .positive _ has _, .absent has' hB =>
    .absent (InstanceArgs.Positive.and has has') hB
  | _, _, _, _, _, .absent has hB, .positive _ has' _ =>
    .absent (InstanceArgs.Positive.and has has') hB
  | _, _, _, _, _, .absent has hB, .absent has' _ =>
    .absent (InstanceArgs.Positive.and has has') hB

end

/-- Destructors strictly positive in a variable at two marks are so at the types that both mark. -/
theorem Destructors.Positive.and {marks marks' : Name → Nat → Prop} :
    {Γ : Scope} → {e : Scope.Entry} → {x : Var Γ e} → {ns : List Name} →
      {ds : Destructors k Γ ns} → Destructors.Positive marks x ds →
        Destructors.Positive marks' x ds →
          Destructors.Positive (fun D i => marks D i ∧ marks' D i) x ds
  | _, _, _, _, _, .nil, _ => .nil
  | _, _, _, _, _, .cons hΘ hB hds, h' =>
    .cons hΘ (hB.and h'.cons_inv.2.1) (Destructors.Positive.and hds h'.cons_inv.2.2)

/-- The arguments of an instance of a type out of a block, in a signature with distinct names, at
the head of the type of a nested field of the block, are strictly positive in each variable in which
the type is so, at the head of the type of a nested field. -/
theorem Term.NestedPositive.inst_args {sig : Signature} (hd : sig.Distinct) {decl : TypeDeclaration}
    {Γ Δ : Scope} {e : Scope.Entry} {x : Var Γ e} {D : Name} (hD : D ∉ decl.names)
    {qs : List Quality} {ls : List (Level k)} {ps : List Grading.Grade} {as : InstanceArgs k Γ Δ}
    (h : Term.NestedPositive sig decl x (.inst D qs ls ps as)) :
    InstanceArgs.Positive (sig.PositiveIn decl) (sig.RecursiveAt D) x as := by
  cases h with
  | positive h =>
    exact h.inst_args.mono (fun _ _ h => h) fun _ => Signature.PositiveIn.recursiveAt hd hD
  | recursive h => exact h

/-- A variable in which an instance is strictly positive does not occur in the arguments `b̄` of the
parameters that vary, when the type is strictly positive in none of them. -/
theorem InstanceArgs.Positive.withVarying_avoids {marks : Name → Nat → Prop} {head : Nat → Prop}
    {Γ : Scope} {e : Scope.Entry} {x : Var Γ e} :
    {n : Nat} → {Δ : Scope} → (as : InstanceArgs k Γ Δ) →
      (bs : Args k Γ (List.replicate n ⟨.zero, .zero⟩)) →
      (∀ i < Δ.length + n, head i → i < Δ.length) →
      InstanceArgs.Positive marks head x (as.withVarying bs) →
      bs.Avoids x ∧ InstanceArgs.Positive marks head x as
  | 0, _, _, .nil, _, h => ⟨⟨.nil, rfl⟩, h⟩
  | n + 1, Δ, as, .cons B bs, hm, h => by
    obtain ⟨⟨bs', hbs⟩, h'⟩ := InstanceArgs.Positive.withVarying_avoids (n := n) (Δ := .var :: Δ)
      (.snoc (e := .var) as B) bs
      (fun i hi hi' => Nat.lt_succ_of_lt
        (hm i (by rw [List.length_cons, Nat.add_right_comm] at hi; exact hi) hi')) h
    cases h' with
    | positive hm' _ _ =>
      exact absurd (hm _ (Nat.lt_add_of_pos_right (Nat.succ_pos n)) hm') (Nat.lt_irrefl _)
    | absent has hB =>
      obtain ⟨B', hB'⟩ := hB
      exact ⟨⟨.cons B' bs', by
        show Args.cons B bs = Args.cons (B'.rename x.skip) (bs'.rename x.skip)
        rw [← hbs]
        exact congrArg (Args.cons · bs) hB'⟩, has⟩

/-! ## Types With a Position

A type whose nesting has a position, where no declared type holds one, has a variable that occurs in
it and whose nesting has a position, so that a declared type is strictly positive in each of its
parameters whose argument has a nesting with a position, in an instance that is strictly positive in
the variables whose nestings have one. -/

/-- A variable of a scope extended by `n` variables is one of the scope, or one of the new
variables, at which a nesting lifted has no position. -/
theorem Nesting.liftN_cases : (n : Nat) → {Γ : Scope} → {e : Scope.Entry} →
    (z : Var (Γ.extend n) e) →
      (∃ x : Var Γ e, z = x.weakenN n) ∨
        ∀ {α : Type} (ν : Nesting α Γ), Nesting.liftN n @ν z = .plain
  | 0, _, _, z => .inl ⟨z, rfl⟩
  | n + 1, Γ, _, z => by
    rcases Nesting.liftN_cases n (Γ := .var :: Γ) z with ⟨x, rfl⟩ | h
    · cases x with
      | zero => exact .inr fun ν => Nesting.liftN_weakenN n (Nesting.lift @ν) .zero
      | succ x => exact .inl ⟨x, rfl⟩
    · exact .inr fun ν => h (Nesting.lift @ν)

theorem Nesting.exists_of_liftN :
    (n : Nat) → {Γ : Scope} → {ν : Nesting α Γ} → {e : Scope.Entry} → (z : Var (Γ.extend n) e) →
      Nesting.liftN n @ν z ≠ .plain → ∃ x : Var Γ e, z = x.weakenN n ∧ ν x ≠ .plain
  | 0, _, _, _, z, h => ⟨z, rfl, h⟩
  | n + 1, Γ, ν, _, z, h => by
    obtain ⟨y, rfl, hy⟩ :=
      Nesting.exists_of_liftN n (Γ := .var :: Γ) (ν := Nesting.lift (e := .var) @ν) z h
    cases y with
    | zero => exact absurd rfl hy
    | succ x => exact ⟨x, rfl, hy⟩

mutual

theorem Term.exists_of_nest :
    {Γ : Scope} → {ν : Nesting α Γ} → (A : Term k Γ) → A.nest (fun _ => none) @ν ≠ .plain →
      ∃ (e : Scope.Entry) (x : Var Γ e), ν x ≠ .plain ∧ ¬ A.Avoids x
  | _, _, .var x ts, h => ⟨_, x, h, Term.not_avoids_var x ts⟩
  | _, ν, .inst D qs ls ps as, h => by
    have h' : (as.nest (fun _ => none) @ν).all Nest.isPlain = false := by
      cases hall : (as.nest (fun _ => none) @ν).all Nest.isPlain with
      | false => rfl
      | true =>
        refine absurd (Nest.isPlain_iff.1 ?_) h
        rw [Term.nest, Nest.isPlain_ofArgs]
        exact hall
    obtain ⟨e, x, hx, hfree⟩ := InstanceArgs.exists_of_nest as h'
    refine ⟨e, x, hx, fun ⟨A', hA'⟩ => hfree ?_⟩
    cases A' with
    | inst D' qs' ls' ps' as' =>
      rw [Term.rename] at hA'
      obtain ⟨hΔ, -, -, -, -, has⟩ := Term.inst.inj hA'
      subst hΔ
      cases has
      exact ⟨as', rfl⟩
    | _ => simp [Term.rename] at hA'
  | _, _, .sort _, h => absurd rfl h
  | _, _, .const _ _ _ _, h => absurd rfl h
  | _, _, .ctor _ _ _ _ _ _ _, h => absurd rfl h
  | _, _, .recursor _ _ _ _ _ _ _ _ _ _ _ _, h => absurd rfl h
  | _, _, .obs _ _ _ _ _ _ _ _, h => absurd rfl h
  | _, _, .corec _ _ _ _ _ _ _ _ _, h => absurd rfl h

theorem InstanceArgs.exists_of_nest :
    {Γ Δ : Scope} → {ν : Nesting α Γ} → (as : InstanceArgs k Γ Δ) →
      (as.nest (fun _ => none) @ν).all Nest.isPlain = false →
      ∃ (e : Scope.Entry) (x : Var Γ e), ν x ≠ .plain ∧ ¬ as.Avoids x
  | _, _, _, .nil, h => nomatch h
  | _, _, ν, .snoc as B, h => by
    rw [InstanceArgs.nest, List.all_cons] at h
    cases hB : (B.nest (fun _ => none) (Nesting.liftN _ @ν)).isPlain with
    | false =>
      obtain ⟨e, z, hz, hfree⟩ := Term.exists_of_nest B fun hp => by
        rw [hp] at hB
        exact nomatch hB
      obtain ⟨x, rfl, hx⟩ := Nesting.exists_of_liftN _ z hz
      refine ⟨e, x, hx, fun ⟨as', has'⟩ => hfree ?_⟩
      cases as' with
      | snoc as'' B' =>
        rw [InstanceArgs.rename] at has'
        injection has' with _ _ _ _ hB'
        exact Term.Avoids.of_liftN _ ⟨B', hB'⟩
    | true =>
      rw [hB, Bool.true_and] at h
      obtain ⟨e, x, hx, hfree⟩ := InstanceArgs.exists_of_nest as h
      refine ⟨e, x, hx, fun ⟨as', has'⟩ => hfree ?_⟩
      cases as' with
      | snoc as'' B' =>
        rw [InstanceArgs.rename] at has'
        injection has' with _ _ _ has'' _
        exact ⟨as'', has''⟩

end

/-- A type has the same nesting at two nestings that differ at variables that do not occur in it,
where no declared type holds a position. -/
theorem Term.nest_eq_of_avoids {Γ : Scope} {ν ν' : Nesting α Γ} {A : Term k Γ}
    (h : ∀ {e : Scope.Entry} (x : Var Γ e), ν x = ν' x ∨ A.Avoids x) :
    A.nest (fun _ => none) @ν = A.nest (fun _ => none) @ν' :=
  Var.eq_of_each (F := fun _ => Nest α) (fun ν => A.nest (fun _ => none) @ν) (fun x => A.Avoids x)
    (fun x ν ν' ⟨A', hA'⟩ hν => by
      show A.nest _ @ν = A.nest _ @ν'
      rw [hA', Term.nest_rename _ x.skip (ν := fun y => ν (x.skip y)) (fun _ _ => rfl),
        Term.nest_rename _ x.skip (ν := fun y => ν (x.skip y))
          (fun _ y => (hν (x.skip y) (Var.skip_level_ne x y)).symm)]) h

/-- A type in which no variable whose nesting has a position occurs has no position. -/
theorem Term.nest_eq_plain_of_avoids {Γ : Scope} {ν : Nesting α Γ} {A : Term k Γ}
    (h : ∀ {e : Scope.Entry} (x : Var Γ e), ν x ≠ .plain → A.Avoids x) :
    A.nest (fun _ => none) @ν = .plain := by
  cases hp : (A.nest (fun _ => none) @ν).isPlain with
  | true => exact Nest.isPlain_iff.1 hp
  | false =>
    obtain ⟨e, x, hx, hfree⟩ := Term.exists_of_nest A fun h' => by
      rw [h'] at hp
      exact nomatch hp
    exact absurd (h x hx) hfree

theorem Args.Avoids.cons_inv {Γ : Scope} {e : Scope.Entry} {x : Var Γ e} {p : Parameter}
    {ps : List Parameter} {t : Term k Γ} {ts : Args k Γ ps}
    (h : (Args.cons (p := p) t ts).Avoids x) : t.Avoids x ∧ ts.Avoids x := by
  obtain ⟨ts', hts'⟩ := h
  cases ts' with
  | cons t' ts'' =>
    rw [Args.rename] at hts'
    injection hts' with _ _ _ ht hts
    exact ⟨⟨t', ht⟩, ⟨ts'', hts⟩⟩

/-- Arguments in which no variable whose nesting has a position occurs have no position. -/
theorem Args.nest_eq_plain_of_avoids {Γ : Scope} {ν : Nesting α Γ} :
    {ps : List Parameter} → {ts : Args k Γ ps} →
      (∀ {e : Scope.Entry} (x : Var Γ e), ν x ≠ .plain → ts.Avoids x) →
        ∀ n ∈ ts.nest (fun _ => none) @ν, n = .plain
  | [], .nil, _, _, hn => nomatch hn
  | _ :: _, .cons _ _, h, _, hn => by
    rcases List.mem_cons.1 hn with rfl | hn
    · exact Term.nest_eq_plain_of_avoids fun x hx => (h x hx).cons_inv.1
    · exact Args.nest_eq_plain_of_avoids (fun x hx => (h x hx).cons_inv.2) _ hn

/-- The arguments of the parameters that vary, in which no variable whose nesting has a position
occurs, give the parameters from a level on no position, when the uniform arguments give the
parameters from that level on none. -/
theorem InstanceArgs.nest_toSubst_withVarying {Γ : Scope} {ν : Nesting α Γ} (m : Nat) :
    {Δ : Scope} → {n : Nat} → (as : InstanceArgs k Γ Δ) →
      (bs : Args k Γ (List.replicate n ⟨.zero, .zero⟩)) →
      (∀ (e : Scope.Entry) (y : Var Δ e), m ≤ y.level →
        (as.toSubst y).nest (fun _ => none) (Nesting.liftN e.params.length @ν) = .plain) →
      (∀ (e : Scope.Entry) (x : Var Γ e), ν x ≠ .plain → bs.Avoids x) →
      ∀ (e : Scope.Entry) (y : Var (Δ.extend n) e), m ≤ y.level →
        ((as.withVarying bs).toSubst y).nest (fun _ => none)
          (Nesting.liftN e.params.length @ν) = .plain
  | _, 0, _, .nil, h, _, e, y, hy => h e y hy
  | Δ, n + 1, as, .cons B bs, h, hbs, e, y, hy =>
    InstanceArgs.nest_toSubst_withVarying m (Δ := .var :: Δ) (.snoc (e := .var) as B) bs
      (fun e' y' hy' => match y', hy' with
        | .zero, _ => Term.nest_eq_plain_of_avoids fun x hx => (hbs _ x hx).cons_inv.1
        | .succ y', hy' => h e' y' hy')
      (fun e x hx => (hbs e x hx).cons_inv.2) e y hy

theorem InstanceArgs.marks_of_nest {marks : Name → Nat → Prop} {head : Nat → Prop} {Γ : Scope}
    {ν : Nesting α Γ} :
    {Δ : Scope} → {as : InstanceArgs k Γ Δ} →
      (∀ (e : Scope.Entry) (x : Var Γ e), ν x ≠ .plain → InstanceArgs.Positive marks head x as) →
      ∀ {e' : Scope.Entry} (y : Var Δ e'),
        Nesting.ofArgs (as.nest (fun _ => none) @ν) y ≠ .plain → head y.level
  | _, .snoc as B, h, _, .zero, hy => by
    obtain ⟨e, z, hz, hfree⟩ := Term.exists_of_nest B hy
    obtain ⟨x, rfl, hx⟩ := Nesting.exists_of_liftN _ z hz
    cases h e x hx with
    | positive hm _ _ => exact hm
    | absent _ hB => exact absurd hB hfree
  | _, .snoc as B, h, _, .succ y, hy =>
    InstanceArgs.marks_of_nest (as := as)
      (fun e x hx => by
        cases h e x hx with
        | positive _ has _ => exact has
        | absent has _ => exact has) y hy

/-! ## Types That Hold No Type of a Block

A type that holds no type of a block, strictly positive in a variable below the types of the block
and the types that some marks hold, such as the declared types that have a map, is so below the
types that these marks hold only, since a type of the block itself would give it a position. -/

mutual

theorem Term.Positive.outOfBlock {decl : TypeDeclaration} {marks : Name → Nat → Prop} {Γ : Scope}
    {e : Scope.Entry} {x : Var Γ e}
    {Λ : Nesting Name Γ} (hΛ : ∀ (e : Scope.Entry) (y : Var Γ e), Λ y = .plain) :
    {A : Term k Γ} → Term.Positive (fun D i => decl.Positive D i ∨ marks D i) x A →
      A.nest (Nest.marks decl.names id) @Λ = .plain →
        Term.Positive marks x A
  | _, .absent h, _ => .absent h
  | _, .var h, _ => .var h
  | .inst D _ _ _ _, .inst h, hA => by
    rw [Term.nest] at hA
    by_cases hD : D ∈ decl.names
    · simp only [Nest.marks, hD, ite_true] at hA
      exact nomatch hA
    · simp only [Nest.marks, hD, ite_false] at hA
      exact .inst (InstanceArgs.Positive.outOfBlock hΛ
        (fun _ hm => hm.resolve_left fun hm => hD hm.mem_names) h (Nest.all_isPlain_of_ofArgs hA))
termination_by structural _ h _ => h

theorem InstanceArgs.Positive.outOfBlock {decl : TypeDeclaration} {marks : Name → Nat → Prop}
    {Γ : Scope} {e : Scope.Entry} {x : Var Γ e}
    {Λ : Nesting Name Γ} (hΛ : ∀ (e : Scope.Entry) (y : Var Γ e), Λ y = .plain)
    {head head' : Nat → Prop} (hh : ∀ i, head i → head' i) :
    {Δ : Scope} → {as : InstanceArgs k Γ Δ} →
      InstanceArgs.Positive (fun D i => decl.Positive D i ∨ marks D i) head x as →
      (as.nest (Nest.marks decl.names id) @Λ).all Nest.isPlain = true →
        InstanceArgs.Positive marks head' x as
  | _, _, .nil, _ => .nil
  | _, _, .positive hm has hB, h => by
    rw [InstanceArgs.nest, List.all_cons, Bool.and_eq_true] at h
    refine .positive (hh _ hm)
      (InstanceArgs.Positive.outOfBlock hΛ hh has h.2)
      (Term.Positive.outOfBlock (Nesting.liftN_plain _ hΛ) hB (Nest.isPlain_iff.1 h.1))
  | _, _, .absent has hB, h => by
    rw [InstanceArgs.nest, List.all_cons, Bool.and_eq_true] at h
    exact .absent (InstanceArgs.Positive.outOfBlock hΛ hh has h.2) hB
termination_by structural _ _ h _ => h

end

end Sic.Core
