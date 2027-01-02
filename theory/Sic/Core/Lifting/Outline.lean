module

public import Sic.Core.Lifting

/-!
# Outlines of Types

This module defines the outline of a type, what its lifting reads of it: a variable or an instance
of a declared type, at the outlines of its arguments, and nothing of any other type or term.
Two instances of a type that differ in their qualities, their levels and their grades alone have the
same outline, so that the hypotheses of the existence of the liftings are stated on the outlines.

A declaration of RFC 36 is one expression over its sort and grade variables, whose instances have
the same variables and the same declared types at the same places.
The representation of the declarations gives the types of a declaration apart at each instance, so
that the equality of the outlines of a type at two instances states that this type has the same
variables and the same declared types at the same places at both.
With de Bruijn indices, the outline of a variable has its level, and that of an instance the scope
of the parameters of its type.

ADE have no declared types, and no liftings.
-/

@[expose] public section

namespace Sic.Core

variable {k : Nat} {α : Type}

/-! ## Outlines -/

/-- What the lifting of a type reads of it: a variable, by its level, or an instance of a declared
type, with the outlines of its arguments, or neither.
The qualities, the levels and the grades of an instance are given by their numbers alone, which
leaves the shape of the type. -/
inductive Outline where
  /-- The variable of the level `level`, at arguments of the outlines `ts`. -/
  | var (level : Nat) (ts : List Outline)
  /-- An instance of the type `D` over the scope `Δ`, at arguments of the outlines `as`, the last
  one first. -/
  | inst (D : Name) (sorts levels grades : Nat) (Δ : Scope) (as : List Outline)
  /-- Any other type or term. -/
  | other

mutual

/-- The outline of the type `A`. -/
def Term.outline {Γ : Scope} : Term k Γ → Outline
  | .var x ts => .var x.level ts.outline
  | .inst (Δ := Δ) D qs ls ps as => .inst D qs.length ls.length ps.length Δ as.outline
  | _ => .other

/-- The outlines of the arguments `t̄` of a variable, in order. -/
def Args.outline {Γ : Scope} {ps : List Parameter} : Args k Γ ps → List Outline
  | .nil => []
  | .cons t ts => t.outline :: ts.outline

/-- The outlines of the arguments `ā` of an instance, the last one first. -/
def InstanceArgs.outline {Γ Δ : Scope} : InstanceArgs k Γ Δ → List Outline
  | .nil => []
  | .snoc as B => B.outline :: as.outline

end

/-- The outlines of the results of the destructors `d̄`, in order. -/
def Destructors.outline : {Γ : Scope} → {ns : List Name} → Destructors k Γ ns → List Outline
  | _, _, .nil => []
  | _, _, .cons _ _ _ _ _ B _ _ ds => B.outline :: ds.outline

/-- The numbers of arguments of the destructors `d̄`, in order. -/
def Destructors.arities : {Γ : Scope} → {ns : List Name} → Destructors k Γ ns → List Nat
  | _, _, .nil => []
  | _, _, .cons (ps := ps) _ _ _ _ _ _ _ _ ds => ps.length :: ds.arities

theorem InstanceArgs.length_outline : {Γ Δ : Scope} → (as : InstanceArgs k Γ Δ) →
    as.outline.length = Δ.length
  | _, _, .nil => rfl
  | _, _, .snoc as _ => congrArg (· + 1) as.length_outline

/-- The outlines of uniform arguments followed by arguments that vary are those of the latter, the
last one first, followed by those of the former. -/
theorem InstanceArgs.outline_withVarying {Γ : Scope} : {n : Nat} → {Δ : Scope} →
    (as : InstanceArgs k Γ Δ) → (bs : Args k Γ (List.replicate n ⟨.zero, .zero⟩)) →
      (as.withVarying bs).outline = bs.outline.reverse ++ as.outline
  | 0, _, _, .nil => rfl
  | n + 1, Δ, as, .cons B bs => by
    show (InstanceArgs.withVarying (Δ := .var :: Δ) (n := n) (.snoc (e := .var) as B) bs).outline
      = _
    rw [InstanceArgs.outline_withVarying (Δ := .var :: Δ) (.snoc (e := .var) as B) bs]
    simp only [Args.outline, InstanceArgs.outline, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    rfl

/-- The outlines of the arguments of an instance are those of the arguments that vary, the last one
first, followed by those of the uniform ones. -/
theorem InstanceArgs.outline_uniform {Γ : Scope} (n : Nat) {Δ : Scope}
    (as : InstanceArgs k Γ (Δ.extend n)) :
    as.outline = (as.varying n).outline.reverse ++ (as.uniform n).outline := by
  conv => lhs; rw [← InstanceArgs.withVarying_split n as]
  exact InstanceArgs.outline_withVarying _ _

theorem Args.length_outline {Γ : Scope} : {ps : List Parameter} → (ts : Args k Γ ps) →
    ts.outline.length = ps.length
  | [], .nil => rfl
  | _ :: _, .cons _ ts => congrArg (· + 1) ts.length_outline

theorem Args.outline_snoc {Γ : Scope} {p : Parameter} : {ps : List Parameter} →
    (ts : Args k Γ ps) → (t : Term k Γ) → (ts.snoc (p := p) t).outline = ts.outline ++ [t.outline]
  | [], .nil, _ => rfl
  | _ :: _, .cons _ ts, t => congrArg (_ :: ·) (Args.outline_snoc ts t)

theorem Args.outline_snocVarying {Γ : Scope} : {n : Nat} →
    (bs : Args k Γ (List.replicate n ⟨.zero, .zero⟩)) → (t : Term k Γ) →
      (bs.snocVarying t).outline = bs.outline ++ [t.outline]
  | 0, .nil, _ => rfl
  | _ + 1, .cons _ bs, t => congrArg (_ :: ·) (Args.outline_snocVarying bs t)

/-- Instances of the same outlines have uniform arguments of the same outlines, and arguments that
vary too. -/
theorem InstanceArgs.outline_split {k' : Nat} {Γ Γ' Δ : Scope} (n : Nat)
    {as : InstanceArgs k Γ (Δ.extend n)} {bs : InstanceArgs k' Γ' (Δ.extend n)}
    (h : as.outline = bs.outline) :
    (as.uniform n).outline = (bs.uniform n).outline ∧
      (as.varying n).outline = (bs.varying n).outline := by
  rw [InstanceArgs.outline_uniform n as, InstanceArgs.outline_uniform n bs] at h
  obtain ⟨h₁, h₂⟩ := List.append_inj h (by simp [Args.length_outline])
  exact ⟨h₂, List.reverse_inj.1 h₁⟩

theorem Term.outline_cast {Γ Γ' : Scope} (h : Γ = Γ') (A : Term k Γ) :
    (h ▸ A : Term k Γ').outline = A.outline := by
  subst h
  rfl

theorem Term.outline_cast_extend {Γ : Scope} {n m : Nat} (h : n = m) (A : Term k (Γ.extend n)) :
    (h ▸ A : Term k (Γ.extend m)).outline = A.outline := by
  subst h
  rfl

/-! ## Positions

An outline has a position at an instance of a type of a block, whose types are named `names`, and at
a variable whose level satisfies `p`, below the arguments of the instances of the other types. -/

mutual

/-- The outline has no position. -/
def Outline.isPlain (names : List Name) (p : Nat → Bool) : Outline → Bool
  | .var l _ => !p l
  | .inst D _ _ _ _ as => !decide (D ∈ names) && Outline.allPlain names p as
  | .other => true

/-- None of the outlines has a position. -/
def Outline.allPlain (names : List Name) (p : Nat → Bool) : List Outline → Bool
  | [] => true
  | o :: os => o.isPlain names p && Outline.allPlain names p os

end

/-- The positions of the parameters of an instance whose arguments, of the outlines `os`, the last
one first, have a position, in order. -/
def Outline.positions (names : List Name) (p : Nat → Bool) : List Outline → List Nat
  | [] => []
  | o :: os =>
    if o.isPlain names p then Outline.positions names p os
    else Outline.positions names p os ++ [os.length]

theorem Outline.allPlain_iff {names : List Name} {p : Nat → Bool} :
    {os : List Outline} →
      (Outline.allPlain names p os = true ↔ ∀ o ∈ os, o.isPlain names p = true)
  | [] => by simp [Outline.allPlain]
  | o :: os => by
    rw [Outline.allPlain, Bool.and_eq_true, Outline.allPlain_iff, List.forall_mem_cons]

theorem Outline.allPlain_append {names : List Name} {p : Nat → Bool} {os₂ : List Outline} :
    {os₁ : List Outline} → Outline.allPlain names p (os₁ ++ os₂) =
      (Outline.allPlain names p os₁ && Outline.allPlain names p os₂)
  | [] => rfl
  | o :: os₁ => by
    simp only [List.cons_append, Outline.allPlain, Outline.allPlain_append (os₁ := os₁),
      Bool.and_assoc]

theorem Outline.allPlain_reverse {names : List Name} {p : Nat → Bool} (os : List Outline) :
    Outline.allPlain names p os.reverse = Outline.allPlain names p os :=
  Bool.eq_iff_iff.2 (by simp only [Outline.allPlain_iff, List.mem_reverse])

theorem Outline.positions_eq_nil {names : List Name} {p : Nat → Bool} :
    {os : List Outline} →
      (Outline.positions names p os = [] ↔ Outline.allPlain names p os = true)
  | [] => by simp [Outline.positions, Outline.allPlain]
  | o :: os => by
    rw [Outline.positions, Outline.allPlain]
    cases o.isPlain names p <;> simp [Outline.positions_eq_nil]

theorem Outline.positions_append {names : List Name} {p : Nat → Bool} {os₂ : List Outline} :
    {os₁ : List Outline} → Outline.allPlain names p os₁ = true →
      Outline.positions names p (os₁ ++ os₂) = Outline.positions names p os₂
  | [], _ => rfl
  | o :: os, h => by
    rw [Outline.allPlain, Bool.and_eq_true] at h
    rw [List.cons_append, Outline.positions, ite_eq_left h.1]
    exact Outline.positions_append h.2

mutual

/-- An outline has no position when it has none in the types of the block, and none in the
parameters. -/
theorem Outline.isPlain_split (names : List Name) (p : Nat → Bool) : (o : Outline) →
    o.isPlain names p = (o.isPlain names (fun _ => false) && o.isPlain [] p)
  | .var _ _ => by simp [Outline.isPlain]
  | .inst D _ _ _ _ as => by
    simp only [Outline.isPlain]
    rw [Outline.allPlain_split names p as]
    cases decide (D ∈ names) <;> simp
  | .other => rfl

theorem Outline.allPlain_split (names : List Name) (p : Nat → Bool) : (os : List Outline) →
    Outline.allPlain names p os =
      (Outline.allPlain names (fun _ => false) os && Outline.allPlain [] p os)
  | [] => rfl
  | o :: os => by
    simp only [Outline.allPlain]
    rw [Outline.isPlain_split names p o, Outline.allPlain_split names p os]
    cases o.isPlain names (fun _ => false) <;> cases o.isPlain [] p <;>
      cases Outline.allPlain names (fun _ => false) os <;> rfl

end

theorem Outline.isPlain_left {names : List Name} {p : Nat → Bool} {o : Outline}
    (h : o.isPlain names p = true) : o.isPlain names (fun _ => false) = true ∧
      o.isPlain [] p = true := by
  rwa [Outline.isPlain_split, Bool.and_eq_true] at h

theorem Outline.isPlain_eq_and {names : List Name} {p : Nat → Bool} {o : Outline}
    (h : o.isPlain names p = false) :
    o.isPlain names (fun _ => false) = false ∨ o.isPlain [] p = false := by
  rw [Outline.isPlain_split] at h
  cases h₁ : o.isPlain names (fun _ => false) with
  | false => exact .inl rfl
  | true => rw [h₁] at h; exact .inr h

mutual

/-- An outline without position at the levels that satisfy `q` has none at fewer levels. -/
theorem Outline.isPlain_mono {names : List Name} {p q : Nat → Bool}
    (h : ∀ l, p l = true → q l = true) : (o : Outline) → o.isPlain names q = true →
      o.isPlain names p = true
  | .var l _, ho => by
    simp only [Outline.isPlain, Bool.not_eq_true'] at ho ⊢
    exact Bool.eq_false_iff.2 fun hp => Bool.eq_false_iff.1 ho (h l hp)
  | .inst _ _ _ _ _ as, ho => by
    simp only [Outline.isPlain, Bool.and_eq_true] at ho ⊢
    exact ⟨ho.1, Outline.allPlain_mono h as ho.2⟩
  | .other, _ => rfl

theorem Outline.allPlain_mono {names : List Name} {p q : Nat → Bool}
    (h : ∀ l, p l = true → q l = true) : (os : List Outline) →
      Outline.allPlain names q os = true → Outline.allPlain names p os = true
  | [], _ => rfl
  | o :: os, ho => by
    simp only [Outline.allPlain, Bool.and_eq_true] at ho ⊢
    exact ⟨Outline.isPlain_mono h o ho.1, Outline.allPlain_mono h os ho.2⟩

end

/-- The outline of one of the `n` last arguments of an instance is that of the argument of a
variable among the `n` last ones. -/
theorem InstanceArgs.exists_outline {Γ : Scope} : {Δ : Scope} → (as : InstanceArgs k Γ Δ) →
    {n : Nat} → {o : Outline} → o ∈ as.outline.take n →
      ∃ (e : Scope.Entry) (y : Var Δ e), (as.toSubst y).outline = o ∧ Δ.length ≤ y.level + n
  | _, .nil, _, _, h => by simp [InstanceArgs.outline] at h
  | _, .snoc _ _, 0, _, h => by simp at h
  | _ :: Δ, .snoc as B, n + 1, o, h => by
    rw [InstanceArgs.outline, List.take_succ_cons] at h
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨_, .zero, rfl, by
        show Δ.length + 1 ≤ Δ.length + (n + 1)
        omega⟩
    · obtain ⟨e, y, hy, hl⟩ := as.exists_outline h
      exact ⟨e, .succ y, hy, by
        show Δ.length + 1 ≤ y.level + (n + 1)
        omega⟩

/-- A position of the parameters of an instance is that of a parameter whose argument has one. -/
theorem InstanceArgs.exists_of_mem_positions {names : List Name} {p : Nat → Bool} {Γ : Scope}
    {i : Nat} : {Δ : Scope} → (as : InstanceArgs k Γ Δ) →
      i ∈ Outline.positions names p as.outline →
        ∃ (e : Scope.Entry) (y : Var Δ e), y.level = i ∧
          (as.toSubst y).outline.isPlain names p = false
  | _, .nil, h => nomatch h
  | _ :: Δ, .snoc as B, h => by
    have hsucc : i ∈ Outline.positions names p as.outline → ∃ (e : Scope.Entry)
        (y : Var (_ :: Δ) e), y.level = i ∧
          ((InstanceArgs.snoc as B).toSubst y).outline.isPlain names p = false := fun h =>
      let ⟨e, y, hy, hp⟩ := InstanceArgs.exists_of_mem_positions as h
      ⟨e, .succ y, hy, hp⟩
    rw [InstanceArgs.outline, Outline.positions] at h
    split at h
    · exact hsucc h
    · next hp =>
      rcases List.mem_append.1 h with h | h
      · exact hsucc h
      · cases List.mem_singleton.1 h
        exact ⟨_, .zero, as.length_outline.symm, Bool.eq_false_iff.2 hp⟩

/-! ## Nestings

The nesting of a type has a position exactly when its outline has one, where the nestings of the
variables have one at the levels that satisfy `p`. -/

/-- The nestings `Λ` of the variables of a scope have a position at the levels that satisfy `p`,
which are levels of the scope. -/
structure Nesting.At {Γ : Scope} (Λ : Nesting α Γ) (p : Nat → Bool) : Prop where
  /-- A variable has a position when its level satisfies `p`. -/
  isPlain : ∀ {e : Scope.Entry} (x : Var Γ e), (Λ x).isPlain = !p x.level
  /-- The levels are those of variables of the scope. -/
  lt : ∀ l, p l = true → l < Γ.length

theorem Nesting.At.lift {Γ : Scope} {Λ : Nesting α Γ} {p : Nat → Bool} (h : Nesting.At @Λ p)
    {e : Scope.Entry} : Nesting.At (Nesting.lift (e := e) @Λ) p where
  isPlain := fun x => match x with
    | .zero => by
      show true = !p Γ.length
      cases hp : p Γ.length with
      | false => rfl
      | true => exact absurd (h.lt _ hp) (Nat.lt_irrefl _)
    | .succ x => h.isPlain x
  lt := fun l hl => Nat.lt_succ_of_lt (h.lt l hl)

theorem Nesting.At.liftN : (n : Nat) → {Γ : Scope} → {Λ : Nesting α Γ} → {p : Nat → Bool} →
    Nesting.At @Λ p → Nesting.At (Nesting.liftN n @Λ) p
  | 0, _, _, _, h => h
  | n + 1, Γ, _, _, h => Nesting.At.liftN n (Γ := .var :: Γ) h.lift

theorem Nesting.At.plain {Γ : Scope} : Nesting.At (α := α) (Γ := Γ) Nesting.plain fun _ => false :=
  ⟨fun _ => rfl, nofun⟩

theorem Nesting.map_ofPositive {β : Type} (b : β) (p : Nat → Bool) {Γ : Scope} {e : Scope.Entry}
    (x : Var Γ e) :
    Nesting.map (fun _ => b) (Nesting.ofPositive p) x =
      if p x.level then .direct b else .plain := by
  show Nest.map _ (if p x.level then _ else _) = _
  cases p x.level <;> rfl

theorem Nesting.At.ofPositive {p : Nat → Bool} {Γ : Scope}
    (h : ∀ l, p l = true → l < Γ.length) :
    Nesting.At (Γ := Γ) (Nesting.map (fun _ => ()) (Nesting.ofPositive p)) p where
  isPlain := fun x => by
    rw [Nesting.map_ofPositive]
    cases p x.level <;> rfl
  lt := h

mutual

theorem Term.isPlain_nest {mark : Name → Option α} {names : List Name}
    (hm : ∀ D, mark D = none ↔ D ∉ names) {p : Nat → Bool} :
    {Γ : Scope} → {Λ : Nesting α Γ} → Nesting.At @Λ p → (A : Term k Γ) →
      (A.nest mark @Λ).isPlain = A.outline.isPlain names p
  | _, _, h, .var x _ => by
    simp only [Term.nest, Term.outline, Outline.isPlain]
    exact h.isPlain x
  | _, _, h, .inst D _ _ _ as => by
    simp only [Term.nest, Term.outline, Outline.isPlain]
    cases hD : mark D with
    | none =>
      rw [decide_eq_false ((hm D).1 hD), Nest.isPlain_ofArgs, InstanceArgs.all_isPlain_nest hm h as]
      rfl
    | some _ =>
      have : D ∈ names := Decidable.byContradiction fun h => by
        rw [(hm D).2 h] at hD; exact nomatch hD
      rw [decide_eq_true this]
      rfl
  | _, _, _, .sort _ | _, _, _, .const .. | _, _, _, .ctor .. | _, _, _, .recursor ..
  | _, _, _, .obs .. | _, _, _, .corec .. | _, _, _, .equality .. | _, _, _, .refl ..
  | _, _, _, .transp .. | _, _, _, .propExt .. | _, _, _, .proj .. | _, _, _, .coind .. => by
    simp only [Term.nest, Term.outline, Outline.isPlain, Nest.isPlain]

theorem InstanceArgs.all_isPlain_nest {mark : Name → Option α} {names : List Name}
    (hm : ∀ D, mark D = none ↔ D ∉ names) {p : Nat → Bool} :
    {Γ Δ : Scope} → {Λ : Nesting α Γ} → Nesting.At @Λ p → (as : InstanceArgs k Γ Δ) →
      (as.nest mark @Λ).all Nest.isPlain = Outline.allPlain names p as.outline
  | _, _, _, _, .nil => by
    simp only [InstanceArgs.nest, InstanceArgs.outline, Outline.allPlain, List.all_nil]
  | _, _, _, h, .snoc as B => by
    simp only [InstanceArgs.nest, InstanceArgs.outline, Outline.allPlain, List.all_cons]
    rw [Term.isPlain_nest hm (h.liftN _) B, InstanceArgs.all_isPlain_nest hm h as]

end

theorem Args.all_isPlain_nest {mark : Name → Option α} {names : List Name}
    (hm : ∀ D, mark D = none ↔ D ∉ names) {p : Nat → Bool} {Γ : Scope} {Λ : Nesting α Γ}
    (h : Nesting.At @Λ p) : {ps : List Parameter} → (ts : Args k Γ ps) →
      (ts.nest mark @Λ).all Nest.isPlain = Outline.allPlain names p ts.outline
  | _, .nil => by simp only [Args.nest, Args.outline, Outline.allPlain, List.all_nil]
  | _, .cons t ts => by
    simp only [Args.nest, Args.outline, Outline.allPlain, List.all_cons]
    rw [Term.isPlain_nest hm h t, Args.all_isPlain_nest hm h ts]

theorem Nest.marks_eq_none_iff {names : List Name} {f : Name → α} (D : Name) :
    Nest.marks names f D = none ↔ D ∉ names := by
  unfold Nest.marks
  split <;> simp [*]

theorem Term.isPlain_blockNest {Γ : Scope} (names : List Name) (A : Term k Γ) :
    (A.blockNest names).isPlain = A.outline.isPlain names fun _ => false :=
  Term.isPlain_nest Nest.marks_eq_none_iff .plain A

/-- The outlines of the results of destructors that hold no type of the block have no position. -/
theorem Destructors.Plain.outline {names : List Name} : {Γ : Scope} → {ns : List Name} →
    {ds : Destructors k Γ ns} → ds.Plain names →
      Outline.allPlain names (fun _ => false) ds.outline = true
  | _, _, .nil, _ => rfl
  | _, _, .cons _ _ _ _ _ B _ _ ds, h => by
    simp only [Destructors.outline, Outline.allPlain, Bool.and_eq_true]
    refine ⟨?_, Destructors.Plain.outline fun ν hν => h ν (.tail _ hν)⟩
    rw [← Term.isPlain_blockNest, Nest.isPlain_iff]
    exact h _ (.head _)

mutual

/-- The nesting of a type whose outline this is, where no variable has a position. -/
def Outline.nest (mark : Name → Option α) : Outline → Nest α
  | .var _ _ => .plain
  | .inst D _ _ _ _ as =>
    match mark D with
    | some a => .direct a
    | none => Nest.ofArgs (Outline.nestAll mark as)
  | .other => .plain

/-- The nestings of types of these outlines. -/
def Outline.nestAll (mark : Name → Option α) : List Outline → List (Nest α)
  | [] => []
  | o :: os => o.nest mark :: Outline.nestAll mark os

end

mutual

theorem Term.nest_outline (mark : Name → Option α) : {Γ : Scope} → (A : Term k Γ) →
    A.nest mark Nesting.plain = A.outline.nest mark
  | _, .var .. => by
    rw [Term.nest, Term.outline, Outline.nest]
    rfl
  | _, .inst _ _ _ _ as => by
    rw [Term.nest, Term.outline, Outline.nest, InstanceArgs.nest_outline mark as]
    rfl
  | _, .sort _ | _, .const .. | _, .ctor .. | _, .recursor .. | _, .obs .. | _, .corec ..
  | _, .equality .. | _, .refl .. | _, .transp .. | _, .propExt .. | _, .proj ..
  | _, .coind .. => by simp only [Term.nest, Term.outline, Outline.nest]

theorem InstanceArgs.nest_outline (mark : Name → Option α) : {Γ Δ : Scope} →
    (as : InstanceArgs k Γ Δ) → as.nest mark Nesting.plain = Outline.nestAll mark as.outline
  | _, _, .nil => rfl
  | _, _, .snoc as B => by
    rw [InstanceArgs.nest, Nesting.liftN_plain_eq, InstanceArgs.outline, Outline.nestAll,
      Term.nest_outline mark B, InstanceArgs.nest_outline mark as]

end

/-- Types of the same outline have the same nesting in a block. -/
theorem Term.blockNest_eq_of_outline {k' : Nat} {Γ Γ' : Scope} (names : List Name) {A : Term k Γ}
    {B : Term k' Γ'} (h : A.outline = B.outline) : A.blockNest names = B.blockNest names := by
  rw [Term.blockNest, Term.blockNest, Term.nest_outline, Term.nest_outline, h]

/-! ## Levels

An instantiation of the level variables keeps the outlines. -/

mutual

theorem Term.outline_substLevels {k' : Nat} (L : Fin k → Level k') :
    {Γ : Scope} → (A : Term k Γ) → (A.substLevels L).outline = A.outline
  | _, .var _ ts => by
    simp only [Term.substLevels, Term.outline, Args.outline_substLevels L ts]
  | _, .inst _ _ _ _ as => by
    simp only [Term.substLevels, Term.outline, InstanceArgs.outline_substLevels L as,
      List.length_map]
  | _, .sort _ | _, .const .. | _, .ctor .. | _, .recursor .. | _, .obs .. | _, .corec ..
  | _, .equality .. | _, .refl .. | _, .transp .. | _, .propExt .. | _, .proj ..
  | _, .coind .. => by simp only [Term.substLevels, Term.outline]

theorem Args.outline_substLevels {k' : Nat} (L : Fin k → Level k') :
    {Γ : Scope} → {ps : List Parameter} → (ts : Args k Γ ps) →
      (ts.substLevels L).outline = ts.outline
  | _, _, .nil => rfl
  | _, _, .cons t ts => by
    simp only [Args.substLevels, Args.outline, Term.outline_substLevels L t,
      Args.outline_substLevels L ts]

theorem InstanceArgs.outline_substLevels {k' : Nat} (L : Fin k → Level k') :
    {Γ Δ : Scope} → (as : InstanceArgs k Γ Δ) → (as.substLevels L).outline = as.outline
  | _, _, .nil => rfl
  | _, _, .snoc as B => by
    simp only [InstanceArgs.substLevels, InstanceArgs.outline, Term.outline_substLevels L B,
      InstanceArgs.outline_substLevels L as]

end

theorem Destructors.outline_substLevels {k' : Nat} (L : Fin k → Level k') :
    {Γ : Scope} → {ns : List Name} → (ds : Destructors k Γ ns) →
      (ds.substLevels L).outline = ds.outline
  | _, _, .nil => rfl
  | _, _, .cons _ _ _ _ _ B _ _ ds => by
    simp only [Destructors.substLevels, Destructors.outline, Term.outline_substLevels L B,
      Destructors.outline_substLevels L ds]

theorem Destructors.arities_substLevels {k' : Nat} (L : Fin k → Level k') :
    {Γ : Scope} → {ns : List Name} → (ds : Destructors k Γ ns) →
      (ds.substLevels L).arities = ds.arities
  | _, _, .nil => rfl
  | _, _, .cons .. => congrArg (_ :: ·) (Destructors.arities_substLevels L _)

end Sic.Core
