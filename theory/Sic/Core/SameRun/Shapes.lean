module

public import Sic.Core.SameRun
import Sic.Core.SameRun.Correspondence

/-!
# Correspondence of the Recursive Results

This module proves that the two erasures give a field of a constructor recursive results that
correspond: the shapes that they read from the signature are equal up to what the results that are
the recursor itself hold, the skeleton of their motive in the first language, and its only case in
the second.
The factors and the requirements that they read from these shapes are therefore equal.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading Sic.Math

/-! ## Shapes -/

/-- What two types lifted give their recursive results corresponds: the shapes correspond, and the
factors and the ownerships are the same. -/
def Shape.Motive.Corresponds (P : Skeletal.Skeleton → Option Nat → Prop)
    (μ : Skeletal.Shape.Motive) (μ' : Shape.Motive) : Prop :=
  Shape.Next.Corresponds P μ.next μ'.next ∧ μ.factor = μ'.factor ∧ μ.ownership = μ'.ownership

/-- Two parameters that are lifted are at the same position, and their motives correspond. -/
def Shape.Motive.AtCorresponds (P : Skeletal.Skeleton → Option Nat → Prop)
    (x : Nat × Skeletal.Shape.Motive) (x' : Nat × Shape.Motive) : Prop :=
  x.1 = x'.1 ∧ Shape.Motive.Corresponds P x.2 x'.2

/-- The shapes of the liftings that two lookups give correspond, with the same factors, when those
of their parameters do. -/
def Shape.Lookup.Corresponds (P : Skeletal.Skeleton → Option Nat → Prop)
    (l : Skeletal.Shape.Lookup) (l' : Shape.Lookup) : Prop :=
  ∀ D qs ps ms ms', List.Pointwise (Shape.Motive.AtCorresponds P) ms ms' →
    Option.Rel (fun x x' => Shape.Corresponds P x.1 x'.1 ∧ x.2 = x'.2) (l D qs ps ms)
      (l' D qs ps ms')

/-- The shapes of the variables lifted correspond. -/
def Nesting.Corresponds (P : Skeletal.Skeleton → Option Nat → Prop) {Γ : Scope}
    (Λ : Nesting Skeletal.Shape.Motive Γ) (Λ' : Nesting Shape.Motive Γ) : Prop :=
  ∀ {e : Scope.Entry} (x : Var Γ e),
    Option.Rel (Shape.Motive.Corresponds P) (Skeletal.Nest.motive (Λ x)) (Nest.motive (Λ' x))

/-- The shapes of the types of a block correspond. -/
abbrev Shape.BlockCorresponds (P : Skeletal.Skeleton → Option Nat → Prop)
    (b : Name → Option Skeletal.Shape.Motive) (b' : Name → Option Shape.Motive) : Prop :=
  ∀ D, Option.Rel (Shape.Motive.Corresponds P) (b D) (b' D)

theorem Nesting.Corresponds.plain {P : Skeletal.Skeleton → Option Nat → Prop} {Γ : Scope} :
    Nesting.Corresponds P (Γ := Γ) Nesting.plain Nesting.plain :=
  fun _ => .none

theorem Nesting.Corresponds.lift {P : Skeletal.Skeleton → Option Nat → Prop} {Γ : Scope}
    {e : Scope.Entry} {Λ : Nesting Skeletal.Shape.Motive Γ} {Λ' : Nesting Shape.Motive Γ}
    (h : Nesting.Corresponds P Λ Λ') :
    Nesting.Corresponds P (Nesting.lift (e := e) Λ) (Nesting.lift Λ')
  | _, .zero => .none
  | _, .succ x => h x

theorem Nesting.Corresponds.liftN {P : Skeletal.Skeleton → Option Nat → Prop} :
    (n : Nat) → {Γ : Scope} → {Λ : Nesting Skeletal.Shape.Motive Γ} →
      {Λ' : Nesting Shape.Motive Γ} → Nesting.Corresponds P Λ Λ' →
      Nesting.Corresponds P (Nesting.liftN n Λ) (Nesting.liftN n Λ')
  | 0, _, _, _, h => h
  | n + 1, _, _, _, h => Nesting.Corresponds.liftN n h.lift

theorem Shape.motivesTop_eq {P : Skeletal.Skeleton → Option Nat → Prop}
    {ms : List (Nat × Skeletal.Shape.Motive)} {ms' : List (Nat × Shape.Motive)}
    (h : List.Pointwise (Shape.Motive.AtCorresponds P) ms ms') :
    Skeletal.Shape.motivesTop ms = Shape.motivesTop ms' := by
  induction h with
  | nil => rfl
  | cons h _ ih =>
    simp only [Skeletal.Shape.motivesTop, Shape.motivesTop, List.all_cons, h.2.1.isOpen] at ih ⊢
    rw [ih]

/-- The shape of an instance of a type at the shapes of its arguments that are lifted. -/
theorem Shape.instance_corresponds {P : Skeletal.Skeleton → Option Nat → Prop}
    {l : Skeletal.Shape.Lookup} {l' : Shape.Lookup} (hl : Shape.Lookup.Corresponds P l l')
    (D : Name) (qs : List Quality) (ps : List Grade)
    {ms : Option (List (Nat × Skeletal.Shape.Motive))} {ms' : Option (List (Nat × Shape.Motive))}
    (h : Option.Rel (List.Pointwise (Shape.Motive.AtCorresponds P)) ms ms') :
    Option.Rel (Shape.Motive.Corresponds P)
      (match (generalizing := false) ms with
        | some (m :: ms) => (l D qs ps (m :: ms)).map fun σ =>
            ⟨.lifting (Skeletal.Shape.motivesTop (m :: ms)) σ.1, σ.2, .linearLinear⟩
        | _ => none)
      (match (generalizing := false) ms' with
        | some (m :: ms) => (l' D qs ps (m :: ms)).map fun σ =>
            ⟨.lifting (Shape.motivesTop (m :: ms)) σ.1, σ.2, .linearLinear⟩
        | _ => none) := by
  cases h with
  | none => exact .none
  | some h =>
    cases h with
    | nil => exact .none
    | cons h hs =>
      have h' := hl D qs ps _ _ (.cons h hs)
      simp only
      revert h'
      generalize l D qs ps _ = x
      generalize l' D qs ps _ = x'
      intro h'
      cases h' with
      | none => exact .none
      | some h' =>
        refine .some ⟨?_, h'.2, rfl⟩
        rw [Shape.motivesTop_eq (.cons h hs)]
        exact .lifting h'.1

mutual

theorem Term.shape_corresponds {P : Skeletal.Skeleton → Option Nat → Prop} {k : Nat}
    {v : Lifting.Variables} {l : Skeletal.Shape.Lookup} {l' : Shape.Lookup}
    (hl : Shape.Lookup.Corresponds P l l') {b : Name → Option Skeletal.Shape.Motive}
    {b' : Name → Option Shape.Motive} (hb : Shape.BlockCorresponds P b b') {Γ : Scope}
    {Λ : Nesting Skeletal.Shape.Motive Γ} {Λ' : Nesting Shape.Motive Γ}
    (hΛ : Nesting.Corresponds P Λ Λ') (ν : Nest Name) :
    (A : Term k Γ) → Option.Rel (Shape.Motive.Corresponds P) (Skeletal.Term.shape v l b Λ ν A)
      (Term.shape v l' b' Λ' ν A)
  | .var x _ => hΛ x
  | .inst D qs _ ps as => by
    simp only [Skeletal.Term.shape, Term.shape]
    cases ν with
    | direct E => exact hb E
    | plain | inst _ =>
      exact Shape.instance_corresponds hl D qs ps
        (InstanceArgs.shapes_corresponds hl hb hΛ _ as)
  | .sort .. | .const .. | .ctor .. | .recursor .. | .obs .. | .corec .. | .equality .. | .refl ..
  | .propExt .. | .proj .. | .coind .. | .transp .. => .none
termination_by structural A => A

theorem InstanceArgs.shapes_corresponds {P : Skeletal.Skeleton → Option Nat → Prop} {k : Nat}
    {v : Lifting.Variables} {l : Skeletal.Shape.Lookup} {l' : Shape.Lookup}
    (hl : Shape.Lookup.Corresponds P l l') {b : Name → Option Skeletal.Shape.Motive}
    {b' : Name → Option Shape.Motive} (hb : Shape.BlockCorresponds P b b') {Γ : Scope}
    {Λ : Nesting Skeletal.Shape.Motive Γ} {Λ' : Nesting Shape.Motive Γ}
    (hΛ : Nesting.Corresponds P Λ Λ') :
    (νs : List (Nest Name)) → {Δ : Scope} → (as : InstanceArgs k Γ Δ) →
      Option.Rel (List.Pointwise (Shape.Motive.AtCorresponds P))
        (Skeletal.InstanceArgs.shapes v l b Λ νs as) (InstanceArgs.shapes v l' b' Λ' νs as)
  | _, _, .nil => .some .nil
  | νs, _, .snoc (Δ := Δ) as B => by
    have h := InstanceArgs.shapes_corresponds hl hb hΛ (v := v) νs.tail as
    have h' := Term.shape_corresponds hl hb (hΛ.liftN _) (v := v) (νs.headD .plain) B
    simp only [Skeletal.InstanceArgs.shapes, InstanceArgs.shapes]
    revert h h'
    generalize Skeletal.InstanceArgs.shapes v l b Λ _ as = ms
    generalize InstanceArgs.shapes v l' b' Λ' _ as = ms'
    generalize Skeletal.Term.shape v l b _ _ B = μ
    generalize Term.shape v l' b' _ _ B = μ'
    intro h h'
    cases h with
    | none => exact .none
    | some h =>
      cases h' with
      | some h' => exact .some (h.append (.cons ⟨rfl, h'⟩ .nil))
      | none =>
        simp only
        split
        · exact .some h
        · exact .none
termination_by structural _ _ as => as

end

theorem Shape.selfBlock_corresponds {P : Skeletal.Skeleton → Option Nat → Prop} (D : Name) :
    Shape.BlockCorresponds P (Skeletal.Shape.selfBlock D) (Shape.selfBlock D) := fun E => by
  simp only [Skeletal.Shape.selfBlock, Shape.selfBlock]
  split
  · exact .some ⟨.self, rfl, rfl⟩
  · exact .none

theorem Destructors.shape_corresponds {P : Skeletal.Skeleton → Option Nat → Prop} {k : Nat}
    {sig : Signature} {v : Lifting.Variables} {m : Mode} {ax : Grade → Multiplicity}
    {l : Skeletal.Shape.Lookup} {l' : Shape.Lookup} (hl : Shape.Lookup.Corresponds P l l')
    {names : List Name} {D : Name} : {Γ : Scope} → {Λ : Nesting Skeletal.Shape.Motive Γ} →
      {Λ' : Nesting Shape.Motive Γ} → Nesting.Corresponds P Λ Λ' → {ns : List Name} →
      (ds : Destructors k Γ ns) →
      Shape.Corresponds P (Skeletal.Destructors.shape sig v m ax l names D Λ ds).1
          (Destructors.shape sig v m ax l' names D Λ' ds).1 ∧
        (Skeletal.Destructors.shape sig v m ax l names D Λ ds).2 =
          (Destructors.shape sig v m ax l' names D Λ' ds).2
  | _, _, _, _, [], .nil => ⟨.nil, rfl⟩
  | _, _, _, hΛ, d :: _, .cons (ps := ps) p _ ς₀ _ _ B _ ψ₀ ds => by
    have h := Destructors.shape_corresponds (sig := sig) (v := v) (m := m) (ax := ax) hl
      (names := names) (D := D) hΛ.lift ds
    have h' := Term.shape_corresponds hl (Shape.selfBlock_corresponds D) (hΛ.liftN ps.length)
      (v := v) (B.blockNest names) B
    simp only [Skeletal.Destructors.shape, Destructors.shape]
    revert h'
    generalize Skeletal.Term.shape v l _ _ _ B = μ
    generalize Term.shape v l' _ _ _ B = μ'
    intro h'
    cases h' with
    | none => exact h
    | some h' =>
      obtain ⟨hn, hf, ho⟩ := h'
      simp only [hf, ho, h.2]
      exact ⟨.cons hn h.1, trivial⟩
termination_by structural _ _ _ _ _ ds => ds

theorem Shape.motives_corresponds {P : Skeletal.Skeleton → Option Nat → Prop} {Δ : Scope}
    {ms : List (Nat × Skeletal.Shape.Motive)} {ms' : List (Nat × Shape.Motive)}
    (h : List.Pointwise (Shape.Motive.AtCorresponds P) ms ms') :
    Nesting.Corresponds P (Γ := Δ) (Skeletal.Shape.motives ms) (Shape.motives ms') := by
  intro e x
  simp only [Skeletal.Shape.motives, Shape.motives]
  have h' : Option.Rel (Shape.Motive.Corresponds P) (ms.lookup x.level) (ms'.lookup x.level) := by
    induction h with
    | nil => exact .none
    | @cons y y' _ _ h _ ih =>
      obtain ⟨n, μ⟩ := y
      obtain ⟨n', μ'⟩ := y'
      obtain ⟨hn, hμ⟩ := h
      cases hn
      simp only [List.lookup]
      split
      · exact .some hμ
      · exact ih
  revert h'
  generalize ms.lookup x.level = μ
  generalize ms'.lookup x.level = μ'
  intro h'
  cases h' with
  | none => exact .none
  | some h' => exact .some h'

theorem Shape.Motive.positions_eq {P : Skeletal.Skeleton → Option Nat → Prop}
    {ms : List (Nat × Skeletal.Shape.Motive)} {ms' : List (Nat × Shape.Motive)}
    (h : List.Pointwise (Shape.Motive.AtCorresponds P) ms ms') :
    ms.map (·.1) = ms'.map (·.1) := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons, List.map_cons, h.1, ih]

theorem findSome?_rel {α β γ : Type} {R : β → γ → Prop} {f : α → Option β} {g : α → Option γ} :
    (l : List α) → (∀ x ∈ l, Option.Rel R (f x) (g x)) →
      Option.Rel R (l.findSome? f) (l.findSome? g)
  | [], _ => .none
  | x :: l, h => by
    have hx := h x List.mem_cons_self
    simp only [List.findSome?_cons]
    revert hx
    generalize f x = y
    generalize g x = z
    intro hx
    cases hx with
    | none => exact findSome?_rel l fun y hy => h y (List.mem_cons_of_mem _ hy)
    | some hx => exact .some hx

theorem Signature.shapes_corresponds {P : Skeletal.Skeleton → Option Nat → Prop}
    {v : Lifting.Variables} {m : Mode} {ax : Grade → Multiplicity} :
    (sig : Signature) → Shape.Lookup.Corresponds P (Skeletal.Signature.shapes v m ax sig)
      (Signature.shapes v m ax sig)
  | [], _, _, _, _, _, _ => .none
  | .typeDeclaration L :: sig', D, qs, ps, ms, ms', h => by
    have ih := Signature.shapes_corresponds (P := P) (v := v) (m := m) (ax := ax) sig'
    simp only [Skeletal.Signature.shapes, Signature.shapes, Shape.Motive.positions_eq h]
    split
    · refine findSome?_rel sig' fun e _ => ?_
      cases e with
      | typeDeclaration decl =>
        by_cases hqp : Instance.AsMany decl.sorts decl.grades qs ps
        · simp only [hqp, ↓reduceDIte]
          cases decl.codataTypes.find? (·.name == D) with
          | none => exact .none
          | some T =>
            have h' := Destructors.shape_corresponds (sig := sig') (v := v) (m := m) (ax := ax)
              ih (names := decl.names) (D := D) (Shape.motives_corresponds h) (T.body hqp.inst)
            exact .some ⟨h'.1, congrArg (·.getD .noneNone) h'.2⟩
        · simp only [hqp, ↓reduceDIte]
          exact .none
      | constantDeclaration _ | constantDefinition _ => exact .none
    · exact ih D qs ps ms ms' h
  | .constantDeclaration _ :: sig', D, qs, ps, ms, ms', h
  | .constantDefinition _ :: sig', D, qs, ps, ms, ms', h =>
    Signature.shapes_corresponds (P := P) (v := v) (m := m) (ax := ax) sig' D qs ps ms ms' h
termination_by structural sig => sig

end Sic.Core
