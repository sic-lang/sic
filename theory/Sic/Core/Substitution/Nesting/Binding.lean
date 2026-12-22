module

public import Sic.Core.Nesting
import Sic.Core.Substitution.Nesting

/-!
# Nestings Whose Positions Are Replaced

This module defines the nesting that a nesting of annex 08 of RFC 36 becomes when a nesting
replaces each of its positions, and states that the nesting of a type commutes with it, and so
those of the results of the destructors and of the fields of a block.
The nestings of an instance below a type of a block hold two kinds of positions, those of its
arguments and those of its own block, and each reading of these positions replaces them.

ADE have no declared types, and no nesting.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {k : Nat} {α β γ : Type}

/-! ## Bound Nestings -/

mutual

/-- `λ[f]`: the nesting `λ`, where the nesting `f a` replaces each position that holds `a`. -/
def Nest.bind (f : α → Nest β) : Nest α → Nest β
  | .plain => .plain
  | .direct a => f a
  | .inst ns => Nest.ofArgs (Nest.bindList f ns)

/-- The nestings `λ̄`, where the nesting `f a` replaces each position that holds `a`. -/
def Nest.bindList (f : α → Nest β) : List (Nest α) → List (Nest β)
  | [] => []
  | n :: ns => n.bind f :: Nest.bindList f ns

end

theorem Nest.bindList_all_plain (f : α → Nest β) : (ns : List (Nest α)) →
    ns.all Nest.isPlain = true → (Nest.bindList f ns).all Nest.isPlain = true
  | [], _ => rfl
  | n :: ns, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [Nest.bindList, List.all_cons, Bool.and_eq_true]
    refine ⟨?_, Nest.bindList_all_plain f ns h.2⟩
    rw [Nest.isPlain_iff.1 h.1]
    rfl

theorem Nest.ofArgs_bind (f : α → Nest β) (ns : List (Nest α)) :
    (Nest.ofArgs ns).bind f = Nest.ofArgs (Nest.bindList f ns) := by
  by_cases h : ns.all Nest.isPlain = true
  · rw [Nest.ofArgs, ite_eq_left h, Nest.ofArgs, ite_eq_left (Nest.bindList_all_plain f ns h)]
    rfl
  · rw [Nest.ofArgs, ite_eq_right h]
    rfl

theorem Nesting.ofArgs_bind (f : α → Nest β) : {Γ : Scope} → (ns : List (Nest α)) →
    ∀ (e : Scope.Entry) (x : Var Γ e),
      (Nesting.ofArgs ns x).bind f = Nesting.ofArgs (Nest.bindList f ns) x
  | _ :: _, [], _, .zero | _ :: _, [], _, .succ _ => rfl
  | _ :: _, _ :: _, _, .zero => rfl
  | _ :: _, _ :: ns, _, .succ x => Nesting.ofArgs_bind f ns _ x

mutual

theorem Nest.map_bind (g : α → β) (f : β → Nest γ) : (n : Nest α) →
    (n.map g).bind f = n.bind fun a => f (g a)
  | .plain => rfl
  | .direct _ => rfl
  | .inst ns => congrArg Nest.ofArgs (Nest.mapList_bind g f ns)

theorem Nest.mapList_bind (g : α → β) (f : β → Nest γ) : (ns : List (Nest α)) →
    Nest.bindList f (Nest.mapList g ns) = Nest.bindList (fun a => f (g a)) ns
  | [] => rfl
  | n :: ns => by
    rw [Nest.mapList, Nest.bindList, Nest.bindList, Nest.map_bind g f n, Nest.mapList_bind g f ns]

end

mutual

theorem Nest.map_map (g : α → β) (f : β → γ) : (n : Nest α) →
    (n.map g).map f = n.map fun a => f (g a)
  | .plain => rfl
  | .direct _ => rfl
  | .inst ns => congrArg Nest.inst (Nest.mapList_map g f ns)

theorem Nest.mapList_map (g : α → β) (f : β → γ) : (ns : List (Nest α)) →
    Nest.mapList f (Nest.mapList g ns) = Nest.mapList (fun a => f (g a)) ns
  | [] => rfl
  | n :: ns => by
    rw [Nest.mapList, Nest.mapList, Nest.mapList, Nest.map_map g f n, Nest.mapList_map g f ns]

end

theorem Nesting.lift_bind (f : α → Nest β) {Γ : Scope} {e₀ : Scope.Entry} {ν : Nesting α Γ}
    {ν' : Nesting β Γ} (h : ∀ (e : Scope.Entry) (x : Var Γ e), (ν x).bind f = ν' x) :
    ∀ (e : Scope.Entry) (x : Var (e₀ :: Γ) e),
      (Nesting.lift @ν x).bind f = Nesting.lift @ν' x :=
  fun _ x =>
    match x with
    | .zero => rfl
    | .succ x => h _ x

theorem Nesting.liftN_bind (f : α → Nest β) :
    {Γ : Scope} → (n : Nat) → {ν : Nesting α Γ} → {ν' : Nesting β Γ} →
      (∀ (e : Scope.Entry) (x : Var Γ e), (ν x).bind f = ν' x) →
      ∀ (e : Scope.Entry) (x : Var (Γ.extend n) e),
        (Nesting.liftN n @ν x).bind f = Nesting.liftN n @ν' x
  | _, 0, _, _, h => h
  | _, n + 1, _, _, h => Nesting.liftN_bind f n (Nesting.lift_bind f h)

/-! ## Bound Types -/

/-- The marks `m'` give a position to the names to which the marks `m` give one, that by which `f`
replaces it. -/
def Nest.MarksBind (f : α → Nest β) (m : Name → Option α) (m' : Name → Option β) : Prop :=
  ∀ D, m D = none ∧ m' D = none ∨ ∃ a b, m D = some a ∧ m' D = some b ∧ f a = .direct b

theorem Nest.marksBind_marks {f : α → Nest β} (names : List Name) {g : Name → α} {g' : Name → β}
    (h : ∀ D, f (g D) = .direct (g' D)) :
    Nest.MarksBind f (Nest.marks names g) (Nest.marks names g') := fun D => by
  unfold Nest.marks
  split
  · exact .inr ⟨_, _, rfl, rfl, h D⟩
  · exact .inl ⟨rfl, rfl⟩

mutual

/-- The nesting of a type, whose positions `f` replaces, is its nesting at the marks and at the
nestings of the variables whose positions `f` replaces. -/
theorem Term.nest_bind (f : α → Nest β) {m : Name → Option α} {m' : Name → Option β}
    (hm : Nest.MarksBind f m m') :
    {Γ : Scope} → {ν : Nesting α Γ} → {ν' : Nesting β Γ} →
      (∀ (e : Scope.Entry) (x : Var Γ e), (ν x).bind f = ν' x) → (A : Term k Γ) →
      (A.nest m @ν).bind f = A.nest m' @ν'
  | _, _, _, h, .var x _ => h _ x
  | _, _, _, h, .inst D _ _ _ as => by
    rw [Term.nest, Term.nest]
    rcases hm D with ⟨h₁, h₂⟩ | ⟨a, b, h₁, h₂, hf⟩
    · rw [h₁, h₂]
      show (Nest.ofArgs _).bind f = Nest.ofArgs _
      rw [Nest.ofArgs_bind, InstanceArgs.nest_bind f hm h as]
    · rw [h₁, h₂]
      exact hf
  | _, _, _, _, .sort _ => rfl
  | _, _, _, _, .const _ _ _ _ => rfl
  | _, _, _, _, .ctor _ _ _ _ _ _ _ => rfl
  | _, _, _, _, .recursor _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | _, _, _, _, .obs _ _ _ _ _ _ _ _ => rfl
  | _, _, _, _, .corec _ _ _ _ _ _ _ _ _ => rfl
  | _, _, _, _, .equality .. | _, _, _, _, .refl ..
  | _, _, _, _, .transp .. | _, _, _, _, .propExt .. | _, _, _, _, .coind .. => rfl

theorem InstanceArgs.nest_bind (f : α → Nest β) {m : Name → Option α} {m' : Name → Option β}
    (hm : Nest.MarksBind f m m') :
    {Γ Δ : Scope} → {ν : Nesting α Γ} → {ν' : Nesting β Γ} →
      (∀ (e : Scope.Entry) (x : Var Γ e), (ν x).bind f = ν' x) → (as : InstanceArgs k Γ Δ) →
      Nest.bindList f (as.nest m @ν) = as.nest m' @ν'
  | _, _, _, _, _, .nil => rfl
  | _, _, _, _, h, .snoc as B => by
    rw [InstanceArgs.nest, InstanceArgs.nest, Nest.bindList,
      Term.nest_bind f hm (Nesting.liftN_bind f _ h) B, InstanceArgs.nest_bind f hm h as]

end

theorem Nesting.ofArgs_all_plain {ns : List (Nest α)} (h : ns.all Nest.isPlain = true)
    {Γ : Scope} (e : Scope.Entry) (x : Var Γ e) : Nesting.ofArgs ns x = .plain :=
  Nest.isPlain_iff.1 (Nesting.isPlain_ofArgs_of_all h x)

/-! ## Destructors and Fields of a Block -/

theorem Nest.marks_map (names : List Name) (f : α → β) (g : Name → α) :
    (fun D => (Nest.marks names g D).map f) = Nest.marks names fun D => f (g D) :=
  funext fun D => by
    unfold Nest.marks
    split <;> rfl

theorem Destructors.Pos.nest_of_nestInAt {m : Name → Option α} {m' : Name → Option β}
    (f : Nest α → Nest β)
    {d : Name} {p q ς : Grade} {ps : List Parameter} :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors k Γ ns} → {Ξ : Scope} →
      {Θ : Telescope k Ξ ps} → {B : Term k (Ξ.extend ps.length)} →
      {ψ : ResultOwnership Grade ps.length} → {ν : Nesting α Γ} → {ν' : Nesting β Γ} →
      (hpos : ds.Pos d p q ς Ξ Θ B ψ) →
      (∀ i, ds.nestInAt m' @ν' i = f (ds.nestInAt m @ν i)) →
      B.nest m' (Nesting.liftN ps.length (hpos.nesting @ν')) =
        f (B.nest m (Nesting.liftN ps.length (hpos.nesting @ν)))
  | _, _, _, _, _, _, _, _, _, .here, h => h 0
  | _, _, _, _, _, _, _, ν, ν', .there hpos, h =>
    hpos.nest_of_nestInAt f (ν := Nesting.lift @ν) (ν' := Nesting.lift @ν') fun i => h (i + 1)

theorem Destructors.Pos.nesting_bind (f : α → Nest β) {d : Name}
    {p q ς : Grade} {ps : List Parameter} :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors k Γ ns} → {Ξ : Scope} →
      {Θ : Telescope k Ξ ps} → {B : Term k (Ξ.extend ps.length)} →
      {ψ : ResultOwnership Grade ps.length} → {ν : Nesting α Γ} → {ν' : Nesting β Γ} →
      (hpos : ds.Pos d p q ς Ξ Θ B ψ) →
      (∀ (e : Scope.Entry) (x : Var Γ e), (ν x).bind f = ν' x) →
      ∀ (e : Scope.Entry) (x : Var Ξ e), (hpos.nesting @ν x).bind f = hpos.nesting @ν' x
  | _, _, _, _, _, _, _, _, _, .here, h => h
  | _, _, _, _, _, _, _, ν, ν', .there hpos, h =>
    hpos.nesting_bind f (ν := Nesting.lift @ν) (ν' := Nesting.lift @ν') (Nesting.lift_bind f h)

theorem Telescope.nestInAt_map (f : α → β) (m : Name → Option α) :
    {Γ : Scope} → {ν : Nesting α Γ} → {ν' : Nesting β Γ} →
      (∀ (e : Scope.Entry) (x : Var Γ e), (ν x).map f = ν' x) → {ps : List Parameter} →
      (Θ : Telescope k Γ ps) → (i : Nat) →
      (Θ.nestInAt m @ν i).map f = Θ.nestInAt (fun D => (m D).map f) @ν' i
  | _, _, _, _, [], .nil, _ => rfl
  | _, _, _, h, _ :: _, .cons _ _ A _, 0 => Term.nest_map f m h A
  | _, _, _, h, _ :: _, .cons _ _ _ Θ, i + 1 =>
    Telescope.nestInAt_map f m (Nesting.lift_map f h) Θ i

/-- The nestings of the fields of a block at variables without position hold what `g` gives the
names of the block at the positions of `Telescope.nestAt`. -/
theorem Telescope.nestInAt_plain (names : List Name) (g : Name → β) :
    {Γ : Scope} → {ν : Nesting β Γ} → (∀ (e : Scope.Entry) (x : Var Γ e), ν x = .plain) →
      {ps : List Parameter} → (Θ : Telescope k Γ ps) → (i : Nat) →
      Θ.nestInAt (Nest.marks names g) @ν i = (Θ.nestAt names i).map g
  | _, _, _, [], .nil, _ => rfl
  | _, ν, hν, _ :: _, .cons _ _ A _, 0 => by
    show A.nest (Nest.marks names g) @ν = (A.blockNest names).map g
    rw [Term.blockNest, Term.nest_map g _ (ν := Nesting.plain) (ν' := @ν)
      (fun _ x => (hν _ x).symm), Nest.marks_id_map]
  | _, _, hν, _ :: _, .cons _ _ _ Θ, i + 1 =>
    Telescope.nestInAt_plain names g (Nesting.lift_plain hν) Θ i

end Sic.Core
