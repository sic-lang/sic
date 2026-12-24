module

public import Sic.Core.Syntax
import Sic.Core.Syntax.Signature
import Sic.Core.Syntax.Terms

/-!
# Nesting

This module defines the nesting of annex 08 of RFC 36: the positions at which the types of a block
occur in the type of a field, as a tree, which is no position when none of them occurs, the type of
the block when the type is an instance of it, and, when the type is an instance of another declared
type, the nesting of each of its arguments.
A field is recursive when its nesting is a type of the block, and nested when its nesting is that of
an instance: the nestings of the fields of a constructor hold the names of the types of the block.

The nesting reads the syntax alone, once, on the declaration: a substitution keeps the instances of
a type, and so its nesting, while it may bring a type of the block where the declaration has a
parameter, which is no position of the block.
It reads the instances only, and neither the terms nor the parameters in which a declared type is
strictly positive: the formation of a declaration checks them.

The RFC names the variables, so that one `Λ` gives their nestings to the variables it names, no
position to the others, and their objects to the types of the block.
With de Bruijn indices, the nestings of the variables of a scope are a function of its variables,
extended by no position under each variable that an abstraction binds, and the objects of the types
of the block a function of the names.

ADE have no declared types, and no nesting.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {k : Nat} {α : Type}

/-! ## Nestings

A nesting is no position, a position that holds an object, or the nestings of the arguments of an
instance, and the nestings of the variables of a scope are a function of its variables. -/

/-- `⊥`, `𝒪` or `(λ̄)`: the nesting of a type, the positions at which it holds what `α` gives for
the types of a block.
RFC: `\mathsf{syntax}_\lambda` -/
inductive Nest (α : Type) where
  /-- `⊥`: no position. -/
  | plain : Nest α
  /-- `𝒪`: a position, which holds the object `𝒪`. -/
  | direct (𝒪 : α) : Nest α
  /-- `(λ̄)`: an instance of a declared type, with the nesting of each of its arguments, the last
  one first, as the arguments are. -/
  | inst (ns : List (Nest α)) : Nest α

/-- Whether a nesting is a position that holds a given object, decided without choice. -/
instance Nest.decidableEqDirect [DecidableEq α] : (n : Nest α) → (a : α) → Decidable (n = .direct a)
  | .direct b, a =>
    if h : b = a then isTrue (h ▸ rfl) else isFalse fun h' => h (Nest.direct.inj h')
  | .plain, _ => isFalse fun h => nomatch h
  | .inst _, _ => isFalse fun h => nomatch h

/-- The nesting has no position. -/
def Nest.isPlain : Nest α → Bool
  | .plain => true
  | _ => false

/-- Whether a nesting has no position is decided by its constructor, so that a case on it needs no
choice. -/
instance Nest.decidableEqPlain (n : Nest α) : Decidable (n = .plain) :=
  match n with
  | .plain => isTrue rfl
  | .direct _ => isFalse fun h => by cases h
  | .inst _ => isFalse fun h => by cases h

/-- `nest(λ̄)`: the nesting of an instance whose arguments have the nestings `λ̄`.
RFC: `\mathsf{nest}_{\bar\lambda}` -/
def Nest.ofArgs (ns : List (Nest α)) : Nest α :=
  if ns.all Nest.isPlain then .plain else .inst ns

mutual

/-- `λ ↦ 𝒪_D`: the nesting `λ` whose positions hold what `f` gives for the objects that those of `λ`
hold.
RFC: `\mathsf{map}_\lambda` -/
def Nest.map {β : Type} (f : α → β) : Nest α → Nest β
  | .plain => .plain
  | .direct a => .direct (f a)
  | .inst ns => .inst (Nest.mapList f ns)

/-- The nestings `λ̄` of the arguments of an instance, each mapped by `f`. -/
def Nest.mapList {β : Type} (f : α → β) : List (Nest α) → List (Nest β)
  | [] => []
  | n :: ns => n.map f :: Nest.mapList f ns

end

/-- The nestings of the variables of the scope `Γ`. -/
abbrev Nesting (α : Type) (Γ : Scope) : Type := ∀ {e : Scope.Entry}, Var Γ e → Nest α

namespace Nesting

/-- The nestings of the variables of a scope none of which has a position. -/
def plain {Γ : Scope} : Nesting α Γ := fun _ => .plain

/-- The nestings `Λ` under a new entry, which has no position. -/
def lift {Γ : Scope} {e : Scope.Entry} (Λ : Nesting α Γ) : Nesting α (e :: Γ) := fun x =>
  match x with
  | .zero => .plain
  | .succ x => Λ x

/-- The nestings `Λ` under `n` new variables. -/
def liftN {Γ : Scope} : (n : Nat) → Nesting α Γ → Nesting α (Γ.extend n)
  | 0, Λ => Λ
  | n + 1, Λ => liftN n (lift Λ)

/-- `Δ ↦ λ̄`: the nestings of the parameters of a declared type at an instance whose arguments have
the nestings `λ̄`, the last one first.
RFC: `\mathsf{nest}_\Delta` -/
def ofArgs : {Δ : Scope} → List (Nest α) → Nesting α Δ
  | _ :: _, n :: _, _, .zero => n
  | _ :: _, _ :: ns, _, .succ x => ofArgs ns x
  | _, _, _, _ => .plain

/-- The nestings `Λ` whose objects `f` maps. -/
abbrev map {β : Type} {Γ : Scope} (f : α → β) (Λ : Nesting α Γ) : Nesting β Γ := fun x =>
  (Λ x).map f

end Nesting

/-- The nestings of the parameters of a declared type below a nesting, whose positions are those of
the nesting, beside those of the block of the type. -/
abbrev innerNesting {β : Type} {Δ : Scope} (νs : List (Nest β)) : Nesting (β ⊕ Name) Δ :=
  Nesting.map .inl (Nesting.ofArgs νs)

/-! ## Nesting of a Type

The nesting of a type reads the nestings of its variables and the objects of the types of the block,
and has no position when none of them has one. -/

mutual

/-- `nest_Λ(A)`: the nesting of the type `A`, where `mark` gives the types of the block what their
positions hold and `Λ` the nestings of the variables.
RFC: `\mathsf{nest}_A` -/
def Term.nest {Γ : Scope} (mark : Name → Option α) (Λ : Nesting α Γ) : Term k Γ → Nest α
  | .var x _ => Λ x
  | .inst D _ _ _ as =>
    match mark D with
    | some a => .direct a
    | none => Nest.ofArgs (as.nest mark Λ)
  | _ => .plain

/-- `nest_Λ(ā)`: the nesting of each of the arguments `ā` of an instance, the last one first, under
the variables that its abstraction binds.
RFC: `\mathsf{nest}_{\bar a}` -/
def InstanceArgs.nest {Γ Δ : Scope} (mark : Name → Option α) (Λ : Nesting α Γ) :
    InstanceArgs k Γ Δ → List (Nest α)
  | .nil => []
  | .snoc as B => B.nest mark (Λ.liftN _) :: as.nest mark Λ

end

mutual

/-- The type `A` is an instance at each position of the nesting `λ` and at each instance of it, as a
type whose variables have no position is at its own nesting, which a substitution keeps. -/
def Term.InstancesAt {Γ : Scope} : Nest α → Term k Γ → Prop
  | .plain, _ => True
  | .direct _, A => A.IsInst
  | .inst νs, .inst _ _ _ _ as => InstanceArgs.InstancesAt νs as
  | .inst _, _ => False

/-- Each of the arguments `ā` is an instance at the positions of its nesting in `λ̄`, the last one
first. -/
def InstanceArgs.InstancesAt {Γ Δ : Scope} : List (Nest α) → InstanceArgs k Γ Δ → Prop
  | ν :: νs, .snoc as B => B.InstancesAt ν ∧ InstanceArgs.InstancesAt νs as
  | _, _ => True

end

theorem Nest.isPlain_eq_false {n : Nest α} (h : n ≠ .plain) : n.isPlain = false := by
  cases n with
  | plain => exact absurd rfl h
  | direct _ => rfl
  | inst _ => rfl

/-- A function of the nestings that keeps none, applied to the nestings under a new entry. -/
theorem Nesting.lift_apply {β : Type} {s : Nest α → Nest β} (hs : s .plain = .plain) {Γ : Scope}
    {e₀ : Scope.Entry} {ν : Nesting α Γ} {ν' : Nesting β Γ}
    (h : ∀ (e : Scope.Entry) (x : Var Γ e), s (ν x) = ν' x) :
    ∀ (e : Scope.Entry) (x : Var (e₀ :: Γ) e), s (Nesting.lift @ν x) = Nesting.lift @ν' x :=
  fun _ x =>
    match x with
    | .zero => hs
    | .succ x => h _ x

/-- A function of the nestings that keeps none, applied to the nestings under `n` new variables. -/
theorem Nesting.liftN_apply {β : Type} {s : Nest α → Nest β} (hs : s .plain = .plain) :
    (n : Nat) → {Γ : Scope} → {ν : Nesting α Γ} → {ν' : Nesting β Γ} →
      (∀ (e : Scope.Entry) (x : Var Γ e), s (ν x) = ν' x) →
      ∀ (e : Scope.Entry) (x : Var (Γ.extend n) e),
        s (Nesting.liftN n @ν x) = Nesting.liftN n @ν' x
  | 0, _, _, _, h => h
  | n + 1, _, _, _, h => Nesting.liftN_apply hs n (Nesting.lift_apply hs h)

theorem Nesting.lift_plain {Γ : Scope} {e₀ : Scope.Entry} {ν : Nesting α Γ}
    (h : ∀ (e : Scope.Entry) (x : Var Γ e), ν x = .plain) :
    ∀ (e : Scope.Entry) (x : Var (e₀ :: Γ) e), Nesting.lift @ν x = .plain :=
  fun _ x =>
    match x with
    | .zero => rfl
    | .succ x => h _ x

theorem Nesting.liftN_plain :
    {Γ : Scope} → (n : Nat) → {ν : Nesting α Γ} →
      (∀ (e : Scope.Entry) (x : Var Γ e), ν x = .plain) →
      ∀ (e : Scope.Entry) (x : Var (Γ.extend n) e), Nesting.liftN n @ν x = .plain
  | _, 0, _, h => h
  | _, n + 1, _, h => Nesting.liftN_plain n (Nesting.lift_plain h)

theorem Nesting.liftN_plain_eq {α : Type} {Γ : Scope} (n : Nat) :
    @Nesting.liftN α Γ n (@Nesting.plain _ _) = @Nesting.plain _ _ :=
  funext fun _ => funext fun x => Nesting.liftN_plain _ (fun _ _ => rfl) _ x

mutual

theorem Term.nest_plain :
    {Γ : Scope} → {ν : Nesting α Γ} → (∀ (e : Scope.Entry) (x : Var Γ e), ν x = .plain) →
      (A : Term k Γ) → A.nest (fun _ => none) @ν = .plain
  | _, _, h, .var x _ => h _ x
  | _, _, h, .inst _ _ _ _ as => by
    show Nest.ofArgs (as.nest (fun _ => none) _) = .plain
    rw [Nest.ofArgs, InstanceArgs.nest_plain h as]
    rfl
  | _, _, _, .sort _ => rfl
  | _, _, _, .const _ _ _ _ => rfl
  | _, _, _, .ctor _ _ _ _ _ _ _ => rfl
  | _, _, _, .recursor _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | _, _, _, .obs _ _ _ _ _ _ _ _ => rfl
  | _, _, _, .corec _ _ _ _ _ _ _ _ _ => rfl
  | _, _, _, .equality .. | _, _, _, .refl .. | _, _, _, .transp .. | _, _, _, .propExt .. => rfl
  | _, _, _, .coind .. => rfl

theorem InstanceArgs.nest_plain :
    {Γ Δ : Scope} → {ν : Nesting α Γ} → (∀ (e : Scope.Entry) (x : Var Γ e), ν x = .plain) →
      (as : InstanceArgs k Γ Δ) → (as.nest (fun _ => none) @ν).all Nest.isPlain = true
  | _, _, _, _, .nil => rfl
  | _, _, _, h, .snoc as B => by
    rw [InstanceArgs.nest, List.all_cons, Term.nest_plain (Nesting.liftN_plain _ h) B,
      InstanceArgs.nest_plain h as]
    rfl

end

mutual

theorem Term.instancesAt_nest (mark : Name → Option α) :
    {Γ : Scope} → {ν : Nesting α Γ} → (∀ (e : Scope.Entry) (x : Var Γ e), ν x = .plain) →
      (A : Term k Γ) → A.InstancesAt (A.nest mark @ν)
  | _, _, h, .var x _ => by
    rw [Term.nest, h _ x]
    trivial
  | _, _, h, .inst D _ _ _ as => by
    unfold Term.nest
    cases mark D with
    | some _ => trivial
    | none =>
      show Term.InstancesAt (Nest.ofArgs _) _
      unfold Nest.ofArgs
      split
      · trivial
      · exact InstanceArgs.instancesAt_nest mark h as
  | _, _, _, .sort _ | _, _, _, .const _ _ _ _ | _, _, _, .ctor _ _ _ _ _ _ _
  | _, _, _, .recursor _ _ _ _ _ _ _ _ _ _ _ _ | _, _, _, .obs _ _ _ _ _ _ _ _
  | _, _, _, .corec _ _ _ _ _ _ _ _ _ | _, _, _, .equality .. | _, _, _, .refl ..
  | _, _, _, .transp .. | _, _, _, .propExt .. | _, _, _, .coind .. => trivial

theorem InstanceArgs.instancesAt_nest (mark : Name → Option α) :
    {Γ Δ : Scope} → {ν : Nesting α Γ} → (∀ (e : Scope.Entry) (x : Var Γ e), ν x = .plain) →
      (as : InstanceArgs k Γ Δ) → as.InstancesAt (as.nest mark @ν)
  | _, _, _, _, .nil => trivial
  | _, _, _, h, .snoc as B =>
    ⟨Term.instancesAt_nest mark (Nesting.liftN_plain _ h) B,
      InstanceArgs.instancesAt_nest mark h as⟩

end

theorem Nest.isPlain_ofArgs (ns : List (Nest α)) :
    (Nest.ofArgs ns).isPlain = ns.all Nest.isPlain := by
  unfold Nest.ofArgs
  split
  · rename_i h
    rw [h]
    rfl
  · rename_i h
    rw [Bool.not_eq_true] at h
    rw [h]
    rfl

theorem Nest.isPlain_iff {n : Nest α} : n.isPlain = true ↔ n = .plain := by
  cases n <;> simp [Nest.isPlain]

theorem Nest.all_isPlain_of_ofArgs {ns : List (Nest α)} (h : Nest.ofArgs ns = .plain) :
    ns.all Nest.isPlain = true := by
  unfold Nest.ofArgs at h
  split at h
  · assumption
  · cases h

theorem Nest.all_isPlain_iff {ns : List (Nest α)} :
    ns.all Nest.isPlain = true ↔ ∀ n ∈ ns, n = .plain := by
  rw [List.all_eq_true]
  exact forall_congr' fun n => imp_congr_right fun _ => Nest.isPlain_iff

theorem Nesting.lift_isPlain_mono {β : Type} {Γ : Scope} {e₀ : Scope.Entry} {ν : Nesting α Γ}
    {ν' : Nesting β Γ}
    (h : ∀ (e : Scope.Entry) (x : Var Γ e), (ν' x).isPlain = true → (ν x).isPlain = true) :
    ∀ (e : Scope.Entry) (x : Var (e₀ :: Γ) e),
      (Nesting.lift @ν' x).isPlain = true → (Nesting.lift @ν x).isPlain = true :=
  fun _ x =>
    match x with
    | .zero => fun _ => rfl
    | .succ x => h _ x

theorem Nesting.liftN_isPlain_mono {β : Type} :
    {Γ : Scope} → (n : Nat) → {ν : Nesting α Γ} → {ν' : Nesting β Γ} →
      (∀ (e : Scope.Entry) (x : Var Γ e), (ν' x).isPlain = true → (ν x).isPlain = true) →
      ∀ (e : Scope.Entry) (x : Var (Γ.extend n) e),
        (Nesting.liftN n @ν' x).isPlain = true → (Nesting.liftN n @ν x).isPlain = true
  | _, 0, _, _, h => h
  | _, n + 1, _, _, h => Nesting.liftN_isPlain_mono n (Nesting.lift_isPlain_mono h)

theorem Nesting.liftN_isPlain_congr {β : Type} {Γ : Scope} (n : Nat) {ν : Nesting α Γ}
    {ν' : Nesting β Γ}
    (h : ∀ (e : Scope.Entry) (x : Var Γ e), (ν x).isPlain = (ν' x).isPlain) :
    ∀ (e : Scope.Entry) (x : Var (Γ.extend n) e),
      (Nesting.liftN n @ν x).isPlain = (Nesting.liftN n @ν' x).isPlain :=
  fun e x => Bool.eq_iff_iff.2
    ⟨Nesting.liftN_isPlain_mono n (fun e x hx => h e x ▸ hx) e x,
      Nesting.liftN_isPlain_mono n (fun e x hx => (h e x).symm ▸ hx) e x⟩

mutual

/-- A type whose nesting has no position has none at marks of fewer names and at nestings of the
variables of which fewer have positions. -/
theorem Term.nest_marks_isPlain_mono {β : Type} {m : Name → Option α} {m' : Name → Option β}
    (hm : ∀ D, m' D = none → m D = none) :
    {Γ : Scope} → {ν : Nesting α Γ} → {ν' : Nesting β Γ} →
      (∀ (e : Scope.Entry) (x : Var Γ e), (ν' x).isPlain = true → (ν x).isPlain = true) →
      (A : Term k Γ) → (A.nest m' @ν').isPlain = true → (A.nest m @ν).isPlain = true
  | _, _, _, h, .var x _ => h _ x
  | _, _, _, h, .inst D _ _ _ as => fun hA => by
    rw [Term.nest] at hA ⊢
    cases hD : m' D with
    | some _ =>
      rw [hD] at hA
      exact nomatch hA
    | none =>
      rw [hD] at hA
      rw [hm D hD]
      exact (Nest.isPlain_ofArgs _).trans
        (InstanceArgs.nest_marks_isPlain_mono hm h as ((Nest.isPlain_ofArgs _).symm.trans hA))
  | _, _, _, _, .sort _ => fun _ => rfl
  | _, _, _, _, .const _ _ _ _ => fun _ => rfl
  | _, _, _, _, .ctor _ _ _ _ _ _ _ => fun _ => rfl
  | _, _, _, _, .recursor _ _ _ _ _ _ _ _ _ _ _ _ => fun _ => rfl
  | _, _, _, _, .obs _ _ _ _ _ _ _ _ => fun _ => rfl
  | _, _, _, _, .corec _ _ _ _ _ _ _ _ _ => fun _ => rfl
  | _, _, _, _, .equality .. | _, _, _, _, .refl .. | _, _, _, _, .transp ..
  | _, _, _, _, .propExt .. | _, _, _, _, .coind .. => fun _ => rfl

theorem InstanceArgs.nest_marks_isPlain_mono {β : Type} {m : Name → Option α}
    {m' : Name → Option β} (hm : ∀ D, m' D = none → m D = none) :
    {Γ Δ : Scope} → {ν : Nesting α Γ} → {ν' : Nesting β Γ} →
      (∀ (e : Scope.Entry) (x : Var Γ e), (ν' x).isPlain = true → (ν x).isPlain = true) →
      (as : InstanceArgs k Γ Δ) → (as.nest m' @ν').all Nest.isPlain = true →
        (as.nest m @ν).all Nest.isPlain = true
  | _, _, _, _, _, .nil => fun _ => rfl
  | _, _, _, _, h, .snoc as B => fun has => by
    rw [InstanceArgs.nest, List.all_cons, Bool.and_eq_true] at has ⊢
    exact ⟨Term.nest_marks_isPlain_mono hm (Nesting.liftN_isPlain_mono _ h) B has.1,
      InstanceArgs.nest_marks_isPlain_mono hm h as has.2⟩

end

theorem Term.nest_isPlain_mono {β : Type} {Γ : Scope} {ν : Nesting α Γ} {ν' : Nesting β Γ}
    (h : ∀ (e : Scope.Entry) (x : Var Γ e), (ν' x).isPlain = true → (ν x).isPlain = true)
    (A : Term k Γ) : (A.nest (fun _ => none) @ν').isPlain = true →
      (A.nest (fun _ => none) @ν).isPlain = true :=
  Term.nest_marks_isPlain_mono (fun _ _ => rfl) h A

theorem Term.nest_isPlain_congr {β : Type} {Γ : Scope} {ν : Nesting α Γ} {ν' : Nesting β Γ}
    (h : ∀ (e : Scope.Entry) (x : Var Γ e), (ν x).isPlain = (ν' x).isPlain) (A : Term k Γ) :
    (A.nest (fun _ => none) @ν).isPlain = (A.nest (fun _ => none) @ν').isPlain :=
  Bool.eq_iff_iff.2 ⟨Term.nest_isPlain_mono (fun e x hx => (h e x).symm ▸ hx) A,
    Term.nest_isPlain_mono (fun e x hx => h e x ▸ hx) A⟩

theorem InstanceArgs.exists_ofArgs (mark : Name → Option α) {Γ : Scope} {ν : Nesting α Γ} :
    {Δ : Scope} → (as : InstanceArgs k Γ Δ) → (as.nest mark @ν).all Nest.isPlain = false →
      ∃ (e : Scope.Entry) (y : Var Δ e), (Nesting.ofArgs (as.nest mark @ν) y).isPlain = false
  | _, .nil, h => nomatch h
  | _, .snoc as B, h => by
    rw [InstanceArgs.nest, List.all_cons] at h
    cases hB : (B.nest mark (Nesting.liftN _ @ν)).isPlain with
    | false => exact ⟨_, .zero, hB⟩
    | true =>
      rw [hB, Bool.true_and] at h
      obtain ⟨e, y, hy⟩ := InstanceArgs.exists_ofArgs mark as h
      exact ⟨e, .succ y, hy⟩

theorem Nesting.ofArgs_nil {α : Type} {Δ : Scope} {a : Scope.Entry} (x : Var Δ a) :
    Nesting.ofArgs (α := α) [] x = .plain := by
  cases x <;> rfl

theorem Nesting.ofArgs_zero {α : Type} {Δ : Scope} {e : Scope.Entry} (ns : List (Nest α)) :
    Nesting.ofArgs (Δ := e :: Δ) ns .zero = ns.headD .plain := by
  cases ns <;> rfl

theorem Nesting.ofArgs_succ {α : Type} {Δ : Scope} {e a : Scope.Entry} (ns : List (Nest α))
    (x : Var Δ a) : Nesting.ofArgs (Δ := e :: Δ) ns (.succ x) = Nesting.ofArgs ns.tail x := by
  cases ns with
  | nil => exact (Nesting.ofArgs_nil x).symm
  | cons _ _ => rfl

/-- The nestings of the parameters that the nestings of the arguments `ā, B` give are that of `B` at
the last parameter, and those of `ā` at the others. -/
theorem Nesting.ofArgs_nest_snoc {α : Type} {Γ Δ : Scope} {a : Scope.Entry}
    {mark : Name → Option α} {ns : List (Nest α)} {as : InstanceArgs k Γ Δ}
    {B : Term k (Γ.extend a.params.length)}
    (h : ∀ (e : Scope.Entry) (x : Var (a :: Δ) e),
      Nesting.ofArgs ns x = Nesting.ofArgs ((InstanceArgs.snoc as B).nest mark Nesting.plain) x) :
    ns.headD .plain = B.nest mark Nesting.plain ∧
      ∀ (e : Scope.Entry) (x : Var Δ e),
        Nesting.ofArgs ns.tail x = Nesting.ofArgs (as.nest mark Nesting.plain) x := by
  refine ⟨?_, fun e x => ?_⟩
  · have h := h _ .zero
    rwa [Nesting.ofArgs_zero, Nesting.ofArgs_zero, InstanceArgs.nest, Nesting.liftN_plain_eq] at h
  · have h := h _ (.succ x)
    rwa [Nesting.ofArgs_succ, Nesting.ofArgs_succ] at h

theorem Nesting.isPlain_ofArgs_of_all : {Γ : Scope} → {νs : List (Nest α)} →
    νs.all Nest.isPlain = true → ∀ {e : Scope.Entry} (y : Var Γ e),
      (Nesting.ofArgs νs y).isPlain = true
  | _, [], _, _, .zero | _, [], _, _, .succ _ => rfl
  | _, _ :: _, h, _, .zero => (Bool.and_eq_true _ _ ▸ List.all_cons ▸ h).1
  | _, _ :: _, h, _, .succ y =>
    Nesting.isPlain_ofArgs_of_all (Bool.and_eq_true _ _ ▸ List.all_cons ▸ h).2 y

/-- The nestings of the terms `t̄`, the first one first: the nestings of the arguments that vary of
an instance. -/
def Args.nest {Γ : Scope} {ps : List Parameter} (mark : Name → Option α) (Λ : Nesting α Γ) :
    Args k Γ ps → List (Nest α)
  | .nil => []
  | .cons t ts => t.nest mark Λ :: ts.nest mark Λ

/-- The nestings of the arguments of an instance are those of its arguments that vary, the last one
first, followed by those of its uniform arguments. -/
theorem InstanceArgs.nest_withVarying {Γ : Scope} (mark : Name → Option α) (Λ : Nesting α Γ) :
    {Δ : Scope} → {n : Nat} → (as : InstanceArgs k Γ Δ) →
      (bs : Args k Γ (List.replicate n ⟨.zero, .zero⟩)) →
      (as.withVarying bs).nest mark Λ = (bs.nest mark Λ).reverse ++ as.nest mark Λ
  | _, 0, _, .nil => rfl
  | Δ, n + 1, as, .cons B bs => by
    show (InstanceArgs.withVarying (Δ := .var :: Δ) (n := n) (.snoc (e := .var) as B) bs).nest
      mark Λ = _
    rw [InstanceArgs.nest_withVarying mark Λ (Δ := .var :: Δ) (n := n) (.snoc (e := .var) as B) bs]
    simp only [Args.nest, List.reverse_cons, List.append_assoc, List.singleton_append]
    rfl

theorem Args.nest_snocVarying {Γ : Scope} (mark : Name → Option α) (Λ : Nesting α Γ) :
    {n : Nat} → (bs : Args k Γ (List.replicate n ⟨.zero, .zero⟩)) → (t : Term k Γ) →
      (bs.snocVarying t).nest mark Λ = bs.nest mark Λ ++ [t.nest mark Λ]
  | 0, .nil, _ => rfl
  | _ + 1, .cons _ bs, t => congrArg (List.cons _) (Args.nest_snocVarying mark Λ bs t)

theorem Args.length_nest {Γ : Scope} (mark : Name → Option α) (Λ : Nesting α Γ) :
    {ps : List Parameter} → (ts : Args k Γ ps) → (ts.nest mark Λ).length = ps.length
  | [], .nil => rfl
  | _ :: _, .cons _ ts => congrArg (· + 1) (Args.length_nest mark Λ ts)

/-! ## Nesting of the Fields of a Block

The nestings of the fields of a constructor hold the names of the types of the block, and the fields
whose nestings have a position have the recursive results.
A type that holds no type of the block has the same nesting at any marks of the block. -/

/-- What the positions of the types named `names` of a block hold: at the type named `D`, the object
`f D`. -/
def Nest.marks (names : List Name) (f : Name → α) : Name → Option α :=
  fun D => if D ∈ names then some (f D) else none

/-- `nest_𝒟(A)`: the nesting of the type `A` of a field of a block whose types are named `names`,
whose positions hold the names of these types, and whose variables have no position.
RFC: `\mathsf{nest}_{\mathcal{D}}` -/
def Term.blockNest {Γ : Scope} (names : List Name) (A : Term k Γ) : Nest Name :=
  A.nest (Nest.marks names id) Nesting.plain

theorem Term.instancesAt_blockNest {Γ : Scope} (names : List Name) (A : Term k Γ) :
    A.InstancesAt (A.blockNest names) :=
  Term.instancesAt_nest _ (fun _ _ => rfl) A

/-- The names that some marks of a block do not mark are those that no other marks do. -/
theorem Nest.marks_eq_none {α β : Type} (names : List Name) (f : Name → α) (g : Name → β) :
    ∀ D, Nest.marks names f D = none → Nest.marks names g D = none := by
  intro D
  unfold Nest.marks
  split <;> simp

/-- A name that the marks of a block do not mark is not marked by those of one of its types. -/
theorem Nest.marks_singleton_eq_none {α β : Type} {names : List Name} {D : Name} (hD : D ∈ names)
    (f : Name → α) (g : Name → β) :
    ∀ E, Nest.marks names f E = none → Nest.marks [D] g E = none := by
  intro E hE
  unfold Nest.marks at hE ⊢
  split at hE
  · cases hE
  · next h => exact ite_eq_right fun h' => h (by rwa [List.mem_singleton.1 h'])

mutual

/-- A type without position at some marks has the same nesting at any marks of the same names. -/
theorem Term.nest_of_unmarked {α β : Type} {k : Nat} {m : Name → Option α} {m' : Name → Option β}
    (hm : ∀ D, m D = none → m' D = none) :
    {Γ : Scope} → {Λ₀ : Nesting α Γ} → (∀ (e : Scope.Entry) (x : Var Γ e), Λ₀ x = .plain) →
      (Λ : Nesting β Γ) → (A : Term k Γ) → A.nest m @Λ₀ = .plain →
      A.nest m' @Λ = A.nest (fun _ => none) @Λ
  | _, _, _, _, .var _ _, _ => rfl
  | _, _, h₀, Λ, .inst D _ _ _ as, hA => by
    cases hD : m D with
    | some _ =>
      simp only [Term.nest, hD] at hA
      cases hA
    | none =>
      simp only [Term.nest, hD, hm D hD] at hA ⊢
      rw [InstanceArgs.nest_of_unmarked hm h₀ Λ as (Nest.all_isPlain_of_ofArgs hA)]
  | _, _, _, _, .sort _, _ | _, _, _, _, .const .., _ | _, _, _, _, .ctor .., _
  | _, _, _, _, .recursor .., _ | _, _, _, _, .obs .., _ | _, _, _, _, .corec .., _
  | _, _, _, _, .equality .., _ | _, _, _, _, .refl .., _ | _, _, _, _, .transp .., _
  | _, _, _, _, .propExt .., _ | _, _, _, _, .coind .., _ => rfl

/-- Arguments without position at some marks have the same nestings at any marks of the same names.
-/
theorem InstanceArgs.nest_of_unmarked {α β : Type} {k : Nat} {m : Name → Option α}
    {m' : Name → Option β} (hm : ∀ D, m D = none → m' D = none) :
    {Γ Δ : Scope} → {Λ₀ : Nesting α Γ} → (∀ (e : Scope.Entry) (x : Var Γ e), Λ₀ x = .plain) →
      (Λ : Nesting β Γ) → (as : InstanceArgs k Γ Δ) →
      (as.nest m @Λ₀).all Nest.isPlain = true →
      as.nest m' @Λ = as.nest (fun _ => none) @Λ
  | _, _, _, _, _, .nil, _ => rfl
  | _, _, _, h₀, Λ, .snoc (e := e) as B, has => by
    simp only [InstanceArgs.nest, List.all_cons, Bool.and_eq_true] at has ⊢
    rw [Term.nest_of_unmarked hm (Nesting.liftN_plain _ h₀) (Nesting.liftN e.params.length Λ) B
        (Nest.isPlain_iff.1 has.1), InstanceArgs.nest_of_unmarked hm h₀ Λ as has.2]

end

theorem Args.nest_of_unmarked {α β : Type} {m : Name → Option α} {m' : Name → Option β}
    (hm : ∀ D, m D = none → m' D = none) {Γ : Scope} (Λ : Nesting β Γ) :
    {ps : List Parameter} → (ts : Args k Γ ps) →
      (∀ ν ∈ ts.nest m Nesting.plain, ν = .plain) → ts.nest m' @Λ = ts.nest (fun _ => none) @Λ
  | [], .nil, _ => rfl
  | _ :: _, .cons t ts, h => by
    rw [Args.nest, Args.nest, Term.nest_of_unmarked hm (fun _ _ => rfl) _ t (h _ (.head _)),
      Args.nest_of_unmarked hm Λ ts fun ν hν => h ν (.tail _ hν)]

/-- A type that holds no type of the block has the same nesting at any marks of the block. -/
theorem Term.nest_marks_of_blockNest {α : Type} {k : Nat} (names : List Name) (f : Name → α)
    {Γ : Scope} {Λ₀ : Nesting Name Γ} (h₀ : ∀ (e : Scope.Entry) (x : Var Γ e), Λ₀ x = .plain)
    (Λ : Nesting α Γ) (A : Term k Γ) (hA : A.nest (Nest.marks names id) @Λ₀ = .plain) :
    A.nest (Nest.marks names f) @Λ = A.nest (fun _ => none) @Λ :=
  Term.nest_of_unmarked (Nest.marks_eq_none names id f) h₀ Λ A hA

/-- `nest_𝒟(Θ)`: the nesting of the type of each entry of a telescope, in order.
RFC: `\mathsf{nest}_\Theta` -/
def Telescope.nest {Γ : Scope} (names : List Name) :
    {ps : List Parameter} → Telescope k Γ ps → List (Nest Name)
  | [], .nil => []
  | _ :: _, .cons _ _ A Θ => A.blockNest names :: Θ.nest names

/-- The nesting of the type of the entry at each position of the telescope `Θ`, the first one at
`0`, and no position after its entries. -/
def Telescope.nestAt {Γ : Scope} {ps : List Parameter} (names : List Name)
    (Θ : Telescope k Γ ps) : Nat → Nest Name :=
  fun i => ((Θ.nest names)[i]?).getD .plain

/-- The nesting of the type of each entry of a telescope, in order, where `mark` gives the types of
the block what their positions hold and `Λ` the nestings of the variables of its scope; the entries
bind variables without position. -/
def Telescope.nestIn {Γ : Scope} (mark : Name → Option α) :
    Nesting α Γ → {ps : List Parameter} → Telescope k Γ ps → List (Nest α)
  | _, [], .nil => []
  | Λ, _ :: _, .cons _ _ A Θ => A.nest mark Λ :: Θ.nestIn mark (Nesting.lift Λ)

/-- The nesting of the type of the entry at each position of the telescope `Θ`, where `mark` and `Λ`
are as for `Telescope.nestIn`, the first entry at `0`, and no position after its entries. -/
def Telescope.nestInAt {Γ : Scope} {ps : List Parameter} (mark : Name → Option α)
    (Λ : Nesting α Γ) (Θ : Telescope k Γ ps) : Nat → Nest α :=
  fun i => ((Θ.nestIn mark Λ)[i]?).getD .plain

theorem Telescope.length_nest {Γ : Scope} (names : List Name) :
    {ps : List Parameter} → (Θ : Telescope k Γ ps) → (Θ.nest names).length = ps.length
  | [], .nil => rfl
  | _ :: _, .cons _ _ _ Θ => congrArg (· + 1) (Telescope.length_nest names Θ)

/-- The parameters of the recursive results of the fields whose entries have the parameters `ps`,
those of the recursive and of the nested fields, whose nestings `λ̄` have a position, in order: each
result has the parameter of its field, which no judgment reads. -/
def Telescope.nestResultParams : List (Nest Name) → List Parameter → List Parameter
  | .plain :: ns, _ :: ps => Telescope.nestResultParams ns ps
  | _ :: ns, p :: ps => p :: Telescope.nestResultParams ns ps
  | [], _ | _ :: _, [] => []

/-- The positions of the fields whose nestings `λ̄` have a position, from the position `o`, in
order: the positions of the fields that have a recursive result, whose parameters
`Telescope.nestResultParams` gives.
The binder `ns` stands for `λ̄`. -/
def Telescope.nestPositions (ns : List (Nest Name)) (o : Nat) : List Nat :=
  (ns.zipIdx o).filterMap fun y => if y.1.isPlain then none else some y.2

theorem Telescope.nestPositions_plain (ns : List (Nest Name)) (o : Nat) :
    Telescope.nestPositions (.plain :: ns) o = Telescope.nestPositions ns (o + 1) :=
  rfl

theorem Telescope.nestPositions_cons {n : Nest Name} (h : n.isPlain = false)
    (ns : List (Nest Name)) (o : Nat) :
    Telescope.nestPositions (n :: ns) o = o :: Telescope.nestPositions ns (o + 1) := by
  cases n with
  | plain => cases h
  | direct _ | inst _ => rfl

theorem Telescope.mem_nestPositions {ns : List (Nest Name)} {o l : Nat} :
    o + l ∈ Telescope.nestPositions ns o ↔ ∃ n, ns[l]? = some n ∧ n.isPlain = false := by
  unfold Telescope.nestPositions
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨n, l'⟩, hy, hf⟩
    obtain ⟨-, hn⟩ := List.mem_zipIdx_iff_le_and_getElem?_sub.1 hy
    split at hf
    · cases hf
    · rename_i hp
      cases hf
      refine ⟨n, ?_, Bool.not_eq_true _ ▸ hp⟩
      simpa using hn
  · rintro ⟨n, hn, hp⟩
    refine ⟨(n, o + l), List.mem_zipIdx_iff_le_and_getElem?_sub.2
      ⟨by simp, by simpa using hn⟩, by simp [hp]⟩

theorem Telescope.le_of_mem_nestPositions {y : Nat} {ns : List (Nest Name)} {o : Nat}
    (h : y ∈ Telescope.nestPositions ns o) : o ≤ y := by
  obtain ⟨⟨n, l⟩, hy, hf⟩ := List.mem_filterMap.1 h
  have hl := (List.mem_zipIdx hy).1
  split at hf
  · cases hf
  · cases hf
    exact hl

theorem Telescope.length_nestPositions : (ns : List (Nest Name)) → (ps : List Parameter) →
    ns.length = ps.length → (o : Nat) →
      (Telescope.nestPositions ns o).length = (Telescope.nestResultParams ns ps).length
  | [], [], _, _ => rfl
  | .plain :: ns, _ :: ps, h, o => Telescope.length_nestPositions ns ps (Nat.succ.inj h) (o + 1)
  | .direct _ :: ns, _ :: ps, h, o | .inst _ :: ns, _ :: ps, h, o =>
    congrArg (· + 1) (Telescope.length_nestPositions ns ps (Nat.succ.inj h) (o + 1))

theorem Telescope.filterMap_eq_map_nestPositions {β : Type} (f : Nat → β)
    (ns : List (Nest Name)) (o : Nat) :
    (ns.zipIdx o).filterMap (fun y => if y.1.isPlain then none else some (f y.2)) =
      (Telescope.nestPositions ns o).map f := by
  rw [Telescope.nestPositions, List.map_filterMap]
  congr 1
  funext y
  split <;> rfl

/-- The parameters of the recursive results of the constructor `c` at the instance `I`, in a block
whose types have the names `names`. -/
abbrev Constructor.nestResultParams {j g k' : Nat} {Δ : Scope} (c : Constructor j g k' Δ)
    (I : Instance j g) (names : List Name) : List Parameter :=
  Telescope.nestResultParams ((c.fields I).nest names) (c.params I)

/-! ## Nesting of the Destructors of a Block

The variables of the scope of the destructors have a position when they are parameters in which
their type is strictly positive, and the result of a destructor has a position when one of them
occurs in it. -/

/-- `nest_Π`: the nestings of the variables of the scope of a type that is strictly positive in the
parameters `positive`, by their positions: each of these parameters has a position that holds it,
and the other variables have none.
RFC: `\mathsf{nest}_\Pi` -/
def Nesting.ofPositive {Γ : Scope} (positive : Nat → Bool) : Nesting Nat Γ := fun x =>
  if positive x.level then .direct x.level else .plain

/-- `nest_{𝒟; Π}(d̄)`: whether the result of each destructor has a position, in order, where `Λ`
gives the nestings of the variables of the scope of the destructors, those of the parameters in
which their type is strictly positive.
A destructor has no position, as the variables that the arguments of a destructor bind.
The RFC gives in one list the type of the block of a recursive destructor and the nesting of the
result of each other destructor.
The Lean reads the first from `Destructors.recursion`, and keeps of the second whether it has a
position, which is all that the rules read of it.
RFC: `\mathsf{nest}_B`
RFC: `\mathsf{nest}_{\bar d}` -/
def Destructors.nested : {Γ : Scope} → Nesting α Γ → {ns : List Name} → Destructors k Γ ns →
    List Bool
  | _, _, _, .nil => []
  | _, Λ, _, .cons (ps := ps) _ _ _ _ B _ _ ds =>
    (!(B.nest (fun _ => none) (Nesting.liftN ps.length @Λ)).isPlain) ::
      ds.nested (Nesting.lift @Λ)

/-- Whether the result of the destructor at each position of the destructors `d̄` has a position,
the first destructor at `0`, and none after its destructors. -/
def Destructors.nestedAt {Γ : Scope} {ns : List Name} (ν : Nesting α Γ)
    (ds : Destructors k Γ ns) : Nat → Bool :=
  fun i => ((ds.nested @ν)[i]?).getD false

/-- The nestings of the variables of the scope `Ξ` of a destructor, at its position in destructors
of the scope `Γ`, whose variables have the nestings `Λ`: the destructors before it have no position.
-/
def Destructors.Pos.nesting {α : Type} {k' : Nat} {d : Name} {p q ς : Grading.Grade}
    {ps : List Parameter} :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors k' Γ ns} → {Ξ : Scope} →
      {Θ : Telescope k' Ξ ps} → {B : Term k' (Ξ.extend ps.length)} →
      {ψ : ResultOwnership Grading.Grade ps.length} → Destructors.Pos d p q ς ds Ξ Θ B ψ →
        Nesting α Γ → Nesting α Ξ
  | _, _, _, _, _, _, _, .here, Λ => Λ
  | _, _, _, _, _, _, _, .there h, Λ => h.nesting (Nesting.lift @Λ)

/-- A function of the nestings that keeps none, applied to the nestings at the position of a
destructor. -/
theorem Destructors.Pos.nesting_apply {α β : Type} {s : Nest α → Nest β} (hs : s .plain = .plain)
    {k' : Nat} {d : Name} {p q ς : Grading.Grade} {ps : List Parameter} :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors k' Γ ns} → {Ξ : Scope} →
      {Θ : Telescope k' Ξ ps} → {B : Term k' (Ξ.extend ps.length)} →
      {ψ : ResultOwnership Grading.Grade ps.length} → {ν : Nesting α Γ} → {ν' : Nesting β Γ} →
      (h : Destructors.Pos d p q ς ds Ξ Θ B ψ) →
      (∀ (e : Scope.Entry) (x : Var Γ e), s (ν x) = ν' x) →
      ∀ (e : Scope.Entry) (x : Var Ξ e), s (h.nesting @ν x) = h.nesting @ν' x
  | _, _, _, _, _, _, _, _, _, .here, hν => hν
  | _, _, _, _, _, _, _, _, _, .there h, hν => h.nesting_apply hs (Nesting.lift_apply hs hν)

/-- The variables in scope at a destructor have no position when the variables of the scope of the
destructors have none. -/
theorem Destructors.Pos.nesting_plain {α : Type} {k' : Nat} {d : Name} {p q ς : Grading.Grade}
    {ps : List Parameter} {Γ Ξ : Scope} {ns : List Name} {ds : Destructors k' Γ ns}
    {Θ : Telescope k' Ξ ps} {B : Term k' (Ξ.extend ps.length)}
    {ψ : ResultOwnership Grading.Grade ps.length} (h : Destructors.Pos d p q ς ds Ξ Θ B ψ) :
    @Eq (Nesting α Ξ) (h.nesting Nesting.plain) Nesting.plain :=
  funext fun e => funext fun x =>
    (h.nesting_apply (α := α) (ν := Nesting.plain) (s := fun _ : Nest α => .plain) rfl
      (fun _ _ => rfl) e x).symm

/-- The nesting of the result of each destructor of a block whose types are named `names`, in order,
whose positions hold the names of these types: a recursive destructor has a position that holds the
type of its result, and a nested destructor holds types of the block in its result below other
declared types. -/
def Destructors.nest (names : List Name) :
    {Γ : Scope} → {ns : List Name} → Destructors k Γ ns → List (Nest Name)
  | _, _, .nil => []
  | _, _, .cons _ _ _ _ B _ _ ds => B.blockNest names :: ds.nest names

/-- The nesting of the result of the destructor at each position of the destructors `d̄`, the first
one at `0`, and no position after its destructors. -/
def Destructors.nestAt {Γ : Scope} {ns : List Name} (names : List Name)
    (ds : Destructors k Γ ns) : Nat → Nest Name :=
  fun i => ((ds.nest names)[i]?).getD .plain

/-- The nesting of the result of the destructor at each position of the destructors `d̄`, at the
marks `mark` and the nestings `Λ` of the variables of their scope, the first one at `0`, and no
position after its destructors. -/
def Destructors.nestInAt (mark : Name → Option α) :
    {Γ : Scope} → Nesting α Γ → {ns : List Name} → Destructors k Γ ns → Nat → Nest α
  | _, _, _, .nil, _ => .plain
  | _, Λ, _, .cons (ps := ps) _ _ _ _ B _ _ _, 0 => B.nest mark (Nesting.liftN ps.length @Λ)
  | _, Λ, _, .cons _ _ _ _ _ _ _ ds, i + 1 => ds.nestInAt mark (Nesting.lift @Λ) i

/-- No result of the destructors `d̄` holds a type of the block whose types are named `names`: none
of them is recursive or nested. -/
def Destructors.Plain {Γ : Scope} {ns : List Name} (names : List Name)
    (ds : Destructors k Γ ns) : Prop :=
  ∀ ν ∈ ds.nest names, ν = .plain

/-- Whether destructors are plain is decided by the nestings of their results, so that a case on it
needs no choice. -/
instance Destructors.decidablePlain {Γ : Scope} {ns : List Name} (names : List Name)
    (ds : Destructors k Γ ns) : Decidable (ds.Plain names) :=
  inferInstanceAs (Decidable (∀ ν ∈ ds.nest names, ν = .plain))

mutual

/-- The positions of the nesting `λ` hold the type `D` and no other type. -/
def Nest.HoldsOnly (D : Name) : Nest Name → Prop
  | .plain => True
  | .direct E => E = D
  | .inst ns => Nest.AllHoldOnly D ns

/-- The positions of each of the nestings `λ̄` hold the type `D` and no other type. -/
def Nest.AllHoldOnly (D : Name) : List (Nest Name) → Prop
  | [] => True
  | n :: ns => n.HoldsOnly D ∧ Nest.AllHoldOnly D ns

end

theorem Nest.AllHoldOnly.mem {D : Name} :
    {νs : List (Nest Name)} → Nest.AllHoldOnly D νs → ∀ {ν}, ν ∈ νs → ν.HoldsOnly D
  | _ :: _, ⟨h, _⟩, _, .head _ => h
  | _ :: _, ⟨_, h⟩, _, .tail _ hν => Nest.AllHoldOnly.mem h hν

/-- The results of the destructors `d̄` hold, among the types of the block whose types are named
`names`, the type `D` alone, directly or nested: a codata type whose destructors reach no other type
of its block, whose lifting is a block of one type. -/
def Destructors.HoldsOnly {Γ : Scope} {ns : List Name} (names : List Name) (D : Name)
    (ds : Destructors k Γ ns) : Prop :=
  ∀ ν ∈ ds.nest names, ν.HoldsOnly D

/-- The result of each destructor of `d̄` holds no type of the block whose types are named `names`,
or is the type `D` itself: the destructors are plain or recursive to `D`, and none is nested. -/
def Destructors.Direct {Γ : Scope} {ns : List Name} (names : List Name) (D : Name)
    (ds : Destructors k Γ ns) : Prop :=
  ∀ ν ∈ ds.nest names, ν = .plain ∨ ν = .direct D

/-- The nesting of the result of the destructor `d`, which the reduction of an observation of a
corecursor reads, no position when the destructors have no `d`. -/
def Destructors.resultNest (names : List Name) : {Γ : Scope} → {ns : List Name} →
    Destructors k Γ ns → Name → Nest Name
  | _, [], .nil, _ => .plain
  | _, d' :: _, .cons _ _ _ _ B _ _ ds, d =>
    if d' = d then B.blockNest names else ds.resultNest names d

/-- The nesting of the result of a destructor of distinct names is that of its result. -/
theorem Destructors.Pos.resultNest {d : Name} {p q ς : Grade} {ps : List Parameter}
    (names : List Name) :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors k Γ ns} → {Ξ : Scope} →
      {Θ : Telescope k Ξ ps} → {B : Term k (Ξ.extend ps.length)} →
      {ψ : ResultOwnership Grade ps.length} → ns.Nodup →
        Destructors.Pos d p q ς ds Ξ Θ B ψ → ds.resultNest names d = B.blockNest names
  | _, _, _, _, _, _, _, _, .here => by simp [Destructors.resultNest]
  | _, d' :: _, _, _, _, _, _, hn, .there h => by
    have hne : d' ≠ d := fun he => (List.nodup_cons.1 hn).1 (he ▸ h.mem)
    simp only [Destructors.resultNest, hne, ↓reduceIte]
    exact h.resultNest names (List.nodup_cons.1 hn).2

/-- The nesting at the position of a destructor is that of its result. -/
theorem Destructors.Pos.nestAt_index {d : Name} {p q ς : Grade} {ps : List Parameter}
    (names : List Name) :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors k Γ ns} → {Ξ : Scope} →
      {Θ : Telescope k Ξ ps} → {B : Term k (Ξ.extend ps.length)} →
      {ψ : ResultOwnership Grade ps.length} →
      (hpos : Destructors.Pos d p q ς ds Ξ Θ B ψ) → ds.nestAt names hpos.index = B.blockNest names
  | _, _, _, _, _, _, _, .here => rfl
  | _, _, _, _, _, _, _, .there h => h.nestAt_index names

/-- A codata type of the block has, at the instance `I`, a destructor whose result holds a type of
the block, recursive or nested, whose branch in a corecursor gives positions. -/
def TypeDeclaration.HasPositions (decl : TypeDeclaration) (I : Instance decl.sorts decl.grades) :
    Prop :=
  ∃ (j : Nat) (T : CodataType decl.sorts decl.grades decl.levels decl.scope) (i : Nat),
    decl.codataTypes[j]? = some T ∧ (T.body I).nestAt decl.names i ≠ .plain

/-- The codata type `D` of the block has no nested destructor, and no recursive destructor to
another type of the block, at any instance. -/
def TypeDeclaration.DirectCodata (decl : TypeDeclaration) (D : Name) : Prop :=
  ∀ T ∈ decl.codataTypes, T.name = D → ∀ I, (T.body I).Direct decl.names D

/-- The nesting `λ` holds the position `a`, itself or below an instance. -/
inductive Nest.Holds (a : α) : Nest α → Prop where
  /-- The position itself. -/
  | direct : Nest.Holds a (.direct a)
  /-- A position of an argument of an instance. -/
  | inst {ν : Nest α} {νs : List (Nest α)} (hν : ν ∈ νs) (h : Nest.Holds a ν) :
      Nest.Holds a (.inst νs)

/-- The nesting of an instance holds what the nestings of its arguments hold. -/
theorem Nest.Holds.ofArgs {a : α} {ν : Nest α} {νs : List (Nest α)} (hν : ν ∈ νs)
    (h : ν.Holds a) : (Nest.ofArgs νs).Holds a := by
  unfold Nest.ofArgs
  split
  · next hall =>
    rw [Nest.isPlain_iff.1 (List.all_eq_true.1 hall ν hν)] at h
    exact nomatch h
  · exact .inst hν h

theorem Nest.Holds.of_ofArgs {a : α} {νs : List (Nest α)}
    (h : (Nest.ofArgs νs).Holds a) : ∃ ν ∈ νs, ν.Holds a := by
  unfold Nest.ofArgs at h
  split at h
  · cases h
  · cases h with
    | inst hν h => exact ⟨_, hν, h⟩

/-- A type that the nesting of an argument of an instance holds is held by that of the
instance. -/
theorem Term.holds_of_mem_nest {names : List Name} {Γ Δ : Scope} {E D : Name}
    (hE : E ∉ names) {qs : List Quality} {ls : List (Level k)} {ps : List Grade}
    {as : InstanceArgs k Γ Δ} {ν : Nest Name}
    (hν : ν ∈ as.nest (Nest.marks names id) Nesting.plain) (h : ν.Holds D) :
    ((Term.inst E qs ls ps as).blockNest names).Holds D := by
  have hn : (Term.inst E qs ls ps as).blockNest names =
      Nest.ofArgs (as.nest (Nest.marks names id) Nesting.plain) := by
    simp only [Term.blockNest, Term.nest, Nest.marks, hE, ↓reduceIte]
  exact hn ▸ h.ofArgs hν

/-- The nestings of arguments contain that of their last one. -/
theorem InstanceArgs.blockNest_mem_nest (names : List Name) {Γ Δ : Scope} {e : Scope.Entry}
    (as : InstanceArgs k Γ Δ) (B : Term k (Γ.extend e.params.length)) :
    B.blockNest names ∈ (as.snoc B).nest (Nest.marks names id) Nesting.plain := by
  rw [InstanceArgs.nest, Nesting.liftN_plain_eq]
  exact .head _

/-- The codata type `E` of the block reaches the type `D` at the instance `I`: `D` is `E` itself, or
the result of a destructor of a type that `E` reaches holds `D`, directly or nested. -/
inductive TypeDeclaration.Reaches (decl : TypeDeclaration)
    (I : Instance decl.sorts decl.grades) (E : Name) : Name → Prop where
  /-- The type itself. -/
  | refl : decl.Reaches I E E
  /-- A type that the result of a destructor of a type reached holds. -/
  | step {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {ν : Nest Name}
      {D : Name} (h : decl.Reaches I E T.name) (hT : T ∈ decl.codataTypes)
      (hν : ν ∈ (T.body I).nest decl.names) (hD : ν.Holds D) : decl.Reaches I E D

mutual

/-- A nesting that holds one type holds no other one. -/
theorem Nest.HoldsOnly.eq {D E : Name} : {ν : Nest Name} → ν.HoldsOnly D → ν.Holds E → E = D
  | .direct _, h, .direct => h
  | .inst _, h, .inst hν hE => Nest.AllHoldOnly.eq h hν hE

theorem Nest.AllHoldOnly.eq {D E : Name} :
    {νs : List (Nest Name)} → Nest.AllHoldOnly D νs → ∀ {ν}, ν ∈ νs → ν.Holds E → E = D
  | _ :: _, ⟨h, _⟩, _, .head _, hE => Nest.HoldsOnly.eq h hE
  | _ :: _, ⟨_, h⟩, _, .tail _ hν, hE => Nest.AllHoldOnly.eq h hν hE

end

/-- A codata type whose destructors hold no other type of the block reaches only itself. -/
theorem TypeDeclaration.reaches_iff_of_holdsOnly {decl : TypeDeclaration} {E D : Name}
    {I : Instance decl.sorts decl.grades}
    (honly : ∀ T ∈ decl.codataTypes, T.name = E → (T.body I).HoldsOnly decl.names E) :
    decl.Reaches I E D ↔ D = E := by
  refine ⟨fun h => ?_, fun h => h ▸ .refl⟩
  induction h with
  | refl => rfl
  | step _ hT hν hD ih => exact (honly _ hT ih _ hν).eq hD

/-- A codata type of the block has, at the instance `I`, a nested destructor, whose result holds
types of the block below other declared types. -/
def TypeDeclaration.HasNested (decl : TypeDeclaration) (I : Instance decl.sorts decl.grades) :
    Prop :=
  ∃ (j : Nat) (T : CodataType decl.sorts decl.grades decl.levels decl.scope) (i : Nat)
    (νs : List (Nest Name)),
    decl.codataTypes[j]? = some T ∧ (T.body I).nestAt decl.names i = .inst νs

/-! ## Recursive Fields

The nesting of the type of a field is a type of the block exactly when the field is recursive, and
this type is the one that the recursion of the fields gives, so that it is a name of the block.
Such a type is an instance of this type of the block, and holds its mark at any marks of the block.
-/

theorem Nest.ofArgs_ne_direct (ns : List (Nest α)) (a : α) : Nest.ofArgs ns ≠ .direct a := by
  unfold Nest.ofArgs
  split <;> exact fun h => nomatch h

/-- An instance whose nesting is a position is an instance of a type that has a mark, which the
position holds. -/
theorem Term.mark_of_nest_direct {Γ Δ : Scope} {mark : Name → Option α} {Λ : Nesting α Γ} {a : α}
    {D : Name} {qs : List Quality} {ls : List (Level k)} {ps : List Grade}
    {as : InstanceArgs k Γ Δ} (h : (Term.inst D qs ls ps as).nest mark @Λ = .direct a) :
    mark D = some a := by
  rw [Term.nest] at h
  cases hD : mark D with
  | none => exact absurd (by rwa [hD] at h) (Nest.ofArgs_ne_direct _ a)
  | some _ => rw [hD] at h; cases h; rfl

theorem Term.blockNest_eq_direct {Γ : Scope} {names : List Name} {D : Name} :
    (A : Term k Γ) → (A.blockNest names = .direct D ↔ A.blockName names = some D)
  | .inst D' _ _ _ as => by
    unfold Term.blockNest Term.blockName
    rw [Term.nest]
    by_cases hD : D' ∈ names
    · simp only [Nest.marks, id, hD, ite_true, Nest.direct.injEq, Option.some.injEq]
    · simp only [Nest.marks, hD, ite_false, reduceCtorEq, iff_false]
      exact Nest.ofArgs_ne_direct _ _
  | .var .. | .sort _ | .const .. | .ctor .. | .recursor .. | .obs .. | .corec .. | .equality ..
  | .refl .. | .transp .. | .propExt .. | .coind .. =>
    ⟨(fun h => nomatch h), fun h => nomatch h⟩

theorem Term.blockName_eq_none_of_plain {Γ : Scope} {names : List Name} {A : Term k Γ}
    (h : A.blockNest names = .plain) : A.blockName names = none := by
  cases hA : A.blockName names with
  | none => rfl
  | some D => rw [(Term.blockNest_eq_direct A).2 hA] at h; cases h

/-- A type whose nesting in the block is a position is an instance of a type of the block. -/
theorem Term.blockNest_direct_inv {k : Nat} {Γ : Scope} {names : List Name} {D : Name} :
    (A : Term k Γ) → A.blockNest names = .direct D →
      D ∈ names ∧ ∃ (qs : List Quality) (ls : List (Level k)) (ps : List Grade) (Δ : Scope)
        (as : InstanceArgs k Γ Δ), A = .inst D qs ls ps as
  | .inst D' qs ls ps as, h => by
    unfold Term.blockNest at h
    rw [Term.nest] at h
    by_cases hD : D' ∈ names
    · simp only [Nest.marks, id, hD, ite_true, Nest.direct.injEq] at h
      subst h
      exact ⟨hD, qs, ls, ps, _, as, rfl⟩
    · simp only [Nest.marks, hD, ite_false] at h
      exact absurd h (Nest.ofArgs_ne_direct _ _)
  | .var _ _, h => nomatch h
  | .sort _, h | .const .., h | .ctor .., h | .recursor .., h | .obs .., h | .corec .., h
  | .equality .., h | .refl .., h | .transp .., h | .propExt .., h | .coind .., h => nomatch h

/-- A type whose nesting in the block is a position holds the mark of its type at any marks of the
block, and no position without them. -/
theorem Term.nest_marks_of_blockNest_direct {α : Type} {k : Nat} {Γ : Scope} (names : List Name)
    (f : Name → α) (Λ : Nesting α Γ) {D : Name} {A : Term k Γ}
    (h : A.blockNest names = .direct D) :
    A.nest (Nest.marks names f) @Λ = .direct (f D) ∧
      ∀ y, A.nest (fun _ => none) @Λ ≠ .direct y := by
  obtain ⟨hD, qs, ls, ps, Δ, as, rfl⟩ := Term.blockNest_direct_inv A h
  refine ⟨?_, fun y => ?_⟩
  · simp only [Term.nest, Nest.marks, hD, ite_true]
  · simp only [Term.nest]
    exact Nest.ofArgs_ne_direct _ _

/-- A type holds no type of the block when its nesting at some marks of the block is plain. -/
theorem Term.blockNest_eq_plain_of_marks {α : Type} {k : Nat} {Γ : Scope} {names : List Name}
    {f : Name → α} {Λ : Nesting α Γ} {A : Term k Γ}
    (hA : A.nest (Nest.marks names f) @Λ = .plain) : A.blockNest names = .plain :=
  Nest.isPlain_iff.1 (Term.nest_marks_isPlain_mono (fun D hD => by
    unfold Nest.marks at hD ⊢
    split <;> simp_all) (fun _ _ _ => rfl) A (Nest.isPlain_iff.2 hA))

theorem Telescope.nestAt_eq_direct {Γ : Scope} {names : List Name} {D : Name} :
    {ps : List Parameter} → (Θ : Telescope k Γ ps) → (i : Nat) →
      (Θ.nestAt names i = .direct D ↔ Θ.recursionAt names i = some D)
  | [], .nil, _ => ⟨(fun h => nomatch h), fun h => nomatch h⟩
  | _ :: _, .cons _ _ A _, 0 => Term.blockNest_eq_direct A
  | _ :: _, .cons _ _ _ Θ, i + 1 => Telescope.nestAt_eq_direct Θ i

/-- The type of the block that a field whose type has the nesting `λ` is a recursive field of: the
type that its position holds, and none for the other nestings. -/
def Nest.blockName : Nest Name → Option Name
  | .direct D => some D
  | _ => none

theorem Telescope.recursion_eq_map_nest {Γ : Scope} (names : List Name) :
    {ps : List Parameter} → (Θ : Telescope k Γ ps) →
      Θ.recursion names = (Θ.nest names).map Nest.blockName
  | [], .nil => rfl
  | _ :: _, .cons _ _ A Θ => by
    show A.blockName names :: Θ.recursion names =
      Nest.blockName (A.blockNest names) :: (Θ.nest names).map Nest.blockName
    rw [Telescope.recursion_eq_map_nest names Θ]
    congr 1
    cases hN : A.blockNest names with
    | direct D => exact (Term.blockNest_eq_direct A).1 hN
    | plain | inst _ =>
      cases hA : A.blockName names with
      | none => rfl
      | some D => rw [(Term.blockNest_eq_direct A).2 hA] at hN; cases hN

theorem Telescope.mem_names_of_direct_mem {Γ : Scope} {names : List Name} {D : Name}
    {ps : List Parameter} {Θ : Telescope k Γ ps} (h : .direct D ∈ Θ.nest names) : D ∈ names :=
  Telescope.mem_recursion
    ((Telescope.recursion_eq_map_nest names Θ) ▸ List.mem_map_of_mem (f := Nest.blockName) h)

theorem Destructors.recursion_eq_map_nest (names : List Name) :
    {Γ : Scope} → {ns : List Name} → (ds : Destructors k Γ ns) →
      ds.recursion names = (ds.nest names).map Nest.blockName
  | _, _, .nil => rfl
  | _, _, .cons _ _ _ _ B _ _ ds => by
    show B.blockName names :: ds.recursion names =
      Nest.blockName (B.blockNest names) :: (ds.nest names).map Nest.blockName
    rw [Destructors.recursion_eq_map_nest names ds]
    congr 1
    cases hN : B.blockNest names with
    | direct D => exact (Term.blockNest_eq_direct B).1 hN
    | plain | inst _ =>
      cases hB : B.blockName names with
      | none => rfl
      | some D => rw [(Term.blockNest_eq_direct B).2 hB] at hN; cases hN

theorem Destructors.nestAt_eq_direct {names : List Name} {D : Name} :
    {Γ : Scope} → {ns : List Name} → (ds : Destructors k Γ ns) → (i : Nat) →
      (ds.nestAt names i = .direct D ↔ ds.recursionAt names i = some D)
  | _, _, .nil, _ => ⟨(fun h => nomatch h), fun h => nomatch h⟩
  | _, _, .cons _ _ _ _ B _ _ _, 0 => Term.blockNest_eq_direct B
  | _, _, .cons _ _ _ _ _ _ _ ds, i + 1 => Destructors.nestAt_eq_direct ds i

/-- Destructors none of which is recursive or nested have no recursive destructor. -/
theorem Destructors.Plain.recursion {Γ : Scope} {ns : List Name} {names : List Name}
    {ds : Destructors k Γ ns} (h : ds.Plain names) : ∀ r ∈ ds.recursion names, r = none := by
  intro r hr
  rw [Destructors.recursion_eq_map_nest] at hr
  obtain ⟨ν, hν, rfl⟩ := List.mem_map.1 hr
  rw [h ν hν]
  rfl

theorem Destructors.Plain.nestAt {Γ : Scope} {ns : List Name} {names : List Name}
    {ds : Destructors k Γ ns} (h : ds.Plain names) (i : Nat) : ds.nestAt names i = .plain := by
  unfold Destructors.nestAt
  cases hi : (ds.nest names)[i]? with
  | none => rfl
  | some ν => exact h ν (List.mem_of_getElem? hi)

/-- The result of a destructor of plain destructors holds no type of the block. -/
theorem Destructors.Plain.pos {Γ : Scope} {ns : List Name} {names : List Name}
    {ds : Destructors k Γ ns} (h : ds.Plain names) {d : Name} {p q ς : Grading.Grade}
    {ps : List Parameter} {Ξ : Scope} {Θ : Telescope k Ξ ps} {B : Term k (Ξ.extend ps.length)}
    {ψ : ResultOwnership Grading.Grade ps.length} (hpos : Destructors.Pos d p q ς ds Ξ Θ B ψ) :
    B.blockNest names = .plain :=
  (hpos.nestAt_index names).symm.trans (h.nestAt _)

theorem Destructors.Plain.cons_inv {Γ : Scope} {ns : List Name} {names : List Name} {d : Name}
    {ps : List Parameter} {p q ς : Grading.Grade} {Θ : Telescope k Γ ps}
    {B : Term k (Γ.extend ps.length)} {κ : Universe k}
    {ψ : ResultOwnership Grading.Grade ps.length} {ds : Destructors k (.secondOrder ps ψ :: Γ) ns}
    (h : (Destructors.cons (d := d) p q ς Θ B κ ψ ds).Plain names) :
    B.blockNest names = .plain ∧ ds.Plain names :=
  ⟨h _ (List.mem_cons_self ..), fun ν hν => h ν (List.mem_cons_of_mem _ hν)⟩

/-- The results of destructors none of which is recursive or nested have the same nestings at any
marks of their block. -/
theorem Destructors.Plain.nestInAt_marks {α : Type} {names : List Name} (f : Name → α) :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors k Γ ns} → ds.Plain names →
      (Λ : Nesting α Γ) → (i : Nat) →
      ds.nestInAt (Nest.marks names f) @Λ i = ds.nestInAt (fun _ => none) @Λ i
  | _, _, .nil, _, _, _ => rfl
  | _, _, .cons _ _ _ _ B _ _ _, h, _, 0 =>
    Term.nest_marks_of_blockNest names f (fun _ _ => rfl) _ B h.cons_inv.1
  | _, _, .cons _ _ _ _ _ _ _ _, h, _, i + 1 => h.cons_inv.2.nestInAt_marks f _ i

/-- Destructors none of which is recursive or nested hold any type of their block alone. -/
theorem Destructors.Plain.holdsOnly {Γ : Scope} {ns : List Name} {names : List Name}
    {ds : Destructors k Γ ns} (h : ds.Plain names) (D : Name) : ds.HoldsOnly names D :=
  fun ν hν => (h ν hν) ▸ trivial

/-- The result of a destructor of destructors that hold the type `D` alone holds `D` alone. -/
theorem Destructors.HoldsOnly.pos {names : List Name} {D d : Name} {p q ς : Grading.Grade}
    {ps : List Parameter} :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors k Γ ns} → {Ξ : Scope} →
      {Θ : Telescope k Ξ ps} → {B : Term k (Ξ.extend ps.length)} →
      {ψ : ResultOwnership Grading.Grade ps.length} → ds.HoldsOnly names D →
        Destructors.Pos d p q ς ds Ξ Θ B ψ → (B.blockNest names).HoldsOnly D
  | _, _, _, _, _, _, _, h, .here => h _ List.mem_cons_self
  | _, _, _, _, _, _, _, h, .there hpos =>
    Destructors.HoldsOnly.pos (fun ν hν => h ν (List.mem_cons_of_mem _ hν)) hpos

/-- Destructors with a result that is another type `E` of the block do not hold `D` alone. -/
theorem Destructors.not_holdsOnly_of_direct {Γ : Scope} {ns : List Name} {names : List Name}
    {ds : Destructors k Γ ns} {D E d : Name} {p q ς : Grading.Grade} {ps : List Parameter}
    {Ξ : Scope} {Θ : Telescope k Ξ ps} {B : Term k (Ξ.extend ps.length)}
    {ψ : ResultOwnership Grading.Grade ps.length} (hpos : Destructors.Pos d p q ς ds Ξ Θ B ψ)
    (hB : B.blockNest names = .direct E) (hE : E ≠ D) : ¬ ds.HoldsOnly names D :=
  fun h => by
    have h' := h.pos hpos
    rw [hB] at h'
    exact hE h'

/-- Destructors with a result that nests another type `E` of the block do not hold `D` alone. -/
theorem Destructors.not_holdsOnly_of_nested {Γ : Scope} {ns : List Name} {names : List Name}
    {ds : Destructors k Γ ns} {D E d : Name} {p q ς : Grading.Grade} {ps : List Parameter}
    {Ξ : Scope} {Θ : Telescope k Ξ ps} {B : Term k (Ξ.extend ps.length)}
    {ψ : ResultOwnership Grading.Grade ps.length} (hpos : Destructors.Pos d p q ς ds Ξ Θ B ψ)
    {νs : List (Nest Name)} (hB : B.blockNest names = .inst νs)
    (hν : Nest.direct E ∈ νs) (hE : E ≠ D) : ¬ ds.HoldsOnly names D := by
  intro h
  have hall : Nest.AllHoldOnly D νs := by
    have h' := h.pos hpos
    rw [hB] at h'
    exact h'
  exact hE (Nest.AllHoldOnly.mem hall hν)

/-- No result of destructors none of which is recursive or nested has a position. -/
theorem Destructors.Plain.resultNest {names : List Name} (e : Name) :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors k Γ ns} → ds.Plain names →
      ds.resultNest names e = .plain
  | _, [], .nil, _ => rfl
  | _, d' :: _, .cons _ _ _ _ _ _ _ _, h => by
    by_cases he : d' = e
    · simp only [Destructors.resultNest, he, ↓reduceIte]
      exact h.cons_inv.1
    · simp only [Destructors.resultNest, he, ↓reduceIte]
      exact Destructors.Plain.resultNest e h.cons_inv.2

theorem Destructors.Direct.cons_inv {Γ : Scope} {ns : List Name} {names : List Name} {D d : Name}
    {ps : List Parameter} {p q ς : Grading.Grade} {Θ : Telescope k Γ ps}
    {B : Term k (Γ.extend ps.length)} {κ : Universe k}
    {ψ : ResultOwnership Grading.Grade ps.length} {ds : Destructors k (.secondOrder ps ψ :: Γ) ns}
    (h : (Destructors.cons (d := d) p q ς Θ B κ ψ ds).Direct names D) :
    (B.blockNest names = .plain ∨ B.blockNest names = .direct D) ∧ ds.Direct names D :=
  ⟨h _ (List.mem_cons_self ..), fun ν hν => h ν (List.mem_cons_of_mem _ hν)⟩

/-- The nestings of destructors contain that of the result of each destructor. -/
theorem Destructors.Pos.mem_nest (names : List Name) {d : Name} {p q ς : Grading.Grade}
    {ps : List Parameter} :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors k Γ ns} → {Ξ : Scope} →
      {Θ : Telescope k Ξ ps} → {B : Term k (Ξ.extend ps.length)} →
      {ψ : ResultOwnership Grading.Grade ps.length} →
        Destructors.Pos d p q ς ds Ξ Θ B ψ → B.blockNest names ∈ ds.nest names
  | _, _, _, _, _, _, _, .here => List.mem_cons_self
  | _, _, _, _, _, _, _, .there hpos => List.mem_cons_of_mem _ (hpos.mem_nest names)

/-- The result of a destructor of direct destructors is plain or the type `D`. -/
theorem Destructors.Direct.pos {names : List Name} {D d : Name} {p q ς : Grading.Grade}
    {ps : List Parameter} {Γ : Scope} {ns : List Name} {ds : Destructors k Γ ns} {Ξ : Scope}
    {Θ : Telescope k Ξ ps} {B : Term k (Ξ.extend ps.length)}
    {ψ : ResultOwnership Grading.Grade ps.length} (h : ds.Direct names D)
    (hpos : Destructors.Pos d p q ς ds Ξ Θ B ψ) :
    B.blockNest names = .plain ∨ B.blockNest names = .direct D :=
  h _ (hpos.mem_nest names)

/-- Destructors whose result of each destructor is plain or the type `D` are direct to `D`. -/
theorem Destructors.Direct.of_pos {names : List Name} {D : Name} :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors k Γ ns} →
      (∀ (d : Name) (p q ς : Grading.Grade) (ps : List Parameter) (Ξ : Scope)
        (Θ : Telescope k Ξ ps) (B : Term k (Ξ.extend ps.length))
        (ψ : ResultOwnership Grading.Grade ps.length), Destructors.Pos d p q ς ds Ξ Θ B ψ →
          B.blockNest names = .plain ∨ B.blockNest names = .direct D) →
        ds.Direct names D
  | _, _, .nil, _ => fun _ h => nomatch h
  | _, _, .cons p q ς Θ B _ ψ _, h => fun _ hν => by
    rcases List.mem_cons.1 hν with rfl | hν
    · exact h _ p q ς _ _ Θ B ψ .here
    · exact Destructors.Direct.of_pos
        (fun d p q ς ps Ξ Θ B ψ hpos => h d p q ς ps Ξ Θ B ψ (.there hpos)) _ hν

/-- The nesting at each position of direct destructors is plain or the type `D`. -/
theorem Destructors.Direct.nestAt {Γ : Scope} {ns : List Name} {names : List Name} {D : Name}
    {ds : Destructors k Γ ns} (h : ds.Direct names D) (i : Nat) :
    ds.nestAt names i = .plain ∨ ds.nestAt names i = .direct D := by
  unfold Destructors.nestAt
  cases hi : (ds.nest names)[i]? with
  | none => exact .inl rfl
  | some ν => exact h ν (List.mem_of_getElem? hi)

end Sic.Core
