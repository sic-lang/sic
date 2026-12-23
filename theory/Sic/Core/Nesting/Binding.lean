module

public import Sic.Core.Nesting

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

theorem Nest.length_bindList (f : α → Nest β) : (ns : List (Nest α)) →
    (Nest.bindList f ns).length = ns.length
  | [] => rfl
  | _ :: ns => congrArg (· + 1) (Nest.length_bindList f ns)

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

theorem innerNesting_bind {β γ : Type} {Δ : Scope} (g : β ⊕ Name → Nest γ) (νs : List (Nest β))
    (e : Scope.Entry) (x : Var Δ e) :
    (innerNesting νs x).bind g = Nesting.ofArgs (Nest.bindList (fun b => g (.inl b)) νs) x := by
  rw [innerNesting, Nesting.map, Nest.map_bind, Nesting.ofArgs_bind]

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

theorem Nesting.ofArgs_plain_of_ofArgs {α : Type} {μs μs' : List (Nest α)}
    (h : Nest.ofArgs μs = Nest.ofArgs μs') {Γ : Scope} {e : Scope.Entry} {y : Var Γ e}
    (hy : Nesting.ofArgs μs y = .plain) : Nesting.ofArgs μs' y = .plain := by
  unfold Nest.ofArgs at h
  split at h <;> split at h
  · exact Nesting.ofArgs_all_plain ‹_› e y
  · cases h
  · cases h
  · exact Nest.inst.inj h ▸ hy

mutual

/-- A nesting whose positions `q` all replace by none has none for `g` when `g` replaces by none
those that `q` does. -/
theorem Nest.bind_plain_of {β γ δ : Type} {q : β → Nest γ} {g : β → Nest δ}
    (h : ∀ b, q b = .plain → g b = .plain) :
    (ν : Nest β) → ν.bind q = .plain → ν.bind g = .plain
  | .plain, _ => rfl
  | .direct b, hq => h b hq
  | .inst νs, hq => by
    refine ite_eq_left (Nest.bindList_plain_of h νs ?_)
    have hq : Nest.ofArgs (Nest.bindList q νs) = .plain := hq
    unfold Nest.ofArgs at hq
    split at hq
    · assumption
    · cases hq

theorem Nest.bindList_plain_of {β γ δ : Type} {q : β → Nest γ} {g : β → Nest δ}
    (h : ∀ b, q b = .plain → g b = .plain) : (νs : List (Nest β)) →
    (Nest.bindList q νs).all Nest.isPlain = true → (Nest.bindList g νs).all Nest.isPlain = true
  | [], _ => rfl
  | ν :: νs, hq => by
    rw [Nest.bindList, List.all_cons, Bool.and_eq_true] at hq ⊢
    exact ⟨Nest.isPlain_iff.2 (Nest.bind_plain_of h ν (Nest.isPlain_iff.1 hq.1)),
      Nest.bindList_plain_of h νs hq.2⟩

end

mutual

/-- A nesting whose positions are all replaced by none has none. -/
theorem Nest.bind_plain {α β : Type} : (ν : Nest α) → ν.bind (fun _ => (.plain : Nest β)) = .plain
  | .plain | .direct _ => rfl
  | .inst νs => ite_eq_left (Nest.bindList_plain νs)

theorem Nest.bindList_plain {α β : Type} : (νs : List (Nest α)) →
    (Nest.bindList (fun _ => (.plain : Nest β)) νs).all Nest.isPlain = true
  | [] => rfl
  | ν :: νs => by
    rw [Nest.bindList, List.all_cons, Nest.bind_plain ν, Nest.bindList_plain νs]
    rfl

end

/-! ## Types Without Bound Positions -/

theorem Nesting.liftN_bind_plain {f : α → Nest β} : {Γ : Scope} → (n : Nat) →
    {ν : Nesting α Γ} → (∀ (e : Scope.Entry) (x : Var Γ e), (ν x).bind f = .plain) →
    ∀ (e : Scope.Entry) (x : Var (Γ.extend n) e), (Nesting.liftN n @ν x).bind f = .plain
  | _, 0, _, h => h
  | _, n + 1, _, h => Nesting.liftN_bind_plain n fun _ x =>
    match x with
    | .zero => rfl
    | .succ x => h _ x

theorem Nest.marks_bind_plain {f : α → Nest β} {names : List Name} {u : Name → α}
    (h : ∀ D, f (u D) = .plain) (D : Name) (b : α) (hb : Nest.marks names u D = some b) :
    f b = .plain := by
  unfold Nest.marks at hb
  split at hb <;> cases hb
  exact h D

mutual

/-- The nesting of a type has no position once `f` replaces those of the marks and of the variables
by none. -/
theorem Term.nest_bind_plain {f : α → Nest β} {m : Name → Option α}
    (hm : ∀ D a, m D = some a → f a = .plain) :
    {Γ : Scope} → {ν : Nesting α Γ} → (∀ (e : Scope.Entry) (x : Var Γ e), (ν x).bind f = .plain) →
      (A : Term k Γ) → (A.nest m @ν).bind f = .plain
  | _, _, h, .var x _ => h _ x
  | _, ν, h, .inst D _ _ _ as => by
    rw [Term.nest]
    cases hD : m D with
    | some a => exact hm D a hD
    | none =>
      have := InstanceArgs.nest_bind_plain hm h as
      show (Nest.ofArgs _).bind f = .plain
      rw [Nest.ofArgs_bind, Nest.ofArgs, ite_eq_left this]
  | _, _, _, .sort _ => rfl
  | _, _, _, .const _ _ _ _ => rfl
  | _, _, _, .ctor _ _ _ _ _ _ _ => rfl
  | _, _, _, .recursor _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | _, _, _, .obs _ _ _ _ _ _ _ _ => rfl
  | _, _, _, .corec _ _ _ _ _ _ _ _ _ => rfl
  | _, _, _, .equality .. | _, _, _, .refl ..
  | _, _, _, .transp .. | _, _, _, .propExt .. | _, _, _, .coind .. => rfl

/-- The nestings of arguments have no position once `f` replaces those of the marks and of the
variables by none. -/
theorem InstanceArgs.nest_bind_plain {f : α → Nest β} {m : Name → Option α}
    (hm : ∀ D a, m D = some a → f a = .plain) :
    {Γ Δ : Scope} → {ν : Nesting α Γ} →
      (∀ (e : Scope.Entry) (x : Var Γ e), (ν x).bind f = .plain) → (as : InstanceArgs k Γ Δ) →
      (Nest.bindList f (as.nest m @ν)).all Nest.isPlain = true
  | _, _, _, _, .nil => rfl
  | _, _, ν, h, .snoc as B => by
    rw [InstanceArgs.nest, Nest.bindList, List.all_cons, InstanceArgs.nest_bind_plain hm h as,
      Term.nest_bind_plain hm (Nesting.liftN_bind_plain _ h) B]
    rfl

end

/-- The nesting of a type that holds no type of the block, whose positions `f` replaces, is its
nesting at the variables whose positions `f` replaces, without marks. -/
theorem Term.nest_marks_bind_of_plain {names : List Name} {Γ : Scope}
    {B : Term k Γ} (hB : B.blockNest names = .plain) (f : α → Nest β) (u : Name → α)
    {ν : Nesting α Γ} {Λ : Nesting β Γ}
    (hν : ∀ (e : Scope.Entry) (x : Var Γ e), (ν x).bind f = Λ x) :
    (B.nest (Nest.marks names u) @ν).bind f = B.nest (fun _ => none) @Λ := by
  rw [Term.nest_marks_of_blockNest names u (fun _ _ => rfl) _ _ hB]
  exact Term.nest_bind f (fun _ => .inl ⟨rfl, rfl⟩) hν B

/-! ## Destructors and Fields of a Block -/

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

/-- The nestings of the results of destructors are those whose positions `f` replaces when they
are so at each destructor. -/
theorem Destructors.nestInAt_bind_of_pos {f : α → Nest β}
    {m : Name → Option α} {m' : Name → Option β} :
    {Γ : Scope} → {ns : List Name} → (ds : Destructors k Γ ns) → {ν : Nesting α Γ} →
      {Λ : Nesting β Γ} →
      (∀ {d : Name} {p q ς : Grade} {ps : List Parameter} {Ξ : Scope} {Θ : Telescope k Ξ ps}
        {B : Term k (Ξ.extend ps.length)} {ψ : ResultOwnership Grade ps.length}
        (hpos : ds.Pos d p q ς Ξ Θ B ψ),
        B.nest m' (Nesting.liftN ps.length (hpos.nesting @Λ)) =
          (B.nest m (Nesting.liftN ps.length (hpos.nesting @ν))).bind f) →
      ∀ i, ds.nestInAt m' @Λ i = (ds.nestInAt m @ν i).bind f
  | _, _, .nil, _, _, _, _ => rfl
  | _, _, .cons _ _ _ _ _ _ _ _, _, _, h, 0 => h .here
  | _, _, .cons _ _ _ _ _ _ _ ds, _, _, h, i + 1 =>
    ds.nestInAt_bind_of_pos (fun hpos => h (.there hpos)) i

theorem Destructors.Pos.nesting_bind_plain {f : α → Nest β} {d : Name}
    {p q ς : Grade} {ps : List Parameter} :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors k Γ ns} → {Ξ : Scope} →
      {Θ : Telescope k Ξ ps} → {B : Term k (Ξ.extend ps.length)} →
      {ψ : ResultOwnership Grade ps.length} → {ν : Nesting α Γ} →
      (hpos : ds.Pos d p q ς Ξ Θ B ψ) →
      (∀ (e : Scope.Entry) (x : Var Γ e), (ν x).bind f = .plain) →
      ∀ (e : Scope.Entry) (x : Var Ξ e), (hpos.nesting @ν x).bind f = .plain
  | _, _, _, _, _, _, _, _, .here, h => h
  | _, _, _, _, _, _, _, _, .there hpos, h =>
    hpos.nesting_bind_plain fun _ x =>
      match x with
      | .zero => rfl
      | .succ x => h _ x

end Sic.Core
