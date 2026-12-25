module

public import Sic.Core.Lifting.Shape
public import Sic.Core.Nesting.Relation
import Sic.Core.Lifting.Functionality
import Sic.Core.Lifting.Observations
import Sic.Core.Nesting.Binding
import Sic.Core.Nesting.Marks
import Sic.Core.Substitution.Nesting
import Sic.Core.Substitution.Reflection
import Sic.Core.Syntax.Signature

/-!
# Nesting of a Type Lifted

This module computes the nesting of a type lifted from the nesting of the type.
A lifting adds a motive after each argument that it lifts, whose nesting is that of the argument,
lifted, while the argument itself has no position any more.
At a position, a type lifted is the motive of the type of the block that the position holds, which
is an instance at which the marks of the lifted type may place another object, or none.

The nesting of the result of a destructor of the lifting of a codata type is so that of the result
of the destructor that it lifts, lifted, at any marks of the two results that agree.

ADE have no declared types, no nesting and no liftings.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {k : Nat} {β : Type}

/-! ## Nesting Lifted

The nesting of a type lifted, whose positions hold what a function gives for the objects that the
positions of the type hold. -/

mutual

/-- The nesting of a type of nesting `n`, lifted: a position that holds `D` holds `f D`, or is no
position when `f D` is none, and an instance has the nestings of its arguments lifted, followed by
that of the term lifted, which has no position. -/
def Nest.lifted (f : Name → Option β) : Nest Name → Nest β
  | .plain => .plain
  | .direct D => (f D).elim .plain .direct
  | .inst ns => Nest.ofArgs (.plain :: Nest.liftedArgs f ns)
/-- The nestings of arguments of nestings `ns`, lifted, the last one first: an argument that has a
position is followed by its lifting. -/
def Nest.liftedArgs (f : Name → Option β) : List (Nest Name) → List (Nest β)
  | [] => []
  | n :: ns =>
    if n.isPlain then .plain :: Nest.liftedArgs f ns
    else n.lifted f :: .plain :: Nest.liftedArgs f ns

end

theorem Nest.liftedArgs_plain (f : Name → Option β) : (ns : List (Nest Name)) →
    (∀ n ∈ ns, n = .plain) → (ms : List (Nest Name)) →
    Nest.liftedArgs f (ns ++ ms) = List.replicate ns.length .plain ++ Nest.liftedArgs f ms
  | [], _, _ => rfl
  | n :: ns, h, ms => by
    cases h n (.head _)
    rw [List.cons_append, Nest.liftedArgs, Nest.liftedArgs_plain f ns
      (fun n hn => h n (.tail _ hn))]
    rfl

theorem Nest.liftedArgs_of_all (f : Name → Option β) : (ns : List (Nest Name)) →
    ns.all Nest.isPlain = true → (Nest.liftedArgs f ns).all Nest.isPlain = true
  | [], _ => rfl
  | n :: ns, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [Nest.liftedArgs, ite_eq_left h.1, List.all_cons, Nest.liftedArgs_of_all f ns h.2]
    rfl

theorem Nest.lifted_ofArgs (f : Name → Option β) (ns : List (Nest Name)) :
    (Nest.ofArgs ns).lifted f = Nest.ofArgs (.plain :: Nest.liftedArgs f ns) := by
  unfold Nest.ofArgs
  split
  · rename_i h
    have h' : ((.plain : Nest β) :: Nest.liftedArgs f ns).all Nest.isPlain = true := by
      rw [List.all_cons, Nest.liftedArgs_of_all f ns h]; rfl
    rw [Nest.lifted, ite_eq_left h']
  · rw [Nest.lifted]; rfl

theorem Nest.lifted_ne_plain_inst {β : Type} {f : Name → Option β} {νs : List (Nest Name)}
    (h : (Nest.inst νs).lifted f ≠ .plain) :
    (Nest.inst νs).lifted f = .inst (.plain :: Nest.liftedArgs f νs) := by
  rw [Nest.lifted, Nest.ofArgs] at h ⊢
  split at h
  · exact absurd rfl h
  · rename_i h'
    rw [ite_eq_right h']

mutual

theorem Nest.lifted_map {β γ : Type} (f : Name → Option β) (g : β → γ) : (n : Nest Name) →
    n.lifted (fun D => (f D).map g) = (n.lifted f).map g
  | .plain => rfl
  | .direct D => by
    rw [Nest.lifted, Nest.lifted]
    cases f D <;> rfl
  | .inst ns => by
    rw [Nest.lifted, Nest.lifted, Nest.ofArgs_map, Nest.mapList, Nest.liftedArgs_map f g ns]
    rfl

theorem Nest.liftedArgs_map {β γ : Type} (f : Name → Option β) (g : β → γ) :
    (ns : List (Nest Name)) →
    Nest.liftedArgs (fun D => (f D).map g) ns = Nest.mapList g (Nest.liftedArgs f ns)
  | [] => rfl
  | n :: ns => by
    rw [Nest.liftedArgs, Nest.liftedArgs, Nest.liftedArgs_map f g ns, Nest.lifted_map f g n]
    split <;> rfl

end

/-- The first arguments, when they have no position, are neither lifted nor given one. -/
theorem Nest.liftedArgs_drop {β : Type} (f : Name → Option β) : (n : Nat) →
    (ns : List (Nest Name)) → (∀ μ ∈ ns.take n, μ = .plain) →
      (∀ μ ∈ (Nest.liftedArgs f ns).take n, μ = .plain) ∧
        (Nest.liftedArgs f ns).drop n = Nest.liftedArgs f (ns.drop n)
  | 0, _, _ => ⟨fun _ h => (nomatch h), rfl⟩
  | n + 1, [], _ => ⟨fun _ h => (nomatch h), rfl⟩
  | n + 1, m :: ns, h => by
    obtain rfl := h m (.head _)
    have ih := Nest.liftedArgs_drop f n ns fun μ hμ => h μ (.tail _ hμ)
    have e : Nest.liftedArgs f (.plain :: ns) = .plain :: Nest.liftedArgs f ns := by
      rw [Nest.liftedArgs]; rfl
    rw [e]
    refine ⟨fun μ hμ => ?_, ih.2⟩
    rcases List.mem_cons.1 hμ with rfl | hμ
    · rfl
    · exact ih.1 μ hμ

theorem Nest.lifted_eq_plain_of_mem {β : Type} {f : Name → Option β} {μ : Nest Name} :
    {ns : List (Nest Name)} → μ ∈ ns → (Nest.liftedArgs f ns).all Nest.isPlain = true →
      μ.lifted f = .plain
  | n :: ns, hμ, hn => by
    rw [Nest.liftedArgs] at hn
    split at hn
    · rename_i hp
      rw [List.all_cons, Bool.and_eq_true] at hn
      rcases List.mem_cons.1 hμ with rfl | hμ
      · rw [Nest.isPlain_iff.1 hp, Nest.lifted]
      · exact Nest.lifted_eq_plain_of_mem hμ hn.2
    · rw [List.all_cons, Bool.and_eq_true, List.all_cons, Bool.and_eq_true] at hn
      rcases List.mem_cons.1 hμ with rfl | hμ
      · exact Nest.isPlain_iff.1 hn.1
      · exact Nest.lifted_eq_plain_of_mem hμ hn.2.2

/-- A nesting that has no position once lifted holds no object that `f` keeps. -/
theorem Nest.Holds.of_lifted {β : Type} {f : Name → Option β} {E : Name} {n : Nest Name}
    (h : n.Holds E) : n.lifted f = .plain → f E = none := by
  induction h with
  | direct =>
    intro hn
    rw [Nest.lifted] at hn
    cases hD : f E with
    | none => rfl
    | some _ => rw [hD] at hn; exact nomatch hn
  | inst hμ _ ih =>
    intro hn
    rw [Nest.lifted] at hn
    have := Nest.all_isPlain_of_ofArgs hn
    rw [List.all_cons, Bool.and_eq_true] at this
    exact ih (Nest.lifted_eq_plain_of_mem hμ this.2)

mutual

/-- A nesting that has a position once lifted holds a type that `f` keeps. -/
theorem Nest.exists_of_lifted (f : Name → Option β) : (n : Nest Name) → n.lifted f ≠ .plain →
    ∃ E, n.Holds E ∧ f E ≠ none
  | .plain, h => absurd rfl h
  | .direct D, h => ⟨D, .direct, fun hD => h (by rw [Nest.lifted, hD]; rfl)⟩
  | .inst ns, h => by
    rw [Nest.lifted] at h
    obtain ⟨n, hn, E, hE, hf⟩ := Nest.exists_of_liftedArgs f ns fun h' => h
      (ite_eq_left (by rw [List.all_cons, h']; rfl))
    exact ⟨E, .inst hn hE, hf⟩

theorem Nest.exists_of_liftedArgs (f : Name → Option β) : (ns : List (Nest Name)) →
    (Nest.liftedArgs f ns).all Nest.isPlain ≠ true → ∃ n ∈ ns, ∃ E, n.Holds E ∧ f E ≠ none
  | [], h => absurd rfl h
  | n :: ns, h => by
    rw [Nest.liftedArgs] at h
    split at h
    · obtain ⟨m, hm, hE⟩ := Nest.exists_of_liftedArgs f ns fun h' => h
        (by rw [List.all_cons, h']; rfl)
      exact ⟨m, .tail _ hm, hE⟩
    · by_cases hn : (n.lifted f).isPlain = true
      · obtain ⟨m, hm, hE⟩ := Nest.exists_of_liftedArgs f ns fun h' => h
          (by rw [List.all_cons, List.all_cons, h', hn]; rfl)
        exact ⟨m, .tail _ hm, hE⟩
      · exact ⟨n, .head _, Nest.exists_of_lifted f n fun h => hn (Nest.isPlain_iff.2 h)⟩

end

mutual

theorem Nest.lifted_none : (n : Nest Name) → n.lifted (fun _ => (none : Option Empty)) = .plain
  | .plain => rfl
  | .direct _ => rfl
  | .inst ns => by rw [Nest.lifted, Nest.ofArgs, ite_eq_left (Nest.liftedArgs_none ns)]

theorem Nest.liftedArgs_none : (ns : List (Nest Name)) →
    (Nest.plain :: Nest.liftedArgs (fun _ => (none : Option Empty)) ns).all Nest.isPlain = true
  | [] => rfl
  | n :: ns => by
    have ih := Nest.liftedArgs_none ns
    rw [Nest.liftedArgs]
    split
    · exact ih
    · rw [Nest.lifted_none n]
      exact ih

end

mutual

/-- Nestings that a relation relates, the first one without position once lifted, are related at the
objects that `f` does not keep. -/
theorem Nest.Rel₃.of_lifted {α γ β : Type} {r r' : Name → α → γ → Prop} {f : Name → Option β}
    (hr : ∀ D a c, r D a c → f D = none → r' D a c) {n : Nest Name} {m : Nest α} {o : Nest γ} :
    Nest.Rel₃ r n m o → n.lifted f = .plain → Nest.Rel₃ r' n m o
  | .plain, _ => .plain
  | .direct (a := D) h, hn => .direct <| hr _ _ _ h <| by
      rw [Nest.lifted] at hn
      cases hD : f D with
      | none => rfl
      | some _ => rw [hD] at hn; exact nomatch hn
  | .inst h, hn => .inst <| h.of_lifted hr <| by
      rw [Nest.lifted] at hn
      have := Nest.all_isPlain_of_ofArgs hn
      rw [List.all_cons, Bool.and_eq_true] at this
      exact this.2

theorem Nest.ListRel₃.of_lifted {α γ β : Type} {r r' : Name → α → γ → Prop} {f : Name → Option β}
    (hr : ∀ D a c, r D a c → f D = none → r' D a c) {n : List (Nest Name)} {m : List (Nest α)}
    {o : List (Nest γ)} : Nest.ListRel₃ r n m o →
      (Nest.liftedArgs f n).all Nest.isPlain = true → Nest.ListRel₃ r' n m o
  | .nil, _ => .nil
  | .cons (n := n) h hs, hn => by
    rw [Nest.liftedArgs] at hn
    split at hn
    · rename_i hp
      rw [List.all_cons, Bool.and_eq_true] at hn
      exact .cons (h.of_lifted hr (by rw [Nest.isPlain_iff.1 hp, Nest.lifted]))
        (hs.of_lifted hr hn.2)
    · rw [List.all_cons, Bool.and_eq_true, List.all_cons, Bool.and_eq_true] at hn
      exact .cons (h.of_lifted hr (Nest.isPlain_iff.1 hn.1)) (hs.of_lifted hr hn.2.2)

end

theorem Nest.lifted_eq_direct {β : Type} {f : Name → Option β} {x : β} : {n : Nest Name} →
    n.lifted f = .direct x → ∃ y, n = .direct y
  | .plain, h => nomatch h
  | .direct y, _ => ⟨y, rfl⟩
  | .inst _, h => absurd (Nest.lifted.eq_3 f _ ▸ h) (Nest.ofArgs_ne_direct _ _)

/-- The function that keeps the name `N` alone. -/
def Name.only (N : Name) : Name → Option Name := fun E => if E = N then some N else none

theorem Nest.lifted_only (N : Name) : (Nest.direct N).lifted (Name.only N) = .direct N := by
  simp [Nest.lifted, Name.only]

/-! ## Nesting of a Lifting

A lifting gives the nestings of the scope of a type and those of the scope of the type lifted, which
agree when the motive of a variable has the nesting of this variable, lifted, and when the marks of
the two types place the types of the block and their motives at objects that agree. -/

/-- The lifting `ρ` gives, for the nestings `Λ` of the variables of a type, the nestings `Λ'` of
those of the type lifted, where `mark` gives the objects of the positions of the type, `M` those of
the type lifted, `f` the object that the motive at a position holds, and `h` the type of the block
of which `ρ` gives the motive at a position. -/
structure Lifting.Nests {Γ' Γ : Scope} (mark : Name → Option Name)
    (f : Name → Option β) (h : Name → Name) (M : Name → Option β) (ρ : Lifting k Γ' Γ)
      (Λ : Nesting Name Γ) (Λ' : Nesting β Γ') : Prop where
  /-- A variable kept has no position. -/
  ren : ∀ (e : Scope.Entry) (x : Var Γ e), Λ' (ρ.ren x) = .plain
  /-- A variable with a motive has a position, and its motive has its nesting, lifted. -/
  motive : ∀ (e : Scope.Entry) (x : Var Γ e) y m, ρ.motive x = some (y, m) →
    Λ x ≠ .plain ∧ Λ' y = (Λ x).lifted f
  /-- A variable without motive has no position. -/
  none : ∀ (e : Scope.Entry) (x : Var Γ e), ρ.motive x = none → Λ x = .plain
  /-- The motive of a type of the block is an instance that `M` marks as `f` says. -/
  block : ∀ D c b, mark D = some c → ρ.block (h c) = some b → ∃ (Ξ : Scope) (N : Name)
    (qs : List Quality)
    (ls : List (Level k)) (ps : List Grade) (as : InstanceArgs k _ Ξ) (a : β),
      b.motive = .inst N qs ls ps as ∧ M N = some a ∧ f c = some a

namespace Lifting.Nests

variable {mark : Name → Option Name} {f : Name → Option β} {h : Name → Name}
  {M : Name → Option β} {Γ' Γ : Scope} {ρ : Lifting k Γ' Γ} {Λ : Nesting Name Γ}
  {Λ' : Nesting β Γ'}

theorem lift (H : Lifting.Nests mark f h M ρ @Λ @Λ') {e₀ : Scope.Entry} :
    Lifting.Nests mark f h M (ρ.lift (e := e₀)) (Nesting.lift @Λ) (Nesting.lift @Λ') where
  ren := fun _ x => match x with | .zero => rfl | .succ x => H.ren _ x
  motive := fun _ x => match x with
    | .zero => fun _ _ hx => nomatch hx
    | .succ x => fun y m hx => by
      obtain ⟨⟨y₀, m₀⟩, hy₀, he⟩ := Option.map_eq_some_iff.1
        (hx : (ρ.motive x).map (Prod.map .succ id) = some (y, m))
      cases he
      exact H.motive _ x _ _ hy₀
  none := fun _ x => match x with
    | .zero => fun _ => rfl
    | .succ x => fun hx => H.none _ x (Option.map_eq_none_iff.1 hx)
  block := fun D c b hD hb => by
    obtain ⟨b₀, hb₀, rfl⟩ := Option.map_eq_some_iff.1 (hb : (ρ.block (h c)).map _ = some b)
    obtain ⟨Ξ, N, qs, ls, ps, as, a, hm, ha⟩ := H.block D c b₀ hD hb₀
    exact ⟨Ξ, N, qs, ls, ps, as.rename (Ren.liftN 1 (Ren.liftN _ Ren.weaken)), a,
      congrArg (Term.rename (Ren.liftN 1 (Ren.liftN _ Ren.weaken))) hm, ha⟩

theorem liftN : (n : Nat) → {Γ' Γ : Scope} → {ρ : Lifting k Γ' Γ} → {Λ : Nesting Name Γ} →
    {Λ' : Nesting β Γ'} → Lifting.Nests mark f h M ρ @Λ @Λ' →
    Lifting.Nests mark f h M (ρ.liftN n) (Nesting.liftN n @Λ) (Nesting.liftN n @Λ')
  | 0, _, _, _, _, _, H => H
  | n + 1, _, _, _, _, _, H => liftN n H.lift

theorem weaken (H : Lifting.Nests mark f h M ρ @Λ @Λ') {e₀ : Scope.Entry} :
    Lifting.Nests mark f h M (ρ.weaken (e := e₀)) @Λ (Nesting.lift @Λ') where
  ren := fun _ x => H.ren _ x
  motive := fun _ x y m hx => by
      obtain ⟨⟨y₀, m₀⟩, hy₀, he⟩ := Option.map_eq_some_iff.1
        (hx : (ρ.motive x).map (Prod.map .succ id) = some (y, m))
      cases he
      exact H.motive _ x _ _ hy₀
  none := fun _ x hx => H.none _ x (Option.map_eq_none_iff.1 hx)
  block := fun D c b hD hb => by
    obtain ⟨b₀, hb₀, rfl⟩ := Option.map_eq_some_iff.1 (hb : (ρ.block (h c)).map _ = some b)
    obtain ⟨Ξ, N, qs, ls, ps, as, a, hm, ha⟩ := H.block D c b₀ hD hb₀
    exact ⟨Ξ, N, qs, ls, ps, as.rename (Ren.liftN 1 (Ren.liftN _ Ren.weaken)), a,
      congrArg (Term.rename (Ren.liftN 1 (Ren.liftN _ Ren.weaken))) hm, ha⟩

end Lifting.Nests

theorem Nesting.extend_snoc {Γ' : Scope} (Λ' : Nesting β Γ') : (ps : List Parameter) →
    (p : Parameter) → (mark : Name → Option β) → (B : Term k (.var :: Γ'.extend ps.length)) →
    (Scope.extend_snoc Γ' ps p ▸ B : Term k (Γ'.extend (ps ++ [p]).length)).nest mark
        (Nesting.liftN (ps ++ [p]).length @Λ') =
      B.nest mark (Nesting.lift (Nesting.liftN ps.length @Λ'))
  | [], _, _, _ => rfl
  | _ :: ps, p, mark, B => Nesting.extend_snoc (Nesting.lift @Λ') ps p mark B

/-- The nestings `ns` that the lifting of arguments reads are the nestings `ms` of the arguments, at
their objects under `h`, or none are read when no argument has a position. -/
def Nest.ArgsOf (h : Name → Name) (ns ms : List (Nest Name)) : Prop :=
  (ns = [] ∧ ms.all Nest.isPlain = true) ∨ ns = Nest.mapList h ms

theorem Nest.ArgsOf.cons {h : Name → Name} {ns ms : List (Nest Name)} {m : Nest Name}
    (H : Nest.ArgsOf h ns (m :: ms)) : ns.headD .plain = m.map h ∧ Nest.ArgsOf h ns.tail ms := by
  rcases H with ⟨rfl, H⟩ | rfl
  · rw [List.all_cons, Bool.and_eq_true] at H
    rw [Nest.isPlain_iff.1 H.1]
    exact ⟨rfl, .inl ⟨rfl, H.2⟩⟩
  · exact ⟨rfl, .inr rfl⟩

theorem Nest.isPlain_false_of_ne {n : Nest Name} (h : n ≠ .plain) : ¬ n.isPlain = true :=
  fun h' => h (Nest.isPlain_iff.1 h')

theorem Term.nest_of_avoidsLifted {Γ' Γ : Scope} {mark : Name → Option Name} {ρ : Lifting k Γ' Γ}
    {f : Name → Option β} {h : Name → Name} {M : Name → Option β} {Λ : Nesting Name Γ}
    {Λ' : Nesting β Γ'} (H : Lifting.Nests mark f h M ρ @Λ @Λ') {A : Term k Γ}
    (hA : A.nest mark Nesting.plain = .plain) (ha : A.AvoidsLifted ρ) :
    A.nest mark @Λ = .plain := by
  rw [Term.nest_of_unmarked (fun _ h => h) (fun _ _ => rfl) _ A hA]
  refine Term.nest_eq_plain_of_avoids fun {e} x hx => ha x ?_
  cases hm : ρ.motive x with
  | none => exact absurd (H.none e x hm) hx
  | some _ => rfl

theorem Args.nest_of_avoidsLifted {Γ' Γ : Scope} {mark : Name → Option Name} {ρ : Lifting k Γ' Γ}
    {f : Name → Option β} {h : Name → Name} {M : Name → Option β} {Λ : Nesting Name Γ}
    {Λ' : Nesting β Γ'} (H : Lifting.Nests mark f h M ρ @Λ @Λ') : {ps : List Parameter} →
    {ts : Args k Γ ps} → (∀ n ∈ ts.nest mark Nesting.plain, n = .plain) → ts.AvoidsLifted ρ →
    ∀ n ∈ ts.nest mark @Λ, n = .plain
  | [], .nil, _, _, _, hn => nomatch hn
  | _ :: _, .cons _ _, hA, ha, _, hn => by
    rcases List.mem_cons.1 hn with rfl | hn
    · exact Term.nest_of_avoidsLifted H (hA _ (.head _)) fun x hx => (ha x hx).cons_inv.1
    · exact Args.nest_of_avoidsLifted H (fun n hn => hA n (.tail _ hn))
        (fun x hx => (ha x hx).cons_inv.2) _ hn

theorem Nest.eq_replicate {α : Type} {ns : List (Nest α)} (h : ∀ n ∈ ns, n = .plain) :
    ns = List.replicate ns.length .plain := List.eq_replicate_iff.2 ⟨rfl, h⟩

theorem Args.nest_rename_ren {mark : Name → Option β} {Γ Δ : Scope} {ρ : Ren Γ Δ}
    {ν' : Nesting β Γ} (hν' : ∀ (e : Scope.Entry) (x : Var Δ e), ν' (ρ x) = .plain) :
    {ps : List Parameter} → (ts : Args k Δ ps) →
      (ts.rename ρ).nest mark @ν' = ts.nest mark Nesting.plain
  | [], .nil => rfl
  | _ :: _, .cons t ts => by
    simp only [Args.rename, Args.nest]
    rw [Term.nest_rename mark ρ (ν := Nesting.plain) hν' t, Args.nest_rename_ren hν' ts]

theorem InstanceArgs.nest_snoc {Γ Δ : Scope} {a : Scope.Entry} (mark : Name → Option β)
    (Λ : Nesting β Γ) (as : InstanceArgs k Γ Δ) (B : Term k (Γ.extend a.params.length)) :
    (InstanceArgs.snoc as B).nest mark @Λ =
      B.nest mark (Nesting.liftN a.params.length @Λ) :: as.nest mark @Λ := by
  conv => lhs; unfold InstanceArgs.nest

mutual

/-- The nesting of a type lifted is that of the type, lifted, and the type has a position. -/
theorem Term.Lifts.nest_lifted {sig : Signature} {v : Lifting.Variables} {f : Name → Option β}
    {h : Name → Name} {mark : Name → Option Name} {M : Name → Option β}
    (hM : ∀ D S, mark D = none → M (Lifting.name D S) = none) :
    {Γ' Γ : Scope} → {ρ : Lifting k Γ' Γ} → {n : Nest Name} → {u : Term k Γ'} → {A : Term k Γ} →
      {A' : Term k Γ'} → {m : Lifting.Result k} → Term.Lifts sig v ρ n u A A' m →
      n = (A.nest mark Nesting.plain).map h →
      {Λ : Nesting Name Γ} → {Λ' : Nesting β Γ'} → Lifting.Nests mark f h M ρ @Λ @Λ' →
      A.nest M Nesting.plain = .plain → u.nest M @Λ' = .plain →
      A.nest mark @Λ ≠ .plain ∧ A'.nest M @Λ' = (A.nest mark @Λ).lifted f
  | _, _, _, _, _, _, _, _, .var hx _, _, _, _, H, _, _ => H.motive _ _ _ _ hx
  | _, _, _, _, _, _, _, _, .block (D := D) hE, hn, _, _, H, _, _ => by
    simp only [Term.nest] at hn ⊢
    cases hD : mark D with
    | none =>
      rw [hD] at hn
      dsimp only at hn
      unfold Nest.ofArgs at hn
      split at hn <;> exact nomatch hn
    | some c =>
      rw [hD] at hn
      cases hn
      refine ⟨nofun, ?_⟩
      obtain ⟨Ξ, N, qs, ls, ps, as, a, hm, ha, hf⟩ := H.block _ c _ hD hE
      rw [hm]
      dsimp only
      rw [Nest.lifted, hf]
      rw [Term.motiveAt]
      simp only [Term.subst₀]
      obtain ⟨_, _, h⟩ := Term.instantiate_inst (N := N) (qs := qs) (ls := ls) (ps' := ps) _ _
      rw [h, Term.nest, ha]
      rfl
  | _, _, ρ, _, _, _, _, _, .inst (decl := decl) (D := D) (as := as) (asu := asu) (νs := νs) _ _ hn
      _ hνs hasu
      has hv hvn hS _ _ _, hnA, Λ, Λ', H, hA₂, hu => by
    have hD : mark D = none := by
      cases hD : mark D with
      | none => rfl
      | some c =>
        rw [Term.nest, hD] at hnA
        exact absurd hnA (hn _)
    simp only [Term.nest, hD, hM D _ hD] at hnA hA₂ ⊢
    have hMD : M D = none := by
      cases hMD : M D with
      | none => rfl
      | some c => rw [hMD] at hA₂; exact nomatch hA₂
    rw [hMD] at hA₂
    have h₂ := Nest.all_isPlain_of_ofArgs hA₂
    have key : ∀ (α : Type) (m : Name → Option α) (L : Nesting α _), as.nest m @L =
        ((as.varying decl.varying).nest m @L).reverse ++ asu.nest m @L := fun α m L => by
      rw [← InstanceArgs.nest_withVarying, ← hasu, InstanceArgs.withVarying_split]
    rw [key] at hnA h₂
    rw [key]
    have hlen : ((as.varying decl.varying).nest mark Nesting.plain).reverse.length = decl.varying :=
      by
      rw [List.length_reverse, Args.length_nest, List.length_replicate]
    -- the nestings read by the rule
    have hsplit : (∀ n ∈ (as.varying decl.varying).nest mark Nesting.plain, n = .plain) ∧
        Nest.ArgsOf h νs (asu.nest mark Nesting.plain) := by
      rw [← hνs]
      unfold Nest.ofArgs at hnA
      split at hnA
      · rename_i hall
        rw [List.all_append, List.all_reverse, Bool.and_eq_true] at hall
        refine ⟨Nest.all_isPlain_iff.1 hall.1, .inl ⟨?_, hall.2⟩⟩
        rw [hnA]
        exact List.drop_nil
      · rw [Nest.map] at hnA
        subst hnA
        have happ : ∀ l₁ l₂ : List (Nest Name), Nest.mapList h (l₁ ++ l₂) =
            Nest.mapList h l₁ ++ Nest.mapList h l₂ := fun l₁ l₂ => by
          induction l₁ with
          | nil => rfl
          | cons a l₁ ih => rw [List.cons_append, Nest.mapList, ih]; rfl
        have hlm : ∀ l : List (Nest Name), (Nest.mapList h l).length = l.length := fun l => by
          induction l with
          | nil => rfl
          | cons a l ih => rw [Nest.mapList, List.length_cons, ih]; rfl
        simp only [Nest.args] at hvn ⊢
        rw [happ] at hvn ⊢
        rw [List.take_left' ((hlm _).trans hlen)] at hvn
        rw [List.drop_left' ((hlm _).trans hlen)]
        refine ⟨fun n hn => ?_, .inr rfl⟩
        have hmem : ∀ l : List (Nest Name), n ∈ l → n.map h ∈ Nest.mapList h l := fun l hl => by
          induction hl with
          | head => exact .head _
          | tail _ _ ih => exact .tail _ ih
        have := hvn _ (hmem _ (List.mem_reverse.2 hn))
        exact Nest.map_eq_plain.1 this
    rw [List.all_append, List.all_reverse, Bool.and_eq_true] at h₂
    obtain ⟨ih₁, ih₂⟩ := InstanceArgs.Lifts.nest_lifted hM has hsplit.2 H h₂.2
    have hvΛ := Args.nest_of_avoidsLifted H hsplit.1 hv
    have hvM : ∀ n ∈ ((as.varying decl.varying).rename ρ.ren).nest M @Λ', n = .plain := by
      rw [Args.nest_rename_ren H.ren]
      exact Nest.all_isPlain_iff.1 h₂.1
    refine ⟨fun hp => ?_, ?_⟩
    · have hp := Nest.all_isPlain_of_ofArgs hp
      rw [List.all_append, Bool.and_eq_true] at hp
      exact ih₁ hS hp.2
    · rw [Nest.lifted_ofArgs, InstanceArgs.nest_withVarying, Args.nest_snocVarying, hu,
        List.reverse_append, Nest.liftedArgs_plain f _ (fun n hn => hvΛ n (List.mem_reverse.1 hn)),
        ← ih₂, List.length_reverse, Args.length_nest,
        Nest.eq_replicate (fun n hn => hvM n (List.mem_reverse.1 hn)), List.length_reverse,
        Args.length_nest]
      rfl

/-- The nestings of arguments lifted are those of the arguments, lifted, and an argument has a
position when one is lifted. -/
theorem InstanceArgs.Lifts.nest_lifted {sig : Signature} {v : Lifting.Variables}
    {f : Name → Option β}
    {h : Name → Name} {mark : Name → Option Name} {M : Name → Option β}
    (hM : ∀ D S, mark D = none → M (Lifting.name D S) = none) :
    {Γ' Γ : Scope} → {ρ : Lifting k Γ' Γ} → {ns : List (Nest Name)} → {Δ : Scope} →
      {as : InstanceArgs k Γ Δ} → {S : List Nat} → {ms : List (Lifting.Result k)} →
      {Δ' : Scope} → {as' : InstanceArgs k Γ' Δ'} → InstanceArgs.Lifts sig v ρ ns as S ms as' →
      Nest.ArgsOf h ns (as.nest mark Nesting.plain) →
      {Λ : Nesting Name Γ} → {Λ' : Nesting β Γ'} → Lifting.Nests mark f h M ρ @Λ @Λ' →
      (as.nest M Nesting.plain).all Nest.isPlain = true →
      (S ≠ [] → ¬ (as.nest mark @Λ).all Nest.isPlain = true) ∧
        as'.nest M @Λ' = Nest.liftedArgs f (as.nest mark @Λ)
  | _, _, _, _, _, _, _, _, _, _, .nil, _, _, _, _, _ => ⟨fun h => absurd rfl h, rfl⟩
  | _, _, _, _, _, _, _, _, _, _, .lifted (as := as) (a := a) (B := B) has hB, hns, Λ, Λ', H, h₂ =>
      by
    unfold InstanceArgs.nest at hns h₂
    rw [List.all_cons, Bool.and_eq_true, Nesting.liftN_plain_eq] at h₂
    rw [Nesting.liftN_plain_eq] at hns
    obtain ⟨hh, ht⟩ := hns.cons
    obtain ⟨-, ih⟩ := InstanceArgs.Lifts.nest_lifted hM has ht H h₂.2
    obtain ⟨hne, hB'⟩ := Term.Lifts.nest_lifted hM hB hh (H.liftN a.params.length).weaken
      (Nest.isPlain_iff.1 h₂.1) rfl
    refine ⟨fun _ hp => ?_, ?_⟩
    · unfold InstanceArgs.nest at hp
      rw [List.all_cons, Bool.and_eq_true] at hp
      exact hne (Nest.isPlain_iff.1 hp.1)
    · rw [InstanceArgs.nest_snoc, InstanceArgs.nest_snoc, InstanceArgs.nest_snoc, Nest.liftedArgs,
        ite_eq_right (Nest.isPlain_false_of_ne hne), ← ih]
      refine congr (congrArg List.cons ?_) ?_
      · exact (Nesting.extend_snoc @Λ' a.params _ M _).trans hB'
      · refine congr (congrArg List.cons ?_) rfl
        rw [Term.nest_rename M _ (ν := Nesting.plain) (fun e x =>
          (Nesting.liftN_rename a.params.length
          (ν := Nesting.plain) H.ren e x).trans (Nesting.liftN_plain _ (fun _ _ => rfl) e x)) B]
        exact Nest.isPlain_iff.1 h₂.1
  | _, _, _, _, _, _, _, _, _, _, .absent (a := a) (B := B) has hB hn, hns, Λ, Λ', H, h₂ => by
    unfold InstanceArgs.nest at hns h₂
    rw [List.all_cons, Bool.and_eq_true, Nesting.liftN_plain_eq] at h₂
    rw [Nesting.liftN_plain_eq] at hns
    obtain ⟨hh, ht⟩ := hns.cons
    obtain ⟨ih₁, ih⟩ := InstanceArgs.Lifts.nest_lifted hM has ht H h₂.2
    have hBp := Nest.map_eq_plain.1 (hh.symm.trans hn)
    have hBΛ := Term.nest_of_avoidsLifted (H.liftN a.params.length) hBp hB
    refine ⟨fun hS hp => ?_, ?_⟩
    · unfold InstanceArgs.nest at hp
      rw [List.all_cons, Bool.and_eq_true] at hp
      exact ih₁ hS hp.2
    · unfold InstanceArgs.nest
      rw [Nest.liftedArgs, hBΛ, ih]
      simp only [Nest.isPlain, ↓reduceIte]
      refine congr (congrArg List.cons ?_) rfl
      rw [Term.nest_rename M _ (ν := Nesting.plain) (fun e x =>
        (Nesting.liftN_rename a.params.length
          (ν := Nesting.plain) H.ren e x).trans (Nesting.liftN_plain _ (fun _ _ => rfl) e x)) B]
      exact Nest.isPlain_iff.1 h₂.1

end

mutual

/-- A position of a type at no nesting of its variables is a position of it at any. -/
theorem Term.nest_holds_of_plain {mark : Name → Option β} {E : β} :
    {Γ : Scope} → {Λ : Nesting β Γ} → (A : Term k Γ) → (A.nest mark Nesting.plain).Holds E →
      (A.nest mark @Λ).Holds E
  | _, _, .inst D _ _ _ as, h => by
    simp only [Term.nest] at h ⊢
    cases hD : mark D with
    | some a => simpa only [hD] using h
    | none =>
      simp only [hD] at h ⊢
      obtain ⟨ν, hν, h⟩ := Nest.Holds.of_ofArgs h
      obtain ⟨ν', hν', h'⟩ := InstanceArgs.nest_holds_of_plain as hν h
      exact .ofArgs hν' h'
  | _, _, .var .., h | _, _, .sort _, h | _, _, .const .., h | _, _, .ctor .., h
  | _, _, .recursor .., h | _, _, .obs .., h | _, _, .corec .., h | _, _, .equality .., h
  | _, _, .refl .., h | _, _, .transp .., h | _, _, .propExt .., h | _, _, .proj .., h
  | _, _, .coind .., h => by
    simp only [Term.nest] at h
    exact nomatch h

theorem InstanceArgs.nest_holds_of_plain {mark : Name → Option β} {E : β} :
    {Γ Δ : Scope} → {Λ : Nesting β Γ} → (as : InstanceArgs k Γ Δ) → {ν : Nest β} →
      ν ∈ as.nest mark Nesting.plain → ν.Holds E → ∃ ν' ∈ as.nest mark @Λ, ν'.Holds E
  | _, _, _, .nil, _, hν, _ => by simp [InstanceArgs.nest] at hν
  | _, _, Λ, .snoc (e := a) as B, ν, hν, h => by
    rw [InstanceArgs.nest_snoc] at hν ⊢
    rcases List.mem_cons.1 hν with rfl | hν
    · rw [Nesting.liftN_plain_eq] at h
      exact ⟨_, .head _, Term.nest_holds_of_plain B h⟩
    · obtain ⟨ν', hν', h'⟩ := InstanceArgs.nest_holds_of_plain as hν h
      exact ⟨ν', .tail _ hν', h'⟩

end

mutual

/-- A type whose nesting is not plain holds a position. -/
theorem Term.exists_nest_holds {mark : Name → Option β} : {Γ : Scope} → (A : Term k Γ) →
    A.nest mark Nesting.plain ≠ .plain → ∃ E, (A.nest mark Nesting.plain).Holds E
  | _, .inst D _ _ _ as, h => by
    simp only [Term.nest] at h ⊢
    cases hD : mark D with
    | some a => exact ⟨a, .direct⟩
    | none =>
      simp only [hD] at h ⊢
      obtain ⟨ν, hν, hp⟩ : ∃ ν ∈ as.nest mark Nesting.plain, ν ≠ .plain :=
        Decidable.byContradiction fun hall => h (ite_eq_left (List.all_eq_true.2 fun ν hν =>
          Nest.isPlain_iff.2 (Decidable.byContradiction fun hp => hall ⟨ν, hν, hp⟩)))
      obtain ⟨E, hE⟩ := InstanceArgs.exists_nest_holds as hν hp
      exact ⟨E, hE.ofArgs hν⟩
  | _, .var .., h | _, .sort _, h | _, .const .., h | _, .ctor .., h | _, .recursor .., h
  | _, .obs .., h | _, .corec .., h | _, .equality .., h | _, .refl .., h | _, .transp .., h
  | _, .propExt .., h | _, .proj .., h | _, .coind .., h => by
    simp only [Term.nest] at h
    exact absurd rfl h

theorem InstanceArgs.exists_nest_holds {mark : Name → Option β} : {Γ Δ : Scope} →
    (as : InstanceArgs k Γ Δ) → {ν : Nest β} → ν ∈ as.nest mark Nesting.plain → ν ≠ .plain →
      ∃ E, ν.Holds E
  | _, _, .nil, _, hν, _ => by simp [InstanceArgs.nest] at hν
  | _, _, .snoc as B, ν, hν, h => by
    rw [InstanceArgs.nest_snoc, Nesting.liftN_plain_eq] at hν
    rcases List.mem_cons.1 hν with rfl | hν
    · exact Term.exists_nest_holds B h
    · exact InstanceArgs.exists_nest_holds as hν h

end

/-- The lifting of a type that holds the type `D` of the block holds the lifting `N` that is the
motive of `D`. -/
theorem Term.Lifts.blockNest_ne_plain {sig : Signature} {v : Lifting.Variables}
    {names : List Name} {D : Name} (hD : D ∈ names) {S : List Nat} {Γ' Γ : Scope}
    {ρ : Lifting k Γ' Γ} (hρ : ∀ E b, ρ.block E = some b → E = D ∧ ∃ (Ξ : Scope)
      (qs : List Quality) (ls : List (Level k)) (ps : List Grade) (as : InstanceArgs k _ Ξ),
        b.motive = .inst (Lifting.name D S) qs ls ps as) {u : Term k Γ'} {A : Term k Γ}
    {A' : Term k Γ'} {m : Lifting.Result k}
    (h : Term.Lifts sig v ρ (A.blockNest names) u A A' m) (hA : (A.blockNest names).Holds D)
    (hN : A.blockNest [Lifting.name D S] = .plain)
    (hu : u.blockNest [Lifting.name D S] = .plain) :
    A'.blockNest [Lifting.name D S] ≠ .plain := by
  -- A variable lifted is given a position that holds no type, so that its motive has none.
  have H : Lifting.Nests (Nest.marks names id)
      (fun E => if E = D then some (Lifting.name D S) else none) id
      (Nest.marks [Lifting.name D S] id) ρ
      (fun {_} x => if (ρ.motive x).isSome then .inst [] else .plain) Nesting.plain := {
    ren := fun _ _ => rfl
    motive := fun _ x y m hx => by
      rw [hx]
      exact ⟨nofun, rfl⟩
    none := fun _ x hx => by
      rw [hx]
      rfl
    block := fun E c b hE hb => by
      obtain ⟨rfl, Ξ, qs, ls, ps, as, hm⟩ := hρ c b hb
      exact ⟨Ξ, _, qs, ls, ps, as, _, hm, ite_eq_left (List.mem_singleton.2 rfl), ite_eq_left rfl⟩ }
  have h' := (h.nest_lifted (fun E S' hE => ite_eq_right fun h => by
    obtain ⟨rfl, -⟩ := Lifting.name_inj (List.mem_singleton.1 h)
    exact nomatch (ite_eq_left hD).symm.trans hE)
    (Nest.map_id _).symm H hN hu).2
  intro hp
  have := (Term.nest_holds_of_plain A hA).of_lifted (h'.symm.trans hp)
  exact nomatch (ite_eq_left rfl).symm.trans this

/-- The lifting of a type that holds the type `D` of the block below other declared types, and no
other type of the block, holds below other declared types the lifting `N` that is the motive of `D`,
which the signature does not declare. -/
theorem Term.Lifts.exists_blockNest_eq_inst {sig : Signature} {v : Lifting.Variables}
    {names : List Name} {D : Name} (hD : D ∈ names) {S : List Nat}
    (fresh : ∀ e ∈ sig, Lifting.name D S ∉ e.names) {Γ' Γ : Scope}
    {ρ : Lifting k Γ' Γ} (hρ : ∀ E b, ρ.block E = some b → E = D ∧ ∃ (Ξ : Scope)
      (qs : List Quality) (ls : List (Level k)) (ps : List Grade) (as : InstanceArgs k _ Ξ),
        b.motive = .inst (Lifting.name D S) qs ls ps as) {u : Term k Γ'} {A : Term k Γ}
    {A' : Term k Γ'} {m : Lifting.Result k}
    (h : Term.Lifts sig v ρ (A.blockNest names) u A A' m) {νs : List (Nest Name)}
    (hA : A.blockNest names = .inst νs) (honly : (A.blockNest names).HoldsOnly D)
    (hN : A.blockNest [Lifting.name D S] = .plain)
    (hu : u.blockNest [Lifting.name D S] = .plain) :
    ∃ νs', A'.blockNest [Lifting.name D S] = .inst νs' := by
  obtain ⟨E, hE⟩ := A.exists_nest_holds (mark := Nest.marks names id) fun h =>
    nomatch hA.symm.trans h
  have hne := h.blockNest_ne_plain hD hρ (honly.eq hE ▸ hE) hN hu
  generalize hn : A.blockNest names = n at h hA
  cases h with
  | var => cases hA
  | block => cases hA
  | inst _ _ _ _ _ _ _ _ _ _ _ hL _ =>
    rw [Term.blockNest, Term.nest, Nest.marks, ite_eq_right fun h =>
      fresh _ hL (by rw [← List.mem_singleton.1 h]; exact List.mem_cons_self)] at hne ⊢
    dsimp only at hne ⊢
    unfold Nest.ofArgs at hne ⊢
    split at hne
    · exact absurd rfl hne
    · next h => exact ⟨_, ite_eq_right h⟩

/-! ## Nesting of the Results of the Destructors of a Lifting

The result of a destructor of a lifting is the result of the destructor lifted, at the parameters of
the declaration, whose nestings are those of the arguments of an instance. -/

/-- The nestings of the parameters lifted by the lifting of the arguments of an instance. -/
theorem InstanceArgs.Lifts.nests {sig : Signature} {v : Lifting.Variables} {f : Name → Option β}
    {h : Name → Name} {M : Name → Option β} {Γ' Γ : Scope} {ρ : Lifting k Γ' Γ}
    (hρ : ∀ {a} (x : Var Γ a), ρ.motive x = none) {k' : Nat} :
    {ns : List (Nest Name)} → {Δ : Scope} → {as : InstanceArgs k Γ Δ} → {S : List Nat} →
      {ms : List (Lifting.Result k)} → {Δ' : Scope} → {as' : InstanceArgs k Γ' Δ'} →
      InstanceArgs.Lifts sig v ρ ns as S ms as' → ∀ (S₂ : List Nat) (mv : Nat → Lifting.Result k'),
        (∀ i, i < Δ.length → (i ∈ S₂ ↔ i ∈ S)) →
          Lifting.Nests (fun _ => none) f h M (Lifting.base S₂ mv Δ) (Nesting.ofArgs ns)
            (Nesting.ofArgs (Nest.liftedArgs f ns))
  | _, _, _, _, _, _, _, .nil, _, _, _ =>
    { ren := fun _ x => nomatch x
      motive := fun _ x => nomatch x
      none := fun _ x => nomatch x
      block := fun _ _ _ h => nomatch h }
  | ns, _, _, _, _, _, _, .lifted (Δ := Δ₀) (S := S) (a := a) has hB, S₂, mv, hS => by
    have ih := InstanceArgs.Lifts.nests hρ (f := f) (h := h) (M := M) has S₂ mv
      (fun i hi => (hS i (Nat.lt_succ_of_lt hi)).trans
        ⟨fun h => (List.mem_append.1 h).elim id fun h' =>
          absurd (List.mem_singleton.1 h') (Nat.ne_of_lt hi), List.mem_append_left _⟩)
    have hn : ns.headD .plain ≠ .plain := fun hn =>
      hB.not_avoidsLifted hn (Term.avoidsLifted_of_none hρ _ _)
    cases ns with
    | nil => exact absurd rfl hn
    | cons n ns =>
      have e : Nest.liftedArgs f (n :: ns) = n.lifted f :: .plain :: Nest.liftedArgs f ns := by
        rw [Nest.liftedArgs, ite_eq_right (Nest.isPlain_false_of_ne (show n ≠ .plain from hn))]
      rw [e]
      have hb : decide (Δ₀.length ∈ S₂) = true :=
        decide_eq_true ((hS _ (Nat.lt_succ_self _)).2 (List.mem_append_right _ (.head _)))
      refine (?_ : ∀ b, b = true → Lifting.Nests (fun _ => none) f h M
        (Lifting.cons (e := a) (mv Δ₀.length) b (Lifting.base S₂ mv Δ₀)) (Nesting.ofArgs (n :: ns))
        (Nesting.ofArgs (n.lifted f :: .plain :: Nest.liftedArgs f ns))) _ hb
      rintro _ rfl
      exact {
        ren := fun _ x =>
          match x with
          | .zero => rfl
          | .succ x => ih.ren _ x
        motive := fun _ x =>
          match x with
          | .zero => fun y m hx => by
            cases hx
            exact ⟨hn, rfl⟩
          | .succ x => fun y m hx => by
            obtain ⟨⟨y₀, l₀⟩, hy₀, he⟩ := Option.map_eq_some_iff.1
              (hx : ((Lifting.base S₂ mv Δ₀).motive x).map
                (Prod.map (fun y => .succ (.succ y)) id) = some (y, m))
            cases he
            exact ih.motive _ x _ _ hy₀
        none := fun _ x =>
          match x with
          | .zero => fun hx => nomatch hx
          | .succ x => fun hx => ih.none _ x (Option.map_eq_none_iff.1 hx)
        block := fun _ _ _ h => nomatch h }
  | ns, _, _, _, _, _, _, .absent (Δ := Δ₀) (a := a) has _ hn, S₂, mv, hS => by
    have ih := InstanceArgs.Lifts.nests hρ (f := f) (h := h) (M := M) has S₂ mv
      (fun i hi => hS i (Nat.lt_succ_of_lt hi))
    have hb : decide (Δ₀.length ∈ S₂) = false :=
      decide_eq_false fun h => Nat.lt_irrefl _ (has.lt _ ((hS _ (Nat.lt_succ_self _)).1 h))
    refine (?_ : ∀ b, b = false → Lifting.Nests (fun _ => none) f h M
      (Lifting.cons (e := a) (mv Δ₀.length) b (Lifting.base S₂ mv Δ₀)) (Nesting.ofArgs ns)
      (Nesting.ofArgs (Nest.liftedArgs f ns))) _ hb
    rintro _ rfl
    have hz : ∀ (e : Scope.Entry) (x : Var (a :: Δ₀) e), Nesting.ofArgs ns x =
        Nesting.lift (Nesting.ofArgs ns.tail) x := fun _ x => by
      cases x with
      | zero => exact (Nesting.ofArgs_zero ns).trans hn
      | succ x => exact Nesting.ofArgs_succ ns x
    have hz' : ∀ (e : Scope.Entry) (x : Var (Scope.liftedCons false a (Δ₀.lifted S₂)) e),
        Nesting.ofArgs (Nest.liftedArgs f ns) x =
          Nesting.lift (Nesting.ofArgs (Nest.liftedArgs f ns.tail)) x := fun _ x => by
      cases ns with
      | nil =>
        cases x with
        | zero => rfl
        | succ x => exact Nesting.ofArgs_succ _ x
      | cons n ns =>
        obtain rfl : n = .plain := hn
        cases x with
        | zero => rfl
        | succ x => exact Nesting.ofArgs_succ _ x
    have H := ih.lift (e₀ := a)
    exact {
      ren := fun e x => (hz' _ _).trans (H.ren e x)
      motive := fun e x y m hx => by rw [hz, hz']; exact H.motive e x y m hx
      none := fun e x hx => (hz _ _).trans (H.none e x hx)
      block := fun _ _ _ h => nomatch h }

/-- The nestings of the variables of the scope of a destructor of a lifting. -/
theorem Destructors.Pos.nesting_of_obsSubst {α : Type} {k₁ : Nat} {Γ Ξ : Scope} {ns : List Name}
    {ds : Destructors k₁ Γ ns} {d : Name} {p q ς : Grade} {ps : List Parameter}
    {Θ : Telescope k₁ Ξ ps} {B : Term k₁ (Ξ.extend ps.length)}
    {ψ : ResultOwnership Grade ps.length} (hd : ds.Pos d p q ς Ξ Θ B ψ)
    (β : Ren Ξ Γ)
    (hβ : ∀ {k'' : Nat} {Γ'' : Scope} (o' : Name → (ps : List Parameter) →
      Term k'' (Γ''.extend ps.length)) (θ' : Subst k'' Γ'' Γ) {a} (z : Var Γ a),
        hd.obsSubst o' @θ' (β z) = θ' z) (ν : Nesting α Γ) {a : Scope.Entry} (z : Var Γ a) :
    hd.nesting @ν (β z) = ν z := by
  let o₀ : Name → (ps : List Parameter) → Term 0 (Γ.extend ps.length) :=
    fun d' _ => .obs "" [] [] [] .nil (.sort ⟨.type, .zero⟩) d' .nil
  have H : Subst.Nests (hd.obsSubst o₀ fun z => Var.eta z) (hd.nesting @ν) @ν :=
    hd.nests (o := o₀)
    (fun _ _ => ⟨_, _, _, _, _, _, _, _, _, rfl⟩) (θ := fun z => Var.eta z) (ν := ν)
    fun z => .inr ⟨z, Args.bound _, rfl, rfl⟩
  rcases H (β z) with ⟨_, _, _, _, _, _, _, _, _, _, e⟩ | ⟨y, us, e, hy⟩
  · have e := (hβ o₀ (fun z => Var.eta z) z).symm.trans e
    exact nomatch e
  · have e := (hβ o₀ (fun z => Var.eta z) z).symm.trans e
    injection e with _ _ hz
    exact hy.symm.trans (congrArg _ (Var.weakenN_inj _ hz).symm)

theorem Term.nest_cast_extend {α : Type} {Γ : Scope} {n m : Nat} (h : n = m)
    (mark : Name → Option α) (ν : Nesting α Γ) (B : Term k (Γ.extend n)) :
    (h ▸ B : Term k (Γ.extend m)).nest mark (Nesting.liftN m @ν) =
      B.nest mark (Nesting.liftN n @ν) := by
  subst h
  rfl

/-- The nesting of the result of a destructor of the lifting of a codata type is that of the result
of the destructor lifted, lifted, at marks `M` of the lifting and `mark` of the type that agree: the
objects of `mark` stand for types of the block, which `h` gives, and the lifting is marked as `f`
says of the objects that stand for the type lifted. -/
theorem TypeDeclaration.Lifts.nest_lifted {sig : Signature} {v : Lifting.Variables}
    {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {S : List Nat}
    {ns : List Name} {body : decl.LiftingBody S ns} {sig₁ : Signature} (hsig : sig.Distinct)
    (hT : sig.HasCodataType D decl T) (hL : decl.Lifts sig₁ D S body) {qs : List Quality}
    {ls : List (Level k)} {ps : List Grade} (hI : decl.AsMany qs ls ps)
    {Γ' Γ : Scope} {ρ : Lifting k Γ' Γ} (hρ : ∀ {a} (x : Var Γ a), ρ.motive x = none)
    {νs : List (Nest Name)} {as : InstanceArgs k Γ decl.uniformScope}
    {ms : List (Lifting.Result k)} {Δ' : Scope} {as' : InstanceArgs k Γ' Δ'}
    (has : InstanceArgs.Lifts sig v ρ νs as S ms as') {d : Name} {p q ς : Grade}
    {ps₁ : List Parameter} {Ξ : Scope} {Θ : Telescope decl.levels Ξ ps₁}
    {B : Term decl.levels (Ξ.extend ps₁.length)} {ψ : ResultOwnership Grade ps₁.length}
    (hd : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ) {p' q' ς' : Grade} {ps₁' : List Parameter}
    {Ξ' : Scope} {Θ' : Telescope (decl.levels + S.length) Ξ' ps₁'}
    {B' : Term (decl.levels + S.length) (Ξ'.extend ps₁'.length)}
    {ψ' : ResultOwnership Grade ps₁'.length}
    (hd' : (body (hI.lifting v has.length_eq).inst).Pos d p' q' ς' Ξ' Θ' B' ψ')
    {mark : Name → Option Name} {f : Name → Option β} {h : Name → Name} {M : Name → Option β}
    (hM : ∀ E S', mark E = none → M (Lifting.name E S') = none)
    (hD : ∀ E c, mark E = some c → h c = D → ∃ a, M (Lifting.name D S) = some a ∧ f c = some a)
    (hn : B.blockNest decl.names = (B.nest mark Nesting.plain).map h)
    (hB : B.nest M Nesting.plain = .plain) :
    B'.nest M (Nesting.liftN ps₁'.length (hd'.nesting
        (Nesting.liftN (decl.varying + 1) (Nesting.ofArgs (Nest.liftedArgs f νs))))) =
      (B.nest mark (Nesting.liftN ps₁.length (hd.nesting
        (Nesting.liftN decl.varying (Nesting.ofArgs νs))))).lifted f := by
  obtain ⟨T₀, hT₀, hn₀, hb⟩ := hL
  cases eq_of_heq (hsig.hasCodataType_unique ⟨hT.1, hT₀, hn₀⟩ hT).2
  have hb' := hb (hI.lifting v has.length_eq).inst
  rw [hI.liftingVariables_inst v has.length_eq, hI.lifted_inst (hI.lifting v has.length_eq)] at hb'
  obtain ⟨m, hps, ρ₁, r₁, hr, hm, ho, -, hL₀, hbl⟩ :=
    hb'.pos (hsig.destructors_nodup hT) (hd.substLevels (Level.lifted S.length)) hd'
  rw [Term.blockNest_substLevels] at hL₀
  subst hps
  have hN : ∀ {α : Type} (ν : Nesting α decl.uniformScope), Subst.Nests
      (hd.obsSubst (decl.liftedObservation D S.length hI.inst)
        ((InstanceArgs.identity decl.scope).rename (Ren.weakenTop decl.varying)).toSubst)
      (hd.nesting (Nesting.liftN decl.varying ν)) (Nesting.liftN (decl.varying + 1) ν) := fun ν =>
    Destructors.Pos.nests (o := decl.liftedObservation D S.length hI.inst)
      (ν' := Nesting.liftN (decl.varying + 1) ν) (fun _ _ => ⟨_, _, _, _, _, _, _, _, _, rfl⟩) hd
      (θ := ((InstanceArgs.identity decl.scope).rename (Ren.weakenTop decl.varying)).toSubst)
      (ν := Nesting.liftN decl.varying ν) fun x =>
        .inr ⟨Ren.weakenTop decl.varying x, Args.bound _,
          InstanceArgs.identity_rename_toSubst (Ren.weakenTop decl.varying) x,
          Nesting.liftN_weakenTop decl.varying ν x⟩
  have hA : ∀ {α : Type} (mark : Name → Option α) (ν : Nesting α decl.uniformScope),
      Term.nest mark (Nesting.liftN ps₁.length (Nesting.liftN (decl.varying + 1) ν))
        ((B.substLevels (Level.lifted S.length)).subst (Subst.liftN ps₁.length
          (hd.obsSubst (decl.liftedObservation D S.length hI.inst)
            ((InstanceArgs.identity decl.scope).rename (Ren.weakenTop decl.varying)).toSubst))) =
      B.nest mark (Nesting.liftN ps₁.length (hd.nesting (Nesting.liftN decl.varying ν)))
      := fun mark ν => by
    rw [Term.nest_subst_of (Subst.Nests.liftN ps₁.length (@hN _ ν)), Term.nest_substLevels]
  have hL₁ := hL₀.congr rfl rfl
    (Term.subst_congr (Subst.liftN_congr ps₁.length fun x =>
      hd.obsSubst_posSubstLevels (Level.lifted S.length) _ _ x) _) rfl
  have H₀ := (has.nests hρ (f := f) (h := h) (M := M) S (decl.liftingMotive S
    (hI.lifting v has.length_eq).inst) (fun _ _ => Iff.rfl)).liftN (decl.varying + 1)
  have hz := fun {a : Scope.Entry} (z : Var _ a) => hd'.nesting_of_obsSubst r₁ ho
    (Nesting.liftN (decl.varying + 1) (Nesting.ofArgs (Nest.liftedArgs f νs))) z
  have H : Lifting.Nests mark f h M ρ₁
      (Nesting.liftN (decl.varying + 1) (Nesting.ofArgs νs))
      (hd'.nesting (Nesting.liftN (decl.varying + 1) (Nesting.ofArgs (Nest.liftedArgs f νs)))) :=
    { ren := fun _ x => by
        rw [hr x, hz]
        exact H₀.ren _ x
      motive := fun _ x y m hx => by
        rw [hm x] at hx
        obtain ⟨⟨y₀, l₀⟩, hy₀, he⟩ := Option.map_eq_some_iff.1 hx
        cases he
        rw [hz]
        exact H₀.motive _ x _ _ hy₀
      none := fun _ x hx => by
        rw [hm x] at hx
        exact H₀.none _ x (Option.map_eq_none_iff.1 hx)
      block := fun E c b hE hb => by
        rw [hbl] at hb
        obtain ⟨b₂, hb₂, rfl⟩ := Option.map_eq_some_iff.1 hb
        have hb₂' : (if h c = D then some (decl.liftingBlock D S _) else none) = some b₂ := hb₂
        split at hb₂'
        · next hc =>
          cases hb₂'
          obtain ⟨a, ha, hf⟩ := hD E c hE hc
          exact ⟨_, _, _, _, _, _, a, rfl, ha, hf⟩
        · cases hb₂' }
  have hpl : ∀ {α : Type} (mark : Name → Option α), Term.nest mark Nesting.plain
        ((B.substLevels (Level.lifted S.length)).subst (Subst.liftN ps₁.length
          (hd.obsSubst (decl.liftedObservation D S.length hI.inst)
            ((InstanceArgs.identity decl.scope).rename (Ren.weakenTop decl.varying)).toSubst))) =
      B.nest mark Nesting.plain := fun {α} mark => by
    have := hA mark Nesting.plain
    simpa only [Nesting.liftN_plain_eq, hd.nesting_plain] using this
  obtain ⟨-, h⟩ := hL₁.nest_lifted hM (by rw [hpl]; exact hn) (H.liftN ps₁.length)
    ((hpl _).trans hB) rfl
  rw [hA] at h
  exact (Term.nest_cast_extend _ _ _ B').symm.trans h

/-- The nesting of the result of a destructor of the lifting of a codata type whose lifted
destructor holds no type of the block, at the nestings of the parameters alone. -/
theorem TypeDeclaration.Lifts.nest_lifted_plain {sig : Signature} {v : Lifting.Variables}
    {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {S : List Nat}
    {ns : List Name} {body : decl.LiftingBody S ns} {sig₁ : Signature} (hsig : sig.Distinct)
    (hT : sig.HasCodataType D decl T) (hL : decl.Lifts sig₁ D S body) {qs : List Quality}
    {ls : List (Level k)} {ps : List Grade} (hI : decl.AsMany qs ls ps)
    {Γ' Γ : Scope} {ρ : Lifting k Γ' Γ} (hρ : ∀ {a} (x : Var Γ a), ρ.motive x = none)
    {νs : List (Nest Name)} {as : InstanceArgs k Γ decl.uniformScope}
    {ms : List (Lifting.Result k)} {Δ' : Scope} {as' : InstanceArgs k Γ' Δ'}
    (has : InstanceArgs.Lifts sig v ρ νs as S ms as') {d : Name} {p q ς : Grade}
    {ps₁ : List Parameter} {Ξ : Scope} {Θ : Telescope decl.levels Ξ ps₁}
    {B : Term decl.levels (Ξ.extend ps₁.length)} {ψ : ResultOwnership Grade ps₁.length}
    (hd : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ)
    (hB : B.blockNest decl.names = .plain) {p' q' ς' : Grade} {ps₁' : List Parameter}
    {Ξ' : Scope} {Θ' : Telescope (decl.levels + S.length) Ξ' ps₁'}
    {B' : Term (decl.levels + S.length) (Ξ'.extend ps₁'.length)}
    {ψ' : ResultOwnership Grade ps₁'.length}
    (hd' : (body (hI.lifting v has.length_eq).inst).Pos d p' q' ς' Ξ' Θ' B' ψ')
    (f : Name → Option β) :
    B'.nest (fun _ => none) (Nesting.liftN ps₁'.length (hd'.nesting
        (Nesting.liftN (decl.varying + 1) (Nesting.ofArgs (Nest.liftedArgs f νs))))) =
      (B.nest (fun _ => none) (Nesting.liftN ps₁.length (hd.nesting
        (Nesting.liftN decl.varying (Nesting.ofArgs νs))))).lifted f :=
  have hpl : ∀ {α : Type}, B.nest (fun _ => (none : Option α)) Nesting.plain = .plain :=
    Term.nest_eq_plain_of_avoids fun _ hx => absurd rfl hx
  hL.nest_lifted hsig hT hI hρ has hd hd' (h := id) (fun _ _ _ => rfl) nofun
    (by rw [hB, hpl]; rfl) hpl

/-- The nesting of the result of a destructor of the lifting of a codata type, where the lifting
itself is at the positions that the type lifted has in the result of the destructor lifted. -/
theorem TypeDeclaration.Lifts.nest_lifted_marked {sig : Signature} {v : Lifting.Variables}
    {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {S : List Nat}
    {ns : List Name} {body : decl.LiftingBody S ns} {sig₁ : Signature} (hsig : sig.Distinct)
    (hT : sig.HasCodataType D decl T) (hL : decl.Lifts sig₁ D S body) {qs : List Quality}
    {ls : List (Level k)} {ps : List Grade} (hI : decl.AsMany qs ls ps)
    {Γ' Γ : Scope} {ρ : Lifting k Γ' Γ} (hρ : ∀ {a} (x : Var Γ a), ρ.motive x = none)
    {νs : List (Nest Name)} {as : InstanceArgs k Γ decl.uniformScope}
    {ms : List (Lifting.Result k)} {Δ' : Scope} {as' : InstanceArgs k Γ' Δ'}
    (has : InstanceArgs.Lifts sig v ρ νs as S ms as') {d : Name} {p q ς : Grade}
    {ps₁ : List Parameter} {Ξ : Scope} {Θ : Telescope decl.levels Ξ ps₁}
    {B : Term decl.levels (Ξ.extend ps₁.length)} {ψ : ResultOwnership Grade ps₁.length}
    (hd : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ)
    (hB : (B.blockNest decl.names).HoldsOnly D)
    (hB₀ : B.blockNest [Lifting.name D S] = .plain)
    (hνs : ∀ μ ∈ νs, ¬ μ.Holds (Lifting.name D S)) {p' q' ς' : Grade} {ps₁' : List Parameter}
    {Ξ' : Scope} {Θ' : Telescope (decl.levels + S.length) Ξ' ps₁'}
    {B' : Term (decl.levels + S.length) (Ξ'.extend ps₁'.length)}
    {ψ' : ResultOwnership Grade ps₁'.length}
    (hd' : (body (hI.lifting v has.length_eq).inst).Pos d p' q' ς' Ξ' Θ' B' ψ') :
    B'.blockNest [Lifting.name D S] =
      (B.nest (Nest.marks [D] fun _ => Lifting.name D S) (Nesting.liftN ps₁.length (hd.nesting
        (Nesting.liftN decl.varying (Nesting.ofArgs νs))))).lifted
          (Name.only (Lifting.name D S)) := by
  have hDn : D ∈ decl.names := hT.2.2 ▸ TypeDeclaration.codata_name_mem_names hT.2.1
  have h := hL.nest_lifted hsig hT hI hρ has hd hd' (h := fun _ => D)
    (mark := Nest.marks [D] fun _ => Lifting.name D S) (M := Nest.marks [Lifting.name D S] id)
    (f := Name.only (Lifting.name D S))
    (fun E S' hE => ite_eq_right fun h => by
      obtain ⟨rfl, -⟩ := Lifting.name_inj (List.mem_singleton.1 h)
      simp [Nest.marks] at hE)
    (fun E c hE _ => by
      unfold Nest.marks at hE
      split at hE <;> cases hE
      exact ⟨_, ite_eq_left (List.mem_singleton.2 rfl), ite_eq_left rfl⟩)
    ((Term.nest_marks_singleton hDn id _ B hB).trans (Eq.trans
      (congrArg (fun m => B.nest m Nesting.plain) (funext fun E => by
        unfold Nest.marks
        split
        · next h => exact congrArg some (List.mem_singleton.1 h)
        · rfl))
      (Term.nest_map (fun _ : Name => D) (Nest.marks [D] fun _ => Lifting.name D S)
        (ν := Nesting.plain) (ν' := Nesting.plain) (fun _ _ => rfl) B).symm))
    hB₀
  have hΛ : (fun (e : Scope.Entry) (x : Var (decl.uniformScope.lifted S) e) => Nesting.ofArgs
      (Nest.liftedArgs (Name.only (Lifting.name D S)) νs) x) = fun _ _ => .plain :=
    funext fun e => funext fun x => Nesting.ofArgs_all_plain (Decidable.byContradiction fun hn =>
      have ⟨ν, hν, _, hE, hf⟩ := Nest.exists_of_liftedArgs _ νs hn
      hf (ite_eq_right fun h : _ = Lifting.name D S => hνs ν hν (h ▸ hE))) e x
  have hΛ' : (fun (e : Scope.Entry) (x : Var _ e) => Nesting.liftN ps₁'.length (hd'.nesting
      (Nesting.liftN (decl.varying + 1) (Nesting.ofArgs (Δ := decl.uniformScope.lifted S)
        (Nest.liftedArgs (Name.only (Lifting.name D S)) νs)))) x) = fun _ _ => Nest.plain := by
    refine Eq.trans (congrArg (fun Λ : (e : Scope.Entry) → Var (decl.uniformScope.lifted S) e →
      Nest Name => fun (e : Scope.Entry) (x : Var _ e) => Nesting.liftN ps₁'.length (hd'.nesting
      (Nesting.liftN (decl.varying + 1) fun {e} x => Λ e x)) x) hΛ) ?_
    funext e x
    show Nesting.liftN ps₁'.length
      (hd'.nesting (Nesting.liftN (decl.varying + 1) Nesting.plain)) x = _
    rw [Nesting.liftN_plain_eq, hd'.nesting_plain, Nesting.liftN_plain_eq]
    rfl
  exact (congrArg (fun Λ : (e : Scope.Entry) → Var _ e → Nest Name =>
    Term.nest (Nest.marks [Lifting.name D S] id) (fun {e} x => Λ e x) _) hΛ').symm.trans h

end Sic.Core
