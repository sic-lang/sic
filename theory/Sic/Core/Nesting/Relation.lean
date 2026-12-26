module

public import Sic.Core.Nesting

/-!
# Relations Between Nestings

This module defines the relations between nestings with the same positions, whose objects are
related: the properties of the graph of the nestings of annex 21 of RFC 36 compare the relations
that the graph gives at related positions, of two nestings for its growth and its symmetry, and of
three for its transitivity.
The relation of three nestings is the only one defined, and those of two nestings and of one are
read from it, so that each lemma is proved once.

ADE have no declared types, and no nesting.
-/

@[expose] public section

namespace Sic.Core

variable {k : Nat} {α β γ : Type}

/-! ## Related Nestings

Three nestings are related when they have the same positions, whose objects are related, and the
relations of two nestings and of one are read from this one. -/

mutual

/-- Three nestings have the same positions, whose objects `r` relates. -/
inductive Nest.Rel₃ (r : α → β → γ → Prop) : Nest α → Nest β → Nest γ → Prop where
  /-- No position. -/
  | plain : Nest.Rel₃ r .plain .plain .plain
  /-- A position, whose objects are related. -/
  | direct {a : α} {b : β} {c : γ} (h : r a b c) : Nest.Rel₃ r (.direct a) (.direct b) (.direct c)
  /-- An instance, the nestings of whose arguments are related. -/
  | inst {ns : List (Nest α)} {ms : List (Nest β)} {os : List (Nest γ)}
      (h : Nest.ListRel₃ r ns ms os) : Nest.Rel₃ r (.inst ns) (.inst ms) (.inst os)

/-- The nestings of the arguments of three instances are as many, and related one by one. -/
inductive Nest.ListRel₃ (r : α → β → γ → Prop) :
    List (Nest α) → List (Nest β) → List (Nest γ) → Prop where
  /-- No argument. -/
  | nil : Nest.ListRel₃ r [] [] []
  /-- A first argument, whose nestings are related, and the others. -/
  | cons {n : Nest α} {m : Nest β} {o : Nest γ} {ns : List (Nest α)} {ms : List (Nest β)}
      {os : List (Nest γ)} (h : Nest.Rel₃ r n m o) (hs : Nest.ListRel₃ r ns ms os) :
      Nest.ListRel₃ r (n :: ns) (m :: ms) (o :: os)

end

/-- Two nestings have the same positions, whose objects `r` relates. -/
abbrev Nest.Rel (r : α → β → Prop) (n : Nest α) (m : Nest β) : Prop :=
  Nest.Rel₃ (fun a b _ => r a b) n m m

/-- The objects at the positions of a nesting all satisfy `p`. -/
abbrev Nest.All (p : α → Prop) (n : Nest α) : Prop :=
  Nest.Rel₃ (fun a _ _ => p a) n n n

/-- Three nestings of the variables of a scope are related, variable by variable. -/
abbrev Nesting.Rel₃ {Γ : Scope} (r : α → β → γ → Prop) (ν₁ : Nesting α Γ) (ν₂ : Nesting β Γ)
    (ν₃ : Nesting γ Γ) : Prop :=
  ∀ (e : Scope.Entry) (x : Var Γ e), Nest.Rel₃ r (ν₁ x) (ν₂ x) (ν₃ x)

/-- Two nestings of the variables of a scope are related, variable by variable. -/
abbrev Nesting.Rel {Γ : Scope} (r : α → β → Prop) (ν₁ : Nesting α Γ) (ν₂ : Nesting β Γ) : Prop :=
  Nesting.Rel₃ (fun a b _ => r a b) ν₁ ν₂ ν₂

/-- The objects at the positions of the nestings of the variables of a scope all satisfy `p`. -/
abbrev Nesting.All {Γ : Scope} (p : α → Prop) (ν : Nesting α Γ) : Prop :=
  Nesting.Rel₃ (fun a _ _ => p a) ν ν ν

/-! ## Related Objects

The relation of nestings follows the relation of their objects: it holds for every relation that
relates the objects that it relates, and of a nesting with itself when the objects are related to
themselves. -/

mutual

theorem Nest.Rel₃.imp {r r' : α → β → γ → Prop} (hr : ∀ a b c, r a b c → r' a b c)
    {n : Nest α} {m : Nest β} {o : Nest γ} : Nest.Rel₃ r n m o → Nest.Rel₃ r' n m o
  | .plain => .plain
  | .direct h => .direct (hr _ _ _ h)
  | .inst h => .inst (Nest.ListRel₃.imp hr h)

theorem Nest.ListRel₃.imp {r r' : α → β → γ → Prop} (hr : ∀ a b c, r a b c → r' a b c)
    {ns : List (Nest α)} {ms : List (Nest β)} {os : List (Nest γ)} :
    Nest.ListRel₃ r ns ms os → Nest.ListRel₃ r' ns ms os
  | .nil => .nil
  | .cons h hs => .cons (Nest.Rel₃.imp hr h) (Nest.ListRel₃.imp hr hs)

end

mutual

theorem Nest.Rel₃.outer {r : α → β → γ → Prop} {r' : α → γ → Prop}
    (hr : ∀ a b c, r a b c → r' a c) {n : Nest α} {m : Nest β} {o : Nest γ} :
    Nest.Rel₃ r n m o → Nest.Rel r' n o
  | .plain => .plain
  | .direct h => .direct (hr _ _ _ h)
  | .inst h => .inst (Nest.ListRel₃.outer hr h)

theorem Nest.ListRel₃.outer {r : α → β → γ → Prop} {r' : α → γ → Prop}
    (hr : ∀ a b c, r a b c → r' a c) {ns : List (Nest α)} {ms : List (Nest β)}
    {os : List (Nest γ)} :
    Nest.ListRel₃ r ns ms os → Nest.ListRel₃ (fun a c _ => r' a c) ns os os
  | .nil => .nil
  | .cons h hs => .cons (Nest.Rel₃.outer hr h) (Nest.ListRel₃.outer hr hs)

end

mutual

theorem Nest.Rel₃.left {r : α → β → γ → Prop} {r' : α → β → Prop}
    (hr : ∀ a b c, r a b c → r' a b) {n : Nest α} {m : Nest β} {o : Nest γ} :
    Nest.Rel₃ r n m o → Nest.Rel r' n m
  | .plain => .plain
  | .direct h => .direct (hr _ _ _ h)
  | .inst h => .inst (Nest.ListRel₃.left hr h)

theorem Nest.ListRel₃.left {r : α → β → γ → Prop} {r' : α → β → Prop}
    (hr : ∀ a b c, r a b c → r' a b) {ns : List (Nest α)} {ms : List (Nest β)}
    {os : List (Nest γ)} :
    Nest.ListRel₃ r ns ms os → Nest.ListRel₃ (fun a b _ => r' a b) ns ms ms
  | .nil => .nil
  | .cons h hs => .cons (Nest.Rel₃.left hr h) (Nest.ListRel₃.left hr hs)

end

mutual

theorem Nest.Rel₃.last {r : α → β → γ → Prop} {p : γ → Prop} (hr : ∀ a b c, r a b c → p c)
    {n : Nest α} {m : Nest β} {o : Nest γ} : Nest.Rel₃ r n m o → Nest.All p o
  | .plain => .plain
  | .direct h => .direct (hr _ _ _ h)
  | .inst h => .inst (Nest.ListRel₃.last hr h)

theorem Nest.ListRel₃.last {r : α → β → γ → Prop} {p : γ → Prop} (hr : ∀ a b c, r a b c → p c)
    {ns : List (Nest α)} {ms : List (Nest β)} {os : List (Nest γ)} :
    Nest.ListRel₃ r ns ms os → Nest.ListRel₃ (fun c _ _ => p c) os os os
  | .nil => .nil
  | .cons h hs => .cons (Nest.Rel₃.last hr h) (Nest.ListRel₃.last hr hs)

end

mutual

theorem Nest.Rel₃.first {r : α → β → γ → Prop} {p : α → Prop} (hr : ∀ a b c, r a b c → p a)
    {n : Nest α} {m : Nest β} {o : Nest γ} : Nest.Rel₃ r n m o → Nest.All p n
  | .plain => .plain
  | .direct h => .direct (hr _ _ _ h)
  | .inst h => .inst (Nest.ListRel₃.first hr h)

theorem Nest.ListRel₃.first {r : α → β → γ → Prop} {p : α → Prop}
    (hr : ∀ a b c, r a b c → p a) {ns : List (Nest α)} {ms : List (Nest β)}
    {os : List (Nest γ)} : Nest.ListRel₃ r ns ms os → Nest.ListRel₃ (fun a _ _ => p a) ns ns ns
  | .nil => .nil
  | .cons h hs => .cons (Nest.Rel₃.first hr h) (Nest.ListRel₃.first hr hs)

end

mutual

theorem Nest.Rel₃.second {r : α → β → γ → Prop} {p : β → Prop} (hr : ∀ a b c, r a b c → p b)
    {n : Nest α} {m : Nest β} {o : Nest γ} : Nest.Rel₃ r n m o → Nest.All p m
  | .plain => .plain
  | .direct h => .direct (hr _ _ _ h)
  | .inst h => .inst (Nest.ListRel₃.second hr h)

theorem Nest.ListRel₃.second {r : α → β → γ → Prop} {p : β → Prop}
    (hr : ∀ a b c, r a b c → p b) {ns : List (Nest α)} {ms : List (Nest β)}
    {os : List (Nest γ)} : Nest.ListRel₃ r ns ms os → Nest.ListRel₃ (fun a _ _ => p a) ms ms ms
  | .nil => .nil
  | .cons h hs => .cons (Nest.Rel₃.second hr h) (Nest.ListRel₃.second hr hs)

end

mutual

theorem Nest.rel₃_refl {r : α → α → α → Prop} (hr : ∀ a, r a a a) :
    (n : Nest α) → Nest.Rel₃ r n n n
  | .plain => .plain
  | .direct a => .direct (hr a)
  | .inst ns => .inst (Nest.listRel₃_refl hr ns)

theorem Nest.listRel₃_refl {r : α → α → α → Prop} (hr : ∀ a, r a a a) :
    (ns : List (Nest α)) → Nest.ListRel₃ r ns ns ns
  | [] => .nil
  | n :: ns => .cons (Nest.rel₃_refl hr n) (Nest.listRel₃_refl hr ns)

end

mutual

theorem Nest.All.rel₃ {p : α → Prop} {r : α → α → α → Prop} (hr : ∀ a, p a → r a a a) :
    {n : Nest α} → Nest.All p n → Nest.Rel₃ r n n n
  | _, .plain => .plain
  | _, .direct h => .direct (hr _ h)
  | _, .inst h => .inst (Nest.ListRel₃.diagonal hr h)

theorem Nest.ListRel₃.diagonal {p : α → Prop} {r : α → α → α → Prop} (hr : ∀ a, p a → r a a a) :
    {ns : List (Nest α)} → Nest.ListRel₃ (fun a _ _ => p a) ns ns ns → Nest.ListRel₃ r ns ns ns
  | _, .nil => .nil
  | _, .cons h hs => .cons (Nest.All.rel₃ hr h) (Nest.ListRel₃.diagonal hr hs)

end

/-! ## Related Positions

Related nestings have their positions together, and the nesting of a type, the nestings of the
variables under new variables or at the arguments of an instance, and the nestings that functions
give from one nesting, keep the relation. -/

theorem Nest.Rel₃.isPlain {r : α → β → γ → Prop} {n : Nest α} {m : Nest β} {o : Nest γ}
    (h : Nest.Rel₃ r n m o) : m.isPlain = n.isPlain ∧ o.isPlain = n.isPlain := by
  cases h <;> exact ⟨rfl, rfl⟩

theorem Nest.Rel₃.eq_plain {r : α → β → γ → Prop} {n : Nest α} {m : Nest β} {o : Nest γ}
    (h : Nest.Rel₃ r n m o) : (m = .plain ↔ n = .plain) ∧ (o = .plain ↔ n = .plain) := by
  cases h <;> simp

theorem Nest.Rel₃.eq_inst {r : α → β → γ → Prop} {n : Nest α} {m : Nest β} {o : Nest γ}
    (h : Nest.Rel₃ r n m o) :
    ((∃ ms, m = .inst ms) ↔ ∃ ns, n = .inst ns) ∧ ((∃ os, o = .inst os) ↔ ∃ ns, n = .inst ns) := by
  cases h <;> simp

theorem Nest.Rel₃.eq_direct {r : α → β → γ → Prop} {n : Nest α} {m : Nest β} {o : Nest γ}
    (h : Nest.Rel₃ r n m o) :
    ((∃ b, m = .direct b) ↔ ∃ a, n = .direct a) ∧ ((∃ c, o = .direct c) ↔ ∃ a, n = .direct a) := by
  cases h <;> simp

theorem Nest.ListRel₃.all_isPlain {r : α → β → γ → Prop} {ns : List (Nest α)}
    {ms : List (Nest β)} {os : List (Nest γ)} :
    Nest.ListRel₃ r ns ms os →
      ms.all Nest.isPlain = ns.all Nest.isPlain ∧ os.all Nest.isPlain = ns.all Nest.isPlain
  | .nil => ⟨rfl, rfl⟩
  | .cons h hs => by
    simp only [List.all_cons, h.isPlain.1, h.isPlain.2, hs.all_isPlain.1, hs.all_isPlain.2,
      and_self]

theorem Nest.ofArgs_rel₃ {r : α → β → γ → Prop} {ns : List (Nest α)} {ms : List (Nest β)}
    {os : List (Nest γ)} (h : Nest.ListRel₃ r ns ms os) :
    Nest.Rel₃ r (Nest.ofArgs ns) (Nest.ofArgs ms) (Nest.ofArgs os) := by
  unfold Nest.ofArgs
  rw [h.all_isPlain.1, h.all_isPlain.2]
  split
  · exact .plain
  · exact .inst h

mutual

theorem Nest.Rel₃.map {α' β' γ' : Type} {r : α → β → γ → Prop} {r' : α' → β' → γ' → Prop}
    {f : α → α'} {g : β → β'} {h : γ → γ'} (hr : ∀ a b c, r a b c → r' (f a) (g b) (h c))
    {n : Nest α} {m : Nest β} {o : Nest γ} :
    Nest.Rel₃ r n m o → Nest.Rel₃ r' (n.map f) (m.map g) (o.map h)
  | .plain => .plain
  | .direct h => .direct (hr _ _ _ h)
  | .inst h => .inst (Nest.ListRel₃.map hr h)

theorem Nest.ListRel₃.map {α' β' γ' : Type} {r : α → β → γ → Prop} {r' : α' → β' → γ' → Prop}
    {f : α → α'} {g : β → β'} {h : γ → γ'} (hr : ∀ a b c, r a b c → r' (f a) (g b) (h c))
    {ns : List (Nest α)} {ms : List (Nest β)} {os : List (Nest γ)} :
    Nest.ListRel₃ r ns ms os →
      Nest.ListRel₃ r' (Nest.mapList f ns) (Nest.mapList g ms) (Nest.mapList h os)
  | .nil => .nil
  | .cons h hs => .cons (Nest.Rel₃.map hr h) (Nest.ListRel₃.map hr hs)

end

mutual

theorem Nest.All.map_rel₃ {δ : Type} {p : δ → Prop} {r : α → β → γ → Prop} {f : δ → α}
    {g : δ → β} {h : δ → γ} (hr : ∀ x, p x → r (f x) (g x) (h x)) :
    {n : Nest δ} → Nest.All p n → Nest.Rel₃ r (n.map f) (n.map g) (n.map h)
  | _, .plain => .plain
  | _, .direct hx => .direct (hr _ hx)
  | _, .inst hs => .inst (Nest.ListRel₃.mapList hr hs)

theorem Nest.ListRel₃.mapList {δ : Type} {p : δ → Prop} {r : α → β → γ → Prop} {f : δ → α}
    {g : δ → β} {h : δ → γ} (hr : ∀ x, p x → r (f x) (g x) (h x)) :
    {ns : List (Nest δ)} → Nest.ListRel₃ (fun a _ _ => p a) ns ns ns →
      Nest.ListRel₃ r (Nest.mapList f ns) (Nest.mapList g ns) (Nest.mapList h ns)
  | _, .nil => .nil
  | _, .cons hn hs => .cons (Nest.All.map_rel₃ hr hn) (Nest.ListRel₃.mapList hr hs)

end

theorem Nest.map_rel₃ {δ : Type} {r : α → β → γ → Prop} {f : δ → α} {g : δ → β} {h : δ → γ}
    (hr : ∀ x, r (f x) (g x) (h x)) (n : Nest δ) :
    Nest.Rel₃ r (n.map f) (n.map g) (n.map h) :=
  Nest.All.map_rel₃ (p := fun _ => True) (fun x _ => hr x) (Nest.rel₃_refl (fun _ => trivial) n)

mutual

theorem Nest.rel_map {r : α → β → Prop} {f : α → β} (hr : ∀ a, r a (f a)) :
    (n : Nest α) → Nest.Rel r n (n.map f)
  | .plain => .plain
  | .direct a => .direct (hr a)
  | .inst ns => .inst (Nest.listRel_mapList hr ns)

theorem Nest.listRel_mapList {r : α → β → Prop} {f : α → β} (hr : ∀ a, r a (f a)) :
    (ns : List (Nest α)) →
      Nest.ListRel₃ (fun a b _ => r a b) ns (Nest.mapList f ns) (Nest.mapList f ns)
  | [] => .nil
  | n :: ns => .cons (Nest.rel_map hr n) (Nest.listRel_mapList hr ns)

end

theorem Nest.map_eq_plain {f : α → β} {n : Nest α} : n.map f = .plain ↔ n = .plain := by
  cases n <;> simp [Nest.map]

theorem Nest.map_eq_direct {f : α → β} {b : β} :
    {n : Nest α} → (n.map f = .direct b ↔ ∃ a, n = .direct a ∧ f a = b)
  | .plain => ⟨nofun, fun ⟨_, h, _⟩ => nomatch h⟩
  | .direct a => ⟨fun h => ⟨a, rfl, by cases h; rfl⟩, by rintro ⟨_, ⟨⟩, rfl⟩; rfl⟩
  | .inst _ => ⟨nofun, fun ⟨_, h, _⟩ => nomatch h⟩

theorem Nest.map_eq_inst {f : α → β} {n : Nest α} {ms : List (Nest β)} (h : n.map f = .inst ms) :
    ∃ ns, n = .inst ns := by
  cases n with
  | plain => exact nomatch h
  | direct _ => exact nomatch h
  | inst ns => exact ⟨ns, rfl⟩

mutual

theorem Nest.map_id : (n : Nest α) → n.map id = n
  | .plain => rfl
  | .direct _ => rfl
  | .inst ns => congrArg Nest.inst (Nest.mapList_id ns)

theorem Nest.mapList_id : (ns : List (Nest α)) → Nest.mapList id ns = ns
  | [] => rfl
  | n :: ns => by rw [Nest.mapList, Nest.map_id n, Nest.mapList_id ns]

end

theorem Nest.map_rel (f : α → β) (n : Nest α) : Nest.Rel (fun b a => b = f a) (n.map f) n := by
  have h := Nest.map_rel₃ (r := fun b a _ => b = f a) (f := f) (g := id) (h := id) (fun _ => rfl) n
  rwa [Nest.map_id] at h

theorem Nesting.lift_rel₃ {Γ : Scope} {e₀ : Scope.Entry} {r : α → β → γ → Prop}
    {ν₁ : Nesting α Γ} {ν₂ : Nesting β Γ} {ν₃ : Nesting γ Γ} (h : Nesting.Rel₃ r @ν₁ @ν₂ @ν₃) :
    Nesting.Rel₃ r (Nesting.lift (e := e₀) @ν₁) (Nesting.lift @ν₂) (Nesting.lift @ν₃) :=
  fun _ x =>
    match x with
    | .zero => .plain
    | .succ x => h _ x

theorem Nesting.liftN_rel₃ {r : α → β → γ → Prop} :
    {Γ : Scope} → (n : Nat) → {ν₁ : Nesting α Γ} → {ν₂ : Nesting β Γ} → {ν₃ : Nesting γ Γ} →
      Nesting.Rel₃ r @ν₁ @ν₂ @ν₃ →
      Nesting.Rel₃ r (Nesting.liftN n @ν₁) (Nesting.liftN n @ν₂) (Nesting.liftN n @ν₃)
  | _, 0, _, _, _, h => h
  | _, n + 1, _, _, _, h => Nesting.liftN_rel₃ n (Nesting.lift_rel₃ h)

theorem Nesting.ofArgs_rel₃ {r : α → β → γ → Prop} :
    {Δ : Scope} → {ns : List (Nest α)} → {ms : List (Nest β)} → {os : List (Nest γ)} →
      Nest.ListRel₃ r ns ms os →
      Nesting.Rel₃ r (Nesting.ofArgs (Δ := Δ) ns) (Nesting.ofArgs ms) (Nesting.ofArgs os)
  | _, _, _, _, .nil, _, x => by cases x <;> exact .plain
  | _, _, _, _, .cons h _, _, .zero => h
  | _, _, _, _, .cons _ hs, _, .succ x => Nesting.ofArgs_rel₃ hs _ x

/-- The nestings of the parameters at the two kinds of positions are related as those of the
arguments. -/
theorem innerNesting_rel {α β : Type} {r : α → β → Prop} {Δ : Scope} {ns : List (Nest α)}
    {ms : List (Nest β)} (h : Nest.ListRel₃ (fun a b _ => r a b) ns ms ms) :
    Nesting.Rel (Sum.LiftRel r Eq) (innerNesting (Δ := Δ) ns) (innerNesting ms) :=
  fun _ x => (Nesting.ofArgs_rel₃ h _ x).map fun _ _ _ h => .inl h

/-- The nestings of the scope of a destructor are related when those of the destructors are. -/
theorem Destructors.Pos.nesting_rel₃ {k : Nat} {r : α → β → γ → Prop} {d : Name}
    {p q ς : Grading.Grade} {ps : List Parameter} :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors k Γ ns} → {Ξ : Scope} →
      {Θ : Telescope k Ξ ps} → {B : Term k (Ξ.extend ps.length)} →
      {ψ : ResultOwnership Grading.Grade ps.length} → {ν₁ : Nesting α Γ} → {ν₂ : Nesting β Γ} →
      {ν₃ : Nesting γ Γ} → (hpos : ds.Pos d p q ς Ξ Θ B ψ) → Nesting.Rel₃ r @ν₁ @ν₂ @ν₃ →
        Nesting.Rel₃ r (hpos.nesting @ν₁) (hpos.nesting @ν₂) (hpos.nesting @ν₃)
  | _, _, _, _, _, _, _, _, _, _, .here, h => h
  | _, _, _, _, _, _, _, _, _, _, .there hpos, h => hpos.nesting_rel₃ (Nesting.lift_rel₃ h)

/-- The nestings of the scope of a destructor hold what those of the destructors hold. -/
theorem Destructors.Pos.nesting_all {k : Nat} {α : Type} {o : α → Prop} {d : Name}
    {p q ς : Grading.Grade} {ps : List Parameter} :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors k Γ ns} → {Ξ : Scope} →
      {Θ : Telescope k Ξ ps} → {B : Term k (Ξ.extend ps.length)} →
      {ψ : ResultOwnership Grading.Grade ps.length} → {ν : Nesting α Γ} →
      (hpos : ds.Pos d p q ς Ξ Θ B ψ) → Nesting.All o @ν → Nesting.All o (hpos.nesting @ν) :=
  fun hpos => hpos.nesting_rel₃

/-- The nestings of the parameters inside a declared type hold what those of its arguments hold. -/
theorem innerNesting_all {α : Type} {o : α → Prop} {o' : Name → Prop} {Δ : Scope}
    {νs : List (Nest α)} (h : Nest.ListRel₃ (fun a _ _ => o a) νs νs νs) :
    Nesting.All (Sum.elim o o') (innerNesting (Δ := Δ) νs) :=
  fun _ x => (Nesting.ofArgs_rel₃ h _ x).map (f := Sum.inl) (g := Sum.inl) (h := Sum.inl)
    fun _ _ _ h => h

/-- The marks `m₁`, `m₂` and `m₃` mark the same types, with objects that `r` relates. -/
def Nest.MarksRel₃ (r : α → β → γ → Prop) (m₁ : Name → Option α) (m₂ : Name → Option β)
    (m₃ : Name → Option γ) : Prop :=
  ∀ D, m₁ D = none ∧ m₂ D = none ∧ m₃ D = none ∨
    ∃ a b c, m₁ D = some a ∧ m₂ D = some b ∧ m₃ D = some c ∧ r a b c

theorem Nest.marks_rel₃_of_mem {r : α → β → γ → Prop} {names : List Name} {f : Name → α}
    {g : Name → β} {h : Name → γ} (hr : ∀ D ∈ names, r (f D) (g D) (h D)) :
    Nest.MarksRel₃ r (Nest.marks names f) (Nest.marks names g) (Nest.marks names h) :=
  fun D => by
    unfold Nest.marks
    split
    · rename_i hD
      exact .inr ⟨_, _, _, rfl, rfl, rfl, hr D (by simpa using hD)⟩
    · exact .inl ⟨rfl, rfl, rfl⟩

theorem Nest.marks_rel₃ {r : α → β → γ → Prop} (names : List Name) {f : Name → α} {g : Name → β}
    {h : Name → γ} (hr : ∀ D, r (f D) (g D) (h D)) :
    Nest.MarksRel₃ r (Nest.marks names f) (Nest.marks names g) (Nest.marks names h) :=
  Nest.marks_rel₃_of_mem fun D _ => hr D

/-- The objects that the marks `m` give all satisfy `p`. -/
abbrev Nest.MarksAll (p : α → Prop) (m : Name → Option α) : Prop :=
  Nest.MarksRel₃ (fun a _ _ => p a) m m m

theorem Nest.MarksAll.rel₃ {p : α → Prop} {r : α → α → α → Prop} (hr : ∀ a, p a → r a a a)
    {m : Name → Option α} (h : Nest.MarksAll p m) : Nest.MarksRel₃ r m m m :=
  fun D => (h D).imp_right fun ⟨a, _, _, h₁, _, _, ha⟩ => ⟨a, a, a, h₁, h₁, h₁, hr a ha⟩

theorem Nest.marksRel₃_refl {r : α → α → α → Prop} (hr : ∀ a, r a a a) (m : Name → Option α) :
    Nest.MarksRel₃ r m m m :=
  fun D => match m D with
    | none => .inl ⟨rfl, rfl, rfl⟩
    | some a => .inr ⟨a, a, a, rfl, rfl, rfl, hr a⟩

theorem Nest.none_marksRel₃ {r : α → β → γ → Prop} :
    Nest.MarksRel₃ r (fun _ => none) (fun _ => none) (fun _ => none) :=
  fun _ => .inl ⟨rfl, rfl, rfl⟩

mutual

theorem Term.nest_marks_rel₃ {r : α → β → γ → Prop} {m₁ : Name → Option α}
    {m₂ : Name → Option β} {m₃ : Name → Option γ} (hm : Nest.MarksRel₃ r m₁ m₂ m₃) :
    {Γ : Scope} → {ν₁ : Nesting α Γ} → {ν₂ : Nesting β Γ} → {ν₃ : Nesting γ Γ} →
      Nesting.Rel₃ r @ν₁ @ν₂ @ν₃ → (B : Term k Γ) →
      Nest.Rel₃ r (B.nest m₁ @ν₁) (B.nest m₂ @ν₂) (B.nest m₃ @ν₃)
  | _, _, _, _, h, .var x _ => h _ x
  | _, _, _, _, h, .inst D _ _ _ as => by
    rcases hm D with ⟨h₁, h₂, h₃⟩ | ⟨a, b, c, h₁, h₂, h₃, hr⟩
    · rw [Term.nest, Term.nest, Term.nest, h₁, h₂, h₃]
      exact Nest.ofArgs_rel₃ (InstanceArgs.nest_marks_rel₃ hm h as)
    · rw [Term.nest, Term.nest, Term.nest, h₁, h₂, h₃]
      exact .direct hr
  | _, _, _, _, _, .sort _ => .plain
  | _, _, _, _, _, .const _ _ _ _ => .plain
  | _, _, _, _, _, .ctor _ _ _ _ _ _ _ => .plain
  | _, _, _, _, _, .recursor _ _ _ _ _ _ _ _ _ _ _ _ => .plain
  | _, _, _, _, _, .obs _ _ _ _ _ _ _ _ => .plain
  | _, _, _, _, _, .corec _ _ _ _ _ _ _ _ _ => .plain
  | _, _, _, _, _, .equality .. | _, _, _, _, _, .refl ..
  | _, _, _, _, _, .transp .. | _, _, _, _, _, .propExt .. | _, _, _, _, _, .proj ..
  | _, _, _, _, _, .coind .. => .plain

theorem InstanceArgs.nest_marks_rel₃ {r : α → β → γ → Prop} {m₁ : Name → Option α}
    {m₂ : Name → Option β} {m₃ : Name → Option γ} (hm : Nest.MarksRel₃ r m₁ m₂ m₃) :
    {Γ Δ : Scope} → {ν₁ : Nesting α Γ} → {ν₂ : Nesting β Γ} → {ν₃ : Nesting γ Γ} →
      Nesting.Rel₃ r @ν₁ @ν₂ @ν₃ → (as : InstanceArgs k Γ Δ) →
      Nest.ListRel₃ r (as.nest m₁ @ν₁) (as.nest m₂ @ν₂) (as.nest m₃ @ν₃)
  | _, _, _, _, _, _, .nil => .nil
  | _, _, _, _, _, h, .snoc as B =>
    .cons (Term.nest_marks_rel₃ hm (Nesting.liftN_rel₃ _ h) B)
      (InstanceArgs.nest_marks_rel₃ hm h as)

end

theorem Term.nest_rel₃ {r : α → β → γ → Prop} {Γ : Scope} {ν₁ : Nesting α Γ}
    {ν₂ : Nesting β Γ} {ν₃ : Nesting γ Γ} (h : Nesting.Rel₃ r @ν₁ @ν₂ @ν₃) (B : Term k Γ) :
    Nest.Rel₃ r (B.nest (fun _ => none) @ν₁) (B.nest (fun _ => none) @ν₂)
      (B.nest (fun _ => none) @ν₃) :=
  Term.nest_marks_rel₃ Nest.none_marksRel₃ h B

/-- A type that holds no type of the block has no position at the marks of the block when its
nesting at no mark, whose positions relate to its own, has none. -/
theorem Term.nest_marks_eq_plain_of_rel {r : α → β → β → Prop} {names : List Name} {f : Name → β}
    {Γ : Scope} {ν₁ : Nesting α Γ} {ν₂ : Nesting β Γ} {B : Term k Γ}
    (hν : Nesting.Rel₃ r @ν₁ @ν₂ @ν₂) (hB : B.blockNest names = .plain)
    (h : B.nest (fun _ => none) @ν₁ = .plain) : B.nest (Nest.marks names f) @ν₂ = .plain :=
  (Term.nest_marks_of_blockNest names f (fun _ _ => rfl) _ B hB).trans
    ((Term.nest_rel₃ hν B).eq_plain.1.2 h)

theorem InstanceArgs.nest_rel₃ {r : α → β → γ → Prop} {Γ Δ : Scope} {ν₁ : Nesting α Γ}
    {ν₂ : Nesting β Γ} {ν₃ : Nesting γ Γ} (h : Nesting.Rel₃ r @ν₁ @ν₂ @ν₃)
    (as : InstanceArgs k Γ Δ) :
    Nest.ListRel₃ r (as.nest (fun _ => none) @ν₁) (as.nest (fun _ => none) @ν₂)
      (as.nest (fun _ => none) @ν₃) :=
  InstanceArgs.nest_marks_rel₃ Nest.none_marksRel₃ h as

theorem Telescope.nestInAt_rel₃ {r : α → β → γ → Prop} {m₁ : Name → Option α}
    {m₂ : Name → Option β} {m₃ : Name → Option γ} (hm : Nest.MarksRel₃ r m₁ m₂ m₃) :
    {Γ : Scope} → {ν₁ : Nesting α Γ} → {ν₂ : Nesting β Γ} → {ν₃ : Nesting γ Γ} →
      Nesting.Rel₃ r @ν₁ @ν₂ @ν₃ → {ps : List Parameter} → (Θ : Telescope k Γ ps) → (i : Nat) →
      Nest.Rel₃ r (Θ.nestInAt m₁ @ν₁ i) (Θ.nestInAt m₂ @ν₂ i) (Θ.nestInAt m₃ @ν₃ i)
  | _, _, _, _, _, [], .nil, _ => .plain
  | _, _, _, _, h, _ :: _, .cons _ _ A _, 0 => Term.nest_marks_rel₃ hm h A
  | _, _, _, _, h, _ :: _, .cons _ _ _ Θ, i + 1 =>
    Telescope.nestInAt_rel₃ hm (Nesting.lift_rel₃ h) Θ i

theorem Destructors.nestInAt_rel₃ {r : α → β → γ → Prop} {m₁ : Name → Option α}
    {m₂ : Name → Option β} {m₃ : Name → Option γ} (hm : Nest.MarksRel₃ r m₁ m₂ m₃) :
    {Γ : Scope} → {ν₁ : Nesting α Γ} → {ν₂ : Nesting β Γ} → {ν₃ : Nesting γ Γ} →
      Nesting.Rel₃ r @ν₁ @ν₂ @ν₃ → {ns : List Name} → (ds : Destructors k Γ ns) → (i : Nat) →
      Nest.Rel₃ r (ds.nestInAt m₁ @ν₁ i) (ds.nestInAt m₂ @ν₂ i) (ds.nestInAt m₃ @ν₃ i)
  | _, _, _, _, _, _, .nil, _ => .plain
  | _, _, _, _, h, _, .cons (ps := ps) _ _ _ _ _ B _ _ _, 0 =>
    Term.nest_marks_rel₃ hm (Nesting.liftN_rel₃ ps.length h) B
  | _, _, _, _, h, _, .cons _ _ _ _ _ _ _ _ ds, i + 1 =>
    Destructors.nestInAt_rel₃ hm (Nesting.lift_rel₃ h) ds i

/-! ## Objects of the Nesting of a Type

The objects at the positions of the nesting of a type satisfy what those of the types of the block
and of the nestings of the variables satisfy, so that the positions of the nestings of the fields of
a block hold types of the block. -/

mutual

theorem Term.nest_all {p : α → Prop} {mark : Name → Option α}
    (hm : ∀ D a, mark D = some a → p a) :
    {Γ : Scope} → {ν : Nesting α Γ} → Nesting.All p @ν → (B : Term k Γ) →
      Nest.All p (B.nest mark @ν)
  | _, _, h, .var x _ => h _ x
  | _, _, h, .inst D _ _ _ as => by
    rw [Term.nest]
    split
    · rename_i a ha
      exact .direct (hm D a ha)
    · exact Nest.ofArgs_rel₃ (InstanceArgs.nest_all hm h as)
  | _, _, _, .sort _ => .plain
  | _, _, _, .const _ _ _ _ => .plain
  | _, _, _, .ctor _ _ _ _ _ _ _ => .plain
  | _, _, _, .recursor _ _ _ _ _ _ _ _ _ _ _ _ => .plain
  | _, _, _, .obs _ _ _ _ _ _ _ _ => .plain
  | _, _, _, .corec _ _ _ _ _ _ _ _ _ => .plain
  | _, _, _, .equality .. | _, _, _, .refl .. | _, _, _, .transp .. | _, _, _, .propExt ..
  | _, _, _, .proj .. => .plain
  | _, _, _, .coind .. => .plain

theorem InstanceArgs.nest_all {p : α → Prop} {mark : Name → Option α}
    (hm : ∀ D a, mark D = some a → p a) :
    {Γ Δ : Scope} → {ν : Nesting α Γ} → Nesting.All p @ν → (as : InstanceArgs k Γ Δ) →
      Nest.ListRel₃ (fun a _ _ => p a) (as.nest mark @ν) (as.nest mark @ν) (as.nest mark @ν)
  | _, _, _, _, .nil => .nil
  | _, _, _, h, .snoc as B =>
    .cons (Term.nest_all hm (Nesting.liftN_rel₃ _ h) B) (InstanceArgs.nest_all hm h as)

end

mutual

/-- The objects at the positions of the nesting of a type satisfy what those of the nestings of the
variables and of the types of the block that it holds satisfy. -/
theorem Term.nest_all_of_holds {p : α → Prop} {names : List Name} {f : Name → α} :
    {Γ : Scope} → {ν : Nesting α Γ} → Nesting.All p @ν → (B : Term k Γ) →
      (∀ D, (B.blockNest names).Holds D → p (f D)) → Nest.All p (B.nest (Nest.marks names f) @ν)
  | _, _, h, .var x _, _ => h _ x
  | _, _, h, .inst D _ _ _ as, hf => by
    by_cases hD : D ∈ names
    · simp only [Term.nest, Nest.marks, hD, ↓reduceIte]
      refine .direct (hf D ?_)
      simp only [Term.blockNest, Term.nest, Nest.marks, hD, ↓reduceIte]
      exact .direct
    · simp only [Term.nest, Nest.marks, hD, ↓reduceIte]
      exact Nest.ofArgs_rel₃ (InstanceArgs.nest_all_of_holds h as fun E ν hν hE =>
        hf E (Term.holds_of_mem_nest hD hν hE))
  | _, _, _, .sort _, _ => .plain
  | _, _, _, .const _ _ _ _, _ => .plain
  | _, _, _, .ctor _ _ _ _ _ _ _, _ => .plain
  | _, _, _, .recursor _ _ _ _ _ _ _ _ _ _ _ _, _ => .plain
  | _, _, _, .obs _ _ _ _ _ _ _ _, _ => .plain
  | _, _, _, .corec _ _ _ _ _ _ _ _ _, _ => .plain
  | _, _, _, .equality .., _ | _, _, _, .refl .., _ | _, _, _, .transp .., _ => .plain
  | _, _, _, .propExt .., _ | _, _, _, .proj .., _ | _, _, _, .coind .., _ => .plain

theorem InstanceArgs.nest_all_of_holds {p : α → Prop} {names : List Name} {f : Name → α} :
    {Γ Δ : Scope} → {ν : Nesting α Γ} → Nesting.All p @ν → (as : InstanceArgs k Γ Δ) →
      (∀ D, ∀ μ ∈ as.nest (Nest.marks names id) Nesting.plain, μ.Holds D → p (f D)) →
      Nest.ListRel₃ (fun a _ _ => p a) (as.nest (Nest.marks names f) @ν)
        (as.nest (Nest.marks names f) @ν) (as.nest (Nest.marks names f) @ν)
  | _, _, _, _, .nil, _ => .nil
  | _, _, _, h, .snoc as B, hf =>
    .cons (Term.nest_all_of_holds (Nesting.liftN_rel₃ _ h) B fun D =>
        hf D _ (InstanceArgs.blockNest_mem_nest names as B))
      (InstanceArgs.nest_all_of_holds h as fun D μ hμ => hf D μ (.tail _ hμ))

end

theorem Term.blockNest_all {Γ : Scope} (names : List Name) (A : Term k Γ) :
    Nest.All (· ∈ names) (A.blockNest names) :=
  Term.nest_all (fun D a h => by
    unfold Nest.marks at h
    split at h
    · cases h
      assumption
    · cases h) (fun _ _ => .plain) A

theorem Telescope.nestAt_all {Γ : Scope} (names : List Name) :
    {ps : List Parameter} → (Θ : Telescope k Γ ps) → (i : Nat) →
      Nest.All (· ∈ names) (Θ.nestAt names i)
  | [], .nil, _ => .plain
  | _ :: _, .cons _ _ A _, 0 => Term.blockNest_all names A
  | _ :: _, .cons _ _ _ Θ, i + 1 => Telescope.nestAt_all names Θ i

theorem Destructors.nest_all (names : List Name) :
    {Γ : Scope} → {ns : List Name} → (ds : Destructors k Γ ns) →
      ∀ ν ∈ ds.nest names, Nest.All (· ∈ names) ν
  | _, _, .nil, _, h => nomatch h
  | _, _, .cons _ _ _ _ _ B _ _ ds, ν, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact Term.blockNest_all names B
    · exact Destructors.nest_all names ds ν h

theorem Destructors.nestAt_all {Γ : Scope} {ns : List Name} (names : List Name)
    (ds : Destructors k Γ ns) (i : Nat) : Nest.All (· ∈ names) (ds.nestAt names i) := by
  unfold Destructors.nestAt
  cases h : (ds.nest names)[i]? with
  | none => exact .plain
  | some ν => exact Destructors.nest_all names ds ν (List.mem_of_getElem? h)

/-! ## Positions of Related Nestings

A relation of the objects of nestings may be read with what the first nesting holds. -/

mutual

/-- The objects of related nestings are related along with a property of what the first one holds.
-/
theorem Nest.Rel₃.and_holds {r : α → β → γ → Prop} {p : α → Prop} {n : Nest α}
    {m : Nest β} {o : Nest γ} : Nest.Rel₃ r n m o → (∀ a, n.Holds a → p a) →
      Nest.Rel₃ (fun a b c => p a ∧ r a b c) n m o
  | .plain, _ => .plain
  | .direct h, hp => .direct ⟨hp _ .direct, h⟩
  | .inst h, hp => .inst (h.and_holds fun _ hμ a ha => hp a (.inst hμ ha))

theorem Nest.ListRel₃.and_holds {r : α → β → γ → Prop} {p : α → Prop}
    {ns : List (Nest α)} {ms : List (Nest β)} {os : List (Nest γ)} : Nest.ListRel₃ r ns ms os →
      (∀ μ ∈ ns, ∀ a, μ.Holds a → p a) → Nest.ListRel₃ (fun a b c => p a ∧ r a b c) ns ms os
  | .nil, _ => .nil
  | .cons h hs, hp => .cons (h.and_holds (hp _ (.head _)))
      (hs.and_holds fun μ hμ => hp μ (.tail _ hμ))

end

theorem Nest.ListRel₃.all_of_holds {p : α → Prop} (ns : List (Nest α))
    (h : ∀ μ ∈ ns, ∀ a, μ.Holds a → p a) : Nest.ListRel₃ (fun a _ _ => p a) ns ns ns :=
  ((Nest.listRel₃_refl (r := fun _ _ _ => True) (fun _ => trivial) ns).and_holds h).imp
    fun _ _ _ h => h.1

/-! ## Nestings Without Some of Their Parts

A nesting without some of its parts, all of whose positions hold objects that satisfy a predicate,
has its other positions at the same places, whose objects are related: the nesting of a type at
nestings of the variables without such parts is the nesting at the nestings of the variables without
the same parts.
As for related nestings, the relation of a nesting with two nestings of the same positions is the
only one defined, and the relation with one nesting is read from it. -/

mutual

/-- The nestings `m` and `o` are the nesting `n` without some of its parts, all of whose positions
hold objects that satisfy `p`, and their other positions hold objects that `r` relates to those of
`n`. -/
inductive Nest.Drop₃ (p : α → Prop) (r : α → β → γ → Prop) : Nest α → Nest β → Nest γ → Prop where
  /-- A part without its positions, all of whose objects satisfy `p`. -/
  | plain {n : Nest α} (h : Nest.All p n) : Nest.Drop₃ p r n .plain .plain
  /-- A position, kept, whose objects are related. -/
  | direct {a : α} {b : β} {c : γ} (h : r a b c) :
      Nest.Drop₃ p r (.direct a) (.direct b) (.direct c)
  /-- An instance, the nestings of whose arguments are without some of their parts. -/
  | inst {ns : List (Nest α)} {ms : List (Nest β)} {os : List (Nest γ)}
      (h : Nest.ListDrop₃ p r ns ms os) : Nest.Drop₃ p r (.inst ns) (.inst ms) (.inst os)

/-- The nestings of the arguments of three instances are as many, and those of the second and of the
third are those of the first without some of their parts. -/
inductive Nest.ListDrop₃ (p : α → Prop) (r : α → β → γ → Prop) :
    List (Nest α) → List (Nest β) → List (Nest γ) → Prop where
  /-- No argument. -/
  | nil : Nest.ListDrop₃ p r [] [] []
  /-- A first argument, whose second and third nestings are the first without some of its parts,
  and the others. -/
  | cons {n : Nest α} {m : Nest β} {o : Nest γ} {ns : List (Nest α)} {ms : List (Nest β)}
      {os : List (Nest γ)} (h : Nest.Drop₃ p r n m o) (hs : Nest.ListDrop₃ p r ns ms os) :
      Nest.ListDrop₃ p r (n :: ns) (m :: ms) (o :: os)

end

/-- The nesting `m` is the nesting `n` without some of its parts, all of whose positions hold
objects that satisfy `p`, and its other positions hold objects that `r` relates to those of `n`. -/
abbrev Nest.Drop (p : α → Prop) (r : α → β → Prop) (n : Nest α) (m : Nest β) : Prop :=
  Nest.Drop₃ p (fun a b _ => r a b) n m m

/-- The nestings `ν'` and `ν''` of the variables of a scope are the nestings `ν` without some of
their parts, variable by variable. -/
abbrev Nesting.Drop₃ {Γ : Scope} (p : α → Prop) (r : α → β → γ → Prop) (ν : Nesting α Γ)
    (ν' : Nesting β Γ) (ν'' : Nesting γ Γ) : Prop :=
  ∀ (e : Scope.Entry) (x : Var Γ e), Nest.Drop₃ p r (ν x) (ν' x) (ν'' x)

/-- The nestings `ν'` of the variables of a scope are the nestings `ν` without some of their parts,
variable by variable. -/
abbrev Nesting.Drop {Γ : Scope} (p : α → Prop) (r : α → β → Prop) (ν : Nesting α Γ)
    (ν' : Nesting β Γ) : Prop :=
  Nesting.Drop₃ p (fun a b _ => r a b) ν ν' ν'

mutual

theorem Nest.Drop₃.imp {p p' : α → Prop} {r r' : α → β → γ → Prop} (hp : ∀ a, p a → p' a)
    (hr : ∀ a b c, r a b c → r' a b c) {n : Nest α} {m : Nest β} {o : Nest γ} :
    Nest.Drop₃ p r n m o → Nest.Drop₃ p' r' n m o
  | .plain h => .plain (h.imp fun a _ _ => hp a)
  | .direct h => .direct (hr _ _ _ h)
  | .inst h => .inst (Nest.ListDrop₃.imp hp hr h)

theorem Nest.ListDrop₃.imp {p p' : α → Prop} {r r' : α → β → γ → Prop} (hp : ∀ a, p a → p' a)
    (hr : ∀ a b c, r a b c → r' a b c) {ns : List (Nest α)} {ms : List (Nest β)}
    {os : List (Nest γ)} : Nest.ListDrop₃ p r ns ms os → Nest.ListDrop₃ p' r' ns ms os
  | .nil => .nil
  | .cons h hs => .cons (Nest.Drop₃.imp hp hr h) (Nest.ListDrop₃.imp hp hr hs)

end

theorem Nest.Drop₃.eq_plain {p : α → Prop} {r : α → β → γ → Prop} {n : Nest α} {m : Nest β}
    {o : Nest γ} (h : Nest.Drop₃ p r n m o) (hn : n = .plain) : m = .plain ∧ o = .plain := by
  cases h with
  | plain => exact ⟨rfl, rfl⟩
  | direct => cases hn
  | inst => cases hn

theorem Nest.Drop₃.plain_iff {p : α → Prop} {r : α → β → γ → Prop} {n : Nest α} {m : Nest β}
    {o : Nest γ} (h : Nest.Drop₃ p r n m o) : m = .plain ↔ o = .plain := by
  cases h with
  | plain => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | direct => exact ⟨nofun, nofun⟩
  | inst => exact ⟨nofun, nofun⟩

theorem Nest.Drop₃.plain_of_plain {p : α → Prop} {r : α → β → γ → Prop} {n : Nest α}
    {m : Nest β} {o : Nest γ} (h : Nest.Drop₃ p r n m o) (hm : m = .plain) :
    Nest.Drop₃ p r n .plain .plain := by
  cases h with
  | plain h => exact .plain h
  | direct => cases hm
  | inst => cases hm

theorem Nest.Drop₃.direct_inv {p : α → Prop} {r : α → β → γ → Prop} {n : Nest α} {m : Nest β}
    {o : Nest γ} (h : Nest.Drop₃ p r n m o) {b : β} (hm : m = .direct b) :
    ∃ a c, n = .direct a ∧ o = .direct c ∧ r a b c := by
  cases h with
  | plain => cases hm
  | direct h => cases hm; exact ⟨_, _, rfl, rfl, h⟩
  | inst => cases hm

theorem Nest.Drop₃.inst_inv {p : α → Prop} {r : α → β → γ → Prop} {n : Nest α} {m : Nest β}
    {o : Nest γ} (h : Nest.Drop₃ p r n m o) {ms : List (Nest β)} (hm : m = .inst ms) :
    ∃ ns os, n = .inst ns ∧ o = .inst os := by
  cases h with
  | plain => cases hm
  | direct => cases hm
  | inst => exact ⟨_, _, rfl, rfl⟩

theorem Nest.Drop₃.all_of_plain {p : α → Prop} {r : α → β → γ → Prop} {n : Nest α} {o : Nest γ}
    (h : Nest.Drop₃ p r n .plain o) : Nest.All p n := by
  cases h with
  | plain h => exact h

theorem Nest.ListDrop₃.all_of_plain {p : α → Prop} {r : α → β → γ → Prop} :
    {ns : List (Nest α)} → {ms : List (Nest β)} → {os : List (Nest γ)} →
      Nest.ListDrop₃ p r ns ms os → ms.all Nest.isPlain = true →
      Nest.ListRel₃ (fun a _ _ => p a) ns ns ns
  | _, _, _, .nil, _ => .nil
  | _, m :: _, _, .cons h hs, hm => by
    simp only [List.all_cons, Bool.and_eq_true] at hm
    cases m with
    | plain => exact .cons h.all_of_plain (hs.all_of_plain hm.2)
    | direct => cases hm.1
    | inst => cases hm.1

theorem Nest.ListDrop₃.all_isPlain {p : α → Prop} {r : α → β → γ → Prop} :
    {ns : List (Nest α)} → {ms : List (Nest β)} → {os : List (Nest γ)} →
      Nest.ListDrop₃ p r ns ms os → ns.all Nest.isPlain = true →
      ms.all Nest.isPlain = true ∧ os.all Nest.isPlain = true
  | _, _, _, .nil, _ => ⟨rfl, rfl⟩
  | n :: _, _, _, .cons h hs, hn => by
    simp only [List.all_cons, Bool.and_eq_true] at hn ⊢
    cases n with
    | plain =>
      obtain ⟨hm, ho⟩ := h.eq_plain rfl
      subst hm ho
      exact ⟨⟨rfl, (hs.all_isPlain hn.2).1⟩, rfl, (hs.all_isPlain hn.2).2⟩
    | direct => cases hn.1
    | inst => cases hn.1

theorem Nest.ListDrop₃.isPlain_iff {p : α → Prop} {r : α → β → γ → Prop} :
    {ns : List (Nest α)} → {ms : List (Nest β)} → {os : List (Nest γ)} →
      Nest.ListDrop₃ p r ns ms os → (os.all Nest.isPlain = true ↔ ms.all Nest.isPlain = true)
  | _, _, _, .nil => .rfl
  | _, _, _, .cons h hs => by
    simp only [List.all_cons, Bool.and_eq_true]
    refine and_congr ?_ hs.isPlain_iff
    cases h <;> rfl

theorem Nest.ofArgs_drop₃ {p : α → Prop} {r : α → β → γ → Prop} {ns : List (Nest α)}
    {ms : List (Nest β)} {os : List (Nest γ)} (h : Nest.ListDrop₃ p r ns ms os) :
    Nest.Drop₃ p r (Nest.ofArgs ns) (Nest.ofArgs ms) (Nest.ofArgs os) := by
  unfold Nest.ofArgs
  by_cases hm : ms.all Nest.isPlain = true
  · rw [ite_eq_left hm, ite_eq_left (h.isPlain_iff.2 hm)]
    have hn := h.all_of_plain hm
    split
    · exact .plain .plain
    · exact .plain (.inst hn)
  · rw [ite_eq_right hm, ite_eq_right fun ho => hm (h.isPlain_iff.1 ho),
      ite_eq_right fun hn => hm (h.all_isPlain hn).1]
    exact .inst h

theorem Nesting.lift_drop₃ {Γ : Scope} {e₀ : Scope.Entry} {p : α → Prop}
    {r : α → β → γ → Prop} {ν : Nesting α Γ} {ν' : Nesting β Γ} {ν'' : Nesting γ Γ}
    (h : Nesting.Drop₃ p r @ν @ν' @ν'') :
    Nesting.Drop₃ p r (Nesting.lift (e := e₀) @ν) (Nesting.lift @ν') (Nesting.lift @ν'') :=
  fun _ x =>
    match x with
    | .zero => .plain .plain
    | .succ x => h _ x

theorem Nesting.liftN_drop₃ {p : α → Prop} {r : α → β → γ → Prop} :
    {Γ : Scope} → (n : Nat) → {ν : Nesting α Γ} → {ν' : Nesting β Γ} → {ν'' : Nesting γ Γ} →
      Nesting.Drop₃ p r @ν @ν' @ν'' →
      Nesting.Drop₃ p r (Nesting.liftN n @ν) (Nesting.liftN n @ν') (Nesting.liftN n @ν'')
  | _, 0, _, _, _, h => h
  | _, n + 1, _, _, _, h => Nesting.liftN_drop₃ n (Nesting.lift_drop₃ h)

theorem Nesting.ofArgs_drop₃ {p : α → Prop} {r : α → β → γ → Prop} :
    {Δ : Scope} → {ns : List (Nest α)} → {ms : List (Nest β)} → {os : List (Nest γ)} →
      Nest.ListDrop₃ p r ns ms os →
      Nesting.Drop₃ p r (Nesting.ofArgs (Δ := Δ) ns) (Nesting.ofArgs ms) (Nesting.ofArgs os)
  | _, _, _, _, .nil, _, x => by cases x <;> exact .plain .plain
  | _, _, _, _, .cons h _, _, .zero => h
  | _, _, _, _, .cons _ hs, _, .succ x => Nesting.ofArgs_drop₃ hs _ x

mutual

theorem Term.nest_drop₃ {p : α → Prop} {r : α → β → γ → Prop} {m₁ : Name → Option α}
    {m₂ : Name → Option β} {m₃ : Name → Option γ} (hm : Nest.MarksRel₃ r m₁ m₂ m₃) :
    {Γ : Scope} → {ν : Nesting α Γ} → {ν' : Nesting β Γ} → {ν'' : Nesting γ Γ} →
      Nesting.Drop₃ p r @ν @ν' @ν'' → (B : Term k Γ) →
      Nest.Drop₃ p r (B.nest m₁ @ν) (B.nest m₂ @ν') (B.nest m₃ @ν'')
  | _, _, _, _, h, .var x _ => h _ x
  | _, _, _, _, h, .inst D _ _ _ as => by
    rcases hm D with ⟨h₁, h₂, h₃⟩ | ⟨a, b, c, h₁, h₂, h₃, hr⟩
    · rw [Term.nest, Term.nest, Term.nest, h₁, h₂, h₃]
      exact Nest.ofArgs_drop₃ (InstanceArgs.nest_drop₃ hm h as)
    · rw [Term.nest, Term.nest, Term.nest, h₁, h₂, h₃]
      exact .direct hr
  | _, _, _, _, _, .sort _ => .plain .plain
  | _, _, _, _, _, .const _ _ _ _ => .plain .plain
  | _, _, _, _, _, .ctor _ _ _ _ _ _ _ => .plain .plain
  | _, _, _, _, _, .recursor _ _ _ _ _ _ _ _ _ _ _ _ => .plain .plain
  | _, _, _, _, _, .obs _ _ _ _ _ _ _ _ => .plain .plain
  | _, _, _, _, _, .corec _ _ _ _ _ _ _ _ _ => .plain .plain
  | _, _, _, _, _, .equality .. | _, _, _, _, _, .refl .. | _, _, _, _, _, .transp ..
  | _, _, _, _, _, .propExt .. | _, _, _, _, _, .proj .. | _, _, _, _, _, .coind .. => .plain .plain

theorem InstanceArgs.nest_drop₃ {p : α → Prop} {r : α → β → γ → Prop} {m₁ : Name → Option α}
    {m₂ : Name → Option β} {m₃ : Name → Option γ} (hm : Nest.MarksRel₃ r m₁ m₂ m₃) :
    {Γ Δ : Scope} → {ν : Nesting α Γ} → {ν' : Nesting β Γ} → {ν'' : Nesting γ Γ} →
      Nesting.Drop₃ p r @ν @ν' @ν'' → (as : InstanceArgs k Γ Δ) →
      Nest.ListDrop₃ p r (as.nest m₁ @ν) (as.nest m₂ @ν') (as.nest m₃ @ν'')
  | _, _, _, _, _, _, .nil => .nil
  | _, _, _, _, _, h, .snoc as B =>
    .cons (Term.nest_drop₃ hm (Nesting.liftN_drop₃ _ h) B) (InstanceArgs.nest_drop₃ hm h as)

end

theorem Telescope.nestInAt_drop₃ {p : α → Prop} {r : α → β → γ → Prop} {m₁ : Name → Option α}
    {m₂ : Name → Option β} {m₃ : Name → Option γ} (hm : Nest.MarksRel₃ r m₁ m₂ m₃) :
    {Γ : Scope} → {ν : Nesting α Γ} → {ν' : Nesting β Γ} → {ν'' : Nesting γ Γ} →
      Nesting.Drop₃ p r @ν @ν' @ν'' → {ps : List Parameter} → (Θ : Telescope k Γ ps) →
      (i : Nat) →
      Nest.Drop₃ p r (Θ.nestInAt m₁ @ν i) (Θ.nestInAt m₂ @ν' i) (Θ.nestInAt m₃ @ν'' i)
  | _, _, _, _, _, [], .nil, _ => .plain .plain
  | _, _, _, _, h, _ :: _, .cons _ _ A _, 0 => Term.nest_drop₃ hm h A
  | _, _, _, _, h, _ :: _, .cons _ _ _ Θ, i + 1 =>
    Telescope.nestInAt_drop₃ hm (Nesting.lift_drop₃ h) Θ i

theorem Destructors.nestInAt_drop₃ {p : α → Prop} {r : α → β → γ → Prop}
    {m₁ : Name → Option α} {m₂ : Name → Option β} {m₃ : Name → Option γ}
    (hm : Nest.MarksRel₃ r m₁ m₂ m₃) :
    {Γ : Scope} → {ν : Nesting α Γ} → {ν' : Nesting β Γ} → {ν'' : Nesting γ Γ} →
      Nesting.Drop₃ p r @ν @ν' @ν'' → {ns : List Name} → (ds : Destructors k Γ ns) → (i : Nat) →
      Nest.Drop₃ p r (ds.nestInAt m₁ @ν i) (ds.nestInAt m₂ @ν' i) (ds.nestInAt m₃ @ν'' i)
  | _, _, _, _, _, _, .nil, _ => .plain .plain
  | _, _, _, _, h, _, .cons (ps := ps) _ _ _ _ _ B _ _ _, 0 =>
    Term.nest_drop₃ hm (Nesting.liftN_drop₃ ps.length h) B
  | _, _, _, _, h, _, .cons _ _ _ _ _ _ _ _ ds, i + 1 =>
    Destructors.nestInAt_drop₃ hm (Nesting.lift_drop₃ h) ds i

mutual

theorem Nest.Drop₃.double_left {p : α → Prop} {r : α → β → γ → Prop} {r' : α → β → β → Prop}
    (hr : ∀ a b c, r a b c → r' a b b) : {n : Nest α} → {m : Nest β} → {o : Nest γ} →
      Nest.Drop₃ p r n m o → Nest.Drop₃ p r' n m m
  | _, _, _, .plain h => .plain h
  | _, _, _, .direct h => .direct (hr _ _ _ h)
  | _, _, _, .inst h => .inst (h.double_left hr)

theorem Nest.ListDrop₃.double_left {p : α → Prop} {r : α → β → γ → Prop} {r' : α → β → β → Prop}
    (hr : ∀ a b c, r a b c → r' a b b) :
    {ns : List (Nest α)} → {ms : List (Nest β)} → {os : List (Nest γ)} →
      Nest.ListDrop₃ p r ns ms os → Nest.ListDrop₃ p r' ns ms ms
  | _, _, _, .nil => .nil
  | _, _, _, .cons h hs => .cons (h.double_left hr) (hs.double_left hr)

end

mutual

theorem Nest.Drop₃.double_last {p : α → Prop} {r : α → β → γ → Prop} {r' : α → γ → γ → Prop}
    (hr : ∀ a b c, r a b c → r' a c c) : {n : Nest α} → {m : Nest β} → {o : Nest γ} →
      Nest.Drop₃ p r n m o → Nest.Drop₃ p r' n o o
  | _, _, _, .plain h => .plain h
  | _, _, _, .direct h => .direct (hr _ _ _ h)
  | _, _, _, .inst h => .inst (h.double_last hr)

theorem Nest.ListDrop₃.double_last {p : α → Prop} {r : α → β → γ → Prop} {r' : α → γ → γ → Prop}
    (hr : ∀ a b c, r a b c → r' a c c) :
    {ns : List (Nest α)} → {ms : List (Nest β)} → {os : List (Nest γ)} →
      Nest.ListDrop₃ p r ns ms os → Nest.ListDrop₃ p r' ns os os
  | _, _, _, .nil => .nil
  | _, _, _, .cons h hs => .cons (h.double_last hr) (hs.double_last hr)

end

mutual

theorem Nest.Drop₃.all_left {p : α → Prop} {r : α → β → γ → Prop} {q : β → Prop}
    (hr : ∀ a b c, r a b c → q b) : {n : Nest α} → {m : Nest β} → {o : Nest γ} →
      Nest.Drop₃ p r n m o → Nest.All q m
  | _, _, _, .plain _ => .plain
  | _, _, _, .direct h => .direct (hr _ _ _ h)
  | _, _, _, .inst h => .inst (h.all_left hr)

theorem Nest.ListDrop₃.all_left {p : α → Prop} {r : α → β → γ → Prop} {q : β → Prop}
    (hr : ∀ a b c, r a b c → q b) :
    {ns : List (Nest α)} → {ms : List (Nest β)} → {os : List (Nest γ)} →
      Nest.ListDrop₃ p r ns ms os → Nest.ListRel₃ (fun b _ _ => q b) ms ms ms
  | _, _, _, .nil => .nil
  | _, _, _, .cons h hs => .cons (h.all_left hr) (hs.all_left hr)

end

mutual

theorem Nest.Drop₃.map_inl {δ : Type} {p : α → Prop} {r : α → β → γ → Prop} {q : δ → Prop}
    {r' : δ → β → γ → Prop} : {n : Nest α} → {m : Nest β} → {o : Nest γ} →
      Nest.Drop₃ p r n m o → Nest.Drop₃ (Sum.elim p q) (Sum.elim r r') (n.map .inl) m o
  | _, _, _, .plain h => .plain (Nest.All.map_rel₃ (f := Sum.inl) (g := Sum.inl) (h := Sum.inl)
      (r := fun a _ _ => Sum.elim p q a) (fun _ hp => hp) h)
  | _, _, _, .direct h => .direct h
  | _, _, _, .inst h => .inst h.map_inl

theorem Nest.ListDrop₃.map_inl {δ : Type} {p : α → Prop} {r : α → β → γ → Prop} {q : δ → Prop}
    {r' : δ → β → γ → Prop} : {ns : List (Nest α)} → {ms : List (Nest β)} → {os : List (Nest γ)} →
      Nest.ListDrop₃ p r ns ms os →
      Nest.ListDrop₃ (Sum.elim p q) (Sum.elim r r') (Nest.mapList .inl ns) ms os
  | _, _, _, .nil => .nil
  | _, _, _, .cons h hs => .cons h.map_inl hs.map_inl

end

/-- Every part of a nesting whose positions all satisfy `p` may be left out. -/
theorem Nest.ListDrop₃.plain {p : α → Prop} {r : α → β → γ → Prop} : {ns : List (Nest α)} →
    Nest.ListRel₃ (fun a _ _ => p a) ns ns ns →
    Nest.ListDrop₃ p r ns (ns.map fun _ => .plain) (ns.map fun _ => .plain)
  | [], _ => .nil
  | _ :: _, .cons h hs => .cons (.plain h) (Nest.ListDrop₃.plain hs)

/-- The nestings of an instance without some of its parts are those of the instances of the nestings
of its arguments without the same parts, or have no position. -/
theorem Nest.Drop₃.inst_args {p : α → Prop} {r : α → β → γ → Prop} {ns : List (Nest α)}
    {m : Nest β} {o : Nest γ} (h : Nest.Drop₃ p r (.inst ns) m o) :
    ∃ ms os, Nest.ListDrop₃ p r ns ms os ∧
      (m = .inst ms ∨ m = .plain ∧ ms.all Nest.isPlain = true) ∧
      (o = .inst os ∨ o = .plain ∧ os.all Nest.isPlain = true) := by
  cases h with
  | plain h =>
    cases h with
    | inst h => exact ⟨_, _, .plain h, .inr ⟨rfl, by simp [Nest.isPlain]⟩,
        .inr ⟨rfl, by simp [Nest.isPlain]⟩⟩
  | inst h => exact ⟨_, _, h, .inl rfl, .inl rfl⟩

/-- The variables of a scope of the arguments of an instance have no position when the arguments
have none. -/
theorem Nesting.ofArgs_plain : {Δ : Scope} → {ns : List (Nest α)} →
    ns.all Nest.isPlain = true → ∀ (e : Scope.Entry) (x : Var Δ e), Nesting.ofArgs ns x = .plain
  | [], _, _, _, x => by cases x
  | _ :: _, [], _, _, x => by cases x <;> rfl
  | _ :: _, _ :: _, h, _, .zero => by
    rw [List.all_cons, Bool.and_eq_true] at h
    exact Nest.isPlain_iff.1 h.1
  | _ :: _, _ :: _, h, _, .succ x => by
    rw [List.all_cons, Bool.and_eq_true] at h
    exact Nesting.ofArgs_plain h.2 _ x

/-- The nestings of the parts of a type of a block, at the positions of the arguments of an instance
and at those of the block, are those of the arguments without some of their parts, which are at the
positions of the arguments. -/
theorem innerNesting_drop₃ {p : α → Prop} {r : α → β → γ → Prop} {q : Name → Prop}
    {r' : Name → β → γ → Prop} : {Δ : Scope} → {ns : List (Nest α)} → {ms : List (Nest β)} →
      {os : List (Nest γ)} → Nest.ListDrop₃ p r ns ms os →
      Nesting.Drop₃ (Sum.elim p q) (Sum.elim r r') (innerNesting (Δ := Δ) ns) (Nesting.ofArgs ms)
        (Nesting.ofArgs os) :=
  fun h _ x => (Nesting.ofArgs_drop₃ h _ x).map_inl

end Sic.Core
