module

public import Sic.Core.Nesting
public import Sic.Core.Substitution.Rules

/-!
# Nesting of the Renamed Types

This module states that a renaming keeps the nesting of a type of annex 08 of RFC 36, at the
nestings of the variables that it renames, and so the nestings of the fields of a block, whose
variables have no position: the fields after a recursive field, which do not depend on it, are
renamed under it.
A variable of a scope keeps its nesting under new variables, which have no position.
A type keeps its nesting when levels replace its level variables, since the nesting does not read
the levels, and so do the variables of the scope of a destructor.
A function on the objects of the nestings of the variables and of the marks maps those of the
nesting of a type.

ADE have no declared types, and no nesting.
-/

@[expose] public section

namespace Sic.Core

variable {k : Nat} {α : Type}

theorem Nesting.lift_rename {Γ Δ : Scope} {e₀ : Scope.Entry} {ρ : Ren Γ Δ} {ν : Nesting α Δ}
    {ν' : Nesting α Γ} (h : ∀ (e : Scope.Entry) (x : Var Δ e), ν' (ρ x) = ν x) :
    ∀ (e : Scope.Entry) (x : Var (e₀ :: Δ) e),
      Nesting.lift @ν' (Ren.lift @ρ x) = Nesting.lift @ν x :=
  fun _ x =>
    match x with
    | .zero => rfl
    | .succ x => h _ x

theorem Nesting.liftN_rename :
    {Γ Δ : Scope} → (n : Nat) → {ρ : Ren Γ Δ} → {ν : Nesting α Δ} → {ν' : Nesting α Γ} →
      (∀ (e : Scope.Entry) (x : Var Δ e), ν' (ρ x) = ν x) →
      ∀ (e : Scope.Entry) (x : Var (Δ.extend n) e),
        Nesting.liftN n @ν' (Ren.liftN n @ρ x) = Nesting.liftN n @ν x
  | _, _, 0, _, _, _, h => h
  | _, _, n + 1, _, _, _, h => Nesting.liftN_rename n (Nesting.lift_rename h)

theorem Nesting.liftN_weakenN :
    {Γ : Scope} → (n : Nat) → (ν : Nesting α Γ) → {e : Scope.Entry} → (x : Var Γ e) →
      Nesting.liftN n @ν (x.weakenN n) = ν x
  | _, 0, _, _, _ => rfl
  | _, n + 1, ν, _, x => Nesting.liftN_weakenN n (Nesting.lift @ν) x.succ

mutual

theorem Term.nest_rename (mark : Name → Option α) :
    {Γ Δ : Scope} → (ρ : Ren Γ Δ) → {ν : Nesting α Δ} → {ν' : Nesting α Γ} →
      (∀ (e : Scope.Entry) (x : Var Δ e), ν' (ρ x) = ν x) → (A : Term k Δ) →
      (A.rename ρ).nest mark @ν' = A.nest mark @ν
  | _, _, _, _, _, h, .var x _ => h _ x
  | _, _, ρ, _, _, h, .inst _ _ _ _ as => by
    rw [Term.rename, Term.nest, Term.nest, InstanceArgs.nest_rename mark ρ h as]
  | _, _, _, _, _, _, .sort _ => rfl
  | _, _, _, _, _, _, .const _ _ _ _ => rfl
  | _, _, _, _, _, _, .ctor _ _ _ _ _ _ _ => rfl
  | _, _, _, _, _, _, .recursor _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | _, _, _, _, _, _, .obs _ _ _ _ _ _ _ _ => rfl
  | _, _, _, _, _, _, .corec _ _ _ _ _ _ _ _ _ => rfl
  | _, _, _, _, _, _, .equality .. | _, _, _, _, _, _, .refl ..
  | _, _, _, _, _, _, .transp .. | _, _, _, _, _, _, .propExt ..
  | _, _, _, _, _, _, .coind .. => rfl

theorem InstanceArgs.nest_rename (mark : Name → Option α) :
    {Γ Δ Ξ : Scope} → (ρ : Ren Γ Δ) → {ν : Nesting α Δ} → {ν' : Nesting α Γ} →
      (∀ (e : Scope.Entry) (x : Var Δ e), ν' (ρ x) = ν x) → (as : InstanceArgs k Δ Ξ) →
      (as.rename ρ).nest mark @ν' = as.nest mark @ν
  | _, _, _, _, _, _, _, .nil => rfl
  | _, _, _, ρ, _, _, h, .snoc as B => by
    rw [InstanceArgs.rename, InstanceArgs.nest, InstanceArgs.nest,
      Term.nest_rename mark (Ren.liftN _ ρ) (Nesting.liftN_rename _ h) B,
      InstanceArgs.nest_rename mark ρ h as]

end

theorem Term.blockNest_rename {Γ Δ : Scope} (names : List Name) (ρ : Ren Γ Δ) (A : Term k Δ) :
    (A.rename ρ).blockNest names = A.blockNest names :=
  Term.nest_rename _ ρ (fun _ _ => rfl) A

theorem Telescope.nest_rename {Γ Δ : Scope} (names : List Name) :
    {ps : List Parameter} → (ρ : Ren Γ Δ) → (Θ : Telescope k Δ ps) →
      (Θ.rename ρ).nest names = Θ.nest names
  | [], _, .nil => rfl
  | _ :: _, ρ, .cons _ _ A Θ => by
    rw [Telescope.rename, Telescope.nest, Telescope.nest, Term.blockNest_rename,
      Telescope.nest_rename names (Ren.lift ρ) Θ]

theorem Destructors.nested_rename :
    {Γ Δ : Scope} → {ns : List Name} → (ρ : Ren Γ Δ) → {ν : Nesting α Δ} → {ν' : Nesting α Γ} →
      (∀ (e : Scope.Entry) (x : Var Δ e), ν' (ρ x) = ν x) → (ds : Destructors k Δ ns) →
      (ds.rename ρ).nested @ν' = ds.nested @ν
  | _, _, _, _, _, _, _, .nil => rfl
  | _, _, _, ρ, _, _, h, .cons (ps := ps) _ _ _ _ B _ _ ds => by
    rw [Destructors.rename, Destructors.nested, Destructors.nested,
      Term.nest_rename _ (Ren.liftN ps.length ρ) (Nesting.liftN_rename ps.length h) B,
      Destructors.nested_rename (Ren.lift ρ) (Nesting.lift_rename h) ds]

theorem Destructors.nest_rename {Γ Δ : Scope} (names : List Name) :
    {ns : List Name} → (ρ : Ren Γ Δ) → (ds : Destructors k Δ ns) →
      (ds.rename ρ).nest names = ds.nest names
  | _, _, .nil => rfl
  | _, ρ, .cons _ _ _ _ B _ _ ds => by
    rw [Destructors.rename, Destructors.nest, Destructors.nest, Term.blockNest_rename,
      Destructors.nest_rename names (Ren.lift ρ) ds]

theorem Destructors.Plain.rename {Γ Δ : Scope} {names : List Name} {ns : List Name} (ρ : Ren Γ Δ)
    {ds : Destructors k Δ ns} (h : ds.Plain names) : (ds.rename ρ).Plain names :=
  fun ν hν => h ν (Destructors.nest_rename names ρ ds ▸ hν)

theorem Destructors.Direct.of_rename {Γ Δ : Scope} {names : List Name} {D : Name}
    {ns : List Name} (ρ : Ren Γ Δ) {ds : Destructors k Δ ns} (h : (ds.rename ρ).Direct names D) :
    ds.Direct names D :=
  fun ν hν => h ν ((Destructors.nest_rename names ρ ds).symm ▸ hν)

mutual

theorem Term.nest_substLevels {k' : Nat} (mark : Name → Option α) (ls' : Fin k → Level k') :
    {Γ : Scope} → {ν : Nesting α Γ} → (A : Term k Γ) →
      (A.substLevels ls').nest mark @ν = A.nest mark @ν
  | _, _, .var _ _ => by rw [Term.substLevels, Term.nest, Term.nest]
  | _, _, .inst _ _ _ _ as => by
    rw [Term.substLevels, Term.nest, Term.nest, InstanceArgs.nest_substLevels mark ls' as]
  | _, _, .sort _ => by rw [Term.substLevels]; rfl
  | _, _, .const _ _ _ _ => by rw [Term.substLevels]; rfl
  | _, _, .ctor _ _ _ _ _ _ _ => by rw [Term.substLevels]; rfl
  | _, _, .recursor _ _ _ _ _ _ _ _ _ _ _ _ => by rw [Term.substLevels]; rfl
  | _, _, .obs _ _ _ _ _ _ _ _ => by rw [Term.substLevels]; rfl
  | _, _, .corec _ _ _ _ _ _ _ _ _ => by rw [Term.substLevels]; rfl
  | _, _, .equality .. | _, _, .refl ..
  | _, _, .transp .. | _, _, .propExt .. | _, _, .coind .. => by rw [Term.substLevels]; rfl

theorem InstanceArgs.nest_substLevels {k' : Nat} (mark : Name → Option α)
    (ls' : Fin k → Level k') :
    {Γ Δ : Scope} → {ν : Nesting α Γ} → (as : InstanceArgs k Γ Δ) →
      (as.substLevels ls').nest mark @ν = as.nest mark @ν
  | _, _, _, .nil => rfl
  | _, _, _, .snoc as B => by
    rw [InstanceArgs.substLevels, InstanceArgs.nest, InstanceArgs.nest,
      Term.nest_substLevels mark ls' B, InstanceArgs.nest_substLevels mark ls' as]

end

theorem Term.blockNest_substLevels {k' : Nat} (names : List Name) (ls' : Fin k → Level k')
    {Γ : Scope} (A : Term k Γ) : (A.substLevels ls').blockNest names = A.blockNest names :=
  Term.nest_substLevels _ ls' A

theorem Destructors.nest_substLevels {k' : Nat} (names : List Name) (ls' : Fin k → Level k') :
    {Γ : Scope} → {ns : List Name} → (ds : Destructors k Γ ns) →
      (ds.substLevels ls').nest names = ds.nest names
  | _, _, .nil => rfl
  | _, _, .cons _ _ _ _ B _ _ ds => by
    rw [Destructors.substLevels, Destructors.nest, Destructors.nest, Term.blockNest_substLevels,
      Destructors.nest_substLevels names ls' ds]

theorem Destructors.nestInAt_substLevels {k' : Nat} (mark : Name → Option α)
    (ls' : Fin k → Level k') :
    {Γ : Scope} → {ν : Nesting α Γ} → {ns : List Name} → (ds : Destructors k Γ ns) → (i : Nat) →
      (ds.substLevels ls').nestInAt mark @ν i = ds.nestInAt mark @ν i
  | _, _, _, .nil, _ => rfl
  | _, _, _, .cons _ _ _ _ B _ _ _, 0 => Term.nest_substLevels mark ls' B
  | _, _, _, .cons _ _ _ _ _ _ _ ds, i + 1 => Destructors.nestInAt_substLevels mark ls' ds i

theorem Destructors.Plain.substLevels {k' : Nat} {names : List Name} (ls' : Fin k → Level k')
    {Γ : Scope} {ns : List Name} {ds : Destructors k Γ ns} (h : ds.Plain names) :
    (ds.substLevels ls').Plain names :=
  fun ν hν => h ν (Destructors.nest_substLevels names ls' ds ▸ hν)

theorem Destructors.Direct.substLevels {k' : Nat} {names : List Name} {D : Name}
    (ls' : Fin k → Level k') {Γ : Scope} {ns : List Name} {ds : Destructors k Γ ns}
    (h : ds.Direct names D) : (ds.substLevels ls').Direct names D :=
  fun ν hν => h ν (Destructors.nest_substLevels names ls' ds ▸ hν)

theorem Telescope.nestIn_substLevels {k' : Nat} (mark : Name → Option α)
    (ls' : Fin k → Level k') :
    {Γ : Scope} → {ν : Nesting α Γ} → {ps : List Parameter} → (Θ : Telescope k Γ ps) →
      (Θ.substLevels ls').nestIn mark @ν = Θ.nestIn mark @ν
  | _, _, [], .nil => rfl
  | _, _, _ :: _, .cons _ _ A Θ => by
    rw [Telescope.substLevels, Telescope.nestIn, Telescope.nestIn, Term.nest_substLevels mark ls' A,
      Telescope.nestIn_substLevels mark ls' Θ]

theorem Telescope.nestInAt_substLevels {k' : Nat} (mark : Name → Option α)
    (ls' : Fin k → Level k') {Γ : Scope} (ν : Nesting α Γ) {ps : List Parameter}
    (Θ : Telescope k Γ ps) : (Θ.substLevels ls').nestInAt mark @ν = Θ.nestInAt mark @ν :=
  funext fun i => by rw [Telescope.nestInAt, Telescope.nestInAt, Telescope.nestIn_substLevels]

theorem Telescope.nest_substLevels {k k' : Nat} (names : List Name) (L : Fin k → Level k') :
    {Γ : Scope} → {ps : List Parameter} → (Θ : Telescope k Γ ps) →
      (Θ.substLevels L).nest names = Θ.nest names
  | _, [], .nil => rfl
  | _, _ :: _, .cons _ _ A Θ => by
    rw [Telescope.substLevels, Telescope.nest, Telescope.nest, Term.blockNest,
      Term.nest_substLevels, ← Term.blockNest, Telescope.nest_substLevels names L Θ]

theorem Destructors.Pos.nesting_substLevels {k' : Nat} (L : Fin k → Level k') {d : Name}
    {p q ς : Grading.Grade} {ps : List Parameter} :
    {Γ : Scope} → {nms : List Name} → {ds : Destructors k Γ nms} → {Ξ : Scope} →
      {Θ : Telescope k Ξ ps} → {B : Term k (Ξ.extend ps.length)} →
      {ψ : ResultOwnership Grading.Grade ps.length} → (hpos : ds.Pos d p q ς Ξ Θ B ψ) →
      (ν : Nesting α Γ) → @Eq (Nesting α Ξ) ((hpos.substLevels L).nesting @ν) (hpos.nesting @ν)
  | _, _, _, _, _, _, _, .here, _ => rfl
  | _, _, _, _, _, _, _, .there h, ν => h.nesting_substLevels L (Nesting.lift @ν)

/-! ## Substituted Types

A substitution of the first order that gives each variable a value of its nesting keeps the nesting
of a type, and a map of the nestings maps the nesting of a type. -/

/-- The nesting of what a substitution of the first order gives a variable. -/
def Val.nest {Γ : Scope} {e : Scope.Entry} (mark : Name → Option α) (ν : Nesting α Γ) :
    Val k Γ e → Nest α
  | .var y => ν y
  | .term t => t.nest mark @ν

theorem Val.nest_rename (mark : Name → Option α) {Γ Δ : Scope} (ρ : Ren Γ Δ) {ν : Nesting α Δ}
    {ν' : Nesting α Γ} (h : ∀ (e : Scope.Entry) (x : Var Δ e), ν' (ρ x) = ν x) {e : Scope.Entry} :
    (v : Val k Δ e) → (v.rename ρ).nest mark @ν' = v.nest mark @ν
  | .var y => h _ y
  | .term t => Term.nest_rename mark ρ h t

theorem Val.nest_apply (mark : Name → Option α) {Γ : Scope} {ν : Nesting α Γ} {e : Scope.Entry} :
    (v : Val k Γ e) → (us : Args k Γ e.params) → (v.apply us).nest mark @ν = v.nest mark @ν
  | .var _, _ => rfl
  | .term _, _ => rfl

theorem Subst₀.lift_nest (mark : Name → Option α) {Γ Δ : Scope} {e₀ : Scope.Entry}
    {σ : Subst₀ k Γ Δ} {ν : Nesting α Δ} {ν' : Nesting α Γ}
    (h : ∀ (e : Scope.Entry) (x : Var Δ e), (σ x).nest mark @ν' = ν x) :
    ∀ (e : Scope.Entry) (x : Var (e₀ :: Δ) e),
      (Subst₀.lift σ x).nest mark (Nesting.lift @ν') = Nesting.lift @ν x :=
  fun _ x =>
    match x with
    | .zero => rfl
    | .succ x => (Val.nest_rename mark Ren.weaken (fun _ _ => rfl) (σ x)).trans (h _ x)

theorem Subst₀.liftN_nest (mark : Name → Option α) :
    {Γ Δ : Scope} → (n : Nat) → {σ : Subst₀ k Γ Δ} → {ν : Nesting α Δ} → {ν' : Nesting α Γ} →
      (∀ (e : Scope.Entry) (x : Var Δ e), (σ x).nest mark @ν' = ν x) →
      ∀ (e : Scope.Entry) (x : Var (Δ.extend n) e),
        (Subst₀.liftN n σ x).nest mark (Nesting.liftN n @ν') = Nesting.liftN n @ν x
  | _, _, 0, _, _, _, h => h
  | _, _, n + 1, _, _, _, h => Subst₀.liftN_nest mark n (Subst₀.lift_nest mark h)

mutual

theorem Term.nest_subst₀ (mark : Name → Option α) :
    {Γ Δ : Scope} → (σ : Subst₀ k Γ Δ) → {ν : Nesting α Δ} → {ν' : Nesting α Γ} →
      (∀ (e : Scope.Entry) (x : Var Δ e), (σ x).nest mark @ν' = ν x) → (A : Term k Δ) →
      (A.subst₀ σ).nest mark @ν' = A.nest mark @ν
  | _, _, σ, _, _, h, .var x ts => by
    rw [Term.subst₀_var, Val.nest_apply]
    exact h _ x
  | _, _, σ, _, _, h, .inst _ _ _ _ as => by
    rw [Term.subst₀, Term.nest, Term.nest, InstanceArgs.nest_subst₀ mark σ h as]
  | _, _, _, _, _, _, .sort _ => by rw [Term.subst₀]; rfl
  | _, _, _, _, _, _, .const _ _ _ _ => by rw [Term.subst₀]; rfl
  | _, _, _, _, _, _, .ctor _ _ _ _ _ _ _ => by rw [Term.subst₀]; rfl
  | _, _, _, _, _, _, .recursor _ _ _ _ _ _ _ _ _ _ _ _ => by rw [Term.subst₀]; rfl
  | _, _, _, _, _, _, .obs _ _ _ _ _ _ _ _ => by rw [Term.subst₀]; rfl
  | _, _, _, _, _, _, .corec _ _ _ _ _ _ _ _ _ => by rw [Term.subst₀]; rfl
  | _, _, _, _, _, _, .equality .. | _, _, _, _, _, _, .refl ..
  | _, _, _, _, _, _, .transp .. | _, _, _, _, _, _, .propExt .. | _, _, _, _, _, _, .coind .. => by
    rw [Term.subst₀]; rfl

theorem InstanceArgs.nest_subst₀ (mark : Name → Option α) :
    {Γ Δ Ξ : Scope} → (σ : Subst₀ k Γ Δ) → {ν : Nesting α Δ} → {ν' : Nesting α Γ} →
      (∀ (e : Scope.Entry) (x : Var Δ e), (σ x).nest mark @ν' = ν x) →
      (as : InstanceArgs k Δ Ξ) → (as.subst₀ σ).nest mark @ν' = as.nest mark @ν
  | _, _, _, _, _, _, _, .nil => rfl
  | _, _, _, σ, _, _, h, .snoc as B => by
    rw [InstanceArgs.subst₀, InstanceArgs.nest, InstanceArgs.nest,
      Term.nest_subst₀ mark _ (Subst₀.liftN_nest mark _ h) B, InstanceArgs.nest_subst₀ mark σ h as]

end

theorem Term.nest_instantiate (mark : Name → Option α) {Γ : Scope} {ps : List Parameter}
    {ν : Nesting α Γ} (B : Term k (Γ.extend ps.length)) (ts : Args k Γ ps) :
    (B.instantiate ts).nest mark @ν = B.nest mark (fun x => (ts.toSubst₀ x).nest mark @ν) := by
  rw [Term.instantiate_eq_subst₀]
  exact Term.nest_subst₀ mark _ (fun _ _ => rfl) B

theorem Nest.ofArgs_map {β : Type} (f : α → β) (ns : List (Nest α)) :
    (Nest.ofArgs ns).map f = Nest.ofArgs (Nest.mapList f ns) := by
  have hall : ∀ ns : List (Nest α), (Nest.mapList f ns).all Nest.isPlain = ns.all Nest.isPlain := by
    intro ns
    induction ns with
    | nil => rfl
    | cons n ns ih =>
      rw [Nest.mapList, List.all_cons, List.all_cons, ih]
      cases n <;> rfl
  unfold Nest.ofArgs
  rw [hall]
  split <;> rfl

mutual

theorem Nest.map_map {β γ : Type} (g : α → β) (f : β → γ) : (n : Nest α) →
    (n.map g).map f = n.map fun a => f (g a)
  | .plain => rfl
  | .direct _ => rfl
  | .inst ns => congrArg Nest.inst (Nest.mapList_map g f ns)

theorem Nest.mapList_map {β γ : Type} (g : α → β) (f : β → γ) : (ns : List (Nest α)) →
    Nest.mapList f (Nest.mapList g ns) = Nest.mapList (fun a => f (g a)) ns
  | [] => rfl
  | n :: ns => by
    rw [Nest.mapList, Nest.mapList, Nest.mapList, Nest.map_map g f n, Nest.mapList_map g f ns]

end

theorem Nesting.lift_map {β : Type} (f : α → β) {Γ : Scope} {e₀ : Scope.Entry} {ν : Nesting α Γ}
    {ν' : Nesting β Γ} (h : ∀ (e : Scope.Entry) (x : Var Γ e), (ν x).map f = ν' x) :
    ∀ (e : Scope.Entry) (x : Var (e₀ :: Γ) e),
      (Nesting.lift @ν x).map f = Nesting.lift @ν' x :=
  fun _ x =>
    match x with
    | .zero => rfl
    | .succ x => h _ x

theorem Nesting.liftN_map {β : Type} (f : α → β) :
    {Γ : Scope} → (n : Nat) → {ν : Nesting α Γ} → {ν' : Nesting β Γ} →
      (∀ (e : Scope.Entry) (x : Var Γ e), (ν x).map f = ν' x) →
      ∀ (e : Scope.Entry) (x : Var (Γ.extend n) e),
        (Nesting.liftN n @ν x).map f = Nesting.liftN n @ν' x
  | _, 0, _, _, h => h
  | _, n + 1, _, _, h => Nesting.liftN_map f n (Nesting.lift_map f h)

/-- The nestings under a new entry, mapped by `f`, are the mapped nestings under it. -/
theorem Nesting.map_lift {β : Type} (f : α → β) {Γ : Scope} {e₀ : Scope.Entry} (ν : Nesting α Γ) :
    @Nesting.map _ _ (e₀ :: Γ) f (Nesting.lift @ν) = @Nesting.lift _ _ e₀ (Nesting.map f @ν) :=
  funext fun _ => funext fun x => Nesting.lift_map f (fun _ _ => rfl) _ x

/-- The nestings under `n` new variables, mapped by `f`, are the mapped nestings under them. -/
theorem Nesting.map_liftN {β : Type} (f : α → β) {Γ : Scope} (n : Nat) (ν : Nesting α Γ) :
    @Nesting.map _ _ (Γ.extend n) f (Nesting.liftN n @ν) =
      @Nesting.liftN _ _ n (Nesting.map f @ν) :=
  funext fun _ => funext fun x => Nesting.liftN_map f n (fun _ _ => rfl) _ x

theorem Nest.marks_map {β : Type} (names : List Name) (f : α → β) (g : Name → α) :
    (fun D => (Nest.marks names g D).map f) = Nest.marks names fun D => f (g D) :=
  funext fun D => by
    unfold Nest.marks
    split <;> rfl

/-- The marks of a block that give each type its name, mapped by `f`, are the marks that give each
type its image by `f`. -/
theorem Nest.marks_id_map {β : Type} (names : List Name) (f : Name → β) :
    (fun D => (Nest.marks names id D).map f) = Nest.marks names f :=
  Nest.marks_map names f id

mutual

theorem Term.nest_map {β : Type} (f : α → β) (mark : Name → Option α) :
    {Γ : Scope} → {ν : Nesting α Γ} → {ν' : Nesting β Γ} →
      (∀ (e : Scope.Entry) (x : Var Γ e), (ν x).map f = ν' x) → (A : Term k Γ) →
      (A.nest mark @ν).map f = A.nest (fun D => (mark D).map f) @ν'
  | _, _, _, h, .var x _ => h _ x
  | _, _, _, h, .inst D _ _ _ as => by
    rw [Term.nest, Term.nest]
    cases mark D with
    | some a => rfl
    | none =>
      show (Nest.ofArgs _).map f = Nest.ofArgs _
      rw [Nest.ofArgs_map, InstanceArgs.nest_map f mark h as]
  | _, _, _, _, .sort _ => rfl
  | _, _, _, _, .const _ _ _ _ => rfl
  | _, _, _, _, .ctor _ _ _ _ _ _ _ => rfl
  | _, _, _, _, .recursor _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | _, _, _, _, .obs _ _ _ _ _ _ _ _ => rfl
  | _, _, _, _, .corec _ _ _ _ _ _ _ _ _ => rfl
  | _, _, _, _, .equality .. | _, _, _, _, .refl ..
  | _, _, _, _, .transp .. | _, _, _, _, .propExt .. | _, _, _, _, .coind .. => rfl

theorem InstanceArgs.nest_map {β : Type} (f : α → β) (mark : Name → Option α) :
    {Γ Δ : Scope} → {ν : Nesting α Γ} → {ν' : Nesting β Γ} →
      (∀ (e : Scope.Entry) (x : Var Γ e), (ν x).map f = ν' x) → (as : InstanceArgs k Γ Δ) →
      Nest.mapList f (as.nest mark @ν) = as.nest (fun D => (mark D).map f) @ν'
  | _, _, _, _, _, .nil => rfl
  | _, _, _, _, h, .snoc as B => by
    rw [InstanceArgs.nest, InstanceArgs.nest, Nest.mapList,
      Term.nest_map f mark (Nesting.liftN_map f _ h) B, InstanceArgs.nest_map f mark h as]

end

theorem Nesting.ofArgs_map {β : Type} (f : α → β) : {Γ : Scope} → (ns : List (Nest α)) →
    ∀ (e : Scope.Entry) (x : Var Γ e),
      (Nesting.ofArgs ns x).map f = Nesting.ofArgs (Nest.mapList f ns) x
  | _ :: _, [], _, .zero | _ :: _, [], _, .succ _ => rfl
  | _ :: _, _ :: _, _, .zero => rfl
  | _ :: _, _ :: ns, _, .succ x => Nesting.ofArgs_map f ns _ x

theorem innerNesting_map {β γ : Type} {Δ : Scope} (g : β ⊕ Name → γ) (νs : List (Nest β))
    (e : Scope.Entry) (x : Var Δ e) :
    (innerNesting νs x).map g = Nesting.ofArgs (Nest.mapList (fun b => g (.inl b)) νs) x := by
  rw [innerNesting, Nesting.map, Nest.map_map, Nesting.ofArgs_map]

theorem Telescope.nestIn_map {β : Type} (f : α → β) (mark : Name → Option α) :
    {Γ : Scope} → {ν : Nesting α Γ} → {ν' : Nesting β Γ} →
      (∀ (e : Scope.Entry) (x : Var Γ e), (ν x).map f = ν' x) → {ps : List Parameter} →
      (Θ : Telescope k Γ ps) →
      Nest.mapList f (Θ.nestIn mark @ν) = Θ.nestIn (fun D => (mark D).map f) @ν'
  | _, _, _, _, [], .nil => rfl
  | _, _, _, h, _ :: _, .cons _ _ A Θ => by
    rw [Telescope.nestIn, Telescope.nestIn, Nest.mapList, Term.nest_map f mark h A,
      Telescope.nestIn_map f mark (Nesting.lift_map f h) Θ]

theorem Telescope.nestInAt_map {β : Type} (f : α → β) (m : Name → Option α) :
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
theorem Telescope.nestInAt_plain {β : Type} (names : List Name) (g : Name → β) :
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

theorem Destructors.Pos.nesting_map {β : Type} (f : α → β) {d : Name}
    {p q ς : Sic.Grading.Grade} {ps : List Parameter} :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors k Γ ns} → {Ξ : Scope} →
      {Θ : Telescope k Ξ ps} → {B : Term k (Ξ.extend ps.length)} →
      {ψ : ResultOwnership Sic.Grading.Grade ps.length} → {ν : Nesting α Γ} →
      {ν' : Nesting β Γ} → (h : Destructors.Pos d p q ς ds Ξ Θ B ψ) →
      (∀ (e : Scope.Entry) (x : Var Γ e), (ν x).map f = ν' x) →
      ∀ (e : Scope.Entry) (x : Var Ξ e), (h.nesting @ν x).map f = h.nesting @ν' x
  | _, _, _, _, _, _, _, _, _, .here, hν => hν
  | _, _, _, _, _, _, _, _, _, .there h, hν =>
    Destructors.Pos.nesting_map f h (Nesting.lift_map f hν)

/-- The nestings of the scope of a destructor, mapped by `f`, are those that the mapped nestings of
the scope of the destructors give. -/
theorem Destructors.Pos.map_nesting {β : Type} (f : α → β) {d : Name} {p q ς : Sic.Grading.Grade}
    {ps : List Parameter} {Γ : Scope} {ns : List Name} {ds : Destructors k Γ ns} {Ξ : Scope}
    {Θ : Telescope k Ξ ps} {B : Term k (Ξ.extend ps.length)}
    {ψ : ResultOwnership Sic.Grading.Grade ps.length} {ν : Nesting α Γ}
    (h : Destructors.Pos d p q ς ds Ξ Θ B ψ) :
    @Nesting.map _ _ Ξ f (h.nesting @ν) =
      @Destructors.Pos.nesting _ _ _ _ _ _ _ _ _ _ _ _ _ _ h (Nesting.map f @ν) :=
  funext fun _ => funext fun x => Destructors.Pos.nesting_map f h (fun _ _ => rfl) _ x

/-! ## Substitutions by Marked Instances

A substitution that gives each variable a variable of its scope with the same nesting, or an
instance of a marked declared type, whose nesting is its mark, keeps the nesting of a type: the
substitution of the abstractions of the types of a block for the type variables of a nested field.
-/

/-- The substitution `θ` gives each variable of its scope, at the nesting `Λ`, a variable of the
other scope at the same nesting in `Λ'`, at arguments, or an instance of a declared type that `mark`
marks, the variable having the nesting of the mark. -/
def Subst.NestsMarked {Γ Δ : Scope} (mark : Name → Option α) (θ : Subst k Γ Δ)
    (Λ : Nesting α Δ) (Λ' : Nesting α Γ) : Prop :=
  ∀ {e : Scope.Entry} (x : Var Δ e),
    (∃ (Ξ : Scope) (D : Name) (qs : List Quality) (ls : List (Level k))
      (ps : List Sic.Grading.Grade) (as : InstanceArgs k (Γ.extend e.params.length) Ξ) (a : α),
      θ x = .inst D qs ls ps as ∧ mark D = some a ∧ Λ x = .direct a) ∨
      ∃ (y : Var Γ e) (us : Args k (Γ.extend e.params.length) e.params),
        θ x = .var (y.weakenN e.params.length) us ∧ Λ' y = Λ x

theorem Subst.NestsMarked.lift {Γ Δ : Scope} {mark : Name → Option α} {e₀ : Scope.Entry}
    {θ : Subst k Γ Δ} {ν : Nesting α Δ} {ν' : Nesting α Γ} (h : Subst.NestsMarked mark θ @ν @ν') :
    Subst.NestsMarked mark (Subst.lift (e := e₀) θ) (Nesting.lift @ν) (Nesting.lift @ν') := by
  intro e x
  cases x with
  | zero => exact .inr ⟨.zero, Args.bound _, rfl, rfl⟩
  | succ x =>
    have e' : Subst.lift (e := e₀) θ (.succ x) = (θ x).rename (Ren.liftN _ Ren.weaken) := rfl
    rcases h x with ⟨Ξ, D, qs, ls, ps, as, a, hθ, hm, hν⟩ | ⟨y, us, hθ, hν⟩
    · rw [show θ x = _ from hθ, Term.rename] at e'
      exact .inl ⟨_, _, _, _, _, _, _, e', hm, hν⟩
    · rw [show θ x = _ from hθ, Term.rename, Ren.liftN_weakenN] at e'
      exact .inr ⟨.succ y, _, e', hν⟩

theorem Subst.NestsMarked.liftN {mark : Name → Option α} :
    (n : Nat) → {Γ Δ : Scope} → {θ : Subst k Γ Δ} → {ν : Nesting α Δ} → {ν' : Nesting α Γ} →
      Subst.NestsMarked mark θ @ν @ν' →
        Subst.NestsMarked mark (Subst.liftN n θ) (Nesting.liftN n @ν) (Nesting.liftN n @ν')
  | 0, _, _, _, _, _, h => h
  | n + 1, Γ, Δ, _, _, _, h => Subst.NestsMarked.liftN n (Γ := .var :: Γ) (Δ := .var :: Δ) h.lift

mutual

theorem Term.nest_subst_marked {mark : Name → Option α} :
    {Γ Δ : Scope} → {θ : Subst k Γ Δ} → {ν : Nesting α Δ} → {ν' : Nesting α Γ} →
      Subst.NestsMarked mark θ @ν @ν' → (A : Term k Δ) →
        (A.subst θ).nest mark @ν' = A.nest mark @ν
  | _, _, θ, _, _, h, .var x ts => by
    rw [Term.subst]
    rcases h x with ⟨Ξ, D, qs, ls, ps, as, a, hθ, hm, hν⟩ | ⟨y, us, hθ, hν⟩
    · rw [show θ x = _ from hθ, Term.instantiate_eq_subst₀, Term.subst₀]
      show (match mark D with | some a => Nest.direct a | none => _) = _
      rw [hm]
      exact hν.symm
    · rw [show θ x = _ from hθ, Term.instantiate_eq_subst₀, Term.subst₀_var,
        Args.toSubst₀_weakenN]
      exact hν
  | _, _, _, _, _, h, .inst _ _ _ _ as => by
    rw [Term.subst, Term.nest, Term.nest, InstanceArgs.nest_subst_marked h as]
  | _, _, _, _, _, _, .sort _ => by rw [Term.subst]; rfl
  | _, _, _, _, _, _, .const _ _ _ _ => by rw [Term.subst]; rfl
  | _, _, _, _, _, _, .ctor _ _ _ _ _ _ _ => by rw [Term.subst]; rfl
  | _, _, _, _, _, _, .recursor _ _ _ _ _ _ _ _ _ _ _ _ => by rw [Term.subst]; rfl
  | _, _, _, _, _, _, .obs _ _ _ _ _ _ _ _ => by rw [Term.subst]; rfl
  | _, _, _, _, _, _, .corec _ _ _ _ _ _ _ _ _ => by rw [Term.subst]; rfl
  | _, _, _, _, _, _, .equality .. | _, _, _, _, _, _, .refl ..
  | _, _, _, _, _, _, .transp .. | _, _, _, _, _, _, .propExt .. | _, _, _, _, _, _, .coind .. => by
    rw [Term.subst]; rfl

theorem InstanceArgs.nest_subst_marked {mark : Name → Option α} :
    {Γ Δ Ξ : Scope} → {θ : Subst k Γ Δ} → {ν : Nesting α Δ} → {ν' : Nesting α Γ} →
      Subst.NestsMarked mark θ @ν @ν' → (as : InstanceArgs k Δ Ξ) →
        (as.subst θ).nest mark @ν' = as.nest mark @ν
  | _, _, _, _, _, _, _, .nil => rfl
  | _, _, _, _, _, _, h, .snoc as B => by
    rw [InstanceArgs.subst, InstanceArgs.nest, InstanceArgs.nest,
      Term.nest_subst_marked (h.liftN _) B, InstanceArgs.nest_subst_marked h as]

end

mutual

theorem Term.instancesAt_rename :
    {Γ Δ : Scope} → (ρ : Ren Γ Δ) → {ν : Nest α} → {A : Term k Δ} → A.InstancesAt ν →
      (A.rename ρ).InstancesAt ν
  | _, _, _, .plain, _, _ => trivial
  | _, _, _, .direct _, .inst .., _ => trivial
  | _, _, _, .direct _, .var .., h
  | _, _, _, .direct _, .sort _, h
  | _, _, _, .direct _, .const .., h
  | _, _, _, .direct _, .ctor .., h
  | _, _, _, .direct _, .recursor .., h
  | _, _, _, .direct _, .obs .., h
  | _, _, _, .direct _, .corec .., h
  | _, _, _, .direct _, .equality .., h
  | _, _, _, .direct _, .refl .., h
  | _, _, _, .direct _, .transp .., h
  | _, _, _, .direct _, .propExt .., h
  | _, _, _, .direct _, .coind .., h
  | _, _, _, .inst _, .var .., h
  | _, _, _, .inst _, .sort _, h
  | _, _, _, .inst _, .const .., h
  | _, _, _, .inst _, .ctor .., h
  | _, _, _, .inst _, .recursor .., h
  | _, _, _, .inst _, .obs .., h
  | _, _, _, .inst _, .corec .., h
  | _, _, _, .inst _, .equality .., h
  | _, _, _, .inst _, .refl .., h
  | _, _, _, .inst _, .transp .., h
  | _, _, _, .inst _, .propExt .., h
  | _, _, _, .inst _, .coind .., h => h.elim
  | _, _, ρ, .inst _, .inst _ _ _ _ as, h => InstanceArgs.instancesAt_rename ρ (A := as) h

theorem InstanceArgs.instancesAt_rename :
    {Γ Δ Ξ : Scope} → (ρ : Ren Γ Δ) → {νs : List (Nest α)} →
      {A : InstanceArgs k Δ Ξ} → A.InstancesAt νs → (A.rename ρ).InstancesAt νs
  | _, _, _, _, [], _, _ => trivial
  | _, _, _, _, _ :: _, .nil, _ => trivial
  | _, _, _, ρ, _ :: _, .snoc _ _, h =>
    ⟨Term.instancesAt_rename (Ren.liftN _ ρ) h.1, InstanceArgs.instancesAt_rename ρ h.2⟩

end

mutual

theorem Term.instancesAt_subst :
    {Γ Δ : Scope} → (θ : Subst k Γ Δ) → {ν : Nest α} → {A : Term k Δ} → A.InstancesAt ν →
      (A.subst θ).InstancesAt ν
  | _, _, _, .plain, _, _ => trivial
  | _, _, _, .direct _, .inst .., _ => trivial
  | _, _, _, .direct _, .var .., h
  | _, _, _, .direct _, .sort _, h
  | _, _, _, .direct _, .const .., h
  | _, _, _, .direct _, .ctor .., h
  | _, _, _, .direct _, .recursor .., h
  | _, _, _, .direct _, .obs .., h
  | _, _, _, .direct _, .corec .., h
  | _, _, _, .direct _, .equality .., h
  | _, _, _, .direct _, .refl .., h
  | _, _, _, .direct _, .transp .., h
  | _, _, _, .direct _, .propExt .., h
  | _, _, _, .direct _, .coind .., h
  | _, _, _, .inst _, .var .., h
  | _, _, _, .inst _, .sort _, h
  | _, _, _, .inst _, .const .., h
  | _, _, _, .inst _, .ctor .., h
  | _, _, _, .inst _, .recursor .., h
  | _, _, _, .inst _, .obs .., h
  | _, _, _, .inst _, .corec .., h
  | _, _, _, .inst _, .equality .., h
  | _, _, _, .inst _, .refl .., h
  | _, _, _, .inst _, .transp .., h
  | _, _, _, .inst _, .propExt .., h
  | _, _, _, .inst _, .coind .., h => h.elim
  | _, _, θ, .inst _, .inst _ _ _ _ as, h => InstanceArgs.instancesAt_subst θ (A := as) h

theorem InstanceArgs.instancesAt_subst :
    {Γ Δ Ξ : Scope} → (θ : Subst k Γ Δ) → {νs : List (Nest α)} →
      {A : InstanceArgs k Δ Ξ} → A.InstancesAt νs → (A.subst θ).InstancesAt νs
  | _, _, _, _, [], _, _ => trivial
  | _, _, _, _, _ :: _, .nil, _ => trivial
  | _, _, _, θ, _ :: _, .snoc _ _, h =>
    ⟨Term.instancesAt_subst (Subst.liftN _ θ) h.1, InstanceArgs.instancesAt_subst θ h.2⟩

end

mutual

theorem Term.instancesAt_subst₀ :
    {Γ Δ : Scope} → (σ : Subst₀ k Γ Δ) → {ν : Nest α} → {A : Term k Δ} → A.InstancesAt ν →
      (A.subst₀ σ).InstancesAt ν
  | _, _, _, .plain, _, _ => trivial
  | _, _, _, .direct _, .inst .., _ => trivial
  | _, _, _, .direct _, .var .., h
  | _, _, _, .direct _, .sort _, h
  | _, _, _, .direct _, .const .., h
  | _, _, _, .direct _, .ctor .., h
  | _, _, _, .direct _, .recursor .., h
  | _, _, _, .direct _, .obs .., h
  | _, _, _, .direct _, .corec .., h
  | _, _, _, .direct _, .equality .., h
  | _, _, _, .direct _, .refl .., h
  | _, _, _, .direct _, .transp .., h
  | _, _, _, .direct _, .propExt .., h
  | _, _, _, .direct _, .coind .., h
  | _, _, _, .inst _, .var .., h
  | _, _, _, .inst _, .sort _, h
  | _, _, _, .inst _, .const .., h
  | _, _, _, .inst _, .ctor .., h
  | _, _, _, .inst _, .recursor .., h
  | _, _, _, .inst _, .obs .., h
  | _, _, _, .inst _, .corec .., h
  | _, _, _, .inst _, .equality .., h
  | _, _, _, .inst _, .refl .., h
  | _, _, _, .inst _, .transp .., h
  | _, _, _, .inst _, .propExt .., h
  | _, _, _, .inst _, .coind .., h => h.elim
  | _, _, σ, .inst _, .inst _ _ _ _ as, h => InstanceArgs.instancesAt_subst₀ σ (A := as) h

theorem InstanceArgs.instancesAt_subst₀ :
    {Γ Δ Ξ : Scope} → (σ : Subst₀ k Γ Δ) → {νs : List (Nest α)} →
      {A : InstanceArgs k Δ Ξ} → A.InstancesAt νs → (A.subst₀ σ).InstancesAt νs
  | _, _, _, _, [], _, _ => trivial
  | _, _, _, _, _ :: _, .nil, _ => trivial
  | _, _, _, σ, _ :: _, .snoc _ _, h =>
    ⟨Term.instancesAt_subst₀ (Subst₀.liftN _ σ) h.1, InstanceArgs.instancesAt_subst₀ σ h.2⟩

end

mutual

theorem Term.instancesAt_substLevels {k' : Nat} (ls' : Fin k → Level k') :
    {Γ : Scope} → {ν : Nest α} → {A : Term k Γ} → A.InstancesAt ν →
      (A.substLevels ls').InstancesAt ν
  | _, .plain, _, _ => trivial
  | _, .direct _, .inst .., _ => trivial
  | _, .direct _, .var .., h
  | _, .direct _, .sort _, h
  | _, .direct _, .const .., h
  | _, .direct _, .ctor .., h
  | _, .direct _, .recursor .., h
  | _, .direct _, .obs .., h
  | _, .direct _, .corec .., h
  | _, .direct _, .equality .., h
  | _, .direct _, .refl .., h
  | _, .direct _, .transp .., h
  | _, .direct _, .propExt .., h
  | _, .direct _, .coind .., h
  | _, .inst _, .var .., h
  | _, .inst _, .sort _, h
  | _, .inst _, .const .., h
  | _, .inst _, .ctor .., h
  | _, .inst _, .recursor .., h
  | _, .inst _, .obs .., h
  | _, .inst _, .corec .., h
  | _, .inst _, .equality .., h
  | _, .inst _, .refl .., h
  | _, .inst _, .transp .., h
  | _, .inst _, .propExt .., h
  | _, .inst _, .coind .., h => h.elim
  | _, .inst _, .inst _ _ _ _ as, h => InstanceArgs.instancesAt_substLevels ls' (A := as) h

theorem InstanceArgs.instancesAt_substLevels {k' : Nat} (ls' : Fin k → Level k') :
    {Γ Δ : Scope} → {νs : List (Nest α)} → {A : InstanceArgs k Γ Δ} → A.InstancesAt νs →
      (A.substLevels ls').InstancesAt νs
  | _, _, [], _, _ => trivial
  | _, _, _ :: _, .nil, _ => trivial
  | _, _, _ :: _, .snoc _ _, h =>
    ⟨Term.instancesAt_substLevels ls' h.1, InstanceArgs.instancesAt_substLevels ls' h.2⟩

end

theorem Term.instancesAt_instantiateTerms {Γ : Scope} {ν : Nest α} :
    {n : Nat} → {A : Term k (Γ.extend n)} → {ts : Terms k Γ} → {A' : Term k Γ} →
      A.InstancesAt ν → A.instantiateTerms ts = some A' → A'.InstancesAt ν
  | 0, _, .nil, _, h, he => by cases he; exact h
  | _ + 1, _, .cons _ _, _, h, he =>
    Term.instancesAt_instantiateTerms (Term.instancesAt_subst₀ _ h) he
  | 0, _, .cons _ _, _, _, he | _ + 1, _, .nil, _, _, he => nomatch he

/-! ## Nestings of the Arguments of an Instance

The arguments of an instance have one nesting per parameter, and have the nestings `λ̄` when each of
them has the nesting of its parameter in `λ̄`.
They are instances at the positions of the nestings `λ̄` exactly when each of them is one at the
nesting of its parameter, and stay so when their arguments that vary are replaced, when only the
uniform parameters have positions. -/

theorem InstanceArgs.length_nest (mark : Name → Option α) {Γ : Scope} (ν : Nesting α Γ) :
    {Δ : Scope} → (as : InstanceArgs k Γ Δ) → (as.nest mark @ν).length = Δ.length
  | _, .nil => rfl
  | _, .snoc as _ => congrArg (· + 1) (InstanceArgs.length_nest mark ν as)

theorem InstanceArgs.nest_eq_of_toSubst (mark : Name → Option α) {Γ : Scope} {ν : Nesting α Γ} :
    {Δ : Scope} → (as : InstanceArgs k Γ Δ) → (νs : List (Nest α)) → νs.length = Δ.length →
      (∀ (e : Scope.Entry) (y : Var Δ e),
        (as.toSubst y).nest mark (Nesting.liftN e.params.length @ν) = Nesting.ofArgs νs y) →
      as.nest mark @ν = νs
  | _, .nil, [], _, _ => rfl
  | _, .snoc as _, n :: νs, hl, h => by
    rw [InstanceArgs.nest]
    exact List.cons_eq_cons.2 ⟨h _ .zero,
      InstanceArgs.nest_eq_of_toSubst mark as νs (Nat.succ.inj hl) fun e y => h e (.succ y)⟩

theorem Nest.all_plain_unique : {ns ms : List (Nest α)} → ns.length = ms.length →
    ns.all Nest.isPlain = true → ms.all Nest.isPlain = true → ns = ms
  | [], [], _, _, _ => rfl
  | .plain :: _, .plain :: _, hl, h, h' =>
    congrArg (.plain :: ·) (Nest.all_plain_unique (Nat.succ.inj hl) h h')

theorem Nest.ofArgs_inj {ns ms : List (Nest α)} (hl : ns.length = ms.length)
    (h : Nest.ofArgs ns = Nest.ofArgs ms) : ns = ms := by
  unfold Nest.ofArgs at h
  split at h <;> split at h
  · exact Nest.all_plain_unique hl ‹_› ‹_›
  · cases h
  · cases h
  · exact Nest.inst.inj h

theorem InstanceArgs.nest_eq_of_ofArgs {m m' : Name → Option α} {Γ Δ : Scope} {ν : Nesting α Γ}
    {as : InstanceArgs k Γ Δ} (h : Nest.ofArgs (as.nest m @ν) = Nest.ofArgs (as.nest m' @ν)) :
    as.nest m @ν = as.nest m' @ν := by
  unfold Nest.ofArgs at h
  split at h <;> split at h
  · rename_i h₁ h₂
    exact Nest.all_plain_unique
      ((as.length_nest m @ν).trans (as.length_nest m' @ν).symm) h₁ h₂
  · exact nomatch h
  · exact nomatch h
  · exact Nest.inst.inj h

mutual

/-- The nesting of a type at marks that give it the nesting it has at no mark, at nestings of the
variables that `f` maps and at the same marks, whose objects `g` maps, is the one that `f` maps. -/
theorem Term.nest_map_of_nest_eq {β : Type} {f g : α → β} {m : Name → Option α} :
    {Γ : Scope} → {ν : Nesting α Γ} → (A : Term k Γ) →
      A.nest m @ν = A.nest (fun _ => none) @ν →
      A.nest (fun D => (m D).map g) (Nesting.map f @ν) = (A.nest (fun _ => none) @ν).map f
  | _, _, .var _ _, _ => rfl
  | _, _, .inst D _ _ _ as, hA => by
    rw [Term.nest, Term.nest] at hA
    rw [Term.nest, Term.nest]
    cases hD : m D with
    | some a =>
      rw [hD] at hA
      exact absurd hA.symm (Nest.ofArgs_ne_direct _ _)
    | none =>
      rw [hD] at hA
      show Nest.ofArgs _ = (Nest.ofArgs _).map f
      rw [Nest.ofArgs_map, InstanceArgs.nest_map_of_nest_eq as (InstanceArgs.nest_eq_of_ofArgs hA)]
  | _, _, .sort _, _ | _, _, .const .., _ | _, _, .ctor .., _ | _, _, .recursor .., _
  | _, _, .obs .., _ | _, _, .corec .., _ | _, _, .equality .., _ | _, _, .refl .., _
  | _, _, .transp .., _ | _, _, .propExt .., _ | _, _, .coind .., _ => rfl

theorem InstanceArgs.nest_map_of_nest_eq {β : Type} {f g : α → β} {m : Name → Option α} :
    {Γ Δ : Scope} → {ν : Nesting α Γ} → (as : InstanceArgs k Γ Δ) →
      as.nest m @ν = as.nest (fun _ => none) @ν →
      as.nest (fun D => (m D).map g) (Nesting.map f @ν) =
        Nest.mapList f (as.nest (fun _ => none) @ν)
  | _, _, _, .nil, _ => rfl
  | _, _, ν, .snoc as B, hA => by
    rw [InstanceArgs.nest, InstanceArgs.nest] at hA
    obtain ⟨hB, has⟩ := List.cons_eq_cons.1 hA
    rw [InstanceArgs.nest, InstanceArgs.nest, Nest.mapList, ← Nesting.map_liftN,
      Term.nest_map_of_nest_eq B hB, InstanceArgs.nest_map_of_nest_eq as has]

end

theorem Term.nest_map_plain {β : Type} {f g : α → β} {m : Name → Option α} {Γ : Scope} (n : Nat)
    {ν : Nesting α Γ} {A : Term k (Γ.extend n)} (h : A.nest m (Nesting.liftN n @ν) = .plain) :
    A.nest (fun D => (m D).map g) (Nesting.liftN n (Nesting.map f @ν)) = .plain := by
  refine Nest.isPlain_iff.1 (Term.nest_marks_isPlain_mono (fun D hD => by rw [hD]; rfl)
    (Nesting.liftN_isPlain_mono n fun _ x hx => ?_) A (Nest.isPlain_iff.2 h))
  show ((ν x).map f).isPlain = true
  rw [Nest.isPlain_iff.1 hx]
  rfl

/-- Each argument of an instance is an instance at the positions of the nesting of its
parameter. -/
theorem InstanceArgs.instancesAt_toSubst {α : Type} {k : Nat} {Γ : Scope} :
    {Δ : Scope} → (νs : List (Nest α)) → (as : InstanceArgs k Γ Δ) → as.InstancesAt νs →
      ∀ (e : Scope.Entry) (x : Var Δ e), (as.toSubst x).InstancesAt (Nesting.ofArgs νs x)
  | _, [], _, _, _, x => by cases x <;> trivial
  | _, _ :: _, .nil, _, _, x => nomatch x
  | _, _ :: νs, .snoc as _, h, _, x =>
    match x with
    | .zero => h.1
    | .succ y => InstanceArgs.instancesAt_toSubst νs as h.2 _ y

/-- Arguments whose arguments are instances at the positions of the nestings of their parameters
are instances at these positions. -/
theorem InstanceArgs.instancesAt_of_toSubst {α : Type} {k : Nat} {Γ : Scope} :
    {Δ : Scope} → (νs : List (Nest α)) → (as : InstanceArgs k Γ Δ) →
      (∀ (e : Scope.Entry) (x : Var Δ e), (as.toSubst x).InstancesAt (Nesting.ofArgs νs x)) →
      as.InstancesAt νs
  | _, [], _, _ => trivial
  | _, _ :: _, .nil, _ => trivial
  | _, _ :: νs, .snoc as _, h =>
    ⟨h _ .zero, InstanceArgs.instancesAt_of_toSubst νs as fun e y => h e (.succ y)⟩

/-- The arguments of an instance at the positions of the nesting of its arguments are so at the
positions of theirs. -/
theorem InstanceArgs.instancesAt_of_ofArgs {α : Type} {k : Nat} {Γ Δ : Scope}
    {νs : List (Nest α)} {D : Name} {qs : List Quality} {ls : List (Level k)}
    {ps : List Grading.Grade}
    {as : InstanceArgs k Γ Δ} (h : (Term.inst D qs ls ps as).InstancesAt (Nest.ofArgs νs)) :
    as.InstancesAt νs := by
  unfold Nest.ofArgs at h
  split at h
  · refine InstanceArgs.instancesAt_of_toSubst _ _ fun e x => ?_
    rw [Nest.isPlain_iff.1 (Nesting.isPlain_ofArgs_of_all (by assumption) x)]
    trivial
  · exact h

/-- A substitution that gives each variable an instance at each position of its nesting does so
under new variables, which have no position. -/
theorem Subst.liftN_instancesAt :
    {Γ Δ : Scope} → (n : Nat) → (θ : Subst k Γ Δ) → {ν : Nesting α Δ} →
      (∀ (e : Scope.Entry) (x : Var Δ e), (θ x).InstancesAt (ν x)) →
      ∀ (e : Scope.Entry) (x : Var (Δ.extend n) e),
        (Subst.liftN n θ x).InstancesAt (Nesting.liftN n @ν x)
  | _, _, 0, _, _, h => h
  | Γ, Δ, n + 1, θ, _, h =>
    Subst.liftN_instancesAt (Γ := .var :: Γ) (Δ := .var :: Δ) n (Subst.lift θ) fun _ x =>
      match x with
      | .zero => trivial
      | .succ x => Term.instancesAt_rename _ (h _ x)

mutual

/-- A substitution that gives each variable an instance at each position of its nesting gives a
type such an instance at its own nesting. -/
theorem Term.instancesAt_nest_subst (mark : Name → Option α) :
    {Γ Δ : Scope} → (θ : Subst k Γ Δ) → {ν : Nesting α Δ} →
      (∀ (e : Scope.Entry) (x : Var Δ e), (θ x).InstancesAt (ν x)) → (A : Term k Δ) →
        (A.subst θ).InstancesAt (A.nest mark @ν)
  | _, _, θ, _, h, .var x ts => by
    rw [Term.subst, Term.instantiate_eq_subst₀]
    exact Term.instancesAt_subst₀ _ (h _ x)
  | _, _, θ, _, h, .inst D _ _ _ as => by
    rw [Term.subst]
    unfold Term.nest
    cases mark D with
    | some _ => trivial
    | none =>
      show Term.InstancesAt (Nest.ofArgs _) _
      unfold Nest.ofArgs
      split
      · trivial
      · exact InstanceArgs.instancesAt_nest_subst mark θ h as
  | _, _, _, _, _, .sort _ | _, _, _, _, _, .const .. | _, _, _, _, _, .ctor ..
  | _, _, _, _, _, .recursor .. | _, _, _, _, _, .obs .. | _, _, _, _, _, .corec ..
  | _, _, _, _, _, .equality .. | _, _, _, _, _, .refl .. | _, _, _, _, _, .transp ..
  | _, _, _, _, _, .propExt .. | _, _, _, _, _, .coind .. => trivial

/-- A substitution that gives each variable an instance at each position of its nesting gives
arguments such instances at their own nestings. -/
theorem InstanceArgs.instancesAt_nest_subst (mark : Name → Option α) :
    {Γ Δ Ξ : Scope} → (θ : Subst k Γ Δ) → {ν : Nesting α Δ} →
      (∀ (e : Scope.Entry) (x : Var Δ e), (θ x).InstancesAt (ν x)) → (as : InstanceArgs k Δ Ξ) →
        (as.subst θ).InstancesAt (as.nest mark @ν)
  | _, _, _, _, _, _, .nil => trivial
  | _, _, _, θ, _, h, .snoc as B =>
    ⟨Term.instancesAt_nest_subst mark (Subst.liftN _ θ) (Subst.liftN_instancesAt _ θ h) B,
      InstanceArgs.instancesAt_nest_subst mark θ h as⟩

end

/-- The observations of a term by the destructors before one, with arguments that are instances at
the positions of the nestings of the parameters, are such instances at the nestings of the scope of
this destructor. -/
theorem Destructors.Pos.instancesAt_obsSubst {k' : Nat} {Γ' : Scope} {d : Name}
    {p q ς : Grading.Grade} {ps' : List Parameter}
    {o : Name → (ps' : List Parameter) → Term k (Γ'.extend ps'.length)} :
    {Δ : Scope} → {ns : List Name} → {ds : Destructors k' Δ ns} → {Ξ : Scope} →
      {Θ : Telescope k' Ξ ps'} → {B : Term k' (Ξ.extend ps'.length)} →
      {ψ : ResultOwnership Grading.Grade ps'.length} → (hd : Destructors.Pos d p q ς ds Ξ Θ B ψ) →
      {σ : Subst k Γ' Δ} → {Λ : Nesting α Δ} →
      (∀ (e : Scope.Entry) (x : Var Δ e), (σ x).InstancesAt (Λ x)) →
      ∀ (e : Scope.Entry) (x : Var Ξ e), (hd.obsSubst o σ x).InstancesAt (hd.nesting @Λ x)
  | _, _, _, _, _, _, _, .here, _, _, h => h
  | _, _, _, _, _, _, _, .there hd, _, _, h => hd.instancesAt_obsSubst fun _ x =>
    match x with
    | .zero => trivial
    | .succ x => h _ x

/-- Arguments that are instances at the positions of their nestings stay so when their arguments
that vary are replaced, when only the uniform parameters have positions. -/
theorem InstanceArgs.instancesAt_withVarying {α : Type} {k : Nat} {Γ Δ : Scope} (n : Nat)
    (νs : List (Nest α))
    (h : ∀ (e : Scope.Entry) (x : Var (Δ.extend n) e), Nesting.ofArgs νs x ≠ .plain →
      x.level < Δ.length)
    {as : InstanceArgs k Γ (Δ.extend n)} (has : as.InstancesAt νs)
    (bs : Args k Γ (List.replicate n ⟨.zero, .zero⟩)) :
    ((as.uniform n).withVarying bs).InstancesAt νs := by
  refine InstanceArgs.instancesAt_of_toSubst νs _ fun e x => ?_
  rcases Nat.lt_or_ge x.level Δ.length with hl | hl
  · rw [InstanceArgs.toSubst_uniform_withVarying as bs x hl]
    exact InstanceArgs.instancesAt_toSubst νs as has e x
  · cases hc : Nesting.ofArgs νs x with
    | plain => trivial
    | _ => exact absurd (h e x fun e' => nomatch hc.symm.trans e') (Nat.not_lt.2 hl)

/-! ## Nestings of the Arguments That Vary

The nestings of the arguments of an instance whose `n` last parameters vary are those of its `n`
arguments that vary, the last one first, followed by those of its uniform arguments. -/

/-- A variable keeps its nesting when a last variable that varies, without position, follows it. -/
theorem Nesting.liftN_weakenTop {Γ : Scope} :
    (n : Nat) → (ν : Nesting α Γ) → ∀ {e : Scope.Entry} (x : Var (Γ.extend n) e),
      Nesting.liftN (n + 1) @ν (Ren.weakenTop n x) = Nesting.liftN n @ν x
  | 0, _, _, _ => rfl
  | n + 1, ν, _, x => Nesting.liftN_weakenTop (Γ := .var :: Γ) n (Nesting.lift @ν) x

theorem InstanceArgs.nest_split {Γ Δ : Scope} (mark : Name → Option α) (Λ : Nesting α Γ)
    (n : Nat) (as : InstanceArgs k Γ (Δ.extend n)) :
    as.nest mark Λ = ((as.varying n).nest mark Λ).reverse ++ (as.uniform n).nest mark Λ := by
  conv => lhs; rw [← InstanceArgs.withVarying_split n as]
  exact InstanceArgs.nest_withVarying mark Λ _ _

theorem InstanceArgs.length_varying_nest {Γ Δ : Scope} (mark : Name → Option α)
    (Λ : Nesting α Γ) (n : Nat) (as : InstanceArgs k Γ (Δ.extend n)) :
    ((as.varying n).nest mark Λ).reverse.length = n := by
  rw [List.length_reverse, Args.length_nest, List.length_replicate]

theorem InstanceArgs.drop_nest {Γ Δ : Scope} (mark : Name → Option α) (Λ : Nesting α Γ)
    (n : Nat) (as : InstanceArgs k Γ (Δ.extend n)) :
    (as.nest mark Λ).drop n = (as.uniform n).nest mark Λ := by
  rw [InstanceArgs.nest_split mark Λ n, List.drop_left' (InstanceArgs.length_varying_nest ..)]

theorem InstanceArgs.take_nest {Γ Δ : Scope} (mark : Name → Option α) (Λ : Nesting α Γ)
    (n : Nat) (as : InstanceArgs k Γ (Δ.extend n)) :
    (as.nest mark Λ).take n = ((as.varying n).nest mark Λ).reverse := by
  rw [InstanceArgs.nest_split mark Λ n, List.take_left' (InstanceArgs.length_varying_nest ..)]

/-- The arguments of an instance have no position when its arguments that vary and its uniform
arguments have none. -/
theorem InstanceArgs.all_nest_split {Γ Δ : Scope} (mark : Name → Option α) (Λ : Nesting α Γ)
    (f : Nest α → Bool) (n : Nat) (as : InstanceArgs k Γ (Δ.extend n)) :
    (as.nest mark Λ).all f =
      (((as.varying n).nest mark Λ).all f && ((as.uniform n).nest mark Λ).all f) := by
  rw [InstanceArgs.nest_split mark Λ n, List.all_append, List.all_reverse]

end Sic.Core
