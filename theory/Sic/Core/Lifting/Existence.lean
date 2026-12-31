module

public import Sic.Core.Lifting.Conditions
public import Sic.Core.Lifting.Functionality
public import Sic.Core.Lifting.Observations
public import Sic.Math.Choice
import Sic.Core.Lifting.MotivePositions
import Sic.Core.Positivity.Nesting
import Sic.Core.Positivity.Substitution
import Sic.Core.Substitution.Closed
import Sic.Core.Substitution.Composition
import Sic.Core.Substitution.Nesting
import Sic.Core.Syntax.Terms

/-!
# Existence of the Liftings of the Types

This module proves that a type has a lifting when it goes through codata types whose liftings the
signature declares only, down to parameters lifted and to the type of the block, and that the
destructors of a codata type then have one.
The hypotheses are on the outline of the type, so that they hold at every instance as soon as they
hold at one.
The lifting is found at each instance of the variables of the declaration, which are finitely many,
so that its body is chosen without the axiom of choice.

ADE have no declared types, and no liftings.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {k : Nat}

/-! ## Levels of the Motives -/

theorem Level.joins_le {L : Level k} :
    (ls : List (Level k)) → {l : Level k} → l ≤ L → (∀ l' ∈ ls, l' ≤ L) → l.joins ls ≤ L
  | [], _, h, _ => h
  | l₁ :: ls, l, h, hs => Level.joins_le ls (l := .max l l₁)
      (fun ρ => Nat.max_le.2 ⟨h ρ, hs _ (.head _) ρ⟩) fun l' hl' => hs l' (.tail _ hl')

theorem Level.mem_le_joins {l' : Level k} :
    (ls : List (Level k)) → (l : Level k) → l' ∈ ls → l' ≤ l.joins ls
  | l₁ :: ls, l, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact Level.le_joins ls (.max l l') fun ρ => Nat.le_max_right _ _
    · exact Level.mem_le_joins ls (.max l l₁) h

theorem Lifting.motiveLevel_le {S : List Nat} {i : Nat} (n : Nat) (hi : i ∈ S)
    (l : Level (n + S.length)) :
    Lifting.motiveLevel n S i ≤
      l.joins (List.ofFn fun i : Fin S.length => .var (Fin.natAdd n i)) := by
  refine Level.mem_le_joins _ _ (List.mem_ofFn.2 ⟨⟨S.idxOf i, List.idxOf_lt_length_of_mem hi⟩, ?_⟩)
  rw [Lifting.motiveLevel, dite_eq_left (List.idxOf_lt_length_of_mem hi)]

/-! ## Liftings of the Variables -/

variable {F : Name} {Δ₀ : Scope} {p : Nat → Bool} {L : Level k}

/-- The lifting `ρ` lifts the variables of a type read through the substitution `θ` whose levels
satisfy `p`, and the instances of the type `F` of a block of scope `Δ₀`, to motives of levels at
most `L`. -/
structure Lifting.Reads (F : Name) (Δ₀ : Scope) (p : Nat → Bool) (L : Level k) {Γ' Γ Ξ : Scope}
    (θ : Subst k Γ Ξ) (ρ : Lifting k Γ' Γ) : Prop where
  /-- The substitution keeps the positions. -/
  nests : ∃ Λ : Nesting Unit Ξ, Nesting.At @Λ p ∧ Subst.Nests θ @Λ ρ.nesting
  /-- The substitution gives a variable lifted a variable that has a motive. -/
  motive : ∀ {e : Scope.Entry} (x : Var Ξ e), p x.level = true →
    ∃ y w m, θ x = Var.eta y ∧ ρ.motive y = some (w, m) ∧ m.level ≤ L
  /-- The type of the block has a motive. -/
  block : ∃ (b : Lifting.BlockMotive k Γ' Γ) (Δ : Scope), ρ.block F = some b ∧
    Δ₀ = Δ.extend b.varying ∧ b.level ≤ L

theorem Lifting.Reads.lift {Γ' Γ Ξ : Scope} {θ : Subst k Γ Ξ} {ρ : Lifting k Γ' Γ}
    (h : Lifting.Reads F Δ₀ p L θ ρ) {e : Scope.Entry} :
    Lifting.Reads F Δ₀ p L (Subst.lift (e := e) θ) (ρ.lift (e := e)) where
  nests := by
    obtain ⟨Λ, hΛ, hθ⟩ := h.nests
    refine ⟨_, hΛ.lift, ?_⟩
    rw [Lifting.nesting_lift]
    exact hθ.lift
  motive := fun x hx => by
    cases x with
    | zero =>
      obtain ⟨Λ, hΛ, -⟩ := h.nests
      exact absurd (hΛ.lt _ hx) (Nat.lt_irrefl _)
    | succ x =>
      obtain ⟨y, w, m, hy, hw, hm⟩ := h.motive x hx
      refine ⟨.succ y, .succ w, m, ?_, ?_, hm⟩
      · show (θ x).rename (Ren.liftN _ Ren.weaken) = _
        rw [hy]
        exact Var.eta_rename _ y
      · show (ρ.motive y).map _ = _
        rw [hw]
        rfl
  block := by
    obtain ⟨b, Δ, hb, hΔ, hl⟩ := h.block
    exact ⟨b.lift, Δ, by show (ρ.block F).map _ = _; rw [hb]; rfl, hΔ, hl⟩

theorem Lifting.Reads.liftN : (n : Nat) → {Γ' Γ Ξ : Scope} → {θ : Subst k Γ Ξ} →
    {ρ : Lifting k Γ' Γ} → Lifting.Reads F Δ₀ p L θ ρ →
      Lifting.Reads F Δ₀ p L (Subst.liftN n θ) (ρ.liftN n)
  | 0, _, _, _, _, _, h => h
  | n + 1, Γ', Γ, Ξ, _, _, h =>
    liftN n (Γ' := .var :: Γ') (Γ := .var :: Γ) (Ξ := .var :: Ξ) h.lift

theorem Lifting.Reads.weaken {Γ' Γ Ξ : Scope} {θ : Subst k Γ Ξ} {ρ : Lifting k Γ' Γ}
    (h : Lifting.Reads F Δ₀ p L θ ρ) {e : Scope.Entry} :
    Lifting.Reads F Δ₀ p L θ (ρ.weaken (e := e)) where
  nests := by
    obtain ⟨Λ, hΛ, hθ⟩ := h.nests
    refine ⟨_, hΛ, ?_⟩
    rw [Lifting.nesting_weaken]
    exact hθ
  motive := fun x hx => by
    obtain ⟨y, w, m, hy, hw, hm⟩ := h.motive x hx
    exact ⟨y, .succ w, m, hy, by show (ρ.motive y).map _ = _; rw [hw]; rfl, hm⟩
  block := by
    obtain ⟨b, Δ, hb, hΔ, hl⟩ := h.block
    exact ⟨b.weaken, Δ, by show (ρ.block F).map _ = _; rw [hb]; rfl, hΔ, hl⟩

theorem Lifting.Reads.unlifted {Γ' Γ Ξ : Scope} {θ : Subst k Γ Ξ} {ρ : Lifting k Γ' Γ}
    (h : Lifting.Reads F Δ₀ p L θ ρ) {A : Term k Ξ} (hA : A.outline.isPlain [] p = true) :
    (A.subst θ).Unlifted ρ := by
  obtain ⟨Λ, hΛ, hθ⟩ := h.nests
  refine (Term.nest_subst_of hθ A).trans (Nest.isPlain_iff.1 ?_)
  exact (Term.isPlain_nest (by simp) hΛ A).trans hA

theorem Lifting.Reads.args_unlifted {Γ' Γ Ξ : Scope} {θ : Subst k Γ Ξ} {ρ : Lifting k Γ' Γ}
    (h : Lifting.Reads F Δ₀ p L θ ρ) : {ps : List Parameter} → {ts : Args k Ξ ps} →
      Outline.allPlain [] p ts.outline = true → (ts.subst θ).Unlifted ρ
  | [], .nil, _, _, hν => nomatch hν
  | _ :: _, .cons _ _, hts, _, hν => by
    simp only [Args.outline, Outline.allPlain, Bool.and_eq_true] at hts
    rcases List.mem_cons.1 hν with rfl | hν
    · exact h.unlifted hts.1
    · exact h.args_unlifted hts.2 _ hν

theorem Lifting.Reads.snocObs {F : Name} {Δ₀ : Scope} {p : Nat → Bool} {L : Level k}
    {Γ' Γ Ξ : Scope} {θ : Subst k Γ Ξ} {ρ : Lifting k Γ' Γ} (h : Lifting.Reads F Δ₀ p L θ ρ)
    {e : Scope.Entry} {Ψ : Scope} (D : Name) (qs : List Quality) (ls : List (Level k))
    (ps : List Grade) (as : InstanceArgs k (Γ.extend e.params.length) Ψ)
    (t : Term k (Γ.extend e.params.length)) (d : Name) (bs : Terms k (Γ.extend e.params.length)) :
    Lifting.Reads F Δ₀ p L (θ.snoc (e := e) (.obs D qs ls ps as t d bs)) ρ where
  nests := by
    obtain ⟨Λ, hΛ, hθ⟩ := h.nests
    exact ⟨_, hΛ.lift, hθ.snocObs D qs ls ps as t d bs⟩
  motive := fun x hx => by
    cases x with
    | zero =>
      obtain ⟨Λ, hΛ, -⟩ := h.nests
      exact absurd (hΛ.lt _ hx) (Nat.lt_irrefl _)
    | succ x => exact h.motive x hx
  block := h.block

/-! ## Liftings of a Type

A type whose outline has a lifting has one at any lifting of its variables, by recursion on the
type: the result at an instance of a declared type is the instance of its lifting at the arguments
lifted, whose level is that of the instance joined to those of the results at its arguments. -/

/-- The outline of a type that has a lifting at its positions: a parameter lifted, at arguments
without position, an instance of the type `F` of the block, or an instance of a codata type without
nested destructor, whose lifting the signature declares at the parameters whose arguments have a
position, all uniform, when these arguments have a lifting. -/
inductive Outline.Liftable (sig : Signature) (names : List Name) (F : Name) (Δ₀ : Scope)
    (p : Nat → Bool) : Outline → Prop
  /-- A parameter lifted. -/
  | var {l : Nat} {ts : List Outline} (hl : p l = true) (hts : Outline.allPlain [] p ts = true) :
      Outline.Liftable sig names F Δ₀ p (.var l ts)
  /-- An instance of the type of the block. -/
  | block {a b c : Nat} {as : List Outline} :
      Outline.Liftable sig names F Δ₀ p (.inst F a b c Δ₀ as)
  /-- An instance of a declared type out of the block. -/
  | inst {decl : TypeDeclaration} {D : Name} {a b c : Nat} {Δ : Scope} {as : List Outline}
      {ns : List Name} {body : decl.LiftingBody (Outline.positions names p as) ns}
      (h : .typeDeclaration decl ∈ sig) (hD : D ∈ decl.names) (hn : D ∉ names)
      (ha : a = decl.sorts) (hb : b = decl.levels) (hc : c = decl.grades) (hΔ : Δ = decl.scope)
      (hv : Outline.allPlain names p (as.take decl.varying) = true)
      (hS : Outline.allPlain names p as = false) (hq : decl.DirectCodata D)
      (hL : .typeDeclaration (decl.lifting D (Outline.positions names p as) ns body) ∈ sig)
      (has : ∀ o ∈ as, o.isPlain names p = false → Outline.Liftable sig names F Δ₀ p o) :
      Outline.Liftable sig names F Δ₀ p (.inst D a b c Δ as)

/-- Each lifting that the signature declares has a factor, whose existence the lifting of an
instance reads. -/
def Signature.HasFactors (sig : Signature) : Prop :=
  ∀ {decl : TypeDeclaration} {D : Name} {S : List Nat} {ns : List Name}
    {body : decl.LiftingBody S ns}, .typeDeclaration decl ∈ sig → D ∈ decl.names →
      .typeDeclaration (decl.lifting D S ns body) ∈ sig →
        ∀ I, ∃ π, Destructors.Factor sig (decl.liftingScope D S I) (body I) π

/-- The uniform arguments of an instance have a lifting when each of them that has a position has
one. -/
theorem InstanceArgs.exists_lifts {sig : Signature} {v : Lifting.Variables} {names : List Name}
    {F : Name} {Δ₀ : Scope} {p : Nat → Bool} {L : Level k} {Γ' Γ Ξ : Scope} {θ : Subst k Γ Ξ}
    {ρ : Lifting k Γ' Γ} (hρ : Lifting.Reads F Δ₀ p L θ ρ) :
    {Δ : Scope} → (as : InstanceArgs k Ξ Δ) →
      (∀ {e : Scope.Entry} (x : Var Δ e), (as.toSubst x).outline.isPlain names p = false →
        ∃ B' m, Term.Lifts sig v (ρ.liftN e.params.length).weaken
          ((as.toSubst x).blockNest names) (.var₀ .zero)
          ((as.toSubst x).subst (Subst.liftN e.params.length θ)) B' m ∧ m.level ≤ L) →
      ∃ (ms : List (Lifting.Result k)) (Δ' : Scope) (as' : InstanceArgs k Γ' Δ'),
        InstanceArgs.Lifts sig v ρ (as.nest (Nest.marks names id) Nesting.plain) (as.subst θ)
          (Outline.positions names p as.outline) ms as' ∧ ∀ m ∈ ms, m.level ≤ L
  | _, .nil, _ => ⟨[], _, .nil, .nil, nofun⟩
  | _, .snoc (e := e) (Δ := Δ) as B, h => by
    obtain ⟨ms, Δ', as', has, hms⟩ := InstanceArgs.exists_lifts hρ as fun x hx => h (.succ x) hx
    rw [InstanceArgs.subst, InstanceArgs.nest, Nesting.liftN_plain_eq, InstanceArgs.outline,
      Outline.positions]
    cases hB : B.outline.isPlain names p with
    | true =>
      obtain ⟨h₁, h₂⟩ := Outline.isPlain_left hB
      exact ⟨ms, _, _, .absent has ((hρ.liftN _).unlifted h₂)
        (Nest.isPlain_iff.1 ((Term.isPlain_blockNest names B).trans h₁)), hms⟩
    | false =>
      obtain ⟨B', m, hB', hm⟩ := h .zero hB
      rw [ite_eq_right Bool.false_ne_true, as.length_outline]
      refine ⟨ms ++ [m], _, _, .lifted has hB', fun m' hm' => ?_⟩
      rcases List.mem_append.1 hm' with h | h
      · exact hms _ h
      · cases List.mem_singleton.1 h; exact hm

mutual

/-- A type whose outline has a lifting has one, of a level at most the bound of the levels of the
motives and of the declared types that it goes through. -/
theorem Term.exists_lifts {sig : Signature} {v : Lifting.Variables} {names : List Name}
    {F : Name} {Δ₀ : Scope} {p : Nat → Bool} {L : Level k} (hF : F ∈ names)
    (hsig : sig.HasFactors) :
    {Ξ : Scope} → (A : Term k Ξ) → Outline.Liftable sig names F Δ₀ p A.outline →
      A.LevelsBelow sig names p L →
      ∀ {Γ' Γ : Scope} {θ : Subst k Γ Ξ} {ρ : Lifting k Γ' Γ}, Lifting.Reads F Δ₀ p L θ ρ →
        ∀ u : Term k Γ', ∃ A' m, Term.Lifts sig v ρ (A.blockNest names) u (A.subst θ) A' m ∧
          m.level ≤ L
  | _, .var x ts, hA, _, _, _, θ, ρ, hρ, u => by
    rw [Term.outline] at hA
    cases hA with
    | var hx hts =>
      obtain ⟨y, w, m, hy, hw, hm⟩ := hρ.motive x hx
      rw [Term.subst, show θ x = _ from hy, Var.eta_instantiate]
      exact ⟨_, m, .var hw (hρ.args_unlifted hts), hm⟩
  | _, .inst D qs ls ps as, hA, hl, _, _, θ, ρ, hρ, u => by
    have hrec := fun has hl => @InstanceArgs.exists_lifts_args sig v names F Δ₀ p L hF hsig _ _ as
      has hl _ _ θ ρ hρ
    rw [Term.outline] at hA
    generalize ha : qs.length = a at hA
    generalize hb : ls.length = b at hA
    generalize hc : ps.length = c at hA
    generalize ho : as.outline = os at hA
    cases hA with
    | block =>
      obtain ⟨b, Δ, hb, hΔ, hbl⟩ := hρ.block
      subst hΔ
      rw [Term.subst, Term.blockNest, Term.nest, show Nest.marks names id F = some F from
        ite_eq_left hF]
      exact ⟨_, _, .block hb, hbl⟩
    | inst h hD hn ha' hb' hc' hΔ hv hS hq hL has =>
      rename_i decl ns body
      subst hΔ ho
      have hI : decl.AsMany qs ls ps := ⟨⟨ha.trans ha', hc.trans hc'⟩, hb.trans hb'⟩
      simp only [Term.LevelsBelow] at hl
      have hl := hl hn
      have hm : Nest.marks names (id : Name → Name) D = none := (Nest.marks_eq_none_iff D).2 hn
      have hx {e : Scope.Entry} (x : Var decl.scope e) := hrec has hl.2 x
      have hsplit := InstanceArgs.outline_uniform decl.varying as
      have htake : as.outline.take decl.varying = (as.varying decl.varying).outline.reverse := by
        rw [hsplit]
        exact List.take_left' (by rw [List.length_reverse, Args.length_outline]; simp)
      have hvar : Outline.allPlain names p (as.varying decl.varying).outline = true := by
        rw [htake, Outline.allPlain_iff] at hv
        exact Outline.allPlain_iff.2 fun o ho => hv o (List.mem_reverse.2 ho)
      have hpos : Outline.positions names p as.outline =
          Outline.positions names p (as.uniform decl.varying).outline := by
        rw [hsplit]
        exact Outline.positions_append (by rwa [← htake])
      obtain ⟨ms, Δ', as', has', hms⟩ := InstanceArgs.exists_lifts (v := v) (sig := sig) hρ
        (as.uniform decl.varying) (by
          intro e x hx'
          rw [InstanceArgs.uniform_toSubst] at hx' ⊢
          exact hx _ hx')
      rw [← hpos] at has'
      rw [Outline.allPlain_split, Bool.and_eq_true] at hvar
      have hlen : ms.length = (Outline.positions names p as.outline).length := has'.length_eq
      let hqp := hI.toAsMany.lifting v hlen
      obtain ⟨π, hπ⟩ := hsig h hD hL hqp.inst
      rw [Term.subst, Term.blockNest, Term.nest, hm]
      refine ⟨_, _, .inst h hD (fun E => Nest.ofArgs_ne_direct _ E) hI rfl
        (InstanceArgs.uniform_subst ..) has'.ofArgs_drop
        (by rw [InstanceArgs.varying_subst]; exact hρ.args_unlifted hvar.2)
        (Nest.ofArgs_take_plain ?_) (fun h => ?_) (.inl hq) hL (.inst rfl h hD hL hqp hπ), ?_⟩
      · refine Nest.all_isPlain_iff.1 ?_
        exact (Args.all_isPlain_nest Nest.marks_eq_none_iff .plain _).trans hvar.1
      · rw [Outline.positions_eq_nil.1 h] at hS
        exact nomatch hS
      · refine Level.joins_le _ (hl.1 hS decl h hD hI) fun l hl => ?_
        obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hl
        exact hms m hm
  | _, .sort _, h, _, _, _, _, _, _, _ | _, .const .., h, _, _, _, _, _, _, _
  | _, .ctor .., h, _, _, _, _, _, _, _ | _, .recursor .., h, _, _, _, _, _, _, _
  | _, .obs .., h, _, _, _, _, _, _, _ | _, .corec .., h, _, _, _, _, _, _, _
  | _, .equality .., h, _, _, _, _, _, _, _ | _, .refl .., h, _, _, _, _, _, _, _
  | _, .transp .., h, _, _, _, _, _, _, _ | _, .propExt .., h, _, _, _, _, _, _, _
  | _, .proj .., h, _, _, _, _, _, _, _ | _, .coind .., h, _, _, _, _, _, _, _ => by
    simp only [Term.outline] at h
    exact nomatch h
termination_by structural _ A => A

/-- Each argument with a position of an instance has a lifting under the variables that its
abstraction binds. -/
theorem InstanceArgs.exists_lifts_args {sig : Signature} {v : Lifting.Variables}
    {names : List Name} {F : Name} {Δ₀ : Scope} {p : Nat → Bool} {L : Level k} (hF : F ∈ names)
    (hsig : sig.HasFactors) :
    {Ξ Δ : Scope} → (as : InstanceArgs k Ξ Δ) →
      (∀ o ∈ as.outline, o.isPlain names p = false → Outline.Liftable sig names F Δ₀ p o) →
      as.LevelsBelow sig names p L →
      ∀ {Γ' Γ : Scope} {θ : Subst k Γ Ξ} {ρ : Lifting k Γ' Γ}, Lifting.Reads F Δ₀ p L θ ρ →
        ∀ {e : Scope.Entry} (x : Var Δ e), (as.toSubst x).outline.isPlain names p = false →
          ∃ B' m, Term.Lifts sig v (ρ.liftN e.params.length).weaken
            ((as.toSubst x).blockNest names) (.var₀ .zero)
            ((as.toSubst x).subst (Subst.liftN e.params.length θ)) B' m ∧ m.level ≤ L
  | _, _, .snoc _ B, has, hl, _, _, _, _, hρ, _, .zero, hx =>
    Term.exists_lifts hF hsig B (has _ (.head _) hx) hl.1 (hρ.liftN _).weaken _
  | _, _, .snoc as _, has, hl, _, _, _, _, hρ, _, .succ x, hx =>
    InstanceArgs.exists_lifts_args hF hsig as (fun o ho => has o (.tail _ ho)) hl.2 hρ x hx
termination_by structural _ _ as => as

end

/-! ## Liftings of the Destructors -/

/-- The names among `ns` of the destructors whose results, of the outlines `os`, have a position:
those of the lifting. -/
def Outline.lifted (names : List Name) (p : Nat → Bool) : List Name → List Outline → List Name
  | d :: ns, o :: os =>
    if o.isPlain names p then Outline.lifted names p ns os else d :: Outline.lifted names p ns os
  | _, _ => []

/-- The destructors of a codata type have a lifting when each result with a position has one. -/
theorem Destructors.exists_lifts {sig : Signature} {v : Lifting.Variables} {names : List Name}
    {F : Name} {Δ₀ : Scope} {p : Nat → Bool} {κ : Universe k} (hF : F ∈ names)
    (hsig : sig.HasFactors) (hκ : κ.quality = v.quality) {Γ₀ : Scope}
    {o : Name → (ps : List Parameter) → Term k (Γ₀.extend ps.length)}
    (ho : ∀ d ps', ∃ (Ξ : Scope) (D : Name) (qs : List Quality) (ls : List (Level k))
      (ps : List Grade) (as : InstanceArgs k (Γ₀.extend ps'.length) Ξ)
      (t : Term k (Γ₀.extend ps'.length)) (d' : Name) (bs : Terms k (Γ₀.extend ps'.length)),
      o d ps' = .obs D qs ls ps as t d' bs) :
    {Ξ : Scope} → {ns : List Name} → (ds : Destructors k Ξ ns) →
      (∀ o ∈ ds.outline, o.isPlain names p = false → Outline.Liftable sig names F Δ₀ p o) →
      ds.LevelsBelow sig names p κ.level →
      ∀ {Γ' : Scope} {ρ : Lifting k Γ' Γ₀} {θ : Subst k Γ₀ Ξ},
        Lifting.Reads F Δ₀ p κ.level θ ρ →
          ∃ ds' : Destructors k Γ' (Outline.lifted names p ns ds.outline),
            Destructors.Lifts sig v κ names o ρ θ ds ds'
  | _, _, .nil, _, _, _, _, _, _ => ⟨.nil, .nil⟩
  | _, _, .cons (d := d) (ps := ps) p₀ q ς Θ κs B κ_B ψ ds, h, hl, Γ', ρ, θ, hρ => by
    obtain ⟨Ξ', D', qs, ls, ps', as, t, d', bs, he⟩ := ho d ps
    have hθ : ∀ {Γ'' : Scope} {ρ : Lifting k Γ'' Γ₀}, Lifting.Reads F Δ₀ p κ.level θ ρ →
        Lifting.Reads F Δ₀ p κ.level (θ.snoc (e := .secondOrder ps ψ) (o d ps)) ρ := fun h => by
      rw [he]
      exact h.snocObs (e := .secondOrder ps ψ) D' qs ls ps' as t d' bs
    simp only [Destructors.outline, Outline.lifted]
    cases hB : B.outline.isPlain names p with
    | true =>
      obtain ⟨ds', hds⟩ := Destructors.exists_lifts hF hsig hκ ho ds
        (fun o ho => h o (.tail _ ho)) hl.2 (hθ hρ)
      obtain ⟨h₁, h₂⟩ := Outline.isPlain_left hB
      exact ⟨ds', .absent ((hρ.liftN _).unlifted h₂)
        (Nest.isPlain_iff.1 ((Term.isPlain_blockNest names B).trans h₁)) hds⟩
    | false =>
      obtain ⟨B', m, hB', hm⟩ := Term.exists_lifts (v := v) hF hsig B (h _ (.head _) hB) hl.1
        (hρ.liftN ps.length) ((o d ps).rename (Ren.liftN ps.length ρ.ren))
      obtain ⟨ds', hds⟩ := Destructors.exists_lifts hF hsig hκ ho ds
        (fun o ho => h o (.tail _ ho)) hl.2
        (hθ (hρ.weaken (e := .secondOrder (ps.map (Parameter.scale (v.recursion * m.factor)))
          (Lifting.resultOwnership m.ownership _))))
      exact ⟨_, .lifted hB' ⟨by rw [hκ]; exact fun h => h, hm⟩ hds⟩

/-! ## Factors of the Liftings Declared -/

/-- The destructors of a lifting have a factor. -/
theorem Destructors.Lifts.exists_factor {sig : Signature} {v : Lifting.Variables} {Γ₀ : Scope}
    {κ : Universe k} {names : List Name}
    {o : Name → (ps : List Parameter) → Term k (Γ₀.extend ps.length)}
    (ho : ∀ d ps', ∃ (Ξ : Scope) (D : Name) (qs : List Quality) (ls : List (Level k))
      (ps : List Grade) (as : InstanceArgs k (Γ₀.extend ps'.length) Ξ)
      (t : Term k (Γ₀.extend ps'.length)) (d' : Name) (bs : Terms k (Γ₀.extend ps'.length)),
      o d ps' = .obs D qs ls ps as t d' bs) :
    {Γ' : Scope} → {ρ : Lifting k Γ' Γ₀} → {Ξ : Scope} → {θ : Subst k Γ₀ Ξ} →
      {ns ns' : List Name} → {ds : Destructors k Ξ ns} → {ds' : Destructors k Γ' ns'} →
      Destructors.Lifts sig v κ names o ρ θ ds ds' → ρ.SelfBlocks →
        (∀ E b, ρ.block E = some b → E ∈ names) →
        (∃ (Λ : Nesting Unit Ξ) (Λ' : Nesting Unit Γ₀), Subst.Nests θ @Λ @Λ') →
          ∃ π, Destructors.Factor sig ρ ds' π
  | _, _, _, _, _, _, _, _, .nil, _, _, _ => ⟨_, .nil⟩
  | _, ρ, _, θ, _, _, _, _, .lifted (d := d) (ps := ps) (ψ := ψ) (B := B) hB _ hds, hs, hb,
      ⟨Λ, Λ', hθ⟩ => by
    obtain ⟨Ξ', D', qs, ls, ps', as, t, d', bs, he⟩ := ho d ps
    obtain ⟨π, hπ⟩ := hds.exists_factor ho hs.weaken (fun E b h => by
      obtain ⟨b', hb', -⟩ := Option.map_eq_some_iff.1 h
      exact hb E b' hb') ⟨Nesting.lift @Λ, @Λ', by
        rw [he]; exact hθ.snocObs (e := .secondOrder ps ψ) D' qs ls ps' as t d' bs⟩
    refine ⟨_, .cons (Term.Factor.cast_liftN _ (Term.Lifts.factor (hs.liftN _) ?_ hB)) hπ⟩
    intro F qs ls ps' Δ as hA hn
    obtain ⟨_, as₀, rfl⟩ := Term.subst_eq_inst (hθ.liftN _) B hA
    cases hF : (ρ.liftN ps.length).block F with
    | none => rfl
    | some b =>
      rw [Lifting.liftN_block] at hF
      obtain ⟨b', hb', -⟩ := Option.map_eq_some_iff.1 hF
      exact absurd (Term.blockNest_inst_mem (hb F b' hb') qs ls ps' as₀) (hn F)
  | _, ρ, _, θ, _, _, _, _, .absent (d := d) (ps := ps) (ψ := ψ) _ _ hds, hs, hb, ⟨Λ, Λ', hθ⟩ => by
    obtain ⟨Ξ', D', qs, ls, ps', as, t, d', bs, he⟩ := ho d ps
    exact hds.exists_factor ho hs hb ⟨Nesting.lift @Λ, @Λ', by
        rw [he]; exact hθ.snocObs (e := .secondOrder ps ψ) D' qs ls ps' as t d' bs⟩

theorem TypeDeclaration.liftedObservation_eq (decl : TypeDeclaration) (D : Name) (n : Nat)
    (I : Instance decl.sorts decl.grades) (d : Name) (ps' : List Parameter) :
    ∃ (Ξ : Scope) (D' : Name) (qs : List Quality) (ls : List (Level (decl.levels + n)))
      (ps : List Grade) (as : InstanceArgs (decl.levels + n) _ Ξ) (t : Term (decl.levels + n) _)
      (d' : Name) (bs : Terms (decl.levels + n) _),
      decl.liftedObservation D n I d ps' = .obs D' qs ls ps as t d' bs :=
  ⟨_, _, _, _, _, _, _, _, _, rfl⟩

theorem InstanceArgs.identity_rename_nests {α : Type} {Γ Δ : Scope} (β : Ren Γ Δ)
    {Λ : Nesting α Δ} {Λ' : Nesting α Γ} (h : ∀ {e : Scope.Entry} (x : Var Δ e), Λ' (β x) = Λ x) :
    Subst.Nests ((InstanceArgs.identity (k := k) Δ).rename β).toSubst @Λ @Λ' := fun x =>
  .inr ⟨β x, Args.bound _, InstanceArgs.identity_rename_toSubst β x, h x⟩

/-- The lifting of a type of a block has a factor at every instance. -/
theorem TypeDeclaration.Lifts.exists_factor {sig : Signature} {decl : TypeDeclaration} {D : Name}
    (hD : D ∈ decl.names) {S : List Nat} {ns : List Name} {body : decl.LiftingBody S ns}
    (h : decl.Lifts sig D S body) (I : Instance (decl.sorts + 1) (decl.liftingGrades S)) :
    ∃ π, Destructors.Factor sig (decl.liftingScope D S I) (body I) π := by
  obtain ⟨T, -, -, h⟩ := h
  refine (h I).exists_factor (decl.liftedObservation_eq D _ _)
    (decl.liftingScope_selfBlocks D S I) (fun E b hb => ?_)
    ⟨Nesting.plain, Nesting.plain,
      InstanceArgs.identity_rename_nests (Λ := Nesting.plain) (Λ' := Nesting.plain)
      (Ren.weakenTop decl.varying) fun _ => rfl⟩
  simp only [TypeDeclaration.liftingScope] at hb
  split at hb
  · next h => exact h ▸ hD
  · cases hb

/-! ## Liftings of the Parameters of a Type Declaration -/

theorem Lifting.liftN_motive_weakenN {Γ' Γ : Scope} :
    (n : Nat) → (ρ : Lifting k Γ' Γ) → {a : Scope.Entry} → (x : Var Γ a) →
      {w : Var Γ' a.motive} → {m : Lifting.Result k} → ρ.motive x = some (w, m) →
        ∃ w', (ρ.liftN n).motive (x.weakenN n) = some (w', m)
  | 0, _, _, _, w, _, h => ⟨w, h⟩
  | n + 1, ρ, _, x, w, m, h =>
    Lifting.liftN_motive_weakenN n (ρ.lift (e := .var)) (.succ x) (w := .succ w) (by
      show (ρ.motive x).map _ = _
      rw [h]; rfl)

theorem Var.exists_weakenN {Γ : Scope} {n : Nat} {e : Scope.Entry} (y : Var (Γ.extend n) e)
    (h : y.level < Γ.length) : ∃ x : Var Γ e, y = x.weakenN n := by
  obtain ⟨e', x, hx⟩ := Var.exists_level Γ _ h
  have := Var.eq_of_level y (x.weakenN n) (by rw [Var.level_weakenN, hx])
  obtain ⟨rfl, h⟩ := Sigma.mk.inj this
  exact ⟨x, eq_of_heq h⟩

/-- The lifting of the parameters of a type declaration at the positions `S` lifts those that are
uniform, in the sort of the lifting. -/
theorem TypeDeclaration.liftingScope_reads (decl : TypeDeclaration) (D : Name) (S : List Nat)
    (I : Instance (decl.sorts + 1) (decl.liftingGrades S)) :
    Lifting.Reads D decl.scope (decl.liftedAt S) (decl.liftingSort S I).level
      ((InstanceArgs.identity decl.scope).rename (Ren.weakenTop decl.varying)).toSubst
      (decl.liftingScope D S I) where
  nests := by
    refine ⟨Nesting.ofLevels (decl.liftedAt S), .ofLevels fun l hl => ?_,
      InstanceArgs.identity_rename_nests _ fun x => ?_⟩
    · rw [show decl.scope = _ from rfl, Scope.length_extend]
      exact Nat.lt_add_right _ (TypeDeclaration.liftedAt_iff.1 hl).2
    · show (if (((decl.liftingUniform S I).liftN (decl.varying + 1)).motive _).isSome then _
        else _) = _
      unfold Nesting.ofLevels
      cases h : decl.liftedAt S x.level with
      | true =>
        obtain ⟨hS, hl⟩ := TypeDeclaration.liftedAt_iff.1 h
        obtain ⟨z, hz⟩ := Var.exists_weakenN (n := decl.varying + 1)
          (Ren.weakenTop decl.varying x) (by rwa [Var.level_weakenTop])
        have hzl : z.level = x.level := by
          rw [← Var.level_weakenTop decl.varying x, hz, Var.level_weakenN]
        obtain ⟨w, hw, -⟩ := Lifting.base_motive_level (decl.liftingMotive S I)
          decl.uniformScope z (show z.level ∈ S by rwa [hzl])
        obtain ⟨w', hw'⟩ := Lifting.liftN_motive_weakenN (decl.varying + 1) _ z hw
        rw [hz, show ((decl.liftingUniform S I).liftN (decl.varying + 1)).motive _ = _ from hw']
        rfl
      | false =>
        rw [ite_eq_right, ite_eq_right Bool.false_ne_true]
        intro hsome
        obtain ⟨z, hz, hzs⟩ := Lifting.isSome_of_liftN _ _ _ hsome
        have hzl : z.level = x.level := by
          rw [← Var.level_weakenTop decl.varying x, hz, Var.level_weakenN]
        rw [TypeDeclaration.liftedAt_iff.2 ⟨hzl ▸ Lifting.base_motive_mem _ _ z hzs,
          hzl ▸ z.level_lt⟩] at h
        exact nomatch h
  motive := fun x hx => by
    obtain ⟨hS, hl⟩ := TypeDeclaration.liftedAt_iff.1 hx
    obtain ⟨z, hz⟩ := Var.exists_weakenN (n := decl.varying + 1)
      (Ren.weakenTop decl.varying x) (by rwa [Var.level_weakenTop])
    have hzl : z.level = x.level := by
      rw [← Var.level_weakenTop decl.varying x, hz, Var.level_weakenN]
    obtain ⟨w, hw, -⟩ := Lifting.base_motive_level (decl.liftingMotive S I)
      decl.uniformScope z (show z.level ∈ S by rwa [hzl])
    obtain ⟨w', hw'⟩ := Lifting.liftN_motive_weakenN (decl.varying + 1) _ z hw
    exact ⟨_, w', _, InstanceArgs.identity_rename_toSubst _ x, by rw [hz]; exact hw',
      Lifting.motiveLevel_le _ (show z.level ∈ S by rwa [hzl]) _⟩
  block := ⟨decl.liftingBlock D S I, decl.uniformScope,
    by simp [TypeDeclaration.liftingScope], rfl, fun _ => Nat.le_refl _⟩

/-! ## Choice of an Instance -/

/-- A relation that gives each instance of the variables of a declaration a value has a function
that gives them one, since the qualities and the grades are finitely many. -/
theorem Instance.finiteChoice (j g : Nat) : Math.FiniteChoice (Instance j g) := fun {β} P h => by
  have hq : Math.FiniteChoice Quality :=
    Math.FiniteChoice.of_mem [.type, .prop] fun q => by cases q <;> simp
  have hp : Math.FiniteChoice Grade :=
    Math.FiniteChoice.of_mem [.noneNone, .noneLinear, .noneUnrestricted, .linearLinear,
      .linearUnrestricted, .affineLinear, .unrestrictedUnrestricted] (by decide)
  obtain ⟨F, hF⟩ := hq.pi j (fun a (G : (Fin g → Grade) → β) => ∀ b, P ⟨a, b⟩ (G b))
    fun a => hp.pi g (fun b c => P ⟨a, b⟩ c) fun b => h _
  exact ⟨fun I => F I.sorts I.grades, fun I => hF _ _⟩

end Sic.Core
