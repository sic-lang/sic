module

public import Sic.Core.Lifting
import Sic.Core.Lifting.Instantiation
import Sic.Core.Substitution.Nesting

/-!
# Strengthening of the Liftings

This module proves that a lifting in a scope renamed lifts a term only to a term renamed, as a
destructor of the lifting of a codata type of annex 13 of RFC 36 lifted after a recursive destructor
is: the lifting of the destructors that follow a recursive destructor, which do not depend on its
observation, does not depend on it either, so that the destructors of the lifting are those that a
well-formed codata type has after a recursive destructor.

The proof is by recursion on the relation of the lifting: each rule builds its result from the term
lifted, the renaming and the motives of the lifting, all renamed.

ADE have no declared types, and no liftings.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {k : Nat} {sig : Signature} {v : Lifting.Variables}

/-! ## Motives of the Types of a Block Renamed

The renaming of the motive of a type of a block composes, keeps the motive at the identity, and
commutes with its lifting and its weakening. -/

theorem Lifting.BlockMotive.rename_rename {Γ₃ Γ₂ Γ' Γ : Scope} (α₁ : Ren Γ₃ Γ₂) (α₂ : Ren Γ₂ Γ')
    (b : Lifting.BlockMotive k Γ' Γ) :
    (b.rename α₂).rename α₁ = b.rename fun x => α₁ (α₂ x) :=
  Lifting.BlockMotive.mk_congr _ _ _ rfl rfl
    (Term.rename_rename_of (Ren.liftN_comp_of 1 (Ren.liftN_comp_of _ fun _ => rfl)) b.motive)

theorem Lifting.BlockMotive.rename_id {Γ' Γ : Scope} (b : Lifting.BlockMotive k Γ' Γ) :
    b.rename (fun x => x) = b :=
  Lifting.BlockMotive.mk_congr _ _ _ rfl rfl
    (Term.rename_id_of (Ren.liftN_id_of 1 (Ren.liftN_id_of _ fun _ => rfl)) b.motive)

theorem Lifting.BlockMotive.rename_lift {Γ'' Γ' Γ : Scope} {e : Scope.Entry} (α : Ren Γ'' Γ')
    (b : Lifting.BlockMotive k Γ' Γ) :
    (b.rename α).lift (e := e) = b.lift.rename (Ren.lift α) :=
  Lifting.BlockMotive.mk_congr _ _ _ rfl rfl
    ((Term.rename_rename_of (Ren.liftN_comp_of 1 (Ren.liftN_comp_of _ fun _ => rfl))
      b.motive).trans
      (Term.rename_rename_of (α₁ := Ren.liftN 1 (Ren.liftN _ (Ren.lift α)))
        (α₂ := Ren.liftN 1 (Ren.liftN _ Ren.weaken))
        (Ren.liftN_comp_of 1 (Ren.liftN_comp_of _ fun _ => rfl)) b.motive).symm)

theorem Lifting.BlockMotive.rename_weaken {Γ'' Γ' Γ : Scope} {e : Scope.Entry} (α : Ren Γ'' Γ')
    (b : Lifting.BlockMotive k Γ' Γ) :
    (b.rename α).weaken (e := e) = b.weaken.rename (Ren.lift α) :=
  (rename_rename Ren.weaken α b).trans (rename_rename (Ren.lift α) Ren.weaken b).symm

/-! ## Liftings in a Scope Renamed -/

/-- The lifting `ρ'` is the lifting `ρ` whose scope of the lifting is renamed by `α`. -/
structure Lifting.Renames {Γ'' Γ' Γ : Scope} (α : Ren Γ'' Γ') (ρ : Lifting k Γ' Γ)
    (ρ' : Lifting k Γ'' Γ) : Prop where
  /-- The renaming of the lifting is renamed. -/
  ren : ∀ {a} (x : Var Γ a), α (ρ.ren x) = ρ'.ren x
  /-- The motives of the variables lifted are renamed. -/
  motive : ∀ {a} (x : Var Γ a), ρ'.motive x = (ρ.motive x).map (Prod.map α id)
  /-- The motives of the types of the block are renamed. -/
  block : ∀ D, ρ'.block D = (ρ.block D).map (Lifting.BlockMotive.rename α)

theorem Lifting.renames_weaken {Γ' Γ : Scope} {e : Scope.Entry} (ρ : Lifting k Γ' Γ) :
    Lifting.Renames (Ren.weaken (e := e)) ρ ρ.weaken :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

namespace Lifting.Renames

variable {Γ'' Γ' Γ : Scope} {α : Ren Γ'' Γ'} {ρ : Lifting k Γ' Γ} {ρ' : Lifting k Γ'' Γ}

theorem lift {e : Scope.Entry} (h : Lifting.Renames α ρ ρ') :
    Lifting.Renames (Ren.lift α) (ρ.lift (e := e)) ρ'.lift where
  ren := fun x =>
    match x with
    | .zero => rfl
    | .succ x => congrArg Var.succ (h.ren x)
  motive := fun x =>
    match x with
    | .zero => rfl
    | .succ x => by
      show (ρ'.motive x).map _ = ((ρ.motive x).map _).map _
      rw [h.motive x, Option.map_map, Option.map_map]
      rfl
  block := fun D => by
    show (ρ'.block D).map _ = ((ρ.block D).map _).map _
    rw [h.block D, Option.map_map, Option.map_map]
    exact congrArg (fun f => Option.map f (ρ.block D))
      (funext fun b => Lifting.BlockMotive.rename_lift α b)

theorem liftN : (n : Nat) → {Γ'' Γ' Γ : Scope} → {α : Ren Γ'' Γ'} → {ρ : Lifting k Γ' Γ} →
    {ρ' : Lifting k Γ'' Γ} → Lifting.Renames α ρ ρ' →
      Lifting.Renames (Ren.liftN n α) (ρ.liftN n) (ρ'.liftN n)
  | 0, _, _, _, _, _, _, h => h
  | n + 1, _, _, _, _, _, _, h => liftN n h.lift

theorem weaken {e : Scope.Entry} (h : Lifting.Renames α ρ ρ') :
    Lifting.Renames (Ren.lift α) (ρ.weaken (e := e)) ρ'.weaken where
  ren := fun x => congrArg Var.succ (h.ren x)
  motive := fun x => by
    show (ρ'.motive x).map _ = ((ρ.motive x).map _).map _
    rw [h.motive x, Option.map_map, Option.map_map]
    rfl
  block := fun D => by
    show (ρ'.block D).map _ = ((ρ.block D).map _).map _
    rw [h.block D, Option.map_map, Option.map_map]
    exact congrArg (fun f => Option.map f (ρ.block D))
      (funext fun b => Lifting.BlockMotive.rename_weaken α b)

theorem isSome_motive (h : Lifting.Renames α ρ ρ') {a : Scope.Entry} (x : Var Γ a) :
    (ρ'.motive x).isSome = (ρ.motive x).isSome := by
  rw [h.motive x, Option.isSome_map]

theorem avoidsLifted (h : Lifting.Renames α ρ ρ') {t : Term k Γ} (ht : t.AvoidsLifted ρ') :
    t.AvoidsLifted ρ :=
  fun x hx => ht x (by rw [h.isSome_motive x]; exact hx)

theorem argsAvoidsLifted (h : Lifting.Renames α ρ ρ') {ps : List Parameter} {ts : Args k Γ ps}
    (ht : ts.AvoidsLifted ρ') : ts.AvoidsLifted ρ :=
  fun x hx => ht x (by rw [h.isSome_motive x]; exact hx)

end Lifting.Renames

/-! ## Terms Lifted in a Scope Renamed -/

theorem Args.rename_snoc {Γ Δ : Scope} {p : Parameter} (α : Ren Γ Δ) :
    {ps : List Parameter} → (ts : Args k Δ ps) → (t : Term k Δ) →
      (ts.snoc (p := p) t).rename α = (ts.rename α).snoc (t.rename α)
  | [], .nil, _ => rfl
  | _ :: _, .cons u us, t => congrArg (Args.cons (u.rename α)) (Args.rename_snoc α us t)

theorem Term.motiveAt_rename {Γ Δ : Scope} (α : Ren Γ Δ) {ps : List Parameter}
    (C : Term k ((Δ.extend ps.length).extend 1)) (bs : Args k Δ ps) (t : Term k Δ) :
    (C.motiveAt bs t).rename α =
      (C.rename (Ren.liftN 1 (Ren.liftN ps.length α))).motiveAt (bs.rename α) (t.rename α) := by
  rw [Term.rename_eq_subst, Term.motiveAt_subst, ← Args.rename_eq_subst, ← Term.rename_eq_subst]
  exact congrArg (fun C' => Term.motiveAt C' _ _)
    (Term.rename_eq_subst_of (Subst.lift_eta_of (Subst.liftN_eta_of _ fun _ => rfl)) C).symm

theorem Term.rename_cast_extend {Γ Δ : Scope} (α : Ren Γ Δ) {n m : Nat} (h : n = m)
    (B : Term k (Δ.extend n)) :
    (h ▸ B : Term k (Δ.extend m)).rename (Ren.liftN m α) = h ▸ B.rename (Ren.liftN n α) := by
  subst h
  rfl

theorem Telescope.scale_rename (r : Grade) :
    {Γ Δ : Scope} → {ps : List Parameter} → (α : Ren Γ Δ) → (Θ : Telescope k Δ ps) →
      (Θ.scale r).rename α = (Θ.rename α).scale r
  | _, _, _, _, .nil => rfl
  | _, _, _, α, .cons _ p A Θ =>
    congrArg (Telescope.cons .unrestrictedUnrestricted (p.scale r) (A.rename α))
      (Telescope.scale_rename r (Ren.lift α) Θ)

mutual

/-- A lifting in a scope renamed lifts a term at a term renamed to a type renamed. -/
theorem Term.Lifts.of_rename :
    {Γ'' Γ' Γ : Scope} → {α : Ren Γ'' Γ'} → {ρ : Lifting k Γ' Γ} → {ρ' : Lifting k Γ'' Γ} →
      Lifting.Renames α ρ ρ' → {n : Nest Name} → {e : Term k Γ'} → {e' : Term k Γ''} →
      {A : Term k Γ} → {A'' : Term k Γ''} → {m : Lifting.Result k} →
      e' = e.rename α → Term.Lifts sig v ρ' n e' A A'' m →
        ∃ A' : Term k Γ', A'' = A'.rename α ∧ Term.Lifts sig v ρ n e A A' m
  | _, _, _, α, ρ, _, hα, _, e, _, _, _, _, he, .var (ts := ts) hx hts => by
    rw [hα.motive] at hx
    obtain ⟨⟨y, m⟩, hx₀, hy⟩ := Option.map_eq_some_iff.1 hx
    cases hy
    refine ⟨.var y ((ts.rename ρ.ren).snoc e), ?_, .var hx₀ (hα.argsAvoidsLifted hts)⟩
    rw [he, Term.rename, Args.rename_snoc, Args.rename_rename_of hα.ren]
  | _, _, _, α, ρ, _, hα, _, e, _, _, _, _, he, .block (as := as) hD => by
    rw [hα.block] at hD
    obtain ⟨b, hD₀, hb⟩ := Option.map_eq_some_iff.1 hD
    cases hb
    refine ⟨b.motive.motiveAt ((as.varying b.varying).rename ρ.ren) e, ?_, .block hD₀⟩
    rw [he, Term.motiveAt_rename, Args.rename_rename_of hα.ren]
    rfl
  | _, _, _, α, ρ, _, hα, _, e, _, _, _, _, he,
      .inst (as := as) h hD hn hI hνs hasu has hv hvn hS hq hL hπ => by
    obtain ⟨as₀, rfl, has₀⟩ := InstanceArgs.Lifts.of_rename hα has
    refine ⟨_, ?_, .inst h hD hn hI hνs hasu has₀ (hα.argsAvoidsLifted hv) hvn hS hq hL
      (hπ.inst_congr ρ.withoutBlocks _ _ fun _ => rfl)⟩
    rw [he, Term.rename, InstanceArgs.withVarying_rename, Args.snocVarying_rename,
      Args.rename_rename_of hα.ren]

/-- A lifting in a scope renamed lifts the arguments of an instance to arguments renamed. -/
theorem InstanceArgs.Lifts.of_rename :
    {Γ'' Γ' Γ : Scope} → {α : Ren Γ'' Γ'} → {ρ : Lifting k Γ' Γ} → {ρ' : Lifting k Γ'' Γ} →
      Lifting.Renames α ρ ρ' → {ns : List (Nest Name)} → {Δ : Scope} →
      {as : InstanceArgs k Γ Δ} → {S : List Nat} → {ms : List (Lifting.Result k)} →
      {Δ' : Scope} → {as'' : InstanceArgs k Γ'' Δ'} →
      InstanceArgs.Lifts sig v ρ' ns as S ms as'' →
        ∃ as' : InstanceArgs k Γ' Δ', as'' = as'.rename α ∧
          InstanceArgs.Lifts sig v ρ ns as S ms as'
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, .nil => ⟨.nil, rfl, .nil⟩
  | _, _, _, α, ρ, _, hα, _, _, _, _, _, _, _,
      .lifted (a := a) (B := B) has hB => by
    obtain ⟨as₀, rfl, has₀⟩ := InstanceArgs.Lifts.of_rename hα has
    obtain ⟨B₀, rfl, hB₀⟩ := Term.Lifts.of_rename (hα.liftN a.params.length).weaken
      (e := .var₀ .zero) rfl hB
    refine ⟨_, ?_, .lifted has₀ hB₀⟩
    rw [InstanceArgs.rename, InstanceArgs.rename, Term.rename_extend_snoc,
      Term.rename_rename_of (Ren.liftN_comp_of _ hα.ren)]
  | _, _, _, α, ρ, _, hα, _, _, _, _, _, _, _, .absent (a := a) (B := B) has hB hn => by
    obtain ⟨as₀, rfl, has₀⟩ := InstanceArgs.Lifts.of_rename hα has
    refine ⟨_, ?_, .absent has₀ ((hα.liftN a.params.length).avoidsLifted hB) hn⟩
    rw [InstanceArgs.rename, Term.rename_rename_of (Ren.liftN_comp_of _ hα.ren)]

end

/-! ## Destructors Lifted in a Scope Renamed -/

/-- A lifting in a scope renamed lifts destructors to destructors renamed. -/
theorem Destructors.Lifts.of_rename {Γ₀ : Scope} {κ : Universe k} {names : List Name}
    {o : Name → (ps : List Parameter) → Term k (Γ₀.extend ps.length)} :
    {Γ'' Γ' : Scope} → {α : Ren Γ'' Γ'} → {ρ : Lifting k Γ' Γ₀} → {ρ' : Lifting k Γ'' Γ₀} →
      Lifting.Renames α ρ ρ' → {Ξ : Scope} → {θ : Subst k Γ₀ Ξ} → {ns : List Name} →
      {ds : Destructors k Ξ ns} → {ns' : List Name} → {ds'' : Destructors k Γ'' ns'} →
      Destructors.Lifts sig v κ names o ρ' @θ ds ds'' →
        ∃ ds' : Destructors k Γ' ns', ds'' = ds'.rename α ∧
          Destructors.Lifts sig v κ names o ρ @θ ds ds'
  | _, _, _, _, _, _, _, _, _, _, _, _, .nil => ⟨.nil, rfl, .nil⟩
  | _, _, α, ρ, _, hα, _, θ, _, _, _, _,
      .lifted (d := d) (ps := ps) (Θ := Θ) (m := m) hB hκ hds => by
    obtain ⟨B₀, rfl, hB₀⟩ := Term.Lifts.of_rename (hα.liftN ps.length)
      (Term.rename_rename_of (Ren.liftN_comp_of _ hα.ren) (o d ps)).symm hB
    obtain ⟨ds₀, rfl, hds₀⟩ := Destructors.Lifts.of_rename hα.weaken hds
    refine ⟨_, ?_, .lifted hB₀ hκ hds₀⟩
    rw [Destructors.rename, Telescope.scale_rename, Telescope.rename_rename_of hα.ren,
      Term.rename_cast_extend]
  | _, _, _, _, _, hα, _, _, _, _, _, _, .absent (ps := ps) hB hn hds => by
    obtain ⟨ds₀, rfl, hds₀⟩ := Destructors.Lifts.of_rename hα hds
    exact ⟨ds₀, rfl, .absent ((hα.liftN ps.length).avoidsLifted hB) hn hds₀⟩

/-! ## Destructors Renamed

The lifting of destructors renamed reads them at the substitution composed with the renaming. -/

/-- The lifting of destructors renamed by `β` at the substitution `θ` is their lifting at `θ`
after `β`. -/
theorem Destructors.Lifts.of_rename_source {Γ₀ Γ' : Scope} {κ : Universe k} {names : List Name}
    {o : Name → (ps : List Parameter) → Term k (Γ₀.extend ps.length)}
    {ρ : Lifting k Γ' Γ₀} :
    {Ξ Ψ : Scope} → {β : Ren Ξ Ψ} → {θ : Subst k Γ₀ Ξ} → {θ' : Subst k Γ₀ Ψ} →
      (∀ {a} (x : Var Ψ a), θ (β x) = θ' x) → {ns : List Name} → (ds : Destructors k Ψ ns) →
      {ns' : List Name} → {ds' : Destructors k Γ' ns'} →
      Destructors.Lifts sig v κ names o ρ @θ (ds.rename β) ds' →
        Destructors.Lifts sig v κ names o ρ @θ' ds ds'
  | _, _, _, _, _, _, _, .nil, _, _, h => by
    cases h
    exact .nil
  | _, _, β, θ, θ', hθ, _, .cons (d := d) (ps := ps) p q ς Θ _ B κ_B ψ ds, _, _, h => by
    have hB : (B.rename (Ren.liftN ps.length β)).subst (Subst.liftN ps.length θ) =
        B.subst (Subst.liftN ps.length θ') :=
      Term.subst_rename_of (Subst.liftN_rename_of _ hθ) B
    have hθ' : ∀ {a} (x : Var (.secondOrder ps ψ :: _) a),
        Subst.snoc (e := .secondOrder ps ψ) θ (o d ps) (Ren.lift β x) =
          Subst.snoc (e := .secondOrder ps ψ) θ' (o d ps) x := fun x =>
      match x with
      | .zero => rfl
      | .succ x => hθ x
    cases h with
    | lifted hB' hκ hds =>
      rw [hB, Term.blockNest_rename] at hB'
      rw [Telescope.subst_rename_of hθ Θ]
      exact Destructors.Lifts.lifted hB' hκ (Destructors.Lifts.of_rename_source hθ' ds hds)
    | absent hB' hn hds =>
      rw [hB] at hB'
      rw [Term.blockNest_rename] at hn
      exact .absent hB' hn (Destructors.Lifts.of_rename_source hθ' ds hds)

end Sic.Core
