module

public import Sic.Core.Soundness.Casts.Positions
public import Sic.Core.Soundness.Casts.Terms
import Sic.Core.Meaning.StructuralEquality.Terms
import Sic.Core.Meaning.StructuralEquality.Unfolding
import Sic.Core.Soundness.Closed
import Sic.Core.Soundness.Corecursors
import Sic.Core.Soundness.Substitution
import Sic.Core.Substitution.Closed

/-!
# Observations of the Casts

This module follows the destructors of two structurally equal instances of a codata type, at the
observations of a term of the one and of its cast to the other.
Each destructor whose result is not a proposition gives the observation of the cast at some
arguments as the cast of the observation of the term at these arguments cast back, `(transp_d⟶)`,
and the destructors after it are compared at the two abstractions that these observations are.
At a destructor without position the two abstractions are equal in the graph; at one with a
position the destructors after it do not depend on it, so that they are compared at the observation
of the term alone.
The two instances play different parts: the equality of the terms is read in the graph at one of
them, which is the first type of the cast or its second one, so that `CastDestructors` states what
the comparison needs from either side, and `CastDestructors.of_first` and
`CastDestructors.of_second` give it for the two directions of the cast.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading
open Sic.Math (IsPer)

variable {sig : Signature} {ι : Interpretation} {n : Nat}

/-! ## Abstractions -/

/-- The closed abstractions `f` and `g` over the terms of the telescope `Θ` are equal in the graph
of the level `n`, their results at the terms `t̄` having the type `B t̄`. -/
def GraphEqAbs (sig : Signature) (ι : Interpretation) (n : Nat) {ps : List Parameter}
    (Θ : Telescope 0 [] ps) (B : Args 0 [] ps → Term 0 [])
    (f g : Term 0 (Scope.extend [] ps.length)) : Prop :=
  ∀ ts us : Args 0 [] ps, GraphEqTel sig ι n Θ ts.terms us.terms →
    GraphEq sig ι n (B ts) (f.subst ts.toSubst) (g.subst us.toSubst)

section Abstractions

variable (hd : sig.Distinct) (hP : ∀ m, m < n → (levelRel sig ι m).IsPer) {ps : List Parameter}
  {Θ₁ Θ₂ : Telescope 0 [] ps} {B₁ B₂ : Args 0 [] ps → Term 0 []}
  {κs : List (Universe 0)} {κ : Universe 0}
include hd hP

/-- Two abstractions equal to a third one are equal, when the types of their results are
structurally equal to others at equal arguments. -/
theorem GraphEqAbs.trans_symm
    (hΘ : StructTelAt sig ι n κs Θ₁ Θ₂)
    (hB : ∀ ts us : Args 0 [] ps, GraphEqTel sig ι n Θ₁ ts.terms us.terms →
      StructTypeAt sig ι n κ (B₁ ts) (B₂ us))
    {f g h : Term 0 (Scope.extend [] ps.length)} (hf : GraphEqAbs sig ι n Θ₁ B₁ f h)
    (hg : GraphEqAbs sig ι n Θ₁ B₁ g h) : GraphEqAbs sig ι n Θ₁ B₁ f g := fun ts us hts => by
  have hr := (TelRel.isPer hd hP (fun _ => .plain) (hΘ.telRel hd hP)).right hts
  have hg := (GraphEq.isPer hd hP _).symm (hg us us hr)
  exact (GraphEq.isPer hd hP _).trans (hf ts us hts)
    (((hB ts us hts).structType.graphEq_iff hd hP _ _).2
      (((hB us us hr).structType.graphEq_iff hd hP _ _).1 hg))

/-- The abstractions over two structurally equal telescopes are equal together, when the types of
their results are structurally equal at equal arguments. -/
theorem GraphEqAbs.struct (hΘ : StructTelAt sig ι n κs Θ₁ Θ₂)
    (hB : ∀ ts us : Args 0 [] ps, GraphEqTel sig ι n Θ₁ ts.terms us.terms →
      StructTypeAt sig ι n κ (B₁ ts) (B₂ us))
    {f g : Term 0 (Scope.extend [] ps.length)} :
    GraphEqAbs sig ι n Θ₁ B₁ f g ↔ GraphEqAbs sig ι n Θ₂ B₂ f g := by
  have hl : ∀ ts us : Args 0 [] ps, GraphEqTel sig ι n Θ₁ ts.terms us.terms →
      StructTypeAt sig ι n κ (B₁ ts) (B₂ ts) := fun ts us hts =>
    hB ts ts ((TelRel.isPer hd hP (fun _ => .plain) (hΘ.telRel hd hP)).left hts)
  have hTT := hΘ.graphEqTel_iff hd hP
  exact ⟨fun h ts us hts =>
      have hts := (hTT _ _).2 hts
      ((hl ts us hts).structType.graphEq_iff hd hP _ _).1 (h ts us hts),
    fun h ts us hts =>
      ((hl ts us hts).structType.graphEq_iff hd hP _ _).2 (h ts us ((hTT _ _).1 hts))⟩

/-- The equality of the abstractions reads the computation of their results alone, unless these
results are proofs. -/
theorem GraphEqAbs.congr
    (hB : ∀ ts us : Args 0 [] ps, GraphEqTel sig ι n Θ₁ ts.terms us.terms →
      StructTypeAt sig ι n κ (B₁ ts) (B₂ us))
    {f f' g : Term 0 (Scope.extend [] ps.length)}
    (hf : κ.quality = .type → ∀ ts : Args 0 [] ps,
      ComputeAlike sig ι (f.subst ts.toSubst) (f'.subst ts.toSubst))
    (h : GraphEqAbs sig ι n Θ₁ B₁ f g) : GraphEqAbs sig ι n Θ₁ B₁ f' g := fun ts us hts =>
  ((hB ts us hts).graphEq_congr hd hP fun hκ => hf hκ ts).1 (h ts us hts)

end Abstractions

/-! ## Destructors That Do Not Read an Abstraction -/

theorem Destructors.eq_cons_of_rename {k : Nat} {Γ Δ : Scope} {α : Ren Γ Δ} {d : Name}
    {ns : List Name} {ps : List Parameter} {p q ς : Grade} {Θ : Telescope k Γ ps}
    {κs : List (Universe k)} {B : Term k (Γ.extend ps.length)} {κ : Universe k}
    {ψ : ResultOwnership Grade ps.length} {ds : Destructors k (.secondOrder ps ψ :: Γ) ns}
    {ds' : Destructors k Δ (d :: ns)} (h : .cons (d := d) p q ς Θ κs B κ ψ ds = ds'.rename α) :
    ∃ Θ' B' ds'', Θ = Telescope.rename α Θ' ∧ B = Term.rename (Ren.liftN _ α) B' ∧
      ds = Destructors.rename (Ren.lift α) ds'' := by
  cases ds' with
  | cons _ _ _ Θ' _ B' _ _ ds'' =>
    cases h
    exact ⟨Θ', B', ds'', rfl, rfl, rfl⟩

/-- The unfolding of the destructors reads the closed substitution of the second ones at the
variables that these hold. -/
theorem DesStruct.congr_right {below : LevelRel.Below n} {S : TermRel} {Γ : Scope}
    {ns : List Name} {ds₁ ds₂ : Destructors 0 Γ ns} {θ₁ θ₂ θ₂' : Subst 0 [] Γ}
    (h : DesStruct sig ι n below S ds₁ ds₂ @θ₁ @θ₂) {Δ : Scope} {α : Ren Γ Δ}
    {ds : Destructors 0 Δ ns} (e : ds₂ = ds.rename α)
    (hθ : ∀ {a : Scope.Entry} (x : Var Δ a), θ₂ (α x) = θ₂' (α x)) :
    DesStruct sig ι n below S ds₁ ds₂ @θ₁ @θ₂' := by
  induction h generalizing Δ with
  | nil => exact .nil
  | @cons _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ θ₂ _ hΘ hG hB F hF hds ih =>
    obtain ⟨Θ, B, ds', rfl, rfl, e'⟩ := Destructors.eq_cons_of_rename e
    have hΘ' : (Θ.rename α).subst θ₂' = (Θ.rename α).subst θ₂ :=
      (Telescope.subst_rename_of (θ' := fun x => θ₂ (α x)) (fun x => (hθ x).symm) Θ).trans
        (Telescope.subst_rename_of (fun _ => rfl) Θ).symm
    refine .cons (hΘ' ▸ hΘ) hG (fun ts us h => ?_) F hF fun f₁ f₂ h => ih f₁ f₂ h e' fun x => ?_
    · rw [Term.subst_rename_of (Subst.append_liftN_rename α (θ' := fun x => θ₂ (α x))
        (fun x => (hθ x).symm) us.toSubst) B, ← Term.subst_rename_of
        (Subst.append_liftN_rename α (θ' := fun x => θ₂ (α x)) (fun _ => rfl) us.toSubst) B]
      exact hB ts us h
    · cases x with
      | zero => rfl
      | succ x => exact hθ x

/-! ## Observations of a Term and of its Cast -/

/-- The observations `o` of a term and `o'` of its cast, one way or the other between two
structurally equal instances whose destructors are `d̄` at the closed substitution `θ` and `d̄'` at
`θ'`, given observations `o₂` equal to `o` in the equality of the first instance.
The abstractions `f` and `f'`, at which the destructors after a destructor are compared, are those
that the terms of the types of the cast hold. -/
inductive CastDestructors (sig : Signature) (ι : Interpretation) (n : Nat)
    (o o' o₂ : Observations) : (Nat → Nest (Term 0 [] → Prop)) → {Γ : Scope} → {ns : List Name} →
      Destructors 0 Γ ns → Destructors 0 Γ ns → Subst 0 [] Γ → Subst 0 [] Γ → Prop where
  /-- No destructor. -/
  | nil {σs : Nat → Nest (Term 0 [] → Prop)} {Γ : Scope} {θ θ' : Subst 0 [] Γ} :
      CastDestructors sig ι n o o' o₂ σs .nil .nil @θ @θ'
  /-- A destructor, whose observation of the cast, when its result is not a proposition, is the cast
  of the observation of the term at the arguments cast back, then the others at the two
  abstractions `f` and `f'`. -/
  | cons {σs : Nat → Nest (Term 0 [] → Prop)} {Γ : Scope} {d : Name} {ns : List Name}
      {ps : List Parameter} {p q ς p' q' ς' : Grade} {Θ Θ' : Telescope 0 Γ ps}
      {κs₁ κs₂ κs : List (Universe 0)} {B B' : Term 0 (Γ.extend ps.length)} {κ₁ κ₂ κ : Universe 0}
      {ψ : ResultOwnership Grade ps.length} {ds ds' : Destructors 0 (.secondOrder ps ψ :: Γ) ns}
      {θ θ' : Subst 0 [] Γ} (hΘ : StructTelAt sig ι n κs (Θ.subst θ) (Θ'.subst θ'))
      (hB : ∀ ts us : Args 0 [] ps, GraphEqTel sig ι n (Θ.subst θ) ts.terms us.terms →
        StructTypeAt sig ι n κ (B.subst (Subst.append θ ts.toSubst))
          (B'.subst (Subst.append θ' us.toSubst)))
      (hg : ∀ τ : Subst 0 [] (Scope.extend [] ps.length),
        Held sig (σs 0) (B.subst (Subst.append θ τ)))
      (hg' : ∀ τ : Subst 0 [] (Scope.extend [] ps.length),
        Held sig (σs 0) (B'.subst (Subst.append θ' τ)))
      (hw : κ.quality = .type → ∀ ts : Args 0 [] ps, ∃ pf : Terms 0 [] → Term 0 [],
        CastTo sig ι κ
          (B.subst (Subst.append θ (ts.cast pf (Θ'.subst θ') (Θ.subst θ) κs).toSubst))
          (B'.subst (Subst.append θ' ts.toSubst))
          ((o d ps).subst (ts.cast pf (Θ'.subst θ') (Θ.subst θ) κs).toSubst)
          ((o' d ps).subst ts.toSubst) ∨
        CastTo sig ι κ
          (B'.subst (Subst.append θ' (ts.cast pf (Θ.subst θ) (Θ'.subst θ') κs).toSubst))
          (B.subst (Subst.append θ ts.toSubst))
          ((o d ps).subst (ts.cast pf (Θ.subst θ) (Θ'.subst θ') κs).toSubst)
          ((o' d ps).subst ts.toSubst))
      (f f' : Term 0 (Scope.extend [] ps.length))
      (hf : σs 0 = .plain → GraphEqAbs sig ι n (Θ.subst θ)
          (fun ts => B.subst (Subst.append θ ts.toSubst)) (o d ps) (o₂ d ps) →
        GraphEqAbs sig ι n (Θ.subst θ) (fun ts => B.subst (Subst.append θ ts.toSubst)) (o' d ps)
          (o₂ d ps) →
        GraphEqAbs sig ι n (Θ.subst θ) (fun ts => B.subst (Subst.append θ ts.toSubst)) f (o₂ d ps))
      (hds : GraphEqAbs sig ι n (Θ.subst θ) (fun ts => B.subst (Subst.append θ ts.toSubst)) (o d ps)
          (o₂ d ps) →
        (σs 0 = .plain → GraphEqAbs sig ι n (Θ.subst θ)
          (fun ts => B.subst (Subst.append θ ts.toSubst)) (o' d ps) (o₂ d ps)) →
        CastDestructors sig ι n o o' o₂ (fun i => σs (i + 1)) ds ds'
          (Subst.snoc (e := .secondOrder ps ψ) θ f) (Subst.snoc (e := .secondOrder ps ψ) θ' f')) :
      CastDestructors sig ι n o o' o₂ σs (.cons (d := d) p q ς Θ κs₁ B κ₁ ψ ds)
        (.cons (d := d) p' q' ς' Θ' κs₂ B' κ₂ ψ ds') @θ @θ'

section Directions

variable (hd : sig.Distinct) (hP : ∀ m, m < n → (levelRel sig ι m).IsPer)
include hd hP

/-- The destructors after the first of two structurally equal ones, at the abstraction `f` that the
term of a cast gives the first side and at the one `f'` that its cast gives the second one. -/
theorem StructDes.cast_rest {σs : Nat → Nest (Term 0 [] → Prop)} {Γ : Scope} {d : Name}
    {ns : List Name} {ps : List Parameter} {p₁ q₁ ς₁ p₂ q₂ ς₂ : Grade} {Θ₁ Θ₂ : Telescope 0 Γ ps}
    {κs₁ κs₂ : List (Universe 0)} {B₁ B₂ : Term 0 (Γ.extend ps.length)} {κ₁ κ₂ : Universe 0}
    {ψ : ResultOwnership Grade ps.length} {ds₁ ds₂ : Destructors 0 (.secondOrder ps ψ :: Γ) ns}
    {θ₁ θ₂ : Subst 0 [] Γ}
    (h : StructDes sig ι n (.cons (d := d) p₁ q₁ ς₁ Θ₁ κs₁ B₁ κ₁ ψ ds₁)
      (.cons (d := d) p₂ q₂ ς₂ Θ₂ κs₂ B₂ κ₂ ψ ds₂) @θ₁ @θ₂)
    (hi : σs 0 ≠ .plain → ∃ ds : Destructors 0 Γ ns, ds₂ = ds.rename Ren.weaken) :
    StructTelAt sig ι n κs₁ (Θ₁.subst θ₁) (Θ₂.subst θ₂) ∧
      (∀ ts us : Args 0 [] ps, GraphEqTel sig ι n (Θ₁.subst θ₁) ts.terms us.terms →
        StructTypeAt sig ι n κ₁ (B₁.subst (Subst.append θ₁ ts.toSubst))
          (B₂.subst (Subst.append θ₂ us.toSubst))) ∧
      ∀ f f' g : Term 0 (Scope.extend [] ps.length),
        GraphEqAbs sig ι n (Θ₁.subst θ₁) (fun ts => B₁.subst (Subst.append θ₁ ts.toSubst)) f g →
        (σs 0 = .plain → GraphEqAbs sig ι n (Θ₁.subst θ₁)
          (fun ts => B₁.subst (Subst.append θ₁ ts.toSubst)) f' g) →
        StructDes sig ι n ds₁ ds₂ (Subst.snoc (e := .secondOrder ps ψ) θ₁ f)
          (Subst.snoc (e := .secondOrder ps ψ) θ₂ f') := by
  have hrest := (h.cons_inv hd hP).2.2
  cases h with
  | cons hΘ hG hB F hF hds =>
    have hB : ∀ ts us : Args 0 [] ps, GraphEqTel sig ι n (Θ₁.subst θ₁) ts.terms us.terms →
        StructTypeAt sig ι n κ₁ (B₁.subst (Subst.append θ₁ ts.toSubst))
          (B₂.subst (Subst.append θ₂ us.toSubst)) :=
      fun ts us h => hB ts us ((GraphEqTel.iff hd hP hG _ _).1 h)
    refine ⟨hΘ, hB, fun f f' g hf hf' => ?_⟩
    have hds : σs 0 ≠ .plain → StructDes sig ι n ds₁ ds₂
        (Subst.snoc (e := .secondOrder ps ψ) θ₁ f) (Subst.snoc (e := .secondOrder ps ψ) θ₂ f') :=
      fun hσ => by
        obtain ⟨ds, rfl⟩ := hi hσ
        exact (hrest f f (hf.trans_symm hd hP hΘ hB hf)).congr_right rfl fun _ => rfl
    cases hσ : σs 0 with
    | plain => exact hrest f f' (hf.trans_symm hd hP hΘ hB (hf' hσ))
    | direct | inst => exact hds (hσ ▸ nofun)

/-- What the observations `u` of a term, those `o` of the term that it computes to and those `o'` of
its cast from the destructors `d̄` at the levels `L₁` and the closed substitution `θ₁` to `d̄` at `L₂`
and `θ₂` satisfy: at each destructor whose result is not a proposition, `u` computes as `o`, and
`o'` at some arguments as the cast of `o` at these arguments cast back. -/
def CastsBack (sig : Signature) (ι : Interpretation) (u o o' : Observations) {k : Nat}
    (L₁ L₂ : Fin k → Level 0) {Γ : Scope} {ns : List Name} (ds : Destructors k Γ ns)
    (θ₁ θ₂ : Subst 0 [] Γ) : Prop :=
  ∀ {d : Name} {p q ς : Grade} {ps : List Parameter} {Ξ : Scope} {Θ : Telescope k Ξ ps}
    {B : Term k (Ξ.extend ps.length)} {ψ : ResultOwnership Grade ps.length}
    (hpos : ds.Pos d p q ς Ξ Θ B ψ), hpos.sort.quality = .type → ∀ ts : Args 0 [] ps,
    ComputeAlike sig ι ((o d ps).subst ts.toSubst) ((u d ps).subst ts.toSubst) ∧
    ∃ pf : Terms 0 [] → Term 0 [],
      let ts' := ts.cast pf ((Θ.substLevels L₂).subst (hpos.obsSubst o' θ₂))
        ((Θ.substLevels L₁).subst (hpos.obsSubst u θ₁))
        (hpos.argumentSorts.map (Universe.substLevels L₁))
      CastTo sig ι (hpos.sort.substLevels L₁)
        ((B.substLevels L₁).subst (Subst.append (hpos.obsSubst u θ₁) ts'.toSubst))
        ((B.substLevels L₂).subst (Subst.append (hpos.obsSubst o' θ₂) ts.toSubst))
        ((o d ps).subst ts'.toSubst) ((o' d ps).subst ts.toSubst)

/-- The observations of a term of the first side and of its cast to the second one. -/
theorem CastDestructors.of_first {u o o' o₂ : Observations} {k : Nat} (L₁ L₂ : Fin k → Level 0) :
    {σs : Nat → Nest (Term 0 [] → Prop)} → {Γ : Scope} → {ns : List Name} →
      (ds : Destructors k Γ ns) → {θ₁ θ₂ : Subst 0 [] Γ} →
      StructDes sig ι n (ds.substLevels L₁) (ds.substLevels L₂) @θ₁ @θ₂ →
      Destructors.Held sig σs (ds.substLevels L₁) @θ₁ →
      Destructors.Held sig σs (ds.substLevels L₂) @θ₂ → CastsBack sig ι u o o' L₁ L₂ ds @θ₁ @θ₂ →
      CastDestructors sig ι n o o' o₂ σs (ds.substLevels L₁) (ds.substLevels L₂) @θ₁ @θ₂
  | _, _, _, .nil, _, _, _, _, _, _ => .nil
  | σs, _, _, .cons (ps := ps) p q ς Θ κs B κ ψ ds, _, _, h, h₁, h₂, hw => by
    obtain ⟨hg, -, hgs⟩ := h₁.cons_inv
    obtain ⟨hg', hi, hgs'⟩ := h₂.cons_inv
    obtain ⟨hΘ, hB, hds⟩ := h.cast_rest hd hP hi
    have hu : ∀ {g}, GraphEqAbs sig ι n _ _ (o _ ps) g → GraphEqAbs sig ι n _ _ (u _ ps) g :=
      fun h => GraphEqAbs.congr hd hP hB (fun hκ ts => (hw .here hκ ts).1) h
    exact .cons hΘ hB hg hg' (fun hκ ts => have ⟨pf, h⟩ := (hw .here hκ ts).2; ⟨pf, .inl h⟩)
      (u _ ps) (o' _ ps) (fun _ h _ => hu h) fun h h' =>
      CastDestructors.of_first L₁ L₂ ds (hds _ _ _ (hu h) h') (hgs _) (hgs' _)
        fun hpos => hw (.there hpos)

/-- The observations of a term of the second side and of its cast to the first one. -/
theorem CastDestructors.of_second {u o o' o₂ : Observations} {k : Nat} (L₁ L₂ : Fin k → Level 0) :
    {σs : Nat → Nest (Term 0 [] → Prop)} → {Γ : Scope} → {ns : List Name} →
      (ds : Destructors k Γ ns) → {θ₁ θ₂ : Subst 0 [] Γ} →
      StructDes sig ι n (ds.substLevels L₁) (ds.substLevels L₂) @θ₁ @θ₂ →
      Destructors.Held sig σs (ds.substLevels L₁) @θ₁ →
      Destructors.Held sig σs (ds.substLevels L₂) @θ₂ → CastsBack sig ι u o o' L₁ L₂ ds @θ₁ @θ₂ →
      CastDestructors sig ι n o o' o₂ σs (ds.substLevels L₂) (ds.substLevels L₁) @θ₂ @θ₁
  | _, _, _, .nil, _, _, _, _, _, _ => .nil
  | σs, _, _, .cons (ps := ps) p q ς Θ κs B κ ψ ds, _, _, h, h₁, h₂, hw => by
    obtain ⟨hg, -, hgs⟩ := h₁.cons_inv
    obtain ⟨hg', hi, hgs'⟩ := h₂.cons_inv
    obtain ⟨hΘ, hB, hds⟩ := h.cast_rest hd hP hi
    have hB' := fun ts us hts => (hB us ts ((TelRel.isPer hd hP (fun _ => .plain)
      (hΘ.telRel hd hP)).symm ((hΘ.graphEqTel_iff hd hP _ _).2 hts))).symm
    have hu : ∀ {g}, GraphEqAbs sig ι n _ _ (o _ ps) g → GraphEqAbs sig ι n _ _ (u _ ps) g :=
      fun h => GraphEqAbs.congr hd hP hB (fun hκ ts => (hw .here hκ ts).1) h
    exact .cons (hΘ.symm hd hP) hB' hg' hg
      (fun hκ ts => have ⟨pf, h⟩ := (hw .here hκ ts).2; ⟨pf, .inr h⟩)
      (o' _ ps) (u _ ps) (fun _ _ h => h) fun h h' =>
      CastDestructors.of_second L₁ L₂ ds
        (hds _ _ _ (hu ((GraphEqAbs.struct hd hP hΘ hB).2 h))
          fun hσ => (GraphEqAbs.struct hd hP hΘ hB).2 (h' hσ)) (hgs _) (hgs' _)
        fun hpos => hw (.there hpos)

end Directions

end Sic.Core
