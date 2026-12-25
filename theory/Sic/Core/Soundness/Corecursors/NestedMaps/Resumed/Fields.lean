module

public import Sic.Core.Soundness.Corecursors.NestedMaps
public import Sic.Core.Soundness.Corecursors.NestedMaps.ReadsAs
import Sic.Core.Meaning.Levels.Graph
import Sic.Core.Positivity.Nesting
import Sic.Core.Soundness.Corecursors
import Sic.Core.Soundness.Substitution

/-!
# Resumption of the Fields of a Constructor by the Reduction

This module relates the terms of the fields of a constructor to those with which the map of a data
type rebuilds it: the recursive result of each recursive field, and the resumption of any other
one.

ADE have no declared types, and no nesting.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {sig : Signature}

theorem Terms.exists_args {k : Nat} {Γ : Scope} : {ps : List Parameter} → (ts : Terms k Γ) →
    ts.length = ps.length → ∃ as : Args k Γ ps, as.terms = ts
  | [], .nil, _ => ⟨.nil, rfl⟩
  | _ :: _, .cons t ts, h =>
    have ⟨as, e⟩ := Terms.exists_args ts (Nat.succ.inj h)
    ⟨.cons t as, congrArg (Terms.cons t) e⟩
  | [], .cons _ _, h | _ :: _, .nil, h => nomatch h

theorem Terms.Resumed.length_eq {k : Nat} {sig : Signature} {names : List Name} {r : Grade}
    {qs : List Quality} {ls : List (Level k)} {ps : List Grade} {κ : Universe k} {nv : Nat}
    {μ : Nest Position} {Γ : Scope} {Ss : States k Γ} {gs : DestructorBranches k Γ} :
    {ns : List (Nest Name)} → {νs : List (Nest Position)} → {As ts ys ws : Terms k Γ} →
      Terms.Resumed sig names r qs ls ps κ nv μ Ss gs ns νs As ts ys ws → ws.length = ts.length
  | _, _, _, _, _, _, .nil => rfl
  | _, _, _, _, _, _, .plain h | _, _, _, _, _, _, .positioned _ _ h
  | _, _, _, _, _, _, .recursive _ h => congrArg (· + 1) h.length_eq

section

variable {names : List Name} {r : Grade} {qs : List Quality} {ls : List (Level 0)}
  {ps : List Grade} {κ : Universe 0} {Ss : States 0 []} {gs : DestructorBranches 0 []}

/-- The terms `w̄` are those that the reduction gives for the terms `t̄` of fields: the term of a
field at a position `b` is one that the action `a` gives at any type that `E` relates to that of the
field, as the recursive result of a recursive field is, and the term of any other field is resumed
at a type read in place of that of the field.
The types of the fields are read at the terms `t̄`. -/
inductive Telescope.Resumes (sig : Signature) (names : List Name) (r : Grade) (qs : List Quality)
    (ls : List (Level 0)) (ps : List Grade) (κ : Universe 0) (Ss : States 0 [])
    (gs : DestructorBranches 0 []) {β : Type} (E : β → Term 0 [] → Term 0 [] → Prop)
    (q : β → Nest Name) (g : β → Nest Position) (S : β → Term 0 [] → Term 0 [] → Prop)
    (E₁ : β → Term 0 [] → Prop) (a : ResumeAction β) (m : Name → Option β) :
    {Γ : Scope} → Nesting β Γ → {ps' : List Parameter} → Telescope 0 Γ ps' → Subst 0 [] Γ →
      Terms 0 [] → Terms 0 [] → Prop where
  /-- No field. -/
  | nil {Γ : Scope} {ν : Nesting β Γ} {θ : Subst 0 [] Γ} :
      Telescope.Resumes sig names r qs ls ps κ Ss gs E q g S E₁ a m @ν .nil @θ .nil .nil
  /-- A field whose term is resumed along the nesting of its type. -/
  | resumed {Γ : Scope} {ν : Nesting β Γ} {θ : Subst 0 [] Γ} {q' : Grade} {p : Parameter}
      {ps' : List Parameter} {A : Term 0 Γ} {Θ : Telescope 0 (.var :: Γ) ps'} {χ : Grade}
      {A' t w : Term 0 []} {ts ws : Terms 0 []}
      (hA : Term.ReadsAs q g S (A.nest m @ν) (A.subst θ) A')
      (hw : Term.Resumed sig names r qs ls ps κ χ Ss gs ((A.nest m @ν).bind g) A' t w)
      (hs : Telescope.Resumes sig names r qs ls ps κ Ss gs E q g S E₁ a m (Nesting.lift @ν) Θ
        (Subst.snoc (e := .var) θ t) ts ws) :
      Telescope.Resumes sig names r qs ls ps κ Ss gs E q g S E₁ a m @ν (.cons q' p A Θ) @θ
        (.cons t ts) (.cons w ws)
  /-- A field at a position, whose term the action resumes. -/
  | action {Γ : Scope} {ν : Nesting β Γ} {θ : Subst 0 [] Γ} {q' : Grade} {p : Parameter}
      {ps' : List Parameter} {A : Term 0 Γ} {Θ : Telescope 0 (.var :: Γ) ps'} {b : β}
      {t w : Term 0 []} {ts ws : Terms 0 []} (hb : A.nest m @ν = .direct b)
      (hw : ∀ A₁, E₁ b A₁ → E b A₁ (A.subst θ) → a b A₁ t w)
      (hs : Telescope.Resumes sig names r qs ls ps κ Ss gs E q g S E₁ a m (Nesting.lift @ν) Θ
        (Subst.snoc (e := .var) θ t) ts ws) :
      Telescope.Resumes sig names r qs ls ps κ Ss gs E q g S E₁ a m @ν (.cons q' p A Θ) @θ
        (.cons t ts) (.cons w ws)

/-- The terms of the fields without position are resumed by themselves. -/
theorem Telescope.resumes_refl {β : Type} {E : β → Term 0 [] → Term 0 [] → Prop}
    {q : β → Nest Name} {g : β → Nest Position} {S : β → Term 0 [] → Term 0 [] → Prop}
    {E₁ : β → Term 0 [] → Prop} {a : ResumeAction β} {m : Name → Option β}
    (hm : ∀ D b, m D = some b → g b = .plain) :
    {ps' : List Parameter} → {Γ : Scope} → {ν : Nesting β Γ} → (Θ : Telescope 0 Γ ps') →
      {θ : Subst 0 [] Γ} → (∀ (e : Scope.Entry) (x : Var Γ e), (ν x).bind g = .plain) →
      (ts : Terms 0 []) → ts.length = ps'.length →
        Telescope.Resumes sig names r qs ls ps κ Ss gs E q g S E₁ a m @ν Θ @θ ts ts
  | [], _, _, .nil, _, _, .nil, _ => .nil
  | _ :: _, _, _, .cons _ _ A Θ, _, hν, .cons t ts, hn => by
    have hA := Term.nest_bind_plain hm hν A
    refine .resumed (χ := Grade.one) (.of_plain (fun _ => .refl _) hA) (by rw [hA]; exact .plain)
      (Telescope.resumes_refl hm Θ (fun _ x => ?_) ts (Nat.succ.inj hn))
    cases x with
    | zero => rfl
    | succ x => exact hν _ x
  | [], _, _, .nil, _, _, .cons _ _, hn | _ :: _, _, _, .cons _ _ _ _, _, _, .nil, hn => nomatch hn

/-- The terms that rebuild a constructor of a data type from the terms of its fields and from their
recursive results are those that the reduction gives for these fields. -/
theorem Telescope.resumes_of_resumed {β : Type} {E : β → Term 0 [] → Term 0 [] → Prop}
    {q : β → Nest Name} {g : β → Nest Position} {S : β → Term 0 [] → Term 0 [] → Prop}
    {E₁ : β → Term 0 [] → Prop} {a : ResumeAction β} (hS : Term.RespectsLevels S)
    {names' : List Name} {f : Name → β} {nv : Nat} {μ : Nest Position}
    {sig' : Signature} {v : Lifting.Variables} {ρ : Lifting 0 [] []}
    {φ : Name → Term 0 ((Scope.extend [] (List.replicate nv
      (⟨.zero, .zero⟩ : Parameter)).length).extend 1)}
    (hrec : ∀ D ∈ names', ∀ (A₁ t : Term 0 []) {Ξ : Scope} (qs₀ : List Quality)
      (ls₀ : List (Level 0)) (ps₀ : List Grade) (b b' : InstanceArgs 0 [] (Ξ.extend nv))
      (μs : List (Nest Name)), Nest.ofArgs μs = q (f D) →
      (∀ (e : Scope.Entry) (y : Var (Ξ.extend nv) e), Nesting.ofArgs μs y = .plain →
        Term.LevelEquiv (b.toSubst y) (b'.toSubst y)) →
      E₁ (f D) A₁ → E (f D) A₁ (.inst D qs₀ ls₀ ps₀ b) →
        a (f D) A₁ t ((φ D).motiveAt (b'.varying nv) t)) :
    {ps' : List Parameter} → {Γ : Scope} → {ν : Nesting β Γ} → {Λ : Nesting Name Γ} →
      {Θ Θ' : Telescope 0 Γ ps'} → {θ θa θb : Subst 0 [] Γ} → (ts : Args 0 [] ps') →
      {ps'' : List Parameter} → {rs : Args 0 [] ps''} → {ws : Terms 0 []} →
      Telescope.LevelEquiv Θ Θ' → TelPositions q (Nest.marks names' f) @ν @Λ Θ →
      (∀ (e : Scope.Entry) (x : Var Γ e), (ν x).bind q = Λ x) →
      Subst.ReadsAs q g S @ν θ θa → Subst.ReadsAs q (fun _ => .plain) S @ν θ θb →
      Terms.Resumed sig names r qs ls ps κ nv μ Ss gs (Θ'.nest names')
        (Θ'.nestIn (fun _ => none) fun x => (ν x).bind g) ((Θ'.subst θa).typesAt ts) ts.terms
        rs.terms ws →
      Terms.ResultTerms sig' v ρ φ (Θ'.nest names') ps' ((Θ'.subst θb).typesAt ts) ts.terms rs →
        Telescope.Resumes sig names r qs ls ps κ Ss gs E q g S E₁ a (Nest.marks names' f) @ν Θ @θ
          ts.terms ws
  | [], _, _, _, .nil, .nil, _, _, _, .nil, _, rs, _, _, _, _, _, _, hR, _ => by
    generalize rs.terms = ys at hR
    cases hR
    exact .nil
  | p₀ :: ps₀, _, ν, Λ, .cons _ _ A Θ, .cons _ _ A' Θ', θ, θa, θb, .cons t ts, _, rs, ws, hl, hpos,
      hν, ha, hb, hR, hT => by
    cases hl with
    | cons _ _ hA hΘ =>
    obtain rfl : @Eq (Nesting Name _) (fun x => (ν x).bind q) @Λ :=
      funext fun e => funext fun x => hν e x
    have hR : Terms.Resumed sig names r qs ls ps κ nv μ Ss gs
        (A'.blockNest names' :: Θ'.nest names')
        (A'.nest (fun _ => none) (fun x => (ν x).bind g) ::
          Θ'.nestIn (fun _ => none) (fun x => (Nesting.lift (e := .var) @ν x).bind g))
        (.cons (A'.subst θa) ((Θ'.subst (Subst.snoc (e := .var) θa t)).typesAt ts))
        (.cons t ts.terms) rs.terms ws := by
      rw [← Telescope.subst_lift_single_snoc]
      have e : @Eq (Nesting Position _) (fun x => (Nesting.lift (e := .var) @ν x).bind g)
          (Nesting.lift fun x => (ν x).bind g) := funext fun _ => funext fun x => by cases x <;> rfl
      rw [e]
      exact hR
    have hT : Terms.ResultTerms sig' v ρ φ (A'.blockNest names' :: Θ'.nest names') (p₀ :: ps₀)
        (.cons (A'.subst θb) ((Θ'.subst (Subst.snoc (e := .var) θb t)).typesAt ts))
        (.cons t ts.terms) rs := by
      rw [← Telescope.subst_lift_single_snoc]
      exact hT
    have hpos' : TelPositions q (Nest.marks names' f) (Nesting.lift (e := .var) @ν)
        (Nesting.lift fun x => (ν x).bind q) Θ := by
      refine ⟨fun e x hx => ?_, fun i => hpos.2 (i + 1)⟩
      cases x with
      | zero => exact absurd rfl hx
      | succ x => exact (hpos.1 e x hx).cons_inv.2
    have hν' : ∀ (e : Scope.Entry) (x : Var (.var :: _) e), (Nesting.lift (e := .var) @ν x).bind q =
        Nesting.lift (fun x => (ν x).bind q) x := fun _ x => by cases x <;> rfl
    have ha' : Subst.ReadsAs q g S (Nesting.lift (e := .var) @ν) (Subst.snoc (e := .var) θ t)
        (Subst.snoc (e := .var) θa t) := fun _ x => by
      cases x with
      | zero => exact Term.LevelEquiv.refl t
      | succ x => exact ha _ x
    have hb' : Subst.ReadsAs q (fun _ => .plain) S (Nesting.lift (e := .var) @ν)
        (Subst.snoc (e := .var) θ t) (Subst.snoc (e := .var) θb t) := fun _ x => by
      cases x with
      | zero => exact Term.LevelEquiv.refl t
      | succ x => exact hb _ x
    have hn₀ : A.nest (fun _ => none) (fun x => (ν x).bind q) =
      (A.nest (Nest.marks names' f) @ν).bind q := hpos.2 0
    have hnA := hA.nest (Nest.marks names' f) (ν := @ν)
    cases hn : A'.blockNest names' with
    | inst ms =>
      rw [hn] at hR
      cases hR
    | plain =>
      have hnb : (A.nest (Nest.marks names' f) @ν).bind g =
          A'.nest (fun _ => none) fun x => (ν x).bind g := by
        rw [hnA, Term.nest_marks_of_blockNest names' f (fun _ _ => rfl) @ν A' hn]
        exact Term.nest_bind g (fun _ => .inl ⟨rfl, rfl⟩) (fun _ _ => rfl) A'
      have hread : Term.ReadsAs q g S (A.nest (Nest.marks names' f) @ν) (A.subst θ)
          (A'.subst θa) := by
        have hn' : A.nest (Nest.marks names' f) @ν = A.nest (fun _ => none) @ν :=
          hnA.trans ((Term.nest_marks_of_blockNest names' f (fun _ _ => rfl) @ν A' hn).trans
            (hA.nest (fun _ => none) (ν := @ν)).symm)
        have h := Term.ReadsAs.of_subst (g := g) (S := S) (mark := fun _ => none) (L := Level.var)
          (L' := Level.var) (fun _ => Level.equivalence.refl _) hS (fun _ _ h => nomatch h) A ha
          (fun e x hx => (hpos.1 e x hx).cons_inv.1) (by rw [← hn']; exact hn₀.symm)
        rw [Term.substLevels_var, ← hn'] at h
        exact h.congr hS (.refl _) (hA.subst (Subst.LevelEquiv.refl _))
      rw [hn] at hR hT
      cases hT with
      | plain hT =>
      rw [← hnb] at hR
      generalize hw : (A.nest (Nest.marks names' f) @ν).bind g = νA at hR
      generalize hy : rs.terms = ys at hR
      cases hR with
      | plain hR =>
        subst hy
        exact .resumed (χ := Grade.one) hread (by rw [hw]; exact .plain)
          (Telescope.resumes_of_resumed hS hrec ts hΘ hpos' hν' ha' hb' hR hT)
      | positioned _ hr hR =>
        subst hy
        exact .resumed hread (by rw [hw]; exact hr)
          (Telescope.resumes_of_resumed hS hrec ts hΘ hpos' hν' ha' hb' hR hT)
    | direct D =>
      obtain ⟨hD, qs₀, ls₀, ps₀, Δ, as', rfl⟩ := Term.blockNest_direct_inv A' hn
      obtain ⟨ls₁, as₁, rfl, -, has⟩ := hA.inst_inv_right
      have hnD := hnA.trans (Term.nest_marks_of_blockNest_direct names' f @ν hn).1
      rw [hn] at hR hT
      rw [Term.subst] at hR hT
      generalize hy : rs.terms = ys at hR
      cases hR with
      | recursive hΔ hR =>
      obtain ⟨Ξ, rfl⟩ := hΔ
      generalize hB : Term.inst D qs₀ ls₀ ps₀ (as'.subst θb) = B at hT
      cases hT with
      | recursive hT' =>
      obtain ⟨hΔ, -, -, -, -, hab⟩ := Term.inst.inj hB
      cases Scope.extend_inj nv hΔ
      cases eq_of_heq hab
      cases hy
      rw [hnD] at hn₀
      refine .action hnD (fun A₁ hE₁ hE => ?_)
        (Telescope.resumes_of_resumed hS hrec ts hΘ hpos' hν' ha' hb' hR hT')
      rw [Term.subst] at hE
      refine hrec D hD A₁ t _ _ _ (as₁.subst θ) (as'.subst θb) _ hn₀ (fun e y hy => ?_) hE₁ hE
      have h := InstanceArgs.ReadsAs.levelEquiv_subst (L := Level.var) (L' := Level.var)
        (fun _ => Level.equivalence.refl _) hS as₁ hb
        (fun e x hx => (hpos.1 e x hx).cons_inv.1.inst_args) e y hy
      rw [InstanceArgs.substLevels_var] at h
      exact h.trans (InstanceArgs.LevelEquiv.toSubst
        (InstanceArgs.LevelEquiv.subst (Subst.LevelEquiv.refl _) has) y)

end

end Sic.Core
