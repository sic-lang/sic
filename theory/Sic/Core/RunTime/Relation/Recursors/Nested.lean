module

public import Sic.Core.RunTime.Relation.Recursors.Nested.Instances
public import Sic.Core.RunTime.Relation.Recursors.Nested.Observed
public import Sic.Core.Soundness.Recursors.Nested.Equality
public import Sic.Core.Syntax.Signature
import Sic.Core.Lifting.Functionality
import Sic.Core.Meaning.Equality.Nesting
import Sic.Core.Meaning.Levels
import Sic.Core.Meaning.RunTime.Nesting
import Sic.Core.Meaning.Uniqueness.Per
import Sic.Core.Nesting.Marks
import Sic.Core.Results.Agreement
import Sic.Core.Shape.Results.Factor
import Sic.Core.Soundness.Nesting.Positions
import Sic.Core.Substitution.Nesting

/-!
# Run Time of the Nested Results

This module states the relation of run time of the recursive result of a nested field, `b.Ξ`: the
corecursor without state whose branches the evaluation builds from the shape `Ξ` and the branches of
the recursor, one for each destructor of the shape, each observing the field by the destructor that
it lifts and giving the recursor on this observation, or the corecursor of the next
lifting.
The proof is by induction on the equality of the nested field, and reads its relation of run time at
each instance.
An erased recursor runs on the term of the skeleton of its type, whose nested fields are `↯`: its
corecursors observe no field, so that the relation of run time of the field is read only when the
recursor is used.

ADE have no nested fields.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

section

variable {sig : Signature} {ι : Interpretation} {P : Program} {v : Lifting.Variables}

/-! ## Recursive Results Read at a Nesting -/

/-- The equality `x` and the relation of run time `y`, given at a position that holds the type `D`,
have the recursive results of the terms of the types that `E` relates to themselves run when `f`
does not resume the positions of `D`, and resume at run time when it does.
Run time uses `y` only when it uses the multiplicity `ρ` of the recursor. -/
structure ResultRunsLeaf (sig : Signature) (ι : Interpretation) (P : Program)
    (v : Lifting.Variables) (ρ₁ τ₁ : Lifting 0 [] []) (φ : BlockResults 0 [])
    (block : Name → Option Shape.Motive) (ρ ϱ : Multiplicity) {m₀ : Nat} (Ns₀ : TargetBranches m₀)
    (E₀ : List Nat) (Hb : Heap) (E : IndexRel (Term 0 [])) {β : Type} (f : Name → Option β)
    (a : ResumeAction β) (Rs : β → NestLeaf) (Y : β → RunNestLeaf) {m₁ : Nat} (E₁ : List Nat)
    (Ps : TargetCorecBranches m₁) (D : Name) (x : NestLeaf) (y : RunNestLeaf) : Prop where
  /-- Equal terms have equal recursive results where these are not resumed. -/
  sound : f D = none → ResultLeaf sig ι v ρ₁ ρ₁ φ φ E D x
  /-- The recursive results run, or resume at run time. -/
  runs : ∀ A, E D A A → ∀ t, x A t t → ∀ Q, (ρ ≠ .zero → Q = y A) →
    (f D = none → NestedRunsAt sig ι P v ρ₁ φ block ρ ϱ Ns₀ E₀ Hb (.direct D) A t Q) ∧
    (f D ≠ none → NestedResumesAt sig ι P v ρ₁ τ₁ φ block ρ ϱ Ns₀ E₀ Hb f a Rs Y E₁ Ps
      (.direct D) A t Q)
  /-- The relation of run time is one of the terms of the types that it reads. -/
  position : ρ ≠ .zero → RunPositionLeaf sig ι y

/-- The recursive result of the term `t` of the type `A`, at the nesting `τ` whose positions hold
the equalities of their terms, runs, or resumes at run time, at each lifting whose results at the
positions do. -/
structure NestRuns (sig : Signature) (ι : Interpretation) (P : Program) (τ : Nest NestLeaf)
    (A t : Term 0 []) : Prop where
  /-- The recursive result at the names that `ν` gives the positions: on any path below a nested
  field, and on the variable of the branches, which they rebind, at the field itself. -/
  apply : ∀ {v : Lifting.Variables} {E : IndexRel (Term 0 [])},
    (∀ D A₁ A₂ A₁' A₂', E D A₁ A₂ → Term.LevelEquiv A₁ A₁' → Term.LevelEquiv A₂ A₂' →
      E D A₁' A₂') →
    ∀ {ρ₁ τ₁ : Lifting 0 [] []} {φ : BlockResults 0 []} {block : Name → Option Shape.Motive},
      ρ₁.BlockShapes block → τ₁.BlockShapes block →
    ∀ {ρ ϱ : Multiplicity} {m₀ : Nat} {Ns₀ : TargetBranches m₀} {E₀ : List Nat} {Hb : Heap},
      (ρ ≠ .zero → v.recursion ∉ Mode.oneOne.erased) →
    ∀ {β : Type} {f : Name → Option β}, Lifting.TypesOf f ρ₁ ρ₁ τ₁ τ₁ →
    ∀ {a : ResumeAction β}, a.Closed sig ι →
    ∀ {Rs : β → NestLeaf} {Y : β → RunNestLeaf} {m₁ : Nat} {E₁ : List Nat}
      {Ps : TargetCorecBranches m₁} {ν : Nest Name} {τr : Nest RunNestLeaf},
      Nest.Rel₃ (ResultRunsLeaf sig ι P v ρ₁ τ₁ φ block ρ ϱ Ns₀ E₀ Hb E f a Rs Y E₁ Ps) ν τ τr →
      Shape.OpenAt f block ν →
    ∀ {use : NestUse} {κ : Universe 0}, NestPos sig ι E use κ ν ν A A → use ≠ .map →
    ∀ {n : Nat} {Q : RunRel},
      (ρ ≠ .zero → RunNestRel sig ι P n (fun m _ => levelRel sig ι m) τr A Q) →
    ∀ A', Term.LevelEquiv A A' →
      (use = .below → ν.lifted f = .plain →
        NestedRunsAt sig ι P v ρ₁ φ block ρ ϱ Ns₀ E₀ Hb ν A' t Q) ∧
      (use = .field → ν.lifted f = .plain → ∀ c,
        NestedRunsFrom sig ι P v ρ₁ φ block ρ ϱ Ns₀ Hb (TargetRen.shift m₀ 1) (c :: E₀) (.var 0)
          ν A' t Q) ∧
      (use = .below → ν.lifted f ≠ .plain → v.quality = .type →
        NestedResumesAt sig ι P v ρ₁ τ₁ φ block ρ ϱ Ns₀ E₀ Hb f a Rs Y E₁ Ps ν A' t Q)

variable {ρ₁ τ₁ : Lifting 0 [] []} {φ : BlockResults 0 []} {block : Name → Option Shape.Motive}
  {ρ ϱ : Multiplicity} {m₀ : Nat} {Ns₀ : TargetBranches m₀} {E₀ : List Nat} {Hb : Heap}
  {E : IndexRel (Term 0 [])} {β : Type} {f : Name → Option β} {a : ResumeAction β}
  {Rs : β → NestLeaf} {Y : β → RunNestLeaf} {m₁ : Nat} {E₁ : List Nat}
  {Ps : TargetCorecBranches m₁}

/-- Results that run on any path run on the variable of the branches. -/
theorem NestedRunsAt.field {ν : Nest Name} {A t : Term 0 []} {Q : RunRel}
    (h : NestedRunsAt sig ι P v ρ₁ φ block ρ ϱ Ns₀ E₀ Hb ν A t Q) (c : Nat) :
    NestedRunsFrom sig ι P v ρ₁ φ block ρ ϱ Ns₀ Hb (TargetRen.shift m₀ 1) (c :: E₀) (.var 0)
      ν A t Q :=
  h _ _ _ fun x => ⟨x.addNat 1, rfl, List.getElem?_cons_succ⟩

/-- Results at a type whose positions do not hold `N` run as they do at a motive more for `N`. -/
theorem NestedRunsAt.agree {ρ₁' : Lifting 0 [] []} {φ' : BlockResults 0 []}
    {block' : Name → Option Shape.Motive} {p : Name → Prop} (hρ : Lifting.AgreesOn p ρ₁' ρ₁)
    (hφ : ∀ E, p E → φ E = φ' E) (hb : ∀ E, p E → block' E = block E) {ν : Nest Name}
    (hν : ∀ E, ν.Holds E → p E) {A t : Term 0 []} {Q : RunRel}
    (h : NestedRunsAt sig ι P v ρ₁ φ block ρ ϱ Ns₀ E₀ Hb ν A t Q) :
    NestedRunsAt sig ι P v ρ₁' φ' block' ρ ϱ Ns₀ E₀ Hb ν A t Q :=
  fun g E O hE hfit e A' mr ms hN hL hsh =>
    h g E O hE hfit e A' mr ms (hN.agree hν hρ hφ) (hL.agree hν hρ)
      ((Term.shape_agree (fun E hE => hb E (hν E hE)) A).symm.trans hsh)

/-- Arguments whose positions are not resumed have recursive results that run at them. -/
theorem ResultRunsLeaf.unresumed_args {ns : List (Nest Name)} {τs : List (Nest NestLeaf)}
    {τrs : List (Nest RunNestLeaf)} (hf : (Nest.inst ns).lifted f = .plain)
    (h : Nest.ListRel₃ (ResultRunsLeaf sig ι P v ρ₁ τ₁ φ block ρ ϱ Ns₀ E₀ Hb E f a Rs Y E₁ Ps)
      ns τs τrs) :
    Nest.ListRel₃ (ResultRunsLeaf sig ι P v ρ₁ ρ₁ φ block ρ ϱ Ns₀ E₀ Hb E
      (fun _ => (none : Option Empty)) nofun nofun nofun E₁ Ps) ns τs τrs := by
  have := Nest.all_isPlain_of_ofArgs (Nest.lifted.eq_3 f ns ▸ hf)
  rw [List.all_cons, Bool.and_eq_true] at this
  exact h.of_lifted (fun _ _ _ h hf => ⟨fun _ => h.sound hf, fun A hA t ht Q hQ =>
    ⟨fun _ => (h.runs A hA t ht Q hQ).1 hf, fun h => absurd rfl h⟩, h.position⟩) this.2

theorem ResultRunsLeaf.sum {D : Name} {x : NestLeaf} {y : RunNestLeaf}
    (h : ResultRunsLeaf sig ι P v ρ₁ τ₁ φ block ρ ϱ Ns₀ E₀ Hb E f a Rs Y E₁ Ps D x y)
    (Z : ResumeAction Name) (X : Name → NestLeaf) (Xr : Name → RunNestLeaf) :
    ResultRunsLeaf sig ι P v ρ₁ τ₁ φ block ρ ϱ Ns₀ E₀ Hb E (fun D => (f D).map .inl)
      (Sum.elim a Z) (Sum.elim Rs X) (Sum.elim Y Xr) E₁ Ps D x y := by
  refine ⟨fun hf => h.sound (Option.map_eq_none_iff.1 hf), fun A hA t ht Q hQ =>
    ⟨fun hf => (h.runs A hA t ht Q hQ).1 (Option.map_eq_none_iff.1 hf), fun hf => ?_⟩, h.position⟩
  have hf := fun h => hf (Option.map_eq_none_iff.2 h)
  intro hfit e A' mr ms hN hL hsh m g E' hE' H O hHb hO ϖ H₁ hH₁
  obtain ⟨w, H₂, tr, hev, hext, c, H₃, hc, hext', hr⟩ :=
    (h.runs A hA t ht Q hQ).2 hf hfit e A' mr ms hN hL hsh g E' hE' H O hHb hO ϖ H₁ hH₁
  refine ⟨w, H₂, tr, hev, hext, c, H₃, hc, hext', ?_⟩
  intro k q w₁ hw hNE n R' hR' H₄ hH₄
  rw [Nest.lifted] at hr hw hNE hR'
  cases hb : f D with
  | none => exact absurd hb hf
  | some b =>
    rw [hb] at hr hw hNE hR'
    cases hw with
    | direct hw => exact hr (k := k) w₁ (q := fun b => q (.inl b)) (.direct hw) hNE n R' hR' H₄ hH₄

theorem Shape.OpenAt.unresumed {ν : Nest Name} (h : Shape.OpenAt f block ν)
    (hf : ν.lifted f = .plain) : Shape.OpenAt (fun _ => (none : Option Empty)) block ν :=
  ⟨fun _ _ h => absurd rfl h, fun D hD _ => h.other D hD (hD.of_lifted hf)⟩

/-! ## Recursive Results at a Nested Destructor -/

/-- The recursive result of the observation of a nested destructor resumes at run time at the mark
of a lifting when the results at the mark do, where run time gives the positions of the names of the
block the relations `lr`. -/
theorem NestedRunOracle.of_runs (hd : sig.Distinct)
    (hE : ∀ D A₁ A₂ A₁' A₂', E D A₁ A₂ → Term.LevelEquiv A₁ A₁' → Term.LevelEquiv A₂ A₂' →
      E D A₁' A₂')
    (hr : ρ ≠ .zero → v.recursion ∉ Mode.oneOne.erased) {νs : List (Nest Name)}
    {τs : List (Nest NestLeaf)} {τrs : List (Nest RunNestLeaf)}
    (hνs : Nest.ListRel₃ (ResultRunsLeaf sig ι P v ρ₁ ρ₁ φ block ρ ϱ Ns₀ E₀ Hb E
      (fun _ => (none : Option Empty)) nofun nofun nofun E₁ Ps) νs τs τrs)
    (hop : Shape.OpenAt (fun _ => (none : Option Empty)) block (.inst νs))
    {l : Nat} {names : List Name} {D : Name} (hD : D ∈ names) {lf : Name → NestLeaf}
    (hlf : ∀ y, LeafCongr sig ι (lf y)) {lr : Name → RunNestLeaf}
    (hlr : ρ ≠ .zero → RunPositionLeaf sig ι (lr D)) {Δ : Scope} {nms : List Name}
    {ds : Destructors l Δ nms} {d : Name} {p q ς : Grade} {ps : List Parameter} {Ξ : Scope}
    {Θ : Telescope l Ξ ps} {B : Term l (Ξ.extend ps.length)} {ψ : ResultOwnership Grade ps.length}
    (hpos : ds.Pos d p q ς Ξ Θ B ψ) (hB : (B.blockNest names).HoldsOnly D)
    (hne : B.blockNest names ≠ .plain) (hvq : v.quality = .type)
    {K : Name → Term 0 [] → Term 0 [] → Prop} {V : Term 0 [] → Term 0 [] → RunRel → Prop}
    (hV : ∀ B₁ B₂ A s Q, K D B₁ B₂ → Term.LevelEquiv B₁ A → Term.LevelEquiv B₂ A → lf D B₁ s s →
      (ρ ≠ .zero → Q = lr D B₁) → V A s Q)
    {T₁ T₂ o : Term 0 []} {Q : RunRel} {κ : Universe 0}
    (hs : NestRuns sig ι P (B.nest (Nest.marks names lf)
      (Nesting.liftN ps.length (hpos.nesting (Nesting.ofArgs τs)))) T₁ o)
    (hP : NestPos sig ι (Sum.elim E K) .below κ
        (B.nest (Nest.marks names .inr) (Nesting.liftN ps.length
          (Nesting.map .inl (hpos.nesting (Nesting.ofArgs νs)))))
        (B.nest (Nest.marks names .inr) (Nesting.liftN ps.length
          (Nesting.map .inl (hpos.nesting (Nesting.ofArgs νs))))) T₁ T₂) {n : Nat}
    (hQ : ρ ≠ .zero → RunNestRel sig ι P n (fun m _ => levelRel sig ι m)
      (B.nest (Nest.marks names lr)
        (Nesting.liftN ps.length (hpos.nesting (Nesting.ofArgs τrs)))) T₁ Q)
    {A : Term 0 []} (h₁ : Term.LevelEquiv T₁ A) (h₂ : Term.LevelEquiv T₂ A) :
    NestedRunOracle sig ι P v ρ₁ φ block ρ ϱ Ns₀ E₀ Hb νs V
      (fun N => B.nest (Nest.marks [D] fun _ => N)
        (Nesting.liftN ps.length (hpos.nesting (Nesting.ofArgs νs)))) A o Q := by
  intro N hN ρ₁' τ₁ φ' hρ hφ hτ hb₁ hb a ha Rs Y m₁ E₁ Ps₁ hleaf
  have hE₀ := IndexRel.mark_levelEquiv (P := K) (D := D) (N := N) hE
  have hνs' := hνs.and_holds (p := (· ≠ N)) fun μ hμ a ha e => hN μ hμ (e ▸ ha)
  rw [Term.nest_marks_singleton hD lf _ B hB] at hs
  rw [Term.nest_marks_singleton hD lr _ B hB] at hQ
  have hrel : Nest.Rel₃ (ResultRunsLeaf sig ι P v ρ₁' τ₁ φ' (Shape.setSelf block N) ρ ϱ Ns₀ E₀ Hb
      (E.mark K D N) N.only a Rs Y E₁ Ps₁)
      (B.nest (Nest.marks [D] fun _ => N)
        (Nesting.liftN ps.length (hpos.nesting (Nesting.ofArgs νs))))
      (B.nest (Nest.marks [D] lf)
        (Nesting.liftN ps.length (hpos.nesting (Nesting.ofArgs τs))))
      (B.nest (Nest.marks [D] lr)
        (Nesting.liftN ps.length (hpos.nesting (Nesting.ofArgs τrs)))) := by
    refine Term.nest_marks_rel₃ (fun F => ?_) (Nesting.liftN_rel₃ _
      (hpos.nesting_rel₃ (Nesting.ofArgs_rel₃ (hνs'.imp fun F y z h => ?_)))) B
    · by_cases hF : F ∈ [D]
      · refine .inr ⟨N, lf F, lr F, by simp only [Nest.marks, hF, ite_true],
          by simp only [Nest.marks, hF, ite_true], by simp only [Nest.marks, hF, ite_true], ?_⟩
        cases List.mem_singleton.1 hF
        refine ⟨fun h => by simp [Name.only] at h, fun A hA s hs Q hQ =>
          ⟨fun h => by simp [Name.only] at h, fun _ => ?_⟩, hlr⟩
        rcases hA with ⟨-, B₁, B₂, hK, h₁, h₂⟩ | ⟨h, -⟩
        · exact hleaf _ _ _ (hV B₁ B₂ A s Q hK h₁ h₂ (((hlf _).2 _ _ h₁).symm ▸ hs) fun hρ =>
            (hQ hρ).trans ((hlr hρ).levels _ _ h₁).symm)
        · exact absurd rfl h
      · exact .inl ⟨by simp only [Nest.marks, hF, ite_false],
          by simp only [Nest.marks, hF, ite_false], by simp only [Nest.marks, hF, ite_false]⟩
    · obtain ⟨hF, h⟩ := h
      have hFE : ∀ G, (Nest.direct F).Holds G → G ≠ N := fun G hG => by cases hG; exact hF
      refine ⟨fun _ => ?_, fun A hA s hs Q hQ =>
        ⟨fun _ => ?_, fun h' => absurd (ite_eq_right hF) h'⟩, h.position⟩
      · rintro A₁ A₂ (⟨h', -⟩ | ⟨-, hA⟩) s₁ s₂ hs
        · exact absurd h' hF
        · exact (h.sound rfl A₁ A₂ hA s₁ s₂ hs).agree hρ hρ hφ hφ hFE
      · rcases hA with ⟨h', -⟩ | ⟨-, hA⟩
        · exact absurd h' hF
        · exact NestedRunsAt.agree hρ hφ (fun G hG => Shape.setSelf_of_ne hG) hFE
            ((h.runs A hA s hs Q hQ).1 rfl)
  have hopN : Shape.OpenAt N.only (Shape.setSelf block N) (B.nest (Nest.marks [D] fun _ => N)
      (Nesting.liftN ps.length (hpos.nesting (Nesting.ofArgs νs)))) := by
    refine ⟨fun F _ hF => ?_, fun F hF hFN m hm => ?_⟩
    · have hF : F = N := by
        by_cases h : F = N
        · exact h
        · exact absurd (ite_eq_right h) hF
      subst hF
      exact ⟨_, Shape.setSelf_self _ _, rfl⟩
    · have hne : F ≠ N := fun h => by simp [Name.only, h] at hFN
      rw [Shape.setSelf_of_ne hne] at hm
      rcases hpos.holds_nest_args hF with ⟨_, h⟩ | ⟨_, hν, h⟩
      · unfold Nest.marks at h
        split at h <;> cases h
        exact absurd rfl hne
      · exact hop.other F (.inst hν h) rfl m hm
  have hP₁ := (hP.mark hD hpos hB hN).levelEquiv hd hE₀ (.refl _) (.refl _) (h₂.trans h₁.symm)
  exact (hs.apply hE₀ hb₁ hb hr hτ ha hrel hopN hP₁ nofun hQ A h₁).2.2 rfl
    (hpos.lifted_mark_ne_plain hD hB hne νs) hvq

/-! ## Recursive Results at an Instance -/

theorem NestRuns.codata (he : LiftingPremises sig ι) (hprop : sig.ErasesPropDestructors)
    {n : Nat} {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hI : decl.AsMany qs ls ps) (hadm : decl.constraint hI.inst)
    {as : InstanceArgs 0 [] decl.scope} {τs : List (Nest NestLeaf)} {lf : Name → NestLeaf}
    (hlf : ∀ y, LeafCongr sig ι (lf y))
    (hS : ∀ {ls' : List (Level 0)} (hI' : decl.AsMany qs ls' ps)
      (as' : InstanceArgs 0 [] decl.scope) (t₁ t₂ : Term 0 []),
      lf D (.inst D qs ls' ps as') t₁ t₂ → ∀ l₁ a₁ l₂ a₂,
        DestructorResults sig ι (fun τ A t₁ t₂ => NestResultsSound sig ι τ A t₁ t₂ ∧
            (t₁ = t₂ → NestRuns sig ι P τ A t₁)) n decl.names lf
          ((T.body hI.inst).substLevels hI'.levelSubst)
          as'.toSubst (Nesting.ofArgs τs) (t₁.observation (Δ := decl.scope) D qs l₁ ps a₁)
          (t₂.observation (Δ := decl.scope) D qs l₂ ps a₂))
    {t : Term 0 []} (ht : lf D (.inst D qs ls ps as) t t) :
    NestRuns sig ι P (.inst τs) (.inst D qs ls ps as) t := by
  have hd := he.distinct
  have hDn : D ∈ decl.names := h.2.2 ▸ TypeDeclaration.codata_name_mem_names h.2.1
  obtain ⟨hdecl, hT, hTn⟩ := id h
  refine ⟨?_⟩
  intro v E hE ρ₁ τ₁ φ block hb₁ hb ρ ϱ m₀ Ns₀ E₀ Hb hr β f hτ a ha Rs Y m₁ E₁ Ps ν τr hν hop use
    _ hP huse nr Q hQ A' hA'
  cases hν with
  | inst hνs =>
  rename_i νs τrs
  obtain ⟨ls₁, as₁, rfl, hls₁, -⟩ := hA'.symm.inst_inv_right
  have hI₁ := hI.levelEquiv hls₁.symm
  obtain ⟨_, _, _, ⟨⟩, -, hpl, hD, hpre, P', hP', hu, hSP⟩ :=
    (NestPos.levelEquiv hd hE (.refl _) hP hA' hA').codata_inv hd h hI₁ huse
  replace ht := ((hlf D).2 _ _ hA') ▸ ht
  have hTrue : Nesting.Rel (fun (_ : Name) (_ : NestLeaf) => True)
      (Nesting.ofArgs (Δ := decl.scope) νs) (Nesting.ofArgs τs) :=
    Nesting.ofArgs_rel₃ (hνs.left fun _ _ _ _ => trivial)
  -- What run time reads of the terms of the instances of the type.
  obtain ⟨En, lr, hinst⟩ : ∃ En lr, ρ ≠ .zero → hI₁.sort.quality = .type →
      RunInstances sig ι P nr D T hI₁ τrs En lr ∧ En (.inst D qs ls₁ ps as₁) ∧
        ∀ H s a, Q H s a → lr D (.inst D qs ls₁ ps as₁) H s a := by
    by_cases hρ : ρ = .zero
    · exact ⟨fun _ => True, fun _ _ _ _ _ => False, fun h => absurd hρ h⟩
    cases hκ : hI.sort.quality with
    | prop => exact ⟨fun _ => True, fun _ _ _ _ _ => False, fun _ h' =>
        nomatch (show Quality.prop = .type from hκ ▸ h')⟩
    | type =>
      obtain ⟨En, lr, hin, hA, hl⟩ := RunNestRel.instances hd h hI hκ
        (hνs.last fun _ _ _ h => h.position hρ) (hQ hρ)
      exact ⟨En, lr, fun _ _ => ⟨⟨hin.holds_levels, hin.leaf, hin.position, hin.holds,
        hin.observed⟩, hin.holds_levels _ _ hA' hA, fun H s a hs =>
          (hin.position.levels _ _ hA') ▸ hl H s a hs⟩⟩
  -- The points at which the coinduction reads the terms: those that the equality relates.
  let C : Args 0 [] decl.varyingParams → Term 0 [] → RunRel → Prop := fun bs s Q' =>
    ∃ B₁ B₂, P' D B₁ B₂ ∧
      Term.LevelEquiv B₁ (.inst D qs ls₁ ps ((as₁.uniform decl.varying).withVarying bs)) ∧
      Term.LevelEquiv B₂ (.inst D qs ls₁ ps ((as₁.uniform decl.varying).withVarying bs)) ∧
      lf D B₁ s s ∧ (ρ ≠ .zero → hI₁.sort.quality = .type →
        En B₁ ∧ ∀ H a, Q' H s a → lr D B₁ H s a)
  have hC₀ : C (as₁.varying decl.varying) t Q :=
    ⟨_, _, hP', by rw [InstanceArgs.withVarying_split]; exact .refl _,
      by rw [InstanceArgs.withVarying_split]; exact .refl _, ht,
      fun hρ hκ => ⟨(hinst hρ hκ).2.1, fun H a => (hinst hρ hκ).2.2 H t a⟩⟩
  let N := max n nr
  -- What each destructor observes at a point.
  have hstat : (InstanceArgs.Fits νs as₁) → (∀ μ ∈ νs.take decl.varying, μ = .plain) →
      ∀ bs s Q', C bs s Q' → ∀ {d : Name} {p q ς : Grade} {ps₁ : List Parameter} {Ξ : Scope}
        {Θ : Telescope decl.levels Ξ ps₁} {B : Term decl.levels (Ξ.extend ps₁.length)}
        {ψ : ResultOwnership Grade ps₁.length} (hpos : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ),
      ∃ (T₁ T₂ : Args 0 [] ps₁ → Term 0 []) (SΘ : FieldsRel),
        TelRel sig ι N (fun m _ => levelRel sig ι m) .type (fun _ => .plain)
          ((Θ.substLevels hI₁.levelSubst).subst (hpos.obsSubstOf D qs ls₁ ps
            ((as₁.uniform decl.varying).withVarying bs) s)) SΘ ∧
        (∀ ts us : Args 0 [] ps₁, SΘ ts.terms us.terms → ∀ A₁ A₂ o₁ o₂,
          A₁ = (B.substLevels hI₁.levelSubst).subst (Subst.append (hpos.obsSubstOf D qs ls₁ ps
            ((as₁.uniform decl.varying).withVarying bs) s) ts.toSubst) →
          A₂ = (B.substLevels hI₁.levelSubst).subst (Subst.append (hpos.obsSubstOf D qs ls₁ ps
            ((as₁.uniform decl.varying).withVarying bs) s) us.toSubst) →
          o₁ = (s.observation D qs ls₁ ps ((as₁.uniform decl.varying).withVarying bs) d ps₁).subst
            ts.toSubst →
          o₂ = (s.observation D qs ls₁ ps ((as₁.uniform decl.varying).withVarying bs) d ps₁).subst
            us.toSubst → Term.LevelEquiv (T₁ ts) A₁ ∧ Term.LevelEquiv (T₂ us) A₂ ∧
          NestResultsSound sig ι (B.nest (Nest.marks decl.names lf)
            (Nesting.liftN ps₁.length (hpos.nesting (Nesting.ofArgs τs)))) (T₁ ts) o₁ o₂ ∧
          (o₁ = o₂ → NestRuns sig ι P (B.nest (Nest.marks decl.names lf)
            (Nesting.liftN ps₁.length (hpos.nesting (Nesting.ofArgs τs)))) (T₁ ts) o₁) ∧
          (∃ κ', NestPos sig ι (Sum.elim E P') use.inner κ'
            (B.nest (Nest.marks decl.names .inr) (Nesting.liftN ps₁.length
              (Nesting.map .inl (hpos.nesting (Nesting.ofArgs νs)))))
            (B.nest (Nest.marks decl.names .inr) (Nesting.liftN ps₁.length
              (Nesting.map .inl (hpos.nesting (Nesting.ofArgs νs))))) (T₁ ts) (T₂ us)) ∧
          ∀ mark : Name → Option Name, (T₁ ts).SameHeads Level.ListEquiv
            (B.nest mark (Nesting.liftN ps₁.length (hpos.nesting (Nesting.ofArgs νs)))) (T₂ us)) ∧
        (ρ ≠ .zero → p ∉ Mode.oneOne.erased → ∃ i RΘ Rb, sig.destructorCase D d = some i ∧
          RunTelRel sig ι P N (fun m _ => levelRel sig ι m) (fun _ => .plain)
            ((Θ.substLevels hI₁.levelSubst).subst (hpos.obsSubstOf D qs ls₁ ps
              ((as₁.uniform decl.varying).withVarying bs) s)) RΘ ∧
          (∀ H a, Q' H s a → RunAbstractionRel P i ψ ς RΘ Rb
            (s.observation D qs ls₁ ps ((as₁.uniform decl.varying).withVarying bs) d ps₁) H a) ∧
          ∀ ts : Args 0 [] ps₁, SΘ ts.terms ts.terms →
            RunNestRel sig ι P nr (fun m _ => levelRel sig ι m)
              (B.nest (Nest.marks decl.names lr)
                (Nesting.liftN ps₁.length (hpos.nesting (Nesting.ofArgs τrs)))) (T₁ ts)
              (Rb ts.terms)) := by
    intro hfit hvn bs s Q' ⟨B₁, B₂, hPB, e₁, e₂, hl, hrunB⟩ d p q ς ps₁ Ξ Θ B ψ hpos
    have hhB : B₁.SameHeads Level.ListEquiv (.inst νs) B₂ :=
      Term.SameHeads.atLevels ⟨_, _, _, _, _, _, _, _, rfl, rfl, .refl _,
        InstanceArgs.SameHeads.withVarying (R := Level.ListEquiv) decl.varying νs
          ((InstanceArgs.Fits.sameHeads .refl _ _ hfit).uniform decl.varying) hvn bs bs⟩
        e₁.symm e₂.symm
    obtain ⟨lB₁, aB₁, rfl, hlB₁, haB₁⟩ := e₁.inst_inv_right
    obtain ⟨lB₂, aB₂, rfl, hlB₂, haB₂⟩ := e₂.inst_inv_right
    have hIB := hI₁.levelEquiv hlB₁.symm
    obtain ⟨_, _, _, _, _, _, _, _, e, e', -, hhB⟩ := hhB
    cases e
    cases e'
    have hSP' := hSP T hT lB₁ lB₂ hIB aB₁ aB₂ (hTn ▸ hPB)
    have hsAll := fun {d : Name} {p q ς : Grade} {ps₁ : List Parameter} {Ξ : Scope}
        {Θ : Telescope decl.levels Ξ ps₁} {B : Term decl.levels (Ξ.extend ps₁.length)}
        {ψ : ResultOwnership Grade ps₁.length} (hpos : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ) =>
      (hS hIB aB₁ s s hl ls₁ ((as₁.uniform decl.varying).withVarying bs) ls₁
        ((as₁.uniform decl.varying).withVarying bs)).pos hTrue hSP' hhB.toSubst hpos
    obtain ⟨SΘ, hΘ, hs⟩ := hsAll hpos
    refine ⟨fun ts => (B.substLevels hIB.levelSubst).subst (Subst.append (hpos.obsSubst
      (s.observation D qs ls₁ ps ((as₁.uniform decl.varying).withVarying bs)) aB₁.toSubst)
      ts.toSubst), fun us => (B.substLevels hIB.levelSubst).subst (Subst.append (hpos.obsSubst
      (s.observation D qs ls₁ ps ((as₁.uniform decl.varying).withVarying bs)) aB₂.toSubst)
      us.toSubst), SΘ, (Destructors.Pos.telRel_atLevels hd hIB hlB₁ haB₁ hpos hΘ).levelLe
        (Nat.le_max_left _ _), fun ts us hts A₁ A₂ o₁ o₂ eA₁ eA₂ eo₁ eo₂ => ?_, fun hρ hpu => ?_⟩
    · obtain ⟨hs₁, -, -, hs₃, hs₄⟩ := hs ts us hts _ _ _ _ rfl rfl eo₁ eo₂
      exact ⟨eA₁ ▸ Destructors.Pos.result_atLevels (D := D) (t := s) hIB hlB₁ haB₁ hpos ts,
        eA₂ ▸ Destructors.Pos.result_atLevels (D := D) (t := s) hIB hlB₁ haB₂ hpos us,
        hs₁.1, hs₁.2, ⟨_, hs₃⟩, hs₄⟩
    · have hκ : hI₁.sort.quality = .type := by
        cases hκ : hI₁.sort.quality with
        | type => rfl
        | prop => exact absurd (hprop h hI.toAsMany hadm hκ hpos) hpu
      obtain ⟨hin, -, -⟩ := hinst hρ hκ
      obtain ⟨hEB, hRl⟩ := hrunB hρ hκ
      obtain ⟨i, SΘr, RΘ, Rb, hi, hΘr, hRΘ, hAbs, hN⟩ := hin.observed hIB aB₁ hEB s ls₁
        ((as₁.uniform decl.varying).withVarying bs)
        (fun _ _ _ _ _ _ _ B _ hpos' hn ts us hts => by
          obtain ⟨_, hΘ', hs'⟩ := hsAll hpos'
          refine (hs' ts us ((TelRel.eqSubst_iff_plain hd hΘ' ts us).2 hts) _ _ _ _ rfl rfl rfl
            rfl).2.1 ?_
          have hrel := Term.nest_marks_rel₃ (r := fun _ _ _ => True)
            (m₁ := Nest.marks decl.names id)
            (m₂ := Nest.marks decl.names lf) (m₃ := Nest.marks decl.names lr) (fun F => by
              by_cases hF : F ∈ decl.names
              · exact .inr ⟨F, lf F, lr F, by simp only [Nest.marks, hF, ite_true, id],
                  by simp only [Nest.marks, hF, ite_true],
                  by simp only [Nest.marks, hF, ite_true], trivial⟩
              · exact .inl ⟨by simp only [Nest.marks, hF, ite_false],
                  by simp only [Nest.marks, hF, ite_false],
                  by simp only [Nest.marks, hF, ite_false]⟩)
            (Nesting.liftN_rel₃ _ (hpos'.nesting_rel₃ (Nesting.ofArgs_rel₃
              (hνs.imp fun _ _ _ _ => trivial)))) B
          exact hrel.eq_plain.1.2 (hrel.eq_plain.2.1 hn)) hpos hpu
      have hSS := TelRel.unique hd (levelRel_isPer_lt hd _) (hΘr.levelLe (Nat.le_max_right n nr)) _
        _ (hΘ.levelLe (Nat.le_max_left n nr))
      exact ⟨i, RΘ, Rb, hi, (RunTelRel.levelEquiv hd (levelRel_levelInvariant_lt hd nr) hRΘ
        (hpos.telescope_atLevels hIB hlB₁ haB₁) (fun _ => .plain)).levelLe (Nat.le_max_right _ _),
        fun H a hRa => hAbs H a (hRl H a hRa), fun ts hts => hN ts ((hSS _ _).2 hts)⟩
  -- The uses of the positions of the results of the destructors.
  have huse' : use.inner = .below := by cases use <;> first | rfl | exact absurd rfl huse
  have hobs : InstanceArgs.Fits νs as₁ → (∀ μ ∈ νs.take decl.varying, μ = .plain) →
      ∀ bs s Q', C bs s Q' → ∀ {d : Name} {p q ς : Grade} {ps₁ : List Parameter} {Ξ : Scope}
        {Θ : Telescope decl.levels Ξ ps₁} {B : Term decl.levels (Ξ.extend ps₁.length)}
        {ψ : ResultOwnership Grade ps₁.length} (hpos : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ),
      p ∉ Mode.oneOne.erased → ∃ i, sig.destructorCase D d = some i ∧
        ObservedAt sig ι P ρ N i ψ ς ((Θ.substLevels hI₁.levelSubst).subst
            (hpos.obsSubstOf D qs ls₁ ps ((as₁.uniform decl.varying).withVarying bs) s))
          (s.observation D qs ls₁ ps ((as₁.uniform decl.varying).withVarying bs) d ps₁) s Q'
          fun ts Rb => ∀ A o, A = (B.substLevels hI₁.levelSubst).subst
              (Subst.append (hpos.obsSubstOf D qs ls₁ ps
                ((as₁.uniform decl.varying).withVarying bs) s) ts.toSubst) →
            o = (s.observation D qs ls₁ ps ((as₁.uniform decl.varying).withVarying bs) d ps₁).subst
              ts.toSubst → ∃ T₁ T₂, Term.LevelEquiv T₁ A ∧ Term.LevelEquiv T₂ A ∧
            NestResultsSound sig ι (B.nest (Nest.marks decl.names lf)
              (Nesting.liftN ps₁.length (hpos.nesting (Nesting.ofArgs τs)))) T₁ o o ∧
            NestRuns sig ι P (B.nest (Nest.marks decl.names lf)
              (Nesting.liftN ps₁.length (hpos.nesting (Nesting.ofArgs τs)))) T₁ o ∧
            (∃ κ', NestPos sig ι (Sum.elim E P') .below κ'
              (B.nest (Nest.marks decl.names .inr) (Nesting.liftN ps₁.length
                (Nesting.map .inl (hpos.nesting (Nesting.ofArgs νs)))))
              (B.nest (Nest.marks decl.names .inr) (Nesting.liftN ps₁.length
                (Nesting.map .inl (hpos.nesting (Nesting.ofArgs νs))))) T₁ T₂) ∧
            (∀ mark : Name → Option Name, T₁.SameHeads Level.ListEquiv
              (B.nest mark (Nesting.liftN ps₁.length (hpos.nesting (Nesting.ofArgs νs)))) T₂) ∧
            (ρ ≠ .zero → RunNestRel sig ι P nr (fun m _ => levelRel sig ι m)
              (B.nest (Nest.marks decl.names lr)
                (Nesting.liftN ps₁.length (hpos.nesting (Nesting.ofArgs τrs)))) T₁ Rb) := by
    intro hfit hvn bs s Q' hC d p q ς ps₁ Ξ Θ B ψ hpos hpu
    obtain ⟨T₁, T₂, SΘ, hΘ, hs, hrun⟩ := hstat hfit hvn bs s Q' hC hpos
    obtain ⟨i, Rb, hi, hrun⟩ : ∃ i Rb, sig.destructorCase D d = some i ∧
        (ρ ≠ .zero → ∃ RΘ, RunTelRel sig ι P N (fun m _ => levelRel sig ι m) (fun _ => .plain)
            ((Θ.substLevels hI₁.levelSubst).subst (hpos.obsSubstOf D qs ls₁ ps
              ((as₁.uniform decl.varying).withVarying bs) s)) RΘ ∧
          (∀ H a, Q' H s a → RunAbstractionRel P i ψ ς RΘ Rb
            (s.observation D qs ls₁ ps ((as₁.uniform decl.varying).withVarying bs) d ps₁) H a) ∧
          ∀ ts : Args 0 [] ps₁, SΘ ts.terms ts.terms →
            RunNestRel sig ι P nr (fun m _ => levelRel sig ι m)
              (B.nest (Nest.marks decl.names lr)
                (Nesting.liftN ps₁.length (hpos.nesting (Nesting.ofArgs τrs)))) (T₁ ts)
              (Rb ts.terms)) := by
      by_cases hρ : ρ = .zero
      · obtain ⟨i, hi⟩ := hTn ▸ Signature.destructorCase_of_mem hdecl hT hpos.mem
        exact ⟨i, fun _ _ _ _ => False, hi, fun h => absurd hρ h⟩
      · obtain ⟨i, RΘ, Rb, hi, h⟩ := hrun hρ hpu
        exact ⟨i, Rb, hi, fun _ => ⟨RΘ, h⟩⟩
    refine ⟨i, hi, SΘ, Rb, hΘ, fun hρ => have ⟨RΘ, h₁, h₂, _⟩ := hrun hρ; ⟨RΘ, h₁, h₂⟩,
      fun ts hts A o eA eo => ?_⟩
    obtain ⟨h₁, h₂, hs₁, hs₂, hs₃, hs₄⟩ := hs ts ts hts _ _ _ _ eA eA eo eo
    exact ⟨_, _, h₁, h₂, hs₁, hs₂ rfl, huse' ▸ hs₃, hs₄, fun hρ =>
      have ⟨_, _, _, h⟩ := hrun hρ; h ts hts⟩
  -- The results where no position is resumed.
  have hunres : (Nest.inst νs).lifted f = .plain → ∀ {m : Nat} {g : TargetRen m m₀} {O : Target m}
      (Ev : List Nat → Prop), (∀ E, Ev E →
        (∀ x : Fin m₀, ∃ y : Fin m, g x = some y ∧ E[(y : Nat)]? = E₀[(x : Nat)]?) ∧
        (¬ (T.body hI₁.inst).Plain decl.names → ∃ c₀ E', E = c₀ :: E' ∧ ∀ c, Ev (c :: E') ∧
          ∀ (Q : RunRel) (t : Term 0 []) (H : Heap) (π : Multiplicity) (a : Nat),
            H[c]? = some (.cell π a) → Q.Monotone → Q H t a → O.RunsTo P Q t (c :: E') H)) →
      ∀ E', Ev E' → NestedRunsFrom sig ι P v ρ₁ φ block ρ ϱ Ns₀ Hb g E' O (.inst νs)
        (.inst D qs ls₁ ps as₁) t Q := by
    intro hfp m g O Ev hEv E' hE' hfit e A'' mr ms hres
    obtain ⟨_, _, _, _, _, _, _, _, -, -, hvn, -⟩ := hres.inst_inv hd h
    have hfit' : InstanceArgs.Fits νs as₁ := by
      obtain ⟨_, _, _, _, _, _, heq, hfit⟩ := id hfit
      cases heq
      exact hfit
    have hνs' := ResultRunsLeaf.unresumed_args hfp hνs
    have hop' := hop.unresumed hfp
    have key := NestedRunsAt.inst_coind (n := N) he hr hb₁
      (fun F hF => hop'.other F hF rfl) h hI₁
      (as := as₁.uniform decl.varying) hadm hpre hD C
      (fun bs s Q' hC d p q ς ps₁ Ξ Θ B ψ hpos hpu => by
        obtain ⟨i, hi, SΘ, Rb, hΘ, hRΘ, hW⟩ := hobs hfit' hvn bs s Q' hC hpos hpu
        refine ⟨i, hi, SΘ, Rb, hΘ, hRΘ, fun ts hts A o eA eo => ?_⟩
        obtain ⟨T₁, T₂, h₁, h₂, hs₁, hs₂, ⟨_, hs₃⟩, hs₄, hs₅⟩ := hW ts hts A o eA eo
        refine ⟨fun hB => ?_, fun hne hvq => ⟨?_, ?_⟩⟩
        · rw [Term.nest_marks_of_blockNest decl.names lf (fun _ _ => rfl) _ B hB] at hs₂
          rw [Term.nest_marks_of_blockNest decl.names lr (fun _ _ => rfl) _ B hB] at hs₅
          rw [← Nesting.map_liftN] at hs₃
          have hopB := hop'.of_holds (ν' := B.nest (fun _ => none)
              (Nesting.liftN ps₁.length (hpos.nesting (Nesting.ofArgs νs)))) fun F hF => by
            rcases hpos.holds_nest_args hF with ⟨_, h⟩ | ⟨_, hν, h⟩
            · exact nomatch h
            · exact .inst hν h
          exact fun {_} => (hs₂.apply hE hb₁ hb₁ hr (.unresumed hτ.results) (a := nofun)
            ResumeAction.closed_empty (Rs := nofun) (Y := nofun)
            (Term.nest_rel₃ (Nesting.liftN_rel₃ _ (hpos.nesting_rel₃ (Nesting.ofArgs_rel₃ hνs'))) B)
            hopB ((hs₃.of_blockNest_plain hB).levelEquiv hd hE (.refl _) (.refl _)
              (h₂.trans h₁.symm))
            nofun hs₅
            A h₁).1 rfl (Nest.lifted_none _)
        · exact NestedResultOracle.of_sound hE (hνs'.left fun _ _ _ h => h.sound rfl) hDn hlf hpos
            (hD.holdsOnly.pos hpos) hne hvq (fun _ _ _ _ _ _ _ _ _ _ => trivial) hs₁ hs₃ hs₄ h₁ h₂
        · have hκ : ρ ≠ .zero → hI₁.sort.quality = .type := fun _ => by
            cases hκ : hI₁.sort.quality with
            | type => rfl
            | prop => exact absurd (hprop h hI.toAsMany hadm hκ hpos) hpu
          refine NestedRunOracle.of_runs hd hE hr hνs' hop' hDn hlf
            (fun hρ => (hinst hρ (hκ hρ)).1.position) hpos (hD.holdsOnly.pos hpos) hne hvq
            (fun B₁ B₂ A s Q hP h₁ h₂ hl hQ => ⟨fun hρ => hQ hρ ▸
              (hinst hρ (hκ hρ)).1.position.mono _, fun hex {_ _ _ _ _} cs e => ?_⟩)
            hs₂ hs₃ hs₅ h₁ h₂
          obtain ⟨_, _, h₁', h₂'⟩ := hu (fun hpl => hne (hpl.pos hpos)) D _ _ hP
          refine ⟨_, _, hP, h₁'.withVarying_of_inst (e ▸ h₁), h₂'.withVarying_of_inst (e ▸ h₂), hl,
            fun hρ hκ' => ?_⟩
          cases hQ hρ
          obtain ⟨H, a, ha⟩ := hex hρ
          exact ⟨(hinst hρ hκ').1.holds _ _ _ _ ha, fun _ _ h => h⟩) Ev hEv hC₀ hE'
    rw [InstanceArgs.withVarying_split] at key
    exact key hfit e A'' mr ms hres
  refine ⟨fun hu hfp m g E' O hE' => ?_, fun _ hfp c => ?_, fun hu hf hvq => ?_⟩
  · exact hunres hfp (· = E') (fun _ hE => by
      subst hE
      exact ⟨hE', fun hn => absurd (hpl hu) hn⟩) E' rfl
  · exact hunres hfp (fun E => ∃ c, E = c :: E₀) (fun _ ⟨_, hE⟩ => hE ▸
      ⟨fun x => ⟨x.addNat 1, rfl, List.getElem?_cons_succ⟩, fun _ => ⟨_, E₀, rfl, fun c' =>
        ⟨⟨c', rfl⟩, fun _ _ _ _ _ hca hQm hQ => Target.RunsTo.var_zero hQm hca hQ⟩⟩⟩) _ ⟨c, rfl⟩
  -- The results that the lifting of an outer type resumes.
  subst hu
  have hpl := hpl rfl
  intro hfit e A'' mr ms hres
  obtain ⟨_, _, _, _, _, _, _, _, -, -, hvn, -⟩ := hres.inst_inv hd h
  have hfit' : InstanceArgs.Fits νs as₁ := by
    obtain ⟨_, _, _, _, _, _, heq, hfit⟩ := id hfit
    cases heq
    exact hfit
  have hνB := fun {d : Name} {p q ς : Grade} {ps₁ : List Parameter} {Ξ : Scope}
      {Θ : Telescope decl.levels Ξ ps₁} {B : Term decl.levels (Ξ.extend ps₁.length)}
      {ψ : ResultOwnership Grade ps₁.length} (hpos : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ) =>
    Term.nest_rel₃ (Nesting.liftN_rel₃ ps₁.length (hpos.nesting_rel₃ (Nesting.ofArgs_rel₃ hνs))) B
  have hopB := fun {d : Name} {p q ς : Grade} {ps₁ : List Parameter} {Ξ : Scope}
      {Θ : Telescope decl.levels Ξ ps₁} {B : Term decl.levels (Ξ.extend ps₁.length)}
      {ψ : ResultOwnership Grade ps₁.length} (hpos : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ) =>
    hop.of_holds (ν' := B.nest (fun _ => none)
      (Nesting.liftN ps₁.length (hpos.nesting (Nesting.ofArgs νs)))) fun F hF => by
        rcases hpos.holds_nest_args hF with ⟨_, h⟩ | ⟨_, hν, h⟩
        · exact nomatch h
        · exact .inst hν h
  have key := NestedResumesAt.inst (n := N) hd he.order hr hvq hb h hI₁ hpl
    (as := as₁.uniform decl.varying) hadm hτ hop ha hf
    (fun d p q ς ps₁ Ξ Θ B ψ hpos => by
      obtain ⟨T₁, T₂, SΘ, hΘ, hs, -⟩ := hstat hfit' hvn _ t Q hC₀ hpos
      refine ⟨SΘ, hΘ, fun ts us hts νB eν hfB => ?_⟩
      subst eν
      obtain ⟨h₁, h₂, hs₁, -, ⟨_, hs₃⟩, hs₄⟩ := hs ts us hts _ _ _ _ rfl rfl rfl rfl
      have hB := hpl.pos hpos
      rw [Term.nest_marks_of_blockNest decl.names lf (fun _ _ => rfl) _ B hB] at hs₁
      rw [← Nesting.map_liftN] at hs₃
      exact hs₁.equal hE hτ.results
        (((hνB hpos).of_lifted (r' := fun D x _ => ResultLeaf sig ι v ρ₁ ρ₁ φ φ E D x)
          (fun _ _ _ h hf => h.sound hf) hfB).left (r' := ResultLeaf sig ι v ρ₁ ρ₁ φ φ E)
            fun _ _ _ h => h)
        (hs₃.of_blockNest_plain hB) nofun (hs₄ _) h₁ h₂)
    (fun Z hZ Xs X d p q ς ps₁ Ξ Θ B ψ hpos hpu => by
      obtain ⟨i, hi, SΘ, Rb, hΘ, hRΘ, hW⟩ := hobs hfit' hvn _ t Q hC₀ hpos hpu
      refine ⟨i, hi, SΘ, Rb, hΘ, hRΘ, fun ts hts νB eν => ?_⟩
      subst eν
      obtain ⟨T₁, T₂, h₁, h₂, -, hs₂, ⟨_, hs₃⟩, -, hs₅⟩ := hW ts hts _ _ rfl rfl
      have hB := hpl.pos hpos
      rw [Term.nest_marks_of_blockNest decl.names lf (fun _ _ => rfl) _ B hB] at hs₂
      rw [Term.nest_marks_of_blockNest decl.names lr (fun _ _ => rfl) _ B hB] at hs₅
      rw [← Nesting.map_liftN] at hs₃
      have := hs₂.apply hE hb₁ hb hr (hτ.map (.inl (β := Name))) (ResumeAction.closed_sum ha hZ)
        ((hνB hpos).imp fun _ _ _ h => h.sum Z Xs X) ((hopB hpos).map _)
        ((hs₃.of_blockNest_plain hB).levelEquiv hd hE (.refl _) (.refl _) (h₂.trans h₁.symm))
        nofun hs₅ _ h₁
      exact ⟨fun hf {_} => this.1 rfl (by rw [Nest.lifted_map, hf]; rfl),
        fun hf => this.2.2 rfl (by rwa [Nest.lifted_map, ne_eq, Nest.map_eq_plain]) hvq⟩)
    (bs := as₁.varying decl.varying)
  rw [InstanceArgs.withVarying_split] at key
  exact key hfit e A'' mr ms hres

/-! ## Recursive Results of a Field -/

theorem NestRuns.plain {A t : Term 0 []} : NestRuns sig ι P .plain A t := by
  refine ⟨?_⟩
  intro v E hE ρ₁ τ₁ φ block hb₁ hb ρ ϱ m₀ Ns₀ E₀ Hb hr β f hτ a ha Rs Y m₁ E₁ Ps ν τr hν
  cases hν
  intro _ _ _ _ _ _ _ _ _ _
  have h : ∀ {m : Nat} (g : TargetRen m m₀) (E : List Nat) (O : Target m) (A' : Term 0 [])
      (Q : RunRel), NestedRunsFrom sig ι P v ρ₁ φ block ρ ϱ Ns₀ Hb g E O .plain A' t Q :=
    fun _ _ _ _ _ _ _ _ _ _ _ hL => (hL.not_unlifted rfl
      (Term.unlifted_of_motive_eq_none (by intro _ x; exact nomatch x) _)).elim
  exact ⟨fun _ _ _ g E O _ => h g E O _ _, fun _ _ _ => h _ _ _ _ _, fun _ hf => absurd rfl hf⟩

theorem NestRuns.direct {x : NestLeaf} {A t : Term 0 []} (hx : LeafCongr sig ι x)
    (ht : x A t t) : NestRuns sig ι P (.direct x) A t := by
  refine ⟨?_⟩
  intro v E hE ρ₁ τ₁ φ block hb₁ hb ρ ϱ m₀ Ns₀ E₀ Hb hr β f hτ a ha Rs Y m₁ E₁ Ps ν τr hν hop use
    _ hP huse n Q hQ A' hA'
  cases hν with
  | direct hr =>
    rename_i D y
    cases hP with
    | direct hE' =>
      have hQy : ρ ≠ .zero → Q = y A' := fun hρ => by
        cases hQ hρ with
        | direct => exact (hr.position hρ).levels _ _ hA'
      obtain ⟨h₁, h₂⟩ := hr.runs A' (hE _ _ _ _ _ hE' hA' hA') t (hx.2 _ _ hA' ▸ ht) Q hQy
      have hf : (Nest.direct D).lifted f = .plain → f D = none := fun hf => by
        rw [Nest.lifted] at hf
        cases hD : f D with
        | none => rfl
        | some _ => rw [hD] at hf; exact nomatch hf
      refine ⟨fun _ h => h₁ (hf h), fun _ h c => NestedRunsAt.field (h₁ (hf h)) c,
        fun _ h _ => h₂ fun hn => h ?_⟩
      rw [Nest.lifted, hn]
      rfl

/-- An instance of a data type, whose nesting is that of an instance, has no recursive result. -/
theorem NestRuns.data (hd : sig.Distinct) {decl : TypeDeclaration} {D : Name}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} (h : sig.HasDataType D decl T)
    {qs : List Quality} {ls : List (Level 0)} {ps : List Grade} {as : InstanceArgs 0 [] decl.scope}
    {τs : List (Nest NestLeaf)} {t : Term 0 []} :
    NestRuns sig ι P (.inst τs) (.inst D qs ls ps as) t := by
  refine ⟨?_⟩
  intro v E hE ρ₁ τ₁ φ block hb₁ hb ρ ϱ m₀ Ns₀ E₀ Hb hr β f hτ a ha Rs Y m₁ E₁ Ps ν τr hν hop use
    _ hP huse n Q hQ A' hA'
  cases hν with
  | inst _ =>
  obtain ⟨_, _, rfl, -, -⟩ := hA'.symm.inst_inv_right
  have hno : ∀ {ns : List (Nest Name)} {ls' : List (Level 0)} {as' : InstanceArgs 0 [] decl.scope}
      {e : Term 0 []},
      ¬ Term.NestedResult sig v ρ₁ φ (.inst ns) (.inst D qs ls' ps as') t e := fun he => by
    generalize hA : Term.inst D qs _ ps _ = A at he
    cases he with
    | inst h' => exact (hd.inst_data_codata h h' hA).elim
  exact ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ he => (hno he).elim,
    fun _ _ _ _ _ _ _ _ he => (hno he).elim,
    fun _ _ _ _ _ _ _ _ he => (hno he).elim⟩

theorem NestRuns.induction (he : LiftingPremises sig ι) (hprop : sig.ErasesPropDestructors) :
    ResultsInduction sig ι fun τ A t₁ t₂ =>
      NestResultsSound sig ι τ A t₁ t₂ ∧ (t₁ = t₂ → NestRuns sig ι P τ A t₁) where
  plain := ⟨.plain, fun _ => .plain⟩
  direct hx ht := ⟨.direct hx ht, fun e => by subst e; exact .direct hx ht⟩
  codata := by
    intro _ _ _ _ h _ _ _ hI hadm _ _ _ hlf hS _ _ ht
    refine ⟨.codata he h hI hadm hlf (fun hI' as' t₁ t₂ hl l₁ a₁ l₂ a₂ =>
      (hS hI' as' t₁ t₂ hl l₁ a₁ l₂ a₂).imp fun _ _ _ _ h => h.1) ht, fun e => ?_⟩
    subst e
    exact .codata he hprop h hI hadm hlf hS ht
  data h := ⟨(NestResultsSound.induction he).data h, fun _ => .data he.distinct h⟩

/-- The recursive result of a nested field at the top of its nesting, on the variable `0` of the
branches, which holds the address of its term when run time uses the recursor and the factor of the
shape: the equality of the field, whose graph `hF` gives, relates its term `t` to itself, and the
relation of run time of the field, `Q`, relates `t` to the address. -/
theorem RunsAs.nested (he : LiftingPremises sig ι) (hprop : sig.ErasesPropDestructors)
    {v : Lifting.Variables} {ρ₁ : Lifting 0 [] []} {φ : BlockResults 0 []}
    {block : Name → Option Shape.Motive} {ρ ϱ : Multiplicity} {m₀ : Nat} {Ns₀ : TargetBranches m₀}
    {E₀ : List Nat} {Hb : Heap} (hr : ρ ≠ .zero → v.recursion ∉ Mode.oneOne.erased)
    (hb : ρ₁.BlockShapes block) (hρ : ρ₁.SameBlockResults ρ₁)
    (hbn : ∀ E m, block E = some m → (Shape.Motive.next m).isOpen = false)
    {E : IndexRel (Term 0 [])}
    (hE : ∀ D A₁ A₂ A₁' A₂', E D A₁ A₂ → Term.LevelEquiv A₁ A₁' → Term.LevelEquiv A₂ A₂' →
      E D A₁' A₂')
    {ν : Nest Name} {τ : Nest NestLeaf} {τr : Nest RunNestLeaf} {A t : Term 0 []} {n : Nat}
    {s : Quality} {F : TermRel} (hF : NestRel sig ι n (fun m _ => levelRel sig ι m) s τ A F)
    (hτ : Nest.All (fun x => LeafCongr sig ι x) τ) (ht : F t t) {n' : Nat} {Q : RunRel}
    (hQ : ρ ≠ .zero → RunNestRel sig ι P n' (fun m _ => levelRel sig ι m) τr A Q)
    (hν : Nest.Rel₃ (ResultRunsLeaf sig ι P v ρ₁ ρ₁ φ block ρ ϱ Ns₀ E₀ Hb E
      (fun _ => (none : Option Empty)) nofun nofun nofun (m₁ := 0) [] .nil) ν τ τr)
    {κ : Universe 0} (hP : NestPos sig ι E .field κ ν ν A A) (hfit : A.Fits ν)
    {e A' : Term 0 []} {mr : Lifting.Result 0} (hres : Term.NestedResult sig v ρ₁ φ ν A t e)
    (hL : Term.Lifts sig v ρ₁ ν t A A' mr) {σ : Shape} {top : Bool} {π χ : Grade}
    (hsh : A.shape v (Signature.shapes v .oneOne Grade.run sig) block Nesting.plain ν =
      some ⟨.lifting top σ, π, χ⟩)
    (hrun : ∃ vA R', Computesι sig ι A' vA ∧ HasRun sig ι P vA R') (hval : ValidTerm₀ sig ι e A')
    {c : Nat} {H : Heap} (hHb : Hb.Extends H)
    (hc : ρ ≠ .zero → π.run ≠ .zero → ∃ π' a, H[c]? = some (.cell π' a) ∧ Q H t a)
    (ϖ : Multiplicity) (H₁ : Heap) (hH₁ : H.Extends H₁) :
    ∃ w H₂ tr, Eval P ϖ H₁ (c :: E₀) (Target.nested ρ ϱ σ Ns₀) w H₂ tr ∧ H₁.Extends H₂ ∧
      RunsAs sig ι P H₂ e w A' := by
  obtain rfl := Term.shape_top hbn hsh
  have hn := (NestRel.induction he.distinct
    (NestRuns.induction (P := P) he hprop) hF hτ t t ht).2 rfl
  exact ((hn.apply hE hb hb hr (.unresumed hρ) (a := nofun) ResumeAction.closed_empty hν
    ⟨fun _ _ h => absurd rfl h, fun D _ _ => hbn D⟩ hP nofun hQ A (.refl _)).2.1 rfl
    (Nest.lifted_none _) c) hfit e A' mr _ hres hL hsh hrun hval H hHb (fun hρ' hπ => by
      obtain ⟨π', a, hca, hQa⟩ := hc hρ' hπ
      exact Target.RunsTo.var_zero (levelRel_runNest_mono he.distinct (hQ hρ')
        (hν.last fun _ _ _ h => (h.position hρ').mono)) hca hQa) ϖ H₁ hH₁

end

end Sic.Core
