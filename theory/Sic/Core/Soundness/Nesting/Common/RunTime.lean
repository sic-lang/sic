module

public import Sic.Core.Soundness.Nesting.Common.Equality
public import Sic.Core.Soundness.Nesting.RunTime
import Sic.Core.Meaning.Equality.Nesting
import Sic.Core.Meaning.Judgments
import Sic.Core.Meaning.Levels
import Sic.Core.Meaning.Levels.Results
import Sic.Core.Meaning.RunTime.Monotonicity
import Sic.Core.Meaning.RunTime.Nesting
import Sic.Core.Meaning.Uniqueness
import Sic.Core.Soundness.DeclaredTypes
import Sic.Core.Soundness.Nesting.Positions
import Sic.Core.Soundness.Substitution
import Sic.Core.Substitution.Nesting
import Sic.Core.Syntax.Signature

/-!
# Common Relation of Run Time of the Nested Types

This module states that two closed types that `held` relates have, in each program, one common
relation of run time of their terms, in the graph of the nestings of run time of annex 21 of RFC
36, whatever the relations given at the positions, which are the same at the types that `held`
relates at them, and in the graph of the types when it relates the types of each position too.
The graph of the types gives the terms of an instance of a declared type a relation of run time that
reads their equality, so that two types without position have the same one when they also have the
same equality.

ADE have no declared types, and no nesting.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

section

variable {sig : Signature} {ι : Interpretation} {𝒫 : Program}

/-- Two types have the same equality of their terms and, in the program `𝒫`, the same relation of
run time of their terms in the graph of each sort of which both are canonical types. -/
def SameRunTime (sig : Signature) (ι : Interpretation) (𝒫 : Program) (B₁ B₂ : Term 0 []) : Prop :=
  SameEquality sig ι B₁ B₂ ∧ ∀ q k, B₁.IsTypeOfSort sig q k → B₂.IsTypeOfSort sig q k →
    ∃ R, RunFieldRel sig ι 𝒫 k (fun m _ => levelRel sig ι m) B₁ R ∧
      RunFieldRel sig ι 𝒫 k (fun m _ => levelRel sig ι m) B₂ R

theorem SameRunTime.runNestRel {B₁ B₂ : Term 0 []} (h : SameRunTime sig ι 𝒫 B₁ B₂) {q : Quality}
    {k n : Nat} (h₁ : B₁.IsTypeOfSort sig q k) (h₂ : B₂.IsTypeOfSort sig q k) (hn : k ≤ n) :
    ∃ R, RunNestRel sig ι 𝒫 n (fun m _ => levelRel sig ι m) .plain B₁ R ∧
      RunNestRel sig ι 𝒫 n (fun m _ => levelRel sig ι m) .plain B₂ R := by
  obtain ⟨R, hR₁, hR₂⟩ := h.2 q k h₁ h₂
  exact ⟨R, .plain h₁.computes (hR₁.levelLe hn), .plain h₂.computes (hR₂.levelLe hn)⟩

/-- Two types equal in a sort have the same relation of run time of their terms. -/
theorem ValidEqTerm₀.sameRunTime (𝒫 : Program) {B₁ B₂ : Term 0 []} {κ : Universe 0}
    (h : ValidEqTerm₀ sig ι B₁ B₂ (.sort κ)) : SameRunTime sig ι 𝒫 B₁ B₂ := by
  refine ⟨h.sameEquality, fun q k h₁ h₂ => ?_⟩
  have hd := h.1.1
  obtain ⟨w₁, w₂, R, hw₁, hw₂, hR₁, hR₂⟩ := h.runFieldRel 𝒫 (Nat.le_refl _)
  obtain ⟨w₁', hw₁', hk₁⟩ := h.isTypeOfSort_exact
  cases Computesι.det hd h₁.computes hw₁
  cases Computesι.det hd h₂.computes hw₂
  cases Computesι.det hd h₁.computes hw₁'
  obtain ⟨rfl, rfl⟩ := h₁.unique hd hk₁
  exact ⟨R, hR₁, hR₂⟩

/-! ## Destructors -/

/-- The graph of run time reads a destructor whose result has no position left with the same
relation on both sides, with the destructors after it, which do not depend on it. -/
theorem RunNestDesRel.of_dropped_head (hd : sig.Distinct) {n : Nat} {κ : Universe 0}
    (hn : κ.level.closedValue ≤ n) {m₁ m₂ : Name → Option RunNestLeaf} {Γ : Scope} {d : Name}
    {ns : List Name} {ps : List Parameter} {p q ς : Grade} {Θ : Telescope 0 Γ ps}
    {κs : List (Universe 0)}
    {B : Term 0 (Γ.extend ps.length)} {κ₁ : Universe 0} {ψ : ResultOwnership Grade ps.length}
    {ds : Destructors 0 (.secondOrder ps ψ :: Γ) ns} {ν₁ ν₂ : Nesting RunNestLeaf Γ}
    {θ₁ θ₂ : Subst 0 [] Γ}
    (hν₁ : B.nest m₁ (Nesting.liftN ps.length @ν₁) = .plain)
    (hν₂ : B.nest m₂ (Nesting.liftN ps.length @ν₂) = .plain)
    (hΘ : ValidEqTelescope₀ sig ι ⟨.type, κ.level⟩ (Θ.subst θ₁) (Θ.subst θ₂))
    (hB : ∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append (Θ.subst θ₁)) τ₁ τ₂ →
      NestReads sig ι n κ₁.quality .plain .plain (B.subst (Subst.append θ₁ τ₁))
        (B.subst (Subst.append θ₂ τ₂)))
    (hBR : ∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append (Θ.subst θ₁)) τ₁ τ₂ →
      RunNestReads sig ι 𝒫 n .plain .plain (B.subst (Subst.append θ₁ τ₁))
        (B.subst (Subst.append θ₂ τ₂)))
    (hq : ∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append (Θ.subst θ₁)) τ₁ τ₂ →
      (∀ v, Computesι sig ι (B.subst (Subst.append θ₁ τ₁)) v →
          v.IsTypeOfSort sig κ₁.quality κ₁.level.closedValue) ∧
        ∀ v, Computesι sig ι (B.subst (Subst.append θ₂ τ₂)) v →
          v.IsTypeOfSort sig κ₁.quality κ₁.level.closedValue)
    {D : Name} {i : Nat} (hi : sig.destructorCase D d = some i)
    (hds : ∀ f₁ f₂, ∃ S,
      RunNestDesRel sig ι 𝒫 n (fun m _ => levelRel sig ι m) D m₁
        (Nesting.lift (e := .secondOrder ps ψ) @ν₁) ds (Subst.snoc (e := .secondOrder ps ψ) θ₁ f₁)
        S ∧
      RunNestDesRel sig ι 𝒫 n (fun m _ => levelRel sig ι m) D m₂
        (Nesting.lift (e := .secondOrder ps ψ) @ν₂) ds (Subst.snoc (e := .secondOrder ps ψ) θ₂ f₂)
        S) :
    ∃ S, RunNestDesRel sig ι 𝒫 n (fun m _ => levelRel sig ι m) D m₁ @ν₁
        (.cons (d := d) p q ς Θ κs B κ₁ ψ ds) @θ₁ S ∧
      RunNestDesRel sig ι 𝒫 n (fun m _ => levelRel sig ι m) D m₂ @ν₂
        (.cons (d := d) p q ς Θ κs B κ₁ ψ ds) @θ₂ S := by
  have ihm := levelRel_isPer_lt (ι := ι) hd n
  have ih : ∀ m, m < n → RunLevelRel.Unique ((levelRel sig ι m).run 𝒫) :=
    levelRel_run_unique_lt hd _
  obtain ⟨SΘ, hT₁, hT₂⟩ := hΘ.telRel hd
  have hT := TelRel.eqSubst_iff_plain hd hT₁
  obtain ⟨RΘ, hRT₁, hRT₂⟩ := hΘ.runTelRel hd 𝒫 rfl
  obtain ⟨hF₁, hF₂, -⟩ := NestRel.atArgs_head hd hT₁ .plain .plain hB
  obtain ⟨hR₁, hR₂⟩ := RunNestRel.atArgs_head hd 𝒫 hT₁ .plain .plain hBR
  let f₀ : Term 0 (Scope.extend [] ps.length) := .sort ⟨.type, .zero⟩
  obtain ⟨G, h₀₁, h₀₂⟩ := hds f₀ f₀
  refine ⟨_, .cons hi hν₁ (hT₁.levelLe hn) (hRT₁.levelLe hn) _ _ hF₁ hR₁ (fun _ => G)
      (fun f _ => ?_) (fun _ _ _ _ _ _ => .rfl)
      fun ts hts v hv => ⟨_, (hq _ _ ((hT ts ts).1 hts)).1 v hv⟩,
    .cons hi hν₂ (hT₂.levelLe hn) (hRT₂.levelLe hn) _ _ hF₂ hR₂ (fun _ => G)
      (fun f _ => ?_) (fun _ _ _ _ _ _ => .rfl)
      fun ts hts v hv => ⟨_, (hq _ _ ((hT ts ts).1 hts)).2 v hv⟩⟩
  · obtain ⟨S, h₁, h₂⟩ := hds f f₀
    have hSG : S = G := Math.Rel₃.ext_of_iff (RunNestDesRel.unique hd ihm ih h₂ _ h₀₂)
    exact hSG ▸ h₁
  · obtain ⟨S, h₁, h₂⟩ := hds f₀ f
    have hSG : S = G := Math.Rel₃.ext_of_iff (RunNestDesRel.unique hd ihm ih h₁ _ h₀₁)
    exact hSG ▸ h₂

/-! ## Types Without Position

The graph of the types gives the terms of an instance of a declared type the relation of its block
at the terms that its equality relates to themselves, and those of a proposition no relation. -/

/-- The relation of run time that the graph of the types gives an instance of a declared type of a
universe of types is `R` at the terms that the equality of the instance relates to themselves. -/
theorem RunNestRel.of_univRel (hd : sig.Distinct) {n k : Nat} {s : Quality} {A : Term 0 []}
    {F : TermRel} {R : RunRel} (hF : NestRel sig ι n (fun m _ => levelRel sig ι m) s .plain A F)
    (hA : A.IsTypeOfSort sig .type k) (hk : k ≤ n)
    (h : ∀ F', UnivRel sig ι k (fun m _ => levelRel sig ι m) A F' →
      RunUnivRel sig ι 𝒫 k (fun m _ => levelRel sig ι m) A fun H t a => F' t t ∧ R H t a) :
    RunNestRel sig ι 𝒫 n (fun m _ => levelRel sig ι m) .plain A fun H t a =>
      F t t ∧ R.computed sig ι H t a := by
  cases hF with | plain hw hF =>
  cases Computesι.det hd hA.computes hw
  have key : ∃ F', UnivRel sig ι k (fun m _ => levelRel sig ι m) A F' ∧
      F = F'.computed sig ι := by
    cases hF with
    | univ _ hu =>
      obtain ⟨-, rfl⟩ := hA.unique hd hu.isTypeOfSort
      exact ⟨_, hu, rfl⟩
    | univBelow _ m _ hu =>
      have hu := levelRel_univ_iff.1 hu
      obtain ⟨-, rfl⟩ := hA.unique hd hu.isTypeOfSort
      exact ⟨_, hu, rfl⟩
    | prop hp => exact nomatch (hA.unique hd hp.isTypeOfSort).1
    | propBelow m _ hp => exact nomatch (hA.unique hd (levelRel_prop_iff.1 hp).isTypeOfSort).1
  obtain ⟨F', hu, rfl⟩ := key
  have e : (fun H t a => F'.computed sig ι t t ∧ R.computed sig ι H t a) =
      RunRel.computed sig ι fun H t a => F' t t ∧ R H t a :=
    funext fun H => funext fun t => funext fun a => propext
      ⟨fun ⟨⟨v, w, hv, hw, hF⟩, v', hv', hR⟩ => by
        cases Computesι.det hd hv hw
        cases Computesι.det hd hv hv'
        exact ⟨v, hv, hF, hR⟩,
      fun ⟨v, hv, hF, hR⟩ => ⟨⟨v, v, hv, hv, hF⟩, v, hv, hR⟩⟩
  rw [e]
  exact .plain hA.computes (.levelLe hk (.univ (h F' hu)))

/-- The graph of the types gives the terms of a proposition, which are erased, no relation of run
time. -/
theorem RunNestRel.of_propRel (hd : sig.Distinct) {n k : Nat} {s : Quality} {A : Term 0 []}
    {F : TermRel} (hF : NestRel sig ι n (fun m _ => levelRel sig ι m) s .plain A F)
    (hA : A.IsTypeOfSort sig .prop k) :
    RunNestRel sig ι 𝒫 n (fun m _ => levelRel sig ι m) .plain A fun _ _ _ => True := by
  cases hF with | plain hw hF =>
  cases Computesι.det hd hA.computes hw
  refine .plain hA.computes ?_
  cases hF with
  | univ _ hu => exact nomatch (hA.unique hd hu.isTypeOfSort).1
  | univBelow _ m _ hu => exact nomatch (hA.unique hd (levelRel_univ_iff.1 hu).isTypeOfSort).1
  | prop hp => exact .prop hp
  | propBelow m hm hp => exact .propBelow m hm hp

/-! ## Instances of a Block

The graph of the nestings of run time reads two instances of a declared type with the same relation
when it reads the parts of the types of its block, the destructors or the fields, with the same
relation at the pairs of a family, whatever the family given at the positions of the block. -/

theorem RunBlockFamily.commonLeaves : Family.CommonLeaves (RunBlockFamily.leaf sig ι) where
  levelInvariant X D _ _ h := RunBlockFamily.leaf_levelEquiv X D h
  congr _ _ _ B₁ B₂ h := funext fun H => funext fun t => funext fun a => propext
    ⟨fun hx B₂' e₂ => (RunRel.computed_congr
        (fun H v a => h B₁ B₂' (Term.LevelEquiv.refl _) e₂ (H, v, a)) H t a).1
      (hx B₁ (Term.LevelEquiv.refl _)),
    fun hx B₁' e₁ => (RunRel.computed_congr
        (fun H v a => h B₁' B₂ e₁ (Term.LevelEquiv.refl _) (H, v, a)) H t a).2
      (hx B₂ (Term.LevelEquiv.refl _))⟩

section

variable {decl : TypeDeclaration} {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
  {P : Name → Term 0 [] → Term 0 [] → Prop} {α β : Type}
  {E : α → Term 0 [] → Term 0 [] → Prop} {p : α → Prop} {r : α → RunNestLeaf → RunNestLeaf → Prop}
  {νs : List (Nest α)}

/-! ### Codata Types -/

/-- The graph of run time reads the destructors of the codata type `T` of a block at its instance
`B` with the relation `S`, where `v` gives the nestings of the arguments and the family `X` the
relations at the positions of the block. -/
def TypeDeclaration.RunReadsDestructors (sig : Signature) (ι : Interpretation) (𝒫 : Program)
    (hI : decl.AsMany qs ls ps) (v : List (Nest RunNestLeaf)) (X : RunBlockFamily)
    (T : CodataType decl.sorts decl.grades decl.levels decl.scope) (B : Term 0 [])
    (S : RunObsRel) : Prop :=
  ∃ (l : List (Level 0)) (hI' : decl.AsMany qs l ps) (as : InstanceArgs 0 [] decl.scope),
    B = .inst T.name qs l ps as ∧
    RunNestDesRel sig ι 𝒫 hI.sort.level.closedValue (fun m _ => levelRel sig ι m) T.name
      (Nest.marks decl.names (X.leaf sig ι)) (Nesting.ofArgs v)
      ((T.body hI.inst).substLevels hI'.levelSubst) as.toSubst S

theorem TypeDeclaration.RunReadsDestructors.unique (hd : sig.Distinct) {hI : decl.AsMany qs ls ps}
    {v : List (Nest RunNestLeaf)} {X : RunBlockFamily}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {B : Term 0 []}
    {S S' : RunObsRel} :
    TypeDeclaration.RunReadsDestructors sig ι 𝒫 hI v X T B S →
      TypeDeclaration.RunReadsDestructors sig ι 𝒫 hI v X T B S' → S = S' := by
  rintro ⟨l, hI', as, rfl, h⟩ ⟨l', hI'', as', e, h'⟩
  cases e
  exact Math.Rel₃.ext_of_iff (RunNestDesRel.unique hd (levelRel_isPer_lt hd _)
    (levelRel_run_unique_lt hd _) h _ h')

/-- The relation of run time of the terms of two instances of a codata type is the same when the
graph of run time reads the destructors of its block with the same relation at the pairs of `P`,
and when the instances have the same equality where they are read without position. -/
theorem RunNestRel.codata_of_pairs (hd : sig.Distinct) {hI : decl.AsMany qs ls ps} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} (h : sig.HasCodataType D decl T)
    (hadm : decl.constraint hI.inst) (hP : decl.RelatesInstances qs ls ps P) {A₁ A₂ : Term 0 []}
    (hA : P D A₁ A₂)
    (hS : ∀ T' ∈ decl.codataTypes, ∀ (ls₁ ls₂ : List (Level 0)) (hI' : decl.AsMany qs ls₁ ps)
      (as₁ as₂ : InstanceArgs 0 [] decl.scope),
      P T'.name (.inst T'.name qs ls₁ ps as₁) (.inst T'.name qs ls₂ ps as₂) →
      ∀ p r, Nest.CommonRelations (SameRunTime sig ι 𝒫) (fun _ => True) (Sum.elim E P) p r →
      ∀ (m₁ m₂ : Name → Option RunNestLeaf) (ν₁ ν₂ : Nesting RunNestLeaf decl.scope),
        Nest.MarksRel₃ r (Nest.marks decl.names .inr) m₁ m₂ →
        Nesting.Drop₃ p r (innerNesting νs) @ν₁ @ν₂ →
        RunNestDesReads sig ι 𝒫 hI.sort.level.closedValue m₁ m₂ @ν₁ @ν₂
          ((T'.body hI.inst).substLevels hI'.levelSubst) as₁.toSubst as₂.toSubst)
    {n : Nat} (hn : hI.sort.level.closedValue ≤ n)
    (hc : Nest.CommonRelations (SameRunTime sig ι 𝒫) (fun _ => True) E p r)
    {t₁ t₂ : Nest RunNestLeaf} (ht : Nest.Drop₃ p r (.inst νs) t₁ t₂)
    (hF : t₁ = .plain → ∃ s F, NestRel sig ι n (fun m _ => levelRel sig ι m) s .plain A₁ F ∧
      NestRel sig ι n (fun m _ => levelRel sig ι m) s .plain A₂ F) :
    ∃ R, RunNestRel sig ι 𝒫 n (fun m _ => levelRel sig ι m) t₁ A₁ R ∧
      RunNestRel sig ι 𝒫 n (fun m _ => levelRel sig ι m) t₂ A₂ R := by
  have hE := IndexRel.generated.indexData (decl := decl) fun D B₁ B₂ h => (hP D B₁ B₂ h).2
  have hA₀ : IndexRel.generated P D A₁ A₂ := .of_pair hA (.refl _) (.refl _)
  have hA₁ := (hE.isPer D).left hA₀
  have hA₂ := (hE.isPer D).right hA₀
  have hDn : D ∈ decl.names := h.hasDeclaredType.mem_names
  have hsort : ∀ A, IndexRel.generated P D A A →
      A.IsTypeOfSort sig hI.sort.quality hI.sort.level.closedValue := fun A hA => by
    obtain ⟨ls', as', hl, rfl⟩ := hE.support D A hA
    have hI' := hI.levelEquiv hl.symm
    have hle : hI'.sort.level.closedValue = hI.sort.level.closedValue :=
      Level.equal_closed_iff.1 (hI'.sort_levelEquiv hI rfl hl).2
    exact hle ▸ .inst h.1 hDn hI' rfl
  have hplain : t₁ = .plain ↔ t₂ = .plain := ht.plain_iff
  obtain ⟨v₁, v₂, hv, ht₁, ht₂⟩ := ht.inst_args
  have hv : Nest.CommonArgs (SameRunTime sig ι 𝒫) (fun _ => True) E νs v₁ v₂ := ⟨p, r, hc, hv⟩
  cases hκ : hI.sort.quality with
  | prop =>
    rw [hκ] at hsort
    by_cases hp : t₁ = .plain
    · obtain ⟨s, F, hF₁, hF₂⟩ := hF hp
      rw [hp, hplain.1 hp]
      exact ⟨_, .of_propRel hd hF₁ (hsort A₁ hA₁), .of_propRel hd hF₂ (hsort A₂ hA₂)⟩
    · obtain rfl := ht₁.resolve_right fun h => hp h.1
      obtain rfl := ht₂.resolve_right fun h => hp (hplain.2 h.1)
      have side : ∀ v A, IndexRel.generated P D A A →
          RunNestRel sig ι 𝒫 n (fun m _ => levelRel sig ι m) (.inst v) A fun _ _ _ => True := by
        intro v A hA
        obtain ⟨ls', as', hl, rfl⟩ := hE.support D A hA
        have hI' := hI.levelEquiv hl.symm
        have hle : hI'.sort.level.closedValue = hI.sort.level.closedValue :=
          Level.equal_closed_iff.1 (hI'.sort_levelEquiv hI rfl hl).2
        exact .codataProp h hI' rfl hadm hκ (hle ▸ hn)
      exact ⟨_, side v₁ A₁ hA₁, side v₂ A₂ hA₂⟩
  | type =>
    rw [hκ] at hsort
    -- The premises of the clause.
    obtain ⟨S, hS, hr, hb⟩ := IndexRel.generated.premises (P := P)
      (R := TypeDeclaration.RunReadsDestructors sig ι 𝒫 hI)
      (valid := fun D T => T ∈ decl.codataTypes ∧ D = T.name)
      (C := Nest.CommonArgs (SameRunTime sig ι 𝒫) (fun _ => True) E νs)
      (pick := fun Q H o a => ∃ S, Q S ∧ S H o a)
      (fun Q S hS hu => Math.Rel₃.ext_of_iff fun _ _ _ =>
        ⟨fun ⟨S', h', ho⟩ => hu S' h' ▸ ho, fun ho => ⟨S, hS, ho⟩⟩)
      (fun _ _ _ _ _ _ h h' => h.unique hd h') (fun _ _ h => h.left) (fun _ _ h => h.right)
      (fun v₁ v₂ hv X₁ X₂ h₁ h₂ h' D T' ⟨hT', hD⟩ C₁ C₂ B₁ B₂ hp e₁ e₂ => by
        subst hD
        obtain ⟨-, l₁, l₂, a₁, a₂, hl₁, hl₂, rfl, rfl⟩ := hP _ _ _ hp
        have hI' := hI.levelEquiv hl₁.symm
        have hi₁ := hv.levelInvariant
        have hi₂ := hv.right.levelInvariant
        have hleaf := RunBlockFamily.commonLeaves (sig := sig) (ι := ι)
        obtain ⟨p, r, hc, hν⟩ := hv
        obtain ⟨S, hS₁, hS₂⟩ := hS T' hT' l₁ l₂ hI' a₁ a₂ hp _ _
          (hc.block (names := decl.names) (fun _ _ _ _ _ => trivial) hleaf h₁ h₂ h')
          (Nest.marks decl.names (RunBlockFamily.leaf sig ι X₁))
          (Nest.marks decl.names (RunBlockFamily.leaf sig ι X₂))
          (Nesting.ofArgs v₁) (Nesting.ofArgs v₂)
          (Nest.marks_rel₃_of_mem fun _ hD => ⟨hD, rfl, rfl⟩) (innerNesting_drop₃ hν)
          (Nest.marks_levelInvariant (hleaf.levelInvariant X₁))
          (Nest.marks_levelInvariant (hleaf.levelInvariant X₂))
          (Nesting.ofArgs_rel₃ hi₁) (Nesting.ofArgs_rel₃ hi₂) T'.name
          fun _ hdm => Signature.destructorCase_of_mem h.1 hT' hdm
        have side : ∀ {X : RunBlockFamily} {v : List (Nest RunNestLeaf)}
            (_ : Nest.ListRel₃ (fun a _ _ => Term.LevelInvariant a) v v v)
            {l : List (Level 0)} (_ : Level.ListEquiv l₁ l) {a : InstanceArgs 0 [] decl.scope}
            {B : Term 0 []},
            RunNestDesRel sig ι 𝒫 hI.sort.level.closedValue (fun m _ => levelRel sig ι m)
              T'.name (Nest.marks decl.names (X.leaf sig ι)) (Nesting.ofArgs v)
              ((T'.body hI.inst).substLevels hI'.levelSubst) a.toSubst S →
            Term.LevelEquiv (.inst T'.name qs l ps a) B →
            TypeDeclaration.RunReadsDestructors sig ι 𝒫 hI v X T' B S := by
          intro X v hv l hl a B h e
          cases e with
          | inst _ _ _ hl' ha =>
          have hI'' := hI'.levelEquiv (hl.trans hl')
          exact ⟨_, hI'', _, rfl, RunNestDesRel.levelEquiv hd (levelRel_levelInvariant_lt hd _) h
            (Destructors.substLevels_levelEquiv ((hl.trans hl').getFin hI'.levels hI''.levels) _)
            ha.toSubst (Nest.marks_rel₃ _ fun D _ _ hB => hleaf.levelInvariant X D _ _ hB)
            fun e x => Nest.All.rel₃
              (r := fun (x y _ : RunNestLeaf) => ∀ B B', Term.LevelEquiv B B' → x B = y B')
              (fun _ ha => ha) (Nesting.ofArgs_rel₃ hv e x)⟩
        exact ⟨S, side hi₁ (.refl _) hS₁ e₁, side hi₂ (hl₁.trans hl₂.symm) hS₂ e₂⟩) hv
    have hS' : ∀ v, v = v₁ ∨ v = v₂ → ∀ X : RunBlockFamily,
        X.Respects (IndexRel.generated P) → ∀ T' ∈ decl.codataTypes, ∀ (ls' : List (Level 0))
          (hI' : decl.AsMany qs ls' ps) (as' : InstanceArgs 0 [] decl.scope),
        IndexRel.generated P T'.name (.inst T'.name qs ls' ps as')
          (.inst T'.name qs ls' ps as') →
        RunNestDesRel sig ι 𝒫 hI.sort.level.closedValue (fun m _ => levelRel sig ι m) T'.name
          (Nest.marks decl.names (X.leaf sig ι)) (Nesting.ofArgs v)
          ((T'.body hI.inst).substLevels hI'.levelSubst) as'.toSubst
          (S X T' (.inst T'.name qs ls' ps as')) := fun v hv X hX T' hT' ls' hI' as' hA => by
      obtain ⟨l, hI'', a, e, h⟩ := hS v hv X hX _ T' ⟨hT', rfl⟩ _ hA
      cases e
      exact h
    have hr' : ∀ X : RunBlockFamily, X.Respects (IndexRel.generated P) →
        ∀ T' ∈ decl.codataTypes, ∀ A, IndexRel.generated P T'.name A A →
        ∀ H o a, S X T' A H o a ↔ S (X.restrict (IndexRel.generated P)) T' A H o a :=
      fun X hX T' hT' A hA _ _ _ => by rw [hr X hX _ T' ⟨hT', rfl⟩ A hA]
    have hb' : ∀ X : RunBlockFamily, X.Respects (IndexRel.generated P) →
        ∀ T' ∈ decl.codataTypes, ∀ A A', IndexRel.generated P T'.name A A' →
        ∀ H o a, S X T' A H o a ↔ S X T' A' H o a :=
      fun X hX T' hT' A A' hA _ _ _ => by rw [hb X hX _ T' ⟨hT', rfl⟩ A A' hA]
    have hm : Family.Mono (IndexRel.generated P)
        (CodataType.runBlockStep sig decl.codataTypes S) := by
      intro X Y hX hY hXY _ A hA ⟨H, _, _⟩ ⟨T', hT', hD, h⟩
      subst hD
      refine ⟨T', hT', rfl, runCanonicalRel_mono (fun o a h' => ?_) h⟩
      obtain ⟨ls', hI', as', rfl⟩ := hE.inst hI hA
      exact (hr' Y hY T' hT' _ hA H o a).2 (RunNestDesRel.mono hd (levelRel_run_mono_lt hd _)
        (K := Eq) (fun h => h ▸ List.prefix_refl _) (fun _ => rfl)
        (hS' v₁ (.inl rfl) _ (hX.restrict hE.isPer) T' hT' ls' hI' as' hA) _ _ _
        (hS' v₁ (.inl rfl) _ (hY.restrict hE.isPer) T' hT' ls' hI' as' hA)
        (Nest.marks_rel₃ _ fun D' B H H' hH t a h => by
          subst hH
          exact fun C hC => RunRel.computed_mono
            (fun _ _ ⟨hCC, hx⟩ => ⟨hCC, hXY D' C hCC _ hx⟩) (h C hC))
        (fun _ x => Nest.rel₃_refl (fun _ _ _ _ e _ _ h => e ▸ h) _)
        H H rfl o a ((hr' X hX T' hT' _ hA H o a).1 h'))
    have side : ∀ v, v = v₁ ∨ v = v₂ → ∀ A, IndexRel.generated P D A A →
        RunNestRel sig ι 𝒫 n (fun m _ => levelRel sig ι m) (.inst v) A
          ((CodataType.runBlockRel sig decl.codataTypes (IndexRel.generated P) S D A).computed
            sig ι) ∧
        (v.all Nest.isPlain = true → ∀ F',
          UnivRel sig ι hI.sort.level.closedValue (fun m _ => levelRel sig ι m) A F' →
          RunUnivRel sig ι 𝒫 hI.sort.level.closedValue (fun m _ => levelRel sig ι m) A
            fun H t a => F' t t ∧
              CodataType.runBlockRel sig decl.codataTypes (IndexRel.generated P) S D A H t a) := by
      intro v hv A hA
      obtain ⟨ls', as', hl, rfl⟩ := hE.support D A hA
      have hI' := hI.levelEquiv hl.symm
      have hκ' : hI'.sort.quality = .type := hκ
      have hle : hI'.sort.level.closedValue = hI.sort.level.closedValue :=
        Level.equal_closed_iff.1 (hI'.sort_levelEquiv hI rfl hl).2
      have hE' := hE.ofListEquiv hl.symm
      refine ⟨.levelLe hn (.codata h hI' rfl hadm hκ' (Nat.le_of_eq hle) _ hE' hA S
        (hS' v hv) hr' hb' hm), fun hp F' hF' => ?_⟩
      refine .codata h hI' rfl hadm hκ' hle _ hE' hA S (fun X hX T' hT' l hI'' a hA' => ?_) hr' hb'
        hm hF'
      refine Eq.mp ?_ ((hS' v hv X hX T' hT' l hI'' a hA').runDesRel hd
        (levelRel_isPer_lt hd _))
      congr 1
      funext i
      rw [Destructors.nestInAt_substLevels,
        Destructors.nestInAt_plain _ _ (Nesting.ofArgs_plain hp)]
    by_cases hp : t₁ = .plain
    · obtain ⟨s, F, hF₁, hF₂⟩ := hF hp
      have hp₂ := hplain.1 hp
      have hv₁ := (ht₁.resolve_left (by rw [hp]; nofun)).2
      have hv₂ := (ht₂.resolve_left (by rw [hp₂]; nofun)).2
      rw [hp, hp₂]
      refine ⟨_, .of_univRel hd hF₁ (hsort A₁ hA₁) hn ((side v₁ (.inl rfl) A₁ hA₁).2 hv₁), ?_⟩
      rw [CodataType.runBlockRel_eq hA₀]
      exact .of_univRel hd hF₂ (hsort A₂ hA₂) hn ((side v₂ (.inr rfl) A₂ hA₂).2 hv₂)
    · obtain rfl := ht₁.resolve_right fun h => hp h.1
      obtain rfl := ht₂.resolve_right fun h => hp (hplain.2 h.1)
      refine ⟨_, (side v₁ (.inl rfl) A₁ hA₁).1, ?_⟩
      rw [CodataType.runBlockRel_eq hA₀]
      exact (side v₂ (.inr rfl) A₂ hA₂).1

/-! ### Data Types -/

/-- The graph of run time reads the fields of the constructor `c` of a data type of a block at an
instance `B` of its type with the relation `S`, where `v` gives the nestings of the arguments and
the family `X` the relations at the positions of the block. -/
def TypeDeclaration.RunReadsFields (sig : Signature) (ι : Interpretation) (𝒫 : Program)
    (hI : decl.AsMany qs ls ps) (v : List (Nest RunNestLeaf)) (X : RunBlockFamily)
    (c : Constructor decl.sorts decl.grades decl.levels decl.scope) (B : Term 0 [])
    (S : RunFieldsRel) : Prop :=
  ∃ (D : Name) (l : List (Level 0)) (hI' : decl.AsMany qs l ps)
    (as : InstanceArgs 0 [] decl.scope), B = .inst D qs l ps as ∧
    RunTelRel sig ι 𝒫 hI.sort.level.closedValue (fun m _ => levelRel sig ι m)
      ((c.fields hI.inst).nestInAt (Nest.marks decl.names (X.leaf sig ι)) (Nesting.ofArgs v))
      (c.fieldsAt hI.inst hI'.levelSubst as) S

theorem TypeDeclaration.RunReadsFields.unique (hd : sig.Distinct) {hI : decl.AsMany qs ls ps}
    {v : List (Nest RunNestLeaf)} {X : RunBlockFamily}
    {c : Constructor decl.sorts decl.grades decl.levels decl.scope}
    {B : Term 0 []} {S S' : RunFieldsRel} :
    TypeDeclaration.RunReadsFields sig ι 𝒫 hI v X c B S →
      TypeDeclaration.RunReadsFields sig ι 𝒫 hI v X c B S' → S = S' := by
  rintro ⟨D, l, hI', as, rfl, h⟩ ⟨D', l', hI'', as', e, h'⟩
  cases e
  exact Math.Rel₃.ext_of_iff (RunTelRel.congr hd (levelRel_isPer_lt hd _)
    (levelRel_run_unique_lt hd _) h _ _ h' fun _ => Nest.rel₃_refl (fun _ _ _ _ _ => .rfl) _)

/-- The relation of run time of the terms of two instances of a data type is the same when the graph
of run time reads the fields of the constructors of its block with the same relation at the
arguments of the parameters that vary that are equal beside the uniform arguments `a₁` and `a₂`, and
when the instances have the same equality where they are read without position. -/
theorem RunNestRel.data_of_pairs (hd : sig.Distinct) {hI : decl.AsMany qs ls ps} {D : Name}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} (h : sig.HasDataType D decl T)
    (hadm : decl.constraint hI.inst) {as₁ as₂ a₁ a₂ : InstanceArgs 0 [] decl.scope}
    {A₁ A₂ : Term 0 []}
    (hA : decl.EqualInstances sig ι hI.toAsMany (fun x => (hI.levelSubst x).closedValue)
      as₁ as₂ a₁ a₂ D A₁ A₂)
    (hS : ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors, ∀ bs₁ bs₂ : Args 0 [] decl.varyingParams,
      EqSubst sig ι ((decl.params hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
        ((a₁.uniform decl.varying).withVarying bs₁).toSubst
        ((a₂.uniform decl.varying).withVarying bs₂).toSubst →
      ∀ p r, Nest.CommonRelations (SameRunTime sig ι 𝒫) (fun _ => True)
        (Sum.elim E (decl.EqualInstances sig ι hI.toAsMany
          (fun x => (hI.levelSubst x).closedValue) as₁ as₂ a₁ a₂)) p r →
      ∀ (m₁ m₂ : Name → Option RunNestLeaf) (ν₁ ν₂ : Nesting RunNestLeaf decl.scope),
        Nest.MarksRel₃ r (Nest.marks decl.names .inr) m₁ m₂ →
        Nesting.Drop₃ p r (innerNesting νs) @ν₁ @ν₂ →
        RunNestTelReads sig ι 𝒫 hI.sort.level.closedValue m₁ m₂ @ν₁ @ν₂
          ((c.fields hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
          ((as₁.uniform decl.varying).withVarying bs₁).toSubst
          ((as₂.uniform decl.varying).withVarying bs₂).toSubst)
    {n : Nat} (hn : hI.sort.level.closedValue ≤ n)
    (hc : Nest.CommonRelations (SameRunTime sig ι 𝒫) (fun _ => True) E p r)
    {t₁ t₂ : Nest RunNestLeaf} (ht : Nest.Drop₃ p r (.inst νs) t₁ t₂)
    (hF : t₁ = .plain → ∃ s F, NestRel sig ι n (fun m _ => levelRel sig ι m) s .plain A₁ F ∧
      NestRel sig ι n (fun m _ => levelRel sig ι m) s .plain A₂ F) :
    ∃ R, RunNestRel sig ι 𝒫 n (fun m _ => levelRel sig ι m) t₁ A₁ R ∧
      RunNestRel sig ι 𝒫 n (fun m _ => levelRel sig ι m) t₂ A₂ R := by
  let P := decl.EqualInstances sig ι hI.toAsMany (fun x => (hI.levelSubst x).closedValue)
    as₁ as₂ a₁ a₂
  have hE : decl.IndexData qs ls ps (IndexRel.generated P) :=
    IndexRel.generated.indexData fun D B₁ B₂ ⟨bs₁, bs₂, _, e₁, e₂⟩ => by
      obtain ⟨l₁, a₁, rfl, hl₁, -⟩ := decl.blockInstance_atLevels_subst_inv hI e₁.symm
      obtain ⟨l₂, a₂, rfl, hl₂, -⟩ := decl.blockInstance_atLevels_subst_inv hI e₂.symm
      exact ⟨l₁, l₂, a₁, a₂, hl₁.symm, hl₂.symm, rfl, rfl⟩
  have hA₀ : IndexRel.generated P D A₁ A₂ := .of_pair hA (.refl _) (.refl _)
  have hA₁ := (hE.isPer D).left hA₀
  have hA₂ := (hE.isPer D).right hA₀
  have hDn : D ∈ decl.names := h.hasDeclaredType.mem_names
  have hsort : ∀ A, IndexRel.generated P D A A →
      A.IsTypeOfSort sig hI.sort.quality hI.sort.level.closedValue := fun A hA => by
    obtain ⟨ls', as', hl, rfl⟩ := hE.support D A hA
    have hI' := hI.levelEquiv hl.symm
    have hle : hI'.sort.level.closedValue = hI.sort.level.closedValue :=
      Level.equal_closed_iff.1 (hI'.sort_levelEquiv hI rfl hl).2
    exact hle ▸ .inst h.1 hDn hI' rfl
  have hplain : t₁ = .plain ↔ t₂ = .plain := ht.plain_iff
  obtain ⟨v₁, v₂, hv, ht₁, ht₂⟩ := ht.inst_args
  have hv : Nest.CommonArgs (SameRunTime sig ι 𝒫) (fun _ => True) E νs v₁ v₂ := ⟨p, r, hc, hv⟩
  cases hκ : hI.sort.quality with
  | prop =>
    rw [hκ] at hsort
    by_cases hp : t₁ = .plain
    · obtain ⟨s, F, hF₁, hF₂⟩ := hF hp
      rw [hp, hplain.1 hp]
      exact ⟨_, .of_propRel hd hF₁ (hsort A₁ hA₁), .of_propRel hd hF₂ (hsort A₂ hA₂)⟩
    · obtain rfl := ht₁.resolve_right fun h => hp h.1
      obtain rfl := ht₂.resolve_right fun h => hp (hplain.2 h.1)
      have side : ∀ v A, IndexRel.generated P D A A →
          RunNestRel sig ι 𝒫 n (fun m _ => levelRel sig ι m) (.inst v) A fun _ _ _ => True := by
        intro v A hA
        obtain ⟨ls', as', hl, rfl⟩ := hE.support D A hA
        have hI' := hI.levelEquiv hl.symm
        have hle : hI'.sort.level.closedValue = hI.sort.level.closedValue :=
          Level.equal_closed_iff.1 (hI'.sort_levelEquiv hI rfl hl).2
        exact .dataProp h hI' rfl hadm hκ (hle ▸ hn)
      exact ⟨_, side v₁ A₁ hA₁, side v₂ A₂ hA₂⟩
  | type =>
    rw [hκ] at hsort
    -- The premises of the clause.
    obtain ⟨S, hS, hr, hb⟩ := IndexRel.generated.premises (P := P)
      (R := TypeDeclaration.RunReadsFields sig ι 𝒫 hI)
      (valid := fun D c => ∃ T ∈ decl.dataTypes, D = T.name ∧ c ∈ T.constructors)
      (C := Nest.CommonArgs (SameRunTime sig ι 𝒫) (fun _ => True) E νs)
      (pick := fun Q H ts as => ∃ S, Q S ∧ S H ts as)
      (fun Q S hS hu => Math.Rel₃.ext_of_iff fun _ _ _ =>
        ⟨fun ⟨S', h', ho⟩ => hu S' h' ▸ ho, fun ho => ⟨S, hS, ho⟩⟩)
      (fun _ _ _ _ _ _ h h' => h.unique hd h') (fun _ _ h => h.left) (fun _ _ h => h.right)
      (fun v₁ v₂ hv X₁ X₂ h₁ h₂ h D c ⟨T', hT', hD, hct⟩ C₁ C₂ B₁ B₂ hp e₁ e₂ => by
        subst hD
        obtain ⟨bs₁, bs₂, hbs, e₁', e₂'⟩ := hp
        have hi₁ := hv.levelInvariant
        have hi₂ := hv.right.levelInvariant
        have hleaf := RunBlockFamily.commonLeaves (sig := sig) (ι := ι)
        obtain ⟨p, r, hc, hν⟩ := hv
        obtain ⟨S, hS₁, hS₂⟩ := hS T' hT' c hct bs₁ bs₂ hbs _ _
          (hc.block (names := decl.names) (fun _ _ _ _ _ => trivial) hleaf h₁ h₂ h)
          (Nest.marks decl.names (RunBlockFamily.leaf sig ι X₁))
          (Nest.marks decl.names (RunBlockFamily.leaf sig ι X₂))
          (Nesting.ofArgs v₁) (Nesting.ofArgs v₂)
          (Nest.marks_rel₃_of_mem fun _ hD => ⟨hD, rfl, rfl⟩) (innerNesting_drop₃ hν)
          (Nest.marks_levelInvariant (hleaf.levelInvariant X₁))
          (Nest.marks_levelInvariant (hleaf.levelInvariant X₂))
          (Nesting.ofArgs_rel₃ hi₁) (Nesting.ofArgs_rel₃ hi₂)
        rw [Telescope.nestInAt_atLevels] at hS₁ hS₂
        have side : ∀ {X : RunBlockFamily} {v : List (Nest RunNestLeaf)}
            (_ : Nest.ListRel₃ (fun a _ _ => Term.LevelInvariant a) v v v)
            {a : InstanceArgs 0 [] decl.scope} {B : Term 0 []},
            RunTelRel sig ι 𝒫 hI.sort.level.closedValue (fun m _ => levelRel sig ι m)
              ((c.fields hI.inst).nestInAt (Nest.marks decl.names (X.leaf sig ι))
                (Nesting.ofArgs v))
              (((c.fields hI.inst).atLevels fun x => (hI.levelSubst x).closedValue).subst
                a.toSubst) S →
            Term.LevelEquiv (((decl.blockInstance hI.inst T'.name (.identity decl.scope)).atLevels
              fun x => (hI.levelSubst x).closedValue).subst a.toSubst) B →
            TypeDeclaration.RunReadsFields sig ι 𝒫 hI v X c B S := by
          intro X v hv a B h e
          obtain ⟨l, a', rfl, hl, hσ⟩ := decl.blockInstance_atLevels_subst_inv hI e
          have hI' := hI.levelEquiv hl
          have hΘ := ((c.fields hI.inst).closedValues_levelEquiv hI'.levelSubst hσ.symm).symm
          rw [← hl.closedValues hI.levels hI'.levels] at hΘ
          exact ⟨_, _, hI', _, rfl, RunTelRel.levelEquiv hd (levelRel_levelInvariant_lt hd _) h hΘ
            (Telescope.nestInAt_rel₃
              (r := fun (x y _ : RunNestLeaf) => ∀ B B', Term.LevelEquiv B B' → x B = y B')
              (Nest.marks_rel₃ _ fun D _ _ hB => hleaf.levelInvariant X D _ _ hB)
              (Nesting.ofArgs_rel₃
                (Nest.ListRel₃.diagonal (fun _ ha B B' hB => ha B B' hB) hv)) _)⟩
        exact ⟨S, side hi₁ hS₁ (e₁'.symm.trans e₁), side hi₂ hS₂ (e₂'.symm.trans e₂)⟩) hv
    have hS' : ∀ v, v = v₁ ∨ v = v₂ → ∀ X : RunBlockFamily,
        X.Respects (IndexRel.generated P) → ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors,
        ∀ (ls' : List (Level 0)) (hI' : decl.AsMany qs ls' ps)
          (as' : InstanceArgs 0 [] decl.scope),
        IndexRel.generated P T'.name (.inst T'.name qs ls' ps as')
          (.inst T'.name qs ls' ps as') →
        RunTelRel sig ι 𝒫 hI.sort.level.closedValue (fun m _ => levelRel sig ι m)
          ((c.fields hI.inst).nestInAt (Nest.marks decl.names (X.leaf sig ι)) (Nesting.ofArgs v))
          (c.fieldsAt hI.inst hI'.levelSubst as') (S X c (.inst T'.name qs ls' ps as')) :=
      fun v hv X hX T' hT' c hct ls' hI' as' hA => by
        obtain ⟨D, l, hI'', a, e, h⟩ := hS v hv X hX _ c ⟨T', hT', rfl, hct⟩ _ hA
        cases e
        exact h
    have hr' : ∀ X : RunBlockFamily, X.Respects (IndexRel.generated P) →
        ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors, ∀ A, IndexRel.generated P T'.name A A →
        ∀ H ts as, S X c A H ts as ↔ S (X.restrict (IndexRel.generated P)) c A H ts as :=
      fun X hX T' hT' c hct A hA _ _ _ => by rw [hr X hX _ c ⟨T', hT', rfl, hct⟩ A hA]
    have hb' : ∀ X : RunBlockFamily, X.Respects (IndexRel.generated P) →
        ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors, ∀ A A', IndexRel.generated P T'.name A A' →
        ∀ H ts as, S X c A H ts as ↔ S X c A' H ts as :=
      fun X hX T' hT' c hct A A' hA _ _ _ => by rw [hb X hX _ c ⟨T', hT', rfl, hct⟩ A A' hA]
    have hm : Family.Mono (IndexRel.generated P)
        (DataType.runBlockStep sig hI.inst decl.dataTypes S) := by
      intro X Y hX hY hXY _ A hA ⟨H, _, _⟩ ⟨T', hT', hD, h⟩
      subst hD
      refine ⟨T', hT', rfl, DataType.runCtorRel_mono (List.prefix_refl _)
        (fun c hct ts as h' => ?_) h⟩
      obtain ⟨ls', hI', as', rfl⟩ := hE.inst hI hA
      exact (hr' Y hY T' hT' c hct _ hA H ts as).2 (RunTelRel.mono hd
        (levelRel_run_mono_lt hd _) (K := Eq) (fun h => h ▸ List.prefix_refl _) (fun _ => rfl)
        (hS' v₁ (.inl rfl) _ (hX.restrict hE.isPer) T' hT' c hct ls' hI' as' hA) _ _
        (hS' v₁ (.inl rfl) _ (hY.restrict hE.isPer) T' hT' c hct ls' hI' as' hA)
        (Telescope.nestInAt_rel₃
          (r := fun (x y _ : RunNestLeaf) => ∀ B H H', H = H' → ∀ t a, x B H t a → y B H' t a)
          (Nest.marks_rel₃ _ fun D' B H H' hH t a h => by
            subst hH
            exact fun C hC => RunRel.computed_mono
              (fun _ _ ⟨hCC, hx⟩ => ⟨hCC, hXY D' C hCC _ hx⟩) (h C hC))
          (Nesting.ofArgs_rel₃ (Nest.listRel₃_refl (fun _ _ _ _ e _ _ h => e ▸ h) _)) _)
        H H rfl ts as ((hr' X hX T' hT' c hct _ hA H ts as).1 h'))
    have side : ∀ v, v = v₁ ∨ v = v₂ → ∀ A, IndexRel.generated P D A A →
        RunNestRel sig ι 𝒫 n (fun m _ => levelRel sig ι m) (.inst v) A
          ((DataType.runBlockRel sig hI.inst decl.dataTypes (IndexRel.generated P) S D A).computed
            sig ι) ∧
        (v.all Nest.isPlain = true → ∀ F',
          UnivRel sig ι hI.sort.level.closedValue (fun m _ => levelRel sig ι m) A F' →
          RunUnivRel sig ι 𝒫 hI.sort.level.closedValue (fun m _ => levelRel sig ι m) A
            fun H t a => F' t t ∧
              DataType.runBlockRel sig hI.inst decl.dataTypes (IndexRel.generated P) S D A
                H t a) := by
      intro v hv A hA
      obtain ⟨ls', as', hl, rfl⟩ := hE.support D A hA
      have hI' := hI.levelEquiv hl.symm
      have hκ' : hI'.sort.quality = .type := hκ
      have hle : hI'.sort.level.closedValue = hI.sort.level.closedValue :=
        Level.equal_closed_iff.1 (hI'.sort_levelEquiv hI rfl hl).2
      have hE' := hE.ofListEquiv hl.symm
      refine ⟨.levelLe hn (.data h hI' rfl hadm hκ' (Nat.le_of_eq hle) _ hE' hA S
        (hS' v hv) hr' hb' hm), fun hp F' hF' => ?_⟩
      refine .data h hI' rfl hadm hκ' hle _ hE' hA S (fun X hX T' hT' c hct l hI'' a hA' => ?_) hr'
        hb' hm hF'
      have hi : (c.fields hI.inst).nestInAt (Nest.marks decl.names (X.leaf sig ι))
          (Nesting.ofArgs v) = fun i => ((c.fields hI.inst).nestAt decl.names i).map
            (X.leaf sig ι) :=
        funext fun i => Telescope.nestInAt_plain _ _ (Nesting.ofArgs_plain hp) _ i
      exact hi ▸ hS' v hv X hX T' hT' c hct l hI'' a hA'
    by_cases hp : t₁ = .plain
    · obtain ⟨s, F, hF₁, hF₂⟩ := hF hp
      have hp₂ := hplain.1 hp
      have hv₁ := (ht₁.resolve_left (by rw [hp]; nofun)).2
      have hv₂ := (ht₂.resolve_left (by rw [hp₂]; nofun)).2
      rw [hp, hp₂]
      refine ⟨_, .of_univRel hd hF₁ (hsort A₁ hA₁) hn ((side v₁ (.inl rfl) A₁ hA₁).2 hv₁), ?_⟩
      rw [DataType.runBlockRel_eq hA₀]
      exact .of_univRel hd hF₂ (hsort A₂ hA₂) hn ((side v₂ (.inr rfl) A₂ hA₂).2 hv₂)
    · obtain rfl := ht₁.resolve_right fun h => hp h.1
      obtain rfl := ht₂.resolve_right fun h => hp (hplain.2 h.1)
      refine ⟨_, (side v₁ (.inl rfl) A₁ hA₁).1, ?_⟩
      rw [DataType.runBlockRel_eq hA₀]
      exact (side v₂ (.inr rfl) A₂ hA₂).1

end

/-! ## Common Relation of Run Time -/

/-- Relations common to the positions of two types are so without them, when no position holds one:
the types of each position have the same equality. -/
theorem Nest.CommonRelations.sameEquality {α : Type} {G : Term 0 [] → Prop}
    {E : α → Term 0 [] → Term 0 [] → Prop}
    {p : α → Prop} {r : α → RunNestLeaf → RunNestLeaf → Prop}
    (h : Nest.CommonRelations (SameRunTime sig ι 𝒫) (fun _ => True) E p r) :
    Nest.CommonRelations (SameEquality sig ι) G E p fun _ (_ _ : NestLeaf) => False :=
  ⟨nofun, fun a ha B₁ B₂ hE => (h.common a ha B₁ B₂ hE).1, nofun, nofun⟩

/-- Two types that `held` relates at a sort have the same equality in the graph of the types where
all their positions are left without relation. -/
theorem NestPos.nestRel_of_dropped (hd : sig.Distinct) {α : Type}
    {E : α → Term 0 [] → Term 0 [] → Prop} {use : NestUse} {κ : Universe 0} {τ₁ τ₂ : Nest α}
    {A₁ A₂ : Term 0 []} (h : NestPos sig ι E use κ τ₁ τ₂ A₁ A₂) (hτ : τ₁ = τ₂) {p : α → Prop}
    {r : α → RunNestLeaf → RunNestLeaf → Prop}
    (hc : Nest.CommonRelations (SameRunTime sig ι 𝒫) (fun _ => True) E p r)
    {t₁ t₂ : Nest RunNestLeaf} (ht : Nest.Drop₃ p r τ₁ t₁ t₂) (hp : t₁ = .plain) :
    ∃ F, NestRel sig ι κ.level.closedValue (fun m _ => levelRel sig ι m) κ.quality .plain A₁ F ∧
      NestRel sig ι κ.level.closedValue (fun m _ => levelRel sig ι m) κ.quality .plain A₂ F :=
  h.nestRel hd hτ id hc.sameEquality (.plain (by
    cases ht with
    | plain h => exact h
    | direct => cases hp
    | inst => cases hp))

mutual

/-- Two types that `held` relates at a sort have, in the program `𝒫`, one common relation of run
time of their terms in the graph of the nestings of this sort, at the nestings `t₁` and `t₂`, which
give the positions relations that are the same at the types that `E` relates at them.
A position may also be left without relation, when the types that `E` relates at it have the same
equality and the same relation of run time in the graph of the types, which reads both types when no
position has a relation. -/
theorem NestPos.runNestRel (hd : sig.Distinct) {α : Type}
    {E : α → Term 0 [] → Term 0 [] → Prop} {use : NestUse} {κ : Universe 0} {τ₁ τ₂ : Nest α}
    {A₁ A₂ : Term 0 []} :
    NestPos sig ι E use κ τ₁ τ₂ A₁ A₂ → τ₁ = τ₂ →
    ∀ {p r}, Nest.CommonRelations (SameRunTime sig ι 𝒫) (fun _ => True) E p r →
    ∀ {t₁ t₂ : Nest RunNestLeaf}, Nest.Drop₃ p r τ₁ t₁ t₂ →
    ∃ R, RunNestRel sig ι 𝒫 κ.level.closedValue (fun m _ => levelRel sig ι m) t₁ A₁ R ∧
      RunNestRel sig ι 𝒫 κ.level.closedValue (fun m _ => levelRel sig ι m) t₂ A₂ R
  | .plain h, _, _, _, _, _, _, ht => by
    obtain ⟨w₁, w₂, R, h₁, h₂, hR₁, hR₂⟩ := h.runFieldRel 𝒫 (Nat.le_refl _)
    obtain ⟨rfl, rfl⟩ := ht.eq_plain rfl
    exact ⟨R, .plain h₁ hR₁, .plain h₂ hR₂⟩
  | .direct (a := a) h h₁ h₂, _, _, _, hc, _, _, ht => by
    cases ht with
    | plain ha =>
      cases ha with
      | direct ha => exact (hc.common a ha _ _ h).runNestRel h₁ h₂ (Nat.le_refl _)
    | direct hr => exact ⟨_, .direct, (hc.same a _ _ hr _ _ h).1 ▸ .direct⟩
  | .codata (νs₁ := νs) h hI hadm hls hκ hrec hlift hpre P hF hP hu hS, hτ, _, _, hc, _, _, ht => by
    exact RunNestRel.codata_of_pairs hd (hI := hI) (νs := νs) h hadm hF hP
      (fun T' hT' l₁ l₂ hI' a₁ a₂ hp _ _ hc' _ _ _ _ hm hν =>
        NestDesPos.runNestDesReads hd (hS T' hT' l₁ l₂ hI' a₁ a₂ hp) rfl
          (by rw [Nest.inst.inj hτ]) hc' hm hν)
      (Nat.le_of_eq (Level.equal_closed_iff.1 hκ.2)) hc ht fun hp =>
        ⟨_, NestPos.nestRel_of_dropped hd
          (.codata h hI hadm hls hκ hrec hlift hpre P hF hP hu hS) hτ hc ht hp⟩
  | .data (decl := decl) (D := D) (as₁ := as₁) (as₂ := as₂) (νs₁ := νs) h hI hadm hls hκ hdir a₁ a₂
      hctx ha hS, hτ, _, _, hc, _, _, ht => by
    exact RunNestRel.data_of_pairs hd (hI := hI) (νs := νs) h hadm (.self hI hls ha)
      (fun T' hT' c hct bs₁ bs₂ hbs _ _ hc' _ _ _ _ hm hν =>
        NestTelPos.runNestTelReads hd (hS T' hT' c hct bs₁ bs₂ hbs) rfl
          (by rw [Nest.inst.inj hτ]) hc' hm hν)
      (Nat.le_of_eq (Level.equal_closed_iff.1 hκ.2)) hc ht fun hp =>
        ⟨_, NestPos.nestRel_of_dropped hd
          (.data h hI hadm hls hκ hdir a₁ a₂ hctx ha hS) hτ hc ht hp⟩
termination_by structural h => h

/-- The graph of the nestings of run time gives the destructors that `held` relates at a sort one
common relation, at relations of their positions that are the same at the types that `held` relates
at them. -/
theorem NestDesPos.runNestDesReads (hd : sig.Distinct) {α : Type}
    {E : α → Term 0 [] → Term 0 [] → Prop} {use : NestUse} {κ : Universe 0}
    {m₁ m₂ : Name → Option α} {Γ : Scope} {ν₁ ν₂ : Nesting α Γ} {ns : List Name}
    {ds : Destructors 0 Γ ns} {θ₁ θ₂ : Subst 0 [] Γ} :
    NestDesPos sig ι E use κ m₁ m₂ @ν₁ @ν₂ ds @θ₁ @θ₂ → m₁ = m₂ → @ν₁ = @ν₂ →
    ∀ {p r}, Nest.CommonRelations (SameRunTime sig ι 𝒫) (fun _ => True) E p r →
    ∀ {l₁ l₂ : Name → Option RunNestLeaf} {μ₁ μ₂ : Nesting RunNestLeaf Γ},
      Nest.MarksRel₃ r m₁ l₁ l₂ → Nesting.Drop₃ p r @ν₁ @μ₁ @μ₂ →
      RunNestDesReads sig ι 𝒫 κ.level.closedValue l₁ l₂ @μ₁ @μ₂ ds @θ₁ @θ₂
  | .nil, _, _, _, _, _, _, _, _, _, _, _ => fun _ _ _ _ _ _ => ⟨_, .nil, .nil⟩
  | .cons (ps := ps) (B := B) hν _ hΘ hκ hB hG, hm', hν', _, _, hc, _, _, _, _, hm, hμ => by
    obtain ⟨e₁, e₂⟩ := (Term.nest_drop₃ hm (Nesting.liftN_drop₃ ps.length hμ) B).eq_plain hν
    have hok : RunNestReadsOk κ.level.closedValue () κ := Nat.le_refl _
    exact RunNestDesReads.of_plain_head hd hok e₁ e₂ hΘ rfl rfl hκ hB (fun _ => rfl) (fun _ => rfl)
      fun f₁ f₂ hf =>
        NestDesPos.runNestDesReads hd (hG f₁ f₂ hf) hm' (by rw [hν']) hc hm (Nesting.lift_drop₃ hμ)
  | .nested (ps := ps) (B := B) hΘ hκ hB hG, hm', hν', _, _, hc, l₁, _, μ₁, _, hm, hμ => by
    intro hM₁ hM₂ hι₁ hι₂ D hcase
    have hκB := fun τ₁ τ₂ h => (hB τ₁ τ₂ h).computes_isTypeOfSort hd
    obtain ⟨i, hi⟩ := hcase _ List.mem_cons_self
    have hdrop := Term.nest_drop₃ hm (Nesting.liftN_drop₃ ps.length hμ) B
    have hds := fun f₁ f₂ => NestDesPos.runNestDesReads hd (hG f₁ f₂) hm' (by rw [hν']) hc hm
      (Nesting.lift_drop₃ hμ) hM₁ hM₂ (Nesting.lift_rel₃ hι₁) (Nesting.lift_rel₃ hι₂) D
      fun d' hd' => hcase d' (List.mem_cons_of_mem _ hd')
    have hBr : ∀ σ₁ σ₂, EqSubst sig ι _ σ₁ σ₂ → RunNestReads sig ι 𝒫 _ _ _ _ _ :=
      fun σ₁ σ₂ h _ _ => by
        obtain ⟨R, h₁, h₂⟩ := NestPos.runNestRel hd (hB σ₁ σ₂ h) (by rw [hm', hν']) hc hdrop
        exact ⟨R, h₁.levelLe (hκ.2 Fin.elim0), h₂.levelLe (hκ.2 Fin.elim0)⟩
    by_cases hp : B.nest l₁ (Nesting.liftN ps.length @μ₁) = .plain
    · have hp₂ := hdrop.plain_iff.1 hp
      rw [hp, hp₂] at hBr
      refine RunNestDesRel.of_dropped_head hd (Nat.le_refl _) hp hp₂ hΘ.validEqTelescope
        (fun σ₁ σ₂ h _ _ => ?_) hBr hκB hi hds
      obtain ⟨F, h₁, h₂⟩ := (hB σ₁ σ₂ h).nestRel_of_dropped hd (by rw [hm', hν']) hc hdrop hp
      exact ⟨F, h₁.levelLe (hκ.2 Fin.elim0), h₂.levelLe (hκ.2 Fin.elim0)⟩
    · exact RunNestDesReads.of_positioned_head hd (Nat.le_refl _) rfl rfl hp
        (fun h => hp (hdrop.plain_iff.2 h))
        (Term.nest_all hM₁ (Nesting.liftN_rel₃ _ hι₁) B)
        (Term.nest_all hM₂ (Nesting.liftN_rel₃ _ hι₂) B)
        hΘ.validEqTelescope rfl rfl hBr (fun σ₁ σ₂ h =>
          have ⟨h₁, h₂⟩ := (hB σ₁ σ₂ h).isTypeOfSort hd fun h => hp (hdrop.eq_plain h).1
          ⟨⟨_, h₁⟩, _, h₂⟩) hi hds
termination_by structural h => h

/-- The graph of the nestings of run time gives the fields that `held` relates at a sort one common
relation, at relations of their positions that are the same at the types that `held` relates at
them. -/
theorem NestTelPos.runNestTelReads (hd : sig.Distinct) {α : Type}
    {E : α → Term 0 [] → Term 0 [] → Prop} {use : NestUse} {κ : Universe 0}
    {m₁ m₂ : Name → Option α} {Γ : Scope} {ν₁ ν₂ : Nesting α Γ} {ps : List Parameter}
    {Θ : Telescope 0 Γ ps} {κs : List (Universe 0)} {θ₁ θ₂ : Subst 0 [] Γ} :
    NestTelPos sig ι E use κ m₁ m₂ @ν₁ @ν₂ Θ κs @θ₁ @θ₂ → m₁ = m₂ → @ν₁ = @ν₂ →
    ∀ {p r}, Nest.CommonRelations (SameRunTime sig ι 𝒫) (fun _ => True) E p r →
    ∀ {l₁ l₂ : Name → Option RunNestLeaf} {μ₁ μ₂ : Nesting RunNestLeaf Γ},
      Nest.MarksRel₃ r m₁ l₁ l₂ → Nesting.Drop₃ p r @ν₁ @μ₁ @μ₂ →
      RunNestTelReads sig ι 𝒫 κ.level.closedValue l₁ l₂ @μ₁ @μ₂ Θ @θ₁ @θ₂
  | .nil, _, _, _, _, _, _, _, _, _, _, _ => fun _ _ _ _ => ⟨_, .nil, .nil⟩
  | .cons (A := A) hν _ hκ hA hu hΘ, hm', hν', _, _, hc, _, _, _, _, hm, hμ => by
    intro hM₁ hM₂ hι₁ hι₂
    obtain ⟨e₁, e₂⟩ := (Term.nest_drop₃ hm hμ A).eq_plain hν
    obtain ⟨w₁, w₂, F, hc₁, hc₂, hF₁, hF₂, hFv⟩ :=
      hA.fieldRel (s := .type) nofun (hκ.2 Fin.elim0)
    obtain ⟨w₁', w₂', R, hc₁', hc₂', hR₁, hR₂⟩ := hA.runFieldRel 𝒫 (hκ.2 Fin.elim0)
    cases Computesι.det hd hc₁ hc₁'
    cases Computesι.det hd hc₂ hc₂'
    refine RunTelRel.plain_both hd 𝒫 e₁ e₂ hc₁ hc₂ hF₁ hF₂ hR₁ hR₂ (fun a₁ a₂ ha => ?_)
      fun hp => hA.computesToType (hu hp)
    rw [Telescope.subst_lift_single_snoc, Telescope.subst_lift_single_snoc]
    exact NestTelPos.runNestTelReads hd (hΘ a₁ a₂ (hFv a₁ a₂ ha)) hm' (by rw [hν']) hc hm
      (Nesting.lift_drop₃ hμ) hM₁ hM₂ (Nesting.lift_rel₃ hι₁) (Nesting.lift_rel₃ hι₂)
  | .nested (A := A) hκ hA hu hΘ, hm', hν', _, _, hc, l₁, _, μ₁, _, hm, hμ => by
    intro hM₁ hM₂ hι₁ hι₂
    have hdrop := Term.nest_drop₃ hm hμ A
    have hr : ∀ a₁ a₂, _ := fun a₁ a₂ => NestTelPos.runNestTelReads hd (hΘ a₁ a₂) hm'
      (by rw [hν']) hc hm (Nesting.lift_drop₃ hμ) hM₁ hM₂ (Nesting.lift_rel₃ hι₁)
      (Nesting.lift_rel₃ hι₂)
    have hu := fun hp => hA.computesToType hd (hu hp)
    obtain ⟨R, h₁, h₂⟩ := NestPos.runNestRel hd hA (by rw [hm', hν']) hc hdrop
    replace h₁ := h₁.levelLe (hκ.2 Fin.elim0)
    replace h₂ := h₂.levelLe (hκ.2 Fin.elim0)
    by_cases hp : A.nest l₁ @μ₁ = .plain
    · have hp₂ := hdrop.plain_iff.1 hp
      obtain ⟨F, hF₁, hF₂⟩ := hA.nestRel_of_dropped hd (by rw [hm', hν']) hc hdrop hp
      rw [hp] at h₁
      rw [hp₂] at h₂
      cases h₁ with | plain hc₁ hR₁ =>
      cases h₂ with | plain hc₂ hR₂ =>
      cases hF₁ with | plain hc₁' hF₁ =>
      cases hF₂ with | plain hc₂' hF₂ =>
      cases Computesι.det hd hc₁ hc₁'
      cases Computesι.det hd hc₂ hc₂'
      refine RunTelRel.plain_both hd 𝒫 hp hp₂ hc₁ hc₂
        ((hF₁.qualityLe (s₂ := .type) nofun).levelLe (hκ.2 Fin.elim0))
        ((hF₂.qualityLe (s₂ := .type) nofun).levelLe (hκ.2 Fin.elim0))
        hR₁ hR₂ (fun a₁ a₂ _ => ?_) hu
      rw [Telescope.subst_lift_single_snoc, Telescope.subst_lift_single_snoc]
      exact hr a₁ a₂
    · refine RunTelRel.nested_both hd 𝒫 hp (fun h => hp (hdrop.plain_iff.2 h)) ⟨R, h₁, h₂⟩
        (fun a₁ a₂ => ?_) hu
      rw [Telescope.subst_lift_single_snoc, Telescope.subst_lift_single_snoc]
      exact hr a₁ a₂
termination_by structural h => h

end

/-- Two types that `held` relates at a sort have, in the program `𝒫`, one common relation of run
time of their terms in the graph of the types of this sort, when the types that `E` relates at the
positions, which all satisfy `p`, have the same equality and the same relation of run time. -/
theorem NestPos.runNestRel_plain (hd : sig.Distinct) {α : Type}
    {E : α → Term 0 [] → Term 0 [] → Prop} {use : NestUse} {κ : Universe 0} {τ : Nest α}
    {A₁ A₂ : Term 0 []} {p : α → Prop} (hτ : Nest.All p τ)
    (hE : ∀ a, p a → ∀ B₁ B₂, E a B₁ B₂ → SameRunTime sig ι 𝒫 B₁ B₂)
    (h : NestPos sig ι E use κ τ τ A₁ A₂) :
    ∃ R, RunNestRel sig ι 𝒫 κ.level.closedValue (fun m _ => levelRel sig ι m) .plain A₁ R ∧
      RunNestRel sig ι 𝒫 κ.level.closedValue (fun m _ => levelRel sig ι m) .plain A₂ R :=
  h.runNestRel hd rfl (r := fun _ _ _ => False) ⟨nofun, hE, nofun, nofun⟩ (.plain hτ)

end

end Sic.Core
