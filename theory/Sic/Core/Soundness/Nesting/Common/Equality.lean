module

public import Sic.Core.Soundness.Nesting.Common
public import Sic.Core.Soundness.Nesting.Equality
import Sic.Core.Meaning.Equality.Nesting
import Sic.Core.Meaning.Judgments
import Sic.Core.Meaning.Levels
import Sic.Core.Meaning.Levels.Results
import Sic.Core.Meaning.Uniqueness.Per
import Sic.Core.Soundness.DeclaredTypes
import Sic.Core.Soundness.Nesting.Positions
import Sic.Core.Soundness.Substitution
import Sic.Core.Substitution.Nesting

/-!
# Common Equality of the Nested Types

This module states that two closed types that `held` relates have one common equality of their
terms, in the graph of the nestings of annex 21 of RFC 36, whatever the relations given at the
positions, which are the same at the types that `held` relates at them, and in the graph of the
types when it relates the types of each position too.

ADE have no declared types, and no nesting.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

section

variable {sig : Signature} {ι : Interpretation}

/-- Two types have the same equality of their terms in the graph of each sort of which both are
canonical types. -/
def SameEquality (sig : Signature) (ι : Interpretation) (B₁ B₂ : Term 0 []) : Prop :=
  ∀ q k, B₁.IsTypeOfSort sig q k → B₂.IsTypeOfSort sig q k →
    ∃ F, FieldRel sig ι k (fun m _ => levelRel sig ι m) q B₁ F ∧
      FieldRel sig ι k (fun m _ => levelRel sig ι m) q B₂ F

/-- The quality `s` is at most that of each sort of which `B` is a type. -/
def Term.QualityAtLeast (sig : Signature) (s : Quality) (B : Term 0 []) : Prop :=
  ∀ q k, B.IsTypeOfSort sig q k → s ≤ q

theorem Term.QualityAtLeast.mono {s s' : Quality} (hs : s' ≤ s) {B : Term 0 []}
    (h : B.QualityAtLeast sig s) : B.QualityAtLeast sig s' := fun q k hB hq => hs (h q k hB hq)

/-- The quality of the sort of an instance of a declared type is at most that of each sort of which
the instance is a type. -/
theorem Term.QualityAtLeast.inst (hd : sig.Distinct) {decl : TypeDeclaration} {D : Name}
    {qs : List Quality} {ls ls' : List (Level 0)} {ps : List Grade}
    {as : InstanceArgs 0 [] decl.scope} (h : .typeDeclaration decl ∈ sig) (hD : D ∈ decl.names)
    (hI : decl.AsMany qs ls ps) (hls : Level.ListEquiv ls' ls) :
    (Term.inst D qs ls' ps as).QualityAtLeast sig hI.sort.quality := fun _ _ hB => by
  have hI' := hI.levelEquiv hls.symm
  obtain ⟨rfl, -⟩ := (Term.IsTypeOfSort.inst h hD hI' rfl).unique hd hB
  exact id

theorem SameEquality.nestRel {B₁ B₂ : Term 0 []} (h : SameEquality sig ι B₁ B₂) {q : Quality}
    {k n : Nat} (h₁ : B₁.IsTypeOfSort sig q k) (h₂ : B₂.IsTypeOfSort sig q k) (hn : k ≤ n) :
    ∃ F, NestRel sig ι n (fun m _ => levelRel sig ι m) q .plain B₁ F ∧
      NestRel sig ι n (fun m _ => levelRel sig ι m) q .plain B₂ F := by
  obtain ⟨F, hF₁, hF₂⟩ := h q k h₁ h₂
  exact ⟨F, .plain h₁.computes (hF₁.levelLe hn), .plain h₂.computes (hF₂.levelLe hn)⟩

/-- Two types equal in a sort have the same equality of their terms. -/
theorem ValidEqTerm₀.sameEquality {B₁ B₂ : Term 0 []} {κ : Universe 0}
    (h : ValidEqTerm₀ sig ι B₁ B₂ (.sort κ)) : SameEquality sig ι B₁ B₂ := by
  intro q k h₁ h₂
  have hd := h.1.1
  obtain ⟨w₁, w₂, F, hw₁, hw₂, hF₁, hF₂, -⟩ := h.fieldRel id (Nat.le_refl _)
  obtain ⟨w₁', hw₁', hk₁⟩ := h.isTypeOfSort_exact
  cases Computesι.det hd h₁.computes hw₁
  cases Computesι.det hd h₂.computes hw₂
  cases Computesι.det hd h₁.computes hw₁'
  obtain ⟨rfl, rfl⟩ := h₁.unique hd hk₁
  exact ⟨F, hF₁, hF₂⟩

/-! ## Destructors -/

/-- The graph reads a destructor whose result has no position left with the same equality on both
sides, with the destructors after it, which do not depend on it. -/
theorem NestDesRel.of_dropped_head (hd : sig.Distinct) {n : Nat} {κ : Universe 0}
    (hn : κ.level.closedValue ≤ n) {m₁ m₂ : Name → Option NestLeaf} {Γ : Scope} {d : Name}
    {ns : List Name} {ps : List Parameter} {p q ς : Grade} {Θ : Telescope 0 Γ ps}
    {κs : List (Universe 0)}
    {B : Term 0 (Γ.extend ps.length)} {κ₁ : Universe 0} {ψ : ResultOwnership Grade ps.length}
    {ds : Destructors 0 (.secondOrder ps ψ :: Γ) ns} {ν₁ ν₂ : Nesting NestLeaf Γ}
    {θ₁ θ₂ : Subst 0 [] Γ}
    (hν₁ : B.nest m₁ (Nesting.liftN ps.length @ν₁) = .plain)
    (hν₂ : B.nest m₂ (Nesting.liftN ps.length @ν₂) = .plain)
    (hΘ : ValidEqTelescope₀ sig ι ⟨.type, κ.level⟩ (Θ.subst θ₁) (Θ.subst θ₂)) (hκ : κ₁ ≼ κ)
    (hB : ∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append (Θ.subst θ₁)) τ₁ τ₂ →
      NestReads sig ι n κ₁.quality .plain .plain (B.subst (Subst.append θ₁ τ₁))
        (B.subst (Subst.append θ₂ τ₂)))
    (hq : ∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append (Θ.subst θ₁)) τ₁ τ₂ →
      (∀ v, Computesι sig ι (B.subst (Subst.append θ₁ τ₁)) v →
          v.IsTypeOfSort sig κ₁.quality κ₁.level.closedValue) ∧
        ∀ v, Computesι sig ι (B.subst (Subst.append θ₂ τ₂)) v →
          v.IsTypeOfSort sig κ₁.quality κ₁.level.closedValue)
    (hds : ∀ f₁ f₂, ∃ S,
      NestDesRel sig ι n (fun m _ => levelRel sig ι m) κ.quality m₁
        (Nesting.lift (e := .secondOrder ps ψ) @ν₁) ds (Subst.snoc (e := .secondOrder ps ψ) θ₁ f₁)
        S ∧
      NestDesRel sig ι n (fun m _ => levelRel sig ι m) κ.quality m₂
        (Nesting.lift (e := .secondOrder ps ψ) @ν₂) ds (Subst.snoc (e := .secondOrder ps ψ) θ₂ f₂)
        S) :
    ∃ S, NestDesRel sig ι n (fun m _ => levelRel sig ι m) κ.quality m₁ @ν₁
        (.cons (d := d) p q ς Θ κs B κ₁ ψ ds) @θ₁ S ∧
      NestDesRel sig ι n (fun m _ => levelRel sig ι m) κ.quality m₂ @ν₂
        (.cons (d := d) p q ς Θ κs B κ₁ ψ ds) @θ₂ S := by
  have ih := levelRel_isPer_lt (ι := ι) hd n
  obtain ⟨SΘ, hT₁, hT₂⟩ := hΘ.telRel hd
  have hT := TelRel.eqSubst_iff_plain hd hT₁
  obtain ⟨hF₁, hF₂, hBresp⟩ := NestRel.atArgs_head hd hT₁ .plain .plain hB
  let f₀ : Term 0 (Scope.extend [] ps.length) := .sort ⟨.type, .zero⟩
  obtain ⟨G, h₀₁, h₀₂⟩ := hds f₀ f₀

  refine ⟨_, .cons hν₁ (hT₁.levelLe hn) _ hF₁ hκ.1 hBresp (fun _ => G) (fun f _ => ?_)
      (fun _ _ _ _ _ => .rfl)
      fun ts hts v hv => ⟨_, (hq _ _ ((hT ts ts).1 hts)).1 v hv⟩,
    .cons hν₂ (hT₂.levelLe hn) _ hF₂ hκ.1 hBresp (fun _ => G) (fun f _ => ?_)
      (fun _ _ _ _ _ => .rfl)
      fun ts hts v hv => ⟨_, (hq _ _ ((hT ts ts).1 hts)).2 v hv⟩⟩
  · obtain ⟨S, h₁, h₂⟩ := hds f f₀
    have hSG : S = G := Math.Rel₂.ext_of_iff (NestDesRel.unique hd ih h₂ _ _ h₀₂)
    exact hSG ▸ h₁
  · obtain ⟨S, h₁, h₂⟩ := hds f₀ f
    have hSG : S = G := Math.Rel₂.ext_of_iff (NestDesRel.unique hd ih h₁ _ _ h₀₁)
    exact hSG ▸ h₂

/-! ## Instances of a Block

The graph of the nestings reads two instances of a declared type with the same equality when it
reads the parts of the types of its block, the destructors or the fields, with the same equality at
the pairs of a family, whatever the family given at the positions of the block. -/

section

variable {decl : TypeDeclaration} {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
  {P : Name → Term 0 [] → Term 0 [] → Prop} {α β : Type}
  {E : α → Term 0 [] → Term 0 [] → Prop} {p : α → Prop} {r : α → NestLeaf → NestLeaf → Prop}
  {νs : List (Nest α)}

/-! ### Codata Types -/

/-- The graph reads the destructors of the codata type `T` of a block at its instance `B` with the
equality `S`, where `v` gives the nestings of the arguments and the family `X` the relations at the
positions of the block. -/
def TypeDeclaration.ReadsDestructors (sig : Signature) (ι : Interpretation)
    (hI : decl.AsMany qs ls ps) (leaf : Family (Term 0 []) β → Name → NestLeaf)
    (v : List (Nest NestLeaf)) (X : Family (Term 0 []) β)
    (T : CodataType decl.sorts decl.grades decl.levels decl.scope) (B : Term 0 []) (S : ObsRel) :
    Prop :=
  ∃ (l : List (Level 0)) (hI' : decl.AsMany qs l ps) (as : InstanceArgs 0 [] decl.scope),
    B = .inst T.name qs l ps as ∧
    NestDesRel sig ι hI.sort.level.closedValue (fun m _ => levelRel sig ι m) hI.sort.quality
      (Nest.marks decl.names (leaf X)) (Nesting.ofArgs v)
      ((T.body hI.inst).substLevels hI'.levelSubst) as.toSubst S

theorem TypeDeclaration.ReadsDestructors.unique (hd : sig.Distinct) {hI : decl.AsMany qs ls ps}
    {leaf : Family (Term 0 []) β → Name → NestLeaf} {v : List (Nest NestLeaf)}
    {X : Family (Term 0 []) β} {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    {B : Term 0 []} {S S' : ObsRel} :
    TypeDeclaration.ReadsDestructors sig ι hI leaf v X T B S →
      TypeDeclaration.ReadsDestructors sig ι hI leaf v X T B S' → S = S' := by
  rintro ⟨l, hI', as, rfl, h⟩ ⟨l', hI'', as', e, h'⟩
  cases e
  exact Math.Rel₂.ext_of_iff (NestDesRel.unique hd (levelRel_isPer_lt hd _) h _ _ h')

/-- The equality of the terms of two instances of a codata type is the same when the graph reads the
destructors of its block with the same equality at the pairs of `P`. -/
theorem NestRel.codata_of_pairs (hd : sig.Distinct) {hI : decl.AsMany qs ls ps} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} (h : sig.HasCodataType D decl T)
    (hadm : decl.constraint hI.inst) (hP : decl.RelatesInstances qs ls ps P) {A₁ A₂ : Term 0 []}
    (hA : P D A₁ A₂)
    (hS : ∀ T' ∈ decl.codataTypes, ∀ (ls₁ ls₂ : List (Level 0)) (hI' : decl.AsMany qs ls₁ ps)
      (as₁ as₂ : InstanceArgs 0 [] decl.scope),
      P T'.name (.inst T'.name qs ls₁ ps as₁) (.inst T'.name qs ls₂ ps as₂) →
      ∀ p r, Nest.CommonRelations (SameEquality sig ι) (Term.QualityAtLeast sig hI.sort.quality)
        (Sum.elim E P) p r →
      ∀ (m₁ m₂ : Name → Option NestLeaf) (ν₁ ν₂ : Nesting NestLeaf decl.scope),
        Nest.MarksRel₃ r (Nest.marks decl.names .inr) m₁ m₂ →
        Nesting.Drop₃ p r (innerNesting νs) @ν₁ @ν₂ →
        NestDesReads sig ι hI.sort.level.closedValue hI.sort.quality m₁ m₂ @ν₁ @ν₂
          ((T'.body hI.inst).substLevels hI'.levelSubst) as₁.toSubst as₂.toSubst)
    {s : Quality} {n : Nat} (hq : hI.sort.quality ≤ s) (hn : hI.sort.level.closedValue ≤ n)
    (hc : Nest.CommonRelations (SameEquality sig ι) (Term.QualityAtLeast sig hI.sort.quality) E p r)
    {t₁ t₂ : Nest NestLeaf} (ht : Nest.Drop₃ p r (.inst νs) t₁ t₂) :
    ∃ F, NestRel sig ι n (fun m _ => levelRel sig ι m) s t₁ A₁ F ∧
      NestRel sig ι n (fun m _ => levelRel sig ι m) s t₂ A₂ F := by
  have hE := IndexRel.generated.indexData (decl := decl) fun D B₁ B₂ h => (hP D B₁ B₂ h).2
  have hQ : ∀ D ∈ decl.names, ∀ B₁ B₂, P D B₁ B₂ → B₁.QualityAtLeast sig hI.sort.quality :=
    fun D hD B₁ B₂ hB => by
      obtain ⟨-, _, _, _, _, hl, -, rfl, -⟩ := hP D B₁ B₂ hB
      exact .inst hd h.1 hD hI hl
  have hA₀ : IndexRel.generated P D A₁ A₂ := .of_pair hA (.refl _) (.refl _)
  have hA₁ := (hE.isPer D).left hA₀
  have hA₂ := (hE.isPer D).right hA₀
  obtain ⟨v₁, v₂, hv, ht₁, ht₂⟩ := ht.inst_args
  have hv : Nest.CommonArgs (SameEquality sig ι) (Term.QualityAtLeast sig hI.sort.quality) E νs
      v₁ v₂ := ⟨p, r, hc, hv⟩
  -- The premises of the clauses for the relations and for the truths.
  have premises : ∀ {β : Type} {leaf : Family (Term 0 []) β → Name → NestLeaf},
      Family.CommonLeaves leaf →
      (∀ X Y : Family (Term 0 []) β, (∀ D b a, X D b a → Y D b a) →
        ∀ D A t u, leaf X D A t u → leaf Y D A t u) →
      ∃ S : Family (Term 0 []) β → CodataType decl.sorts decl.grades decl.levels decl.scope →
          Term 0 [] → ObsRel,
        (∀ v, v = v₁ ∨ v = v₂ → ∀ X : Family (Term 0 []) β, X.Respects (IndexRel.generated P) →
          ∀ T' ∈ decl.codataTypes, ∀ (ls' : List (Level 0)) (hI' : decl.AsMany qs ls' ps)
            (as' : InstanceArgs 0 [] decl.scope),
          IndexRel.generated P T'.name (.inst T'.name qs ls' ps as')
            (.inst T'.name qs ls' ps as') →
          NestDesRel sig ι hI.sort.level.closedValue (fun m _ => levelRel sig ι m) hI.sort.quality
            (Nest.marks decl.names (leaf X)) (Nesting.ofArgs v)
            ((T'.body hI.inst).substLevels hI'.levelSubst) as'.toSubst
            (S X T' (.inst T'.name qs ls' ps as'))) ∧
        CodataType.BlockRestricts decl.codataTypes (IndexRel.generated P) S ∧
        CodataType.BlockBisim decl.codataTypes (IndexRel.generated P) S ∧
        CodataType.BlockMono decl.codataTypes (IndexRel.generated P) S := by
    intro β leaf hleaf hmono
    obtain ⟨S, hS, hr, hb⟩ := IndexRel.generated.premises (P := P)
      (R := TypeDeclaration.ReadsDestructors sig ι hI leaf)
      (valid := fun D T => T ∈ decl.codataTypes ∧ D = T.name)
      (C := Nest.CommonArgs (SameEquality sig ι) (Term.QualityAtLeast sig hI.sort.quality) E νs)
      (pick := fun Q o₁ o₂ => ∃ S, Q S ∧ S o₁ o₂)
      (fun Q S hS hu => Math.Rel₂.ext_of_iff fun _ _ =>
        ⟨fun ⟨S', h', ho⟩ => hu S' h' ▸ ho, fun ho => ⟨S, hS, ho⟩⟩)
      (fun _ _ _ _ _ _ h h' => h.unique hd h') (fun _ _ h => h.left) (fun _ _ h => h.right)
      (fun v₁ v₂ hv X₁ X₂ h₁ h₂ h D T' ⟨hT', hD⟩ C₁ C₂ B₁ B₂ hp e₁ e₂ => by
        subst hD
        obtain ⟨-, l₁, l₂, a₁, a₂, hl₁, hl₂, rfl, rfl⟩ := hP _ _ _ hp
        have hI' := hI.levelEquiv hl₁.symm
        have hi₁ := hv.levelInvariant
        have hi₂ := hv.right.levelInvariant
        obtain ⟨p, r, hc, hν⟩ := hv
        obtain ⟨S, hS₁, hS₂⟩ := hS T' hT' l₁ l₂ hI' a₁ a₂ hp _ _ (hc.block hQ hleaf h₁ h₂ h)
          (Nest.marks decl.names (leaf X₁)) (Nest.marks decl.names (leaf X₂))
          (Nesting.ofArgs v₁) (Nesting.ofArgs v₂)
          (Nest.marks_rel₃_of_mem fun _ hD => ⟨hD, rfl, rfl⟩) (innerNesting_drop₃ hν)
          (Nest.marks_levelInvariant (hleaf.levelInvariant X₁))
          (Nest.marks_levelInvariant (hleaf.levelInvariant X₂))
          (Nesting.ofArgs_rel₃ hi₁) (Nesting.ofArgs_rel₃ hi₂)
        have side : ∀ {X : Family (Term 0 []) β} {v : List (Nest NestLeaf)}
            (_ : Nest.ListRel₃ (fun a _ _ => Term.LevelInvariant a) v v v)
            {l : List (Level 0)} (_ : Level.ListEquiv l₁ l) {a : InstanceArgs 0 [] decl.scope}
            {B : Term 0 []},
            NestDesRel sig ι hI.sort.level.closedValue (fun m _ => levelRel sig ι m)
              hI.sort.quality (Nest.marks decl.names (leaf X)) (Nesting.ofArgs v)
              ((T'.body hI.inst).substLevels hI'.levelSubst) a.toSubst S →
            Term.LevelEquiv (.inst T'.name qs l ps a) B →
            TypeDeclaration.ReadsDestructors sig ι hI leaf v X T' B S := by
          intro X v hv l hl a B h e
          cases e with
          | inst _ _ _ hl' ha =>
          have hI'' := hI'.levelEquiv (hl.trans hl')
          exact ⟨_, hI'', _, rfl, NestDesRel.levelEquiv hd (levelRel_levelInvariant_lt hd _) h
            (Destructors.substLevels_levelEquiv ((hl.trans hl').getFin hI'.levels hI''.levels) _)
            ha.toSubst (Nest.marks_rel₃ _ fun D _ _ hB => hleaf.levelInvariant X D _ _ hB)
            fun e x => Nest.All.rel₃
              (r := fun (x y _ : NestLeaf) => ∀ B B', Term.LevelEquiv B B' → x B = y B')
              (fun _ ha => ha) (Nesting.ofArgs_rel₃ hv e x)⟩
        exact ⟨S, side hi₁ (.refl _) hS₁ e₁, side hi₂ (hl₁.trans hl₂.symm) hS₂ e₂⟩) hv
    have hS' : ∀ v, v = v₁ ∨ v = v₂ → ∀ X : Family (Term 0 []) β,
        X.Respects (IndexRel.generated P) → ∀ T' ∈ decl.codataTypes, ∀ (ls' : List (Level 0))
          (hI' : decl.AsMany qs ls' ps) (as' : InstanceArgs 0 [] decl.scope),
        IndexRel.generated P T'.name (.inst T'.name qs ls' ps as')
          (.inst T'.name qs ls' ps as') →
        NestDesRel sig ι hI.sort.level.closedValue (fun m _ => levelRel sig ι m) hI.sort.quality
          (Nest.marks decl.names (leaf X)) (Nesting.ofArgs v)
          ((T'.body hI.inst).substLevels hI'.levelSubst) as'.toSubst
          (S X T' (.inst T'.name qs ls' ps as')) := fun v hv X hX T' hT' ls' hI' as' hA => by
      obtain ⟨l, hI'', a, e, h⟩ := hS v hv X hX _ T' ⟨hT', rfl⟩ _ hA
      cases e
      exact h
    have hr' : CodataType.BlockRestricts decl.codataTypes (IndexRel.generated P) S :=
      fun X hX T' hT' A hA _ _ => by rw [hr X hX _ T' ⟨hT', rfl⟩ A hA]
    refine ⟨S, hS', hr', fun X hX T' hT' A A' hA _ _ => by rw [hb X hX _ T' ⟨hT', rfl⟩ A A' hA],
      .of_restrict hE.isPer hr' fun X Y hX hY hXY T' hT' A hA o₁ o₂ => ?_⟩
    obtain ⟨ls', hI', as', rfl⟩ := hE.inst hI hA
    exact NestDesRel.mono hd (levelRel_isPer_lt hd _) (hS' v₁ (.inl rfl) X hX T' hT' ls' hI' as' hA)
      _ _ _ _ (hS' v₁ (.inl rfl) Y hY T' hT' ls' hI' as' hA)
      (Nest.marks_rel₃ _ fun D => hmono X Y hXY D)
      (fun _ x => Nest.rel₃_refl (fun _ _ _ _ h => h) _) o₁ o₂
  have plain : ∀ {v : List (Nest NestLeaf)}, v.all Nest.isPlain = true →
      ∀ {β : Type} {leaf : Family (Term 0 []) β → Name → NestLeaf} {X : Family (Term 0 []) β}
        {T' : CodataType decl.sorts decl.grades decl.levels decl.scope} {s : Quality}
        {L : Fin decl.levels → Level 0} {θ : Subst 0 [] decl.scope} {S : ObsRel},
      NestDesRel sig ι hI.sort.level.closedValue (fun m _ => levelRel sig ι m) s
        (Nest.marks decl.names (leaf X)) (Nesting.ofArgs v) ((T'.body hI.inst).substLevels L) @θ S →
      DesRel sig ι hI.sort.level.closedValue (fun m _ => levelRel sig ι m) s
        (fun i => ((T'.body hI.inst).nestAt decl.names i).map (leaf X))
        ((T'.body hI.inst).substLevels L) @θ S := by
    intro v hv β leaf X T' s L θ S h
    refine Eq.mp ?_ (h.desRel hd)
    congr 1
    funext i
    rw [Destructors.nestInAt_substLevels, Destructors.nestInAt_plain _ _ (Nesting.ofArgs_plain hv)]
  cases hκ : hI.sort.quality with
  | type =>
    obtain ⟨S, hS, hr, hb, hm⟩ := premises BlockFamily.commonLeaves
      fun X Y hXY D A t u h B hB => TermRel.computed_mono (fun v w => hXY D B (v, w)) (h B hB)
    rw [hκ] at hq hS
    cases Quality.eq_type_of_le hq
    have side : ∀ v, v = v₁ ∨ v = v₂ → ∀ t, t = .inst v ∨ t = .plain ∧ v.all Nest.isPlain = true →
        ∀ A, IndexRel.generated P D A A →
        NestRel sig ι n (fun m _ => levelRel sig ι m) .type t A
          ((CodataType.blockRel decl.codataTypes (IndexRel.generated P) S D A).computed sig ι) := by
      intro v hv t ht A hA
      obtain ⟨ls', as', hl, rfl⟩ := hE.support D A hA
      have hI' := hI.levelEquiv hl.symm
      have hκ' : hI'.sort.quality = .type := hκ
      have hle : hI'.sort.level.closedValue = hI.sort.level.closedValue :=
        Level.equal_closed_iff.1 (hI'.sort_levelEquiv hI rfl hl).2
      have hE' := hE.ofListEquiv hl.symm
      rcases ht with rfl | ⟨rfl, hp⟩
      · exact .levelLe hn (.codata h hI' rfl hadm rfl hκ' (Nat.le_of_eq hle) _ hE' hA S
          (hS v hv) hr hb hm.step)
      · exact .plain (Whnf.inst D qs _ ps _).computes (.levelLe hn (.univ rfl
          (.codata h hI' rfl hκ' hle _ hE' hA S (fun X hX T' hT' l hI'' a hA' =>
            plain hp (hS v hv X hX T' hT' l hI'' a hA')) hr hb hm.step)))
    refine ⟨_, side v₁ (.inl rfl) t₁ ht₁ A₁ hA₁, ?_⟩
    rw [CodataType.blockRel_eq hA₀]
    exact side v₂ (.inr rfl) t₂ ht₂ A₂ hA₂
  | prop =>
    obtain ⟨S, hS, hr, hb, hm⟩ := premises BlockTruths.commonLeaves
      fun X Y hXY D A t u h B hB => hXY D B () (h B hB)
    rw [hκ] at hS
    have side : ∀ v, v = v₁ ∨ v = v₂ → ∀ t, t = .inst v ∨ t = .plain ∧ v.all Nest.isPlain = true →
        ∀ A, IndexRel.generated P D A A →
        NestRel sig ι n (fun m _ => levelRel sig ι m) s t A
          fun _ _ => CodataType.blockTruth decl.codataTypes (IndexRel.generated P) S D A := by
      intro v hv t ht A hA
      obtain ⟨ls', as', hl, rfl⟩ := hE.support D A hA
      have hI' := hI.levelEquiv hl.symm
      have hκ' : hI'.sort.quality = .prop := hκ
      have hle : hI'.sort.level.closedValue = hI.sort.level.closedValue :=
        Level.equal_closed_iff.1 (hI'.sort_levelEquiv hI rfl hl).2
      have hE' := hE.ofListEquiv hl.symm
      rcases ht with rfl | ⟨rfl, hp⟩
      · exact .levelLe hn (.codataProp h hI' rfl hadm hκ' (Nat.le_of_eq hle) _ hE' hA S
          (hS v hv) hr hb hm.truthStep)
      · exact .plain (Whnf.inst D qs _ ps _).computes (.levelLe hn (.prop
          (.codata h hI' rfl hκ' hle _ hE' hA S (fun X hX T' hT' l hI'' a hA' =>
            plain hp (hS v hv X hX T' hT' l hI'' a hA')) hr hb hm.truthStep)))
    refine ⟨_, side v₁ (.inl rfl) t₁ ht₁ A₁ hA₁, ?_⟩
    rw [CodataType.blockTruth_eq hA₀]
    exact side v₂ (.inr rfl) t₂ ht₂ A₂ hA₂

/-! ### Data Types -/

/-- The graph reads the fields of the constructor `c` of a data type of a block at an instance `B`
of its type with the equality `S`, where `v` gives the nestings of the arguments and the family `X`
the relations at the positions of the block. -/
def TypeDeclaration.ReadsFields (sig : Signature) (ι : Interpretation)
    (hI : decl.AsMany qs ls ps) (leaf : Family (Term 0 []) β → Name → NestLeaf)
    (v : List (Nest NestLeaf)) (X : Family (Term 0 []) β)
    (c : Constructor decl.sorts decl.grades decl.levels decl.scope) (B : Term 0 [])
    (S : FieldsRel) : Prop :=
  ∃ (D : Name) (l : List (Level 0)) (hI' : decl.AsMany qs l ps)
    (as : InstanceArgs 0 [] decl.scope), B = .inst D qs l ps as ∧
    TelRel sig ι hI.sort.level.closedValue (fun m _ => levelRel sig ι m) hI.sort.quality
      ((c.fields hI.inst).nestInAt (Nest.marks decl.names (leaf X)) (Nesting.ofArgs v))
      (c.fieldsAt hI.inst hI'.levelSubst as) S

theorem TypeDeclaration.ReadsFields.unique (hd : sig.Distinct) {hI : decl.AsMany qs ls ps}
    {leaf : Family (Term 0 []) β → Name → NestLeaf} {v : List (Nest NestLeaf)}
    {X : Family (Term 0 []) β} {c : Constructor decl.sorts decl.grades decl.levels decl.scope}
    {B : Term 0 []} {S S' : FieldsRel} :
    TypeDeclaration.ReadsFields sig ι hI leaf v X c B S →
      TypeDeclaration.ReadsFields sig ι hI leaf v X c B S' → S = S' := by
  rintro ⟨D, l, hI', as, rfl, h⟩ ⟨D', l', hI'', as', e, h'⟩
  cases e
  exact Math.Rel₂.ext_of_iff (TelRel.unique hd (levelRel_isPer_lt hd _) h _ _ h')

/-- The equality of the terms of two instances of a data type is the same when the graph reads the
fields of the constructors of its block with the same equality at the arguments of the parameters
that vary that are equal beside the uniform arguments `a₁` and `a₂`. -/
theorem NestRel.data_of_pairs (hd : sig.Distinct) {hI : decl.AsMany qs ls ps} {D : Name}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} (h : sig.HasDataType D decl T)
    (hadm : decl.constraint hI.inst) {as₁ as₂ a₁ a₂ : InstanceArgs 0 [] decl.scope}
    {A₁ A₂ : Term 0 []}
    (hA : decl.EqualInstances sig ι hI.toAsMany (fun x => (hI.levelSubst x).closedValue)
      as₁ as₂ a₁ a₂ D A₁ A₂)
    (hS : ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors, ∀ bs₁ bs₂ : Args 0 [] decl.varyingParams,
      EqSubst sig ι ((decl.params hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
        ((a₁.uniform decl.varying).withVarying bs₁).toSubst
        ((a₂.uniform decl.varying).withVarying bs₂).toSubst →
      ∀ p r, Nest.CommonRelations (SameEquality sig ι) (Term.QualityAtLeast sig hI.sort.quality)
        (Sum.elim E (decl.EqualInstances sig ι hI.toAsMany
          (fun x => (hI.levelSubst x).closedValue) as₁ as₂ a₁ a₂)) p r →
      ∀ (m₁ m₂ : Name → Option NestLeaf) (ν₁ ν₂ : Nesting NestLeaf decl.scope),
        Nest.MarksRel₃ r (Nest.marks decl.names .inr) m₁ m₂ →
        Nesting.Drop₃ p r (innerNesting νs) @ν₁ @ν₂ →
        NestTelReads sig ι hI.sort.level.closedValue hI.sort.quality m₁ m₂ @ν₁ @ν₂
          ((c.fields hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
          ((as₁.uniform decl.varying).withVarying bs₁).toSubst
          ((as₂.uniform decl.varying).withVarying bs₂).toSubst)
    {s : Quality} {n : Nat} (hq : hI.sort.quality ≤ s) (hn : hI.sort.level.closedValue ≤ n)
    (hc : Nest.CommonRelations (SameEquality sig ι) (Term.QualityAtLeast sig hI.sort.quality) E p r)
    {t₁ t₂ : Nest NestLeaf} (ht : Nest.Drop₃ p r (.inst νs) t₁ t₂) :
    ∃ F, NestRel sig ι n (fun m _ => levelRel sig ι m) s t₁ A₁ F ∧
      NestRel sig ι n (fun m _ => levelRel sig ι m) s t₂ A₂ F := by
  let P := decl.EqualInstances sig ι hI.toAsMany (fun x => (hI.levelSubst x).closedValue)
    as₁ as₂ a₁ a₂
  have hE : decl.IndexData qs ls ps (IndexRel.generated P) :=
    IndexRel.generated.indexData fun D B₁ B₂ ⟨bs₁, bs₂, _, e₁, e₂⟩ => by
      obtain ⟨l₁, a₁, rfl, hl₁, -⟩ := decl.blockInstance_atLevels_subst_inv hI e₁.symm
      obtain ⟨l₂, a₂, rfl, hl₂, -⟩ := decl.blockInstance_atLevels_subst_inv hI e₂.symm
      exact ⟨l₁, l₂, a₁, a₂, hl₁.symm, hl₂.symm, rfl, rfl⟩
  have hQ : ∀ D ∈ decl.names, ∀ B₁ B₂, P D B₁ B₂ → B₁.QualityAtLeast sig hI.sort.quality :=
    fun D hD B₁ B₂ ⟨_, _, _, e, _⟩ => by
      obtain ⟨_, _, rfl, hl, -⟩ := decl.blockInstance_atLevels_subst_inv hI e.symm
      exact .inst hd h.1 hD hI hl.symm
  have hA₀ : IndexRel.generated P D A₁ A₂ := .of_pair hA (.refl _) (.refl _)
  have hA₁ := (hE.isPer D).left hA₀
  have hA₂ := (hE.isPer D).right hA₀
  obtain ⟨v₁, v₂, hv, ht₁, ht₂⟩ := ht.inst_args
  have hv : Nest.CommonArgs (SameEquality sig ι) (Term.QualityAtLeast sig hI.sort.quality) E νs
      v₁ v₂ := ⟨p, r, hc, hv⟩
  -- The premises of the clauses for the relations and for the truths.
  have premises : ∀ {β : Type} {leaf : Family (Term 0 []) β → Name → NestLeaf},
      Family.CommonLeaves leaf →
      (∀ X Y : Family (Term 0 []) β, (∀ D b a, X D b a → Y D b a) →
        ∀ D A t u, leaf X D A t u → leaf Y D A t u) →
      ∃ S : Family (Term 0 []) β → Constructor decl.sorts decl.grades decl.levels decl.scope →
          Term 0 [] → FieldsRel,
        (∀ v, v = v₁ ∨ v = v₂ → ∀ X : Family (Term 0 []) β, X.Respects (IndexRel.generated P) →
          ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors, ∀ (ls' : List (Level 0))
            (hI' : decl.AsMany qs ls' ps) (as' : InstanceArgs 0 [] decl.scope),
          IndexRel.generated P T'.name (.inst T'.name qs ls' ps as')
            (.inst T'.name qs ls' ps as') →
          TelRel sig ι hI.sort.level.closedValue (fun m _ => levelRel sig ι m) hI.sort.quality
            ((c.fields hI.inst).nestInAt (Nest.marks decl.names (leaf X)) (Nesting.ofArgs v))
            (c.fieldsAt hI.inst hI'.levelSubst as') (S X c (.inst T'.name qs ls' ps as'))) ∧
        DataType.BlockRestricts decl.dataTypes (IndexRel.generated P) S ∧
        DataType.BlockBisim decl.dataTypes (IndexRel.generated P) S ∧
        DataType.BlockMono decl.dataTypes (IndexRel.generated P) S := by
    intro β leaf hleaf hmono
    obtain ⟨S, hS, hr, hb⟩ := IndexRel.generated.premises (P := P)
      (R := TypeDeclaration.ReadsFields sig ι hI leaf)
      (valid := fun D c => ∃ T ∈ decl.dataTypes, D = T.name ∧ c ∈ T.constructors)
      (C := Nest.CommonArgs (SameEquality sig ι) (Term.QualityAtLeast sig hI.sort.quality) E νs)
      (pick := fun Q o₁ o₂ => ∃ S, Q S ∧ S o₁ o₂)
      (fun Q S hS hu => Math.Rel₂.ext_of_iff fun _ _ =>
        ⟨fun ⟨S', h', ho⟩ => hu S' h' ▸ ho, fun ho => ⟨S, hS, ho⟩⟩)
      (fun _ _ _ _ _ _ h h' => h.unique hd h') (fun _ _ h => h.left) (fun _ _ h => h.right)
      (fun v₁ v₂ hv X₁ X₂ h₁ h₂ h D c ⟨T', hT', hD, hct⟩ C₁ C₂ B₁ B₂ hp e₁ e₂ => by
        subst hD
        obtain ⟨bs₁, bs₂, hbs, e₁', e₂'⟩ := hp
        have hi₁ := hv.levelInvariant
        have hi₂ := hv.right.levelInvariant
        obtain ⟨p, r, hc, hν⟩ := hv

        obtain ⟨S, hS₁, hS₂⟩ := hS T' hT' c hct bs₁ bs₂ hbs _ _ (hc.block hQ hleaf h₁ h₂ h)
          (Nest.marks decl.names (leaf X₁)) (Nest.marks decl.names (leaf X₂))
          (Nesting.ofArgs v₁) (Nesting.ofArgs v₂)
          (Nest.marks_rel₃_of_mem fun _ hD => ⟨hD, rfl, rfl⟩) (innerNesting_drop₃ hν)
          (Nest.marks_levelInvariant (hleaf.levelInvariant X₁))
          (Nest.marks_levelInvariant (hleaf.levelInvariant X₂))
          (Nesting.ofArgs_rel₃ hi₁) (Nesting.ofArgs_rel₃ hi₂)
        rw [Telescope.nestInAt_atLevels] at hS₁ hS₂
        have side : ∀ {X : Family (Term 0 []) β} {v : List (Nest NestLeaf)}
            (_ : Nest.ListRel₃ (fun a _ _ => Term.LevelInvariant a) v v v)
            {a : InstanceArgs 0 [] decl.scope} {B : Term 0 []},
            TelRel sig ι hI.sort.level.closedValue (fun m _ => levelRel sig ι m) hI.sort.quality
              ((c.fields hI.inst).nestInAt (Nest.marks decl.names (leaf X)) (Nesting.ofArgs v))
              (((c.fields hI.inst).atLevels fun x => (hI.levelSubst x).closedValue).subst
                a.toSubst) S →
            Term.LevelEquiv (((decl.blockInstance hI.inst T'.name (.identity decl.scope)).atLevels
              fun x => (hI.levelSubst x).closedValue).subst a.toSubst) B →
            TypeDeclaration.ReadsFields sig ι hI leaf v X c B S := by
          intro X v hv a B h e
          obtain ⟨l, a', rfl, hl, hσ⟩ := decl.blockInstance_atLevels_subst_inv hI e
          have hI' := hI.levelEquiv hl
          have hΘ := ((c.fields hI.inst).closedValues_levelEquiv hI'.levelSubst hσ.symm).symm
          rw [← hl.closedValues hI.levels hI'.levels] at hΘ
          exact ⟨_, _, hI', _, rfl, TelRel.levelEquiv hd (levelRel_levelInvariant_lt hd _) h hΘ
            (Telescope.nestInAt_rel₃
              (r := fun (x y _ : NestLeaf) => ∀ B B', Term.LevelEquiv B B' → x B = y B')
              (Nest.marks_rel₃ _ fun D _ _ hB => hleaf.levelInvariant X D _ _ hB)
              (Nesting.ofArgs_rel₃
                (Nest.ListRel₃.diagonal (fun _ ha B B' hB => ha B B' hB) hv)) _)⟩
        exact ⟨S, side hi₁ hS₁ (e₁'.symm.trans e₁), side hi₂ hS₂ (e₂'.symm.trans e₂)⟩) hv
    have hS' : ∀ v, v = v₁ ∨ v = v₂ → ∀ X : Family (Term 0 []) β,
        X.Respects (IndexRel.generated P) → ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors,
        ∀ (ls' : List (Level 0)) (hI' : decl.AsMany qs ls' ps)
          (as' : InstanceArgs 0 [] decl.scope),
        IndexRel.generated P T'.name (.inst T'.name qs ls' ps as')
          (.inst T'.name qs ls' ps as') →
        TelRel sig ι hI.sort.level.closedValue (fun m _ => levelRel sig ι m) hI.sort.quality
          ((c.fields hI.inst).nestInAt (Nest.marks decl.names (leaf X)) (Nesting.ofArgs v))
          (c.fieldsAt hI.inst hI'.levelSubst as') (S X c (.inst T'.name qs ls' ps as')) :=
      fun v hv X hX T' hT' c hct ls' hI' as' hA => by
        obtain ⟨D, l, hI'', a, e, h⟩ := hS v hv X hX _ c ⟨T', hT', rfl, hct⟩ _ hA
        cases e
        exact h
    have hr' : DataType.BlockRestricts decl.dataTypes (IndexRel.generated P) S :=
      fun X hX T' hT' c hct A hA _ _ => by rw [hr X hX _ c ⟨T', hT', rfl, hct⟩ A hA]
    refine ⟨S, hS', hr', fun X hX T' hT' c hct A A' hA _ _ => by
        rw [hb X hX _ c ⟨T', hT', rfl, hct⟩ A A' hA],
      .of_restrict hE.isPer hr' fun X Y hX hY hXY T' hT' c hct A hA ts us => ?_⟩
    obtain ⟨ls', hI', as', rfl⟩ := hE.inst hI hA
    exact TelRel.mono hd (levelRel_isPer_lt hd _)
      (hS' v₁ (.inl rfl) X hX T' hT' c hct ls' hI' as' hA) _ _ _
      (hS' v₁ (.inl rfl) Y hY T' hT' c hct ls' hI' as' hA)
      (Telescope.nestInAt_rel₃ (r := fun (x y _ : NestLeaf) => ∀ A t u, x A t u → y A t u)
        (Nest.marks_rel₃ _ fun D => hmono X Y hXY D)
        (fun _ x => Nest.rel₃_refl (fun _ _ _ _ h => h) _) _) ts us
  have plain : ∀ {v : List (Nest NestLeaf)}, v.all Nest.isPlain = true →
      ∀ {β : Type} {leaf : Family (Term 0 []) β → Name → NestLeaf} {X : Family (Term 0 []) β}
        {c : Constructor decl.sorts decl.grades decl.levels decl.scope},
      (c.fields hI.inst).nestInAt (Nest.marks decl.names (leaf X)) (Nesting.ofArgs v) =
        fun i => ((c.fields hI.inst).nestAt decl.names i).map (leaf X) := by
    intro v hv β leaf X c
    exact funext fun i => Telescope.nestInAt_plain _ _ (Nesting.ofArgs_plain hv) _ i
  cases hκ : hI.sort.quality with
  | type =>
    obtain ⟨S, hS, hr, hb, hm⟩ := premises BlockFamily.commonLeaves
      fun X Y hXY D A t u h B hB => TermRel.computed_mono (fun v w => hXY D B (v, w)) (h B hB)
    rw [hκ] at hq hS
    cases Quality.eq_type_of_le hq
    have side : ∀ v, v = v₁ ∨ v = v₂ → ∀ t, t = .inst v ∨ t = .plain ∧ v.all Nest.isPlain = true →
        ∀ A, IndexRel.generated P D A A →
        NestRel sig ι n (fun m _ => levelRel sig ι m) .type t A
          ((DataType.blockRel decl.dataTypes (IndexRel.generated P) S D A).computed sig ι) := by
      intro v hv t ht A hA
      obtain ⟨ls', as', hl, rfl⟩ := hE.support D A hA
      have hI' := hI.levelEquiv hl.symm
      have hκ' : hI'.sort.quality = .type := hκ
      have hle : hI'.sort.level.closedValue = hI.sort.level.closedValue :=
        Level.equal_closed_iff.1 (hI'.sort_levelEquiv hI rfl hl).2
      have hE' := hE.ofListEquiv hl.symm
      rcases ht with rfl | ⟨rfl, hp⟩
      · exact .levelLe hn (.data h hI' rfl hadm rfl hκ' (Nat.le_of_eq hle) _ hE' hA S
          (hS v hv) hr hb hm.step)
      · exact .plain (Whnf.inst D qs _ ps _).computes (.levelLe hn (.univ rfl
          (.data h hI' rfl hκ' hle _ hE' hA S (fun X hX T' hT' c hct l hI'' a hA' =>
            plain hp ▸ hS v hv X hX T' hT' c hct l hI'' a hA') hr hb hm.step)))
    refine ⟨_, side v₁ (.inl rfl) t₁ ht₁ A₁ hA₁, ?_⟩
    rw [DataType.blockRel_eq hA₀]
    exact side v₂ (.inr rfl) t₂ ht₂ A₂ hA₂
  | prop =>
    obtain ⟨S, hS, hr, hb, hm⟩ := premises BlockTruths.commonLeaves
      fun X Y hXY D A t u h B hB => hXY D B () (h B hB)
    rw [hκ] at hS
    have side : ∀ v, v = v₁ ∨ v = v₂ → ∀ t, t = .inst v ∨ t = .plain ∧ v.all Nest.isPlain = true →
        ∀ A, IndexRel.generated P D A A →
        NestRel sig ι n (fun m _ => levelRel sig ι m) s t A
          fun _ _ => DataType.blockTruth decl.dataTypes (IndexRel.generated P) S D A := by
      intro v hv t ht A hA
      obtain ⟨ls', as', hl, rfl⟩ := hE.support D A hA
      have hI' := hI.levelEquiv hl.symm
      have hκ' : hI'.sort.quality = .prop := hκ
      have hle : hI'.sort.level.closedValue = hI.sort.level.closedValue :=
        Level.equal_closed_iff.1 (hI'.sort_levelEquiv hI rfl hl).2
      have hE' := hE.ofListEquiv hl.symm
      rcases ht with rfl | ⟨rfl, hp⟩
      · exact .levelLe hn (.dataProp h hI' rfl hadm hκ' (Nat.le_of_eq hle) _ hE' hA S
          (hS v hv) hr hb hm.truthStep)
      · exact .plain (Whnf.inst D qs _ ps _).computes (.levelLe hn (.prop
          (.data h hI' rfl hκ' hle _ hE' hA S (fun X hX T' hT' c hct l hI'' a hA' =>
            plain hp ▸ hS v hv X hX T' hT' c hct l hI'' a hA') hr hb hm.truthStep)))
    refine ⟨_, side v₁ (.inl rfl) t₁ ht₁ A₁ hA₁, ?_⟩
    rw [DataType.blockTruth_eq hA₀]
    exact side v₂ (.inr rfl) t₂ ht₂ A₂ hA₂

end

/-! ## Common Equality -/

mutual

/-- Two types that `held` relates at a sort have one common equality of their terms in the graph of
the nestings of a sort of its level and of a quality that bounds its own, at the nestings `t₁` and
`t₂`, which give the positions relations that are the same at the types that `E` relates at them,
the first of which is a type of a sort of this quality.
A position may also be left without relation, when the types that `E` relates at it have the same
equality in the graph of the types, which reads both types when no position has a relation. -/
theorem NestPos.nestRel (hd : sig.Distinct) {α : Type} {E : α → Term 0 [] → Term 0 [] → Prop}
    {use : NestUse} {κ : Universe 0} {τ₁ τ₂ : Nest α} {A₁ A₂ : Term 0 []} :
    NestPos sig ι E use κ τ₁ τ₂ A₁ A₂ → τ₁ = τ₂ → ∀ {s : Quality}, κ.quality ≤ s →
    ∀ {p r}, Nest.CommonRelations (SameEquality sig ι) (Term.QualityAtLeast sig s) E p r →
    ∀ {t₁ t₂ : Nest NestLeaf}, Nest.Drop₃ p r τ₁ t₁ t₂ →
    ∃ F, NestRel sig ι κ.level.closedValue (fun m _ => levelRel sig ι m) s t₁ A₁ F ∧
      NestRel sig ι κ.level.closedValue (fun m _ => levelRel sig ι m) s t₂ A₂ F
  | .plain h, _, _, hs, _, _, _, _, _, ht => by
    obtain ⟨w₁, w₂, F, h₁, h₂, hF₁, hF₂, -⟩ := h.fieldRel hs (Nat.le_refl _)
    obtain ⟨rfl, rfl⟩ := ht.eq_plain rfl
    exact ⟨F, .plain h₁ hF₁, .plain h₂ hF₂⟩
  | .direct (a := a) h h₁ h₂, _, s, hs, _, _, hc, _, _, ht => by
    cases ht with
    | plain ha =>
      cases ha with
      | direct ha =>
        obtain ⟨F, hF₁, hF₂⟩ := hc.common a ha _ _ h _ _ h₁ h₂
        exact ⟨F, .plain h₁.computes (hF₁.qualityLe hs), .plain h₂.computes (hF₂.qualityLe hs)⟩
    | direct hr =>
      have hs' := hc.first a _ _ hr _ _ h _ _ h₁
      have e : κ.quality = s := by
        cases hq : κ.quality with
        | type => exact (Quality.eq_type_of_le (hq ▸ hs)).symm
        | prop => exact (hs' hq).symm
      exact ⟨_, .direct ⟨_, e ▸ h₁⟩, (hc.same a _ _ hr _ _ h).1 ▸ .direct ⟨_, e ▸ h₂⟩⟩
  | .codata (νs₁ := νs) h hI hadm hls hκ _ _ _ P hF hP _ hS, hτ, _, hs, _, _, hc, _, _, ht => by
    have hs := hκ.1 ▸ hs
    exact NestRel.codata_of_pairs hd (hI := hI) (νs := νs) h hadm hF hP
      (fun T' hT' l₁ l₂ hI' a₁ a₂ hp _ _ hc' _ _ _ _ hm hν =>
        NestDesPos.nestDesReads hd (hS T' hT' l₁ l₂ hI' a₁ a₂ hp) rfl
          (by rw [Nest.inst.inj hτ]) hc' hm hν)
      hs (Nat.le_of_eq (Level.equal_closed_iff.1 hκ.2)) (hc.mono fun _ => .mono hs) ht
  | .data (decl := decl) (D := D) (as₁ := as₁) (as₂ := as₂) (νs₁ := νs) h hI hadm hls hκ _ a₁ a₂ _
      ha hS, hτ, _, hs, _, _, hc, _, _, ht => by
    have hs := hκ.1 ▸ hs
    exact NestRel.data_of_pairs hd (hI := hI) (νs := νs) h hadm (.self hI hls ha)
      (fun T' hT' c hct bs₁ bs₂ hbs _ _ hc' _ _ _ _ hm hν =>
        NestTelPos.nestTelReads hd (hS T' hT' c hct bs₁ bs₂ hbs) rfl
          (by rw [Nest.inst.inj hτ]) hc' hm hν)
      hs (Nat.le_of_eq (Level.equal_closed_iff.1 hκ.2)) (hc.mono fun _ => .mono hs) ht
termination_by structural h => h

/-- The graph of the nestings gives the destructors that `held` relates at a sort one common
equality, at relations of their positions that are the same at the types that `held` relates at
them, which are types of sorts of the quality of this sort. -/
theorem NestDesPos.nestDesReads (hd : sig.Distinct) {α : Type}
    {E : α → Term 0 [] → Term 0 [] → Prop} {use : NestUse} {κ : Universe 0}
    {m₁ m₂ : Name → Option α} {Γ : Scope} {ν₁ ν₂ : Nesting α Γ} {ns : List Name}
    {ds : Destructors 0 Γ ns} {θ₁ θ₂ : Subst 0 [] Γ} :
    NestDesPos sig ι E use κ m₁ m₂ @ν₁ @ν₂ ds @θ₁ @θ₂ → m₁ = m₂ → @ν₁ = @ν₂ →
    ∀ {p r}, Nest.CommonRelations (SameEquality sig ι) (Term.QualityAtLeast sig κ.quality) E p r →
    ∀ {l₁ l₂ : Name → Option NestLeaf} {μ₁ μ₂ : Nesting NestLeaf Γ},
      Nest.MarksRel₃ r m₁ l₁ l₂ → Nesting.Drop₃ p r @ν₁ @μ₁ @μ₂ →
      NestDesReads sig ι κ.level.closedValue κ.quality l₁ l₂ @μ₁ @μ₂ ds @θ₁ @θ₂
  | .nil, _, _, _, _, _, _, _, _, _, _, _ => fun _ _ _ _ => ⟨_, .nil, .nil⟩
  | .cons (ps := ps) (B := B) hν _ hΘ hκ hB hG, hm', hν', _, _, hc, _, _, _, _, hm, hμ => by
    obtain ⟨e₁, e₂⟩ := (Term.nest_drop₃ hm (Nesting.liftN_drop₃ ps.length hμ) B).eq_plain hν
    exact NestDesRel.of_plain_head hd ⟨Nat.le_refl _, rfl⟩ e₁ e₂ hΘ rfl rfl hκ hB
      (fun _ => rfl) (fun _ => rfl) fun f₁ f₂ hf =>
        NestDesPos.nestDesReads hd (hG f₁ f₂ hf) hm' (by rw [hν']) hc hm (Nesting.lift_drop₃ hμ)
  | .nested (ps := ps) (B := B) _ _ hΘ hκ hB hG, hm', hν', _, _, hc, l₁, _, μ₁, _, hm, hμ => by
    intro hM₁ hM₂ hι₁ hι₂
    have hdrop := Term.nest_drop₃ hm (Nesting.liftN_drop₃ ps.length hμ) B
    have hds := fun f₁ f₂ => NestDesPos.nestDesReads hd (hG f₁ f₂) hm' (by rw [hν']) hc hm
      (Nesting.lift_drop₃ hμ) hM₁ hM₂ (Nesting.lift_rel₃ hι₁) (Nesting.lift_rel₃ hι₂)
    have hBr : ∀ σ₁ σ₂, EqSubst sig ι _ σ₁ σ₂ → NestReads sig ι _ _ _ _ _ _ :=
      fun σ₁ σ₂ h _ _ => by
        obtain ⟨F, h₁, h₂⟩ := NestPos.nestRel hd (hB σ₁ σ₂ h) (by rw [hm', hν']) id
          (hc.mono fun _ => .mono hκ.1) hdrop
        exact ⟨F, h₁.levelLe (hκ.2 Fin.elim0), h₂.levelLe (hκ.2 Fin.elim0)⟩
    by_cases hp : B.nest l₁ (Nesting.liftN ps.length @μ₁) = .plain
    · have hp₂ := hdrop.plain_iff.1 hp
      rw [hp, hp₂] at hBr
      exact NestDesRel.of_dropped_head hd (Nat.le_refl _) hp hp₂ hΘ.validEqTelescope hκ hBr
        (fun σ₁ σ₂ h => (hB σ₁ σ₂ h).computes_isTypeOfSort hd) hds
    · exact NestDesRel.of_positioned_head hd (Nat.le_refl _) rfl rfl hp
        (fun h => hp (hdrop.plain_iff.2 h))
        (Term.nest_all hM₁ (Nesting.liftN_rel₃ _ hι₁) B)
        (Term.nest_all hM₂ (Nesting.liftN_rel₃ _ hι₂) B)
        hΘ.validEqTelescope rfl rfl hκ hBr (fun σ₁ σ₂ h =>
          have ⟨h₁, h₂⟩ := (hB σ₁ σ₂ h).isTypeOfSort hd fun h => hp (hdrop.eq_plain h).1
          ⟨⟨_, h₁⟩, _, h₂⟩) hds
termination_by structural h => h

/-- The graph of the nestings gives the fields that `held` relates at a sort one common equality, at
relations of their positions that are the same at the types that `held` relates at them, which are
types of sorts of the quality of this sort. -/
theorem NestTelPos.nestTelReads (hd : sig.Distinct) {α : Type}
    {E : α → Term 0 [] → Term 0 [] → Prop} {use : NestUse} {κ : Universe 0}
    {m₁ m₂ : Name → Option α} {Γ : Scope} {ν₁ ν₂ : Nesting α Γ} {ps : List Parameter}
    {Θ : Telescope 0 Γ ps} {κs : List (Universe 0)} {θ₁ θ₂ : Subst 0 [] Γ} :
    NestTelPos sig ι E use κ m₁ m₂ @ν₁ @ν₂ Θ κs @θ₁ @θ₂ → m₁ = m₂ → @ν₁ = @ν₂ →
    ∀ {p r}, Nest.CommonRelations (SameEquality sig ι) (Term.QualityAtLeast sig κ.quality) E p r →
    ∀ {l₁ l₂ : Name → Option NestLeaf} {μ₁ μ₂ : Nesting NestLeaf Γ},
      Nest.MarksRel₃ r m₁ l₁ l₂ → Nesting.Drop₃ p r @ν₁ @μ₁ @μ₂ →
      NestTelReads sig ι κ.level.closedValue κ.quality l₁ l₂ @μ₁ @μ₂ Θ @θ₁ @θ₂
  | .nil, _, _, _, _, _, _, _, _, _, _, _ => fun _ _ _ _ => ⟨_, .nil, .nil⟩
  | .cons (A := A) hν _ hκ hA _ hΘ, hm', hν', _, _, hc, _, _, _, _, hm, hμ => by
    intro hM₁ hM₂ hι₁ hι₂
    obtain ⟨e₁, e₂⟩ := (Term.nest_drop₃ hm hμ A).eq_plain hν
    obtain ⟨w₁, w₂, F, hc₁, hc₂, hF₁, hF₂, hFv⟩ := hA.fieldRel hκ.1 (hκ.2 Fin.elim0)
    refine TelRel.plain_both hd e₁ e₂ hc₁ hc₂ hF₁ hF₂ fun a₁ a₂ ha => ?_
    rw [Telescope.subst_lift_single_snoc, Telescope.subst_lift_single_snoc]
    exact NestTelPos.nestTelReads hd (hΘ a₁ a₂ (hFv a₁ a₂ ha)) hm' (by rw [hν']) hc hm
      (Nesting.lift_drop₃ hμ) hM₁ hM₂ (Nesting.lift_rel₃ hι₁) (Nesting.lift_rel₃ hι₂)
  | .nested (A := A) _ _ hκ hA _ hΘ, hm', hν', _, _, hc, l₁, _, μ₁, _, hm, hμ => by
    intro hM₁ hM₂ hι₁ hι₂
    have hdrop := Term.nest_drop₃ hm hμ A
    have hr : ∀ a₁ a₂, _ := fun a₁ a₂ => NestTelPos.nestTelReads hd (hΘ a₁ a₂) hm' (by rw [hν'])
      hc hm (Nesting.lift_drop₃ hμ) hM₁ hM₂ (Nesting.lift_rel₃ hι₁) (Nesting.lift_rel₃ hι₂)
    obtain ⟨F, h₁, h₂⟩ := NestPos.nestRel hd hA (by rw [hm', hν']) hκ.1 hc hdrop
    replace h₁ := h₁.levelLe (hκ.2 Fin.elim0)
    replace h₂ := h₂.levelLe (hκ.2 Fin.elim0)
    by_cases hp : A.nest l₁ @μ₁ = .plain
    · have hp₂ := hdrop.plain_iff.1 hp
      rw [hp] at h₁
      rw [hp₂] at h₂
      cases h₁ with | plain hc₁ hF₁ =>
      cases h₂ with | plain hc₂ hF₂ =>
      refine TelRel.plain_both hd hp hp₂ hc₁ hc₂ hF₁ hF₂ fun a₁ a₂ _ => ?_
      rw [Telescope.subst_lift_single_snoc, Telescope.subst_lift_single_snoc]
      exact hr a₁ a₂
    · refine TelRel.nested_both hd hp (fun h => hp (hdrop.plain_iff.2 h)) ⟨F, h₁, h₂⟩
        fun a₁ a₂ => ?_
      rw [Telescope.subst_lift_single_snoc, Telescope.subst_lift_single_snoc]
      exact hr a₁ a₂
termination_by structural h => h

end

/-- Two types that `held` relates at a sort have one common equality of their terms in the graph of
the types of this sort, when the types that `E` relates at the positions, which all satisfy `p`,
have the same equality. -/
theorem NestPos.nestRel_plain (hd : sig.Distinct) {α : Type}
    {E : α → Term 0 [] → Term 0 [] → Prop} {use : NestUse} {κ : Universe 0} {τ : Nest α}
    {A₁ A₂ : Term 0 []} {p : α → Prop} (hτ : Nest.All p τ)
    (hE : ∀ a, p a → ∀ B₁ B₂, E a B₁ B₂ → SameEquality sig ι B₁ B₂)
    (h : NestPos sig ι E use κ τ τ A₁ A₂) :
    ∃ F, NestRel sig ι κ.level.closedValue (fun m _ => levelRel sig ι m) κ.quality .plain A₁ F ∧
      NestRel sig ι κ.level.closedValue (fun m _ => levelRel sig ι m) κ.quality .plain A₂ F :=
  h.nestRel hd rfl id (r := fun _ _ _ => False) ⟨nofun, hE, nofun, nofun⟩ (.plain hτ)

end

end Sic.Core
