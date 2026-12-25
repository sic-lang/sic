module

public import Sic.Core.Soundness.Corecursors.NestedMaps.Mapped
public import Sic.Core.Soundness.Nesting.Positions.Induction
import Sic.Core.Meaning.Levels
import Sic.Core.Meaning.Levels.Results
import Sic.Core.Soundness.Closed
import Sic.Core.Soundness.DeclaredTypes
import Sic.Core.Soundness.Nesting.Positions
import Sic.Core.Soundness.Substitution
import Sic.Core.Substitution.Nesting
import Sic.Core.Syntax.Signature

/-!
# Positions Kept by the Maps

This module states that the positions of a type keep, below each declared type, the nestings that
the block of a corecursor gives them, as the maps of these types need: the declared types that hold
positions are strictly positive in them, and the results of their destructors and their fields have
the nestings that the positions of their arguments give.
At a proposition, any terms are resumptions of each other along such positions.
A type that holds types at its positions keeps them when it is mapped, which the resumption of a
term at one instance alone does not give at the instances that its observations reach.

ADE have no declared types, and no nesting.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {sig : Signature} {ι : Interpretation}

/-! ## Types with Kept Positions -/

/-- The type `A` is an instance of the type `D` of the block of an instance whose arguments are
`ā`, at levels equal to those of this instance and with its uniform arguments, up to the values of
their levels. -/
def TypeDeclaration.ReachedInstance (decl : TypeDeclaration) (qs : List Quality)
    (ls : List (Level 0)) (ps : List Grade) (as : InstanceArgs 0 [] decl.scope) (D : Name)
    (A : Term 0 []) : Prop :=
  ∃ (l : List (Level 0)) (_ : decl.AsMany qs l ps) (as' : InstanceArgs 0 [] decl.scope),
    A = .inst D qs l ps as' ∧ Level.ListEquiv l ls ∧ ∃ bs : Args 0 [] decl.varyingParams,
      InstanceArgs.LevelEquiv as' ((as.uniform decl.varying).withVarying bs)

theorem TypeDeclaration.ReachedInstance.levelEquiv {decl : TypeDeclaration} {qs : List Quality}
    {ls ls' : List (Level 0)} {ps : List Grade} {as as' : InstanceArgs 0 [] decl.scope} {D : Name}
    {A : Term 0 []} (h : decl.ReachedInstance qs ls ps as D A) (hls : Level.ListEquiv ls ls')
    (has : InstanceArgs.LevelEquiv as as') : decl.ReachedInstance qs ls' ps as' D A :=
  have ⟨l, hI, as₁, hA, hl, bs, h⟩ := h
  ⟨l, hI, as₁, hA, hl.trans hls, bs,
    h.trans (InstanceArgs.LevelEquiv.withVarying (has.split _).1 (Args.LevelEquiv.refl _))⟩

mutual

/-- The type `A` holds at each position `b` of the nesting `λ` a type of `E b`, and at each instance
with positions, the nestings that `q` gives the positions in the block of a corecursor, at the
instances of its block that `Z` holds of, which have its uniform arguments, and are all instances of
one type in a codata type. -/
inductive Term.Placed (sig : Signature) (ι : Interpretation) :
    {β : Type} → (β → Nest Name) → (β → Term 0 [] → Prop) → Nest β → Term 0 [] → Prop where
  /-- No position. -/
  | plain {β : Type} {q : β → Nest Name} {E : β → Term 0 [] → Prop} {A : Term 0 []} :
      Term.Placed sig ι q E .plain A
  /-- A position. -/
  | direct {β : Type} {q : β → Nest Name} {E : β → Term 0 [] → Prop} {b : β} {A : Term 0 []}
      (h : E b A) : Term.Placed sig ι q E (.direct b) A
  /-- An instance of a codata type, whose parameters with a position are uniform. -/
  | codata {β : Type} {q : β → Nest Name} {E : β → Term 0 [] → Prop} {νs : List (Nest β)}
      {A : Term 0 []} {decl : TypeDeclaration} {D : Name}
      {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls : List (Level 0)} {ps : List Grade} {as : InstanceArgs 0 [] decl.scope}
      (h : sig.HasCodataType D decl T) (hI : decl.AsMany qs ls ps)
      (hA : A = .inst D qs ls ps as)
      (hu : ∀ (e : Scope.Entry) (x : Var decl.scope e),
        Nesting.ofArgs (Nest.bindList q νs) x ≠ .plain → x.level < decl.uniformScope.length)
      (Z : Name → Term 0 [] → Prop) (hZ : Z D A)
      (hl : ∀ D A A', Term.LevelEquiv A A' → Z D A → Z D A')
      (hi : ∀ D' A, Z D' A → decl.ReachedInstance qs ls ps as D' A)
      (hk : ∀ T' ∈ decl.codataTypes, ∀ (l : List (Level 0)) (hI' : decl.AsMany qs l ps)
        (as' : InstanceArgs 0 [] decl.scope), Z T'.name (.inst T'.name qs l ps as') →
        CodataPositions q νs hI T' hI' as')
      (step : ∀ T' ∈ decl.codataTypes, ∀ (l : List (Level 0)) (hI' : decl.AsMany qs l ps)
        (as' : InstanceArgs 0 [] decl.scope), Z T'.name (.inst T'.name qs l ps as') →
        ∀ f o : Observations, Observed sig ι (Nest.marks decl.names .inr) (innerNesting νs)
          ((T'.body hI.inst).substLevels hI'.levelSubst) as'.toSubst f o →
        ∀ (d : Name) (p q' ς : Grade) (ps' : List Parameter) (Ξ : Scope) (Θ : Telescope 0 Ξ ps')
          (B : Term 0 (Ξ.extend ps'.length)) (ψ : ResultOwnership Grade ps'.length)
          (hpos : ((T'.body hI.inst).substLevels hI'.levelSubst).Pos d p q' ς Ξ Θ B ψ)
          (ts₀ ts : Args 0 [] ps'),
        EqSubst sig ι (Context.empty.append (Θ.subst (hpos.obsSubst f as'.toSubst))) ts₀.toSubst
          ts.toSubst →
        Term.Placed sig ι (innerBase q νs) (Sum.elim E Z)
          (B.nest (Nest.marks decl.names .inr)
            (Nesting.liftN ps'.length (hpos.nesting (innerNesting νs))))
          (B.subst (Subst.append (hpos.obsSubst f as'.toSubst) ts₀.toSubst))) :
      Term.Placed sig ι q E (.inst νs) A
  /-- An instance of a data type, whose parameters with a position are uniform. -/
  | data {β : Type} {q : β → Nest Name} {E : β → Term 0 [] → Prop} {νs : List (Nest β)}
      {A : Term 0 []} {decl : TypeDeclaration} {D : Name}
      {T : DataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls : List (Level 0)} {ps : List Grade} {as : InstanceArgs 0 [] decl.scope}
      (h : sig.HasDataType D decl T) (hI : decl.AsMany qs ls ps)
      (hA : A = .inst D qs ls ps as)
      (hu : ∀ (e : Scope.Entry) (x : Var decl.scope e),
        Nesting.ofArgs (Nest.bindList q νs) x ≠ .plain → x.level < decl.uniformScope.length)
      (Z : Name → Term 0 [] → Prop) (hZ : Z D A)
      (hl : ∀ D A A', Term.LevelEquiv A A' → Z D A → Z D A')
      (hi : ∀ D' A, Z D' A → decl.ReachedInstance qs ls ps as D' A)
      (hk : ∀ T' ∈ decl.dataTypes, ∀ (l : List (Level 0)) (hI' : decl.AsMany qs l ps)
        (as' : InstanceArgs 0 [] decl.scope), Z T'.name (.inst T'.name qs l ps as') →
        DataPositions q νs hI T' hI' as')
      (step : ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors, ∀ (l : List (Level 0))
        (hI' : decl.AsMany qs l ps) (as' : InstanceArgs 0 [] decl.scope),
        Z T'.name (.inst T'.name qs l ps as') →
          Telescope.Placed sig ι (innerBase q νs) (Sum.elim E Z) (Nest.marks decl.names .inr)
            (innerNesting νs) ((c.fields hI.inst).substLevels hI'.levelSubst) as'.toSubst) :
      Term.Placed sig ι q E (.inst νs) A

/-- The type of each field of the telescope `Θ` holds its positions, `Term.Placed`, at any terms of
the fields before it. -/
inductive Telescope.Placed (sig : Signature) (ι : Interpretation) :
    {β : Type} → (β → Nest Name) → (β → Term 0 [] → Prop) → (Name → Option β) → {Γ : Scope} →
      Nesting β Γ → {ps : List Parameter} → Telescope 0 Γ ps → Subst 0 [] Γ → Prop where
  /-- No field. -/
  | nil {β : Type} {q : β → Nest Name} {E : β → Term 0 [] → Prop} {m : Name → Option β}
      {Γ : Scope} {ν : Nesting β Γ} {θ : Subst 0 [] Γ} :
      Telescope.Placed sig ι q E m @ν .nil @θ
  /-- A field, followed by the fields at any term of it. -/
  | cons {β : Type} {q : β → Nest Name} {E : β → Term 0 [] → Prop} {m : Name → Option β}
      {Γ : Scope} {ν : Nesting β Γ} {θ : Subst 0 [] Γ} {q' : Grade} {p : Parameter}
      {ps : List Parameter} {A : Term 0 Γ} {Θ : Telescope 0 (.var :: Γ) ps}
      (h : Term.Placed sig ι q E (A.nest m @ν) (A.subst θ))
      (hs : ∀ b t, (A.nest m @ν = .plain → ValidEqTerm₀ sig ι b t (A.subst θ)) →
        Telescope.Placed sig ι q E m (Nesting.lift @ν) Θ (Subst.snoc (e := .var) θ b)) :
      Telescope.Placed sig ι q E m @ν (.cons q' p A Θ) @θ

end

/-! ## Resumption at a Proposition -/

mutual

/-- Any term of a proposition with positions resumes any other, when the action of each position
relates any terms of a proposition. -/
theorem Term.Placed.res (hd : sig.Distinct) {k : Prop} {e : Bool} {β : Type} {q : β → Nest Name}
    {E : β → Term 0 [] → Prop} {a : ResumeAction β} {ν : Nest β} {A : Term 0 []}
    (ha : ∀ b A, E b A → (∃ n, A.IsTypeOfSort sig .prop n) → ∀ x y, a b A x y) :
    Term.Placed sig ι q E ν A → ν ≠ .plain → (∃ n, A.IsTypeOfSort sig .prop n) →
      ∀ x y, Res sig ι k e q a ν A x y
  | .plain, hν, _, _, _ => absurd rfl hν
  | .direct h, _, hA, x, y => .direct (ha _ _ h hA x y)
  | .codata h hI hA _ Z hZ hl _ hk step, _, hs, x, y => by
    have hκ : hI.sort.quality = .prop := by
      obtain ⟨n, hn⟩ := hs
      subst hA
      exact ((Term.IsTypeOfSort.inst h.1 (h.2.2 ▸ TypeDeclaration.codata_name_mem_names h.2.1) hI
        rfl).unique hd hn).1
    refine .codataProp h hI hA hκ Z hZ hl (fun _ => hk) (fun _ => Eq)
      (fun _ _ _ _ _ _ o => ⟨o, rfl⟩) ?_
    rintro T' hT' l hI' as' hz o _ rfl hq f hf d p q' ς ps' Ξ Θ B ψ hpos ts₀ ts hts _ hprop
    have hp := hprop (hq _ _ _ _ _ _ _ _ _ hpos)
    rcases Decidable.em (B.nest (Nest.marks _ .inr)
      (Nesting.liftN ps'.length (hpos.nesting (innerNesting _))) = .plain) with hB | hB
    · rw [hB]
      exact .plain (.inr fun _ => .rfl)
    · refine Term.Placed.res hd ?_
        (step T' hT' l hI' as' hz f o hf d p q' ς ps' Ξ Θ B ψ hpos ts₀ ts hts) hB (hp hB) _ _
      rintro (b | D') A hE hA x y
      · exact ha b A hE hA x y
      · exact hE
  | .data h hI hA _ Z hZ hl _ hk step, _, hs, x, y => by
    have hκ : hI.sort.quality = .prop := by
      obtain ⟨n, hn⟩ := hs
      subst hA
      exact ((Term.IsTypeOfSort.inst h.1 (h.2.2 ▸ TypeDeclaration.name_mem_names h.2.1) hI
        rfl).unique hd hn).1
    refine .dataProp h hI hA hκ Z hZ hl (fun _ => hk) (fun _ _ => Eq)
      (fun _ _ _ _ _ _ _ ts _ _ => ⟨ts, rfl, rfl⟩) ?_
    rintro T' hT' c hc l hI' as' ts _ hz rfl hn
    refine Telescope.Placed.resFields hd ?_ (step T' hT' c hc l hI' as' hz) ts hn
    rintro (b | D') A hE hA x y
    · exact ha b A hE hA x y
    · exact hE

/-- Any terms of the fields of a proposition resume themselves. -/
theorem Telescope.Placed.resFields (hd : sig.Distinct) {k : Prop} {e : Bool} {β : Type}
    {q : β → Nest Name} {E : β → Term 0 [] → Prop} {a : ResumeAction β} {m : Name → Option β}
    {Γ : Scope} {ν : Nesting β Γ} {ps : List Parameter} {Θ : Telescope 0 Γ ps} {θ : Subst 0 [] Γ}
    (ha : ∀ b A, E b A → (∃ n, A.IsTypeOfSort sig .prop n) → ∀ x y, a b A x y) :
    Telescope.Placed sig ι q E m @ν Θ @θ → ∀ ts : Terms 0 [], ts.length = ps.length →
      ResFields sig ι k e True q a m @ν Θ @θ ts ts
  | .nil, .nil, _ => .nil
  | .cons (A := A) h hs, .cons t ts, hn => by
    refine .cons (fun hp => ?_) (fun _ => rfl) fun b hb =>
      Telescope.Placed.resFields hd ha (hs b t hb) ts (Nat.succ.inj hn)
    rcases Decidable.em (A.nest m @ν = .plain) with hA | hA
    · rw [hA]
      exact .plain (.inr fun _ => .rfl)
    · exact Term.Placed.res hd ha h hA (hp trivial hA) _ _
  | .nil, .cons _ _, hn | .cons _ _, .nil, hn => nomatch hn

end

/-! ## Levels -/

theorem Term.Placed.levelEquiv {β : Type} {q : β → Nest Name} {E : β → Term 0 [] → Prop}
    (hE : ∀ b A A', E b A → Term.LevelEquiv A A' → E b A') {ν : Nest β} {A A' : Term 0 []}
    (h : Term.Placed sig ι q E ν A) (hA : Term.LevelEquiv A A') : Term.Placed sig ι q E ν A' := by
  cases h with
  | plain => exact .plain
  | direct h => exact .direct (hE _ _ _ h hA)
  | codata h hI e hu Z hZ hl hi hk step =>
    subst e
    obtain ⟨_, _, rfl, hls, has⟩ := hA.inst_inv_left
    exact .codata h (hI.levelEquiv hls) rfl hu Z (hl _ _ _ hA hZ) hl
      (fun D' A hz => (hi D' A hz).levelEquiv hls has) hk step
  | data h hI e hu Z hZ hl hi hk step =>
    subst e
    obtain ⟨_, _, rfl, hls, has⟩ := hA.inst_inv_left
    exact .data h (hI.levelEquiv hls) rfl hu Z (hl _ _ _ hA hZ) hl
      (fun D' A hz => (hi D' A hz).levelEquiv hls has) hk step

theorem Telescope.Placed.levelEquiv {β : Type} {q : β → Nest Name} {E : β → Term 0 [] → Prop}
    (hE : ∀ b A A', E b A → Term.LevelEquiv A A' → E b A') {m : Name → Option β} :
    {Γ : Scope} → {ν : Nesting β Γ} → {ps : List Parameter} → {Θ Θ' : Telescope 0 Γ ps} →
      {θ θ' : Subst 0 [] Γ} → Telescope.Placed sig ι q E m @ν Θ @θ → Telescope.LevelEquiv Θ Θ' →
      Subst.LevelEquiv θ θ' → Telescope.Placed sig ι q E m @ν Θ' @θ'
  | _, _, _, _, _, _, _, .nil, .nil, _ => .nil
  | _, _, _, _, _, _, _, .cons h hs, .cons _ _ hA hΘ, hθ => by
    have hA' := hA.subst hθ
    refine .cons (hA.nest m ▸ h.levelEquiv hE hA') fun b t hb =>
      Telescope.Placed.levelEquiv hE (hs b t fun hp => ?_) hΘ (hθ.snoc (Term.LevelEquiv.refl b))
    exact (hb ((hA.nest m).symm.trans hp)).levelEquiv (Term.LevelEquiv.refl _)
      (Term.LevelEquiv.refl _) hA'.symm

/-! ## Positions Kept by a Mapped Type -/

theorem exists_elim {β : Type} (E : β → Term 0 [] → Term 0 [] → Prop)
    (P : Name → Term 0 [] → Term 0 [] → Prop) : (fun b A => ∃ B, Sum.elim E P b A B) =
      Sum.elim (fun b A => ∃ B, E b A B) fun D A => ∃ B, P D A B :=
  funext fun b => by cases b <;> rfl

variable (sig ι) in
/-- The property of the induction for a type: it keeps its positions when it is mapped at them. -/
abbrev PlacedMotive : PosMotive := fun {β} E ν A _ => ∀ g : β → Nest Position,
  (∀ b A A' B, E b A B → Term.LevelEquiv A A' → E b A' B) →
  A.InstancesAt (ν.bind fun b => (g b).source) → A.Mapped (sig.interpret ι) (ν.bind g) →
    Term.Placed sig ι (fun b => (g b).source) (fun b A => ∃ B, E b A B) ν A

variable (sig ι) in
/-- The property of the induction for the fields of a constructor: they keep their positions when
they are mapped at them. -/
abbrev PlacedFieldsMotive : PosFieldsMotive := fun {β} E m {Γ} ν {_} Θ θ _ =>
  ∀ (g : β → Nest Position) (Λ : Nesting Name Γ),
    (∀ b A A' B, E b A B → Term.LevelEquiv A A' → E b A' B) →
    (∀ (e : Scope.Entry) (x : Var Γ e), (θ x).InstancesAt (Λ x)) →
    (∀ i, Θ.nestInAt (fun _ => none) @Λ i = (Θ.nestInAt m @ν i).bind fun b => (g b).source) →
    Telescope.Mapped (sig.interpret ι) g m @ν Θ θ →
    Telescope.Placed sig ι (fun b => (g b).source) (fun b A => ∃ B, E b A B) m @ν Θ @θ

theorem PosInduction.placed (hd : sig.Distinct) {e : Bool} :
    PosInduction sig ι e (PlacedMotive sig ι) (PlacedFieldsMotive sig ι) where
  plain := fun _ _ _ _ => .plain
  direct h := fun _ _ _ _ => .direct ⟨_, h⟩
  codata {β E decl D T qs ls ls₂ ps as as₂ νs} h hI _ hls P hP hl hu hS := by
    intro g hE hin hm
    have hF := fun (T' : CodataType decl.sorts decl.grades decl.levels decl.scope)
      (hT' : T' ∈ decl.codataTypes) (l : List (Level 0)) (hI' : decl.AsMany qs l ps)
      (as' : InstanceArgs 0 [] decl.scope) (B : Term 0 [])
      (hPB : P T'.name (.inst T'.name qs l ps as') B) => by
      have hpos := hm.codataPositions (ls' := l) (as' := as') hd.interpret h.interpret hI
        (InstanceArgs.instancesAt_of_ofArgs hin)
      refine hpos.2 hI' (fun e x hx => ?_) T' hT' (hu _ _ _ hPB).1
      obtain ⟨-, bs₁, -, h₁, -⟩ := hu _ _ _ hPB
      cases h₁ with
      | inst _ _ _ _ ha =>
      exact ha.symm.toSubst_of_uniform x (hpos.1 e x hx)
    refine .codata h hI rfl ?_ (fun D A => ∃ B, P D A B) ⟨_, hP⟩
      (fun D A A' hA ⟨B, hB⟩ => ⟨B, hl _ _ _ _ _ hB hA (.refl _)⟩) ?_ ?_ ?_
    · exact (hm.codataPositions (ls' := ls) (as' := as) hd.interpret h.interpret hI
        (InstanceArgs.instancesAt_of_ofArgs hin)).1
    · rintro D' A ⟨B, hB⟩
      obtain ⟨-, bs₁, _, h₁, -⟩ := hu _ _ _ hB
      obtain ⟨l, as', rfl, hls', has'⟩ := h₁.symm.inst_inv_left
      exact ⟨l, hI.levelEquiv hls', as', rfl, hls'.symm, bs₁, has'.symm⟩
    · rintro T' hT' l hI' as' ⟨B, hB⟩
      exact (hF T' hT' l hI' as' B hB).1
    · rintro T' hT' l hI' as' ⟨B₀, hB⟩ f o hf d p q' ς ps' Ξ Θ B ψ hpos ts₀ ts hts
      obtain ⟨-, _, bs₂, -, h₂⟩ := hu _ _ _ hB
      obtain ⟨l₂, as₂', rfl, -, -⟩ := h₂.symm.inst_inv_left
      have hk := hF T' hT' l hI' as' _ hB
      obtain ⟨us, hus, hts'⟩ : ∃ us : Args 0 [] ps',
          ((e → B.nest (Nest.marks decl.names .inr)
            (Nesting.liftN ps'.length (hpos.nesting (innerNesting νs))) = .plain) → us = ts) ∧
          (e → B.nest (Nest.marks decl.names .inr)
            (Nesting.liftN ps'.length (hpos.nesting (innerNesting νs))) ≠ .plain → us = ts₀) :=
        if h : e → B.nest (Nest.marks decl.names .inr)
            (Nesting.liftN ps'.length (hpos.nesting (innerNesting νs))) = .plain then
          ⟨ts, fun _ => rfl, fun he hn => absurd (h he) hn⟩
        else ⟨ts₀, fun h' => absurd h' h, fun _ _ => rfl⟩
      have hr := hS T' hT' l l₂ hI' as' as₂' hB f o
        (fun hpos hp ts us hts => (hf _ _ _ _ _ _ _ _ _ hpos hp ts us hts).1) hpos ts₀ ts hts us
        hus hts' (Sum.elim g fun _ => Nest.nextOf decl (Nest.bindList g νs))
      rw [Nest.source_innerNext, ← hpos.nest_of_nestInAt (·.bind _) hk.1.1.2] at hr
      have hr := hr (fun
        | .inl b => hE b
        | .inr D' => fun A A' B hB hA => hl _ _ _ _ _ hB hA (.refl _)) ?_ (hk.2 hpos f ts₀.toSubst)
      · rw [exists_elim] at hr
        exact hr
      · rw [← Term.subst_append]
        exact Term.instancesAt_subst _ (Term.instancesAt_nest_subst _ _
          (Subst.liftN_instancesAt _ _ (hpos.instancesAt_obsSubst
            (InstanceArgs.instancesAt_toSubst _ _ hk.1.2))) B)
  data {β E decl D T qs ls₁ ls₂ ps as₁ as₂ νs} h hI hls hdir a₁ a₂ hctx ha hS := by
    intro g hE hin hm
    have hF := fun (T' : DataType decl.sorts decl.grades decl.levels decl.scope)
      (hT' : T' ∈ decl.dataTypes) (l : List (Level 0)) (hI' : decl.AsMany qs l ps)
      (as' : InstanceArgs 0 [] decl.scope) (bs₁ : Args 0 [] decl.varyingParams)
      (ha : InstanceArgs.LevelEquiv as' ((as₁.uniform decl.varying).withVarying bs₁)) => by
      have hpos := hm.dataPositions (ls' := l) (as' := as') hd.interpret h.interpret hI
        (InstanceArgs.instancesAt_of_ofArgs hin)
      refine hpos.2 T' hT' hI' fun e x hx => ?_
      exact ha.symm.toSubst_of_uniform x (hpos.1 e x hx)
    let ρ := fun x => (hI.levelSubst x).closedValue
    have hz : ∀ (D' : Name) (l : List (Level 0)) (_ : decl.AsMany qs l ps)
        (as' : InstanceArgs 0 [] decl.scope) (B : Term 0 []),
        decl.EqualInstances sig ι hI.toAsMany ρ as₁ as₂ a₁ a₂ D' (.inst D' qs l ps as') B →
        ∃ bs₁ bs₂ : Args 0 [] decl.varyingParams,
          EqSubst sig ι ((decl.params hI.inst).atLevels ρ)
            ((a₁.uniform decl.varying).withVarying bs₁).toSubst
            ((a₂.uniform decl.varying).withVarying bs₂).toSubst ∧
          Level.ListEquiv l (List.ofFn fun i => Level.ofNat (ρ i)) ∧
          InstanceArgs.LevelEquiv as' ((as₁.uniform decl.varying).withVarying bs₁) := by
      rintro D' l _ as' B ⟨bs₁, bs₂, hb, h₁, -⟩
      rw [TypeDeclaration.blockInstance_atLevels_toSubst] at h₁
      cases h₁ with
      | inst _ _ _ hl ha => exact ⟨bs₁, bs₂, hb, hl, ha⟩
    let Z := fun D' A => ∃ B, decl.EqualInstances sig ι hI.toAsMany ρ as₁ as₂ a₁ a₂ D' A B
    have hl : ∀ D A A', Term.LevelEquiv A A' → Z D A → Z D A' := fun D A A' hA ⟨B, hB⟩ =>
      ⟨B, TypeDeclaration.EqualInstances.levelEquiv (.refl _) (.refl _) hB hA (.refl _)⟩
    have hL : Level.ListEquiv (List.ofFn fun i => Level.ofNat (ρ i)) ls₁ :=
      Level.ListEquiv.of_getFin (by simp) hI.levels fun i => by
        rw [List.getFin_ofFn]
        exact Level.ofNat_closedValue _
    refine .data h hI rfl ?_ Z ⟨.inst D qs ls₂ ps as₂, ?_⟩ hl ?_ ?_ ?_
    · exact (hm.dataPositions (ls' := ls₁) (as' := as₁) hd.interpret h.interpret hI
        (InstanceArgs.instancesAt_of_ofArgs hin)).1
    · refine ⟨as₁.varying decl.varying, as₂.varying decl.varying, ha, ?_, ?_⟩
      all_goals rw [TypeDeclaration.blockInstance_atLevels_toSubst, InstanceArgs.withVarying_split]
      all_goals refine .inst _ _ _ ?_ (.refl _)
      · exact hL.symm
      · exact hls.symm.trans hL.symm
    · rintro D' A ⟨B, bs₁, _, -, h₁, -⟩
      rw [TypeDeclaration.blockInstance_atLevels_toSubst] at h₁
      obtain ⟨l, as', rfl, hls', has'⟩ := h₁.symm.inst_inv_left
      have hl' := hL.symm.trans hls'
      exact ⟨l, hI.levelEquiv hl', as', rfl, hl'.symm, bs₁, has'.symm⟩
    · rintro T' hT' l hI' as' ⟨B, hB⟩
      obtain ⟨bs₁, _, _, _, ha⟩ := hz _ _ hI' _ _ hB
      exact (hF T' hT' l hI' as' bs₁ ha).1
    · rintro T' hT' c hc l hI' as' ⟨B, hB⟩
      obtain ⟨bs₁, bs₂, hb, hl', ha⟩ := hz _ _ hI' _ _ hB
      have hk := hF T' hT' l hI' as' bs₁ ha
      have hk' := hF T' hT' _ (hI'.levelEquiv hl') _ bs₁ (.refl _)
      have hr := hS T' hT' c hc bs₁ bs₂ hb
        (Sum.elim g fun _ => Nest.nextOf decl (Nest.bindList g νs))
        (Nesting.ofArgs (Nest.bindList (fun b => (g b).source) νs)) (fun
          | .inl b => hE b
          | .inr D' => fun A A' B hB hA =>
            TypeDeclaration.EqualInstances.levelEquiv (.refl _) (.refl _) hB hA (.refl _))
        (InstanceArgs.instancesAt_toSubst _ _ hk'.1.2)
      rw [Nest.source_innerNext] at hr
      have hLs : (hI'.levelEquiv hl').levelSubst = fun i => Level.ofNat (ρ i) :=
        List.getFin_ofFn _ _
      have hn := (hk'.1.1 c hc).2
      have hm' := hk'.2 c hc
      rw [hLs] at hn hm'
      have hr := hr hn hm'
      rw [exists_elim] at hr
      exact hr.levelEquiv (fun
          | .inl b => fun A A' ⟨B, hB⟩ hA => ⟨B, hE b _ _ _ hB hA⟩
          | .inr D' => fun A A' h hA => hl D' A A' hA h)
        (Telescope.substLevels_levelEquiv (fun i =>
          (congrFun hLs i) ▸ hl'.symm.getFin (hI'.levelEquiv hl').levels hI'.levels i) _)
        ha.symm.toSubst
  nil := fun _ _ _ _ _ _ => .nil
  cons {β E m Γ ν ps q p A Θ θ₁ θ₂} hA hΘ := by
    intro g Λ hE hin hn hm
    refine .cons (hA g hE ?_ hm.1) fun b t hb => hΘ b t hb g (Nesting.lift @Λ) hE (fun _ x => ?_)
      (fun i => hn (i + 1)) (hm.2 b)
    · have h0 : A.nest (fun _ => none) @Λ = _ := hn 0
      exact h0 ▸ Term.instancesAt_nest_subst _ _ hin A
    · cases x with
      | zero => trivial
      | succ x => exact hin _ x

/-- A type that holds types at its positions, `NestPos`, and that is mapped at them keeps there the
nestings that these positions have in the block of the corecursor. -/
theorem NestPos.placed (hd : sig.Distinct) {β : Type} {E : β → Term 0 [] → Term 0 [] → Prop}
    (hE : ∀ b A₁ A₂ A₁' A₂', E b A₁ A₂ → Term.LevelEquiv A₁ A₁' → Term.LevelEquiv A₂ A₂' →
      E b A₁' A₂') {use : NestUse} {κ : Universe 0} {ν ν₂ : Nest β} {A₁ A₂ : Term 0 []}
    (h : NestPos sig ι E use κ ν ν₂ A₁ A₂) (g : β → Nest Position)
    (hin : A₁.InstancesAt (ν.bind fun b => (g b).source))
    (hm : A₁.Mapped (sig.interpret ι) (ν.bind g)) :
    Term.Placed sig ι (fun b => (g b).source) (fun b A => ∃ B, E b A B) ν A₁ :=
  NestPos.induction hd (PosInduction.placed hd) hE h g
    (fun b _ _ _ h hA => hE b _ _ _ _ h hA (.refl _)) hin hm

end Sic.Core
