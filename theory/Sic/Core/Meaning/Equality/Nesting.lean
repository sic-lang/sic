module

public import Sic.Core.Meaning
public import Sic.Core.Nesting.Relation
import Sic.Core.Meaning.Equality.Properties
import Sic.Core.Meaning.Levels
import Sic.Core.Substitution.Nesting
import Sic.Core.Syntax.Signature

/-!
# Agreement of the Graph of the Nestings

This module states that the graph of the nestings of annex 21 of RFC 36 agrees with the graph of the
types: at positions that hold types with the equality of their terms, it gives a type the equality
that the graph of the types gives it, when this graph gives it one.
The graph of the types need not give one: the graph of the nestings takes the relation of a position
whatever the type that the position holds and whatever its level, which the formation of a
declaration checks, and only asks that the position be read in a sort of the quality of the sorts of
the types at the positions.

The agreement is proved by recursion on the clauses of the graph of the nestings, after the
properties of the relations of a level, which it reads: the clause of a type without position is
that of the graph of the types, the relation of a position is the equality of its type, which is
unique and the same for the types equal up to the values of their levels, a property of the graph of
the types that `Sic/Core/Meaning/Levels.lean` proves, and the clauses of an instance of a codata
type are those of the graph of the types, where the block has no recursive destructor.
An instance of a codata type may live below the level of the graph of the nestings that reads it,
while the graph of the types reads it at its own level: the graphs of a level relate what those of a
level below relate, which the first section proves.

ADE have no declared types, and no nesting.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading
open Sic.Math (IsPer)

/-! ## The Graph at a Higher Level

The graphs of a level relate what the graphs of a level below relate, with the same equality. -/

theorem FieldRel.levelLe {sig : Signature} {ι : Interpretation} {m n : Nat} (hmn : m ≤ n)
    {s : Quality} {v : Term 0 []} {F : TermRel}
    (h : FieldRel sig ι m (fun k _ => levelRel sig ι k) s v F) :
    FieldRel sig ι n (fun k _ => levelRel sig ι k) s v F := by
  rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
  · exact h
  · cases h with
    | univ hs hu => exact .univBelow hs m hlt (levelRel_univ_iff.2 hu)
    | univBelow hs k hk hu => exact .univBelow hs k (Nat.lt_trans hk hlt) hu
    | prop hu => exact .propBelow m hlt (levelRel_prop_iff.2 hu)
    | propBelow k hk hu => exact .propBelow k (Nat.lt_trans hk hlt) hu

mutual

theorem TelRel.levelLe {sig : Signature} {ι : Interpretation} {m n : Nat} (hmn : m ≤ n)
    {s : Quality} {rs : Nat → Nest NestLeaf} {ps : List Parameter} {Θ : Telescope 0 [] ps}
    {S : FieldsRel} :
    TelRel sig ι m (fun k _ => levelRel sig ι k) s rs Θ S →
      TelRel sig ι n (fun k _ => levelRel sig ι k) s rs Θ S
  | .nil => .nil
  | .cons hA hF G hG hresp hrs =>
    .cons hA (hF.levelLe hmn) G (fun a ha => TelRel.levelLe hmn (hG a ha)) hresp hrs
  | .nested hrs hF G hG =>
    .nested hrs (NestRel.levelLe hmn hF) G fun a => TelRel.levelLe hmn (hG a)
termination_by structural h => h

theorem NestRel.levelLe {sig : Signature} {ι : Interpretation} {m n : Nat} (hmn : m ≤ n)
    {s : Quality} {τ : Nest NestLeaf} {A : Term 0 []} {F : TermRel} :
    NestRel sig ι m (fun k _ => levelRel sig ι k) s τ A F →
      NestRel sig ι n (fun k _ => levelRel sig ι k) s τ A F
  | .plain hA hF => .plain hA (hF.levelLe hmn)
  | .direct (Y := Y) hs => .direct hs
  | .codata h hI hA hadm hs hκ hn E hE hA₀ S hS hr hb hm =>
    .codata h hI hA hadm hs hκ (Nat.le_trans hn hmn) E hE hA₀ S
      (fun X hX T hT ls' hI' as' hA' => NestDesRel.levelLe hmn (hS X hX T hT ls' hI' as' hA'))
      hr hb hm
  | .codataProp h hI hA hadm hκ hn E hE hA₀ S hS hr hb hm =>
    .codataProp h hI hA hadm hκ (Nat.le_trans hn hmn) E hE hA₀ S
      (fun B hB T hT ls' hI' as' hA' => NestDesRel.levelLe hmn (hS B hB T hT ls' hI' as' hA'))
      hr hb hm
  | .data h hI hA hadm hs hκ hn E hE hA₀ S hS hr hb hm =>
    .data h hI hA hadm hs hκ (Nat.le_trans hn hmn) E hE hA₀ S
      (fun X hX T hT c hc ls' hI' as' hA' => TelRel.levelLe hmn (hS X hX T hT c hc ls' hI' as' hA'))
      hr hb hm
  | .dataProp h hI hA hadm hκ hn E hE hA₀ S hS hr hb hm =>
    .dataProp h hI hA hadm hκ (Nat.le_trans hn hmn) E hE hA₀ S
      (fun B hB T hT c hc ls' hI' as' hA' => TelRel.levelLe hmn (hS B hB T hT c hc ls' hI' as' hA'))
      hr hb hm
termination_by structural h => h

theorem NestDesRel.levelLe {sig : Signature} {ι : Interpretation} {m n : Nat} (hmn : m ≤ n)
    {s : Quality} {mark : Name → Option NestLeaf} {Γ : Scope} {ν : Nesting NestLeaf Γ}
    {ns : List Name} {ds : Destructors 0 Γ ns} {θ : Subst 0 [] Γ} {S : ObsRel} :
    NestDesRel sig ι m (fun k _ => levelRel sig ι k) s mark @ν ds @θ S →
      NestDesRel sig ι n (fun k _ => levelRel sig ι k) s mark @ν ds @θ S
  | .nil => .nil
  | .cons hν hΘ F hF hκ hBresp G hG hresp hκB =>
    .cons hν (TelRel.levelLe hmn hΘ) F (fun ts hts => NestRel.levelLe hmn (hF ts hts)) hκ hBresp G
      (fun f hf => NestDesRel.levelLe hmn (hG f hf)) hresp hκB
  | .nested hν hΘ F hF hκ hBresp G hG hκB =>
    .nested hν (TelRel.levelLe hmn hΘ) F (fun ts hts => NestRel.levelLe hmn (hF ts hts)) hκ hBresp G
      (fun f => NestDesRel.levelLe hmn (hG f)) hκB
termination_by structural h => h

end

theorem DesRel.levelLe {sig : Signature} {ι : Interpretation} {m n : Nat} (hmn : m ≤ n)
    {s : Quality} {rs : Nat → Nest NestLeaf} {Γ : Scope} {ns : List Name}
    {ds : Destructors 0 Γ ns} {θ : Subst 0 [] Γ} {S : ObsRel} :
    DesRel sig ι m (fun k _ => levelRel sig ι k) s rs ds @θ S →
      DesRel sig ι n (fun k _ => levelRel sig ι k) s rs ds @θ S
  | .nil => .nil
  | .cons hΘ F hB hF hκ hBresp G hG hresp hrs hκB =>
    .cons (hΘ.levelLe hmn) F hB (fun ts hts v hv => (hF ts hts v hv).levelLe hmn) hκ hBresp G
      (fun f hf => DesRel.levelLe hmn (hG f hf)) hresp hrs hκB
  | .recursive hrs hΘ F hF hBresp G hG =>
    .recursive hrs (hΘ.levelLe hmn) F hF hBresp G fun f => DesRel.levelLe hmn (hG f)
  | .nested hrs hΘ F hF hBresp G hG =>
    .nested hrs (hΘ.levelLe hmn) F (fun ts hts => NestRel.levelLe hmn (hF ts hts)) hBresp G
      fun f => DesRel.levelLe hmn (hG f)

/-! ## Agreement

At positions that hold types with the equality of their terms, the graph of the nestings gives a
type the equality that the graph of the types gives it, and reads an instance of a codata type as
the graph of the types does at its own level. -/

theorem FieldRel.codata_type {sig : Signature} {ι : Interpretation} {n : Nat} (hd : sig.Distinct)
    {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} {as : InstanceArgs 0 [] decl.scope}
    (h : sig.HasCodataType D decl T) (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (hκ : (decl.sort hqp.inst).quality = .type)
    {s : Quality} {F : TermRel}
    (hF : FieldRel sig ι n (fun m _ => levelRel sig ι m) s (.inst D qs ls ps as) F) :
    ∃ m, m ≤ n ∧ ∃ R, UnivRel sig ι m (fun k _ => levelRel sig ι k) (.inst D qs ls ps as) R ∧
      F = R.computed sig ι := by
  cases hF with
  | univ _ hu => exact ⟨n, Nat.le_refl n, _, hu, rfl⟩
  | univBelow _ m hm hu => exact ⟨m, Nat.le_of_lt hm, _, levelRel_univ_iff.1 hu, rfl⟩
  | prop hu =>
    cases hu with
    | data h' _ hv' => exact (hd.inst_data_codata h' h hv'.symm).elim
    | codata h' _ hv' hs' =>
      obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.codataInst_unique h h' hv'
      exact nomatch hκ.symm.trans hs'
  | propBelow m hm hu =>
    cases levelRel_prop_iff.1 hu with
    | data h' _ hv' => exact (hd.inst_data_codata h' h hv'.symm).elim
    | codata h' _ hv' hs' =>
      obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.codataInst_unique h h' hv'
      exact nomatch hκ.symm.trans hs'

theorem FieldRel.codata_prop {sig : Signature} {ι : Interpretation} {n : Nat} (hd : sig.Distinct)
    {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} {as : InstanceArgs 0 [] decl.scope}
    (h : sig.HasCodataType D decl T) (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (hκ : (decl.sort hqp.inst).quality = .prop)
    {s : Quality} {F : TermRel}
    (hF : FieldRel sig ι n (fun m _ => levelRel sig ι m) s (.inst D qs ls ps as) F) :
    ∃ m, m ≤ n ∧ ∃ b, PropRel sig ι m (fun k _ => levelRel sig ι k) (.inst D qs ls ps as) b ∧
      F = fun _ _ => b := by
  cases hF with
  | prop hu => exact ⟨n, Nat.le_refl n, _, hu, rfl⟩
  | propBelow m hm hu => exact ⟨m, Nat.le_of_lt hm, _, levelRel_prop_iff.1 hu, rfl⟩
  | univ _ hu =>
    cases hu with
    | data h' _ hv' => exact (hd.inst_data_codata h' h hv'.symm).elim
    | codata h' _ hv' hs' =>
      obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.codataInst_unique h h' hv'
      exact nomatch hκ.symm.trans hs'
  | univBelow _ m hm hu =>
    cases levelRel_univ_iff.1 hu with
    | data h' _ hv' => exact (hd.inst_data_codata h' h hv'.symm).elim
    | codata h' _ hv' hs' =>
      obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.codataInst_unique h h' hv'
      exact nomatch hκ.symm.trans hs'

theorem FieldRel.data_type {sig : Signature} {ι : Interpretation} {n : Nat} (hd : sig.Distinct)
    {decl : TypeDeclaration} {D : Name}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} {as : InstanceArgs 0 [] decl.scope}
    (h : sig.HasDataType D decl T) (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (hκ : (decl.sort hqp.inst).quality = .type)
    {s : Quality} {F : TermRel}
    (hF : FieldRel sig ι n (fun m _ => levelRel sig ι m) s (.inst D qs ls ps as) F) :
    ∃ m, m ≤ n ∧ ∃ R, UnivRel sig ι m (fun k _ => levelRel sig ι k) (.inst D qs ls ps as) R ∧
      F = R.computed sig ι := by
  cases hF with
  | univ _ hu => exact ⟨n, Nat.le_refl n, _, hu, rfl⟩
  | univBelow _ m hm hu => exact ⟨m, Nat.le_of_lt hm, _, levelRel_univ_iff.1 hu, rfl⟩
  | prop hu =>
    cases hu with
    | codata h' _ hv' => exact (hd.inst_data_codata h h' hv').elim
    | data h' _ hv' hs' =>
      obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.dataInst_unique h h' hv'
      exact nomatch hκ.symm.trans hs'
  | propBelow m hm hu =>
    cases levelRel_prop_iff.1 hu with
    | codata h' _ hv' => exact (hd.inst_data_codata h h' hv').elim
    | data h' _ hv' hs' =>
      obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.dataInst_unique h h' hv'
      exact nomatch hκ.symm.trans hs'

theorem FieldRel.data_prop {sig : Signature} {ι : Interpretation} {n : Nat} (hd : sig.Distinct)
    {decl : TypeDeclaration} {D : Name}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} {as : InstanceArgs 0 [] decl.scope}
    (h : sig.HasDataType D decl T) (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (hκ : (decl.sort hqp.inst).quality = .prop)
    {s : Quality} {F : TermRel}
    (hF : FieldRel sig ι n (fun m _ => levelRel sig ι m) s (.inst D qs ls ps as) F) :
    ∃ m, m ≤ n ∧ ∃ b, PropRel sig ι m (fun k _ => levelRel sig ι k) (.inst D qs ls ps as) b ∧
      F = fun _ _ => b := by
  cases hF with
  | prop hu => exact ⟨n, Nat.le_refl n, _, hu, rfl⟩
  | propBelow m hm hu => exact ⟨m, Nat.le_of_lt hm, _, levelRel_prop_iff.1 hu, rfl⟩
  | univ _ hu =>
    cases hu with
    | codata h' _ hv' => exact (hd.inst_data_codata h h' hv').elim
    | data h' _ hv' hs' =>
      obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.dataInst_unique h h' hv'
      exact nomatch hκ.symm.trans hs'
  | univBelow _ m hm hu =>
    cases levelRel_univ_iff.1 hu with
    | codata h' _ hv' => exact (hd.inst_data_codata h h' hv').elim
    | data h' _ hv' hs' =>
      obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.dataInst_unique h h' hv'
      exact nomatch hκ.symm.trans hs'

/-- The nestings of the fields of a telescope at the positions of the types of a block and at
nestings of the variables that drop to none are those of the fields at the positions of the block
alone, without some of their parts. -/
theorem Telescope.nestInAt_drop₃_nestAt {k : Nat} {α β γ : Type} {p : α → Prop}
    {r : α → β → γ → Prop} (names : List Name) {f : Name → α} {g : Name → β} {h : Name → γ}
    (hr : ∀ D, r (f D) (g D) (h D)) :
    {Γ : Scope} → {ν : Nesting α Γ} → Nesting.Drop₃ p r @ν Nesting.plain Nesting.plain →
      {ps : List Parameter} → (Θ : Telescope k Γ ps) → (i : Nat) →
      Nest.Drop₃ p r (Θ.nestInAt (Nest.marks names f) @ν i) ((Θ.nestAt names i).map g)
        ((Θ.nestAt names i).map h)
  | _, _, _, [], .nil, _ => .plain .plain
  | _, _, hν, _ :: _, .cons _ _ A _, 0 => by
    show Nest.Drop₃ p r _ ((A.blockNest names).map g) ((A.blockNest names).map h)
    rw [Term.blockNest, Term.nest_map g _ (ν' := Nesting.plain) (fun _ _ => rfl),
      Term.nest_map h _ (ν' := Nesting.plain) (fun _ _ => rfl), Nest.marks_id_map,
      Nest.marks_id_map]
    exact Term.nest_drop₃ (Nest.marks_rel₃ names hr) hν A
  | _, _, hν, _ :: _, .cons _ _ _ Θ, i + 1 =>
    Telescope.nestInAt_drop₃_nestAt names hr
      (fun _ x => by
        cases x with
        | zero => exact .plain .plain
        | succ x => exact hν _ x) Θ i

/-- The nestings of the results of destructors at the marks of a block and at nestings of the
variables without position are those of the results at the positions of the block alone. -/
theorem Destructors.nestInAt_plain {k : Nat} {β : Type} (names : List Name) (g : Name → β) :
    {Γ : Scope} → {ν : Nesting β Γ} → (∀ (e : Scope.Entry) (x : Var Γ e), ν x = .plain) →
      {ns : List Name} → (ds : Destructors k Γ ns) → (i : Nat) →
      ds.nestInAt (Nest.marks names g) @ν i = (ds.nestAt names i).map g
  | _, _, _, _, .nil, _ => rfl
  | _, ν, hν, _, .cons (ps := ps) _ _ _ _ _ B _ _ _, 0 => by
    show B.nest (Nest.marks names g) (Nesting.liftN ps.length @ν) = (B.blockNest names).map g
    rw [Term.blockNest, Term.nest_map g _ (ν := Nesting.plain) (ν' := Nesting.liftN ps.length @ν)
      (fun _ x => (Nesting.liftN_plain ps.length hν _ x).symm), Nest.marks_id_map]
  | _, _, hν, _, .cons _ _ _ _ _ _ _ _ ds, i + 1 =>
    Destructors.nestInAt_plain names g (Nesting.lift_plain hν) ds i

/-- A type at a nesting that is a position has the equality that the position holds at it. -/
theorem NestRel.direct_inv {sig : Signature} {ι : Interpretation} {n : Nat}
    {below : LevelRel.Below n} {s : Quality} {τ : Nest NestLeaf} {A : Term 0 []} {F : TermRel}
    (h : NestRel sig ι n below s τ A F) {x : NestLeaf} (hτ : τ = .direct x) :
    ∀ t u, F t u ↔ x A t u := by
  cases h <;> cases hτ
  exact fun _ _ => .rfl

/-- The graph of the types reads destructors as the graph of the nestings, at the nestings of their
results. -/
theorem NestDesRel.desRel {sig : Signature} {ι : Interpretation}
    (hd : sig.Distinct) {n : Nat} {s : Quality}
    {m : Name → Option NestLeaf} : {Γ : Scope} → {ν : Nesting NestLeaf Γ} → {ns : List Name} →
      {ds : Destructors 0 Γ ns} → {θ : Subst 0 [] Γ} → {S : ObsRel} →
      NestDesRel sig ι n (fun m _ => levelRel sig ι m) s m @ν ds @θ S →
      DesRel sig ι n (fun m _ => levelRel sig ι m) s (ds.nestInAt m @ν) ds @θ S
  | _, _, _, _, _, _, .nil => .nil
  | _, _, _, _, _, _, .cons hν hΘ F hF hκ hBresp G hG hresp hκB =>
    .cons hΘ F (fun ts hts => by cases hF ts hts with | plain h _ => exact ⟨_, h⟩)
      (fun ts hts v hv => by
        cases hF ts hts with
        | plain h hF => exact Computesι.det hd h hv ▸ hF) hκ hBresp G
      (fun f hf => NestDesRel.desRel hd (hG f hf)) hresp hν hκB
  | _, ν, _, _, _, _, .nested (ps := ps) (B := B) hν hΘ F hF hκ hBresp G hG hκB => by
    generalize hτ : B.nest m (Nesting.liftN ps.length @ν) = τ at hν hF
    cases τ with
    | plain => exact absurd rfl hν
    | direct Y =>
      exact .recursive (Y := Y) hτ hΘ F (fun ts hts => (hF ts hts).direct_inv rfl) hBresp G
        fun f => NestDesRel.desRel hd (hG f)
    | inst νs =>
      refine .nested (νs := νs) hτ hΘ F (fun ts hts => ?_) hBresp G
        fun f => NestDesRel.desRel hd (hG f)
      show NestRel _ _ _ _ _ (B.nest m (Nesting.liftN ps.length @ν)) _ _
      rw [hτ]
      exact (hF ts hts).inst_qualityLe hκ

mutual

theorem NestRel.agree {sig : Signature} {ι : Interpretation} {n : Nat} (hd : sig.Distinct)
    (ih : ∀ m, m < n → (levelRel sig ι m).IsPer)
    {s : Quality} {τ τ' : Nest NestLeaf} {A : Term 0 []} {F : TermRel} :
    NestRel sig ι n (fun m _ => levelRel sig ι m) s τ A F →
      Nest.Drop (fun Y => ∀ A s' F', NestRel sig ι n (fun m _ => levelRel sig ι m) s' .plain A F' →
        ∀ t u, Y A t u ↔ F' t u) (fun x y => ∀ A t u, x A t u ↔ y A t u) τ τ' →
      ∀ (s' : Quality) (F' : TermRel),
        NestRel sig ι n (fun m _ => levelRel sig ι m) s' τ' A F' →
        ∀ t u, F t u ↔ F' t u
  | .plain hA hF, hτ, _, _, h' => by
    cases hτ
    exact NestRel.unique hd ih (.plain hA hF) _ _ h'
  | .direct (Y := Y) _, hτ, _, _, h' => by
    cases hτ with
    | plain hτ =>
      cases hτ with
      | direct hY => exact hY _ _ _ h'
    | direct hr =>
      cases h' with
      | direct _ => exact hr _
  | .codata (D := D) (qs := qs) (ls := ls) (ps := ps) (as := as) h hI hA _ _ hκ _ E hE hA₀ S
      hS _ hb hm, hτ, _, _, h' => by
    subst hA
    cases hτ with
    | inst hνs =>
      refine NestRel.codata_inv hd h hI hκ h' fun _ _ _ E' hE' hA₀' S' hS' _ hb' hm' => ?_
      exact TermRel.computed_congr (CodataType.blockRel_iff hE.isPer hE'.isPer hm hm' hb hb'
        (fun X hX hX' T hT A hA₁ hA₂ o₁ o₂ => by
          obtain ⟨ls', hI', as', rfl⟩ := hE.inst hI hA₁
          exact NestDesRel.agree_drop hd ih (hS X hX T hT ls' hI' as' hA₁)
            (Nest.marks_rel₃ _ fun _ _ _ _ => .rfl) (Nesting.ofArgs_drop₃ hνs) _ _
            (hS' X hX' T hT ls' hI' as' hA₂) o₁ o₂) hA₀ hA₀')
    | plain hτ =>
      cases hτ with
      | inst hνs =>
      cases h' with
      | plain hA' hF' =>
        cases Computesι.det hd (Whnf.inst D qs ls ps as).computes hA'
        obtain ⟨m, hm', _, hu, rfl⟩ := FieldRel.codata_type hd h hI.toAsMany hκ hF'
        cases hu with
        | data h' _ hv' => exact (hd.inst_data_codata h' h hv'.symm).elim
        | codata h' _ hv' _ _ E' hE' hv₀' _ hS' _ hb' hmr =>
          obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.codataInst_unique h h' hv'
          exact TermRel.computed_congr (CodataType.blockRel_iff hE.isPer hE'.isPer hm hmr hb hb'
            (fun X hX hX' T hT A hA₁ hA₂ o₁ o₂ => by
              obtain ⟨ls', hI', as', rfl⟩ := hE.inst hI hA₁
              exact NestDesRel.agree hd ih (hS X hX T hT ls' hI' as' hA₁)
                (fun i => by
                  rw [Destructors.nestInAt_substLevels,
                    ← Destructors.nestInAt_plain _ _ (ν := Nesting.plain) (fun _ _ => rfl)]
                  exact Destructors.nestInAt_drop₃ (Nest.marks_rel₃ _ fun _ _ _ _ => .rfl)
                    (fun _ x => .plain (Nesting.ofArgs_rel₃ hνs _ x)) _ i) _ _
                ((hS' X hX' T hT ls' hI' as' hA₂).levelLe hm') o₁ o₂) hA₀ hv₀')
  | .codataProp (D := D) (qs := qs) (ls := ls) (ps := ps) (as := as) h hI hA _ hκ _ E hE hA₀ S
      hS _ hb hm, hτ, _, _, h' => by
    subst hA
    cases hτ with
    | inst hνs =>
      refine NestRel.codataProp_inv hd h hI hκ h' fun _ _ E' hE' hA₀' S' hS' _ hb' hm' => ?_
      exact fun _ _ => CodataType.blockTruth_iff hE.isPer hE'.isPer hm hm' hb hb'
        (fun B hB hB' T hT A hA₁ hA₂ o₁ o₂ => by
          obtain ⟨ls', hI', as', rfl⟩ := hE.inst hI hA₁
          exact NestDesRel.agree_drop hd ih (hS B hB T hT ls' hI' as' hA₁)
            (Nest.marks_rel₃ _ fun _ _ _ _ => .rfl) (Nesting.ofArgs_drop₃ hνs) _ _
            (hS' B hB' T hT ls' hI' as' hA₂) o₁ o₂) hA₀ hA₀'
    | plain hτ =>
      cases hτ with
      | inst hνs =>
      cases h' with
      | plain hA' hF' =>
        cases Computesι.det hd (Whnf.inst D qs ls ps as).computes hA'
        obtain ⟨m, hm', _, hu, rfl⟩ := FieldRel.codata_prop hd h hI.toAsMany hκ hF'
        cases hu with
        | data h' _ hv' => exact (hd.inst_data_codata h' h hv'.symm).elim
        | codata h' _ hv' _ _ E' hE' hv₀' _ hS' _ hb' hmr =>
          obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.codataInst_unique h h' hv'
          exact fun _ _ => CodataType.blockTruth_iff hE.isPer hE'.isPer hm hmr hb hb'
            (fun B hB hB' T hT A hA₁ hA₂ o₁ o₂ => by
              obtain ⟨ls', hI', as', rfl⟩ := hE.inst hI hA₁
              exact NestDesRel.agree hd ih (hS B hB T hT ls' hI' as' hA₁)
                (fun i => by
                  rw [Destructors.nestInAt_substLevels,
                    ← Destructors.nestInAt_plain _ _ (ν := Nesting.plain) (fun _ _ => rfl)]
                  exact Destructors.nestInAt_drop₃ (Nest.marks_rel₃ _ fun _ _ _ _ => .rfl)
                    (fun _ x => .plain (Nesting.ofArgs_rel₃ hνs _ x)) _ i) _ _
                ((hS' B hB' T hT ls' hI' as' hA₂).levelLe hm') o₁ o₂) hA₀ hv₀'
  | .data (D := D) (qs := qs) (ls := ls) (ps := ps) (as := as) h hI hA _ _ hκ _ E hE hA₀ S hS
      _ hb hm, hτ, _, _, h' => by
    subst hA
    cases hτ with
    | inst hνs =>
      refine NestRel.data_inv hd h hI hκ h' fun _ _ _ E' hE' hA₀' S' hS' _ hb' hm' => ?_
      exact TermRel.computed_congr (DataType.blockRel_iff hE.isPer hE'.isPer hm hm' hb hb'
        (fun X hX hX' T hT c hc A hA₁ hA₂ ts us => by
          obtain ⟨ls', hI', as', rfl⟩ := hE.inst hI hA₁
          exact TelRel.agree hd ih (hS X hX T hT c hc ls' hI' as' hA₁)
            (Telescope.nestInAt_drop₃ (Nest.marks_rel₃ _ fun _ _ _ _ => .rfl)
              (Nesting.ofArgs_drop₃ hνs) _) _ _
            (hS' X hX' T hT c hc ls' hI' as' hA₂) ts us) hA₀ hA₀')
    | plain hτ =>
      cases hτ with
      | inst hνs =>
      cases h' with
      | plain hA' hF' =>
        cases Computesι.det hd (Whnf.inst D qs ls ps as).computes hA'
        obtain ⟨m, hm', _, hu, rfl⟩ := FieldRel.data_type hd h hI.toAsMany hκ hF'
        cases hu with
        | codata h' _ hv' => exact (hd.inst_data_codata h h' hv').elim
        | data h' _ hv' _ _ E' hE' hv₀' _ hS' _ hb' hmr =>
          obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.dataInst_unique h h' hv'
          exact TermRel.computed_congr (DataType.blockRel_iff hE.isPer hE'.isPer hm hmr hb hb'
            (fun X hX hX' T hT c hc A hA₁ hA₂ ts us => by
              obtain ⟨ls', hI', as', rfl⟩ := hE.inst hI hA₁
              exact TelRel.agree hd ih (hS X hX T hT c hc ls' hI' as' hA₁)
                (Telescope.nestInAt_drop₃_nestAt _ (fun _ _ _ _ => .rfl)
                  (fun _ x => .plain (Nesting.ofArgs_rel₃ hνs _ x)) _) _ _
                ((hS' X hX' T hT c hc ls' hI' as' hA₂).levelLe hm') ts us) hA₀ hv₀')
  | .dataProp (D := D) (qs := qs) (ls := ls) (ps := ps) (as := as) h hI hA _ hκ _ E hE hA₀ S
      hS _ hb hm, hτ, _, _, h' => by
    subst hA
    cases hτ with
    | inst hνs =>
      refine NestRel.dataProp_inv hd h hI hκ h' fun _ _ E' hE' hA₀' S' hS' _ hb' hm' => ?_
      exact fun _ _ => DataType.blockTruth_iff hE.isPer hE'.isPer hm hm' hb hb'
        (fun B hB hB' T hT c hc A hA₁ hA₂ ts us => by
          obtain ⟨ls', hI', as', rfl⟩ := hE.inst hI hA₁
          exact TelRel.agree hd ih (hS B hB T hT c hc ls' hI' as' hA₁)
            (Telescope.nestInAt_drop₃ (Nest.marks_rel₃ _ fun _ _ _ _ => .rfl)
              (Nesting.ofArgs_drop₃ hνs) _) _ _
            (hS' B hB' T hT c hc ls' hI' as' hA₂) ts us) hA₀ hA₀'
    | plain hτ =>
      cases hτ with
      | inst hνs =>
      cases h' with
      | plain hA' hF' =>
        cases Computesι.det hd (Whnf.inst D qs ls ps as).computes hA'
        obtain ⟨m, hm', _, hu, rfl⟩ := FieldRel.data_prop hd h hI.toAsMany hκ hF'
        cases hu with
        | codata h' _ hv' => exact (hd.inst_data_codata h h' hv').elim
        | data h' _ hv' _ _ E' hE' hv₀' _ hS' _ hb' hmr =>
          obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.dataInst_unique h h' hv'
          exact fun _ _ => DataType.blockTruth_iff hE.isPer hE'.isPer hm hmr hb hb'
            (fun B hB hB' T hT c hc A hA₁ hA₂ ts us => by
              obtain ⟨ls', hI', as', rfl⟩ := hE.inst hI hA₁
              exact TelRel.agree hd ih (hS B hB T hT c hc ls' hI' as' hA₁)
                (Telescope.nestInAt_drop₃_nestAt _ (fun _ _ _ _ => .rfl)
                  (fun _ x => .plain (Nesting.ofArgs_rel₃ hνs _ x)) _) _ _
                ((hS' B hB' T hT c hc ls' hI' as' hA₂).levelLe hm') ts us) hA₀ hv₀'
termination_by structural h _ _ _ _ => h

theorem TelRel.agree {sig : Signature} {ι : Interpretation} {n : Nat} (hd : sig.Distinct)
    (ih : ∀ m, m < n → (levelRel sig ι m).IsPer) {s : Quality} {rs rs' : Nat → Nest NestLeaf}
    {ps : List Parameter} {Θ : Telescope 0 [] ps} {S : FieldsRel} :
    TelRel sig ι n (fun m _ => levelRel sig ι m) s rs Θ S →
      (∀ i, Nest.Drop (fun Y => ∀ A s' F',
        NestRel sig ι n (fun m _ => levelRel sig ι m) s' .plain A F' →
        ∀ t u, Y A t u ↔ F' t u) (fun x y => ∀ A t u, x A t u ↔ y A t u) (rs i) (rs' i)) →
      ∀ (s' : Quality) (S' : FieldsRel),
        TelRel sig ι n (fun m _ => levelRel sig ι m) s' rs' Θ S' →
        ∀ ts us, S ts us ↔ S' ts us
  | .nil, _, _, _, h' => by cases h'; exact fun _ _ => .rfl
  | .cons hA hF _ hG _ hrs, hR, _, _, h' => by
    have hFp := FieldRel.isPer hd ih hF
    refine TelRel.cons_inv h' ((hR 0).eq_plain hrs).1 fun _ _ hA' hF' _ hG' _ => ?_
    cases Computesι.det hd hA hA'
    have hFF := FieldRel.unique hd ih hF _ _ hF'
    exact FieldsRel.cons_congr hFp hFF fun a ha =>
      TelRel.agree hd ih (hG a ha) (fun i => hR (i + 1)) _ _ (hG' a ((hFF a a).1 ha))
  | .nested hrs hF _ hG, hR, _, _, h' => by
    cases h' with
    | cons hA' hF' _ hG' _ hrs' =>
      have hFF := NestRel.agree hd ih hF (hrs' ▸ hR 0) _ _ (.plain hA' hF')
      have hFp' := FieldRel.isPer hd ih hF'
      exact fun ts us => (FieldsRel.cons_congr hFp' (fun t u => (hFF t u).symm) (fun a ha ts us =>
        (TelRel.agree hd ih (hG a) (fun i => hR (i + 1)) _ _ (hG' a ha) ts us).symm) ts us).symm
    | nested _ hF' _ hG' =>
      have hFF := NestRel.agree hd ih hF (hR 0) _ _ hF'
      have hGG := TelRel.agree hd ih (hG (.sort ⟨.type, .zero⟩)) (fun i => hR (i + 1)) _ _
        (hG' (.sort ⟨.type, .zero⟩))
      intro ts us
      match ts, us with
      | .nil, _ => exact .rfl
      | .cons _ _, .nil => exact .rfl
      | .cons t ts, .cons u us => exact and_congr (hFF t u) (hGG ts us)
termination_by structural h _ _ _ _ => h

theorem NestDesRel.agree_drop {sig : Signature} {ι : Interpretation} {n : Nat}
    (hd : sig.Distinct) (ih : ∀ m, m < n → (levelRel sig ι m).IsPer) {s : Quality} {Γ : Scope}
    {m m' : Name → Option NestLeaf}
    {ν ν' : Nesting NestLeaf Γ} {ns : List Name} {ds : Destructors 0 Γ ns} {θ : Subst 0 [] Γ}
    {S : ObsRel} :
    NestDesRel sig ι n (fun m _ => levelRel sig ι m) s m @ν ds @θ S →
      Nest.MarksRel₃ (fun x y _ => ∀ A t u, x A t u ↔ y A t u) m m' m' →
      Nesting.Drop (fun Y => ∀ A s' F',
        NestRel sig ι n (fun m _ => levelRel sig ι m) s' .plain A F' →
        ∀ t u, Y A t u ↔ F' t u) (fun x y => ∀ A t u, x A t u ↔ y A t u) @ν @ν' →
      ∀ (s' : Quality) (S' : ObsRel),
        NestDesRel sig ι n (fun m _ => levelRel sig ι m) s' m' @ν' ds @θ S' →
        ∀ o₁ o₂, S o₁ o₂ ↔ S' o₁ o₂
  | .nil, _, _, _, _, h' => by cases h'; exact fun _ _ => .rfl
  | .cons (ps := ps) (B := B) hν hΘ F hF _ hBresp _ hG _ _, hm, hR, _, _, h' => by
    have hSΘp := TelRel.isPer hd ih (fun _ => .plain) hΘ
    have hEp := AbstractionRel.isPer hSΘp (fun ts hts => NestRel.isPer hd ih .plain (hF ts hts))
      hBresp
    have hB := Term.nest_drop₃ hm (Nesting.liftN_drop₃ ps.length hR) B
    refine NestDesRel.cons_inv h' (hB.eq_plain hν).1 fun _ hΘ' F' hF' _ _ _ hG' _ _ => ?_
    have hSS := TelRel.congr hd ih hΘ _ _ _ hΘ' (fun _ => .plain)
    have hEE := AbstractionRel.congr hSΘp hSS fun ts hts =>
      NestRel.agree hd ih (hF ts hts) (.plain .plain) _ _ (hF' ts ((hSS _ _).1 hts))
    exact ObsRel.cons_congr hEp hEE fun f hf =>
      NestDesRel.agree_drop hd ih (hG f hf) hm (Nesting.lift_drop₃ hR) _ _ (hG' f ((hEE f f).1 hf))
  | .nested (ps := ps) (B := B) hν hΘ F hF _ _ _ hG _, hm, hR, _, _, h' => by
    have hSΘp := TelRel.isPer hd ih (fun _ => .plain) hΘ
    have hB := Term.nest_drop₃ hm (Nesting.liftN_drop₃ ps.length hR) B
    cases h' with
    | cons hν' hΘ' F' hF' _ hBresp' _ hG' _ _ =>
      have hSS := TelRel.congr hd ih hΘ _ _ _ hΘ' (fun _ => .plain)
      have hEE := AbstractionRel.congr hSΘp hSS fun ts hts =>
        NestRel.agree hd ih (hF ts hts) (hν' ▸ hB) _ _ (hF' ts ((hSS _ _).1 hts))
      have hSΘp' := TelRel.isPer hd ih (fun _ => .plain) hΘ'
      have hEp' := AbstractionRel.isPer hSΘp'
        (fun ts hts => NestRel.isPer hd ih .plain (hF' ts hts)) hBresp'
      have hGG : ∀ f, AbstractionRel _ F' f f → ∀ o₁ o₂, _ ↔ _ := fun f hf =>
        NestDesRel.agree_drop hd ih (hG f) hm (Nesting.lift_drop₃ hR) _ _ (hG' f hf)
      exact fun o₁ o₂ =>
        ⟨fun ⟨h₁, h₂⟩ =>
          have h₁' := (hEE _ _).1 h₁
          ⟨h₁', (hGG _ (hEp'.left h₁') o₁ o₂).1 h₂⟩,
        fun ⟨h₁', h₂'⟩ =>
          ⟨(hEE _ _).2 h₁', (hGG _ (hEp'.left h₁') o₁ o₂).2 h₂'⟩⟩
    | nested _ hΘ' F' hF' _ _ _ hG' _ =>
      have hSS := TelRel.congr hd ih hΘ _ _ _ hΘ' (fun _ => .plain)
      exact fun o₁ o₂ => and_congr
        (AbstractionRel.congr hSΘp hSS (fun ts hts =>
          NestRel.agree hd ih (hF ts hts) hB _ _ (hF' ts ((hSS _ _).1 hts))) _ _)
        (NestDesRel.agree_drop hd ih (hG (.sort ⟨.type, .zero⟩)) hm (Nesting.lift_drop₃ hR) _ _
          (hG' (.sort ⟨.type, .zero⟩)) o₁ o₂)
termination_by structural h _ _ _ _ => h

theorem NestDesRel.agree {sig : Signature} {ι : Interpretation} {n : Nat} (hd : sig.Distinct)
    (ih : ∀ m, m < n → (levelRel sig ι m).IsPer) {s : Quality} {mark : Name → Option NestLeaf}
    {Γ : Scope} {ν : Nesting NestLeaf Γ} {ns : List Name} {ds : Destructors 0 Γ ns}
    {θ : Subst 0 [] Γ} {S : ObsRel} {rs : Nat → Nest NestLeaf} :
    NestDesRel sig ι n (fun m _ => levelRel sig ι m) s mark @ν ds @θ S →
      (∀ i, Nest.Drop (fun Y => ∀ A s' F',
        NestRel sig ι n (fun m _ => levelRel sig ι m) s' .plain A F' →
        ∀ t u, Y A t u ↔ F' t u) (fun x y => ∀ A t u, x A t u ↔ y A t u)
          (ds.nestInAt mark @ν i) (rs i)) →
      ∀ (s' : Quality) (S' : ObsRel),
        DesRel sig ι n (fun m _ => levelRel sig ι m) s' rs ds @θ S' →
        ∀ o₁ o₂, S o₁ o₂ ↔ S' o₁ o₂
  | .nil, _, _, _, h' => by cases h'; exact fun _ _ => .rfl
  | .cons (ps := ps) (SΘ := SΘ) hν hΘ F hF _ hBresp _ hG _ _, hR, _, _, h' => by
    have hSΘp := TelRel.isPer hd ih (fun _ => .plain) hΘ
    have hEp := AbstractionRel.isPer hSΘp (fun ts hts => NestRel.isPer hd ih .plain (hF ts hts))
      hBresp
    refine DesRel.cons_inv h' ((hR 0).eq_plain hν).1 fun _ hΘ' F' hB' hF' _ _ _ hG' _ _ => ?_
    have hEE := AbstractionRel.unique_of_agree hd ih hΘ hΘ' fun ts hts hts' =>
      have ⟨_, hv⟩ := hB' ts hts'
      NestRel.agree hd ih (hF ts hts) (.plain .plain) _ _ (.plain hv (hF' ts hts' _ hv))
    exact ObsRel.cons_congr hEp hEE fun f hf =>
      NestDesRel.agree hd ih (hG f hf) (fun i => hR (i + 1)) _ _ (hG' f ((hEE f f).1 hf))
  | .nested (ps := ps) (B := B) (SΘ := SΘ) _ hΘ F hF _ _ _ hG _, hR, _, _, h' => by
    have hSΘp := TelRel.isPer hd ih (fun _ => .plain) hΘ
    cases h' with
    | cons hΘ' F' hB' hF' _ hBresp' _ hG' _ hrs _ =>
      have hEE := AbstractionRel.unique_of_agree hd ih hΘ hΘ' fun ts hts hts' =>
        have ⟨_, hv⟩ := hB' ts hts'
        NestRel.agree hd ih (hF ts hts) ((hR 0).plain_of_plain hrs) _ _
          (.plain hv (hF' ts hts' _ hv))
      have hEp' := AbstractionRel.isPer (TelRel.isPer hd ih (fun _ => .plain) hΘ')
        (fun ts hts => have ⟨_, hv⟩ := hB' ts hts; FieldRel.isPer hd ih (hF' ts hts _ hv))
        hBresp'
      have hGG : ∀ f, AbstractionRel _ F' f f → ∀ o₁ o₂, _ ↔ _ := fun f hf =>
        NestDesRel.agree hd ih (hG f) (fun i => hR (i + 1)) _ _ (hG' f hf)
      exact fun o₁ o₂ =>
        ⟨fun ⟨h₁, h₂⟩ =>
          have h₁' := (hEE _ _).1 h₁
          ⟨h₁', (hGG _ (hEp'.left h₁') o₁ o₂).1 h₂⟩,
        fun ⟨h₁', h₂'⟩ =>
          ⟨(hEE _ _).2 h₁', (hGG _ (hEp'.left h₁') o₁ o₂).2 h₂'⟩⟩
    | recursive hrs hΘ' F' hF' _ _ hG' =>
      obtain ⟨x, _, hx, -, hxY⟩ := (hR 0).direct_inv hrs
      have hSS := TelRel.unique hd ih hΘ _ _ hΘ'
      exact fun o₁ o₂ => and_congr
        (AbstractionRel.congr hSΘp hSS (fun ts hts t u =>
          (NestRel.direct_inv (hF ts hts) hx t u).trans
            ((hxY _ t u).trans (hF' ts ((hSS _ _).1 hts) t u).symm)) _ _)
        (NestDesRel.agree hd ih (hG (.sort ⟨.type, .zero⟩)) (fun i => hR (i + 1)) _ _
          (hG' (.sort ⟨.type, .zero⟩)) o₁ o₂)
    | nested _ hΘ' F' hF' _ _ hG' =>
      have hSS := TelRel.unique hd ih hΘ _ _ hΘ'
      exact fun o₁ o₂ => and_congr
        (AbstractionRel.congr hSΘp hSS (fun ts hts =>
          NestRel.agree hd ih (hF ts hts) (hR 0) _ _ (hF' ts ((hSS _ _).1 hts))) _ _)
        (NestDesRel.agree hd ih (hG (.sort ⟨.type, .zero⟩)) (fun i => hR (i + 1)) _ _
          (hG' (.sort ⟨.type, .zero⟩)) o₁ o₂)
termination_by structural h _ _ _ _ => h

end

/-! ## Codata Types Without Recursive Destructors

The destructors of a codata type none of which is recursive or nested are read at the marks of its
block as at no mark, so that the equality of `(ty_λD)` and the truth of `(ty_λDΩ)` are `corecRel`
and `(true_d)` of the relation of these destructors at no mark, and these relations give the
clauses. -/

/-- Nested destructors at marks are so at other marks that give the results of the destructors the
same nestings. -/
theorem NestDesRel.of_nestInAt_eq {sig : Signature} {ι : Interpretation} {n : Nat}
    {below : LevelRel.Below n} {s : Quality} {m m' : Name → Option NestLeaf} :
    {Γ : Scope} → {ν : Nesting NestLeaf Γ} → {ns : List Name} → {ds : Destructors 0 Γ ns} →
      {θ : Subst 0 [] Γ} → {S : ObsRel} → NestDesRel sig ι n below s m @ν ds @θ S →
      (∀ i, ds.nestInAt m @ν i = ds.nestInAt m' @ν i) → NestDesRel sig ι n below s m' @ν ds @θ S
  | _, _, _, _, _, _, .nil, _ => .nil
  | _, ν, _, _, _, _, .cons (ps := ps) (B := B) hν hΘ F hF hκ hBresp G hG hresp hκB, h =>
    have e : B.nest m (Nesting.liftN ps.length @ν) = B.nest m' (Nesting.liftN ps.length @ν) :=
      h 0
    .cons (e.symm.trans hν) hΘ F hF hκ hBresp G
      (fun f hf => NestDesRel.of_nestInAt_eq (hG f hf) fun i => h (i + 1)) hresp hκB
  | _, ν, _, _, _, _, .nested (ps := ps) (B := B) hν hΘ F hF hκ hBresp G hG hκB, h => by
    have e : B.nest m (Nesting.liftN ps.length @ν) = B.nest m' (Nesting.liftN ps.length @ν) :=
      h 0
    rw [e] at hν hF
    exact .nested hν hΘ F hF hκ hBresp G
      (fun f => NestDesRel.of_nestInAt_eq (hG f) fun i => h (i + 1)) hκB

/-- The instances of the type named `D` equal to `A` up to the values of their levels. -/
def IndexRel.levelClass (D : Name) (A : Term 0 []) : IndexRel (Term 0 []) :=
  fun D' B B' => D' = D ∧ Term.LevelEquiv A B ∧ Term.LevelEquiv A B'

theorem IndexRel.levelClass_indexData {decl : TypeDeclaration} {D : Name} {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} (as : InstanceArgs 0 [] decl.scope) :
    decl.IndexData qs ls ps (IndexRel.levelClass D (.inst D qs ls ps as)) where
  isPer _ := ⟨fun ⟨hD, h₁, h₂⟩ => ⟨hD, h₂, h₁⟩, fun ⟨hD, h₁, _⟩ ⟨_, _, h₃⟩ => ⟨hD, h₁, h₃⟩⟩
  support _ _ := fun ⟨hD, h, _⟩ => by
    subst hD
    cases h with
    | inst _ _ _ hls _ => exact ⟨_, _, hls.symm, rfl⟩
  levelEquiv _ _ _ _ := fun ⟨hD, h₁, h₂⟩ h => ⟨hD, h₁, h₂.trans h⟩

/-- The destructors of a codata type none of which is recursive or nested, whose relation at no
mark is `S₀` at an instance, have this relation at the marks of any family of its block, at the
instances equal to it up to the values of their levels, when the relations at the positions of the
nestings of the arguments do not depend on how the levels of an instance are written. -/
theorem NestDesRel.block_of_plain {sig : Signature} {ι : Interpretation} {n : Nat}
    (hd : sig.Distinct) {α : Type} (leaf : Family (Term 0 []) α → Name → NestLeaf)
    {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} {as : InstanceArgs 0 [] decl.scope}
    {νs : List (Nest NestLeaf)} {s : Quality} (h : sig.HasCodataType D decl T)
    (hI : decl.AsMany qs ls ps) (hrec : (T.body hI.inst).Plain decl.names)
    (hνs : Nesting.All Term.LevelInvariant (Nesting.ofArgs (Δ := decl.scope) νs)) {S₀ : ObsRel}
    (hS₀ : NestDesRel sig ι n (fun m _ => levelRel sig ι m) s (fun _ => none) (Nesting.ofArgs νs)
      ((T.body hI.inst).atLevels fun x => (hI.levelSubst x).closedValue) as.toSubst S₀) :
    ∀ X : Family (Term 0 []) α, ∀ T' ∈ decl.codataTypes,
      ∀ (ls' : List (Level 0)) (hI' : decl.AsMany qs ls' ps) (as' : InstanceArgs 0 [] decl.scope),
      IndexRel.levelClass D (.inst D qs ls ps as) T'.name (.inst T'.name qs ls' ps as')
        (.inst T'.name qs ls' ps as') →
      NestDesRel sig ι n (fun m _ => levelRel sig ι m) s (Nest.marks decl.names (leaf X))
        (Nesting.ofArgs νs) ((T'.body hI.inst).substLevels hI'.levelSubst) as'.toSubst S₀ := by
  intro X T' hT' ls' hI' as' ⟨hD, he, _⟩
  cases eq_of_heq (hd.hasCodataType_unique ⟨h.1, hT', hD⟩ h).2
  cases he with
  | inst _ _ _ hls has =>
    refine NestDesRel.of_nestInAt_eq
      (NestDesRel.levelEquiv hd (levelRel_levelInvariant_lt hd n) hS₀
      (Destructors.substLevels_levelEquiv
        (fun i => Level.equivalence.trans (Level.ofNat_closedValue _)
          (hls.getFin hI.levels hI'.levels i)) _) has.toSubst
      Nest.none_marksRel₃ fun e x => Nest.All.rel₃
        (r := fun (x y _ : NestLeaf) => ∀ B B', Term.LevelEquiv B B' → x B = y B') (fun _ ha => ha)
        (hνs e x))
      fun i => ?_
    rw [Destructors.nestInAt_substLevels, Destructors.nestInAt_substLevels]
    exact (hrec.nestInAt_marks _ _ i).symm

/-- `(ty_λD)` gives a codata type none of whose destructors is recursive or nested `corecRel` of the
relation of its destructors at no mark. -/
theorem NestRel.codata_of_plain {sig : Signature} {ι : Interpretation} {n : Nat}
    (hd : sig.Distinct) {s : Quality}
    {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} {as : InstanceArgs 0 [] decl.scope}
    {νs : List (Nest NestLeaf)} (h : sig.HasCodataType D decl T) (hI : decl.AsMany qs ls ps)
    (hadm : decl.constraint hI.inst) (hs : s = .type) (hκ : hI.sort.quality = .type)
    (hn : hI.sort.level.closedValue ≤ n) (hrec : (T.body hI.inst).Plain decl.names)
    (hνs : Nesting.All Term.LevelInvariant (Nesting.ofArgs (Δ := decl.scope) νs)) {S₀ : ObsRel}
    (hS₀ : NestDesRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => none)
      (Nesting.ofArgs νs) ((T.body hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
      as.toSubst S₀) :
    NestRel sig ι n (fun m _ => levelRel sig ι m) s (.inst νs) (.inst D qs ls ps as)
      ((corecRel D S₀).computed sig ι) := by
  have hE := IndexRel.levelClass_indexData (D := D) (qs := qs) (ls := ls) (ps := ps) as
  have hA₀ : IndexRel.levelClass D (.inst D qs ls ps as) D (.inst D qs ls ps as)
      (.inst D qs ls ps as) := ⟨rfl, .refl _, .refl _⟩
  have hm : Family.Mono (IndexRel.levelClass D (.inst D qs ls ps as))
      (CodataType.blockStep decl.codataTypes fun _ _ _ => S₀) := fun _ _ _ _ _ _ _ _ _ h => h
  have hF := NestRel.codata (s := s) (νs := νs) (below := fun m _ => levelRel sig ι m) h hI rfl
    hadm hs hκ hn _ hE hA₀ (fun _ _ _ => S₀)
    (fun X _ => NestDesRel.block_of_plain hd (BlockFamily.leaf sig ι) h hI hrec hνs hS₀ X)
    (fun _ _ _ _ _ _ _ _ => .rfl) (fun _ _ _ _ _ _ _ _ _ => .rfl) hm
  obtain ⟨hdecl, hT, rfl⟩ := h
  rwa [show CodataType.blockRel decl.codataTypes _ (fun _ _ _ => S₀) T.name _ =
      corecRel T.name S₀ from funext fun v => funext fun w => propext
        (CodataType.blockRel_iff_corecRel hE.isPer hm
          (TypeDeclaration.codataTypes_nodup (hd.nodup hdecl)) hT hA₀
          (fun _ _ _ _ _ _ => .rfl) v w)] at hF

/-- `(ty_λDΩ)` gives a codata type none of whose destructors is recursive or nested `(true_d)` of
the relation of its destructors at no mark. -/
theorem NestRel.codataProp_of_plain {sig : Signature} {ι : Interpretation} {n : Nat}
    (hd : sig.Distinct) {s : Quality}
    {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} {as : InstanceArgs 0 [] decl.scope}
    {νs : List (Nest NestLeaf)} (h : sig.HasCodataType D decl T) (hI : decl.AsMany qs ls ps)
    (hadm : decl.constraint hI.inst) (hκ : hI.sort.quality = .prop)
    (hn : hI.sort.level.closedValue ≤ n) (hrec : (T.body hI.inst).Plain decl.names)
    (hνs : Nesting.All Term.LevelInvariant (Nesting.ofArgs (Δ := decl.scope) νs)) {S₀ : ObsRel}
    (hS₀ : NestDesRel sig ι n (fun m _ => levelRel sig ι m) .prop (fun _ => none)
      (Nesting.ofArgs νs) ((T.body hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
      as.toSubst S₀) :
    NestRel sig ι n (fun m _ => levelRel sig ι m) s (.inst νs) (.inst D qs ls ps as)
      fun _ _ => S₀.truth := by
  have hE := IndexRel.levelClass_indexData (D := D) (qs := qs) (ls := ls) (ps := ps) as
  have hA₀ : IndexRel.levelClass D (.inst D qs ls ps as) D (.inst D qs ls ps as)
      (.inst D qs ls ps as) := ⟨rfl, .refl _, .refl _⟩
  have hm : Family.Mono (IndexRel.levelClass D (.inst D qs ls ps as))
      (CodataType.blockTruthStep decl.codataTypes fun _ _ _ => S₀) :=
    fun _ _ _ _ _ _ _ _ _ h => h
  have hF := NestRel.codataProp (s := s) (νs := νs) (below := fun m _ => levelRel sig ι m) h hI
    rfl hadm hκ hn _ hE hA₀ (fun _ _ _ => S₀)
    (fun B _ => NestDesRel.block_of_plain hd BlockTruths.leaf h hI hrec hνs hS₀ B)
    (fun _ _ _ _ _ _ _ _ => .rfl) (fun _ _ _ _ _ _ _ _ _ => .rfl) hm
  obtain ⟨hdecl, hT, rfl⟩ := h
  rwa [show CodataType.blockTruth decl.codataTypes _ (fun _ _ _ => S₀) T.name _ = S₀.truth from
      propext (CodataType.blockTruth_iff_truth hE.isPer hm
        (TypeDeclaration.codataTypes_nodup (hd.nodup hdecl)) hT hA₀
        (fun _ _ _ _ _ _ => .rfl))] at hF

end Sic.Core
