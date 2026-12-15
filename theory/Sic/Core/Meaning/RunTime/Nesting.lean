module

public import Sic.Core.Meaning.RunTime.Properties
import Sic.Core.Meaning.Equality.Nesting
import Sic.Core.Meaning.Equality.Properties
import Sic.Core.Meaning.Levels
import Sic.Core.Syntax.Signature

/-!
# Agreement of the Graph of the Nestings of Run Time

This module states that the graph of the nestings of run time of annex 21 of RFC 36 agrees with the
graph of run time, at positions that hold types with their relations of run time, on the terms that
the equality of a type relates to themselves.
The two graphs do not give a type the same relation: a position holds no equality, so that the
observation of a term by a destructor whose result has a position is related at run time alone,
while the graph of run time asks that it be one that the equality gives to the destructor.
The graph of the nestings then relates every term that the graph of run time relates, and the graph
of run time relates those of them that the equality of the type relates to themselves.

Both are proved by recursion on the clauses of the graph of the nestings, after the uniqueness of
the relations of a level: the clause of a type without position is that of the graph of run time,
the relation of a position is that of its type, which is unique and the same for the types equal up
to the values of their levels, a property of the graph of run time that
`Sic/Core/Meaning/Levels.lean` proves, and the clauses of an instance of a codata type are those of
the graph of run time, where the block has no recursive destructor.
The clauses of an instance of a data type read the fields of its block at the nestings of the
arguments of its parameters, where the graph of run time reads them without position, so that both
are proved against a nesting without some of the parts of the other, by induction on the least
fixed point of the relation that they compare.
The second reads the equality of the observations of a term from the equality of the term, which
gives the equality that the graph of run time asks of each observation.
An instance of a codata type may live below the level of the graph of the nestings that reads it, as
for the equality, and the graphs of run time of a level relate what those of a level below relate,
which the first section proves.

ADE have no declared types, and no nesting.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading
open Sic.Math (IsPer)

/-! ## The Graph at a Higher Level

The graphs of run time of a level relate what the graphs of run time of a level below relate, with
the same relation. -/

theorem RunFieldRel.levelLe {sig : Signature} {ι : Interpretation} {P : Program} {m n : Nat}
    (hmn : m ≤ n) {v : Term 0 []} {R : RunRel}
    (h : RunFieldRel sig ι P m (fun k _ => levelRel sig ι k) v R) :
    RunFieldRel sig ι P n (fun k _ => levelRel sig ι k) v R := by
  rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
  · exact h
  · cases h with
    | univ hu => exact .univBelow m hlt (levelRel_run_iff.2 hu)
    | univBelow k hk hu => exact .univBelow k (Nat.lt_trans hk hlt) hu
    | prop hu => exact .propBelow m hlt (levelRel_prop_iff.2 hu)
    | propBelow k hk hu => exact .propBelow k (Nat.lt_trans hk hlt) hu

mutual

theorem RunTelRel.levelLe {sig : Signature} {ι : Interpretation} {P : Program} {m n : Nat}
    (hmn : m ≤ n) {rs : Nat → Nest RunNestLeaf} {ps : List Parameter} {Θ : Telescope 0 [] ps}
    {S : RunFieldsRel} :
    RunTelRel sig ι P m (fun k _ => levelRel sig ι k) rs Θ S →
      RunTelRel sig ι P n (fun k _ => levelRel sig ι k) rs Θ S
  | .nil => .nil
  | .cons hA hF hR G hG hrs =>
    .cons hA (hF.levelLe hmn) (hR.levelLe hmn) G (fun a ha => RunTelRel.levelLe hmn (hG a ha)) hrs
  | .nested hrs hR G hG hκ =>
    .nested hrs (RunNestRel.levelLe hmn hR) G (fun a => RunTelRel.levelLe hmn (hG a)) hκ
termination_by structural h => h

theorem RunNestRel.levelLe {sig : Signature} {ι : Interpretation} {P : Program} {m n : Nat}
    (hmn : m ≤ n) {τ : Nest RunNestLeaf} {A : Term 0 []} {R : RunRel} :
    RunNestRel sig ι P m (fun k _ => levelRel sig ι k) τ A R →
      RunNestRel sig ι P n (fun k _ => levelRel sig ι k) τ A R
  | .plain hA hR => .plain hA (hR.levelLe hmn)
  | .direct (Y := Y) => .direct
  | .codata h hqp hl hA hadm hκ hn hrec S hS =>
    .codata h hqp hl hA hadm hκ (Nat.le_trans hn hmn) hrec S (RunNestDesRel.levelLe hmn hS)
  | .codataProp h hqp hl hA hadm hκ hn hrec =>
    .codataProp h hqp hl hA hadm hκ (Nat.le_trans hn hmn) hrec
  | .data h hqp hl hA hadm hκ hn E hE hA₀ S hS hr hb hm hq =>
    .data h hqp hl hA hadm hκ (Nat.le_trans hn hmn) E hE hA₀ S
      (fun X hX T hT c hc ls' hl' as' hA' =>
        RunTelRel.levelLe hmn (hS X hX T hT c hc ls' hl' as' hA'))
      hr hb hm hq
  | .dataProp h hqp hl hA hadm hκ hn => .dataProp h hqp hl hA hadm hκ (Nat.le_trans hn hmn)
termination_by structural h => h

theorem RunNestDesRel.levelLe {sig : Signature} {ι : Interpretation} {P : Program} {m n : Nat}
    (hmn : m ≤ n) {D : Name} {Γ : Scope} {ν : Nesting RunNestLeaf Γ} {ns : List Name}
    {ds : Destructors 0 Γ ns} {θ : Subst 0 [] Γ} {S : RunObsRel} :
    RunNestDesRel sig ι P m (fun k _ => levelRel sig ι k) D @ν ds @θ S →
      RunNestDesRel sig ι P n (fun k _ => levelRel sig ι k) D @ν ds @θ S
  | .nil => .nil
  | .cons hi hν hΘ hRΘ F R hF hR G hG hresp hκB =>
    .cons hi hν (hΘ.levelLe hmn) (RunTelRel.levelLe hmn hRΘ) F R
      (fun ts hts => (hF ts hts).levelLe hmn) (fun ts hts => RunNestRel.levelLe hmn (hR ts hts)) G
      (fun f hf => RunNestDesRel.levelLe hmn (hG f hf)) hresp hκB
  | .nested hi hν hΘ hRΘ R hR G hG hκB =>
    .nested hi hν (hΘ.levelLe hmn) (RunTelRel.levelLe hmn hRΘ) R
      (fun ts hts => RunNestRel.levelLe hmn (hR ts hts)) G
      (fun f => RunNestDesRel.levelLe hmn (hG f)) hκB
termination_by structural h => h

end

theorem RunDesRel.levelLe {sig : Signature} {ι : Interpretation} {P : Program} {m n : Nat}
    (hmn : m ≤ n) {D : Name} {rs : Nat → Nest RunNestLeaf} {Γ : Scope} {ns : List Name}
    {ds : Destructors 0 Γ ns} {θ : Subst 0 [] Γ} {S : RunObsRel} :
    RunDesRel sig ι P m (fun k _ => levelRel sig ι k) D rs ds @θ S →
      RunDesRel sig ι P n (fun k _ => levelRel sig ι k) D rs ds @θ S
  | .nil => .nil
  | .cons hi hΘ hRΘ F R hB hF hR G hG hresp hrs hκB =>
    .cons hi (hΘ.levelLe hmn) (hRΘ.levelLe hmn) F R hB
      (fun ts hts v hv => (hF ts hts v hv).levelLe hmn)
      (fun ts hts v hv => (hR ts hts v hv).levelLe hmn) G
      (fun f hf => RunDesRel.levelLe hmn (hG f hf)) hresp hrs hκB
  | .recursive hi hrs hRΘ R hR G hG =>
    .recursive hi hrs (hRΘ.levelLe hmn) R hR G fun f => RunDesRel.levelLe hmn (hG f)
  | .nested hi hrs hRΘ R hR G hG =>
    .nested hi hrs (hRΘ.levelLe hmn) R (fun ts H bs hts => (hR ts H bs hts).levelLe hmn) G
      fun f => RunDesRel.levelLe hmn (hG f)

/-! ## Instances of Codata Types

An instance of a codata type has, as the type of a field, the relation of run time of its own level:
the one that the graph of run time gives it if it lives in a universe, and that of the propositions
otherwise. -/

theorem RunFieldRel.codata_type {sig : Signature} {ι : Interpretation} {P : Program} {n : Nat}
    (hd : sig.Distinct) {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} {as : InstanceArgs 0 [] decl.scope}
    (h : sig.HasCodataType D decl T) (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (hκ : (decl.sort hqp.inst).quality = .type)
    {R : RunRel}
    (hR : RunFieldRel sig ι P n (fun m _ => levelRel sig ι m) (.inst D qs ls ps as) R) :
    ∃ m, m ≤ n ∧ ∃ R₀,
      RunUnivRel sig ι P m (fun k _ => levelRel sig ι k) (.inst D qs ls ps as) R₀ ∧
        R = R₀.computed sig ι := by
  cases hR with
  | univ hu => exact ⟨n, Nat.le_refl n, _, hu, rfl⟩
  | univBelow m hm hu => exact ⟨m, Nat.le_of_lt hm, _, levelRel_run_iff.1 hu, rfl⟩
  | prop hu =>
    cases hu with
    | data h' _ _ hv' => exact (hd.inst_data_codata h' h hv'.symm).elim
    | codata h' _ _ hv' hs' =>
      obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.codataInst_unique h h' hv'
      exact nomatch hκ.symm.trans hs'
  | propBelow m hm hu =>
    cases levelRel_prop_iff.1 hu with
    | data h' _ _ hv' => exact (hd.inst_data_codata h' h hv'.symm).elim
    | codata h' _ _ hv' hs' =>
      obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.codataInst_unique h h' hv'
      exact nomatch hκ.symm.trans hs'

theorem RunFieldRel.codata_prop {sig : Signature} {ι : Interpretation} {P : Program} {n : Nat}
    (hd : sig.Distinct) {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} {as : InstanceArgs 0 [] decl.scope}
    (h : sig.HasCodataType D decl T) (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (hκ : (decl.sort hqp.inst).quality = .prop) {R : RunRel}
    (hR : RunFieldRel sig ι P n (fun m _ => levelRel sig ι m) (.inst D qs ls ps as) R) :
    ∀ H t a, R H t a := by
  cases hR with
  | univ hu =>
    cases hu with
    | data h' _ _ hv' => exact (hd.inst_data_codata h' h hv'.symm).elim
    | codata h' _ _ hv' hs' =>
      obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.codataInst_unique h h' hv'
      exact nomatch hκ.symm.trans hs'
  | univBelow m hm hu =>
    cases levelRel_run_iff.1 hu with
    | data h' _ _ hv' => exact (hd.inst_data_codata h' h hv'.symm).elim
    | codata h' _ _ hv' hs' =>
      obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.codataInst_unique h h' hv'
      exact nomatch hκ.symm.trans hs'
  | prop _ => exact fun _ _ _ => trivial
  | propBelow _ _ _ => exact fun _ _ _ => trivial

/-! ## Instances of Data Types

An instance of a data type has, as the type of a field, the relation of run time of its own level,
as an instance of a codata type has. -/

theorem RunFieldRel.data_type {sig : Signature} {ι : Interpretation} {P : Program} {n : Nat}
    (hd : sig.Distinct) {decl : TypeDeclaration} {D : Name}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} {as : InstanceArgs 0 [] decl.scope}
    (h : sig.HasDataType D decl T) (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (hκ : (decl.sort hqp.inst).quality = .type)
    {R : RunRel}
    (hR : RunFieldRel sig ι P n (fun m _ => levelRel sig ι m) (.inst D qs ls ps as) R) :
    ∃ m, m ≤ n ∧ ∃ R₀,
      RunUnivRel sig ι P m (fun k _ => levelRel sig ι k) (.inst D qs ls ps as) R₀ ∧
        R = R₀.computed sig ι := by
  cases hR with
  | univ hu => exact ⟨n, Nat.le_refl n, _, hu, rfl⟩
  | univBelow m hm hu => exact ⟨m, Nat.le_of_lt hm, _, levelRel_run_iff.1 hu, rfl⟩
  | prop hu =>
    cases hu with
    | codata h' _ _ hv' => exact (hd.inst_data_codata h h' hv').elim
    | data h' _ _ hv' hs' =>
      obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.dataInst_unique h h' hv'
      exact nomatch hκ.symm.trans hs'
  | propBelow m hm hu =>
    cases levelRel_prop_iff.1 hu with
    | codata h' _ _ hv' => exact (hd.inst_data_codata h h' hv').elim
    | data h' _ _ hv' hs' =>
      obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.dataInst_unique h h' hv'
      exact nomatch hκ.symm.trans hs'

theorem RunFieldRel.data_prop {sig : Signature} {ι : Interpretation} {P : Program} {n : Nat}
    (hd : sig.Distinct) {decl : TypeDeclaration} {D : Name}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} {as : InstanceArgs 0 [] decl.scope}
    (h : sig.HasDataType D decl T) (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (hκ : (decl.sort hqp.inst).quality = .prop) {R : RunRel}
    (hR : RunFieldRel sig ι P n (fun m _ => levelRel sig ι m) (.inst D qs ls ps as) R) :
    ∀ H t a, R H t a := by
  cases hR with
  | univ hu =>
    cases hu with
    | codata h' _ _ hv' => exact (hd.inst_data_codata h h' hv').elim
    | data h' _ _ hv' hs' =>
      obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.dataInst_unique h h' hv'
      exact nomatch hκ.symm.trans hs'
  | univBelow m hm hu =>
    cases levelRel_run_iff.1 hu with
    | codata h' _ _ hv' => exact (hd.inst_data_codata h h' hv').elim
    | data h' _ _ hv' hs' =>
      obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.dataInst_unique h h' hv'
      exact nomatch hκ.symm.trans hs'
  | prop _ => exact fun _ _ _ => trivial
  | propBelow _ _ _ => exact fun _ _ _ => trivial

/-! ## The Graph of the Nestings Relates What the Graph of Run Time Relates

At positions that hold types with their relations of run time, the graph of the nestings of run time
relates a term to an address when the graph of run time does, and when the graph of the nestings
does at a nesting without some of its parts whose other positions hold smaller relations. -/

mutual

theorem RunNestRel.of_plain {sig : Signature} {ι : Interpretation} {P : Program} {n : Nat}
    (hd : sig.Distinct) (ihm : ∀ m, m < n → (levelRel sig ι m).IsPer)
    (ih : ∀ m, m < n → RunLevelRel.Unique ((levelRel sig ι m).run P))
    {τ τ' : Nest RunNestLeaf} {A : Term 0 []} {R : RunRel} :
    RunNestRel sig ι P n (fun m _ => levelRel sig ι m) τ A R →
      Nest.Drop (fun Y => ∀ A R', RunNestRel sig ι P n (fun m _ => levelRel sig ι m) .plain A R' →
        ∀ H t a, Y A H t a ↔ R' H t a) (fun x y => ∀ A H t a, y A H t a → x A H t a) τ τ' →
      ∀ (R' : RunRel), RunNestRel sig ι P n (fun m _ => levelRel sig ι m) τ' A R' →
        ∀ H t a, R' H t a → R H t a
  | .plain hA hR, hτ, _, h' => by
    cases hτ
    exact fun H t a => (RunNestRel.unique hd ihm ih (.plain hA hR) _ h' H t a).2
  | .direct (Y := Y), hτ, _, h' => by
    cases hτ with
    | plain hτ =>
      cases hτ with
      | direct hY => exact fun H t a => (hY _ _ h' H t a).2
    | direct hr =>
      cases h' with
      | direct => exact hr _
  | .codata (decl := decl) (D := D) (T := T) (qs := qs) (ls := ls) (ps := ps) (as := as) h hqp hl
      hA _ hκ hn hrec _ hS,
      hτ, _, h' => by
    subst hA
    cases hτ with
    | inst hνs =>
      cases h' with
      | data h' _ _ hA' | dataProp h' _ _ hA' => exact (hd.inst_data_codata h' h hA'.symm).elim
      | codataProp h' _ _ hA' _ hκ' =>
        obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.codataInst_unique h h' hA'
        exact nomatch hκ.symm.trans hκ'
      | codata h' _ _ hA' _ _ _ _ _ hS' =>
        obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.codataInst_unique h h' hA'
        exact fun H _ a ⟨v, ht, hx⟩ => ⟨v, ht, runCorecRel_mono (fun o a =>
          RunNestDesRel.of_plain_drop hd ihm ih hS (Nesting.ofArgs_drop₃ hνs) _ hS' H o a) hx⟩
    | plain hτ =>
      cases hτ with
      | inst hνs =>
      cases h' with
      | plain hA' hR' =>
        cases Computesι.det hd (Whnf.inst D qs ls ps as).computes hA'
        obtain ⟨m, hm, _, hu, rfl⟩ := RunFieldRel.codata_type hd h hqp hκ hR'
        cases hu with
        | data h' _ _ hv' => exact (hd.inst_data_codata h' h hv'.symm).elim
        | codata h' _ _ hv' _ _ Er _ hv₀ Sr hS' _ _ hmr =>
          obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.codataInst_unique h h' hv'
          obtain ⟨hdecl, hT, hTn⟩ := h
          have hv₁ : Er T.name (.inst T.name qs ls ps as) (.inst T.name qs ls ps as) := hTn ▸ hv₀
          have hS'' := hS' (Family.gfp Er (CodataType.runBlockStep decl.codataTypes Sr))
            Family.gfp_respects _ hT _ hl _ hv₁
          simp only [hrec.nestAt, Nest.map] at hS''
          rw [hTn] at hS''
          have hx' := fun H v a (hx : CodataType.runBlockRel decl.codataTypes Er Sr D
              (.inst D qs ls ps as) H v a) =>
            CodataType.runBlockRel_unfold hmr (TypeDeclaration.codataTypes_nodup (hd.nodup hdecl))
              hT hv₁ (hTn ▸ hx)
          rw [hTn] at hx'
          exact fun H _ a ⟨v, ht, hx⟩ => ⟨v, ht, runCorecRel_mono (fun o a =>
            RunNestDesRel.of_plain hd ihm ih hS (Nesting.ofArgs_rel₃ hνs) _
              ((hS''.atClosedValues hd).levelLe hm) H o a)
            (hx' H v a hx)⟩
  | .codataProp _ _ _ _ _ _ _ _, _, _, _ => fun _ _ _ _ => trivial
  | .data (D := D) (qs := qs) (ls := ls) (ps := ps) (as := as) h hqp hl hA _ hκ _ E hE hA₀ S hS
      _ _ hm _, hτ, _, h' => by
    subst hA
    have hleaf : ∀ X Y : RunBlockFamily, (∀ D b x, X D b x → Y D b x) → ∀ D B H t a,
        X.leaf sig ι D B H t a → Y.leaf sig ι D B H t a := fun X Y hXY D B H t a hx A' hA' =>
      have ⟨v, hv, hx'⟩ := hx A' hA'
      ⟨v, hv, hXY D A' _ hx'⟩
    cases hτ with
    | inst hνs =>
      cases h' with
      | codata h' _ _ hA' | codataProp h' _ _ hA' => exact (hd.inst_data_codata h h' hA').elim
      | dataProp h' _ _ hA' _ hκ' =>
        obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.dataInst_unique h h' hA'
        exact nomatch hκ.symm.trans hκ'
      | data h' _ _ hA' _ _ _ E' hE' _ S' hS' _ hb' _ =>
        obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.dataInst_unique h h' hA'
        exact fun H _ a ⟨v, ht, hx⟩ => ⟨v, ht, DataType.runBlockRel_mono_of hE'.isPer hE.isPer hb'
          hm (fun X Y hX hY hXY T hT c hc A hA₁ hA₂ H ts as => by
            obtain ⟨ls', hl', as', rfl⟩ := hE.inst hl hA₂
            exact RunTelRel.of_plain hd ihm ih (hS Y hY T hT c hc ls' hl' as' hA₂)
              (Telescope.nestInAt_drop₃ (Nest.marks_rel₃ _ (hleaf X Y hXY))
                (Nesting.ofArgs_drop₃ hνs) _) _
              (hS' X hX T hT c hc ls' hl' as' hA₁) H ts as) hA₀ hx⟩
    | plain hτ =>
      cases hτ with
      | inst hνs =>
      cases h' with
      | plain hA' hR' =>
        cases Computesι.det hd (Whnf.inst D qs ls ps as).computes hA'
        obtain ⟨m, hm', _, hu, rfl⟩ := RunFieldRel.data_type hd h hqp hκ hR'
        cases hu with
        | codata h' _ _ hv' => exact (hd.inst_data_codata h h' hv').elim
        | data h' _ _ hv' _ _ E' hE' _ S' hS' _ hb' _ =>
          obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.dataInst_unique h h' hv'
          exact fun H _ a ⟨v, ht, hx⟩ => ⟨v, ht, DataType.runBlockRel_mono_of hE'.isPer hE.isPer
            hb' hm (fun X Y hX hY hXY T hT c hc A hA₁ hA₂ H ts as => by
              obtain ⟨ls', hl', as', rfl⟩ := hE.inst hl hA₂
              exact RunTelRel.of_plain hd ihm ih (hS Y hY T hT c hc ls' hl' as' hA₂)
                (Telescope.nestInAt_drop₃_nestAt _ (hleaf X Y hXY)
                  (fun _ x => .plain (Nesting.ofArgs_rel₃ hνs _ x)) _) _
                ((hS' X hX T hT c hc ls' hl' as' hA₁).levelLe hm') H ts as) hA₀ hx⟩
  | .dataProp _ _ _ _ _ _ _, _, _, _ => fun _ _ _ _ => trivial
termination_by structural h _ _ _ => h

theorem RunTelRel.of_plain {sig : Signature} {ι : Interpretation} {P : Program} {n : Nat}
    (hd : sig.Distinct) (ihm : ∀ m, m < n → (levelRel sig ι m).IsPer)
    (ih : ∀ m, m < n → RunLevelRel.Unique ((levelRel sig ι m).run P))
    {rs rs' : Nat → Nest RunNestLeaf} {ps : List Parameter} {Θ : Telescope 0 [] ps}
    {S : RunFieldsRel} :
    RunTelRel sig ι P n (fun m _ => levelRel sig ι m) rs Θ S →
      (∀ i, Nest.Drop (fun Y => ∀ A R',
        RunNestRel sig ι P n (fun m _ => levelRel sig ι m) .plain A R' →
        ∀ H t a, Y A H t a ↔ R' H t a) (fun x y => ∀ A H t a, y A H t a → x A H t a)
        (rs i) (rs' i)) →
      ∀ (S' : RunFieldsRel), RunTelRel sig ι P n (fun m _ => levelRel sig ι m) rs' Θ S' →
        ∀ H ts as, S' H ts as → S H ts as
  | .nil, _, _, h' => by cases h'; exact fun _ _ _ h => h
  | .cons hA hF hR _ hG hrs, hRs, _, h' => by
    cases h' with
    | cons hA' hF' hR' _ hG' _ =>
      cases Computesι.det hd hA hA'
      have hFF := FieldRel.unique hd ihm hF _ _ hF'
      have hRR := RunFieldRel.congr hd ihm ih hR _ hR'
      exact fun H => RunFieldsRel.cons_mono
        (fun t a ⟨htt, hr⟩ => ⟨(hFF t t).2 htt, fun hp => (hRR H t a).2 (hr hp)⟩)
        (fun t a ⟨htt, _⟩ ts as => RunTelRel.of_plain hd ihm ih (hG t ((hFF t t).2 htt))
          (fun i => hRs (i + 1)) _ (hG' t htt) H ts as)
    | nested hrs' => exact absurd ((hRs 0).eq_plain hrs).1 hrs'
  | .nested _ hR _ hG _, hRs, _, h' => by
    cases h' with
    | cons hA' _ hR' _ hG' hrs' =>
      exact fun H => RunFieldsRel.cons_mono
        (fun t a ⟨_, hr⟩ hp => RunNestRel.of_plain hd ihm ih hR ((hRs 0).plain_of_plain hrs') _
          (.plain hA' hR') H t a (hr hp))
        (fun t a ⟨htt, _⟩ ts as => RunTelRel.of_plain hd ihm ih (hG t) (fun i => hRs (i + 1)) _
          (hG' t htt) H ts as)
    | nested _ hR' _ hG' =>
      exact fun H => RunFieldsRel.cons_mono
        (fun t a hr hp => RunNestRel.of_plain hd ihm ih hR (hRs 0) _ hR' H t a (hr hp))
        (fun t _ _ ts as => RunTelRel.of_plain hd ihm ih (hG t) (fun i => hRs (i + 1)) _
          (hG' t) H ts as)
termination_by structural h _ _ _ => h

theorem RunNestDesRel.of_plain_drop {sig : Signature} {ι : Interpretation} {P : Program}
    {n : Nat} (hd : sig.Distinct) (ihm : ∀ m, m < n → (levelRel sig ι m).IsPer)
    (ih : ∀ m, m < n → RunLevelRel.Unique ((levelRel sig ι m).run P))
    {D : Name} {Γ : Scope} {ν ν' : Nesting RunNestLeaf Γ} {ns : List Name}
    {ds : Destructors 0 Γ ns} {θ : Subst 0 [] Γ} {S : RunObsRel} :
    RunNestDesRel sig ι P n (fun m _ => levelRel sig ι m) D @ν ds @θ S →
      Nesting.Drop (fun Y => ∀ A R',
        RunNestRel sig ι P n (fun m _ => levelRel sig ι m) .plain A R' →
        ∀ H t a, Y A H t a ↔ R' H t a) (fun x y => ∀ A H t a, y A H t a → x A H t a) @ν @ν' →
      ∀ (S' : RunObsRel), RunNestDesRel sig ι P n (fun m _ => levelRel sig ι m) D @ν' ds @θ S' →
        ∀ H o a, S' H o a → S H o a
  | .nil, _, _, h' => by cases h'; exact fun _ _ _ _ => trivial
  | .cons (ps := ps) (B := B) (ψ := ψ) (ς := ς) (SΘ := SΘ) (i := i) hi hν hΘ hRΘ F R hF hR _ hG _
      _, hτ, _, h' => by
    have hB := Term.nest_drop₃ (fun _ => .inl ⟨rfl, rfl, rfl⟩) (Nesting.liftN_drop₃ ps.length hτ) B
    cases h' with
    | cons hi' _ hΘ' hRΘ' F' R' hF' hR' _ hG' _ =>
      obtain rfl := Option.some.inj (hi.symm.trans hi')
      have hSS := TelRel.unique hd ihm hΘ _ _ hΘ'
      have hEE := AbstractionRel.unique_of_nestRel hd ihm hΘ hF hΘ' hF'
      have hRΘΘ := RunTelRel.congr hd ihm ih hRΘ _ _ hRΘ' fun _ => .plain
      have hAA := fun f H a => RunAbstractionRel.congr (P := P) (ps := ps) (i := i) (ψ := ψ)
        (ς := ς) (f := f) (H := H) (a := a) (F := R) (F' := R') hRΘΘ fun H ts bs hts =>
          have hts' :=
            RunTelRel.fieldsRel hd ihm hRΘ (fun _ => rfl) _ _ hΘ (fun _ => rfl) H _ bs hts
          RunNestRel.congr hd ihm ih (hR ts hts') _ _ (hR' ts ((hSS _ _).1 hts')) .plain
      exact fun H o a ⟨h₁, h₂, h₃⟩ =>
        have h₁' := (hEE _ _).2 h₁
        ⟨h₁', fun hp => (hAA _ H a).2 (h₂ hp),
          RunNestDesRel.of_plain_drop hd ihm ih (hG _ h₁') (Nesting.lift_drop₃ hτ) _ (hG' _ h₁)
            H o a h₃⟩
    | nested _ hν' => exact absurd (hB.eq_plain hν).1 hν'
  | .nested (ps := ps) (B := B) hi _ hΘ hRΘ R hR _ hG _, hτ, _, h' => by
    have hB := Term.nest_drop₃ (fun _ => .inl ⟨rfl, rfl, rfl⟩) (Nesting.liftN_drop₃ ps.length hτ) B
    cases h' with
    | cons hi' hν' hΘ' hRΘ' _ R' _ hR' _ hG' _ =>
      obtain rfl := Option.some.inj (hi.symm.trans hi')
      have hSS := TelRel.unique hd ihm hΘ _ _ hΘ'
      have hRΘΘ := RunTelRel.congr hd ihm ih hRΘ _ _ hRΘ' fun _ => .plain
      exact fun H o a ⟨h₁, h₂, h₃⟩ =>
        ⟨fun hp => RunAbstractionRel.mono (fun H ts bs => (hRΘΘ H ts bs).1)
          (fun H ts bs hts =>
            have hts' :=
              RunTelRel.fieldsRel hd ihm hRΘ (fun _ => rfl) _ _ hΘ (fun _ => rfl) H _ bs hts
            RunNestRel.of_plain hd ihm ih (hR ts hts') (hB.plain_of_plain hν') _
              (hR' ts ((hSS _ _).1 hts'))) (h₂ hp),
          RunNestDesRel.of_plain_drop hd ihm ih (hG _) (Nesting.lift_drop₃ hτ) _ (hG' _ h₁)
            H o a h₃⟩
    | nested hi' _ hΘ' hRΘ' R' hR' _ hG' =>
      obtain rfl := Option.some.inj (hi.symm.trans hi')
      have hSS := TelRel.unique hd ihm hΘ _ _ hΘ'
      have hRΘΘ := RunTelRel.congr hd ihm ih hRΘ _ _ hRΘ' fun _ => .plain
      exact fun H o a ⟨h₂, h₃⟩ =>
        ⟨fun hp => RunAbstractionRel.mono (fun H ts bs => (hRΘΘ H ts bs).1)
          (fun H ts bs hts =>
            have hts' :=
              RunTelRel.fieldsRel hd ihm hRΘ (fun _ => rfl) _ _ hΘ (fun _ => rfl) H _ bs hts
            RunNestRel.of_plain hd ihm ih (hR ts hts') hB _ (hR' ts ((hSS _ _).1 hts')))
          (h₂ hp),
          RunNestDesRel.of_plain_drop hd ihm ih (hG (.sort ⟨.type, .zero⟩)) (Nesting.lift_drop₃ hτ)
            _ (hG' (.sort ⟨.type, .zero⟩)) H o a h₃⟩
termination_by structural h _ _ _ => h

theorem RunNestDesRel.of_plain {sig : Signature} {ι : Interpretation} {P : Program} {n : Nat}
    (hd : sig.Distinct) (ihm : ∀ m, m < n → (levelRel sig ι m).IsPer)
    (ih : ∀ m, m < n → RunLevelRel.Unique ((levelRel sig ι m).run P))
    {D : Name} {Γ : Scope} {ν : Nesting RunNestLeaf Γ} {ns : List Name}
    {ds : Destructors 0 Γ ns} {θ : Subst 0 [] Γ} {S : RunObsRel} :
    RunNestDesRel sig ι P n (fun m _ => levelRel sig ι m) D @ν ds @θ S →
      Nesting.All (fun Y => ∀ A R', RunNestRel sig ι P n (fun m _ => levelRel sig ι m) .plain A R' →
        ∀ H t a, Y A H t a ↔ R' H t a) @ν →
      ∀ (S' : RunObsRel),
        RunDesRel sig ι P n (fun m _ => levelRel sig ι m) D (fun _ => .plain) ds @θ S' →
        ∀ H o a, S' H o a → S H o a
  | .nil, _, _, h' => by cases h'; exact fun _ _ _ _ => trivial
  | .cons (ps := ps) (ψ := ψ) (ς := ς) (SΘ := SΘ) (i := i) hi _ hΘ hRΘ F R hF hR _ hG _ _, hν,
      _, h' => by
    cases h' with
    | cons hi' hΘ' hRΘ' F' R' hB' hF' hR' _ hG' _ =>
      obtain rfl := Option.some.inj (hi.symm.trans hi')
      have hEE := AbstractionRel.unique_of_nestRel hd ihm hΘ hF hΘ' fun ts hts =>
        have ⟨_, hv⟩ := hB' ts hts
        .plain hv (hF' ts hts _ hv)
      have hAA := RunAbstractionRel.unique_of_runNestRel (i := i) (ψ := ψ) (ς := ς) hd ihm ih
        hΘ hRΘ hR hΘ' hRΘ' fun ts hts =>
          have ⟨_, hv⟩ := hB' ts hts
          .plain hv (hR' ts hts _ hv)
      exact fun H o a ⟨h₁, h₂, h₃⟩ =>
        have h₁' := (hEE _ _).2 h₁
        ⟨h₁', fun hp => (hAA _ H a).2 (h₂ hp),
          RunNestDesRel.of_plain hd ihm ih (hG _ h₁') (Nesting.lift_rel₃ hν) _ (hG' _ h₁)
            H o a h₃⟩
    | recursive _ hrs' => cases hrs'
    | nested _ hrs' => exact nomatch hrs'
  | .nested (ps := ps) (B := B) (SΘ := SΘ) hi _ hΘ hRΘ R hR _ hG _, hν, _, h' => by
    cases h' with
    | cons hi' hΘ' hRΘ' F' R' hB' hF' hR' _ hG' _ =>
      obtain rfl := Option.some.inj (hi.symm.trans hi')
      have hSS := TelRel.unique hd ihm hΘ _ _ hΘ'
      have hRΘΘ := RunTelRel.congr hd ihm ih hRΘ _ _ hRΘ' fun _ => .plain
      exact fun H o a ⟨h₁, h₂, h₃⟩ =>
        ⟨fun hp H₁ hH₁ ts bs hts ϖ =>
          have hts' := RunTelRel.fieldsRel hd ihm hRΘ (fun _ => rfl) _ _ hΘ (fun _ => rfl) H₁ _ bs
            hts
          have hts'' := (hSS _ _).1 hts'
          have ⟨_, hv⟩ := hB' ts hts''
          have ⟨w, H₂, Rc, he, hw⟩ := h₂ hp H₁ hH₁ ts bs ((hRΘΘ _ _ _).1 hts) ϖ
          ⟨w, H₂, Rc, he, RunNestRel.of_plain hd ihm ih (hR ts hts')
            (.plain (Term.nest_rel₃ (Nesting.liftN_rel₃ ps.length hν) B)) _
            (.plain hv (hR' ts hts'' _ hv)) H₂ _ w hw⟩,
          RunNestDesRel.of_plain hd ihm ih (hG _) (Nesting.lift_rel₃ hν) _ (hG' _ h₁)
            H o a h₃⟩
    | recursive _ hrs' => cases hrs'
    | nested _ hrs' => exact nomatch hrs'
termination_by structural h _ _ _ => h

end

/-! ## The Graph of Run Time Relates What the Equality Relates to Itself

At positions that hold types with their relations of run time, the graph of run time relates a term
to an address when the graph of the nestings of run time does and the equality of the type relates
the term to itself, and so does the graph of the nestings at a nesting without some of its parts,
whose other positions hold larger relations on the terms that the equality relates to themselves.
-/

mutual

theorem RunNestRel.to_plain {sig : Signature} {ι : Interpretation} {P : Program} {n : Nat}
    (hd : sig.Distinct) (ihm : ∀ m, m < n → (levelRel sig ι m).IsPer)
    (ih : ∀ m, m < n → RunLevelRel.Unique ((levelRel sig ι m).run P))
    {τ τ' : Nest RunNestLeaf} {τ'' : Nest NestLeaf} {A : Term 0 []} {R : RunRel} :
    RunNestRel sig ι P n (fun m _ => levelRel sig ι m) τ A R →
      Nest.Drop₃ (fun Y => ∀ A R',
        RunNestRel sig ι P n (fun m _ => levelRel sig ι m) .plain A R' →
        ∀ H t a, Y A H t a ↔ R' H t a) (fun x y e => ∀ A H t a, e A t t → x A H t a → y A H t a)
        τ τ' τ'' →
      ∀ (R' : RunRel), RunNestRel sig ι P n (fun m _ => levelRel sig ι m) τ' A R' →
      ∀ (s : Quality) (E : TermRel), NestRel sig ι n (fun m _ => levelRel sig ι m) s τ'' A E →
        ∀ H t a, E t t → R H t a → R' H t a
  | .plain hA hR, hτ, _, h', _, _, _ => by
    cases hτ
    exact fun H t a _ => (RunNestRel.unique hd ihm ih (.plain hA hR) _ h' H t a).1
  | .direct (Y := Y), hτ, _, h', _, _, hE => by
    cases hτ with
    | plain hτ =>
      cases hτ with
      | direct hY => exact fun H t a _ => (hY _ _ h' H t a).1
    | direct hr =>
      cases h' with
      | direct =>
        cases hE with
        | direct _ => exact hr _
  | .codata (decl := decl) (D := D) (T := T) (qs := qs) (ls := ls) (ps := ps) (as := as) h hqp hl
      hA _ hκ hn hrec
      S hS, hτ, _, h', _, _, hE => by
    subst hA
    cases hτ with
    | inst hνs =>
      cases h' with
      | data h' _ _ hA' | dataProp h' _ _ hA' => exact (hd.inst_data_codata h' h hA'.symm).elim
      | codataProp h' _ _ hA' _ hκ' =>
        obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.codataInst_unique h h' hA'
        exact nomatch hκ.symm.trans hκ'
      | codata h' _ _ hA' _ _ _ _ _ hS' =>
        obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.codataInst_unique h h' hA'
        cases hE with
        | data h'' _ _ hA'' | dataProp h'' _ _ hA'' =>
          exact (hd.inst_data_codata h'' h hA''.symm).elim
        | codataProp h'' _ _ hA'' _ hκ'' =>
          obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.codataInst_unique h h'' hA''
          exact nomatch hκ.symm.trans hκ''
        | codata h'' _ _ hA'' _ _ _ _ _ _ hSE =>
          obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.codataInst_unique h h'' hA''
          exact fun H t a ⟨v, w, hv, hw, hxe⟩ ⟨v', hv', hx⟩ => by
            cases Computesι.det hd hv hw
            cases Computesι.det hd hv hv'
            obtain ⟨o, ho, hs⟩ := hx
            obtain ⟨o₁, o₂, ho₁, ho₂, hse⟩ := hxe
            cases ho.unique ho₁
            cases ho.unique ho₂
            exact ⟨v, hv, o, ho, RunNestDesRel.to_plain_drop hd ihm ih hS
              (Nesting.ofArgs_drop₃ hνs) _ hS' _ _ hSE H o a hse hs⟩
    | plain hτ =>
      cases hτ with
      | inst hνs =>
      cases h' with
      | plain hA' hR' =>
        cases Computesι.det hd (Whnf.inst D qs ls ps as).computes hA'
        obtain ⟨m, hm, _, hu, rfl⟩ := RunFieldRel.codata_type hd h hqp hκ hR'
        cases hE with
        | plain hA'' hF =>
          cases Computesι.det hd (Whnf.inst D qs ls ps as).computes hA''
          obtain ⟨m', hm', _, hue, rfl⟩ := FieldRel.codata_type hd h hqp hκ hF
          cases hu with
          | data h' _ _ hv' => exact (hd.inst_data_codata h' h hv'.symm).elim
          | codata h' _ _ hv' _ _ Er hEr hv₀ Sr hS' _ hb hmr =>
            obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.codataInst_unique h h' hv'
            cases hue with
            | data h'' _ _ hv'' => exact (hd.inst_data_codata h'' h hv''.symm).elim
            | codata h'' _ _ hv'' _ _ Ee _ hvE Se hSE _ _ hme =>
              obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.codataInst_unique h h'' hv''
              obtain ⟨hdecl, hT, hTn⟩ := h
              have hnd := TypeDeclaration.codataTypes_nodup (hd.nodup hdecl)
              have hv₁ : Er T.name (.inst T.name qs ls ps as) (.inst T.name qs ls ps as) :=
                hTn ▸ hv₀
              have hvE₁ : Ee T.name (.inst T.name qs ls ps as) (.inst T.name qs ls ps as) :=
                hTn ▸ hvE
              have hS'' := hS' (Family.gfp Er (CodataType.runBlockStep decl.codataTypes Sr))
                Family.gfp_respects _ hT _ hl _ hv₁
              simp only [hrec.nestAt, Nest.map] at hS''
              rw [hTn] at hS''
              have hSE'' := hSE (Family.gfp Ee (CodataType.blockStep decl.codataTypes Se))
                Family.gfp_respects _ hT _ hl _ hvE₁
              simp only [hrec.nestAt, Nest.map] at hSE''
              rw [hTn] at hSE''
              have hfold := fun H v a (h : runCorecRel T.name
                  (Sr (Family.gfp Er (CodataType.runBlockStep decl.codataTypes Sr)) T
                    (.inst T.name qs ls ps as)) H v a) =>
                CodataType.runBlockRel_fold hEr.isPer hmr hb hT hv₁ h
              have hunf := fun v w (h : CodataType.blockRel decl.codataTypes Ee Se T.name
                  (.inst T.name qs ls ps as) v w) => CodataType.blockRel_unfold hme hnd hT hvE₁ h
              rw [hTn] at hfold hunf
              exact fun H t a ⟨v, w, hv, hw, hxe⟩ ⟨v', hv', hx⟩ => by
                cases Computesι.det hd hv hw
                cases Computesι.det hd hv hv'
                obtain ⟨o, ho, hs⟩ := hx
                obtain ⟨o₁, o₂, ho₁, ho₂, hse⟩ := hunf _ _ hxe
                cases ho.unique ho₁
                cases ho.unique ho₂
                exact ⟨v, hv, hfold _ _ _ ⟨o, ho, RunNestDesRel.to_plain hd ihm ih hS
                  (Nesting.ofArgs_rel₃ hνs) _ ((hS''.atClosedValues hd).levelLe hm) _ _
                    ((hSE''.atClosedValues hd).levelLe hm') H o a hse
                  hs⟩⟩
  | .codataProp (D := D) (qs := qs) (ls := ls) (ps := ps) (as := as) h hqp _ hA _ hκ _ _, hτ, _,
      h', _, _, _ => by
    subst hA
    cases hτ with
    | inst hνs =>
      cases h' with
      | data h' _ _ hA' | dataProp h' _ _ hA' => exact (hd.inst_data_codata h' h hA'.symm).elim
      | codata h' _ _ hA' _ hκ' =>
        obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.codataInst_unique h h' hA'
        exact nomatch hκ.symm.trans hκ'
      | codataProp => exact fun _ _ _ _ _ => trivial
    | plain hτ =>
      cases h' with
      | plain hA' hR' =>
        cases Computesι.det hd (Whnf.inst D qs ls ps as).computes hA'
        exact fun H t a _ _ => RunFieldRel.codata_prop hd h hqp hκ hR' H t a
  | .data (D := D) (qs := qs) (ls := ls) (ps := ps) (as := as) h hqp hl hA _ hκ _ E hE _ S hS _ hb
      _ _, hτ, _, h', _, _, hEq => by
    subst hA
    have hnd := TypeDeclaration.dataTypes_nodup (hd.nodup h.1)
    have hcn : ∀ T' ∈ _, _ := fun _ hT => hd.constructors_nodup ⟨h.1, hT, rfl⟩
    have hleaf : ∀ (X : RunBlockFamily) (Y : BlockFamily) (Z : RunBlockFamily),
        (∀ D b H v a, X D b (H, v, a) → Y D b (v, v) → Z D b (H, v, a)) → ∀ D B H t a,
          Y.leaf sig ι D B t t → X.leaf sig ι D B H t a → Z.leaf sig ι D B H t a :=
      fun X Y Z hXYZ D B H t a he hx A' hA' => by
        obtain ⟨v, hv, hx'⟩ := hx A' hA'
        obtain ⟨v₁, v₂, h₁, h₂, hy⟩ := he A' hA'
        cases Computesι.det hd hv h₁
        cases Computesι.det hd hv h₂
        exact ⟨v, hv, hXYZ D A' H v a hx' hy⟩
    cases hτ with
    | inst hνs =>
      cases h' with
      | codata h' _ _ hA' | codataProp h' _ _ hA' => exact (hd.inst_data_codata h h' hA').elim
      | dataProp h' _ _ hA' _ hκ' =>
        obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.dataInst_unique h h' hA'
        exact nomatch hκ.symm.trans hκ'
      | data h' _ _ hA' _ _ _ E' hE' hA₀' S' hS' _ _ hm' =>
        obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.dataInst_unique h h' hA'
        cases hEq with
        | codata h'' _ _ hA'' | codataProp h'' _ _ hA'' =>
          exact (hd.inst_data_codata h h'' hA'').elim
        | dataProp h'' _ _ hA'' _ hκ'' =>
          obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.dataInst_unique h h'' hA''
          exact nomatch hκ.symm.trans hκ''
        | data h'' _ _ hA'' _ _ _ _ Ee hEe _ Se hSe _ hbe hme =>
          obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.dataInst_unique h h'' hA''
          exact fun H t a ⟨v, w, hv, hw, hxe⟩ ⟨v', hv', hx⟩ => by
            cases Computesι.det hd hv hw
            cases Computesι.det hd hv hv'
            exact ⟨v, hv, DataType.runBlockRel_meet_of hE.isPer hEe.isPer hE'.isPer hb hme
              (DataType.BlockBisim.step hbe) hm' hnd hcn
              (fun X Y Z hX hY hZ hXYZ T hT c hc A hA₁ hA₂ hA₃ H ts as hs he => by
                obtain ⟨ls', hl', as', rfl⟩ := hE.inst hl hA₁
                exact RunTelRel.to_plain hd ihm ih (hS X hX T hT c hc ls' hl' as' hA₁)
                  (Telescope.nestInAt_drop₃ (Nest.marks_rel₃ _ (hleaf X Y Z hXYZ))
                    (Nesting.ofArgs_drop₃ hνs) _) _
                  (hS' Z hZ T hT c hc ls' hl' as' hA₃) _ _ (hSe Y hY T hT c hc ls' hl' as' hA₂)
                  H ts as he hs) hA₀' hx hxe⟩
    | plain hτ =>
      cases hτ with
      | inst hνs =>
      cases h' with
      | plain hA' hR' =>
        cases Computesι.det hd (Whnf.inst D qs ls ps as).computes hA'
        obtain ⟨m, hm, _, hu, rfl⟩ := RunFieldRel.data_type hd h hqp hκ hR'
        cases hEq with
        | plain hA'' hF =>
          cases Computesι.det hd (Whnf.inst D qs ls ps as).computes hA''
          obtain ⟨m', hm', _, hue, rfl⟩ := FieldRel.data_type hd h hqp hκ hF
          cases hu with
          | codata h' _ _ hv' => exact (hd.inst_data_codata h h' hv').elim
          | data h' _ _ hv' _ _ E' hE' hv₀ S' hS' _ _ hmr =>
            obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.dataInst_unique h h' hv'
            cases hue with
            | codata h'' _ _ hv'' => exact (hd.inst_data_codata h h'' hv'').elim
            | data h'' _ _ hv'' _ _ Ee hEe _ Se hSe _ hbe hme =>
              obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.dataInst_unique h h'' hv''
              exact fun H t a ⟨v, w, hv, hw, hxe⟩ ⟨v', hv', hx⟩ => by
                cases Computesι.det hd hv hw
                cases Computesι.det hd hv hv'
                exact ⟨v, hv, DataType.runBlockRel_meet_of hE.isPer hEe.isPer hE'.isPer hb hme
                  (DataType.BlockBisim.step hbe) hmr hnd hcn
                  (fun X Y Z hX hY hZ hXYZ T hT c hc A hA₁ hA₂ hA₃ H ts as hs he => by
                    obtain ⟨ls', hl', as', rfl⟩ := hE.inst hl hA₁
                    exact RunTelRel.to_plain hd ihm ih (hS X hX T hT c hc ls' hl' as' hA₁)
                      (Telescope.nestInAt_drop₃_nestAt _ (hleaf X Y Z hXYZ)
                        (fun _ x => .plain (Nesting.ofArgs_rel₃ hνs _ x)) _) _
                      ((hS' Z hZ T hT c hc ls' hl' as' hA₃).levelLe hm) _ _
                      ((hSe Y hY T hT c hc ls' hl' as' hA₂).levelLe hm') H ts as he hs)
                  hv₀ hx hxe⟩
  | .dataProp (D := D) (qs := qs) (ls := ls) (ps := ps) (as := as) h hqp _ hA _ hκ _, hτ, _, h', _,
      _, _ => by
    subst hA
    cases hτ with
    | inst hνs =>
      cases h' with
      | codata h' _ _ hA' | codataProp h' _ _ hA' => exact (hd.inst_data_codata h h' hA').elim
      | data h' _ _ hA' _ hκ' =>
        obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.dataInst_unique h h' hA'
        exact nomatch hκ.symm.trans hκ'
      | dataProp => exact fun _ _ _ _ _ => trivial
    | plain hτ =>
      cases h' with
      | plain hA' hR' =>
        cases Computesι.det hd (Whnf.inst D qs ls ps as).computes hA'
        exact fun H t a _ _ => RunFieldRel.data_prop hd h hqp hκ hR' H t a
termination_by structural h _ _ _ _ _ _ => h

theorem RunTelRel.to_plain {sig : Signature} {ι : Interpretation} {P : Program} {n : Nat}
    (hd : sig.Distinct) (ihm : ∀ m, m < n → (levelRel sig ι m).IsPer)
    (ih : ∀ m, m < n → RunLevelRel.Unique ((levelRel sig ι m).run P))
    {rs rs' : Nat → Nest RunNestLeaf} {rs'' : Nat → Nest NestLeaf} {ps : List Parameter}
    {Θ : Telescope 0 [] ps} {S : RunFieldsRel} :
    RunTelRel sig ι P n (fun m _ => levelRel sig ι m) rs Θ S →
      (∀ i, Nest.Drop₃ (fun Y => ∀ A R',
        RunNestRel sig ι P n (fun m _ => levelRel sig ι m) .plain A R' →
        ∀ H t a, Y A H t a ↔ R' H t a) (fun x y e => ∀ A H t a, e A t t → x A H t a → y A H t a)
        (rs i) (rs' i) (rs'' i)) →
      ∀ (S' : RunFieldsRel), RunTelRel sig ι P n (fun m _ => levelRel sig ι m) rs' Θ S' →
      ∀ (s : Quality) (SE : FieldsRel), TelRel sig ι n (fun m _ => levelRel sig ι m) s rs'' Θ SE →
        ∀ H ts as, SE ts ts → S H ts as → S' H ts as
  | .nil, _, _, h', _, _, hE => by
    cases h'
    cases hE
    exact fun _ _ _ _ h => h
  | .cons hA hF hR _ hG hrs, hRs, _, h', _, _, hE => by
    cases h' with
    | cons hA' hF' hR' _ hG' _ =>
      cases hE with
      | cons hAE _ _ hGE _ _ =>
        cases Computesι.det hd hA hA'
        cases Computesι.det hd hA hAE
        have hFF := FieldRel.unique hd ihm hF _ _ hF'
        have hRR := RunFieldRel.congr hd ihm ih hR _ hR'
        exact fun H => RunFieldsRel.cons_meet
          (fun t a _ ⟨htt, hr⟩ => ⟨(hFF t t).1 htt, fun hp => (hRR H t a).1 (hr hp)⟩)
          (fun t a e ⟨htt, _⟩ ts as => RunTelRel.to_plain hd ihm ih (hG t htt)
            (fun i => hRs (i + 1)) _ (hG' t ((hFF t t).1 htt)) _ _ (hGE t e) H ts as)
      | nested hrsE => exact absurd ((hRs 0).eq_plain hrs).2 hrsE
    | nested hrs' => exact absurd ((hRs 0).eq_plain hrs).1 hrs'
  | .nested _ hR _ hG _, hRs, _, h', _, _, hE => by
    cases h' with
    | cons hA' hF' hR' _ hG' hrs' =>
      cases hE with
      | cons hAE hFE _ hGE _ _ =>
        cases Computesι.det hd hA' hAE
        have hFF := FieldRel.unique hd ihm hFE _ _ hF'
        exact fun H => RunFieldsRel.cons_meet
          (fun t a e hq => ⟨(hFF t t).1 e, fun hp => RunNestRel.to_plain hd ihm ih hR
            ((hRs 0).plain_of_plain hrs') _ (.plain hA' hR') _ _ (.plain hA' hFE) H t a e
            (hq hp)⟩)
          (fun t _ e _ ts as => RunTelRel.to_plain hd ihm ih (hG t) (fun i => hRs (i + 1)) _
            (hG' t ((hFF t t).1 e)) _ _ (hGE t e) H ts as)
      | nested hrsE => exact absurd ((hRs 0).plain_iff.1 hrs') hrsE
    | nested hrs' hR' _ hG' =>
      cases hE with
      | cons _ _ _ _ _ hrsE => exact absurd ((hRs 0).plain_iff.2 hrsE) hrs'
      | nested _ hFE _ hGE =>
        exact fun H => RunFieldsRel.cons_meet
          (fun t a e hq hp => RunNestRel.to_plain hd ihm ih hR (hRs 0) _ hR' _ _ hFE H t a e
            (hq hp))
          (fun t _ _ _ ts as => RunTelRel.to_plain hd ihm ih (hG t) (fun i => hRs (i + 1)) _
            (hG' t) _ _ (hGE t) H ts as)
termination_by structural h _ _ _ _ _ _ => h

theorem RunNestDesRel.to_plain_drop {sig : Signature} {ι : Interpretation} {P : Program}
    {n : Nat} (hd : sig.Distinct) (ihm : ∀ m, m < n → (levelRel sig ι m).IsPer)
    (ih : ∀ m, m < n → RunLevelRel.Unique ((levelRel sig ι m).run P))
    {D : Name} {Γ : Scope} {ν ν' : Nesting RunNestLeaf Γ} {ν'' : Nesting NestLeaf Γ}
    {ns : List Name} {ds : Destructors 0 Γ ns} {θ : Subst 0 [] Γ} {S : RunObsRel} :
    RunNestDesRel sig ι P n (fun m _ => levelRel sig ι m) D @ν ds @θ S →
      Nesting.Drop₃ (fun Y => ∀ A R',
        RunNestRel sig ι P n (fun m _ => levelRel sig ι m) .plain A R' →
        ∀ H t a, Y A H t a ↔ R' H t a) (fun x y e => ∀ A H t a, e A t t → x A H t a → y A H t a)
        @ν @ν' @ν'' →
      ∀ (S' : RunObsRel), RunNestDesRel sig ι P n (fun m _ => levelRel sig ι m) D @ν' ds @θ S' →
      ∀ (s : Quality) (SE : ObsRel),
        NestDesRel sig ι n (fun m _ => levelRel sig ι m) s @ν'' ds @θ SE →
        ∀ H o a, SE o o → S H o a → S' H o a
  | .nil, _, _, h', _, _, _ => by cases h'; exact fun _ _ _ _ _ => trivial
  | .cons (ps := ps) (B := B) (ψ := ψ) (ς := ς) (SΘ := SΘ) (i := i) hi hν hΘ hRΘ F R hF hR _ hG _
      _, hτ, _, h', _, _, hE => by
    have hB := Term.nest_drop₃ (fun _ => .inl ⟨rfl, rfl, rfl⟩) (Nesting.liftN_drop₃ ps.length hτ) B
    cases h' with
    | cons hi' _ hΘ' hRΘ' F' R' hF' hR' _ hG' _ =>
      cases hE with
      | cons _ hΘE _ hFE _ _ _ hGE _ _ =>
        obtain rfl := Option.some.inj (hi.symm.trans hi')
        have hSS := TelRel.unique hd ihm hΘ _ _ hΘ'
        have hEE := AbstractionRel.unique_of_nestRel hd ihm hΘ hF hΘ' hF'
        have hEEE := AbstractionRel.unique_of_nestRel hd ihm hΘ hF hΘE hFE
        have hRΘΘ := RunTelRel.congr hd ihm ih hRΘ _ _ hRΘ' fun _ => .plain
        have hAA := fun f H a => RunAbstractionRel.congr (P := P) (ps := ps) (i := i) (ψ := ψ)
          (ς := ς) (f := f) (H := H) (a := a) (F := R) (F' := R') hRΘΘ fun H ts bs hts =>
            have hts' :=
              RunTelRel.fieldsRel hd ihm hRΘ (fun _ => rfl) _ _ hΘ (fun _ => rfl) H _ bs hts
            RunNestRel.congr hd ihm ih (hR ts hts') _ _ (hR' ts ((hSS _ _).1 hts')) .plain
        exact fun H o a ⟨_, e₂⟩ ⟨h₁, h₂, h₃⟩ =>
          ⟨(hEE _ _).1 h₁, fun hp => (hAA _ H a).1 (h₂ hp),
            RunNestDesRel.to_plain_drop hd ihm ih (hG _ h₁) (Nesting.lift_drop₃ hτ) _
              (hG' _ ((hEE _ _).1 h₁)) _ _ (hGE _ ((hEEE _ _).1 h₁)) H o a e₂ h₃⟩
      | nested hνE => exact absurd (hB.eq_plain hν).2 hνE
    | nested _ hν' => exact absurd (hB.eq_plain hν).1 hν'
  | .nested (ps := ps) (B := B) hi _ hΘ hRΘ R hR _ hG _, hτ, _, h', _, _, hE => by
    have hB := Term.nest_drop₃ (fun _ => .inl ⟨rfl, rfl, rfl⟩) (Nesting.liftN_drop₃ ps.length hτ) B
    cases h' with
    | cons hi' hν' hΘ' hRΘ' F' R' hF' hR' _ hG' _ =>
      cases hE with
      | cons _ hΘE _ hFE _ _ _ hGE _ _ =>
        obtain rfl := Option.some.inj (hi.symm.trans hi')
        have hSS := TelRel.unique hd ihm hΘ _ _ hΘ'
        have hSE := TelRel.unique hd ihm hΘ _ _ hΘE
        have hEE := AbstractionRel.unique_of_nestRel hd ihm hΘE hFE hΘ' hF'
        have hRΘΘ := RunTelRel.congr hd ihm ih hRΘ _ _ hRΘ' fun _ => .plain
        exact fun H o a ⟨e₁, e₂⟩ ⟨h₂, h₃⟩ =>
          have e₁' := (hEE _ _).1 e₁
          ⟨e₁', fun hp H₁ hH₁ ts bs hts ϖ =>
            have hts₁ := (hRΘΘ _ _ _).2 hts
            have hts' := RunTelRel.fieldsRel hd ihm hRΘ (fun _ => rfl) _ _ hΘ (fun _ => rfl) H₁ _
              bs hts₁
            have htsE := (hSE _ _).1 hts'
            have ⟨w, H₂, Rc, he, hw⟩ := h₂ hp H₁ hH₁ ts bs hts₁ ϖ
            ⟨w, H₂, Rc, he, RunNestRel.to_plain hd ihm ih (hR ts hts') (hB.plain_of_plain hν') _
              (hR' ts ((hSS _ _).1 hts')) _ _ (hFE ts htsE) H₂ _ w (e₁ ts ts htsE) hw⟩,
            RunNestDesRel.to_plain_drop hd ihm ih (hG _) (Nesting.lift_drop₃ hτ) _ (hG' _ e₁') _ _
              (hGE _ e₁) H o a e₂ h₃⟩
      | nested hνE => exact absurd (hB.plain_iff.1 hν') hνE
    | nested hi' hν' hΘ' hRΘ' R' hR' _ hG' =>
      cases hE with
      | cons hνE => exact absurd (hB.plain_iff.2 hνE) hν'
      | nested _ hΘE _ hFE _ _ _ hGE =>
        obtain rfl := Option.some.inj (hi.symm.trans hi')
        have hSS := TelRel.unique hd ihm hΘ _ _ hΘ'
        have hSE := TelRel.unique hd ihm hΘ _ _ hΘE
        have hRΘΘ := RunTelRel.congr hd ihm ih hRΘ _ _ hRΘ' fun _ => .plain
        exact fun H o a ⟨e₁, e₂⟩ ⟨h₂, h₃⟩ =>
          ⟨fun hp H₁ hH₁ ts bs hts ϖ =>
            have hts₁ := (hRΘΘ _ _ _).2 hts
            have hts' := RunTelRel.fieldsRel hd ihm hRΘ (fun _ => rfl) _ _ hΘ (fun _ => rfl) H₁ _
              bs hts₁
            have htsE := (hSE _ _).1 hts'
            have ⟨w, H₂, Rc, he, hw⟩ := h₂ hp H₁ hH₁ ts bs hts₁ ϖ
            ⟨w, H₂, Rc, he, RunNestRel.to_plain hd ihm ih (hR ts hts') hB _
              (hR' ts ((hSS _ _).1 hts')) _ _ (hFE ts htsE) H₂ _ w (e₁ ts ts htsE) hw⟩,
            RunNestDesRel.to_plain_drop hd ihm ih (hG (.sort ⟨.type, .zero⟩))
              (Nesting.lift_drop₃ hτ) _ (hG' (.sort ⟨.type, .zero⟩)) _ _
              (hGE (.sort ⟨.type, .zero⟩)) H o a e₂ h₃⟩
termination_by structural h _ _ _ _ _ _ => h

theorem RunNestDesRel.to_plain {sig : Signature} {ι : Interpretation} {P : Program} {n : Nat}
    (hd : sig.Distinct) (ihm : ∀ m, m < n → (levelRel sig ι m).IsPer)
    (ih : ∀ m, m < n → RunLevelRel.Unique ((levelRel sig ι m).run P))
    {D : Name} {Γ : Scope} {ν : Nesting RunNestLeaf Γ} {ns : List Name}
    {ds : Destructors 0 Γ ns} {θ : Subst 0 [] Γ} {S : RunObsRel} :
    RunNestDesRel sig ι P n (fun m _ => levelRel sig ι m) D @ν ds @θ S →
      Nesting.All (fun Y => ∀ A R', RunNestRel sig ι P n (fun m _ => levelRel sig ι m) .plain A R' →
        ∀ H t a, Y A H t a ↔ R' H t a) @ν →
      ∀ (S' : RunObsRel),
        RunDesRel sig ι P n (fun m _ => levelRel sig ι m) D (fun _ => .plain) ds @θ S' →
      ∀ (s : Quality) (SE : ObsRel),
        DesRel sig ι n (fun m _ => levelRel sig ι m) s (fun _ => .plain) ds @θ SE →
        ∀ H o a, SE o o → S H o a → S' H o a
  | .nil, _, _, h', _, _, _ => by cases h'; exact fun _ _ _ _ _ => trivial
  | .cons (ps := ps) (ψ := ψ) (ς := ς) (SΘ := SΘ) (i := i) hi _ hΘ hRΘ F R hF hR _ hG _ _, hν,
      _, h', _, _, hE => by
    cases h' with
    | cons hi' hΘ' hRΘ' F' R' hB' hF' hR' _ hG' _ =>
      cases hE with
      | cons hΘE FE hBE hFE _ _ _ hGE _ _ =>
        obtain rfl := Option.some.inj (hi.symm.trans hi')
        have hEE := AbstractionRel.unique_of_nestRel hd ihm hΘ hF hΘ' fun ts hts =>
          have ⟨_, hv⟩ := hB' ts hts
          .plain hv (hF' ts hts _ hv)
        have hEEE := AbstractionRel.unique_of_nestRel hd ihm hΘ hF hΘE fun ts hts =>
          have ⟨_, hv⟩ := hBE ts hts
          .plain hv (hFE ts hts _ hv)
        have hAA := RunAbstractionRel.unique_of_runNestRel (i := i) (ψ := ψ) (ς := ς) hd ihm ih
          hΘ hRΘ hR hΘ' hRΘ' fun ts hts =>
            have ⟨_, hv⟩ := hB' ts hts
            .plain hv (hR' ts hts _ hv)
        exact fun H o a ⟨e₁, e₂⟩ ⟨h₁, h₂, h₃⟩ =>
          ⟨(hEE _ _).1 h₁, fun hp => (hAA _ H a).1 (h₂ hp),
            RunNestDesRel.to_plain hd ihm ih (hG _ h₁) (Nesting.lift_rel₃ hν) _
              (hG' _ ((hEE _ _).1 h₁)) _ _ (hGE _ ((hEEE _ _).1 h₁)) H o a e₂ h₃⟩
      | recursive hrs' => cases hrs'
      | nested hrs' => exact nomatch hrs'
    | recursive _ hrs' => cases hrs'
    | nested _ hrs' => exact nomatch hrs'
  | .nested (ps := ps) (B := B) (SΘ := SΘ) hi _ hΘ hRΘ R hR _ hG _, hν, _, h', _, _, hE => by
    cases h' with
    | cons hi' hΘ' hRΘ' F' R' hB' hF' hR' _ hG' _ =>
      cases hE with
      | cons hΘE FE hBE hFE _ _ _ hGE _ _ =>
        obtain rfl := Option.some.inj (hi.symm.trans hi')
        have hSS := TelRel.unique hd ihm hΘ _ _ hΘ'
        have hEE := AbstractionRel.unique_of_fieldRel hd ihm hΘE hBE hFE hΘ' hF'
        have hRΘΘ := RunTelRel.congr hd ihm ih hRΘ _ _ hRΘ' fun _ => .plain
        exact fun H o a ⟨e₁, e₂⟩ ⟨h₁, h₂⟩ =>
          have e₁' := (hEE _ _).1 e₁
          ⟨e₁', fun hp H₁ hH₁ ts bs hts ϖ =>
            have hts₁ := (hRΘΘ _ _ _).2 hts
            have hts' := RunTelRel.fieldsRel hd ihm hRΘ (fun _ => rfl) _ _ hΘ (fun _ => rfl) H₁ _ bs
              hts₁
            have hts'' := (hSS _ _).1 hts'
            have ⟨_, hv⟩ := hB' ts hts''
            have ⟨w, H₂, Rc, he, hw⟩ := h₁ hp H₁ hH₁ ts bs hts₁ ϖ
            ⟨w, H₂, Rc, he, RunNestRel.to_plain hd ihm ih (hR ts hts')
              (.plain (Term.nest_rel₃ (Nesting.liftN_rel₃ ps.length hν) B)) _
              (.plain hv (hR' ts hts'' _ hv)) _ _
              (.plain hv (hF' ts hts'' _ hv)) H₂ _ w
              (e₁' ts ts hts'') hw⟩,
            RunNestDesRel.to_plain hd ihm ih (hG _) (Nesting.lift_rel₃ hν) _ (hG' _ e₁') _ _
              (hGE _ e₁) H o a e₂ h₂⟩
      | recursive hrs' => cases hrs'
      | nested hrs' => exact nomatch hrs'
    | recursive _ hrs' => cases hrs'
    | nested _ hrs' => exact nomatch hrs'
termination_by structural h _ _ _ _ _ _ => h

end

end Sic.Core
