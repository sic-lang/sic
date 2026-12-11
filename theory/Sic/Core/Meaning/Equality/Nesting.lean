module

public import Sic.Core.Meaning
public import Sic.Core.Nesting.Relation
import Sic.Core.Meaning.Equality.Properties
import Sic.Core.Meaning.Levels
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
  | .codata h hqp hl hA hadm hs hκ hn hrec S hS =>
    .codata h hqp hl hA hadm hs hκ (Nat.le_trans hn hmn) hrec S (NestDesRel.levelLe hmn hS)
  | .codataProp h hqp hl hA hadm hκ hn hrec S hS =>
    .codataProp h hqp hl hA hadm hκ (Nat.le_trans hn hmn) hrec S (NestDesRel.levelLe hmn hS)
termination_by structural h => h

theorem NestDesRel.levelLe {sig : Signature} {ι : Interpretation} {m n : Nat} (hmn : m ≤ n)
    {s : Quality} {Γ : Scope} {ν : Nesting NestLeaf Γ} {ns : List Name} {ds : Destructors 0 Γ ns}
    {θ : Subst 0 [] Γ} {S : ObsRel} :
    NestDesRel sig ι m (fun k _ => levelRel sig ι k) s @ν ds @θ S →
      NestDesRel sig ι n (fun k _ => levelRel sig ι k) s @ν ds @θ S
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
    | data h' _ _ hv' => exact (hd.inst_data_codata h' h hv'.symm).elim
    | codata h' _ _ hv' hs' =>
      obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.codataInst_unique h h' hv'
      exact nomatch hκ.symm.trans hs'
  | univBelow _ m hm hu =>
    cases levelRel_univ_iff.1 hu with
    | data h' _ _ hv' => exact (hd.inst_data_codata h' h hv'.symm).elim
    | codata h' _ _ hv' hs' =>
      obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.codataInst_unique h h' hv'
      exact nomatch hκ.symm.trans hs'

mutual

theorem NestRel.agree {sig : Signature} {ι : Interpretation} {n : Nat} (hd : sig.Distinct)
    (ih : ∀ m, m < n → (levelRel sig ι m).IsPer)
    {s : Quality} {τ : Nest NestLeaf} {A : Term 0 []} {F : TermRel} :
    NestRel sig ι n (fun m _ => levelRel sig ι m) s τ A F →
      Nest.All (fun Y => ∀ A s' F', NestRel sig ι n (fun m _ => levelRel sig ι m) s' .plain A F' →
        ∀ t u, Y A t u ↔ F' t u) τ →
      ∀ (s' : Quality) (F' : TermRel),
        NestRel sig ι n (fun m _ => levelRel sig ι m) s' .plain A F' →
        ∀ t u, F t u ↔ F' t u
  | .plain hA hF, _, _, _, h' => NestRel.unique hd ih (.plain hA hF) _ _ h'
  | .direct (Y := Y) _, hτ, _, _, h' => by
    cases hτ with
    | direct hY => exact hY _ _ _ h'
  | .codata (D := D) (qs := qs) (ls := ls) (ps := ps) (as := as) h hqp hl hA _ _ hκ hn hrec _ hS,
      hτ, _, _, h' => by
    cases hτ with
    | inst hνs =>
      subst hA
      cases h' with
      | plain hA' hF' =>
        cases Computesι.det hd (Whnf.inst D qs ls ps as).computes hA'
        obtain ⟨m, hm, _, hu, rfl⟩ := FieldRel.codata_type hd h hqp hκ hF'
        cases hu with
        | data h' _ _ hv' => exact (hd.inst_data_codata h' h hv'.symm).elim
        | codata h' _ _ hv' _ _ E hE hv₀ _ hS' _ hb hm' =>
          obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.codataInst_unique h h' hv'
          obtain ⟨hdecl, hT, rfl⟩ := h
          exact TermRel.computed_congr fun v w => ((CodataType.blockRel_iff_corecRel hE.isPer hm'
            (TypeDeclaration.codataTypes_nodup (hd.nodup hdecl)) hT hv₀ fun X hX _ hA' o₁ o₂ =>
              (hb X hX _ hT _ _ hA' o₁ o₂).symm.trans
              (NestDesRel.agree hd ih hS (Nesting.ofArgs_rel₃ hνs) _ _ (by
                have hS'' := hS' X hX _ hT _ hl _ hv₀
                simp only [hrec.nestAt, Nest.map] at hS''
                exact (hS''.atClosedValues hd).levelLe hm) o₁ o₂).symm) v w).symm
  | .codataProp (D := D) (qs := qs) (ls := ls) (ps := ps) (as := as) h hqp hl hA _ hκ hn hrec _ hS,
      hτ, _, _, h' => by
    cases hτ with
    | inst hνs =>
      subst hA
      cases h' with
      | plain hA' hF' =>
        cases Computesι.det hd (Whnf.inst D qs ls ps as).computes hA'
        obtain ⟨m, hm, _, hu, rfl⟩ := FieldRel.codata_prop hd h hqp hκ hF'
        cases hu with
        | data h' _ _ hv' => exact (hd.inst_data_codata h' h hv'.symm).elim
        | codata h' _ _ hv' _ _ E hE hv₀ _ hS' _ hb hm' =>
          obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.codataInst_unique h h' hv'
          obtain ⟨hdecl, hT, rfl⟩ := h
          exact fun _ _ => (CodataType.blockTruth_iff_truth hE.isPer hm'
            (TypeDeclaration.codataTypes_nodup (hd.nodup hdecl)) hT hv₀ fun B hB _ hA' o₁ o₂ =>
              (hb B hB _ hT _ _ hA' o₁ o₂).symm.trans
              (NestDesRel.agree hd ih hS (Nesting.ofArgs_rel₃ hνs) _ _ (by
                have hS'' := hS' B hB _ hT _ hl _ hv₀
                simp only [hrec.nestAt, Nest.map] at hS''
                exact (hS''.atClosedValues hd).levelLe hm) o₁ o₂).symm).symm
termination_by structural h _ _ _ _ => h

theorem NestDesRel.agree {sig : Signature} {ι : Interpretation} {n : Nat} (hd : sig.Distinct)
    (ih : ∀ m, m < n → (levelRel sig ι m).IsPer)
    {s : Quality} {Γ : Scope}
    {ν : Nesting NestLeaf Γ} {ns : List Name} {ds : Destructors 0 Γ ns} {θ : Subst 0 [] Γ}
    {S : ObsRel} :
    NestDesRel sig ι n (fun m _ => levelRel sig ι m) s @ν ds @θ S →
      Nesting.All (fun Y => ∀ A s' F',
        NestRel sig ι n (fun m _ => levelRel sig ι m) s' .plain A F' →
        ∀ t u, Y A t u ↔ F' t u) @ν →
      ∀ (s' : Quality) (S' : ObsRel),
        DesRel sig ι n (fun m _ => levelRel sig ι m) s' (fun _ => .plain) ds @θ S' →
        ∀ o₁ o₂, S o₁ o₂ ↔ S' o₁ o₂
  | .nil, _, _, _, h' => by cases h'; exact fun _ _ => .rfl
  | .cons (ps := ps) (SΘ := SΘ) _ hΘ F hF _ hBresp _ hG _ _, hν, _, _, h' => by
    have hSΘp := TelRel.isPer hd ih (fun _ => .plain) hΘ
    have hEp := AbstractionRel.isPer hSΘp (fun ts hts => NestRel.isPer hd ih .plain (hF ts hts))
      hBresp
    cases h' with
    | cons hΘ' F' hB' hF' _ _ _ hG' _ _ =>
      have hEE := AbstractionRel.unique_of_agree hd ih hΘ hΘ' fun ts hts hts' =>
        have ⟨_, hv⟩ := hB' ts hts'
        NestRel.agree hd ih (hF ts hts) .plain _ _ (.plain hv (hF' ts hts' _ hv))
      exact ObsRel.cons_congr hEp hEE fun f hf =>
        NestDesRel.agree hd ih (hG f hf) (Nesting.lift_rel₃ hν) _ _ (hG' f ((hEE f f).1 hf))
    | recursive hrs' => cases hrs'
    | nested hrs' => exact nomatch hrs'
  | .nested (ps := ps) (B := B) (SΘ := SΘ) _ hΘ F hF _ _ _ hG _, hν, _, _, h' => by
    cases h' with
    | cons hΘ' F' hB' hF' _ hBresp' _ hG' _ _ =>
      have hSΘp' := TelRel.isPer hd ih (fun _ => .plain) hΘ'
      have hEE := AbstractionRel.unique_of_agree hd ih hΘ hΘ' fun ts hts hts' =>
        have ⟨_, hv⟩ := hB' ts hts'
        NestRel.agree hd ih (hF ts hts) (Term.nest_rel₃ (Nesting.liftN_rel₃ ps.length hν) B) _ _
          (.plain hv (hF' ts hts' _ hv))
      have hEp' := AbstractionRel.isPer hSΘp'
        (fun ts hts => have ⟨_, hv⟩ := hB' ts hts; FieldRel.isPer hd ih (hF' ts hts _ hv)) hBresp'
      have hGG : ∀ f, AbstractionRel _ F' f f → ∀ o₁ o₂, _ ↔ _ := fun f hf =>
        NestDesRel.agree hd ih (hG f) (Nesting.lift_rel₃ hν) _ _ (hG' f hf)
      exact fun o₁ o₂ =>
        ⟨fun ⟨h₁, h₂⟩ =>
          have h₁' := (hEE _ _).1 h₁
          ⟨h₁', (hGG _ (hEp'.left h₁') o₁ o₂).1 h₂⟩,
        fun ⟨h₁', h₂'⟩ =>
          ⟨(hEE _ _).2 h₁', (hGG _ (hEp'.left h₁') o₁ o₂).2 h₂'⟩⟩
    | recursive hrs' => cases hrs'
    | nested hrs' => exact nomatch hrs'
termination_by structural h _ _ _ _ => h

end

end Sic.Core
