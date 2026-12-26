module

public import Sic.Core.Soundness.DeclaredTypes
public import Sic.Core.Soundness.Signature
import Sic.Core.Meaning.Exactness
import Sic.Core.Meaning.Judgments
import Sic.Core.Meaning.Levels.Results
import Sic.Core.Meaning.Uniqueness
import Sic.Core.Soundness.Closed
import Sic.Core.Soundness.Constructors
import Sic.Core.Soundness.Levels
import Sic.Core.Soundness.Nesting.Common.Types
import Sic.Core.Soundness.Nesting.Positions
import Sic.Core.Soundness.Rules
import Sic.Core.Soundness.StructuralEquality
import Sic.Core.Soundness.Substitution
import Sic.Core.Substitution.Nesting
import Sic.Core.Syntax.Signature

/-!
# Soundness of the Rules of the Corecursors

This module states that the rules `(d)`, `(d_≡)`, `(corec)`, `(corec_≡)`, `(β)` and `(η_d)` of annex
15 of RFC 36 keep the meaning of annex 21, as `Sic/Core/Soundness/Rules.lean` states it of the other
rules, from the meaning of the codata types.
The equality of the corecursors is proved by coinduction.
A recursive destructor resumes its position, a constructor of the type of positions of the prelude,
which the recursors on its constructor and on the pairs of a packing eliminate, as
`Sic/Core/Soundness/Recursors.lean` reduces them, in a block of a universe; in a block of
propositions, the recursors take no step, and the position that the branch computes to gives the
new state or the proof of the result.

ADE prove the validity of the rules of their eliminators in
`Definition/LogicalRelation/Substitution/Introductions/`, one module for each type.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading
open Sic.Math (IsPer)

section

variable {sig : Signature} {ι : Interpretation}

/-! ## Observations

An observation of two equal closed terms of an instance of a codata type of a meaningful
declaration, by a destructor whose result the block records in a universe, computes, by the
reduction of their terms, then by `(β_⟶)` or by `(transp_d⟶)`, as the observations of the canonical
terms that both compute to, corecursors or casts, which the equality of the instance relates,
whatever the instance that an observation carries.
An observation by a destructor whose result the block records as a proposition takes no step, and
the equality of the destructors reads its result in a sort of the recorded quality, a proposition,
whose truth holds of any term.
The destructors before the one observed are, in its telescope and its result, the observations of
the term, which compute as those of the canonical term that it computes to, so that the equality of
the destructors relates them, from the first destructor to the observed one.
On a proposition, whose proofs need not compute, the truth of the instance gives abstractions that
its destructors relate, and every result is a proposition, whose truth holds of any term, so that
the observations of the proofs need not compute.
The results of the destructors are types at every pair of equal substitutions of their context,
which the destructors of a meaningful declaration give, so that the type of an observation is a
type. -/

/-- An observation by a destructor whose result the block records in a universe reduces the term
that it observes, step by step. -/
theorem RedStar.obs {sig' : Signature} {k : Nat} {Γ Δ : Scope} {D : Name} {qs : List Quality}
    {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ Δ} {d : Name} {bs : Terms k Γ}
    {decl : TypeDeclaration} {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    {κ_B : Universe decl.levels} (hT : sig'.HasCodataType D decl T)
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (hB : (T.body hqp.inst).resultSort d = some κ_B) (hκ : κ_B.quality = .type)
    {t t' : Term k Γ} (h : RedStar sig' t t') :
    RedStar sig' (.obs D qs ls ps as t d bs) (.obs D qs ls ps as t' d bs) := by
  induction h with
  | refl => exact .refl _
  | step h _ ih => exact .step (.obs h hT hqp hB hκ) ih

theorem Computesι.obs_canonical (hd : sig.Distinct) {Δ₁ Δ₂ : Scope} {D₁ D₂ D : Name}
    {qs₁ qs₂ : List Quality} {ls₁ ls₂ : List (Level 0)} {ps₁ ps₂ : List Grade}
    {as₁ : InstanceArgs 0 [] Δ₁} {as₂ : InstanceArgs 0 [] Δ₂} {u : Term 0 []} {o : Observations}
    (hu : u.CanonicalObservations sig D o) {d : Name} {bs : Terms 0 []} {v : Term 0 []} :
    Computesι sig ι (.obs D₁ qs₁ ls₁ ps₁ as₁ u d bs) v →
      Computesι sig ι (.obs D₂ qs₂ ls₂ ps₂ as₂ u d bs) v := by
  have hd := hd.interpret (ι := ι)
  have hc := hu.canonical.interpret (ι := ι)
  rintro ⟨hs, hv⟩
  cases hs with
  | refl =>
    cases hv with
    | canonical hc' => cases hc'
    | ne hn => cases hn with | obs hn => exact (hc.not_neutral hd hn).elim
  | step h hs =>
    cases h with
    | beta h hi hD hI hg hv' hd hT hB hκ hw =>
      exact ⟨.step (.beta h hi hD hI hg hv' hd hT hB hκ hw) hs, hv⟩
    | obs h => exact (hc.not_red hd h).elim
    | castObs hκ₀ hκ hT hI₁ hI₂ h₁ h₂ hh hd hB hκB ts ts' u' hu' hts' =>
      exact ⟨.step (.castObs hκ₀ hκ hT hI₁ hI₂ h₁ h₂ hh hd hB hκB ts ts' u hu' hts') hs, hv⟩

/-- The observations compute alike by the first destructor, when its result is not a proposition,
or when the quality `s` is not that of the propositions and its result is a recursive one, which
the destructor records in the sort of its block. -/
theorem ObsEquiv.head {s : Quality} {k : Nat} {Γ : Scope} {d : Name} {ns : List Name}
    {ps : List Parameter} {p q ς : Grade} {Θ : Telescope k Γ ps} {κs : List (Universe k)}
    {B : Term k (Γ.extend ps.length)}
    {κ : Universe k} {ψ : ResultOwnership Grade ps.length}
    {ds : Destructors k (.secondOrder ps ψ :: Γ) ns} {f o : Observations}
    (h : ObsEquiv sig ι s (.cons (d := d) p q ς Θ κs B κ ψ ds) f o) {s' : Quality}
    (hs : s = .prop → s' = .prop) (hκ : s' = .prop ∨ κ.quality = .type) :
    s' = .prop ∨
      ∀ τ w, Computesι sig ι ((f d ps).subst τ) w ↔ Computesι sig ι ((o d ps).subst τ) w :=
  match h, hκ with
  | .inl h, _ => .inl (hs h)
  | _, .inl h => .inl h
  | .inr h, .inr hq => .inr (h .here hq)

/-- The observations compute alike by the first destructor, unless the quality `s` or that of the
result of the destructor is that of the propositions. -/
theorem ObsEquiv.head_or {s : Quality} {k : Nat} {Γ : Scope} {d : Name} {ns : List Name}
    {ps : List Parameter} {p q ς : Grade} {Θ : Telescope k Γ ps} {κs : List (Universe k)}
    {B : Term k (Γ.extend ps.length)}
    {κ : Universe k} {ψ : ResultOwnership Grade ps.length}
    {ds : Destructors k (.secondOrder ps ψ :: Γ) ns} {f o : Observations}
    (h : ObsEquiv sig ι s (.cons (d := d) p q ς Θ κs B κ ψ ds) f o) :
    s = .prop ∨ κ.quality = .prop ∨
      ∀ τ w, Computesι sig ι ((f d ps).subst τ) w ↔ Computesι sig ι ((o d ps).subst τ) w := by
  rcases h with h | h
  · exact .inl h
  cases hq : κ.quality with
  | type => exact .inr (.inr (h .here hq))
  | prop => exact .inr (.inl rfl)

theorem FieldRel.congr_computes {n : Nat} {s : Quality} {v : Term 0 []} {F : TermRel}
    (hF : FieldRel sig ι n (fun m _ => levelRel sig ι m) s v F) {a a' b b' : Term 0 []}
    (h : s = .prop ∨ ((∀ w, Computesι sig ι a w ↔ Computesι sig ι a' w) ∧
      ∀ w, Computesι sig ι b w ↔ Computesι sig ι b' w)) : F a b ↔ F a' b' := by
  cases hF with
  | univ hs _ | univBelow hs _ _ _ =>
    rcases h with h | ⟨ha, hb⟩
    · exact absurd (hs.symm.trans h) (by decide)
    · simp only [TermRel.computed, ha, hb]
  | prop _ | propBelow _ _ _ => exact .rfl

theorem FieldRel.isProp {n : Nat} {s : Quality} {v : Term 0 []} {F : TermRel} (hs : s = .prop) :
    FieldRel sig ι n (fun m _ => levelRel sig ι m) s v F → IsProp sig ι v
  | .univ h _ | .univBelow h _ _ _ => nomatch hs.symm.trans h
  | .prop h => ⟨n, _, levelRel_prop_iff.2 h⟩
  | .propBelow m _ h => ⟨m, _, h⟩

theorem AbstractionRel.congr_computes {n : Nat} {s : Quality} {ps : List Parameter}
    {SΘ : FieldsRel} {F : Terms 0 [] → TermRel} (hSp : IsPer SΘ)
    (hF : ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms →
      ∃ v, FieldRel sig ι n (fun m _ => levelRel sig ι m) s v (F ts.terms))
    {f₁ f₂ g₁ g₂ : Term 0 (Scope.extend [] ps.length)}
    (h : s = .prop ∨ ((∀ τ w, Computesι sig ι (f₁.subst τ) w ↔ Computesι sig ι (g₁.subst τ) w) ∧
      ∀ τ w, Computesι sig ι (f₂.subst τ) w ↔ Computesι sig ι (g₂.subst τ) w)) :
    AbstractionRel SΘ F f₁ f₂ ↔ AbstractionRel SΘ F g₁ g₂ := by
  have key : ∀ ts us : Args 0 [] ps, SΘ ts.terms us.terms →
      (F ts.terms (f₁.subst ts.toSubst) (f₂.subst us.toSubst) ↔
        F ts.terms (g₁.subst ts.toSubst) (g₂.subst us.toSubst)) := fun ts us hts => by
    obtain ⟨v, hv⟩ := hF ts (hSp.left hts)
    exact hv.congr_computes (h.imp_right fun ⟨h₁, h₂⟩ => ⟨h₁ _, h₂ _⟩)
  exact ⟨fun h' ts us hts => (key ts us hts).1 (h' ts us hts),
    fun h' ts us hts => (key ts us hts).2 (h' ts us hts)⟩

/-- At a nesting with positions, the relation of a type that computes only to types of sorts of the
quality `q` relates alike terms that compute alike, unless `s` or `q` is the quality of the
propositions, whose proofs need not compute. -/
theorem NestRel.congr_computes_inst (hd : sig.Distinct) {n : Nat} {s q : Quality}
    {νs : List (Nest NestLeaf)} {A : Term 0 []} {F : TermRel}
    (hF : NestRel sig ι n (fun m _ => levelRel sig ι m) s (.inst νs) A F)
    (hA : ∀ v, Computesι sig ι A v → ∃ k, v.IsTypeOfSort sig q k) {a a' b b' : Term 0 []}
    (h : s = .prop ∨ q = .prop ∨ ((∀ w, Computesι sig ι a w ↔ Computesι sig ι a' w) ∧
      ∀ w, Computesι sig ι b w ↔ Computesι sig ι b' w)) : F a b ↔ F a' b' := by
  cases hF with
  | codata h' hI hA' _ hs hκ =>
    subst hA'
    obtain ⟨k, hk⟩ := hA _ (Whnf.inst ..).computes
    have hq := (Term.IsTypeOfSort.unique hd hk
      (.inst h'.1 (h'.2.2 ▸ TypeDeclaration.codata_name_mem_names h'.2.1) hI rfl)).1
    rcases h with h | h | ⟨ha, hb⟩
    · exact absurd (hs.symm.trans h) (by decide)
    · exact absurd (h.symm.trans (hq.trans hκ)) (by decide)
    · simp only [TermRel.computed, ha, hb]
  | codataProp | dataProp => exact .rfl
  | data h' hI hA' _ hs hκ =>
    subst hA'
    obtain ⟨k, hk⟩ := hA _ (Whnf.inst ..).computes
    have hq := (Term.IsTypeOfSort.unique hd hk
      (.inst h'.1 (h'.2.2 ▸ TypeDeclaration.name_mem_names h'.2.1) hI rfl)).1
    rcases h with h | h | ⟨ha, hb⟩
    · exact absurd (hs.symm.trans h) (by decide)
    · exact absurd (h.symm.trans (hq.trans hκ)) (by decide)
    · simp only [TermRel.computed, ha, hb]

/-- A relation given at the instances of a block whose terms, at the instances that the relation
`E` relates, are those that `FieldRel` gives the first instance, at the names of the block, and the
same at both instances at the other names, is at each pair of `E` the equality of the terms of the
second instance at the names of the block, and itself at the other names. -/
theorem NestLeaf.agree_of_fieldRel (hd : sig.Distinct) {n : Nat} {s : Quality} {κ : Universe 0}
    {names : List Name} {E : IndexRel (Term 0 [])} {R : Name → NestLeaf}
    (hR : ∀ D ∈ names, ∀ B₁ B₂, E D B₁ B₂ → ∃ v, Computesι sig ι B₁ v ∧
      FieldRel sig ι n (fun m _ => levelRel sig ι m) s v (R D B₁))
    (hRE : ∀ D B₁ B₂, E D B₁ B₂ → ∀ t u, R D B₁ t u ↔ R D B₂ t u)
    (hI : ∀ D ∈ names, ∀ B₁ B₂, E D B₁ B₂ → ValidEqTerm₀ sig ι B₁ B₂ (.sort κ))
    (D : Name) (B₁ B₂ : Term 0 []) (hB : E D B₁ B₂) (t u : Term 0 []) :
    R D B₁ t u ↔ (D ∈ names → ValidEqTerm₀ sig ι t u B₂) ∧ (D ∉ names → R D B₂ t u) := by
  by_cases hD : D ∈ names
  · obtain ⟨v, hcv, hFv⟩ := hR D hD B₁ B₂ hB
    have hT := (hI D hD B₁ B₂ hB).sortType
    exact ⟨fun h => ⟨fun _ => (hFv.validEqTerm hd hcv h).conv hT, fun h' => absurd hD h'⟩,
      fun ⟨h, _⟩ => hFv.of_validEqTerm hcv ((h hD).conv hT.symm)⟩
  · exact ⟨fun h => ⟨fun h' => absurd h' hD, fun _ => (hRE D B₁ B₂ hB t u).1 h⟩,
      fun ⟨_, h⟩ => (hRE D B₁ B₂ hB t u).2 (h hD)⟩

/-- At a nesting of the names of a block whose positions are given relations that agree on the
relation `E` between the instances of the block, the relation of a type is the equality of its terms
when the relation of the type at relations that agree on `E` is the relation of a type at the other
side, and the relations of the positions are, at each pair of `E`, the equality of the terms of the
second instance; all these relations are the same at instances equal up to the values of their
levels. -/
theorem NestRel.validEqTerm_of_agree (hd : sig.Distinct) {n : Nat} {s : Quality}
    {names : List Name} {E : IndexRel (Term 0 [])} {R : Name → NestLeaf} {νs : List (Nest Name)}
    (hνs : Nest.All (· ∈ names) (.inst νs)) (hE : ∀ D B₁ B₂, E D B₁ B₂ → E D B₁ B₁)
    (hR : ∀ D B₁ B₂, E D B₁ B₂ → ∀ t u, R D B₁ t u ↔
      (D ∈ names → ValidEqTerm₀ sig ι t u B₂) ∧ (D ∉ names → R D B₂ t u))
    (hRI : ∀ D, Term.LevelInvariant (R D)) {A₁ A₂ : Term 0 []}
    (h₁ : ∀ R₁ R₂ : Name → NestLeaf, (∀ D, Term.LevelInvariant (R₁ D)) →
      (∀ D, Term.LevelInvariant (R₂ D)) →
      (∀ D B₁ B₂, E D B₁ B₂ → ∀ t u, R₁ D B₁ t u ↔ R₂ D B₂ t u) →
      ∃ F, NestRel sig ι n (fun m _ => levelRel sig ι m) s (Nest.map R₁ (.inst νs)) A₁ F ∧
        NestRel sig ι n (fun m _ => levelRel sig ι m) s (Nest.map R₂ (.inst νs)) A₂ F)
    (hA : ∃ κ₁ : Universe 0, κ₁.quality ≤ s ∧ κ₁.level.closedValue ≤ n ∧
      ValidEqTerm₀ sig ι A₁ A₁ (.sort κ₁))
    {F : TermRel}
    (hF : NestRel sig ι n (fun m _ => levelRel sig ι m) s (Nest.map R (.inst νs)) A₁ F)
    (t u : Term 0 []) : F t u ↔ ValidEqTerm₀ sig ι t u A₁ := by
  have ih := levelRel_isPer_lt (ι := ι) hd n
  let V : Name → NestLeaf := fun D B t u =>
    (D ∈ names → ValidEqTerm₀ sig ι t u B) ∧ (D ∉ names → R D B t u)
  have hVV : ∀ D B₁ B₂, E D B₁ B₂ → ∀ t u, V D B₁ t u ↔ V D B₂ t u := fun D B₁ B₂ hB t u =>
    (hR D B₁ B₁ (hE D B₁ B₂ hB) t u).symm.trans (hR D B₁ B₂ hB t u)
  have hVI : ∀ D, Term.LevelInvariant (V D) := NestLeaf.levelInvariant_validOr hRI
  obtain ⟨F₁, h₁₁, h₁₂⟩ := h₁ R V hRI hVI hR
  obtain ⟨F₂, h₂₁, h₂₂⟩ := h₁ V V hVI hVI hVV
  have hV : Nest.All (fun Y => ∀ A t u, Y A t u ↔ ValidEqTerm₀ sig ι t u A)
      (Nest.map V (.inst νs)) :=
    Nest.All.map_rel₃ (r := fun (Y : NestLeaf) (_ _ : NestLeaf) =>
        ∀ A t u, Y A t u ↔ ValidEqTerm₀ sig ι t u A) (f := V) (g := V) (h := V)
      (fun D hD A t u => ⟨fun h => h.1 hD, fun h => ⟨fun _ => h, fun h' => absurd hD h'⟩⟩) hνs
  exact (NestRel.unique hd ih hF _ _ h₁₁ t u).trans
    ((NestRel.unique hd ih h₁₂ _ _ h₂₂ t u).trans (h₂₁.validEqTerm_iff hd hV (fun _ => hA) t u))

theorem DesRel.headNested (hd : sig.Distinct) {n : Nat} {s : Quality} {rs : Nat → Nest NestLeaf}
    {Γ : Scope} {d : Name} {ns : List Name} {ps : List Parameter} {p q ς : Grade}
    {Θ : Telescope 0 Γ ps} {κs : List (Universe 0)}
    {B : Term 0 (Γ.extend ps.length)} {κ_B : Universe 0}
    {ψ : ResultOwnership Grade ps.length} {ds : Destructors 0 (.secondOrder ps ψ :: Γ) ns}
    {θ : Subst 0 [] Γ} {S : ObsRel}
    (h : DesRel sig ι n (fun m _ => levelRel sig ι m) s rs (.cons (d := d) p q ς Θ κs B κ_B ψ ds)
      @θ S)
    {νs : List (Nest NestLeaf)} (hr : rs 0 = .inst νs)
    (hB : ∀ ts : Args 0 [] ps,
      EqSubst sig ι (Context.empty.append (Θ.subst θ)) ts.toSubst ts.toSubst →
      ∀ v, Computesι sig ι (B.subst (Subst.append θ ts.toSubst)) v →
        ∃ k, v.IsTypeOfSort sig κ_B.quality k)
    {o₁ o₂ f₁ f₂ : Observations} (hS : S o₁ o₂)
    (hf₁ : ObsEquiv sig ι s (.cons (d := d) p q ς Θ κs B κ_B ψ ds) f₁ o₁)
    (hf₂ : ObsEquiv sig ι s (.cons (d := d) p q ς Θ κs B κ_B ψ ds) f₂ o₂) :
    (∀ ts us : Args 0 [] ps,
      EqSubst sig ι (Context.empty.append (Θ.subst θ)) ts.toSubst us.toSubst →
      ∀ F, NestRel sig ι n (fun m _ => levelRel sig ι m) s (.inst νs)
        (B.subst (Subst.append θ ts.toSubst)) F →
      F ((f₁ d ps).subst ts.toSubst) ((f₂ d ps).subst us.toSubst)) ∧
    ∀ f, ∃ S', DesRel sig ι n (fun m _ => levelRel sig ι m) s (fun i => rs (i + 1)) ds
      (Subst.snoc (e := .secondOrder ps ψ) θ f) S' ∧ S' o₁ o₂ := by
  cases h with
  | cons _ _ _ _ _ _ _ _ _ hrs | recursive hrs => rw [hr] at hrs; cases hrs
  | @nested _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SΘ νs' hrs hΘ F hF _ G hG =>
    have hF0 : ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms →
        NestRel sig ι n (fun m _ => levelRel sig ι m) s (.inst νs)
          (B.subst (Subst.append θ ts.toSubst)) (F ts.terms) := fun ts h => hr ▸ hF ts h
    obtain ⟨hA, hGo⟩ := hS
    have ih := levelRel_isPer_lt (ι := ι) hd n
    have hSp := TelRel.isPer hd ih (fun _ => .plain) hΘ
    refine ⟨fun ts us hτ F' hF' => ?_, fun f => ⟨G, hG f, hGo⟩⟩
    have hts := (TelRel.eqSubst_iff_plain hd hΘ ts us).2 hτ
    have htt := hSp.left hts
    have hBt := hB ts ((TelRel.eqSubst_iff_plain hd hΘ ts ts).1 htt)
    refine (NestRel.unique hd ih (hF0 ts htt) _ _ hF' _ _).1
      ((NestRel.congr_computes_inst hd (hF0 ts htt) hBt ?_).1 (hA ts us hts))
    rcases hf₁.head_or with h₁ | h₁ | h₁
    · exact .inl h₁
    · exact .inr (.inl h₁)
    rcases hf₂.head_or with h₂ | h₂ | h₂
    · exact .inl h₂
    · exact .inr (.inl h₂)
    exact .inr (.inr ⟨fun w => (h₁ _ w).symm, fun w => (h₂ _ w).symm⟩)

theorem DesRel.head (hd : sig.Distinct) {n : Nat} {s : Quality} {rs : Nat → Nest NestLeaf}
    {Γ : Scope} {d : Name} {ns : List Name} {ps : List Parameter} {p q ς : Grade}
    {Θ : Telescope 0 Γ ps} {κs : List (Universe 0)}
    {B : Term 0 (Γ.extend ps.length)} {κ_B : Universe 0}
    {ψ : ResultOwnership Grade ps.length} {ds : Destructors 0 (.secondOrder ps ψ :: Γ) ns}
    {θ : Subst 0 [] Γ} {S : ObsRel}
    (h : DesRel sig ι n (fun m _ => levelRel sig ι m) s rs (.cons (d := d) p q ς Θ κs B κ_B ψ ds)
      @θ S)
    (hr : rs 0 = .plain) {o₁ o₂ f₁ f₂ : Observations} (hS : S o₁ o₂)
    (hf₁ : ObsEquiv sig ι s (.cons (d := d) p q ς Θ κs B κ_B ψ ds) f₁ o₁)
    (hf₂ : ObsEquiv sig ι s (.cons (d := d) p q ς Θ κs B κ_B ψ ds) f₂ o₂) :
    (∀ ts us : Args 0 [] ps,
      EqSubst sig ι (Context.empty.append (Θ.subst θ)) ts.toSubst us.toSubst →
      ValidEqTerm₀ sig ι ((f₁ d ps).subst ts.toSubst) ((f₂ d ps).subst us.toSubst)
        (B.subst (Subst.append θ ts.toSubst))) ∧
    ∃ S', DesRel sig ι n (fun m _ => levelRel sig ι m) s (fun i => rs (i + 1)) ds
      (Subst.snoc (e := .secondOrder ps ψ) θ (f₁ d ps)) S' ∧ S' o₁ o₂ := by
  cases h with
  | recursive hrs | nested hrs => rw [hr] at hrs; cases hrs
  | @cons _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SΘ hΘ F hB hF hκ hBresp G hG hresp =>
    obtain ⟨hA, hGo⟩ := hS
    have ih := levelRel_isPer_lt (ι := ι) hd n
    have hSp := TelRel.isPer hd ih (fun _ => .plain) hΘ
    have hFv : ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms →
        ∃ v, FieldRel sig ι n (fun m _ => levelRel sig ι m) κ_B.quality v (F ts.terms) :=
      fun ts hts =>
        have ⟨v, hv⟩ := hB ts hts
        ⟨v, hF ts hts v hv⟩
    have hEp := AbstractionRel.isPer hSp (fun ts hts =>
      have ⟨_, hv⟩ := hFv ts hts
      FieldRel.isPer hd ih hv) hBresp
    have hc : ∀ {f o : Observations},
        ObsEquiv sig ι s (.cons (d := d) p q ς Θ κs B κ_B ψ ds) f o → κ_B.quality = .prop ∨
          ∀ τ w, Computesι sig ι ((f d ps).subst τ) w ↔ Computesι sig ι ((o d ps).subst τ) w :=
      fun hf => hf.head hκ (by cases κ_B.quality <;> simp)
    have hA' : AbstractionRel SΘ F (f₁ d ps) (f₂ d ps) :=
      (AbstractionRel.congr_computes hSp hFv (by
        rcases hc hf₁ with h₁ | h₁
        · exact .inl h₁
        rcases hc hf₂ with h₂ | h₂
        · exact .inl h₂
        exact .inr ⟨h₁, h₂⟩)).2 hA
    have ho₁ : AbstractionRel SΘ F (o₁ d ps) (o₁ d ps) := hEp.left hA
    have hfo : AbstractionRel SΘ F (f₁ d ps) (o₁ d ps) :=
      (AbstractionRel.congr_computes hSp hFv (by
        rcases hc hf₁ with h₁ | h₁
        · exact .inl h₁
        exact .inr ⟨h₁, fun _ _ => .rfl⟩)).2 ho₁
    refine ⟨fun ts us hτ => ?_, G (f₁ d ps), hG _ (hEp.left hfo),
      (hresp _ _ hfo o₁ o₂).2 hGo⟩
    have hts := (TelRel.eqSubst_iff_plain hd hΘ ts us).2 hτ
    have htt := hSp.left hts
    obtain ⟨v, hv⟩ := hB ts htt
    exact (hF ts htt v hv).validEqTerm hd hv (hA' ts us hts)

/-- The relation `Y` of a recursive destructor relates its observations at equal arguments, when it
relates with two terms those that compute alike, and any observation leaves the destructors after
it related. -/
theorem DesRel.headLeaf (hd : sig.Distinct) {n : Nat} {s : Quality} {rs : Nat → Nest NestLeaf}
    {Γ : Scope} {d : Name} {ns : List Name} {ps : List Parameter} {p q ς : Grade}
    {Θ : Telescope 0 Γ ps} {κs : List (Universe 0)}
    {B : Term 0 (Γ.extend ps.length)} {κ_B : Universe 0}
    {ψ : ResultOwnership Grade ps.length} {ds : Destructors 0 (.secondOrder ps ψ :: Γ) ns}
    {θ : Subst 0 [] Γ} {S : ObsRel}
    (h : DesRel sig ι n (fun m _ => levelRel sig ι m) s rs (.cons (d := d) p q ς Θ κs B κ_B ψ ds)
      @θ S)
    {Y : NestLeaf} (hr : rs 0 = .direct Y)
    (hY : ∀ ts : Args 0 [] ps,
      EqSubst sig ι (Context.empty.append (Θ.subst θ)) ts.toSubst ts.toSubst →
      ∀ u₁ u₂ u₁' u₂', (s = .prop ∨ (∀ w, Computesι sig ι u₁ w ↔ Computesι sig ι u₁' w) ∧
          ∀ w, Computesι sig ι u₂ w ↔ Computesι sig ι u₂' w) →
        (Y (B.subst (Subst.append θ ts.toSubst)) u₁ u₂ ↔
          Y (B.subst (Subst.append θ ts.toSubst)) u₁' u₂'))
    {o₁ o₂ f₁ f₂ : Observations} (hS : S o₁ o₂)
    (hf₁ : ObsEquiv sig ι s (.cons (d := d) p q ς Θ κs B κ_B ψ ds) f₁ o₁)
    (hf₂ : ObsEquiv sig ι s (.cons (d := d) p q ς Θ κs B κ_B ψ ds) f₂ o₂) :
    ((s = .prop ∨ κ_B.quality = .type) → ∀ ts us : Args 0 [] ps,
      EqSubst sig ι (Context.empty.append (Θ.subst θ)) ts.toSubst us.toSubst →
      Y (B.subst (Subst.append θ ts.toSubst)) ((f₁ d ps).subst ts.toSubst)
        ((f₂ d ps).subst us.toSubst)) ∧
    ∀ f, ∃ S', DesRel sig ι n (fun m _ => levelRel sig ι m) s (fun i => rs (i + 1)) ds
      (Subst.snoc (e := .secondOrder ps ψ) θ f) S' ∧ S' o₁ o₂ := by
  cases h with
  | cons _ _ _ _ _ _ _ _ _ hrs | nested hrs => rw [hr] at hrs; cases hrs
  | @recursive _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SΘ Y' hrs hΘ F hF _ G hG =>
    rw [hr] at hrs
    cases hrs
    obtain ⟨hA, hGo⟩ := hS
    have hSp := TelRel.isPer hd (levelRel_isPer_lt hd _) (fun _ => .plain) hΘ
    refine ⟨fun hκ ts us hτ => ?_, fun f => ⟨G, hG f, hGo⟩⟩
    have hc : ∀ {f o : Observations},
        ObsEquiv sig ι s (.cons (d := d) p q ς Θ κs B κ_B ψ ds) f o → s = .prop ∨
          ∀ τ w, Computesι sig ι ((f d ps).subst τ) w ↔ Computesι sig ι ((o d ps).subst τ) w :=
      fun hf => hf.head id hκ
    have hts := (TelRel.eqSubst_iff_plain hd hΘ ts us).2 hτ
    have htt := hSp.left hts
    refine (hY ts ((TelRel.eqSubst_iff_plain hd hΘ ts ts).1 htt) _ _ _ _ ?_).1
      ((hF ts htt _ _).1 (hA ts us hts))
    rcases hc hf₁ with h₁ | h₁
    · exact .inl h₁
    rcases hc hf₂ with h₂ | h₂
    · exact .inl h₂
    exact .inr ⟨fun w => (h₁ _ w).symm, fun w => (h₂ _ w).symm⟩

theorem DesRel.headRec (hd : sig.Distinct) {n : Nat} {s : Quality} {rs : Nat → Nest NestLeaf}
    {Γ : Scope} {d : Name} {ns : List Name} {ps : List Parameter} {p q ς : Grade}
    {Θ : Telescope 0 Γ ps} {κs : List (Universe 0)}
    {B : Term 0 (Γ.extend ps.length)} {κ_B : Universe 0}
    {ψ : ResultOwnership Grade ps.length} {ds : Destructors 0 (.secondOrder ps ψ :: Γ) ns}
    {θ : Subst 0 [] Γ} {S : ObsRel}
    (h : DesRel sig ι n (fun m _ => levelRel sig ι m) s rs (.cons (d := d) p q ς Θ κs B κ_B ψ ds)
      @θ S)
    {Y : NestLeaf} (hr : rs 0 = .direct Y)
    (hR : ∀ ts : Args 0 [] ps,
      EqSubst sig ι (Context.empty.append (Θ.subst θ)) ts.toSubst ts.toSubst →
      ∃ v, FieldRel sig ι n (fun m _ => levelRel sig ι m) s v
        (Y (B.subst (Subst.append θ ts.toSubst))))
    (hκ : s = .prop ∨ κ_B.quality = .type) {o₁ o₂ f₁ f₂ : Observations} (hS : S o₁ o₂)
    (hf₁ : ObsEquiv sig ι s (.cons (d := d) p q ς Θ κs B κ_B ψ ds) f₁ o₁)
    (hf₂ : ObsEquiv sig ι s (.cons (d := d) p q ς Θ κs B κ_B ψ ds) f₂ o₂) :
    (∀ ts us : Args 0 [] ps,
      EqSubst sig ι (Context.empty.append (Θ.subst θ)) ts.toSubst us.toSubst →
      Y (B.subst (Subst.append θ ts.toSubst)) ((f₁ d ps).subst ts.toSubst)
        ((f₂ d ps).subst us.toSubst)) ∧
    ∀ f, ∃ S', DesRel sig ι n (fun m _ => levelRel sig ι m) s (fun i => rs (i + 1)) ds
      (Subst.snoc (e := .secondOrder ps ψ) θ f) S' ∧ S' o₁ o₂ := by
  have hl := DesRel.headLeaf hd h hr (fun ts hts _ _ _ _ hu => by
    obtain ⟨_, hRv⟩ := hR ts hts
    exact hRv.congr_computes hu) hS hf₁ hf₂
  exact ⟨hl.1 hκ, hl.2⟩

theorem Destructors.Pos.sound (hd : sig.Distinct) {κ : Universe 0} {d : Name} {p q ς : Grade}
    {ps : List Parameter} {names : List Name} {E Pos : IndexRel (Term 0 [])}
    {R : Name → NestLeaf} (hE : ∀ D B₁ B₂, E D B₁ B₂ → E D B₁ B₁)
    (hPE : ∀ D B₁ B₂, Pos D B₁ B₂ → E D B₁ B₂)
    (hR : ∀ D ∈ names, ∀ B₁ B₂, E D B₁ B₂ → ∃ v, Computesι sig ι B₁ v ∧
      FieldRel sig ι κ.level.closedValue (fun m _ => levelRel sig ι m) κ.quality v (R D B₁))
    (hRE : ∀ D B₁ B₂, E D B₁ B₂ → ∀ t u, R D B₁ t u ↔ R D B₂ t u)
    (hRI : ∀ D, Term.LevelInvariant (R D))
    (hI : ∀ D ∈ names, ∀ B₁ B₂, E D B₁ B₂ → ValidEqTerm₀ sig ι B₁ B₂ (.sort κ)) :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors 0 Γ ns} → {Ξ : Scope} →
      {Θ : Telescope 0 Ξ ps} → {B : Term 0 (Ξ.extend ps.length)} →
      {ψ : ResultOwnership Grade ps.length} → (hpos : Destructors.Pos d p q ς ds Ξ Θ B ψ) →
      {rs : Nat → Nest Name} → {nested : Nat → Bool} → {θ₁ θ₂ : Subst 0 [] Γ} →
      ValidEqDestructors₀ sig ι κ E Pos rs nested ds θ₁ θ₂ →
      (∀ i, Nest.All (· ∈ names) (rs i)) → {S : ObsRel} →
      DesRel sig ι κ.level.closedValue (fun m _ => levelRel sig ι m) κ.quality
        (fun i => (rs i).map R) ds @θ₁ S →
      {o₁ o₂ f₁ f₂ : Observations} → S o₁ o₂ → ObsEquiv sig ι κ.quality ds f₁ o₁ →
      ObsEquiv sig ι κ.quality ds f₂ o₂ →
      ValidEqTelescopeSorts₀ sig ι κ.level (Θ.subst (hpos.obsSubst f₁ θ₁))
        (Θ.subst (hpos.obsSubst f₂ θ₂)) hpos.argumentSorts ∧
      (∀ ts us : Args 0 [] ps,
        EqSubst sig ι (Context.empty.append (Θ.subst (hpos.obsSubst f₁ θ₁))) ts.toSubst
          us.toSubst →
        ValidEqTerm₀ sig ι (B.subst (Subst.append (hpos.obsSubst f₁ θ₁) ts.toSubst))
          (B.subst (Subst.append (hpos.obsSubst f₂ θ₂) us.toSubst)) (.sort hpos.sort)) ∧
      ∀ ts us : Args 0 [] ps,
        EqSubst sig ι (Context.empty.append (Θ.subst (hpos.obsSubst f₁ θ₁))) ts.toSubst
          us.toSubst →
        ValidEqTerm₀ sig ι ((f₁ d ps).subst ts.toSubst) ((f₂ d ps).subst us.toSubst)
          (B.subst (Subst.append (hpos.obsSubst f₁ θ₁) ts.toSubst))
  | _, _, _, _, _, B, _, .here, rs, _, θ₁, θ₂, hv, hrs, _, hS, _, _, _, _, ho, hf₁, hf₂ => by
    have hI' : ∀ D ∈ names, ∀ B₁ B₂, Pos D B₁ B₂ → ValidEqTerm₀ sig ι B₁ B₂ (.sort κ) :=
      fun D hD B₁ B₂ h => hI D hD B₁ B₂ (hPE D B₁ B₂ h)
    refine ⟨by rw [ValidEqDestructors₀] at hv; exact hv.1, ?_⟩
    replace hv := hv.cons_inv
    obtain ⟨-, hv⟩ := hv
    split at hv
    · rename_i hr
      obtain ⟨⟨-, hB⟩, -⟩ := hv
      exact ⟨fun ts us hτ => hB _ _ hτ,
        (DesRel.head hd hS (by rw [hr]; rfl) ho hf₁ hf₂).1⟩
    · rename_i D hr
      have hD : D ∈ names := by
        have h := hrs 0
        rw [hr] at h
        cases h with | direct h => exact h
      obtain ⟨hκ, hBP, -⟩ := hv
      have hhead := (DesRel.headRec hd hS (Y := R D) (by rw [hr]; rfl)
        (fun ts hτ => have ⟨v, _, hFv⟩ := hR D hD _ _ (hPE _ _ _ (hBP _ _ hτ)); ⟨v, hFv⟩)
        (by rw [hκ]; cases Universe.quality _ <;> simp) ho hf₁ hf₂).1
      refine ⟨fun ts us hτ => hκ ▸ hI' D hD _ _ (hBP _ _ hτ), fun ts us hτ => ?_⟩
      obtain ⟨v, hcv, hFv⟩ := hR D hD _ _ (hPE _ _ _ (hBP _ _ hτ))
      exact hFv.validEqTerm hd hcv (hhead ts us hτ)
    · rename_i νs hr
      obtain ⟨hκ₁, hBn, -⟩ := hv
      have hνs : Nest.All (· ∈ names) (.inst νs) := hr ▸ hrs 0
      have hBeq := fun τ₁ τ₂ hτ =>
        (hBn τ₁ τ₂ hτ).2.2.validEqTerm hd hνs hI'
      have hhead := (DesRel.headNested hd hS (νs := Nest.mapList R νs) (by rw [hr]; rfl)
        (fun ts hτ v hv => (hBeq _ _ hτ).computes_isTypeOfSort v hv) ho hf₁ hf₂).1
      refine ⟨fun ts us hτ => hBeq _ _ hτ, fun ts us hτ => ?_⟩
      obtain ⟨F, hF, -⟩ := (hBn _ _ hτ).1 R R hRI hRI hRE
      have hA := hBeq _ _ hτ
      exact (NestRel.validEqTerm_of_agree hd hνs hE (NestLeaf.agree_of_fieldRel hd hR hRE hI)
        hRI (hBn _ _ hτ).1 ⟨_, hκ₁.1, hκ₁.2 Fin.elim0, hA.trans hA.symm⟩ hF _ _).1
        (hhead ts us hτ F hF)
  | _, _, _, _, _, _, _, .there (d' := d') (ps' := ps') (Θ' := Θ') (B' := B') (ψ' := ψ') h, rs,
      _, θ₁, θ₂, hv, hrs, _, hS, _, _, f₁, f₂, ho, hf₁, hf₂ => by
    have hI' : ∀ D ∈ names, ∀ B₁ B₂, Pos D B₁ B₂ → ValidEqTerm₀ sig ι B₁ B₂ (.sort κ) :=
      fun D hD B₁ B₂ h => hI D hD B₁ B₂ (hPE D B₁ B₂ h)
    replace hv := hv.cons_inv
    obtain ⟨-, hv⟩ := hv
    have hrs' : ∀ i, Nest.All (· ∈ names) (rs (i + 1)) := fun i => hrs (i + 1)
    split at hv
    · rename_i hr
      obtain ⟨-, hds⟩ := hv
      obtain ⟨hhead, S', hS', ho'⟩ := DesRel.head hd hS (by rw [hr]; rfl) ho hf₁ hf₂
      have hcond : ∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append (Θ'.subst θ₁)) τ₁ τ₂ →
          ValidEqTerm₀ sig ι ((f₁ d' ps').subst τ₁) ((f₂ d' ps').subst τ₂)
            (B'.subst (Subst.append θ₁ τ₁)) := fun τ₁ τ₂ hτ => by
        obtain ⟨ts, rfl⟩ := Subst.exists_args ps' @τ₁
        obtain ⟨us, rfl⟩ := Subst.exists_args ps' @τ₂
        exact hhead ts us hτ
      exact h.sound hd hE hPE hR hRE hRI hI (hds _ _ hcond) hrs' hS' ho' hf₁.tail hf₂.tail
    · rename_i D hr
      have hD : D ∈ names := by
        have h := hrs 0
        rw [hr] at h
        cases h with | direct h => exact h
      obtain ⟨hκ, hBP, hds⟩ := hv
      obtain ⟨-, hrest⟩ :=
        DesRel.headRec hd hS (Y := R D) (by rw [hr]; rfl)
          (fun ts hτ => have ⟨v, _, hFv⟩ := hR D hD _ _ (hPE _ _ _ (hBP _ _ hτ)); ⟨v, hFv⟩)
          (by rw [hκ]; cases Universe.quality _ <;> simp) ho hf₁ hf₂
      obtain ⟨S', hS', ho'⟩ := hrest (f₁ d' ps')
      exact h.sound hd hE hPE hR hRE hRI hI (hds (f₁ d' ps') (f₂ d' ps')) hrs' hS' ho' hf₁.tail
        hf₂.tail
    · rename_i νs hr
      obtain ⟨-, hBn, hds⟩ := hv
      obtain ⟨-, hrest⟩ := DesRel.headNested hd hS (νs := Nest.mapList R νs) (by rw [hr]; rfl)
        (fun ts hτ v hv => ⟨_, ((hBn _ _ hτ).2.2.computes_isTypeOfSort hd).1 v hv⟩) ho hf₁ hf₂
      obtain ⟨S', hS', ho'⟩ := hrest (f₁ d' ps')
      exact h.sound hd hE hPE hR hRE hRI hI (hds (f₁ d' ps') (f₂ d' ps')) hrs' hS' ho' hf₁.tail
        hf₂.tail

/-- The equality of the terms of an instance of a codata type of the signature is `(eq_ν)` or
`(true_ν)` at a relation `E` between the instances of its block, whose support holds the instance,
and at destructors that the graph of the sort gives at each instance of this support. -/
theorem HasEq.instCodata_inv (hd : sig.Distinct) {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hI : decl.AsMany qs ls ps)
    {as : InstanceArgs 0 [] decl.scope} {R : TermRel} (hR : HasEq sig ι (.inst D qs ls ps as) R) :
    ∃ E : IndexRel (Term 0 []), decl.IndexData qs ls ps E ∧
      E D (.inst D qs ls ps as) (.inst D qs ls ps as) ∧
      (((decl.sort hI.inst).quality = .type ∧
        ∃ S : BlockFamily → CodataType decl.sorts decl.grades decl.levels decl.scope →
            Term 0 [] → ObsRel,
          (∀ X : BlockFamily, X.Respects E → ∀ T' ∈ decl.codataTypes,
            ∀ (ls' : List (Level 0)) (hI' : decl.AsMany qs ls' ps)
              (as' : InstanceArgs 0 [] decl.scope),
            E T'.name (.inst T'.name qs ls' ps as') (.inst T'.name qs ls' ps as') →
            DesRel sig ι hI.sort.level.closedValue
              (fun m _ => levelRel sig ι m) .type
              (fun i => ((T'.body hI.inst).nestAt decl.names i).map (X.leaf sig ι))
              ((T'.body hI.inst).substLevels hI'.levelSubst) as'.toSubst
              (S X T' (.inst T'.name qs ls' ps as'))) ∧
          CodataType.BlockRestricts decl.codataTypes E S ∧
          CodataType.BlockBisim decl.codataTypes E S ∧
          Family.Mono E (CodataType.blockStep sig decl.codataTypes S) ∧
          R = CodataType.blockRel sig decl.codataTypes E S D (.inst D qs ls ps as)) ∨
      ((decl.sort hI.inst).quality = .prop ∧
        ∃ S : BlockTruths → CodataType decl.sorts decl.grades decl.levels decl.scope →
            Term 0 [] → ObsRel,
          (∀ B : BlockTruths, B.Respects E → ∀ T' ∈ decl.codataTypes,
            ∀ (ls' : List (Level 0)) (hI' : decl.AsMany qs ls' ps)
              (as' : InstanceArgs 0 [] decl.scope),
            E T'.name (.inst T'.name qs ls' ps as') (.inst T'.name qs ls' ps as') →
            DesRel sig ι hI.sort.level.closedValue
              (fun m _ => levelRel sig ι m) .prop
              (fun i => ((T'.body hI.inst).nestAt decl.names i).map B.leaf)
              ((T'.body hI.inst).substLevels hI'.levelSubst) as'.toSubst
              (S B T' (.inst T'.name qs ls' ps as'))) ∧
          CodataType.BlockRestricts decl.codataTypes E S ∧
          CodataType.BlockBisim decl.codataTypes E S ∧
          Family.Mono E (CodataType.blockTruthStep decl.codataTypes S) ∧
          ∀ t u, R t u ↔ CodataType.blockTruth decl.codataTypes E S D (.inst D qs ls ps as))) := by
  cases hR with
  | univ n hU =>
    cases levelRel_univ_iff.1 hU with
    | data h' _ hv => exact (hd.inst_data_codata h' h hv.symm).elim
    | codata h' _ hv _ hs hn E hE hv₀ S hS hr hb hm =>
      obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.codataInst_unique h h' hv
      subst hn
      exact ⟨E, hE, hv₀, .inl ⟨hs, S, fun X hX T' hT' => hs ▸ hS X hX T' hT', hr, hb, hm, rfl⟩⟩
  | prop n b hP hRb =>
    cases levelRel_prop_iff.1 hP with
    | data h' _ hv => exact (hd.inst_data_codata h' h hv.symm).elim
    | codata h' _ hv _ hs hn E hE hv₀ S hS hr hb hm =>
      obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.codataInst_unique h h' hv
      subst hn
      exact ⟨E, hE, hv₀, .inr ⟨hs, S, fun B hB T' hT' => hs ▸ hS B hB T' hT', hr, hb, hm, hRb⟩⟩

theorem Term.observation_subst_args {Δ : Scope} (D : Name) (qs : List Quality)
    (ls : List (Level 0)) (ps : List Grade) (as : InstanceArgs 0 [] Δ) (t : Term 0 []) (d : Name)
    {ps' : List Parameter} (ts : Args 0 [] ps') :
    (t.observation D qs ls ps as d ps').subst ts.toSubst = .obs D qs ls ps as t d ts.terms := by
  rw [← Term.instantiate_eq_subst, Term.observation_instantiate]

/-- The observation of a canonical term computes as its own observations at any instance that the
observation carries, which it does not read. -/
theorem Term.CanonicalObservations.computes_obs_iff (hd : sig.Distinct) {D' D : Name}
    {v : Term 0 []} {o : Observations} (h : v.CanonicalObservations sig D' o) {Δ : Scope}
    {qs : List Quality} {ls : List (Level 0)}
    {ps : List Grade} {as : InstanceArgs 0 [] Δ} {d : Name} {ps' : List Parameter}
    {ts : Args 0 [] ps'} {w : Term 0 []} :
    Computesι sig ι (.obs D qs ls ps as v d ts.terms) w ↔
      Computesι sig ι ((o d ps').subst ts.toSubst) w := by
  have h' := h
  cases h <;> rw [Term.observation_subst_args] <;>
    exact ⟨Computesι.obs_canonical hd h', Computesι.obs_canonical hd h'⟩

/-- The observations of a term that computes to a canonical term compute as those of this one by
each destructor whose result the block of the type of the observation records in a universe, at the
instance that the observation carries, since the observation then reduces the term. -/
theorem ObsEquiv.of_computes (hd : sig.Distinct) {s : Quality} {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} (hT : sig.HasCodataType D decl T)
    {qs : List Quality} {ps : List Grade} (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (L : Fin decl.levels → Level 0) {Δ : Scope} {D' : Name} {ls : List (Level 0)}
    {as : InstanceArgs 0 [] Δ} {t w : Term 0 []} {o : Observations} (ht : Computesι sig ι t w)
    (hw : w.CanonicalObservations sig D' o) :
    ObsEquiv sig ι s ((T.body hqp.inst).substLevels L) (t.observation D qs ls ps as) o := by
  refine .inr fun {d} _ _ _ {xs} _ _ _ _ hpos hq τ v => ?_
  have hB := (hpos.resultSort (hd.destructors_nodup hT)).symm.trans
    (Destructors.resultSort_substLevels L (T.body hqp.inst) d)
  obtain ⟨κ_B, hB, hκ⟩ := Option.map_eq_some_iff.1 hB.symm
  obtain ⟨ts, rfl⟩ := Subst.exists_args xs @τ
  rw [Term.observation_subst_args,
    Computesι.redStar_iff hd
      (RedStar.obs hT.interpret hqp hB ((congrArg Universe.quality hκ).trans hq) ht.1)]
  exact hw.computes_obs_iff hd

/-- The observations of two equal terms of an instance of a codata type of a meaningful
declaration are related by the equality of the destructors of the type at the values of its levels,
which gives each recursive destructor the relation of the block at each instance that the relation
of the instances relates; when the sort of the block is a universe, they are those of the canonical
terms that the terms compute to. -/
theorem ValidEqTerm₀.relatedObs (hd : sig.Distinct) {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) (hv : ValidTypeDeclaration sig ι decl) {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} (hI : decl.AsMany qs ls ps)
    (hadm : decl.constraint hI.inst)
    {a₁ a₂ : InstanceArgs 0 [] decl.scope}
    (has : EqSubst sig ι hI.params
      a₁.toSubst a₂.toSubst)
    {t₁ t₂ : Term 0 []} (ht : ValidEqTerm₀ sig ι t₁ t₂ (.inst D qs ls ps a₁)) :
    ∃ (R : Name → NestLeaf) (S : ObsRel) (o₁ o₂ : Observations),
      DesRel sig ι
        ((decl.sort hI.inst).atLevels fun i => (hI.levelSubst i).closedValue).level.closedValue
        (fun m _ => levelRel sig ι m)
        ((decl.sort hI.inst).atLevels fun i => (hI.levelSubst i).closedValue).quality
        (fun i => ((T.body hI.inst).nestAt decl.names i).map R)
        ((T.body hI.inst).atLevels fun i => (hI.levelSubst i).closedValue) a₁.toSubst S ∧
      S o₁ o₂ ∧
      ObsEquiv sig ι (decl.sort hI.inst).quality
        ((T.body hI.inst).atLevels fun i => (hI.levelSubst i).closedValue)
        (t₁.observation D qs ls ps a₁) o₁ ∧
      ObsEquiv sig ι (decl.sort hI.inst).quality
        ((T.body hI.inst).atLevels fun i => (hI.levelSubst i).closedValue)
        (t₂.observation D qs ls ps a₂) o₂ ∧
      (∀ D' ∈ decl.names, ∀ B₁ B₂,
        ((decl.params hI.inst).atLevels fun i => (hI.levelSubst i).closedValue).instanceRel
          sig ι (fun D => (decl.blockInstance hI.inst D (.identity decl.scope)).atLevels
            fun i => (hI.levelSubst i).closedValue) D' B₁ B₂ →
          ∃ v, Computesι sig ι B₁ v ∧ FieldRel sig ι
            ((decl.sort hI.inst).atLevels fun i => (hI.levelSubst i).closedValue).level.closedValue
            (fun m _ => levelRel sig ι m)
            ((decl.sort hI.inst).atLevels fun i => (hI.levelSubst i).closedValue).quality v
            (R D' B₁)) ∧
      (∀ D' B₁ B₂,
        ((decl.params hI.inst).atLevels fun i => (hI.levelSubst i).closedValue).instanceRel
          sig ι (fun D => (decl.blockInstance hI.inst D (.identity decl.scope)).atLevels
            fun i => (hI.levelSubst i).closedValue) D' B₁ B₂ → ∀ t u, R D' B₁ t u ↔ R D' B₂ t u) ∧
      (∀ D', Term.LevelInvariant (R D')) ∧
      ((decl.sort hI.inst).quality = .type → ∃ w₁ w₂, Computesι sig ι t₁ w₁ ∧
        w₁.CanonicalObservations sig D o₁ ∧ Computesι sig ι t₂ w₂ ∧
          w₂.CanonicalObservations sig D o₂) := by
  let L := hI.levelSubst
  let ρ : Fin decl.levels → Nat := fun i => (L i).closedValue
  let Lρ : Fin decl.levels → Level 0 := fun i => .ofNat (ρ i)
  let I : Instance decl.sorts decl.grades := hI.inst
  let blockInst : InstanceArgs 0 [] decl.scope → Name → Term 0 [] := fun a D' =>
    ((decl.blockInstance I D' (.identity decl.scope)).atLevels ρ).subst a.toSubst
  have hinst : Computesι sig ι (.inst D qs ls ps a₁) (.inst D qs ls ps a₁) :=
    (Whnf.inst ..).computes
  have hn := TypeDeclaration.codataTypes_nodup (hd.nodup h.1)
  have hE := decl.instanceRel_indexData (sig := sig) (ι := ι) hI (hv.params I hadm _)
  have hA : ∀ D', decl.instanceRel sig ι I ρ D' (.inst D' qs ls ps a₁) (.inst D' qs ls ps a₁) :=
    fun D' => (hE.isPer D').left (decl.instanceRel_inst hI D' has)
  have hlev : ∀ {s : Quality} {rs : Nat → Nest NestLeaf} {S : ObsRel},
      (∀ i, Nest.Rel (fun x y => ∀ B B', Term.LevelEquiv B B' → x B = y B') (rs i) (rs i)) →
      DesRel sig ι (decl.sortAt I L).level.closedValue (fun m _ => levelRel sig ι m) s rs
        ((T.body I).substLevels L) a₁.toSubst S →
      DesRel sig ι ((decl.sort I).atLevels ρ).level.closedValue (fun m _ => levelRel sig ι m) s
        rs ((T.body I).atLevels ρ) a₁.toSubst S := fun hrs hS =>
          decl.sort_atLevels_closedValue hI ▸ DesRel.atLevels_of_substLevels hd hrs hS
  obtain ⟨hdecl, hT, rfl⟩ := h
  cases hs : (decl.sort I).quality
  · obtain ⟨hS, -, -⟩ := hv.desRelAt_premises hd hI hadm
      (leaf := fun X : BlockFamily => X.leaf sig ι)
      (fun P => TermRel.computed sig ι fun v w => P (v, w))
      (fun X D _ _ h => BlockFamily.leaf_levelEquiv X D h)
      (fun X hX D B hB => funext fun t => funext fun u =>
        propext (BlockFamily.leaf_iff hE.keepsSupport hX hB t u))
    have hU := hv.codataUnivRel_at hd hdecl hI hadm hs hT (Level.ListEquiv.refl _)
      (hA T.name)
    have hnp := Computesι.not_computesToProp hd hinst (levelRel_univ_iff.2 hU)
    obtain ⟨v', w₁, w₂, R', hv', hw₁, hw₂, hR', hrel⟩ := ht.2.1 hnp
    cases Computesι.det hd hinst hv'
    have hrel' := (HasEq.unique hd hR' (.univ _ (levelRel_univ_iff.2 hU)) w₁ w₂).1 hrel
    obtain ⟨o₁, o₂, hc₁, hc₂, ho⟩ :=
      CodataType.blockRel_unfold (hv.codataBlockMono hd hI hadm) hn hT (hA T.name) hrel'
    refine ⟨_, _, o₁, o₂, hlev (fun _ => Nest.map_rel₃
        (fun D' _ _ hB => BlockFamily.leaf_levelEquiv _ D' hB) _)
        (hS _ Family.gfp_respects T hT ls hI a₁ (hA T.name)), ho,
      ObsEquiv.of_computes hd ⟨hdecl, hT, rfl⟩ hI.toAsMany Lρ hw₁ hc₁,
      ObsEquiv.of_computes hd ⟨hdecl, hT, rfl⟩ hI.toAsMany Lρ hw₂ hc₂,
      hv.gfpLeaf_fieldRel hd hdecl hT hI hadm hs,
      fun D' B₁ B₂ hB t u => BlockFamily.leaf_respects hE.keepsSupport hE.isPer
        Family.gfp_respects hB t u, fun D' _ _ hB => BlockFamily.leaf_levelEquiv _ D' hB,
      fun _ => ⟨w₁, w₂, hw₁, hc₁, hw₂, hc₂⟩⟩
  · obtain ⟨hS, -, -⟩ := hv.desRelAt_premises hd hI hadm
      (leaf := fun B : BlockTruths => B.leaf) (fun P _ _ => P ())
      (fun B D _ _ h => BlockTruths.leaf_levelEquiv B D h)
      (fun B hB D C hC => funext fun t => funext fun u =>
        propext (BlockTruths.leaf_iff hE.keepsSupport hB hC t u))
    have hP := hv.codataPropRel_at hd hdecl hI hadm hs hT (Level.ListEquiv.refl _)
      (hA T.name)
    have hprop : ComputesToProp sig ι (.inst T.name qs ls ps a₁) :=
      ⟨_, hinst, _, _, levelRel_prop_iff.2 hP⟩
    obtain ⟨v', R', hv', hR', hrel⟩ := ht.2.2 hprop
    cases Computesι.det hd hinst hv'
    have htrue := (HasEq.unique hd hR' (.prop _ _ (levelRel_prop_iff.2 hP) fun _ _ => .rfl)
      _ _).1 hrel
    obtain ⟨o, ho⟩ := CodataType.blockTruth_unfold (hv.codataBlockTruthMono hd hI hadm) hn
      hT (hA T.name) htrue
    refine ⟨_, _, o, o, hlev (fun _ => Nest.map_rel₃
        (fun D' _ _ hB => BlockTruths.leaf_levelEquiv _ D' hB) _)
        (hS _ Family.gfp_respects T hT ls hI a₁ (hA T.name)), ho, .inl rfl, .inl rfl,
      hv.gfpTruthLeaf_fieldRel hd hdecl hT hI hadm hs,
      fun D' B₁ B₂ hB t u => BlockTruths.leaf_respects
        hE.keepsSupport hE.isPer Family.gfp_respects hB t u,
      fun D' _ _ hB => BlockTruths.leaf_levelEquiv _ D' hB, nofun⟩

/-- The arguments of a destructor at two equal terms of an instance of a codata type are equal
telescopes at the sorts that it records for them, and at equal arguments the observations are equal
terms of the result of the destructor, whose types are equal at the sort that it records for it. -/
theorem ValidEqTerm₀.destructor (hd : sig.Distinct) {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) (hv : ValidTypeDeclaration sig ι decl) {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} (hI : decl.AsMany qs ls ps)
    (hadm : decl.constraint hI.inst) {d : Name} {p q ς : Grade}
    {ps' : List Parameter} {Ξ : Scope} {Θ : Telescope decl.levels Ξ ps'}
    {B : Term decl.levels (Ξ.extend ps'.length)} {ψ : ResultOwnership Grade ps'.length}
    (hpos : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ)
    {a₁ a₂ : InstanceArgs 0 [] decl.scope}
    (has : EqSubst sig ι hI.params
      a₁.toSubst a₂.toSubst)
    {t₁ t₂ : Term 0 []} (ht : ValidEqTerm₀ sig ι t₁ t₂ (.inst D qs ls ps a₁)) :
    ValidEqTelescopeSorts₀ sig ι hI.sort.level (hpos.argumentsAt D hI a₁ t₁)
        (hpos.argumentsAt D hI a₂ t₂) (hpos.argumentSortsAt hI) ∧
      ∀ {bs₁ bs₂ : Args 0 [] ps'},
        EqSubst sig ι (Context.empty.append (hpos.argumentsAt D hI a₁ t₁)) bs₁.toSubst
          bs₂.toSubst →
        ValidEqTerm₀ sig ι (.obs D qs ls ps a₁ t₁ d bs₁.terms) (.obs D qs ls ps a₂ t₂ d bs₂.terms)
            ((hpos.resultAt D hI a₁ t₁).instantiate bs₁) ∧
          ValidEqTerm₀ sig ι ((hpos.resultAt D hI a₁ t₁).instantiate bs₁)
            ((hpos.resultAt D hI a₂ t₂).instantiate bs₂) (.sort (hpos.sortAt hI)) := by
  let L := hI.levelSubst
  let ρ : Fin decl.levels → Nat := fun i => (L i).closedValue
  let Lρ : Fin decl.levels → Level 0 := fun i => .ofNat (ρ i)
  let I : Instance decl.sorts decl.grades := hI.inst
  let blockInst : InstanceArgs 0 [] decl.scope → Name → Term 0 [] := fun a D' =>
    ((decl.blockInstance I D' (.identity decl.scope)).atLevels ρ).subst a.toSubst
  have hE := decl.instanceRel_indexData (sig := sig) (ι := ι) hI (hv.params I hadm _)
  have hinst : Computesι sig ι (.inst D qs ls ps a₁) (.inst D qs ls ps a₁) :=
    (Whnf.inst ..).computes
  obtain ⟨R, S, o₁, o₂, hSρ, ho, hf₁, hf₂, hRr, hRE, hRI, -⟩ :=
    ValidEqTerm₀.relatedObs hd h hv hI hadm has ht
  obtain ⟨hΘeq, hBeq, hres⟩ := (hpos.substLevels Lρ).sound hd
    (fun D _ _ hB => (hE.isPer D).left hB) (fun _ _ _ hB => hB.1) hRr hRE hRI
    (hv.instanceRel_sort hd h.1 hI hadm)
    (hv.destructorsAtClosedLevels hI hadm has T h.2.1)
    (Destructors.nestAt_all decl.names _) hSρ ho hf₁ hf₂
  have scope_levelEquiv : ∀ {f : Observations} {a : InstanceArgs 0 [] decl.scope},
      Subst.LevelEquiv ((hpos.substLevels Lρ).obsSubst f a.toSubst) (hpos.obsSubst f a.toSubst) :=
    fun {f a} {_} x => by
      show Term.LevelEquiv ((hpos.substLevels Lρ).obsSubst f a.toSubst x)
        (hpos.obsSubst f a.toSubst x)
      rw [Destructors.Pos.obsSubst_posSubstLevels]
      exact Term.LevelEquiv.refl _
  have hBE : ∀ {f : Observations} {a : InstanceArgs 0 [] decl.scope}
      {τ : Subst 0 [] (Scope.extend [] ps'.length)},
      Term.LevelEquiv ((B.substLevels Lρ).subst
          (Subst.append ((hpos.substLevels Lρ).obsSubst f a.toSubst) τ))
        ((B.substLevels L).subst (Subst.append (hpos.obsSubst f a.toSubst) τ)) :=
    (B.closedValues_levelEquiv L
      (Subst.LevelEquiv.append scope_levelEquiv.symm (Subst.LevelEquiv.refl _))).symm
  refine ⟨?_, fun {bs₁ bs₂} hbs => ?_⟩
  · rw [Destructors.Pos.argumentSorts_substLevels] at hΘeq
    exact hΘeq.levelEquiv (Level.equal_closed_iff.2 (decl.sort_atLevels_closedValue hI))
      (Θ.closedValues_levelEquiv L scope_levelEquiv.symm).symm
      (Θ.closedValues_levelEquiv L scope_levelEquiv.symm).symm
      (Universe.ListEquiv.map_subst (fun _ => Level.ofNat_closedValue _) _)
  have hbsρ := (EqSubst.substLevels_iff_atLevels L Θ scope_levelEquiv.symm).1 hbs
  rw [Destructors.Pos.resultAt, Destructors.Pos.resultAt, Term.instantiate_eq_subst,
    Term.instantiate_eq_subst, Term.subst_append, Term.subst_append]
  constructor
  · have hr := hres bs₁ bs₂ hbsρ
    rw [Term.observation_subst_args, Term.observation_subst_args] at hr
    exact hr.levelEquiv (Term.LevelEquiv.refl _) (Term.LevelEquiv.refl _) hBE
  · have hB := hBeq bs₁ bs₂ hbsρ
    rw [Destructors.Pos.sort_substLevels] at hB
    exact hB.levelEquiv hBE hBE (.sort _ (Level.subst_equiv (fun _ => Level.ofNat_closedValue _) _))

/-- The closed case of `(d_≡)`, with the result type of the destructor, which computes to a
proposition when the destructor records a sort of propositions. -/
theorem ValidEqTerm₀.obs (hd : sig.Distinct) {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) (hv : ValidTypeDeclaration sig ι decl) {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} (hI : decl.AsMany qs ls ps)
    (hadm : decl.constraint hI.inst) {d : Name} {p q ς : Grade}
    {ps' : List Parameter} {Ξ : Scope} {Θ : Telescope decl.levels Ξ ps'}
    {B : Term decl.levels (Ξ.extend ps'.length)} {ψ : ResultOwnership Grade ps'.length}
    (hpos : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ)
    {a₁ a₂ : InstanceArgs 0 [] decl.scope}
    (has : EqSubst sig ι hI.params
      a₁.toSubst a₂.toSubst)
    {t₁ t₂ : Term 0 []} (ht : ValidEqTerm₀ sig ι t₁ t₂ (.inst D qs ls ps a₁))
    {bs₁ bs₂ : Args 0 [] ps'}
    (hbs : EqSubst sig ι (Context.empty.append ((Θ.substLevels hI.levelSubst).subst
      (hpos.obsSubstOf D qs ls ps a₁ t₁))) bs₁.toSubst bs₂.toSubst) :
    ValidEqTerm₀ sig ι (.obs D qs ls ps a₁ t₁ d bs₁.terms) (.obs D qs ls ps a₂ t₂ d bs₂.terms)
        (((B.substLevels hI.levelSubst).subst
          (Subst.liftN _ (hpos.obsSubstOf D qs ls ps a₁ t₁))).instantiate
            bs₁) ∧
      ValidEqType₀ sig ι
        (((B.substLevels hI.levelSubst).subst
          (Subst.liftN _ (hpos.obsSubstOf D qs ls ps a₁ t₁))).instantiate
            bs₁)
        (((B.substLevels hI.levelSubst).subst
          (Subst.liftN _ (hpos.obsSubstOf D qs ls ps a₂ t₂))).instantiate
            bs₂) ∧
      (hpos.sort.quality = .prop → ComputesToProp sig ι
        (((B.substLevels hI.levelSubst).subst
          (Subst.liftN _ (hpos.obsSubstOf D qs ls ps a₁ t₁))).instantiate
            bs₁)) := by
  obtain ⟨hr, hB⟩ := (ValidEqTerm₀.destructor hd h hv hI hadm hpos has ht).2 hbs
  refine ⟨hr, ?_, hB.computesToProp⟩
  generalize hpos.sortAt hI = κ at hB
  obtain ⟨s, l⟩ := κ
  cases s
  · exact hB.univType
  · exact hB.propType

/-- `(d_≡)` keeps the meaning, and `(d)` with it.

ADE: [`∘-congᵛ`][ADE], in `Definition/LogicalRelation/Substitution/Introductions/Pi.agda`.

ADE: [`fst-congᵛ`][ADE], in
`Definition/LogicalRelation/Substitution/Introductions/Sigma/Strong.agda`.

ADE: [`snd-congᵛ`][ADE], in
`Definition/LogicalRelation/Substitution/Introductions/Sigma/Strong.agda`. -/
theorem ValidEqTermΓ.obs {sigT : Signature} {Γ : Scope} {ctx : Context 0 Γ}
    (hent : sig.ValidEntries ι sigT) {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sigT.HasCodataType D decl T) {qs : List Quality} {ls₁ ls₂ : List (Level 0)}
    {ps : List Grade} (hI₁ : decl.AsMany qs ls₁ ps)
    (hI₂ : decl.AsMany qs ls₂ ps)
    (hadm : decl.constraint hI₁.inst) {d : Name} {p q ς : Grade}
    {ps' : List Parameter} {Ξ : Scope} {Θ : Telescope decl.levels Ξ ps'}
    {B : Term decl.levels (Ξ.extend ps'.length)} {ψ : ResultOwnership Grade ps'.length}
    (hpos : (T.body hI₁.inst).Pos d p q ς Ξ Θ B ψ)
    {as₁ as₂ : InstanceArgs 0 Γ decl.scope}
    (has : ValidEqInstanceArgsΓ sig ι ctx as₁ as₂
      hI₁.params)
    (hls : ∀ i, hI₁.levelSubst i ≈ hI₂.levelSubst i) {t₁ t₂ : Term 0 Γ}
    (ht : ValidEqTermΓ sig ι ctx t₁ t₂ (.inst D qs ls₁ ps as₁)) {bs₁ bs₂ : Args 0 Γ ps'}
    (hbs : ValidEqArgsΓ sig ι ctx bs₁ bs₂ ((Θ.substLevels hI₁.levelSubst).subst
      (hpos.obsSubstOf D qs ls₁ ps as₁ t₁))) :
    ValidEqTermΓ sig ι ctx (.obs D qs ls₁ ps as₁ t₁ d bs₁.terms)
      (.obs D qs ls₂ ps as₂ t₂ d bs₂.terms)
      (((B.substLevels hI₁.levelSubst).subst
        (Subst.liftN _ (hpos.obsSubstOf D qs ls₁ ps as₁ t₁))).instantiate
          bs₁) := by
  obtain ⟨h', hv⟩ := hent.hasCodataType h
  have hctx := has.1
  have hd := hctx.distinct
  have scope_subst : ∀ (σ : Subst 0 [] Γ) (t : Term 0 Γ) (as : InstanceArgs 0 Γ decl.scope) {a}
      (x : Var Ξ a), (hpos.obsSubstOf D qs ls₁ ps as t x).subst
        (Subst.liftN a.params.length σ) =
        hpos.obsSubstOf D qs ls₁ ps (as.subst σ) (t.subst σ) x :=
    fun σ t as => hpos.obsSubst_subst σ
      (fun d ps' => Term.observation_subst σ D qs ls₁ ps as t d ps')
      (InstanceArgs.toSubst_subst σ as)
  have hΘ : ∀ (σ : Subst 0 [] Γ) (t : Term 0 Γ) (as : InstanceArgs 0 Γ decl.scope),
      ((Θ.substLevels hI₁.levelSubst).subst
        (hpos.obsSubstOf D qs ls₁ ps as t)).subst σ =
      (Θ.substLevels hI₁.levelSubst).subst
        (hpos.obsSubstOf D qs ls₁ ps (as.subst σ) (t.subst σ)) :=
    fun σ t as => Telescope.subst_subst_of (scope_subst σ t as) _
  have hA : ∀ (σ : Subst 0 [] Γ) (t : Term 0 Γ) (as : InstanceArgs 0 Γ decl.scope)
      (bs : Args 0 Γ ps'),
      (((B.substLevels hI₁.levelSubst).subst
        (Subst.liftN _ (hpos.obsSubstOf D qs ls₁ ps as t))).instantiate
          bs).subst σ =
      ((B.substLevels hI₁.levelSubst).subst (Subst.liftN _
        (hpos.obsSubstOf D qs ls₁ ps (as.subst σ) (t.subst σ)))).instantiate (bs.subst σ) :=
    fun σ t as bs => by
      rw [Term.instantiate_subst, Term.subst_subst_of (Subst.liftN_subst_of _ (scope_subst σ t as))]
  have hcl := fun σ₁ σ₂ (hσ : EqSubst sig ι ctx σ₁ σ₂) => by
    have hbs' := hbs.2 σ₁ σ₂ hσ
    rw [hΘ] at hbs'
    exact ValidEqTerm₀.obs hd h' hv hI₁ hadm hpos (has.2 σ₁ σ₂ hσ) (ht.2 σ₁ σ₂ hσ) hbs'
  refine ⟨⟨hctx, fun σ₁ σ₂ hσ => ?_⟩, fun σ₁ σ₂ hσ => ?_⟩
  · rw [hA, hA]
    exact (hcl σ₁ σ₂ hσ).2.1.trans (hcl σ₂ σ₂ (hσ.right hctx)).2.1.symm
  · rw [hA]
    simp only [Term.subst, ← Args.terms_subst]
    exact (hcl σ₁ σ₂ hσ).1.levelEquiv (Term.LevelEquiv.refl _)
      (.obs D qs ps d (Level.ListEquiv.of_getFin hI₁.levels hI₂.levels hls)
        (InstanceArgs.LevelEquiv.refl _)
        (Term.LevelEquiv.refl _) (Terms.LevelEquiv.refl _))
      (Term.LevelEquiv.refl _)

/-! ## Positions

The positions of a corecursor are the constructors of the type of positions, a new state or a term
already built, which has no recursive field, and a new state is a packing, whose canonical terms are
the nested pairs of the arguments of the state.
Equal positions are the same constructor at equal terms, and resume, in a block of a universe, by
`(ι_⟶)` on the position and on each pair, to the corecursor from the new state, or to the term
already built. -/

theorem ValidEqTerm₀.positions_inv (hpre : sig.HasPrelude) {κ : Universe 0} {r χ : Grade}
    {ps : List Parameter} {S : Telescope 0 [] ps} {κs : List (Universe 0)} {T g₁ g₂ : Term 0 []}
    (h : ValidEqTerm₀ sig ι g₁ g₂ (Term.positions κ r χ S κs T)) :
    (∃ x₁ x₂, (∃ (qs : List Quality) (ls : List (Level 0)) (ps : List Grade) (Δ : Scope)
          (as : InstanceArgs 0 [] Δ), Computesι sig ι g₁ (.ctor "Step" qs ls ps as "next"
            (.cons x₁ .nil))) ∧
        (∃ (qs : List Quality) (ls : List (Level 0)) (ps : List Grade) (Δ : Scope)
          (as : InstanceArgs 0 [] Δ), Computesι sig ι g₂ (.ctor "Step" qs ls ps as "next"
            (.cons x₂ .nil))) ∧
        ValidEqTerm₀ sig ι x₁ x₂ (S.pack κs (Telescope.packLevel κs .zero))) ∨
    (∃ t₁ t₂, (∃ (qs : List Quality) (ls : List (Level 0)) (ps : List Grade) (Δ : Scope)
          (as : InstanceArgs 0 [] Δ), Computesι sig ι g₁ (.ctor "Step" qs ls ps as "done"
            (.cons t₁ .nil))) ∧
        (∃ (qs : List Quality) (ls : List (Level 0)) (ps : List Grade) (Δ : Scope)
          (as : InstanceArgs 0 [] Δ), Computesι sig ι g₂ (.ctor "Step" qs ls ps as "done"
            (.cons t₂ .nil))) ∧
        ValidEqTerm₀ sig ι t₁ t₂ T) := by
  obtain ⟨T', hT', -, con, hc, ts₁, ts₂, h₁, h₂, hts⟩ := ValidEqTerm₀.ctor_inv hpre.step
    (qs := [κ.quality]) (ps := [r, Prelude.doneGrade κ.quality, χ]) ⟨⟨rfl, rfl⟩, rfl⟩ rfl
    (fun T' hT' c hc i => by
      obtain rfl := List.mem_singleton.1 hT'
      rcases hc with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;> cases i <;> rfl) h
  obtain rfl := List.mem_singleton.1 hT'
  rcases hc with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩
  · left
    match ts₁, ts₂, hts with
    | .cons x₁ .nil, .cons x₂ .nil, hts =>
      exact ⟨x₁, x₂, h₁, h₂, (EqSubst.args_cons_iff.1 hts).1⟩
  · right
    match ts₁, ts₂, hts with
    | .cons t₁ .nil, .cons t₂ .nil, hts =>
      exact ⟨t₁, t₂, h₁, h₂, (EqSubst.args_cons_iff.1 hts).1⟩

/-- `x ⇓ ⟨t̄⟩`: the closed term `x` computes to the nested pairs of the terms `t̄`, at any
instances. -/
def Term.Packs (sig : Signature) (ι : Interpretation) : Term 0 [] → Terms 0 [] → Prop
  | x, .nil => ∃ (qs : List Quality) (ls : List (Level 0)) (ps : List Grade) (Δ : Scope)
      (as : InstanceArgs 0 [] Δ), Computesι sig ι x (.ctor "Unit" qs ls ps as "mk" .nil)
  | x, .cons t ts => ∃ (qs : List Quality) (ls : List (Level 0)) (ps : List Grade) (Δ : Scope)
      (as : InstanceArgs 0 [] Δ) (y : Term 0 []),
      Computesι sig ι x (.ctor "Pair" qs ls ps as "mk" (.cons t (.cons y .nil))) ∧
        Term.Packs sig ι y ts

theorem Term.Packs.det (hd : sig.Distinct) :
    {x : Term 0 []} → {ts us : Terms 0 []} → Term.Packs sig ι x ts → Term.Packs sig ι x us →
      ts = us
  | _, .nil, .nil, _, _ => rfl
  | _, .nil, .cons _ _, h₁, h₂ => by
    simp only [Term.Packs] at h₁ h₂
    obtain ⟨_, _, _, _, _, h₁⟩ := h₁
    obtain ⟨_, _, _, _, _, _, h₂, _⟩ := h₂
    have e := Computesι.det hd h₁ h₂
    injection e
    contradiction
  | _, .cons _ _, .nil, h₁, h₂ => by
    simp only [Term.Packs] at h₁ h₂
    obtain ⟨_, _, _, _, _, _, h₁, _⟩ := h₁
    obtain ⟨_, _, _, _, _, h₂⟩ := h₂
    have e := Computesι.det hd h₁ h₂
    injection e
    contradiction
  | _, .cons _ _, .cons _ _, h₁, h₂ => by
    simp only [Term.Packs] at h₁ h₂
    obtain ⟨_, _, _, _, _, _, h₁, hp₁⟩ := h₁
    obtain ⟨_, _, _, _, _, _, h₂, hp₂⟩ := h₂
    have e := congrArg (fun v : Term 0 [] => match v with
      | .ctor _ _ _ _ _ _ ts => ts
      | _ => Terms.nil) (Computesι.det hd h₁ h₂)
    dsimp only at e
    obtain ⟨ht, hys⟩ := Terms.cons.inj e
    obtain ⟨hy, -⟩ := Terms.cons.inj hys
    subst ht hy
    rw [Term.Packs.det hd hp₁ hp₂]

/-- The pack of one term computes to the nested pairs of the term. -/
theorem Term.Packs.single {p : Parameter} (t : Term 0 []) (S : Telescope 0 [] [p])
    (κs : List (Universe 0)) (l : Level 0) :
    Term.Packs sig ι ((Args.cons t .nil).pack S κs l) (Args.cons (p := p) t .nil).terms := by
  cases S with
  | cons _ _ _ S =>
    cases S
    simp only [Args.pack, Args.terms, Term.Packs]
    exact ⟨_, _, _, _, _, _, (Whnf.ctor ..).computes, _, _, _, _, _, (Whnf.ctor ..).computes⟩

theorem ValidEqTerm₀.pack_inv (hpre : sig.HasPrelude) :
    {ps : List Parameter} → (Θ : Telescope 0 [] ps) → (κs : List (Universe 0)) → (l : Level 0) →
      {x₁ x₂ : Term 0 []} → ValidEqTerm₀ sig ι x₁ x₂ (Θ.pack κs l) →
      ∃ ts₁ ts₂ : Args 0 [] ps, Term.Packs sig ι x₁ ts₁.terms ∧ Term.Packs sig ι x₂ ts₂.terms ∧
        EqSubst sig ι (Context.empty.append Θ) ts₁.toSubst ts₂.toSubst
  | [], .nil, _, l, _, _, h => by
    obtain ⟨T', hT', -, con, hc, ts₁, ts₂, h₁, h₂, -⟩ := ValidEqTerm₀.ctor_inv hpre.unit
      (qs := []) (ls := [l]) (ps := []) ⟨⟨rfl, rfl⟩, rfl⟩ rfl
      (fun T' hT' c hc i => by
        obtain rfl := List.mem_singleton.1 hT'
        rcases hc with _ | ⟨_, ⟨⟩⟩
        rfl) h
    obtain rfl := List.mem_singleton.1 hT'
    rcases hc with _ | ⟨_, ⟨⟩⟩
    match ts₁, ts₂ with
    | .nil, .nil =>
      refine ⟨.nil, .nil, ?_, ?_, (EqSubst.empty_iff _ _).2 trivial⟩
      · simp only [Args.terms, Term.Packs]
        exact h₁
      · simp only [Args.terms, Term.Packs]
        exact h₂
  | _ :: _, .cons q p A Θ, κs, l, _, _, h => by
    obtain ⟨T', hT', -, con, hc, ts₁, ts₂, h₁, h₂, hts⟩ := ValidEqTerm₀.ctor_inv hpre.pair
      (qs := [(κs.headD ⟨.type, l⟩).quality])
      (ls := [(κs.headD ⟨.type, l⟩).level, Telescope.packLevel κs.tail l])
      (ps := [p.usage, p.requirement]) ⟨⟨rfl, rfl⟩, rfl⟩ rfl
      (fun T' hT' c hc i => by
        obtain rfl := List.mem_singleton.1 hT'
        rcases hc with _ | ⟨_, ⟨⟩⟩
        rcases i with _ | _ | _ <;> rfl) h
    obtain rfl := List.mem_singleton.1 hT'
    rcases hc with _ | ⟨_, ⟨⟩⟩
    match ts₁, ts₂, hts with
    | .cons t₁ (.cons y₁ .nil), .cons t₂ (.cons y₂ .nil), hts =>
      obtain ⟨ht, hys⟩ := EqSubst.args_cons_iff.1 hts
      obtain ⟨hy, -⟩ := EqSubst.args_cons_iff.1 hys
      have e : ValidEqTerm₀ sig ι y₁ y₂ ((Θ.subst₀ (Subst₀.single t₁)).pack κs.tail l) := by
        rw [← Telescope.pack_subst₀, ← Prelude.pairSecond (Θ.pack κs.tail l)]
        exact hy
      obtain ⟨ts₁, ts₂, hp₁, hp₂, hτ⟩ := ValidEqTerm₀.pack_inv hpre _ κs.tail l e
      obtain ⟨qs₁, ls₁, ps₁, Δ₁, as₁, hc₁⟩ := h₁
      obtain ⟨qs₂, ls₂, ps₂, Δ₂, as₂, hc₂⟩ := h₂
      refine ⟨.cons t₁ ts₁, .cons t₂ ts₂, ?_, ?_, EqSubst.args_cons_iff.2 ⟨ht, hτ⟩⟩
      · simp only [Args.terms, Term.Packs]
        exact ⟨qs₁, ls₁, ps₁, Δ₁, as₁, y₁, hc₁, hp₁⟩
      · simp only [Args.terms, Term.Packs]
        exact ⟨qs₂, ls₂, ps₂, Δ₂, as₂, y₂, hc₂, hp₂⟩

theorem RedStar.unpack (hpre : sig.HasPrelude) (r : Grade) :
    {ps : List Parameter} → (Θ : Telescope 0 [] ps) → (κs : List (Universe 0)) → (l : Level 0) →
      (κ : Universe 0) → κ.quality = .type → (C : Term 0 []) →
      (b : Term 0 (Scope.extend [] ps.length)) → {x : Term 0 []} → (ts : Args 0 [] ps) →
      Term.Packs sig ι x ts.terms →
      RedStar (sig.interpret ι) (Term.unpack r x Θ κs l κ C b) (b.instantiate ts)
  | [], .nil, _, l, κ, hκ, C, b, x, .nil, hx => by
    simp only [Args.terms, Term.Packs] at hx
    obtain ⟨qs, ls, ps, Δ, as, hx, -⟩ := hx
    exact (RedStar.recursor hx hκ).trans (.step (Red.iota_plain (decl := Prelude.unit) (i := 0)
      (List.mem_map_of_mem (f := Entry.interpret ι) hpre.unit.1) rfl rfl rfl ⟨⟨rfl, rfl⟩, rfl⟩
      (fun _ hν => nomatch hν) .nil rfl rfl rfl hκ)
      (.refl _))
  | _ :: _, .cons q p A Θ, κs, l, κ, hκ, C, b, x, .cons t ts, hx => by
    simp only [Args.terms, Term.Packs] at hx
    obtain ⟨qs, ls, ps, Δ, as, y, ⟨hx, -⟩, hy⟩ := hx
    exact (RedStar.recursor hx hκ).trans (.step (Red.iota_plain (decl := Prelude.pair) (i := 0)
      (v := Term.unpack r y (Θ.subst₀ (Subst₀.single t)) κs.tail l κ C
        (b.subst₀ (Subst₀.liftN _ (Subst₀.single t))))
      (List.mem_map_of_mem (f := Entry.interpret ι) hpre.pair.1) rfl rfl rfl ⟨⟨rfl, rfl⟩, rfl⟩
      (fun ν hν => by change ν ∈ [Nest.plain, Nest.plain] at hν; simpa using hν)
      (.cons t (.cons y .nil)) rfl rfl
      ((Term.instantiateTerms₃_fields _ (.cons t (.cons y .nil))).trans
        (congrArg some (Term.unpack_branch_instantiate (p := p) r t y Θ κs.tail l κ C b))) hκ)
      (RedStar.unpack hpre r (Θ.subst₀ (Subst₀.single t)) κs.tail l κ hκ C _ ts hy))

theorem RedStar.resume_done (hpre : sig.HasPrelude) {r : Grade} {D : Name} {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} {Δ : Scope} {as : InstanceArgs 0 [] Δ}
    {Ss : States 0 []} {gs : DestructorBranches 0 []} {κ : Universe 0} {χ : Grade}
    {ps' : List Parameter} {S : Telescope 0 [] ps'} {κs : List (Universe 0)} {v t : Term 0 []}
    {qs' : List Quality} {ls' : List (Level 0)} {ps'' : List Grade} {Δ' : Scope}
    {as' : InstanceArgs 0 [] Δ'}
    (hv : RedStar (sig.interpret ι) v (.ctor "Step" qs' ls' ps'' as' "done" (.cons t .nil)))
    (hκ : κ.quality = .type) :
    RedStar (sig.interpret ι) (Term.resume r D qs ls ps as Ss gs κ χ S κs v) t :=
  (RedStar.recursor hv hκ).trans (.step (Red.iota_plain (decl := Prelude.step) (i := 1) (v := t)
    (List.mem_map_of_mem (f := Entry.interpret ι) hpre.step.1) rfl rfl rfl ⟨⟨rfl, rfl⟩, rfl⟩
    (fun ν hν => by change ν ∈ [Nest.plain] at hν; simpa using hν) (.cons t .nil) rfl rfl
    (Term.instantiateTerms₃_fields (ps := [⟨Grade.one, Grade.one⟩]) _ (.cons t .nil)) hκ)
    (.refl _))

theorem RedStar.resume_next (hpre : sig.HasPrelude) {r : Grade} {D : Name} {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} {Δ : Scope} {as : InstanceArgs 0 [] Δ}
    {Ss : States 0 []} {gs : DestructorBranches 0 []} {κ : Universe 0} {χ : Grade}
    {ps' : List Parameter} {S : Telescope 0 [] ps'} {κs : List (Universe 0)} {v x : Term 0 []}
    {qs' : List Quality} {ls' : List (Level 0)} {ps'' : List Grade} {Δ' : Scope}
    {as' : InstanceArgs 0 [] Δ'}
    (hv : RedStar (sig.interpret ι) v (.ctor "Step" qs' ls' ps'' as' "next" (.cons x .nil)))
    (ts : Args 0 [] ps') (hx : Term.Packs sig ι x ts.terms) (hκ : κ.quality = .type) :
    RedStar (sig.interpret ι) (Term.resume r D qs ls ps as Ss gs κ χ S κs v)
      (.corec r D qs ls ps as ts.terms Ss gs) := by
  have hc : ∀ {a} (y : Var [] a), Subst₀.toSubst (Subst₀.single x) (Ren.weaken (e := .var) y) =
      (fun y => nomatch y : Subst 0 [] []) y := fun y => nomatch y
  have hid : ∀ {a} (y : Var [] a), (fun y => nomatch y : Subst 0 [] []) y = Var.eta y :=
    fun y => nomatch y
  have hb : ((Term.corecAt r D qs ls ps (as.rename Ren.weaken) (Ss.rename Ren.weaken)
      (gs.rename Ren.weaken) ps').subst₀
        (Subst₀.liftN ps'.length (Subst₀.single x))).instantiate ts =
      .corec r D qs ls ps as ts.terms Ss gs := by
    rw [Term.subst₀_liftN_eq_subst, Term.corecAt_subst, InstanceArgs.subst_rename_of hc,
      States.subst_rename_of hc, DestructorBranches.subst_rename_of hc,
          InstanceArgs.subst_id_of hid,
      States.subst_id_of hid, DestructorBranches.subst_id_of hid, Term.corecAt_instantiate]
  refine (RedStar.recursor hv hκ).trans (.step (Red.iota_plain (decl := Prelude.step) (i := 0)
    (List.mem_map_of_mem (f := Entry.interpret ι) hpre.step.1) rfl rfl rfl ⟨⟨rfl, rfl⟩, rfl⟩
    (fun ν hν => by change ν ∈ [Nest.plain] at hν; simpa using hν) (.cons x .nil) rfl rfl
    (Term.instantiateTerms₃_fields (ps := [⟨Grade.one, Grade.one⟩]) _ (.cons x .nil)) hκ) ?_)
  rw [← hb]
  change RedStar _ (Term.subst₀ (fun {e} => Subst₀.single x) _) _
  erw [Term.unpack_subst₀]
  exact RedStar.unpack hpre r _ κs _ _ hκ _ _ ts hx

/-! ## Corecursors

A corecursor is a canonical term of the instance it carries, and two corecursors of a codata type of
a meaningful declaration are equal when their observations are, destructor by destructor.
The destructors before the one observed are, in its telescope and its result, the observations of
the first corecursor, from the first destructor to the last one, as the equality of the destructors
reads them.
An observation of a corecursor, by a destructor whose result the block records in a universe,
computes, by `(β_⟶)`, as the branch of its destructor at the state and the arguments, which the
premises of `(corec)` make equal terms of the result of the destructor.
By a destructor whose result the block records as a proposition, it takes no step, and its result
type computes to a proposition, whose truth holds of any term.
The telescope and the result of the destructor, over the state, observe the corecursor from the
state, which is the corecursor itself once the state is substituted.
On a proposition, the observations of the corecursor, related to themselves, make it true. -/

theorem DesRel.of_obsRel (hd : sig.Distinct) {n : Nat} {s : Quality} {κ : Universe 0} {k' : Nat}
    (hn : n = κ.level.closedValue) (hs : s = κ.quality) {names : List Name}
    {E Pos : IndexRel (Term 0 [])} {R R₀ : Name → NestLeaf}
    (hE : ∀ D B₁ B₂, E D B₁ B₂ → E D B₁ B₁) (hPE : ∀ D B₁ B₂, Pos D B₁ B₂ → E D B₁ B₂)
    (hR₀ : ∀ D ∈ names, ∀ B₁ B₂, E D B₁ B₂ → ∃ v, Computesι sig ι B₁ v ∧
      FieldRel sig ι κ.level.closedValue (fun m _ => levelRel sig ι m) κ.quality v (R₀ D B₁))
    (hR₀E : ∀ D B₁ B₂, E D B₁ B₂ → ∀ t u, R₀ D B₁ t u ↔ R₀ D B₂ t u)
    (hR₀I : ∀ D, Term.LevelInvariant (R₀ D))
    (hRR₀ : ∀ D A t u, R₀ D A t u → R D A t u)
    (hI : ∀ D ∈ names, ∀ B₁ B₂, E D B₁ B₂ → ValidEqTerm₀ sig ι B₁ B₂ (.sort κ))
    (L : Fin k' → Level 0) :
    {Γ : Scope} → {ns : List Name} → (ds : Destructors k' Γ ns) →
      {rs : Nat → Nest Name} → {nested : Nat → Bool} → {θ θ' : Subst 0 [] Γ} →
      ValidEqDestructors₀ sig ι κ E Pos rs nested (ds.substLevels L) θ θ' →
      (∀ i, Nest.All (· ∈ names) (rs i)) → {S : ObsRel} →
      DesRel sig ι n (fun m _ => levelRel sig ι m) s (fun i => (rs i).map R) (ds.substLevels L)
        @θ S →
      {o₁ o₂ : Observations} →
      (∀ (d : Name) (p q ς : Grade) (ps : List Parameter) (Ξ : Scope) (Θ : Telescope k' Ξ ps)
        (B : Term k' (Ξ.extend ps.length)) (ψ : ResultOwnership Grade ps.length)
        (hpos : ds.Pos d p q ς Ξ Θ B ψ) (ts us : Args 0 [] ps),
        EqSubst sig ι (Context.empty.append ((Θ.substLevels L).subst (hpos.obsSubst o₁ θ)))
          ts.toSubst us.toSubst → rs hpos.index = .plain →
        (hpos.sort.quality = .prop → ComputesToProp sig ι
          ((B.substLevels L).subst (Subst.append (hpos.obsSubst o₁ θ) ts.toSubst))) →
        ValidEqTelescope₀ sig ι ⟨.type, κ.level⟩ ((Θ.substLevels L).subst (hpos.obsSubst o₁ θ))
          ((Θ.substLevels L).subst (hpos.obsSubst o₂ θ')) →
        (∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append ((Θ.substLevels L).subst
            (hpos.obsSubst o₁ θ))) τ₁ τ₂ →
          ValidEqTerm₀ sig ι ((B.substLevels L).subst (Subst.append (hpos.obsSubst o₁ θ) τ₁))
            ((B.substLevels L).subst (Subst.append (hpos.obsSubst o₂ θ') τ₂))
            (.sort (hpos.sort.substLevels L))) →
        ValidEqTerm₀ sig ι ((o₁ d ps).subst ts.toSubst) ((o₂ d ps).subst us.toSubst)
          ((B.substLevels L).subst (Subst.append (hpos.obsSubst o₁ θ) ts.toSubst))) →
      (∀ (d : Name) (p q ς : Grade) (ps : List Parameter) (Ξ : Scope) (Θ : Telescope k' Ξ ps)
        (B : Term k' (Ξ.extend ps.length)) (ψ : ResultOwnership Grade ps.length)
        (hpos : ds.Pos d p q ς Ξ Θ B ψ) (ts us : Args 0 [] ps),
        EqSubst sig ι (Context.empty.append ((Θ.substLevels L).subst (hpos.obsSubst o₁ θ)))
          ts.toSubst us.toSubst → ∀ νs, rs hpos.index = .inst νs →
        ValidEqTelescope₀ sig ι ⟨.type, κ.level⟩ ((Θ.substLevels L).subst (hpos.obsSubst o₁ θ))
          ((Θ.substLevels L).subst (hpos.obsSubst o₂ θ')) →
        (∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append ((Θ.substLevels L).subst
            (hpos.obsSubst o₁ θ))) τ₁ τ₂ →
          ValidEqTerm₀ sig ι ((B.substLevels L).subst (Subst.append (hpos.obsSubst o₁ θ) τ₁))
            ((B.substLevels L).subst (Subst.append (hpos.obsSubst o₂ θ') τ₂))
            (.sort (hpos.sort.substLevels L))) →
        (∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append ((Θ.substLevels L).subst
            (hpos.obsSubst o₁ θ))) τ₁ τ₂ →
          NestPos sig ι Pos .map (hpos.sort.substLevels L) (.inst νs) (.inst νs)
            ((B.substLevels L).subst (Subst.append (hpos.obsSubst o₁ θ) τ₁))
            ((B.substLevels L).subst (Subst.append (hpos.obsSubst o₂ θ') τ₂))) →
        (∀ Pos₁ : IndexRel (Term 0 []), ValidEqDestructors₀ sig ι κ E Pos₁ rs nested
            (ds.substLevels L) θ θ →
          NestPos sig ι Pos₁ .map (hpos.sort.substLevels L) (.inst νs) (.inst νs)
            ((B.substLevels L).subst (Subst.append (hpos.obsSubst o₁ θ) ts.toSubst))
            ((B.substLevels L).subst (Subst.append (hpos.obsSubst o₁ θ) ts.toSubst))) →
        ValidEqTerm₀ sig ι ((o₁ d ps).subst ts.toSubst) ((o₂ d ps).subst us.toSubst)
            ((B.substLevels L).subst (Subst.append (hpos.obsSubst o₁ θ) ts.toSubst)) ∨
          ∀ F, NestRel sig ι n (fun m _ => levelRel sig ι m) s (Nest.map R (.inst νs))
              ((B.substLevels L).subst (Subst.append (hpos.obsSubst o₁ θ) ts.toSubst)) F →
            F ((o₁ d ps).subst ts.toSubst) ((o₂ d ps).subst us.toSubst)) →
      (∀ (d : Name) (p q ς : Grade) (ps : List Parameter) (Ξ : Scope) (Θ : Telescope k' Ξ ps)
        (B : Term k' (Ξ.extend ps.length)) (ψ : ResultOwnership Grade ps.length)
        (hpos : ds.Pos d p q ς Ξ Θ B ψ) (ts us : Args 0 [] ps),
        EqSubst sig ι (Context.empty.append ((Θ.substLevels L).subst (hpos.obsSubst o₁ θ)))
          ts.toSubst us.toSubst → ∀ D, rs hpos.index = .direct D →
        hpos.sort.quality = κ.quality →
        ValidEqTelescope₀ sig ι ⟨.type, κ.level⟩ ((Θ.substLevels L).subst (hpos.obsSubst o₁ θ))
          ((Θ.substLevels L).subst (hpos.obsSubst o₂ θ')) →
        (∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append ((Θ.substLevels L).subst
            (hpos.obsSubst o₁ θ))) τ₁ τ₂ →
          Pos D ((B.substLevels L).subst (Subst.append (hpos.obsSubst o₁ θ) τ₁))
            ((B.substLevels L).subst (Subst.append (hpos.obsSubst o₂ θ') τ₂))) →
        R D ((B.substLevels L).subst (Subst.append (hpos.obsSubst o₁ θ) ts.toSubst))
          ((o₁ d ps).subst ts.toSubst) ((o₂ d ps).subst us.toSubst)) →
      S o₁ o₂
  | _, _, .nil, _, _, _, _, _, _, _, h, _, _, _, _, _ => by
    cases h
    trivial
  | _, _, .cons (d := d) (ps := ps) p q ς Θ κs B κ₁ ψ ds, rs, ns, θ, θ', hm, hrsN, _, h,
      o₁, o₂, hv, hnv, hr => by
    have ih := levelRel_isPer_lt (ι := ι) hd n
    have hI' : ∀ D ∈ names, ∀ B₁ B₂, Pos D B₁ B₂ → ValidEqTerm₀ sig ι B₁ B₂ (.sort κ) :=
      fun D hD B₁ B₂ h => hI D hD B₁ B₂ (hPE D B₁ B₂ h)
    rw [Destructors.substLevels] at hm
    replace hm := hm.cons_inv
    obtain ⟨hΘ0, hm⟩ := hm
    have hv' : ∀ (d' : Name) (p' q' ς' : Grade) (ps' : List Parameter) (Ξ' : Scope)
        (Θ' : Telescope k' Ξ' ps') (B' : Term k' (Ξ'.extend ps'.length))
        (ψ' : ResultOwnership Grade ps'.length) (hpos : ds.Pos d' p' q' ς' Ξ' Θ' B' ψ')
        (ts us : Args 0 [] ps'),
        EqSubst sig ι (Context.empty.append ((Θ'.substLevels L).subst
          (hpos.obsSubst o₁ (Subst.snoc (e := .secondOrder ps ψ) θ (o₁ d ps))))) ts.toSubst
          us.toSubst → rs (hpos.index + 1) = .plain →
        (hpos.sort.quality = .prop → ComputesToProp sig ι
          ((B'.substLevels L).subst (Subst.append
            (hpos.obsSubst o₁ (Subst.snoc (e := .secondOrder ps ψ) θ (o₁ d ps))) ts.toSubst))) →
        ValidEqTelescope₀ sig ι ⟨.type, κ.level⟩ ((Θ'.substLevels L).subst
            (hpos.obsSubst o₁ (Subst.snoc (e := .secondOrder ps ψ) θ (o₁ d ps))))
          ((Θ'.substLevels L).subst
            (hpos.obsSubst o₂ (Subst.snoc (e := .secondOrder ps ψ) θ' (o₂ d ps)))) →
        (∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append ((Θ'.substLevels L).subst
            (hpos.obsSubst o₁ (Subst.snoc (e := .secondOrder ps ψ) θ (o₁ d ps))))) τ₁ τ₂ →
          ValidEqTerm₀ sig ι ((B'.substLevels L).subst (Subst.append
              (hpos.obsSubst o₁ (Subst.snoc (e := .secondOrder ps ψ) θ (o₁ d ps))) τ₁))
            ((B'.substLevels L).subst (Subst.append
              (hpos.obsSubst o₂ (Subst.snoc (e := .secondOrder ps ψ) θ' (o₂ d ps))) τ₂))
            (.sort (hpos.sort.substLevels L))) →
        ValidEqTerm₀ sig ι ((o₁ d' ps').subst ts.toSubst) ((o₂ d' ps').subst us.toSubst)
          ((B'.substLevels L).subst (Subst.append
            (hpos.obsSubst o₁ (Subst.snoc (e := .secondOrder ps ψ) θ (o₁ d ps))) ts.toSubst)) :=
      fun d' p' q' ς' ps' Ξ' Θ' B' ψ' hpos ts us hτ =>
        hv d' p' q' ς' ps' Ξ' Θ' B' ψ' (.there hpos) ts us hτ
    have hnv' : (∀ Pos₁ : IndexRel (Term 0 []), ValidEqDestructors₀ sig ι κ E Pos₁ rs ns
          ((Destructors.cons (d := d) p q ς Θ κs B κ₁ ψ ds).substLevels L) θ θ →
        ValidEqDestructors₀ sig ι κ E Pos₁ (fun i => rs (i + 1)) (fun i => ns (i + 1))
          (ds.substLevels L) (Subst.snoc (e := .secondOrder ps ψ) θ (o₁ d ps))
          (Subst.snoc (e := .secondOrder ps ψ) θ (o₁ d ps))) →
        ∀ (d' : Name) (p' q' ς' : Grade) (ps' : List Parameter) (Ξ' : Scope)
        (Θ' : Telescope k' Ξ' ps') (B' : Term k' (Ξ'.extend ps'.length))
        (ψ' : ResultOwnership Grade ps'.length) (hpos : ds.Pos d' p' q' ς' Ξ' Θ' B' ψ')
        (ts us : Args 0 [] ps'),
        EqSubst sig ι (Context.empty.append ((Θ'.substLevels L).subst
          (hpos.obsSubst o₁ (Subst.snoc (e := .secondOrder ps ψ) θ (o₁ d ps))))) ts.toSubst
          us.toSubst → ∀ νs, rs (hpos.index + 1) = .inst νs →
        ValidEqTelescope₀ sig ι ⟨.type, κ.level⟩ ((Θ'.substLevels L).subst
            (hpos.obsSubst o₁ (Subst.snoc (e := .secondOrder ps ψ) θ (o₁ d ps))))
          ((Θ'.substLevels L).subst
            (hpos.obsSubst o₂ (Subst.snoc (e := .secondOrder ps ψ) θ' (o₂ d ps)))) →
        (∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append ((Θ'.substLevels L).subst
            (hpos.obsSubst o₁ (Subst.snoc (e := .secondOrder ps ψ) θ (o₁ d ps))))) τ₁ τ₂ →
          ValidEqTerm₀ sig ι ((B'.substLevels L).subst (Subst.append
              (hpos.obsSubst o₁ (Subst.snoc (e := .secondOrder ps ψ) θ (o₁ d ps))) τ₁))
            ((B'.substLevels L).subst (Subst.append
              (hpos.obsSubst o₂ (Subst.snoc (e := .secondOrder ps ψ) θ' (o₂ d ps))) τ₂))
            (.sort (hpos.sort.substLevels L))) →
        (∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append ((Θ'.substLevels L).subst
            (hpos.obsSubst o₁ (Subst.snoc (e := .secondOrder ps ψ) θ (o₁ d ps))))) τ₁ τ₂ →
          NestPos sig ι Pos .map (hpos.sort.substLevels L) (.inst νs) (.inst νs)
            ((B'.substLevels L).subst (Subst.append
              (hpos.obsSubst o₁ (Subst.snoc (e := .secondOrder ps ψ) θ (o₁ d ps))) τ₁))
            ((B'.substLevels L).subst (Subst.append
              (hpos.obsSubst o₂ (Subst.snoc (e := .secondOrder ps ψ) θ' (o₂ d ps))) τ₂))) →
        (∀ Pos₁ : IndexRel (Term 0 []), ValidEqDestructors₀ sig ι κ E Pos₁
            (fun i => rs (i + 1)) (fun i => ns (i + 1)) (ds.substLevels L)
            (Subst.snoc (e := .secondOrder ps ψ) θ (o₁ d ps))
            (Subst.snoc (e := .secondOrder ps ψ) θ (o₁ d ps)) →
          NestPos sig ι Pos₁ .map (hpos.sort.substLevels L) (.inst νs) (.inst νs)
            ((B'.substLevels L).subst (Subst.append
              (hpos.obsSubst o₁ (Subst.snoc (e := .secondOrder ps ψ) θ (o₁ d ps))) ts.toSubst))
            ((B'.substLevels L).subst (Subst.append
              (hpos.obsSubst o₁ (Subst.snoc (e := .secondOrder ps ψ) θ (o₁ d ps)))
              ts.toSubst))) →
        ValidEqTerm₀ sig ι ((o₁ d' ps').subst ts.toSubst) ((o₂ d' ps').subst us.toSubst)
            ((B'.substLevels L).subst (Subst.append
              (hpos.obsSubst o₁ (Subst.snoc (e := .secondOrder ps ψ) θ (o₁ d ps))) ts.toSubst)) ∨
          ∀ F, NestRel sig ι n (fun m _ => levelRel sig ι m) s (Nest.map R (.inst νs))
              ((B'.substLevels L).subst (Subst.append
                (hpos.obsSubst o₁ (Subst.snoc (e := .secondOrder ps ψ) θ (o₁ d ps))) ts.toSubst))
              F →
            F ((o₁ d' ps').subst ts.toSubst) ((o₂ d' ps').subst us.toSubst) :=
      fun htail d' p' q' ς' ps' Ξ' Θ' B' ψ' hpos ts us hτ νs hr hΘ hB hP hP₁ =>
        hnv d' p' q' ς' ps' Ξ' Θ' B' ψ' (.there hpos) ts us hτ νs hr hΘ hB hP
          fun Pos₁ hm₁ => hP₁ Pos₁ (htail Pos₁ hm₁)
    have hr' : ∀ (d' : Name) (p' q' ς' : Grade) (ps' : List Parameter) (Ξ' : Scope)
        (Θ' : Telescope k' Ξ' ps') (B' : Term k' (Ξ'.extend ps'.length))
        (ψ' : ResultOwnership Grade ps'.length) (hpos : ds.Pos d' p' q' ς' Ξ' Θ' B' ψ')
        (ts us : Args 0 [] ps'),
        EqSubst sig ι (Context.empty.append ((Θ'.substLevels L).subst
          (hpos.obsSubst o₁ (Subst.snoc (e := .secondOrder ps ψ) θ (o₁ d ps))))) ts.toSubst
          us.toSubst → ∀ D, rs (hpos.index + 1) = .direct D →
        hpos.sort.quality = κ.quality →
        ValidEqTelescope₀ sig ι ⟨.type, κ.level⟩ ((Θ'.substLevels L).subst
            (hpos.obsSubst o₁ (Subst.snoc (e := .secondOrder ps ψ) θ (o₁ d ps))))
          ((Θ'.substLevels L).subst
            (hpos.obsSubst o₂ (Subst.snoc (e := .secondOrder ps ψ) θ' (o₂ d ps)))) →
        (∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append ((Θ'.substLevels L).subst
            (hpos.obsSubst o₁ (Subst.snoc (e := .secondOrder ps ψ) θ (o₁ d ps))))) τ₁ τ₂ →
          Pos D ((B'.substLevels L).subst (Subst.append
              (hpos.obsSubst o₁ (Subst.snoc (e := .secondOrder ps ψ) θ (o₁ d ps))) τ₁))
            ((B'.substLevels L).subst (Subst.append
              (hpos.obsSubst o₂ (Subst.snoc (e := .secondOrder ps ψ) θ' (o₂ d ps))) τ₂))) →
        R D ((B'.substLevels L).subst (Subst.append
            (hpos.obsSubst o₁ (Subst.snoc (e := .secondOrder ps ψ) θ (o₁ d ps))) ts.toSubst))
          ((o₁ d' ps').subst ts.toSubst) ((o₂ d' ps').subst us.toSubst) :=
      fun d' p' q' ς' ps' Ξ' Θ' B' ψ' hpos ts us hτ =>
        hr d' p' q' ς' ps' Ξ' Θ' B' ψ' (.there hpos) ts us hτ
    have hrsN' : ∀ i, Nest.All (· ∈ names) (rs (i + 1)) := fun i => hrsN (i + 1)
    split at hm
    · rename_i hr0
      obtain ⟨⟨-, hB0⟩, hds⟩ := hm
      cases h with
      | recursive hrs | nested hrs => simp [hr0, Nest.map] at hrs
      | @cons _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SΘ hΘ F hB hF _ hBresp G hG hresp =>
        have hSp := TelRel.isPer hd ih (fun _ => .plain) hΘ
        have hEp := AbstractionRel.isPer hSp (fun ts hts =>
          have ⟨v, hv'⟩ := hB ts hts
          FieldRel.isPer hd ih (hF ts hts v hv')) hBresp
        have hT := TelRel.eqSubst_iff_plain hd hΘ
        have hA : AbstractionRel SΘ F (o₁ d ps) (o₂ d ps) := fun ts us hts => by
          have htt := hSp.left hts
          obtain ⟨v, hv''⟩ := hB ts htt
          exact (hF ts htt v hv'').of_validEqTerm hv'' (hv d p q ς ps _ Θ B ψ .here ts us
            ((hT ts us).1 hts) hr0
            (fun hq => ⟨v, hv'', (hF ts htt v hv'').isProp hq⟩) hΘ0 hB0)
        have hff := hEp.left hA
        have hcond : ∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append ((Θ.substLevels L).subst θ))
            τ₁ τ₂ → ValidEqTerm₀ sig ι ((o₁ d ps).subst τ₁) ((o₂ d ps).subst τ₂)
              ((B.substLevels L).subst (Subst.append θ τ₁)) := fun τ₁ τ₂ hτ => by
          obtain ⟨ts, rfl⟩ := Subst.exists_args ps @τ₁
          obtain ⟨us, rfl⟩ := Subst.exists_args ps @τ₂
          have hts := (hT ts us).2 hτ
          have htt := hSp.left hts
          obtain ⟨v, hv''⟩ := hB ts htt
          exact (hF ts htt v hv'').validEqTerm hd hv'' (hA ts us hts)
        have hcond₁ : ∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append ((Θ.substLevels L).subst θ))
            τ₁ τ₂ → ValidEqTerm₀ sig ι ((o₁ d ps).subst τ₁) ((o₁ d ps).subst τ₂)
              ((B.substLevels L).subst (Subst.append θ τ₁)) := fun τ₁ τ₂ hτ => by
          obtain ⟨ts, rfl⟩ := Subst.exists_args ps @τ₁
          obtain ⟨us, rfl⟩ := Subst.exists_args ps @τ₂
          have hts := (hT ts us).2 hτ
          have htt := hSp.left hts
          obtain ⟨v, hv''⟩ := hB ts htt
          exact (hF ts htt v hv'').validEqTerm hd hv'' (hff ts us hts)
        exact ⟨hA, DesRel.of_obsRel hd hn hs hE hPE hR₀ hR₀E hR₀I hRR₀ hI L ds (hds _ _ hcond) hrsN'
          (hG _ hff) hv' (hnv' fun _ hm₁ => by
            have hm₁ := hm₁.cons_inv.2
            simp only [hr0] at hm₁
            exact hm₁.2 _ _ hcond₁) hr'⟩
    · rename_i D hr0
      obtain ⟨hκ₁, hBP, hds⟩ := hm
      cases h with
      | cons _ _ _ _ _ _ _ _ _ hrs | nested hrs => simp [hr0, Nest.map] at hrs
      | @recursive _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SΘ R' hrs hΘ F hF _ G hG =>
        simp only [hr0, Nest.map, Nest.direct.injEq] at hrs
        subst hrs
        have hT := TelRel.eqSubst_iff_plain hd hΘ
        refine ⟨fun ts us hts => ?_, DesRel.of_obsRel hd hn hs hE hPE hR₀ hR₀E hR₀I hRR₀ hI L ds
          (hds (o₁ d ps) (o₂ d ps)) hrsN' (hG _) hv' (hnv' fun _ hm₁ => by
            have hm₁ := hm₁.cons_inv.2
            simp only [hr0] at hm₁
            exact hm₁.2.2 _ _) hr'⟩
        refine (hF ts ((TelRel.isPer hd ih (fun _ => .plain) hΘ).left hts) _ _).2 ?_
        exact hr d p q ς ps _ Θ B ψ .here ts us ((hT ts us).1 hts) D hr0
          (congrArg Universe.quality hκ₁) hΘ0 hBP
    · rename_i νs hr0
      obtain ⟨hκ₁, hBn, hds⟩ := hm
      have hνs : Nest.All (· ∈ names) (.inst νs) := hr0 ▸ hrsN 0
      cases h with
      | cons _ _ _ _ _ _ _ _ _ hrs | recursive hrs => simp [hr0, Nest.map] at hrs
      | @nested _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SΘ νs' hrs hΘ F hF _ G hG =>
        have hF0 : ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms →
            NestRel sig ι n (fun m _ => levelRel sig ι m) s (Nest.map R (.inst νs))
              ((B.substLevels L).subst (Subst.append θ ts.toSubst)) (F ts.terms) :=
          fun ts h => hr0 ▸ hF ts h
        have hT := TelRel.eqSubst_iff_plain hd hΘ
        refine ⟨fun ts us hts => ?_, DesRel.of_obsRel hd hn hs hE hPE hR₀ hR₀E hR₀I hRR₀ hI L ds
          (hds (o₁ d ps) (o₂ d ps)) hrsN' (hG _) hv' (hnv' fun _ hm₁ => by
            have hm₁ := hm₁.cons_inv.2
            simp only [hr0] at hm₁
            exact hm₁.2.2 _ _) hr'⟩
        have hτ := (hT ts us).1 hts
        have hBeq := fun τ₁ τ₂ h =>
          (hBn τ₁ τ₂ h).2.2.validEqTerm hd hνs hI'
        have hA := hBeq _ _ hτ
        have hSp := TelRel.isPer hd ih (fun _ => .plain) hΘ
        rcases hnv d p q ς ps _ Θ B ψ .here ts us hτ νs hr0 hΘ0 hBeq
            (fun τ₁ τ₂ h => (hBn τ₁ τ₂ h).2.2) (fun _ hm₁ => by
              have hm₁ := hm₁.cons_inv.2
              simp only [hr0] at hm₁
              exact (hm₁.2.1 _ _ ((hT ts ts).1 (hSp.left hts))).2.2) with he | hF'
        · obtain ⟨F₀, hF₀, -⟩ := (hBn _ _ hτ).1 R₀ R₀ hR₀I hR₀I hR₀E
          have hagree := NestRel.validEqTerm_of_agree hd hνs hE
            (NestLeaf.agree_of_fieldRel hd hR₀ hR₀E hI) hR₀I (hBn _ _ hτ).1
            ⟨_, hκ₁.1, hκ₁.2 Fin.elim0, hA.trans hA.symm⟩ hF₀
          subst hn hs
          exact NestRel.mono hd ih hF₀ _ _ _ (hF0 ts (hSp.left hts))
            (Nest.map_rel₃ (fun D A t u => hRR₀ D A t u) _) _ _ ((hagree _ _).2 he)
        · exact hF' _ (hF0 ts (hSp.left hts))

theorem DesRel.of_obs (hd : sig.Distinct) {κ : Universe 0} {k' : Nat} {names : List Name}
    {E Pos : IndexRel (Term 0 [])} {R : Name → NestLeaf}
    (hE : ∀ D B₁ B₂, E D B₁ B₂ → E D B₁ B₁) (hPE : ∀ D B₁ B₂, Pos D B₁ B₂ → E D B₁ B₂)
    (hR : ∀ D ∈ names, ∀ B₁ B₂, E D B₁ B₂ → ∃ v, Computesι sig ι B₁ v ∧
      FieldRel sig ι κ.level.closedValue (fun m _ => levelRel sig ι m) κ.quality v (R D B₁))
    (hRE : ∀ D B₁ B₂, E D B₁ B₂ → ∀ t u, R D B₁ t u ↔ R D B₂ t u)
    (hRI : ∀ D, Term.LevelInvariant (R D))
    (hI : ∀ D ∈ names, ∀ B₁ B₂, E D B₁ B₂ → ValidEqTerm₀ sig ι B₁ B₂ (.sort κ))
    (L : Fin k' → Level 0) {Γ : Scope} {ns : List Name} (ds : Destructors k' Γ ns)
    {rs : Nat → Nest Name} {nested : Nat → Bool} {θ θ' : Subst 0 [] Γ}
    (hm : ValidEqDestructors₀ sig ι κ E Pos rs nested (ds.substLevels L) θ θ')
    (hrsN : ∀ i, Nest.All (· ∈ names) (rs i)) {S : ObsRel}
    (h : DesRel sig ι κ.level.closedValue (fun m _ => levelRel sig ι m) κ.quality
      (fun i => (rs i).map R) (ds.substLevels L) @θ S) {o₁ o₂ : Observations}
    (hv : ∀ (d : Name) (p q ς : Grade) (ps : List Parameter) (Ξ : Scope)
      (Θ : Telescope k' Ξ ps) (B : Term k' (Ξ.extend ps.length))
      (ψ : ResultOwnership Grade ps.length) (hpos : ds.Pos d p q ς Ξ Θ B ψ) (ts us : Args 0 [] ps),
      EqSubst sig ι (Context.empty.append ((Θ.substLevels L).subst (hpos.obsSubst o₁ θ)))
        ts.toSubst us.toSubst →
      ValidEqTerm₀ sig ι ((o₁ d ps).subst ts.toSubst) ((o₂ d ps).subst us.toSubst)
        ((B.substLevels L).subst (Subst.append (hpos.obsSubst o₁ θ) ts.toSubst))) :
    S o₁ o₂ :=
  DesRel.of_obsRel hd rfl rfl hE hPE hR hRE hRI (fun _ _ _ _ h => h) hI L ds hm hrsN h
    (fun d p q ς ps Ξ Θ B ψ hpos ts us hτ _ _ _ _ => hv d p q ς ps Ξ Θ B ψ hpos ts us hτ)
    (fun d p q ς ps Ξ Θ B ψ hpos ts us hτ _ _ _ _ _ _ =>
      .inl (hv d p q ς ps Ξ Θ B ψ hpos ts us hτ))
    (fun d p q ς ps Ξ Θ B ψ hpos ts us hτ D hD _ _ hP => by
      have hDn : D ∈ names := by
        have h := hrsN hpos.index
        rw [hD] at h
        cases h with | direct h => exact h
      obtain ⟨v, hcv, hFv⟩ := hR D hDn _ _ (hPE _ _ _ (hP _ _ hτ))
      exact hFv.of_validEqTerm hcv (hv d p q ς ps Ξ Θ B ψ hpos ts us hτ))

/-- The closed case of `(corec)`: the pairs `P` of corecursors are equal when their observations
are, or, at a recursive destructor, when these compute to a pair of `P` in a block of a universe,
and give a pair of `P` or a proof of the result in a block of propositions, whose recursors on the
positions take no step.
The premise on the observations knows the result type of a destructor that is not recursive to be
a proposition when the destructor records a sort of propositions, the sort that a recursive
destructor records to be of the quality of its block, the results of a recursive destructor at
equal arguments to be at the positions of the arguments of the corecursors, and those of a nested
destructor to hold at their positions types that these arguments relate, both between the two
corecursors and on the side of the first one alone.
A pair of `P` that an observation gives is at an instance related to the result of the destructor,
at its arguments or at equal ones. -/
theorem ValidEqTerm₀.corec (hd : sig.Distinct) {decl : TypeDeclaration}
    (hdecl : .typeDeclaration decl ∈ sig) (hv : ValidTypeDeclaration sig ι decl) {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} (hI : decl.AsMany qs ls ps)
    (hadm : decl.constraint hI.inst)
    (P : Name → InstanceArgs 0 [] decl.scope → TermRel)
    (hP : ∀ T ∈ decl.codataTypes, ∀ a₁ v w, P T.name a₁ v w →
      ∃ (a₂ : InstanceArgs 0 [] decl.scope) (r₁ r₂ : Grade) (ss₁ ss₂ : Terms 0 [])
        (Ss₁ Ss₂ : States 0 []) (gs₁ gs₂ : DestructorBranches 0 []),
        EqSubst sig ι hI.params
          a₁.toSubst a₂.toSubst ∧
        v = .corec r₁ T.name qs ls ps a₁ ss₁ Ss₁ gs₁ ∧
        w = .corec r₂ T.name qs ls ps a₂ ss₂ Ss₂ gs₂ ∧
        ∀ (d : Name) (p q ς : Grade) (ps' : List Parameter) (Ξ : Scope)
          (Θ : Telescope decl.levels Ξ ps') (B : Term decl.levels (Ξ.extend ps'.length))
          (ψ : ResultOwnership Grade ps'.length)
          (hpos : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ) (ts us : Args 0 [] ps'),
          EqSubst sig ι (Context.empty.append ((Θ.substLevels hI.levelSubst).subst
            (hpos.obsSubstOf T.name qs ls ps a₁ v))) ts.toSubst us.toSubst →
          (B.blockName decl.names = none → hpos.sort.quality = .prop →
            ComputesToProp sig ι ((B.substLevels hI.levelSubst).subst (Subst.append
              (hpos.obsSubstOf T.name qs ls ps a₁ v) ts.toSubst))) →
          (∀ D', B.blockName decl.names = some D' →
            hpos.sort.quality = (decl.sort hI.inst).quality) →
          (∀ D', B.blockName decl.names = some D' → ∀ τ₁ τ₂,
            EqSubst sig ι (Context.empty.append ((Θ.substLevels hI.levelSubst).subst
              (hpos.obsSubstOf T.name qs ls ps a₁ v))) τ₁ τ₂ →
            ((decl.params hI.inst).atLevels fun i => (hI.levelSubst i).closedValue).positionRel
              sig ι (fun D => (decl.blockInstance hI.inst D (.identity decl.scope)).atLevels
                fun i => (hI.levelSubst i).closedValue) decl.varying a₁.toSubst a₂.toSubst D'
              ((B.substLevels hI.levelSubst).subst (Subst.append
                (hpos.obsSubstOf T.name qs ls ps a₁ v) τ₁))
              ((B.substLevels hI.levelSubst).subst (Subst.append
                (hpos.obsSubstOf T.name qs ls ps a₂ w) τ₂))) →
          (∀ νs, B.blockNest decl.names = .inst νs → ∀ τ₁ τ₂,
            EqSubst sig ι (Context.empty.append ((Θ.substLevels hI.levelSubst).subst
              (hpos.obsSubstOf T.name qs ls ps a₁ v))) τ₁ τ₂ →
            NestPos sig ι (((decl.params hI.inst).atLevels
                fun i => (hI.levelSubst i).closedValue).positionRel
              sig ι (fun D => (decl.blockInstance hI.inst D (.identity decl.scope)).atLevels
                fun i => (hI.levelSubst i).closedValue) decl.varying a₁.toSubst a₂.toSubst)
              .map (hpos.sort.substLevels hI.levelSubst) (.inst νs) (.inst νs)
              ((B.substLevels hI.levelSubst).subst (Subst.append
                (hpos.obsSubstOf T.name qs ls ps a₁ v) τ₁))
              ((B.substLevels hI.levelSubst).subst (Subst.append
                (hpos.obsSubstOf T.name qs ls ps a₂ w) τ₂))) →
          (∀ νs, B.blockNest decl.names = .inst νs →
            NestPos sig ι (((decl.params hI.inst).atLevels
                fun i => (hI.levelSubst i).closedValue).positionRel
              sig ι (fun D => (decl.blockInstance hI.inst D (.identity decl.scope)).atLevels
                fun i => (hI.levelSubst i).closedValue) decl.varying a₁.toSubst a₁.toSubst)
              .map (hpos.sort.substLevels hI.levelSubst) (.inst νs) (.inst νs)
              ((B.substLevels hI.levelSubst).subst (Subst.append
                (hpos.obsSubstOf T.name qs ls ps a₁ v) ts.toSubst))
              ((B.substLevels hI.levelSubst).subst (Subst.append
                (hpos.obsSubstOf T.name qs ls ps a₁ v) ts.toSubst))) →
          ValidEqTerm₀ sig ι (.obs T.name qs ls ps a₁ v d ts.terms)
              (.obs T.name qs ls ps a₂ w d us.terms)
              ((B.substLevels hI.levelSubst).subst (Subst.append
                (hpos.obsSubstOf T.name qs ls ps a₁ v) ts.toSubst)) ∨
            (∃ D', B.blockName decl.names = some D' ∧
              ∃ v' w', ((decl.sort hI.inst).quality = .type →
                  Computesι sig ι (.obs T.name qs ls ps a₁ v d ts.terms) v' ∧
                    Computesι sig ι (.obs T.name qs ls ps a₂ w d us.terms) w') ∧
                ((∃ a', decl.instanceRel sig ι hI.inst (fun i => (hI.levelSubst i).closedValue) D'
                    (.inst D' qs ls ps a') ((B.substLevels hI.levelSubst).subst
                    (Subst.append (hpos.obsSubstOf T.name qs ls ps a₁ v) ts.toSubst)) ∧
                  P D' a' v' w') ∨ (decl.sort hI.inst).quality = .prop ∧
                  ValidEqTerm₀ sig ι v' w' ((B.substLevels hI.levelSubst).subst (Subst.append
                    (hpos.obsSubstOf T.name qs ls ps a₁ v) ts.toSubst)))) ∨
            ∃ νs, B.blockNest decl.names = .inst νs ∧ ∀ R : Name → NestLeaf,
              (∀ D' A A', Term.LevelEquiv A A' → R D' A = R D' A') →
              (∀ D' A₁ A₂ x y, D' ∈ decl.names →
                ((decl.params hI.inst).atLevels fun i => (hI.levelSubst i).closedValue).positionRel
                  sig ι (fun D => (decl.blockInstance hI.inst D (.identity decl.scope)).atLevels
                    fun i => (hI.levelSubst i).closedValue) decl.varying a₁.toSubst a₂.toSubst D'
                  A₁ A₂ →
                (∃ v' w', ((decl.sort hI.inst).quality = .type →
                    Computesι sig ι x v' ∧ Computesι sig ι y w') ∧
                  ((∃ a', decl.instanceRel sig ι hI.inst (fun i => (hI.levelSubst i).closedValue) D'
                    (.inst D' qs ls ps a') A₁ ∧ P D' a' v' w') ∨
                    (decl.sort hI.inst).quality = .prop ∧ ValidEqTerm₀ sig ι v' w' A₁)) ∨
                  ValidEqTerm₀ sig ι x y A₁ → R D' A₁ x y) →
              ∀ F, NestRel sig ι hI.sort.level.closedValue
                  (fun m _ => levelRel sig ι m) (decl.sort hI.inst).quality
                  (Nest.map R (.inst νs)) ((B.substLevels hI.levelSubst).subst (Subst.append
                    (hpos.obsSubstOf T.name qs ls ps a₁ v) ts.toSubst)) F →
                F (.obs T.name qs ls ps a₁ v d ts.terms) (.obs T.name qs ls ps a₂ w d us.terms))
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} (hT : T ∈ decl.codataTypes)
    {a : InstanceArgs 0 [] decl.scope} {v w : Term 0 []} (hvw : P T.name a v w) :
    ValidEqTerm₀ sig ι v w (.inst T.name qs ls ps a) := by
  have hn := TypeDeclaration.codataTypes_nodup (hd.nodup hdecl)
  let L := hI.levelSubst
  let ρ : Fin decl.levels → Nat := fun i => (L i).closedValue
  let Lρ : Fin decl.levels → Level 0 := fun i => .ofNat (ρ i)
  let I : Instance decl.sorts decl.grades := hI.inst
  have pair_obs : ∀ T' ∈ decl.codataTypes, ∀ a₁ v w, P T'.name a₁ v w →
      ∃ (a₂ : InstanceArgs 0 [] decl.scope) (r₁ r₂ : Grade) (ss₁ ss₂ : Terms 0 [])
        (Ss₁ Ss₂ : States 0 []) (gs₁ gs₂ : DestructorBranches 0 []),
        EqSubst sig ι ((decl.params I).substLevels L) a₁.toSubst a₂.toSubst ∧
        v = .corec r₁ T'.name qs ls ps a₁ ss₁ Ss₁ gs₁ ∧
        w = .corec r₂ T'.name qs ls ps a₂ ss₂ Ss₂ gs₂ ∧
        ∀ (d : Name) (p q ς : Grade) (ps' : List Parameter) (Ξ : Scope)
          (Θ : Telescope decl.levels Ξ ps') (B : Term decl.levels (Ξ.extend ps'.length))
          (ψ : ResultOwnership Grade ps'.length)
          (hpos : (T'.body I).Pos d p q ς Ξ Θ B ψ) (ts us : Args 0 [] ps'),
          EqSubst sig ι (Context.empty.append ((Θ.substLevels Lρ).subst
            (hpos.obsSubstOf T'.name qs ls ps a₁ v))) ts.toSubst us.toSubst →
          (B.blockName decl.names = none → hpos.sort.quality = .prop →
            ComputesToProp sig ι ((B.substLevels Lρ).subst (Subst.append
              (hpos.obsSubstOf T'.name qs ls ps a₁ v) ts.toSubst))) →
          (∀ D', B.blockName decl.names = some D' → hpos.sort.quality = (decl.sort I).quality) →
          (∀ D', B.blockName decl.names = some D' → ∀ τ₁ τ₂,
            EqSubst sig ι (Context.empty.append ((Θ.substLevels Lρ).subst
              (hpos.obsSubstOf T'.name qs ls ps a₁ v))) τ₁ τ₂ →
            ((decl.params I).atLevels ρ).positionRel sig ι
              (fun D => (decl.blockInstance I D (.identity decl.scope)).atLevels ρ) decl.varying
              a₁.toSubst a₂.toSubst D'
              ((B.substLevels Lρ).subst
                (Subst.append (hpos.obsSubstOf T'.name qs ls ps a₁ v) τ₁))
              ((B.substLevels Lρ).subst
                (Subst.append (hpos.obsSubstOf T'.name qs ls ps a₂ w) τ₂))) →
          (∀ νs, B.blockNest decl.names = .inst νs → ∀ τ₁ τ₂,
            EqSubst sig ι (Context.empty.append ((Θ.substLevels Lρ).subst
              (hpos.obsSubstOf T'.name qs ls ps a₁ v))) τ₁ τ₂ →
            NestPos sig ι (((decl.params I).atLevels ρ).positionRel sig ι
                (fun D => (decl.blockInstance I D (.identity decl.scope)).atLevels ρ)
                decl.varying a₁.toSubst a₂.toSubst) .map (hpos.sort.substLevels Lρ)
              (.inst νs) (.inst νs)
              ((B.substLevels Lρ).subst
                (Subst.append (hpos.obsSubstOf T'.name qs ls ps a₁ v) τ₁))
              ((B.substLevels Lρ).subst
                (Subst.append (hpos.obsSubstOf T'.name qs ls ps a₂ w) τ₂))) →
          (∀ νs, B.blockNest decl.names = .inst νs →
            NestPos sig ι (((decl.params I).atLevels ρ).positionRel sig ι
                (fun D => (decl.blockInstance I D (.identity decl.scope)).atLevels ρ)
                decl.varying a₁.toSubst a₁.toSubst) .map (hpos.sort.substLevels Lρ)
              (.inst νs) (.inst νs)
              ((B.substLevels Lρ).subst
                (Subst.append (hpos.obsSubstOf T'.name qs ls ps a₁ v) ts.toSubst))
              ((B.substLevels Lρ).subst
                (Subst.append (hpos.obsSubstOf T'.name qs ls ps a₁ v) ts.toSubst))) →
          ValidEqTerm₀ sig ι (((v.observation T'.name qs ls ps a₁) d ps').subst ts.toSubst)
              (((w.observation T'.name qs ls ps a₂) d ps').subst us.toSubst)
              ((B.substLevels Lρ).subst (Subst.append
                (hpos.obsSubstOf T'.name qs ls ps a₁ v) ts.toSubst)) ∨
            (∃ D', B.blockName decl.names = some D' ∧
              ∃ v' w', ((decl.sort I).quality = .type →
                  Computesι sig ι (((v.observation T'.name qs ls ps a₁) d ps').subst
                    ts.toSubst) v' ∧
                  Computesι sig ι (((w.observation T'.name qs ls ps a₂) d ps').subst
                    us.toSubst) w') ∧
                ((∃ a', decl.instanceRel sig ι I ρ D' (.inst D' qs ls ps a')
                    ((B.substLevels Lρ).subst
                    (Subst.append (hpos.obsSubstOf T'.name qs ls ps a₁ v) ts.toSubst)) ∧
                  P D' a' v' w') ∨ (decl.sort I).quality = .prop ∧
                  ValidEqTerm₀ sig ι v' w' ((B.substLevels Lρ).subst (Subst.append
                    (hpos.obsSubstOf T'.name qs ls ps a₁ v) ts.toSubst)))) ∨
            ∃ νs, B.blockNest decl.names = .inst νs ∧ ∀ R : Name → NestLeaf,
              (∀ D' A A', Term.LevelEquiv A A' → R D' A = R D' A') →
              (∀ D' A₁ A₂ x y, D' ∈ decl.names →
                ((decl.params I).atLevels ρ).positionRel sig ι
                  (fun D => (decl.blockInstance I D (.identity decl.scope)).atLevels ρ)
                  decl.varying a₁.toSubst a₂.toSubst D' A₁ A₂ →
                (∃ v' w', ((decl.sort I).quality = .type →
                    Computesι sig ι x v' ∧ Computesι sig ι y w') ∧
                  ((∃ a', decl.instanceRel sig ι I ρ D' (.inst D' qs ls ps a') A₁ ∧ P D' a' v' w') ∨
                    (decl.sort I).quality = .prop ∧ ValidEqTerm₀ sig ι v' w' A₁)) ∨
                  ValidEqTerm₀ sig ι x y A₁ → R D' A₁ x y) →
              ∀ F, NestRel sig ι (decl.sortAt I L).level.closedValue
                  (fun m _ => levelRel sig ι m) (decl.sort I).quality
                  (Nest.map R (.inst νs)) ((B.substLevels Lρ).subst (Subst.append
                    (hpos.obsSubstOf T'.name qs ls ps a₁ v) ts.toSubst)) F →
                F (((v.observation T'.name qs ls ps a₁) d ps').subst ts.toSubst)
                  (((w.observation T'.name qs ls ps a₂) d ps').subst us.toSubst) :=
      fun T' hT' a₁ v w h => by
    obtain ⟨a₂, r₁, r₂, ss₁, ss₂, Ss₁, Ss₂, gs₁, gs₂, has, hv₁, hw₂, hob⟩ := hP T' hT' a₁ v w h
    refine ⟨a₂, r₁, r₂, ss₁, ss₂, Ss₁, Ss₂, gs₁, gs₂, has, hv₁, hw₂,
      fun d p q ς ps' Ξ Θ B ψ hpos ts us hτ hcp hrq hri hnp hnp₁ => ?_⟩
    rw [Term.observation_subst_args, Term.observation_subst_args]
    have hri' := fun D' hD' τ₁ τ₂ hτ₁₂ => Context.positionRel_levelEquiv
      (hri D' hD' τ₁ τ₂ ((EqSubst.substLevels_iff_atLevels L Θ (Subst.LevelEquiv.refl _)).1 hτ₁₂))
      (Term.closedValues_levelEquiv L B (Subst.LevelEquiv.refl _)).symm
      (Term.closedValues_levelEquiv L B (Subst.LevelEquiv.refl _)).symm
    have hτ' := (EqSubst.substLevels_iff_atLevels L Θ (Subst.LevelEquiv.refl _)).2 hτ
    have hcp' := fun hn hq => (hcp hn hq).levelEquiv hd
      (Term.closedValues_levelEquiv L B (Subst.LevelEquiv.refl _)).symm
    have hκs : Universe.LevelEquiv (hpos.sort.substLevels Lρ) (hpos.sort.substLevels L) :=
      ⟨rfl, Level.subst_equiv (fun _ => Level.ofNat_closedValue _) _⟩
    have hnp₁' := fun νs hN => NestPos.levelEquiv hd
      (by intro _ _ _ _ _ h h₁ h₂; exact Context.positionRel_levelEquiv h h₁ h₂) hκs
      (hnp₁ νs hN)
      (Term.closedValues_levelEquiv L B (Subst.LevelEquiv.refl _)).symm
      (Term.closedValues_levelEquiv L B (Subst.LevelEquiv.refl _)).symm
    have hnp' := fun νs hN τ₁ τ₂ hτ₁₂ => NestPos.levelEquiv hd
      (by intro _ _ _ _ _ h h₁ h₂; exact Context.positionRel_levelEquiv h h₁ h₂) hκs
      (hnp νs hN τ₁ τ₂ ((EqSubst.substLevels_iff_atLevels L Θ (Subst.LevelEquiv.refl _)).1 hτ₁₂))
      (Term.closedValues_levelEquiv L B (Subst.LevelEquiv.refl _)).symm
      (Term.closedValues_levelEquiv L B (Subst.LevelEquiv.refl _)).symm
    exact (hob d p q ς ps' Ξ Θ B ψ hpos ts us hτ' hcp' hrq hri' hnp' hnp₁').imp
      (fun he => he.levelEquiv (Term.LevelEquiv.refl _) (Term.LevelEquiv.refl _)
        (Term.closedValues_levelEquiv L B (Subst.LevelEquiv.refl _)))
      fun h => by
        rcases h with ⟨D', hD', v', w', hc, hp⟩ | ⟨νs, hN, hF⟩
        · exact .inl ⟨D', hD', v', w', hc, hp.imp
            (fun ⟨a', ⟨τ₁, τ₂, hτ, h₁, h₂⟩, hp⟩ => ⟨a', ⟨τ₁, τ₂, hτ, h₁, h₂.trans
              (Term.closedValues_levelEquiv L B (Subst.LevelEquiv.refl _))⟩, hp⟩)
            fun ⟨hq, he⟩ => ⟨hq, he.levelEquiv (Term.LevelEquiv.refl _) (Term.LevelEquiv.refl _)
              (Term.closedValues_levelEquiv L B (Subst.LevelEquiv.refl _))⟩⟩
        · exact .inr ⟨νs, hN, fun R hRl hRP F hF' => hF R hRl hRP F
            (NestRel.levelEquiv hd (levelRel_levelInvariant_lt hd _) hF'
              (Term.closedValues_levelEquiv L B (Subst.LevelEquiv.refl _)).symm
              (Nest.map_rel₃ (f := R) (g := R) (h := R)
                (r := fun x y _ => ∀ B B', Term.LevelEquiv B B' → x B = y B')
                (fun D' B B' hB => hRl D' B B' hB) _))⟩
  have hw : ∀ a₁ : InstanceArgs 0 [] decl.scope,
      Computesι sig ι (.inst T.name qs ls ps a₁) (.inst T.name qs ls ps a₁) :=
    fun _ => (Whnf.inst ..).computes
  have hE := decl.instanceRel_indexData (sig := sig) (ι := ι) hI (hv.params I hadm _)
  have hA : ∀ D' {a₁ a₂ : InstanceArgs 0 [] decl.scope},
      EqSubst sig ι ((decl.params I).substLevels L) a₁.toSubst a₂.toSubst →
      decl.instanceRel sig ι I ρ D' (.inst D' qs ls ps a₁) (.inst D' qs ls ps a₁) :=
    fun D' _ _ has => (hE.isPer D').left (decl.instanceRel_inst hI D' has)
  obtain ⟨a₂, r₁, r₂, ss₁, ss₂, Ss₁, Ss₂, gs₁, gs₂, has, rfl, rfl, -⟩ := hP T hT a v w hvw
  have hinst : ValidEqTerm₀ sig ι (.inst T.name qs ls ps a) (.inst T.name qs ls ps a₂)
      (.sort hI.sort) :=
    ValidEqTerm₀.instCodata hd ⟨hdecl, hT, rfl⟩ hv hI hadm has
  have hrec : ∀ {T' : CodataType decl.sorts decl.grades decl.levels decl.scope},
      T' ∈ decl.codataTypes → ∀ {i D'}, (T'.body I).recursionAt decl.names i = some D' →
        ∃ T'' ∈ decl.codataTypes, T''.name = D' := fun hT' _ _ hD' =>
    TypeDeclaration.mem_names_of_codataTypes hT' (Destructors.recursionAt_mem hD')
  have hnd : ∀ {T' : CodataType decl.sorts decl.grades decl.levels decl.scope} {d : Name}
      {p q ς : Grade} {ps' : List Parameter} {Ξ : Scope} {Θ : Telescope decl.levels Ξ ps'}
      {B : Term decl.levels (Ξ.extend ps'.length)} {ψ : ResultOwnership Grade ps'.length}
      (hpos : (T'.body I).Pos d p q ς Ξ Θ B ψ) {D' : Name},
      (T'.body I).nestAt decl.names hpos.index = .direct D' ↔
        B.blockName decl.names = some D' := fun hpos =>
    (Destructors.nestAt_eq_direct _ _).trans (by rw [hpos.recursionAt_index])
  cases hs : (decl.sort I).quality
  · rw [TypeDeclaration.AsMany.sort, TypeDeclaration.sortAt, Universe.substLevels, hs] at hinst
    obtain ⟨hS, -, hb⟩ := hv.desRelAt_premises hd hI hadm
      (leaf := fun X : BlockFamily => X.leaf sig ι)
      (fun P => TermRel.computed sig ι fun v w => P (v, w))
      (fun X D _ _ h => BlockFamily.leaf_levelEquiv X D h)
      (fun X hX D B hB => funext fun t => funext fun u =>
        propext (BlockFamily.leaf_iff hE.keepsSupport hX hB t u))
    have hmono := hv.codataBlockMono hd hI hadm
    let Z : BlockFamily := fun D' A x => (∃ T' ∈ decl.codataTypes, T'.name = D') ∧
      ∃ a₁, decl.instanceRel sig ι I ρ D' (.inst D' qs ls ps a₁) A ∧ P D' a₁ x.1 x.2
    have hZ : Z.Respects (decl.instanceRel sig ι I ρ) := fun D' _ _ hbb _ =>
      and_congr_right fun _ => exists_congr fun _ => and_congr_left'
        ⟨fun h => (hE.isPer D').trans h hbb,
          fun h => (hE.isPer D').trans h ((hE.isPer D').symm hbb)⟩
    have hXr : Family.Respects (decl.instanceRel sig ι I ρ) (fun D b a =>
        Family.gfp (decl.instanceRel sig ι I ρ) (CodataType.blockStep sig decl.codataTypes
          fun X => decl.desRelAt sig ι hI (X.leaf sig ι)) D b a ∨ Z D b a) :=
      fun D b b' hbb a => or_congr (Family.gfp_respects D b b' hbb a) (hZ D b b' hbb a)
    have hcons : ∀ D' b, decl.instanceRel sig ι I ρ D' b b → ∀ a, Z D' b a →
        CodataType.blockStep sig decl.codataTypes
          (fun X => decl.desRelAt sig ι hI (X.leaf sig ι))
          (fun D b a => Family.gfp (decl.instanceRel sig ι I ρ) (CodataType.blockStep sig
            decl.codataTypes fun X => decl.desRelAt sig ι hI (X.leaf sig ι)) D b a ∨
            Z D b a) D' b a := by
      rintro D' b - ⟨v₀, w₀⟩ ⟨⟨T', hT', rfl⟩, a₁, hAb, hab⟩
      refine ⟨T', hT', rfl,
        canonicalRel_mono (fun o₁ o₂ => (hb _ hXr T' hT' _ _ hAb o₁ o₂).1) _ _ ?_⟩
      obtain ⟨a₂, r₁, r₂, ss₁, ss₂, Ss₁, Ss₂, gs₁, gs₂, has, rfl, rfl, hob⟩ :=
        pair_obs T' hT' a₁ v₀ w₀ hab
      have hDs := hv.destructorsAtClosedLevels hI hadm has
      have hDs₁ := hv.destructorsAtClosedLevels hI hadm
        ((decl.eqArgs_isPer hI (hv.params I hadm _)).left has)
      refine ⟨_, _, .corec r₁ qs ls ps a₁ ss₁ Ss₁ gs₁, .corec r₂ qs ls ps a₂ ss₂ Ss₂ gs₂, ?_⟩
      refine DesRel.of_obsRel hd (decl.sort_atLevels_closedValue hI).symm rfl
        (fun D _ _ h => (hE.isPer D).left h) (fun _ _ _ h => h.1)
        (hv.gfpLeaf_fieldRel hd hdecl hT hI hadm hs)
        (fun _ _ _ h t u =>
          BlockFamily.leaf_respects hE.keepsSupport hE.isPer Family.gfp_respects h t u)
        (fun D _ _ h => BlockFamily.leaf_levelEquiv _ D h)
        (fun _ _ _ _ h A' hA' => TermRel.computed_mono (fun _ _ h => .inl h) (h A' hA'))
        (hv.instanceRel_sort hd hdecl hI hadm) Lρ (T'.body I) (hDs T' hT')
        (Destructors.nestAt_all decl.names _)
          (DesRel.atLevels_of_substLevels hd (fun _ => Nest.map_rel₃
            (fun D' _ _ hB => BlockFamily.leaf_levelEquiv _ D' hB) _)
            (hS _ hXr T' hT' ls hI a₁ (hA T'.name has)))
        (fun d p q ς ps' Ξ Θ B ψ hpos ts us hτ hr hcp _ _ =>
          have hN := (hpos.nestAt_index _).symm.trans hr
          have hbn := Term.blockName_eq_none_of_plain hN
          (hob d p q ς ps' Ξ Θ B ψ hpos ts us hτ (fun _ => hcp)
            (fun _ hD' => nomatch hbn.symm.trans hD') (fun _ hD' => nomatch hbn.symm.trans hD')
            (fun _ hN' => nomatch hN.symm.trans hN')
            (fun _ hN' => nomatch hN.symm.trans hN')).resolve_right
            fun h => by
              rcases h with ⟨_, hD', -⟩ | ⟨_, hN', -⟩
              · exact nomatch hbn.symm.trans hD'
              · exact nomatch hN.symm.trans hN')
        (fun d p q ς ps' Ξ Θ B ψ hpos ts us hτ νs hr _ hBs hNP hNP₁ =>
          have hN := (hpos.nestAt_index _).symm.trans hr
          have hbn : B.blockName decl.names = none := by
            cases hb : B.blockName decl.names with
            | none => rfl
            | some _ => exact nomatch hN.symm.trans ((Term.blockNest_eq_direct B).2 hb)
          (hob d p q ς ps' Ξ Θ B ψ hpos ts us hτ
            (fun _ hq => (hBs ts.toSubst us.toSubst hτ).computesToProp hq)
            (fun _ hD' => nomatch hbn.symm.trans hD') (fun _ hD' => nomatch hbn.symm.trans hD')
            (fun _ hN' => by cases Nest.inst.inj (hN.symm.trans hN'); exact hNP)
            (fun _ hN' => by
              cases Nest.inst.inj (hN.symm.trans hN')
              exact hNP₁ _ (hDs₁ T' hT'))).imp_right
            fun h => by
              rcases h with ⟨_, hD', -⟩ | ⟨_, hN', hF⟩
              · exact nomatch hbn.symm.trans hD'
              · cases Nest.inst.inj (hN.symm.trans hN')
                exact hF _ (fun D' _ _ h => BlockFamily.leaf_levelEquiv _ D' h)
                  fun D' A₁ A₂ x y hD' hPos hxy => by
                    obtain ⟨T'', hT'', rfl⟩ := TypeDeclaration.mem_names_of_codataTypes hT' hD'
                    intro A' hA'
                    rcases hxy with ⟨v', w', hc, ⟨a', hle, hPx⟩ | ⟨hq, -⟩⟩ | he
                    · obtain ⟨hv', hw'⟩ := hc hs
                      exact ⟨v', w', hv', hw', .inr ⟨⟨T'', hT'', rfl⟩, a',
                        hE.levelEquiv _ _ _ _ hle hA', hPx⟩⟩
                    · exact nomatch hs.symm.trans hq
                    · obtain ⟨ls₁, -, b₁, -, e₁, -, hls₁, -, -, -, -⟩ :=
                        decl.positionRel_inv_args hI (hv.params I hadm _) hPos
                      have hA₁ := (hE.isPer T''.name).left hPos.1
                      rw [e₁] at hA₁ hA' he
                      exact TermRel.computed_mono
                        (fun v w h => .inl ((Family.gfp_respects T''.name _ _
                          (hE.levelEquiv _ _ _ _ hA₁ hA') (v, w)).1 h))
                        ((FieldRel.univ rfl (hv.codataUnivRel_at hd hdecl hI hadm hs hT''
                          hls₁ hA₁)).of_validEqTerm
                          (Whnf.inst ..).computes he))
        (fun d p q ς ps' Ξ Θ B ψ hpos ts us hτ D' hD₀ hq _ hBP => ?_)
      have hD' := (Destructors.nestAt_eq_direct _ _).1 hD₀
      intro A' hA'
      rcases hob d p q ς ps' Ξ Θ B ψ hpos ts us hτ
          (fun hn => by rw [← hpos.recursionAt_index, hD'] at hn; cases hn) (fun _ _ => hq)
          (fun D'' hD'' => by
            rw [← hpos.recursionAt_index, hD'] at hD''
            cases hD''
            exact hBP)
          (fun _ hn => by rw [← hpos.nestAt_index, hD₀] at hn; cases hn)
          (fun _ hn => by rw [← hpos.nestAt_index, hD₀] at hn; cases hn) with
        he | ⟨D'', hD'', v', w', hc, hP'⟩ | ⟨_, hn, -⟩
      · have hBts := hBP ts.toSubst us.toSubst hτ
        obtain ⟨ls₁, -, b₁, -, e₁, -, hls₁, -, -, -, -⟩ :=
          decl.positionRel_inv_args hI (hv.params I hadm _) hBts
        obtain ⟨T'', hT'', rfl⟩ := hrec hT' hD'
        have hA₁ := (hE.isPer T''.name).left hBts.1
        rw [Destructors.Pos.obsSubstOf_def, e₁] at he
        rw [e₁] at hA₁ hA'
        exact TermRel.computed_mono
          (fun v w h => .inl ((Family.gfp_respects T''.name _ _
            (hE.levelEquiv _ _ _ _ hA₁ hA') (v, w)).1 h))
          ((FieldRel.univ rfl (hv.codataUnivRel_at hd hdecl hI hadm hs hT''
            hls₁ hA₁)).of_validEqTerm
              (Whnf.inst ..).computes he)
      · rw [← hpos.recursionAt_index, hD'] at hD''
        cases hD''
        obtain ⟨hv', hw'⟩ := hc hs
        rcases hP' with ⟨a', hle, hP'⟩ | ⟨hq, -⟩
        · exact ⟨v', w', hv', hw', .inr ⟨hrec hT' hD', a', hE.levelEquiv _ _ _ _ hle hA', hP'⟩⟩
        · exact nomatch hs.symm.trans hq
      · rw [← hpos.nestAt_index, hD₀] at hn
        cases hn
    have hrel := Family.gfp_coind hE.isPer hmono hZ hcons (hA T.name has) (a := (_, _))
      ⟨⟨T, hT, rfl⟩, a, hA T.name has, hvw⟩
    have hU' := levelRel_univ_iff.2
      (hv.codataUnivRel_at hd hdecl hI hadm hs hT (Level.ListEquiv.refl _)
        (hA T.name has))
    have hct : ∀ (r : Grade) (a : InstanceArgs 0 [] decl.scope) (ss : Terms 0 [])
        (Ss : States 0 []) (gs : DestructorBranches 0 []),
        Computesι sig ι (.corec r T.name qs ls ps a ss Ss gs)
          (.corec r T.name qs ls ps a ss Ss gs) :=
      fun _ _ _ _ _ => (Whnf.corec ..).computes
    refine ⟨(ValidEqTerm₀.univType hinst).isType,
      fun _ => ⟨_, _, _, _, hw a, hct _ _ _ _ _, hct _ _ _ _ _, .univ _ hU', hrel⟩,
      fun hp => (Computesι.not_computesToProp hd (hw a) hU' hp).elim⟩
  · rw [TypeDeclaration.AsMany.sort, TypeDeclaration.sortAt, Universe.substLevels, hs] at hinst
    obtain ⟨hS, -, hb⟩ := hv.desRelAt_premises hd hI hadm
      (leaf := fun B : BlockTruths => B.leaf) (fun Q _ _ => Q ())
      (fun B D _ _ h => BlockTruths.leaf_levelEquiv B D h)
      (fun B hB D C hC => funext fun t => funext fun u =>
        propext (BlockTruths.leaf_iff hE.keepsSupport hB hC t u))
    have hmono := hv.codataBlockTruthMono hd hI hadm
    let Z : BlockTruths := fun D' A _ => (∃ T' ∈ decl.codataTypes, T'.name = D') ∧
      ∃ a₁, decl.instanceRel sig ι I ρ D' (.inst D' qs ls ps a₁) A ∧ ∃ v w, P D' a₁ v w
    have hZ : Z.Respects (decl.instanceRel sig ι I ρ) := fun D' _ _ hbb _ =>
      and_congr_right fun _ => exists_congr fun _ => and_congr_left'
        ⟨fun h => (hE.isPer D').trans h hbb,
          fun h => (hE.isPer D').trans h ((hE.isPer D').symm hbb)⟩
    have hXr : Family.Respects (decl.instanceRel sig ι I ρ) (fun D b a =>
        Family.gfp (decl.instanceRel sig ι I ρ) (CodataType.blockTruthStep decl.codataTypes
          fun B => decl.desRelAt sig ι hI B.leaf) D b a ∨ Z D b a) :=
      fun D b b' hbb a => or_congr (Family.gfp_respects D b b' hbb a) (hZ D b b' hbb a)
    have hcons : ∀ D' b, decl.instanceRel sig ι I ρ D' b b → ∀ a, Z D' b a →
        CodataType.blockTruthStep decl.codataTypes (fun B => decl.desRelAt sig ι hI B.leaf)
          (fun D b a => Family.gfp (decl.instanceRel sig ι I ρ) (CodataType.blockTruthStep
            decl.codataTypes fun B => decl.desRelAt sig ι hI B.leaf) D b a ∨ Z D b a)
          D' b a := by
      rintro D' b - ⟨⟩ ⟨⟨T', hT', rfl⟩, a₁, hAb, v₀, w₀, hab⟩
      refine ⟨T', hT', rfl, ObsRel.truth_mono
        (fun o₁ o₂ => (hb _ hXr T' hT' _ _ hAb o₁ o₂).1) ?_⟩
      obtain ⟨a₂, r₁, r₂, ss₁, ss₂, Ss₁, Ss₂, gs₁, gs₂, has, rfl, rfl, hob⟩ :=
        pair_obs T' hT' a₁ v₀ w₀ hab
      have hDs := hv.destructorsAtClosedLevels hI hadm has
      have hDs₁ := hv.destructorsAtClosedLevels hI hadm
        ((decl.eqArgs_isPer hI (hv.params I hadm _)).left has)
      have hDS := DesRel.atLevels_of_substLevels hd (fun _ => Nest.map_rel₃
        (fun D' _ _ hB => BlockTruths.leaf_levelEquiv _ D' hB) _)
        (hS _ hXr T' hT' ls hI a₁ (hA T'.name has))
      have hS₁ := DesRel.of_obsRel hd (decl.sort_atLevels_closedValue hI).symm rfl
        (fun D _ _ h => (hE.isPer D).left h) (fun _ _ _ h => h.1)
        (hv.gfpTruthLeaf_fieldRel hd hdecl hT hI hadm hs)
        (fun _ _ _ h t u =>
          BlockTruths.leaf_respects hE.keepsSupport hE.isPer Family.gfp_respects h t u)
        (fun D _ _ h => BlockTruths.leaf_levelEquiv _ D h)
        (fun _ _ _ _ h A' hA' => .inl (h A' hA'))
        (hv.instanceRel_sort hd hdecl hI hadm) Lρ (T'.body I) (hDs T' hT')
        (Destructors.nestAt_all decl.names _) hDS
        (fun d p q ς ps' Ξ Θ B ψ hpos ts us hτ hr hcp _ _ =>
          have hN := (hpos.nestAt_index _).symm.trans hr
          have hbn := Term.blockName_eq_none_of_plain hN
          (hob d p q ς ps' Ξ Θ B ψ hpos ts us hτ (fun _ => hcp)
            (fun _ hD' => nomatch hbn.symm.trans hD') (fun _ hD' => nomatch hbn.symm.trans hD')
            (fun _ hN' => nomatch hN.symm.trans hN')
            (fun _ hN' => nomatch hN.symm.trans hN')).resolve_right
            fun h => by
              rcases h with ⟨_, hD', -⟩ | ⟨_, hN', -⟩
              · exact nomatch hbn.symm.trans hD'
              · exact nomatch hN.symm.trans hN')
        (fun d p q ς ps' Ξ Θ B ψ hpos ts us hτ νs hr _ hBs hNP hNP₁ =>
          have hN := (hpos.nestAt_index _).symm.trans hr
          have hbn : B.blockName decl.names = none := by
            cases hb : B.blockName decl.names with
            | none => rfl
            | some _ => exact nomatch hN.symm.trans ((Term.blockNest_eq_direct B).2 hb)
          (hob d p q ς ps' Ξ Θ B ψ hpos ts us hτ
            (fun _ hq => (hBs ts.toSubst us.toSubst hτ).computesToProp hq)
            (fun _ hD' => nomatch hbn.symm.trans hD') (fun _ hD' => nomatch hbn.symm.trans hD')
            (fun _ hN' => by cases Nest.inst.inj (hN.symm.trans hN'); exact hNP)
            (fun _ hN' => by
              cases Nest.inst.inj (hN.symm.trans hN')
              exact hNP₁ _ (hDs₁ T' hT'))).imp_right
            fun h => by
              rcases h with ⟨_, hD', -⟩ | ⟨_, hN', hF⟩
              · exact nomatch hbn.symm.trans hD'
              · cases Nest.inst.inj (hN.symm.trans hN')
                exact hF _ (fun D' _ _ h => BlockTruths.leaf_levelEquiv _ D' h)
                  fun D' A₁ A₂ x y hD' hPos hxy => by
                    obtain ⟨T'', hT'', rfl⟩ := TypeDeclaration.mem_names_of_codataTypes hT' hD'
                    intro A' hA'
                    rcases hxy with ⟨v', w', -, ⟨a', hle, hPx⟩ | ⟨-, he⟩⟩ | he
                    · exact .inr ⟨⟨T'', hT'', rfl⟩, a',
                        hE.levelEquiv _ _ _ _ hle hA', v', w', hPx⟩
                    all_goals
                      obtain ⟨ls₁, -, b₁, -, e₁, -, hls₁, -, -, -, -⟩ :=
                        decl.positionRel_inv_args hI (hv.params I hadm _) hPos
                      have hA₁ := (hE.isPer T''.name).left hPos.1
                      rw [e₁] at hA₁ hA' he
                      exact .inl ((Family.gfp_respects T''.name _ _
                        (hE.levelEquiv _ _ _ _ hA₁ hA') ()).1
                        ((FieldRel.prop (s := .prop) (hv.codataPropRel_at hd hdecl hI hadm hs
                          hT'' hls₁ hA₁)).of_validEqTerm
                          (Whnf.inst ..).computes he)))
        (fun d p q ς ps' Ξ Θ B ψ hpos ts us hτ D' hD₀ hq _ hBP => by
          have hD' := (Destructors.nestAt_eq_direct _ _).1 hD₀
          intro A' hA'
          have hBts := hBP ts.toSubst us.toSubst hτ
          obtain ⟨ls₁, -, b₁, -, e₁, -, hls₁, -, -, -, -⟩ :=
            decl.positionRel_inv_args hI (hv.params I hadm _) hBts
          have hA₁ := (hE.isPer D').left hBts.1
          rw [e₁] at hA₁ hA'
          have hlift : ∀ {t u}, ValidEqTerm₀ sig ι t u (.inst D' qs ls₁ ps b₁) →
              Family.gfp (decl.instanceRel sig ι I ρ) (CodataType.blockTruthStep
                decl.codataTypes fun B => decl.desRelAt sig ι hI B.leaf) D' A' () := by
            obtain ⟨T'', hT'', rfl⟩ := hrec hT' hD'
            exact fun he => (Family.gfp_respects T''.name _ _
              (hE.levelEquiv _ _ _ _ hA₁ hA') ()).1
              ((FieldRel.prop (s := .prop) (hv.codataPropRel_at hd hdecl hI hadm hs hT''
                hls₁ hA₁)).of_validEqTerm
                (Whnf.inst ..).computes he)
          rcases hob d p q ς ps' Ξ Θ B ψ hpos ts us hτ
              (fun hn => by rw [← hpos.recursionAt_index, hD'] at hn; cases hn)
              (fun _ _ => hq) (fun D'' hD'' => by
                rw [← hpos.recursionAt_index, hD'] at hD''
                cases hD''
                exact hBP)
              (fun _ hn => by rw [← hpos.nestAt_index, hD₀] at hn; cases hn)
              (fun _ hn => by rw [← hpos.nestAt_index, hD₀] at hn; cases hn) with
            he | ⟨D'', hD'', v', w', -, ⟨a', hle, hP'⟩ | ⟨-, he⟩⟩ | ⟨_, hn, -⟩
          · rw [Destructors.Pos.obsSubstOf_def, e₁] at he
            exact .inl (hlift he)
          · rw [← hpos.recursionAt_index, hD'] at hD''
            cases hD''
            have hT'' := hrec hT' hD'
            rw [Destructors.Pos.obsSubstOf_def, e₁] at hle
            exact .inr ⟨hT'', a', hE.levelEquiv _ _ _ _ hle hA', v', w',
              hP'⟩
          · rw [Destructors.Pos.obsSubstOf_def, e₁] at he
            exact .inl (hlift he)
          · rw [← hpos.nestAt_index, hD₀] at hn
            cases hn)
      have hSp := DesRel.isPer hd (levelRel_isPer_lt hd _) (fun i => Nest.map_rel₃
        (r := fun (x : NestLeaf) (_ _ : NestLeaf) => ∀ A, IsPer (x A))
        (fun _ _ => ⟨id, fun h _ => h⟩) _) hDS
      exact ⟨_, hSp.left hS₁⟩
    have htrue := Family.gfp_coind hE.isPer hmono hZ hcons (hA T.name has) (a := ())
      ⟨⟨T, hT, rfl⟩, a, hA T.name has, _, _, hvw⟩
    have hP' := levelRel_prop_iff.2
      (hv.codataPropRel_at hd hdecl hI hadm hs hT (Level.ListEquiv.refl _)
        (hA T.name has))
    refine ⟨(ValidEqTerm₀.propType hinst).isType, fun hn => absurd ⟨_, hw a, _, _, hP'⟩ hn,
      fun _ => ⟨_, fun _ _ => CodataType.blockTruth decl.codataTypes (decl.instanceRel sig ι I ρ)
          (fun B => decl.desRelAt sig ι hI B.leaf) T.name (.inst T.name qs ls ps a), hw a,
        .prop _ _ hP' fun _ _ => .rfl, htrue⟩⟩

/-- A term equal up to its levels to an instance is an instance of the same type, qualities and
grades, at equal levels and at arguments equal up to their levels. -/
theorem Term.LevelEquiv.inst_inv_right {k : Nat} {Γ Δ : Scope} {t : Term k Γ} {D : Name}
    {qs : List Quality} {ls : List (Level k)} {ps : List Grade} {a : InstanceArgs k Γ Δ}
    (h : Term.LevelEquiv t (.inst D qs ls ps a)) :
    ∃ (ls' : List (Level k)) (a' : InstanceArgs k Γ Δ), t = .inst D qs ls' ps a' ∧
      Level.ListEquiv ls' ls ∧ InstanceArgs.LevelEquiv a' a := by
  cases h
  exact ⟨_, _, rfl, ‹_›, ‹_›⟩

/-- Two instances equal up to their levels, whose last `n` parameters vary, have arguments that vary
equal up to their levels. -/
theorem Term.LevelEquiv.inst_varying {k : Nat} {Γ Δ Δ' : Scope} {n : Nat} {D D' : Name}
    {qs qs' : List Quality} {ls ls' : List (Level k)} {ps ps' : List Grade}
    {a : InstanceArgs k Γ (Δ.extend n)} {a' : InstanceArgs k Γ (Δ'.extend n)}
    (h : Term.LevelEquiv (.inst D qs ls ps a) (.inst D' qs' ls' ps' a')) :
    Args.LevelEquiv (a.varying n) (a'.varying n) := by
  obtain ⟨_, a'', e, -, ha⟩ := h.symm.inst_inv_right
  injection e with _ hΔ _ _ _ _ has
  cases Scope.extend_inj n hΔ
  cases eq_of_heq has
  exact (ha.symm.split n).2

theorem Destructors.Pos.obsSubstOf_corecAt {k' : Nat} {Γ Δ : Scope} {d : Name} {p q ς : Grade}
    {ps₁ : List Parameter} {ns : List Name} {ds : Destructors k' Δ ns} {Ξ : Scope}
    {Θ : Telescope k' Ξ ps₁} {B : Term k' (Ξ.extend ps₁.length)}
    {ψ : ResultOwnership Grade ps₁.length}
    (hpos : ds.Pos d p q ς Ξ Θ B ψ) (σ : Subst 0 [] Γ) (r : Grade) (D : Name) (qs : List Quality)
    (ls : List (Level 0)) (ps : List Grade) (as : InstanceArgs 0 Γ Δ) (Ss : States 0 Γ)
    (gs : DestructorBranches 0 Γ) {ps' : List Parameter} (ss : Args 0 [] ps')
    (hΔ : ∀ {a} (x : Var Δ a), ((as.rename (Ren.weakenN ps'.length)).toSubst x).subst
        (Subst.liftN a.params.length (Subst.append σ ss.toSubst)) = (as.subst σ).toSubst x) :
    ∀ {a} (x : Var Ξ a),
      (hpos.obsSubstOf D qs ls ps (as.rename (Ren.weakenN ps'.length))
        (Term.corecAt r D qs ls ps as Ss gs ps') x).subst
        (Subst.liftN a.params.length (Subst.append σ ss.toSubst)) =
      hpos.obsSubstOf D qs ls ps (as.subst σ)
        (Term.corec r D qs ls ps (as.subst σ) ss.terms (Ss.subst σ) (gs.subst σ)) x :=
  hpos.obsSubst_subst (Subst.append σ ss.toSubst) (fun d' ps'' => by
    rw [Term.observation_subst, Term.corecAt_subst_append,
      InstanceArgs.subst_rename_of (α := Ren.weakenN ps'.length) (θ' := σ)
        (fun y => Subst.append_weakenN σ ss.toSubst y)])
    hΔ

theorem InstanceArgs.toSubst_rename_subst_append {Γ Δ : Scope} (σ : Subst 0 [] Γ)
    (as : InstanceArgs 0 Γ Δ) {ps' : List Parameter} (ss : Args 0 [] ps') {a : Scope.Entry}
    (x : Var Δ a) :
    ((as.rename (Ren.weakenN ps'.length)).toSubst x).subst
        (Subst.liftN a.params.length (Subst.append σ ss.toSubst)) = (as.subst σ).toSubst x := by
  rw [InstanceArgs.toSubst_subst,
    InstanceArgs.subst_rename_of (α := Ren.weakenN ps'.length) (θ' := σ)
      (fun y => Subst.append_weakenN σ ss.toSubst y)]

/-- An observation of a corecursor steps to the resumption of the branch of its destructor, when the
block records the result of the destructor in a universe at the instance of the corecursor. -/
theorem Red.beta_corec (hd : sig.Distinct) {Γ : Scope} {decl : TypeDeclaration}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h₀ : sig.HasCodataType T.name decl T) {qs : List Quality} {ls : List (Level 0)}
    {ps : List Grade} (hI : decl.AsMany qs ls ps)
    {a : InstanceArgs 0 [] decl.scope} {r : Grade}
    {Ss : States 0 Γ} {gs : DestructorBranches 0 Γ} {h' i : Nat} {d : Name}
    (hi : decl.codataCases[i]? = some (h', T, d)) {p q ς : Grade} {ps₁ : List Parameter} {Ξ : Scope}
    {Θ : Telescope decl.levels Ξ ps₁} {B : Term decl.levels (Ξ.extend ps₁.length)}
    {ψ : ResultOwnership Grade ps₁.length} (hpos : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ)
    (hκ : hpos.sort.quality = .type)
    {ps' : List Parameter}
    {g : Term 0 (((Γ.extend decl.varyingParams.length).extend ps'.length).extend ps₁.length)}
    (hg : gs.get i = some ⟨decl.varyingParams.length, ps'.length, ps₁.length, g⟩)
    (σ : Subst 0 [] Γ) (ss : Args 0 [] ps') (ts : Args 0 [] ps₁) {Δ' : Scope} {D' : Name}
    {qs' : List Quality} {ls' : List (Level 0)} {ps'' : List Grade} {as' : InstanceArgs 0 [] Δ'}
    {w : Term 0 []}
    (hw : Term.Resumed (sig.interpret ι) decl.names r qs ls ps
      hI.sort
      (ψ.constant.getD .unrestrictedUnrestricted) (Ss.subst σ) (gs.subst σ)
      ((B.blockNest decl.names).map .corec)
      ((B.substLevels hI.levelSubst).subst (Subst.append
        (hpos.obsSubstOf T.name qs ls ps a
          (.corec r T.name qs ls ps a ss.terms (Ss.subst σ) (gs.subst σ)))
        ts.toSubst))
      (g.subst (Subst.append (Subst.append (Subst.append σ
        (a.varying decl.varying).toSubst) ss.toSubst) ts.toSubst)) w) :
    Red (sig.interpret ι)
      (.obs D' qs' ls' ps'' as' (.corec r T.name qs ls ps a ss.terms (Ss.subst σ)
        (gs.subst σ)) d ts.terms) w := by
  rw [← hpos.resultNest decl.names (hd.destructors_nodup h₀),
    ← hpos.resultConstant (hd.destructors_nodup h₀)] at hw
  refine .beta (List.mem_map_of_mem (f := Entry.interpret ι) h₀.1) hi rfl hI
    (DestructorBranches.get_subst σ hg) ?_ hpos ?_
    (hpos.resultSort (hd.destructors_nodup h₀)) hκ hw
  · rw [InstanceArgs.varyingTerms_varyingParams]
    exact Term.instantiateTerms₃_subst_append σ g _ ss ts
  · rw [Term.instantiateTerms_terms, Term.instantiate_eq_subst, Term.subst_append]

theorem Term.branchResult_corecAt {Γ : Scope} {decl : TypeDeclaration}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} {hI : decl.AsMany qs ls ps}
    {as : InstanceArgs 0 Γ decl.scope} {r : Grade} {Ss : States 0 Γ} {gs : DestructorBranches 0 Γ}
    {d : Name} {p q ς : Grade} {ps₁ : List Parameter} {Ξ : Scope} {Θ : Telescope decl.levels Ξ ps₁}
    {B : Term decl.levels (Ξ.extend ps₁.length)} {ψ : ResultOwnership Grade ps₁.length}
    (hpos : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ) (κ : Universe 0) (χ : Grade)
    (σ : Subst 0 [] Γ) {ps' : List Parameter} (ss : Args 0 [] ps') (ts : Args 0 [] ps₁) :
    (Term.branchResult decl.names B κ r χ
        ((Ss.rename (Ren.weakenN ps'.length)).rename (Ren.weakenN ps₁.length))
        ((B.substLevels hI.levelSubst).subst (Subst.liftN _
          (hpos.obsSubstOf T.name qs ls ps (as.rename (Ren.weakenN ps'.length))
            (Term.corecAt r T.name qs ls ps as Ss gs ps'))))).subst
      (Subst.append (Subst.append σ ss.toSubst) ts.toSubst) =
    Term.branchResult decl.names B κ r χ (Ss.subst σ)
      ((B.substLevels hI.levelSubst).subst (Subst.append
        (hpos.obsSubstOf T.name qs ls ps (as.subst σ)
          (Term.corec r T.name qs ls ps (as.subst σ) ss.terms (Ss.subst σ) (gs.subst σ)))
        ts.toSubst)) := by
  have hc := fun (a : Scope.Entry) (x : Var Ξ a) =>
    hpos.obsSubstOf_corecAt σ r T.name qs ls ps as Ss gs ss
      (InstanceArgs.toSubst_rename_subst_append σ as ss) x
  have hS : ((Ss.rename (Ren.weakenN ps'.length)).rename (Ren.weakenN ps₁.length)).subst
      (Subst.append (Subst.append σ ss.toSubst) ts.toSubst) = Ss.subst σ := by
    rw [States.subst_rename_of (α := Ren.weakenN ps₁.length)
        (θ' := Subst.append σ ss.toSubst) (fun y => Subst.append_weakenN _ ts.toSubst y),
      States.subst_rename_of (α := Ren.weakenN ps'.length) (θ' := σ)
        (fun y => Subst.append_weakenN σ ss.toSubst y)]
  rw [Term.branchResult_subst _ _ _ _ _ _ _
      (Term.instancesAt_subst _ (Term.instancesAt_substLevels _ (Term.instancesAt_blockNest _ _))),
    hS, ← Term.subst_append,
    Term.subst_subst_of (Subst.liftN_subst_of _ (fun x => hc _ x)), Term.subst_append]

theorem ValidEqTerm₀.corecBranch {Γ : Scope} {ctx : Context 0 Γ} {decl : TypeDeclaration}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} {hI : decl.AsMany qs ls ps}
    {as : InstanceArgs 0 Γ decl.scope} {r : Grade} {Ss : States 0 Γ} {gs : DestructorBranches 0 Γ}
    {ps' : List Parameter} {S : Telescope 0 Γ ps'} {d : Name} {p q ς : Grade}
    {ps₁ : List Parameter} {Ξ : Scope} {Θ : Telescope decl.levels Ξ ps₁}
    {B : Term decl.levels (Ξ.extend ps₁.length)} {ψ : ResultOwnership Grade ps₁.length}
    (hpos : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ)
    {g₁ g₂ : Term 0 ((Γ.extend ps'.length).extend ps₁.length)}
    (hgv : ValidEqTermΓ sig ι ((ctx.append S).append ((Θ.substLevels hI.levelSubst).subst
      (hpos.obsSubstOf T.name qs ls ps (as.rename (Ren.weakenN ps'.length))
        (Term.corecAt r T.name qs ls ps as Ss gs ps'))))
      g₁ g₂
      (Term.branchResult decl.names B
        hI.sort r
        (ψ.constant.getD .unrestrictedUnrestricted)
        ((Ss.rename (Ren.weakenN ps'.length)).rename (Ren.weakenN ps₁.length))
        ((B.substLevels hI.levelSubst).subst (Subst.liftN _
          (hpos.obsSubstOf T.name qs ls ps (as.rename (Ren.weakenN ps'.length))
            (Term.corecAt r T.name qs ls ps as Ss gs ps'))))))
    {σ₁ σ₂ : Subst 0 [] Γ} (hσ : EqSubst sig ι ctx σ₁ σ₂) {ss₁ ss₂ : Args 0 [] ps'}
    (hss : EqSubst sig ι (Context.empty.append (S.subst σ₁)) ss₁.toSubst ss₂.toSubst)
    {ts us : Args 0 [] ps₁}
    (hts : EqSubst sig ι (Context.empty.append ((Θ.substLevels hI.levelSubst).subst
      (hpos.obsSubstOf T.name qs ls ps (as.subst σ₁)
        (Term.corec r T.name qs ls ps (as.subst σ₁) ss₁.terms (Ss.subst σ₁) (gs.subst σ₁)))))
      ts.toSubst us.toSubst) :
    ValidEqTerm₀ sig ι (g₁.subst (Subst.append (Subst.append σ₁ ss₁.toSubst) ts.toSubst))
      (g₂.subst (Subst.append (Subst.append σ₂ ss₂.toSubst) us.toSubst))
      (Term.branchResult decl.names B
        hI.sort r
        (ψ.constant.getD .unrestrictedUnrestricted) (Ss.subst σ₁)
        ((B.substLevels hI.levelSubst).subst (Subst.append
          (hpos.obsSubstOf T.name qs ls ps (as.subst σ₁)
            (Term.corec r T.name qs ls ps (as.subst σ₁) ss₁.terms (Ss.subst σ₁) (gs.subst σ₁)))
          ts.toSubst))) := by
  have scope_at_state := fun (a : Scope.Entry) (x : Var Ξ a) =>
    hpos.obsSubstOf_corecAt σ₁ r T.name qs ls ps as Ss gs ss₁
      (InstanceArgs.toSubst_rename_subst_append σ₁ as ss₁) x
  have hstate : EqSubst sig ι (ctx.append S) (Subst.append σ₁ ss₁.toSubst)
      (Subst.append σ₂ ss₂.toSubst) :=
    (EqSubst.append_append_iff ctx S _ _ _ _).2 ⟨hσ, hss⟩
  have hτ := (EqSubst.append_append_iff (ctx.append S) _ _ _ _ _).2
    ⟨hstate, by rw [Telescope.subst_subst_of (fun x => scope_at_state _ x)]; exact hts⟩
  have hb := hgv.2 _ _ hτ
  rw [Term.branchResult_corecAt] at hb
  exact hb

/-! ### Branches at the Arguments that Vary

A branch of a corecursor binds the arguments that vary of the instance that it observes, after the
scope of the corecursor: the states and the branches renamed above them, and the instance arguments
whose last ones are these variables, substituted by the arguments, are those of the corecursor with
the arguments that vary of the instance. -/

theorem States.subst_rename_weakenN_append {Γ : Scope} (σ : Subst 0 [] Γ) {ps : List Parameter}
    (bs : Args 0 [] ps) (Ss : States 0 Γ) :
    (Ss.rename (Ren.weakenN ps.length)).subst (Subst.append σ bs.toSubst) = Ss.subst σ :=
  States.subst_rename_of (α := Ren.weakenN _) (θ' := σ)
    (fun y => Subst.append_weakenN σ bs.toSubst y) _

theorem DestructorBranches.subst_rename_weakenN_append {Γ : Scope} (σ : Subst 0 [] Γ)
    {ps : List Parameter} (bs : Args 0 [] ps) (gs : DestructorBranches 0 Γ) :
    (gs.rename (Ren.weakenN ps.length)).subst (Subst.append σ bs.toSubst) = gs.subst σ :=
  DestructorBranches.subst_rename_of (α := Ren.weakenN _) (θ' := σ)
    (fun y => Subst.append_weakenN σ bs.toSubst y) _

/-- The closed instance arguments `a` of an observed corecursor are equal up to their levels to the
uniform arguments `a'` of the corecursor followed by the arguments that vary of `a`, when the
uniform arguments of `a` are equal to those of `a'` up to their levels; so are the substitutions of
the scope of the observation. -/
theorem Destructors.Pos.obsSubstOf_corec_withVarying {decl : TypeDeclaration}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} {hqp : Instance.AsMany decl.sorts decl.grades qs ps}
    {d : Name} {p q ς : Grade} {ps₁ : List Parameter} {Ξ : Scope}
    {Θ : Telescope decl.levels Ξ ps₁} {B : Term decl.levels (Ξ.extend ps₁.length)}
    {ψ : ResultOwnership Grade ps₁.length} (hpos : (T.body hqp.inst).Pos d p q ς Ξ Θ B ψ)
    (r : Grade) {a a' : InstanceArgs 0 [] decl.scope}
    (hu : InstanceArgs.LevelEquiv (a.uniform decl.varying) (a'.uniform decl.varying))
    (ts : Terms 0 []) (Ss : States 0 []) (gs : DestructorBranches 0 []) :
    Subst.LevelEquiv
      (hpos.obsSubstOf T.name qs ls ps a (.corec r T.name qs ls ps a ts Ss gs))
      (hpos.obsSubstOf T.name qs ls ps
        ((a'.uniform decl.varying).withVarying (a.varying decl.varying))
        (.corec r T.name qs ls ps ((a'.uniform decl.varying).withVarying (a.varying decl.varying))
          ts Ss gs)) := by
  have hAa : InstanceArgs.LevelEquiv
      ((a'.uniform decl.varying).withVarying (a.varying decl.varying)) a := by
    have h := hu.symm.withVarying (Args.LevelEquiv.refl (a.varying decl.varying))
    rwa [InstanceArgs.withVarying_split] at h
  have ho : ∀ d' ps₂, Term.LevelEquiv
      ((Term.corec r T.name qs ls ps a ts Ss gs).observation T.name qs ls ps a d' ps₂)
      ((Term.corec r T.name qs ls ps
        ((a'.uniform decl.varying).withVarying (a.varying decl.varying)) ts Ss gs).observation
        T.name qs ls ps ((a'.uniform decl.varying).withVarying (a.varying decl.varying)) d' ps₂) :=
    fun _ _ => .obs _ _ _ _ (Level.ListEquiv.refl _) (hAa.symm.rename _)
      ((Term.LevelEquiv.corec _ _ _ _ (Level.ListEquiv.refl _) hAa.symm
        (Terms.LevelEquiv.refl _) (States.LevelEquiv.refl _)
        (DestructorBranches.LevelEquiv.refl _)).rename _) (Terms.LevelEquiv.refl _)
  rw [Destructors.Pos.obsSubstOf_def, Destructors.Pos.obsSubstOf_def]
  exact fun {_} => hpos.obsSubst_levelEquiv ho hAa.symm.toSubst

/-- The premise of `(corec_≡)` on the branches `gs₁` and `gs₂` of two corecursors, in the meaning at
levels without variables. -/
def CorecBranchesEqValid (sig : Signature) (ι : Interpretation) {Γ : Scope} (ctx : Context 0 Γ)
    (decl : TypeDeclaration) (qs : List Quality) (ls : List (Level 0)) (ps : List Grade)
    (hI : decl.AsMany qs ls ps)
    (as : InstanceArgs 0 Γ decl.scope) (r : Grade) (Ss : States 0 Γ)
    (gs₁ gs₂ : DestructorBranches 0 Γ) : Prop :=
  (∀ (c : decl.CodataCase hI.inst) (ps'' : List Parameter)
    (S' : Telescope 0 (Γ.extend decl.varyingParams.length) ps''),
    Ss.get c.j = some ⟨decl.varyingParams.length, ps'', S'⟩ →
    ∃ g₁ g₂, gs₁.get c.i = some ⟨decl.varyingParams.length, ps''.length, c.ps₁.length, g₁⟩ ∧
      gs₂.get c.i = some ⟨decl.varyingParams.length, ps''.length, c.ps₁.length, g₂⟩) ∧
  ∀ (c : decl.CodataCase hI.inst) (ps'' : List Parameter)
    (S' : Telescope 0 (Γ.extend decl.varyingParams.length) ps'')
    (g₁ g₂ : Term 0 (((Γ.extend decl.varyingParams.length).extend ps''.length).extend
      c.ps₁.length)),
    Ss.get c.j = some ⟨decl.varyingParams.length, ps'', S'⟩ →
    gs₁.get c.i = some ⟨decl.varyingParams.length, ps''.length, c.ps₁.length, g₁⟩ →
    gs₂.get c.i = some ⟨decl.varyingParams.length, ps''.length, c.ps₁.length, g₂⟩ →
    ValidEqTermΓ sig ι (hI.corecContext ctx c r as Ss gs₁ S')
      g₁ g₂
      (hI.corecType c r as Ss gs₁ ps'')

/-- The premise of `(corec)` and of `(β)` on the branches of a corecursor, in the meaning at levels
without variables. -/
def CorecBranchesValid (sig : Signature) (ι : Interpretation) {Γ : Scope} (ctx : Context 0 Γ)
    (decl : TypeDeclaration) (qs : List Quality) (ls : List (Level 0)) (ps : List Grade)
    (hI : decl.AsMany qs ls ps)
    (as : InstanceArgs 0 Γ decl.scope) (r : Grade) (Ss : States 0 Γ) (gs : DestructorBranches 0 Γ) :
    Prop :=
  CorecBranchesEqValid sig ι ctx decl qs ls ps hI as r Ss gs gs

/-! ## Extensionality of the Codata Types

Two terms of an instance of a codata type whose observations are equal, destructor by destructor,
are equal, since the equality of the destructors relates their observations, as it relates those of
two canonical terms, and then the observations of the canonical terms they compute to, which compute
as theirs.
On a proposition, the observations of the first term, related to themselves, make it true. -/

/-- The pairs of observations that the relation `S` of the destructors relates are those that
compute alike by each destructor whose result is not a proposition.
When a destructor is recursive, the equality of the destructors in the sort `κ` gives its sort, that
of its block, to be a universe when the quality `s` is not that of the propositions. -/
theorem DesRel.obsEquiv (hd : sig.Distinct) {n : Nat} {s : Quality} {κ : Universe 0}
    (hsκ : s = .prop ∨ κ.quality = .type) {E Pos : IndexRel (Term 0 [])} :
    {rs : Nat → Nest NestLeaf} → {Γ : Scope} → {ns : List Name} → {ds : Destructors 0 Γ ns} →
      {θ : Subst 0 [] Γ} → {S : ObsRel} → {rs' : Nat → Nest Name} → {nested : Nat → Bool} →
      ((∀ i, rs i = .plain) ∨ ValidEqDestructors₀ sig ι κ E Pos rs' nested ds θ θ ∧
        ∃ R : Name → NestLeaf, ∀ i, rs i = (rs' i).map R) →
      (∀ i Y, rs i = .direct Y → ∀ A {a a' b b' : Term 0 []},
        (s = .prop ∨ ((∀ w, Computesι sig ι a w ↔ Computesι sig ι a' w) ∧
          ∀ w, Computesι sig ι b w ↔ Computesι sig ι b' w)) → (Y A a b ↔ Y A a' b')) →
      DesRel sig ι n (fun m _ => levelRel sig ι m) s rs ds @θ S →
      {f₁ f₂ o₁ o₂ : Observations} → S f₁ f₂ → ObsEquiv sig ι s ds f₁ o₁ →
      ObsEquiv sig ι s ds f₂ o₂ → S o₁ o₂
  | _, _, _, .nil, _, _, _, _, _, _, h, _, _, _, _, _, _, _ => by
    cases h
    trivial
  | rs, _, _, .cons (d := d) (ps := ps) p q ς Θ κs B κ_B ψ ds, θ, _, rs', nst, hm, hRF, h,
      f₁, f₂, o₁, o₂, hS, hf₁, hf₂ => by
    have hRF' : ∀ i Y, rs (i + 1) = .direct Y → ∀ A {a a' b b' : Term 0 []},
        (s = .prop ∨ ((∀ w, Computesι sig ι a w ↔ Computesι sig ι a' w) ∧
          ∀ w, Computesι sig ι b w ↔ Computesι sig ι b' w)) → (Y A a b ↔ Y A a' b') :=
      fun i => hRF (i + 1)
    have ih := levelRel_isPer_lt (ι := ι) hd n
    cases h with
    | @cons _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SΘ hΘ F hB hF hκ hBresp G hG hresp =>
      obtain ⟨hA, hGf⟩ := hS
      have hc : ∀ {f o : Observations},
          ObsEquiv sig ι s (.cons (d := d) p q ς Θ κs B κ_B ψ ds) f o →
          κ_B.quality = .prop ∨
            ∀ τ w, Computesι sig ι ((f d ps).subst τ) w ↔ Computesι sig ι ((o d ps).subst τ) w :=
        fun hf => hf.head hκ (by cases κ_B.quality <;> simp)
      have hSp := TelRel.isPer hd ih (fun _ => .plain) hΘ
      have hFv : ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms →
          ∃ v, FieldRel sig ι n (fun m _ => levelRel sig ι m) κ_B.quality v (F ts.terms) :=
        fun ts hts =>
          have ⟨v, hv⟩ := hB ts hts
          ⟨v, hF ts hts v hv⟩
      have hEp := AbstractionRel.isPer hSp (fun ts hts =>
        have ⟨_, hv⟩ := hFv ts hts
        FieldRel.isPer hd ih hv) hBresp
      have hA' : AbstractionRel SΘ F (o₁ d ps) (o₂ d ps) :=
        (AbstractionRel.congr_computes hSp hFv (by
          rcases hc hf₁ with h₁ | h₁
          · exact .inl h₁
          rcases hc hf₂ with h₂ | h₂
          · exact .inl h₂
          exact .inr ⟨h₁, h₂⟩)).1 hA
      have hff : AbstractionRel SΘ F (f₁ d ps) (f₁ d ps) := hEp.left hA
      have hfo : AbstractionRel SΘ F (f₁ d ps) (o₁ d ps) :=
        (AbstractionRel.congr_computes hSp hFv (by
          rcases hc hf₁ with h₁ | h₁
          · exact .inl h₁
          exact .inr ⟨fun _ _ => .rfl, h₁⟩)).1 hff
      have hT := TelRel.eqSubst_iff_plain hd hΘ
      have hcond : ∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append (Θ.subst θ)) τ₁ τ₂ →
          ValidEqTerm₀ sig ι ((f₁ d ps).subst τ₁) ((f₁ d ps).subst τ₂)
            (B.subst (Subst.append θ τ₁)) := fun τ₁ τ₂ hτ => by
        obtain ⟨ts, rfl⟩ := Subst.exists_args ps @τ₁
        obtain ⟨us, rfl⟩ := Subst.exists_args ps @τ₂
        have hts := (hT ts us).2 hτ
        have htt := hSp.left hts
        obtain ⟨v, hv⟩ := hB ts htt
        exact (hF ts htt v hv).validEqTerm hd hv (hff ts us hts)
      refine ⟨hA', (hresp _ _ hfo o₁ o₂).1
        (DesRel.obsEquiv hd hsκ (E := E) (Pos := Pos)
          (rs' := fun i => rs' (i + 1)) (nested := fun i => nst (i + 1)) ?_ hRF' (hG _ hff) hGf
          hf₁.tail hf₂.tail)⟩
      rcases hm with hm | ⟨hm, R, hR⟩
      · exact .inl fun i => hm (i + 1)
      refine .inr ⟨?_, R, fun i => hR (i + 1)⟩
      obtain ⟨-, hm⟩ := hm.cons_inv
      split at hm
      · exact hm.2 _ _ hcond
      · exact hm.2.2 _ _
      · exact hm.2.2 _ _
    | @recursive _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SΘ Y hrs hΘ F hF hBresp G hG =>
      obtain ⟨hA, hGf⟩ := hS
      rcases hm with hm | ⟨hm, R, hR⟩
      · rw [hm 0] at hrs
        cases hrs
      obtain ⟨-, hm⟩ := hm.cons_inv
      split at hm
      · rename_i hr'
        simp [hR 0, hr', Nest.map] at hrs
      rotate_left
      · rename_i hr'
        simp [hR 0, hr', Nest.map] at hrs
      obtain ⟨hκ, -, hds⟩ := hm
      have hc : ∀ {f o : Observations},
          ObsEquiv sig ι s (.cons (d := d) p q ς Θ κs B κ_B ψ ds) f o →
          s = .prop ∨
            ∀ τ w, Computesι sig ι ((f d ps).subst τ) w ↔ Computesι sig ι ((o d ps).subst τ) w :=
        fun hf => hf.head id (by rw [hκ]; exact hsκ)
      have hSp := TelRel.isPer hd ih (fun _ => .plain) hΘ
      refine ⟨fun ts us hts => (hF ts (hSp.left hts) _ _).2 ((hRF 0 Y hrs _ ?_).1
          ((hF ts (hSp.left hts) _ _).1 (hA ts us hts))),
        DesRel.obsEquiv hd hsκ (.inr ⟨hds (o₁ d ps) (o₁ d ps), R, fun i => hR (i + 1)⟩) hRF'
          (hG (o₁ d ps)) hGf hf₁.tail hf₂.tail⟩
      rcases hc hf₁ with h₁ | h₁
      · exact .inl h₁
      rcases hc hf₂ with h₂ | h₂
      · exact .inl h₂
      exact .inr ⟨h₁ _, h₂ _⟩
    | @nested _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SΘ νs hrs hΘ F hF hBresp G hG =>
      obtain ⟨hA, hGf⟩ := hS
      rcases hm with hm | ⟨hm, R, hR⟩
      · rw [hm 0] at hrs
        cases hrs
      obtain ⟨-, hm⟩ := hm.cons_inv
      split at hm
      · rename_i hr'
        simp [hR 0, hr', Nest.map] at hrs
      · rename_i hr'
        simp [hR 0, hr', Nest.map] at hrs
      obtain ⟨-, hBn, hds⟩ := hm
      have hSp := TelRel.isPer hd ih (fun _ => .plain) hΘ
      have hT := TelRel.eqSubst_iff_plain hd hΘ
      refine ⟨fun ts us hts => ?_, DesRel.obsEquiv hd hsκ
        (.inr ⟨hds (o₁ d ps) (o₁ d ps), R, fun i => hR (i + 1)⟩) hRF' (hG (o₁ d ps)) hGf
        hf₁.tail hf₂.tail⟩
      have htt := hSp.left hts
      refine (NestRel.congr_computes_inst hd (hrs ▸ hF ts htt)
        (fun v hv => ⟨_, ((hBn _ _ ((hT ts ts).1 htt)).2.2.computes_isTypeOfSort hd).1 v hv⟩)
        ?_).1 (hA ts us hts)
      rcases hf₁.head_or with h₁ | h₁ | h₁
      · exact .inl h₁
      · exact .inr (.inl h₁)
      rcases hf₂.head_or with h₂ | h₂ | h₂
      · exact .inl h₂
      · exact .inr (.inl h₂)
      exact .inr (.inr ⟨h₁ _, h₂ _⟩)

/-- A leaf of a block family relates alike terms that compute alike. -/
theorem BlockFamily.leaf_congr_computes {X : BlockFamily} {D : Name} {A a a' b b' : Term 0 []}
    (ha : ∀ w, Computesι sig ι a w ↔ Computesι sig ι a' w)
    (hb : ∀ w, Computesι sig ι b w ↔ Computesι sig ι b' w) :
    X.leaf sig ι D A a b ↔ X.leaf sig ι D A a' b' :=
  ⟨fun h A' hA' => have ⟨v, w, hv, hw, h'⟩ := h A' hA'; ⟨v, w, (ha v).1 hv, (hb w).1 hw, h'⟩,
    fun h A' hA' => have ⟨v, w, hv, hw, h'⟩ := h A' hA'; ⟨v, w, (ha v).2 hv, (hb w).2 hw, h'⟩⟩

theorem ValidEqTerm₀.computes_canonical (hd : sig.Distinct) {j g k : Nat} {Δ : Scope}
    {Ts : List (CodataType j g k Δ)} {E : IndexRel (Term 0 [])}
    {S : BlockFamily → CodataType j g k Δ → Term 0 [] → ObsRel}
    (hmono : Family.Mono E (CodataType.blockStep sig Ts S)) (hn : (Ts.map (·.name)).Nodup)
    {T : CodataType j g k Δ} (hT : T ∈ Ts) {A t u : Term 0 []} (hE : E T.name A A) {n : Nat}
    (hA : Computesι sig ι A A)
    (hU : (levelRel sig ι n).univ A (CodataType.blockRel sig Ts E S T.name A))
    (ht : ValidEqTerm₀ sig ι t u A) :
    ∃ w o, Computesι sig ι t w ∧ w.CanonicalObservations sig T.name o := by
  have hnp := Computesι.not_computesToProp hd hA hU
  obtain ⟨v, w₁, w₂, R, hv, hw₁, -, hR, hrel⟩ := ht.2.1 hnp
  cases Computesι.det hd hA hv
  have hrel' := (HasEq.unique hd hR (.univ _ hU) w₁ w₂).1 hrel
  obtain ⟨o₁, -, hc₁, -, -⟩ := CodataType.blockRel_unfold hmono hn hT hE hrel'
  exact ⟨w₁, o₁, hw₁, hc₁⟩

/-- The closed case of `(η_d)`. -/
theorem ValidEqTerm₀.etaObs (hd : sig.Distinct) {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) (hv : ValidTypeDeclaration sig ι decl) {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} (hI : decl.AsMany qs ls ps)
    (hadm : decl.constraint hI.inst)
    {as a₂ : InstanceArgs 0 [] decl.scope}
    (has : EqSubst sig ι hI.params
      as.toSubst as.toSubst) {t u : Term 0 []}
    (ht : ValidTerm₀ sig ι t (.inst D qs ls ps as)) (hu : ValidTerm₀ sig ι u (.inst D qs ls ps as))
    (hobs : ∀ (d : Name) (p q ς : Grade) (ps' : List Parameter) (Ξ : Scope)
      (Θ : Telescope decl.levels Ξ ps') (B : Term decl.levels (Ξ.extend ps'.length))
      (ψ : ResultOwnership Grade ps'.length) (hpos : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ)
      (ts us : Args 0 [] ps'),
      EqSubst sig ι (Context.empty.append ((Θ.substLevels hI.levelSubst).subst
        (hpos.obsSubstOf D qs ls ps as t))) ts.toSubst us.toSubst →
      ValidEqTerm₀ sig ι (.obs D qs ls ps as t d ts.terms) (.obs D qs ls ps a₂ u d us.terms)
        ((B.substLevels hI.levelSubst).subst (Subst.append
          (hpos.obsSubstOf D qs ls ps as t) ts.toSubst))) :
    ValidEqTerm₀ sig ι t u (.inst D qs ls ps as) := by
  have hinst : Computesι sig ι (.inst D qs ls ps as) (.inst D qs ls ps as) :=
    (Whnf.inst ..).computes
  let L := hI.levelSubst
  let ρ : Fin decl.levels → Nat := fun i => (L i).closedValue
  let Lρ : Fin decl.levels → Level 0 := fun i => .ofNat (ρ i)
  let I : Instance decl.sorts decl.grades := hI.inst
  have hDs := hv.destructorsAtClosedLevels hI hadm has
  have obs_atLevels : ∀ (d : Name) (p q ς : Grade) (ps' : List Parameter) (Ξ : Scope)
      (Θ : Telescope decl.levels Ξ ps') (B : Term decl.levels (Ξ.extend ps'.length))
      (ψ : ResultOwnership Grade ps'.length) (hpos : (T.body I).Pos d p q ς Ξ Θ B ψ)
      (ts us : Args 0 [] ps'),
      EqSubst sig ι (Context.empty.append ((Θ.substLevels Lρ).subst
        (hpos.obsSubstOf D qs ls ps as t))) ts.toSubst us.toSubst →
      ValidEqTerm₀ sig ι (((t.observation D qs ls ps as) d ps').subst ts.toSubst)
        (((u.observation D qs ls ps a₂) d ps').subst us.toSubst)
        ((B.substLevels Lρ).subst (Subst.append
          (hpos.obsSubstOf D qs ls ps as t) ts.toSubst)) :=
      fun d p q ς ps' Ξ Θ B ψ hpos ts us hτ => by
    rw [Term.observation_subst_args, Term.observation_subst_args]
    have hτ' := (EqSubst.substLevels_iff_atLevels L Θ (Subst.LevelEquiv.refl _)).2 hτ
    exact (hobs d p q ς ps' Ξ Θ B ψ hpos ts us hτ').levelEquiv (Term.LevelEquiv.refl _)
      (Term.LevelEquiv.refl _) (Term.closedValues_levelEquiv L B (Subst.LevelEquiv.refl _))
  have hn := TypeDeclaration.codataTypes_nodup (hd.nodup h.1)
  have hE := decl.instanceRel_indexData (sig := sig) (ι := ι) hI (hv.params I hadm _)
  have hA : ∀ D', decl.instanceRel sig ι I ρ D' (.inst D' qs ls ps as) (.inst D' qs ls ps as) :=
    fun D' => (hE.isPer D').left (decl.instanceRel_inst hI D' has)
  have hlev : ∀ {s : Quality} {rs : Nat → Nest NestLeaf} {S : ObsRel},
      (∀ i, Nest.Rel (fun x y => ∀ B B', Term.LevelEquiv B B' → x B = y B') (rs i) (rs i)) →
      DesRel sig ι (decl.sortAt I L).level.closedValue (fun m _ => levelRel sig ι m) s rs
        ((T.body I).substLevels L) as.toSubst S →
      DesRel sig ι ((decl.sort I).atLevels ρ).level.closedValue (fun m _ => levelRel sig ι m) s
        rs ((T.body I).atLevels ρ) as.toSubst S := fun hrs hS =>
          decl.sort_atLevels_closedValue hI ▸ DesRel.atLevels_of_substLevels hd hrs hS
  obtain ⟨hdecl, hT, rfl⟩ := h
  cases hs : (decl.sort I).quality
  · obtain ⟨hS, -, hb⟩ := hv.desRelAt_premises hd hI hadm
      (leaf := fun X : BlockFamily => X.leaf sig ι)
      (fun P => TermRel.computed sig ι fun v w => P (v, w))
      (fun X D _ _ h => BlockFamily.leaf_levelEquiv X D h)
      (fun X hX D B hB => funext fun t => funext fun u =>
        propext (BlockFamily.leaf_iff hE.keepsSupport hX hB t u))
    have hU := levelRel_univ_iff.2
      (hv.codataUnivRel_at hd hdecl hI hadm hs hT (Level.ListEquiv.refl _) (hA T.name))
    have hnp := Computesι.not_computesToProp hd hinst hU
    have hmono := hv.codataBlockMono hd hI hadm
    obtain ⟨w₁, o₁, hw₁, hc₁⟩ := ValidEqTerm₀.computes_canonical hd hmono hn hT (hA T.name)
      hinst hU ht
    obtain ⟨w₂, o₂, hw₂, hc₂⟩ := ValidEqTerm₀.computes_canonical hd hmono hn hT (hA T.name)
      hinst hU hu
    have hDS := hlev (fun _ => Nest.map_rel₃
      (fun D' _ _ hB => BlockFamily.leaf_levelEquiv _ D' hB) _)
      (hS (Family.gfp _ (CodataType.blockStep sig decl.codataTypes
        fun X => decl.desRelAt sig ι hI (X.leaf sig ι))) Family.gfp_respects T hT ls hI as
        (hA T.name))
    have hS₁ := DesRel.of_obs hd (fun D _ _ h => (hE.isPer D).left h) (fun _ _ _ h => h.1)
      (hv.gfpLeaf_fieldRel hd hdecl hT hI hadm hs)
      (fun _ _ _ h t u =>
        BlockFamily.leaf_respects hE.keepsSupport hE.isPer Family.gfp_respects h t u)
      (fun D _ _ h => BlockFamily.leaf_levelEquiv _ D h)
      (hv.instanceRel_sort hd hdecl hI hadm) Lρ (T.body I) (hDs T hT)
      (Destructors.nestAt_all decl.names _) hDS obs_atLevels
    have hS₂ := DesRel.obsEquiv hd (.inr hs)
      (.inr ⟨hDs T hT, _, fun _ => rfl⟩)
      (fun i Y hi A a a' b b' hc => by
        rcases hc with hp | ⟨ha, hb⟩
        · exact absurd (hs.symm.trans hp) nofun
        cases hn : (T.body hI.inst).nestAt decl.names i <;> simp [hn, Nest.map] at hi
        subst hi
        exact BlockFamily.leaf_congr_computes ha hb)
      hDS hS₁ (ObsEquiv.of_computes hd ⟨hdecl, hT, rfl⟩ hI.toAsMany Lρ hw₁ hc₁)
      (ObsEquiv.of_computes hd ⟨hdecl, hT, rfl⟩ hI.toAsMany Lρ hw₂ hc₂)
    have hrel := CodataType.blockRel_fold hE.isPer hmono hb hT (hA T.name) ⟨o₁, o₂, hc₁, hc₂, hS₂⟩
    exact ⟨ht.1, fun _ => ⟨_, w₁, w₂, _, hinst, hw₁, hw₂, .univ _ hU, hrel⟩,
      fun hp => absurd hp hnp⟩
  · obtain ⟨hS, -, hb⟩ := hv.desRelAt_premises hd hI hadm
      (leaf := fun B : BlockTruths => B.leaf) (fun P _ _ => P ())
      (fun B D _ _ h => BlockTruths.leaf_levelEquiv B D h)
      (fun B hB D C hC => funext fun t => funext fun u =>
        propext (BlockTruths.leaf_iff hE.keepsSupport hB hC t u))
    have hP := levelRel_prop_iff.2
      (hv.codataPropRel_at hd hdecl hI hadm hs hT (Level.ListEquiv.refl _) (hA T.name))
    have hDS := hlev (fun _ => Nest.map_rel₃
      (fun D' _ _ hB => BlockTruths.leaf_levelEquiv _ D' hB) _)
      (hS (Family.gfp _ (CodataType.blockTruthStep decl.codataTypes
        fun B => decl.desRelAt sig ι hI B.leaf)) Family.gfp_respects T hT ls hI as
        (hA T.name))
    have hS₁ := DesRel.of_obs hd (fun D _ _ h => (hE.isPer D).left h) (fun _ _ _ h => h.1)
      (hv.gfpTruthLeaf_fieldRel hd hdecl hT hI hadm hs)
      (fun _ _ _ h t u =>
        BlockTruths.leaf_respects hE.keepsSupport hE.isPer Family.gfp_respects h t u)
      (fun D _ _ h => BlockTruths.leaf_levelEquiv _ D h)
      (hv.instanceRel_sort hd hdecl hI hadm) Lρ (T.body I) (hDs T hT)
      (Destructors.nestAt_all decl.names _) hDS obs_atLevels
    have hSp := DesRel.isPer hd (levelRel_isPer_lt hd _) (fun i => Nest.map_rel₃
        (r := fun (x : NestLeaf) (_ _ : NestLeaf) => ∀ A, IsPer (x A))
        (fun _ _ => ⟨id, fun h _ => h⟩) _) hDS
    have htrue := CodataType.blockTruth_fold hE.isPer (hv.codataBlockTruthMono hd hI hadm) hb
      hT (hA T.name) ⟨_, hSp.left hS₁⟩
    exact ⟨ht.1, fun hn => absurd ⟨_, hinst, _, _, hP⟩ hn,
      fun _ => ⟨_, _, hinst, .prop _ _ hP fun _ _ => .rfl, htrue⟩⟩

/-- `(η_d)` keeps the meaning.

ADE: [`η-eqᵛ`][ADE], in `Definition/LogicalRelation/Substitution/Introductions/Pi.agda`.

ADE: [`Σ-ηᵛ`][ADE], in `Definition/LogicalRelation/Substitution/Introductions/Sigma/Strong.agda`.

ADE: [`η-unitᵛ`][ADE], in `Definition/LogicalRelation/Substitution/Introductions/Unit.agda`. -/
theorem ValidEqTermΓ.etaObs {sigT : Signature} {Γ : Scope} {ctx : Context 0 Γ}
    (hent : sig.ValidEntries ι sigT) {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sigT.HasCodataType D decl T) {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hI : decl.AsMany qs ls ps)
    (hadm : decl.constraint hI.inst)
    {as : InstanceArgs 0 Γ decl.scope}
    (has : ValidInstanceArgsΓ sig ι ctx as
      hI.params) {t u : Term 0 Γ}
    (ht : ValidTermΓ sig ι ctx t (.inst D qs ls ps as))
    (hu : ValidTermΓ sig ι ctx u (.inst D qs ls ps as))
    (hobs : ∀ (d : Name) (p q ς : Grade) (ps' : List Parameter) (Ξ : Scope)
      (Θ : Telescope decl.levels Ξ ps') (B : Term decl.levels (Ξ.extend ps'.length))
      (ψ : ResultOwnership Grade ps'.length) (hpos : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ),
      ValidEqTermΓ sig ι (ctx.append ((Θ.substLevels hI.levelSubst).subst
        (hpos.obsSubstOf D qs ls ps as t)))
        (t.observation D qs ls ps as d ps') (u.observation D qs ls ps as d ps')
        ((B.substLevels hI.levelSubst).subst
          (Subst.liftN _ (hpos.obsSubstOf D qs ls ps as t)))) :
    ValidEqTermΓ sig ι ctx t u (.inst D qs ls ps as) := by
  obtain ⟨h', hv⟩ := hent.hasCodataType h
  have hctx := ht.1.1
  have hd := hctx.distinct
  refine ⟨ht.1, fun σ₁ σ₂ hσ => ?_⟩
  have hu' := hu.2 σ₁ σ₂ hσ
  refine ValidEqTerm₀.etaObs (a₂ := as.subst σ₂) hd h' hv hI hadm
    (has.2 σ₁ σ₁ (hσ.left hctx)) (ht.2 σ₁ σ₁ (hσ.left hctx))
    hu'.right
    fun d p q ς ps' Ξ Θ B ψ hpos ts us hτ => ?_
  have scope_subst {a : Scope.Entry} (x : Var Ξ a) := hpos.obsSubstOf_subst σ₁ D qs ls ps as t x
  have hb := (hobs d p q ς ps' Ξ Θ B ψ hpos).2 _ _
    ((EqSubst.append_append_iff ctx _ σ₁ σ₂ ts.toSubst us.toSubst).2
      ⟨hσ, by rw [Telescope.subst_subst_of scope_subst]; exact hτ⟩)
  rw [← Term.subst_append, ← Term.subst_append, ← Term.subst_append, Term.observation_subst,
    Term.observation_subst, Term.observation_subst_args, Term.observation_subst_args,
    Term.subst_subst_of (Subst.liftN_subst_of _ scope_subst), Term.subst_append] at hb
  exact hb

end

end Sic.Core
