module

public import Sic.Core.Resumption.Positivity
public import Sic.Core.Soundness.Corecursors
public import Sic.Core.Soundness.Corecursors.CodataMaps
import Sic.Core.Meaning.Equality.Nesting
import Sic.Core.Meaning.Judgments
import Sic.Core.Meaning.Uniqueness.Per
import Sic.Core.Resumption.Substitution
import Sic.Core.Soundness.Closed
import Sic.Core.Soundness.Corecursors.DataMaps
import Sic.Core.Soundness.DeclaredTypes
import Sic.Core.Soundness.Levels
import Sic.Core.Soundness.Nesting.Positions
import Sic.Core.Soundness.Recursors.Nested
import Sic.Core.Soundness.Rules
import Sic.Core.Soundness.Substitution
import Sic.Core.Substitution.Nesting
import Sic.Core.Syntax.Signature

/-!
# Soundness of the Corecursors with Nested Destructors

This module states that the rules `(corec)`, `(corec_≡)` and `(β)` of annex 15 of RFC 36 keep the
meaning of annex 21, as `Sic/Core/Soundness/Corecursors.lean` proves it of the other rules of the
corecursors, when a destructor is nested: its branch gives, below declared types that have a map,
the types of the positions of the states, and its observation resumes them, `Term.Resumed`.
The resumption of two equal terms is related by the equality of the result at its nesting, by
induction on this equality: at a position, the resumption is that of a recursive destructor; at an
instance of a codata type that has a map, the map is a corecursor from the term whose observations
compute as the resumptions of those of the term, or, at a recursive destructor, as the map at them,
so that the maps of two equal terms are related by coinduction.

ADE have no declared types, and no corecursor.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading
open Sic.Math (IsPer)

section

variable {sig : Signature} {ι : Interpretation}

/-! ## Equality of the Destructors, Destructor by Destructor

The equality of the destructors at a nesting relates two observations when, at each destructor, the
relation of its result relates them, at the observations `f` by the destructors before it. -/

/-- The equality of the destructors at a nesting relates the observations `o₁` and `o₂` when, at
each destructor, the relation of its result at the observations `f` by the destructors before it
relates them at arguments that the equality of its telescope relates, and relates there, when its
result has no position, the observation by `f` to that by `o₁`. -/
theorem NestDesRel.of_positions (hd : sig.Distinct) {n : Nat} {s : Quality} {k' : Nat}
    (L : Fin k' → Level 0) :
    {Γ : Scope} → {ns : List Name} → (ds : Destructors k' Γ ns) → {ν : Nesting NestLeaf Γ} →
      {θ : Subst 0 [] Γ} → {S : ObsRel} →
      NestDesRel sig ι n (fun m _ => levelRel sig ι m) s (fun _ => none) @ν (ds.substLevels L) @θ S
        →
      {o₁ o₂ f : Observations} →
      (∀ (d : Name) (p q ς : Grade) (ps : List Parameter) (Ξ : Scope) (Θ : Telescope k' Ξ ps)
        (B : Term k' (Ξ.extend ps.length)) (ψ : ResultOwnership Grade ps.length)
        (hpos : ds.Pos d p q ς Ξ Θ B ψ) (SΘ : FieldsRel),
        TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain)
          ((Θ.substLevels L).subst (hpos.obsSubst f θ)) SΘ →
        ∀ (ts us : Args 0 [] ps), SΘ ts.terms us.terms → ∀ F : TermRel,
        NestRel sig ι n (fun m _ => levelRel sig ι m) hpos.sort.quality
          (B.nest (fun _ => none) (Nesting.liftN ps.length (hpos.nesting @ν)))
          ((B.substLevels L).subst (Subst.append (hpos.obsSubst f θ) ts.toSubst)) F →
        F ((o₁ d ps).subst ts.toSubst) ((o₂ d ps).subst us.toSubst) ∧
          (B.nest (fun _ => none) (Nesting.liftN ps.length (hpos.nesting @ν)) = .plain →
            F ((f d ps).subst ts.toSubst) ((o₁ d ps).subst us.toSubst))) →
      S o₁ o₂
  | _, _, .nil, _, _, _, h, _, _, _, _ => by
    cases h
    trivial
  | _, _, .cons (d := d) (ps := ps) p q ς Θ B _ ψ ds, _, θ, _, h, o₁, o₂, f, hv => by
    have ih := levelRel_isPer_lt (ι := ι) hd n
    cases h with
    | @cons _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SΘ hν hΘ F hF _ hBresp G hG hresp _ =>
      rw [Term.nest_substLevels] at hν
      have hSp := TelRel.isPer hd ih (fun _ => .plain) hΘ
      have hEp := AbstractionRel.isPer hSp
        (fun ts hts => NestRel.isPer hd ih .plain (hF ts hts)) hBresp
      have hF' : ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms →
          NestRel sig ι n (fun m _ => levelRel sig ι m) _
            (B.nest (fun _ => none) (Nesting.liftN ps.length _))
            ((B.substLevels L).subst (Subst.append θ ts.toSubst)) (F ts.terms) :=
        fun ts hts => hν ▸ hF ts hts
      have hA : AbstractionRel SΘ F (o₁ d ps) (o₂ d ps) := fun ts us hts =>
        (hv d p q ς ps _ Θ B ψ .here SΘ hΘ ts us hts _ (hF' ts (hSp.left hts))).1
      have hfo : AbstractionRel SΘ F (f d ps) (o₁ d ps) := fun ts us hts =>
        (hv d p q ς ps _ Θ B ψ .here SΘ hΘ ts us hts _ (hF' ts (hSp.left hts))).2 hν
      exact ⟨hA, (hresp _ _ hfo o₁ o₂).1 (NestDesRel.of_positions hd L ds (hG _ (hEp.left hfo))
        fun d' p' q' ς' ps' Ξ' Θ' B' ψ' hpos => hv d' p' q' ς' ps' Ξ' Θ' B' ψ' (.there hpos))⟩
    | @nested _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SΘ hν hΘ F hF _ _ G hG _ =>
      have hSp := TelRel.isPer hd ih (fun _ => .plain) hΘ
      refine ⟨fun ts us hts => (hv d p q ς ps _ Θ B ψ .here SΘ hΘ ts us hts _ ?_).1,
        NestDesRel.of_positions hd L ds (hG (f d ps))
          fun d' p' q' ς' ps' Ξ' Θ' B' ψ' hpos => hv d' p' q' ς' ps' Ξ' Θ' B' ψ' (.there hpos)⟩
      have h := hF ts (hSp.left hts)
      rw [Term.nest_substLevels] at h
      exact h

/-- The equality of the destructors at a nesting relates the observations `o₁` and `o₂` when it
relates observations equal to them but at the recursive destructors, where the relation of the block
relates `o₁` and `o₂` at the types that `o₁` gives. -/
theorem NestDesRel.replace (hd : sig.Distinct) {names : List Name} {D : Name} {L : Name → NestLeaf}
    {n : Nat} {s : Quality} {o₁ o₂ õ₁ õ₂ : Observations} :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors 0 Γ ns} → {ν : Nesting NestLeaf Γ} →
      {θ : Subst 0 [] Γ} → {S : ObsRel} →
      NestDesRel sig ι n (fun m _ => levelRel sig ι m) s (Nest.marks names L) @ν ds @θ S →
      ds.Direct names D → S õ₁ õ₂ →
      (∀ {d : Name} {p q ς : Grade} {ps : List Parameter} {Ξ : Scope} {Θ : Telescope 0 Ξ ps}
        {B : Term 0 (Ξ.extend ps.length)} {ψ : ResultOwnership Grade ps.length}
        (hpos : ds.Pos d p q ς Ξ Θ B ψ),
        (B.blockNest names = .plain → o₁ d ps = õ₁ d ps ∧ o₂ d ps = õ₂ d ps) ∧
        (B.blockNest names = .direct D → ∀ ts us : Args 0 [] ps,
          EqSubst sig ι (Context.empty.append (Θ.subst (hpos.obsSubst o₁ θ)))
            ts.toSubst us.toSubst →
          (∃ k, (B.subst (Subst.append (hpos.obsSubst o₁ θ) ts.toSubst)).IsTypeOfSort sig
            hpos.sort.quality k) →
          L D (B.subst (Subst.append (hpos.obsSubst o₁ θ) ts.toSubst)) ((o₁ d ps).subst ts.toSubst)
            ((o₂ d ps).subst us.toSubst))) → S o₁ o₂
  | _, _, _, _, _, _, .nil, _, _, _ => trivial
  | _, _, _, ν, θ, _, .cons (d := d) (ps := ps) (B := B) hν hΘ F hF hκ hBresp G hG hresp hκB, hdir,
      ⟨hA, hS⟩, ho => by
    have ih := levelRel_isPer_lt (ι := ι) hd n
    have hEp := AbstractionRel.isPer (TelRel.isPer hd ih (fun _ => .plain) hΘ)
      (fun ts hts => NestRel.isPer hd ih .plain (hF ts hts)) hBresp
    have hB : B.blockNest names = .plain := hdir.cons_inv.1.resolve_right fun hB =>
      nomatch (Term.nest_marks_of_blockNest_direct names L (Nesting.liftN ps.length @ν)
        hB).1.symm.trans hν
    obtain ⟨e₁, e₂⟩ := (ho .here).1 hB
    refine ⟨e₁ ▸ e₂ ▸ hA, ?_⟩
    rw [e₁]
    exact NestDesRel.replace hd (hG _ (hEp.left hA)) hdir.cons_inv.2 hS fun hpos => by
      have := ho (.there hpos)
      simp only [Destructors.Pos.obsSubst, e₁] at this
      exact this
  | _, _, _, ν, θ, _, .nested (d := d) (ps := ps) (B := B) hν hΘ F hF hκ hBresp G hG hκB, hdir,
      ⟨hA, hS⟩, ho => by
    have ih := levelRel_isPer_lt (ι := ι) hd n
    have hSp := TelRel.isPer hd ih (fun _ => .plain) hΘ
    refine ⟨?_, NestDesRel.replace hd (hG (o₁ d ps)) hdir.cons_inv.2 hS fun hpos =>
      ho (.there hpos)⟩
    rcases hdir.cons_inv.1 with hB | hB
    · obtain ⟨e₁, e₂⟩ := (ho .here).1 hB
      exact e₁ ▸ e₂ ▸ hA
    · intro ts us hts
      have hF' := hF ts (hSp.left hts)
      rw [(Term.nest_marks_of_blockNest_direct names L (Nesting.liftN ps.length @ν) hB).1] at hF'
      have hl := (ho .here).2 hB ts us ((TelRel.eqSubst_iff_plain hd hΘ ts us).1 hts)
        (hκB ts (hSp.left hts))
      simp only [Destructors.Pos.obsSubst] at hl
      generalize B.subst (Subst.append θ ts.toSubst) = A at hF' hl
      generalize F ts.terms = F' at hF' ⊢
      cases hF'
      exact hl

/-! ## Resumption of Equal Terms

The resumptions of two equal terms of the type of the branch of a nested destructor are related by
the relation of its result at its nesting, whose positions hold a relation `R` that relates the
resumptions of equal positions, by induction on this relation.
At an instance of a codata type that has a map, the observations of the map compute as the
resumptions of the observations of the term, which the equality of its destructors at the types of
the positions relates, so that the equality of its destructors relates the observations of the
maps, destructor by destructor; at a recursive destructor, the observations are the maps at the
observations of the terms, which are related by coinduction.
The equality of the destructors types the resumptions at the observations of the states, whereas
the observations of the maps carry arguments that those of the maps give: it relates first
observations of the maps with the arguments that those of the states give, then those of the maps,
which `NestDesRel.replace` puts in their place at the recursive destructors.
At a proposition the relation holds of any terms, since a proposition holds no instance of a block
of types. -/

section Resumed

variable {names : List Name} {r : Grade} {qs : List Quality} {ls : List (Level 0)}
  {ps : List Grade} {κ : Universe 0} {χ : Grade} {Ss₁ Ss₂ : States 0 []}
  {gs₁ gs₂ : DestructorBranches 0 []}

-- The cases of the data types make the elaboration of this block exceed the default depth.
set_option maxRecDepth 2000 in
mutual

/-- The resumptions `w₁` and `w₂` of two equal terms of the type `A₁` at the types of the positions
of its nesting `ν` are related, as any terms that compute as them, by the relation `F` of `A₁` at
`ν`, whose positions hold the relation `R`, given that `R` relates the terms that compute as the
resumptions of equal positions at instances that `E` relates, and that `E` relates no proposition;
at a proposition, `F` relates any terms. -/
theorem NestRel.resumed (hd : sig.Distinct) {E : IndexRel (Term 0 [])} {R : Name → NestLeaf}
    (hEq : ∀ D A₁ A₂, E D A₁ A₂ → ∀ v k, Computesι sig ι A₁ v → ¬v.IsTypeOfSort sig .prop k)
    (hleaf : ∀ χ' D A₁ A₂ A₁' A₂' x₁ x₂ y₁ y₂, E D A₁ A₂ → Term.LevelEquiv A₁ A₁' →
      Term.LevelEquiv A₂ A₂' →
      ValidEqTerm₀ sig ι x₁ x₂ (Term.positionAt names κ r χ' Ss₁ D A₁) →
      (∀ z, Computesι sig ι y₁ z ↔
        Computesι sig ι (Term.observed names (some D) r qs ls ps A₁' Ss₁ gs₁ κ χ' x₁) z) →
      (∀ z, Computesι sig ι y₂ z ↔
        Computesι sig ι (Term.observed names (some D) r qs ls ps A₂' Ss₂ gs₂ κ χ' x₂) z) →
      R D A₁ y₁ y₂)
    {n : Nat} {s : Quality} {τ : Nest NestLeaf} {A₁ : Term 0 []} {F : TermRel} :
    NestRel sig ι n (fun m _ => levelRel sig ι m) s τ A₁ F →
    ∀ {ν : Nest Name}, Nest.Rel (fun D Y => Y = R D) ν τ →
    ∀ {A₂ : Term 0 []}, NestPos sig ι E .map ν ν A₁ A₂ →
    ∀ {χ : Grade} {A₁' A₂' t₁ t₂ w₁ w₂ : Term 0 []}, Term.LevelEquiv A₁ A₁' →
      Term.LevelEquiv A₂ A₂' →
      Term.Resumed (sig.interpret ι) names r qs ls ps κ χ Ss₁ gs₁ ν A₁' t₁ w₁ →
      Term.Resumed (sig.interpret ι) names r qs ls ps κ χ Ss₂ gs₂ ν A₂' t₂ w₂ →
      ValidEqTerm₀ sig ι t₁ t₂ (A₁.positionsIn names κ r χ Ss₁ ν) →
      (∀ y₁ y₂, (∀ z, Computesι sig ι y₁ z ↔ Computesι sig ι w₁ z) →
        (∀ z, Computesι sig ι y₂ z ↔ Computesι sig ι w₂ z) → F y₁ y₂) ∧
        (s = .prop → ∀ x y, F x y)
  | .plain hA hF, _, hν, _, _, _, _, _, _, _, _, _, _, _, h₁, h₂, ht => by
    cases hν
    cases h₁
    cases h₂
    simp only [Term.positionsIn] at ht
    have hF' := hF.of_validEqTerm hA ht
    refine ⟨fun y₁ y₂ hy₁ hy₂ => (hF.congr_computes (.inr ⟨hy₁, hy₂⟩)).2 hF', fun hs x y => ?_⟩
    cases hF with
    | univ hs' _ | univBelow hs' _ _ _ => exact absurd (hs.symm.trans hs') (by decide)
    | prop _ | propBelow _ _ _ => exact hF'
  | .direct (Y := Y) hs, _, hν, _, hP, _, _, _, _, _, _, _, hA₁, hA₂, h₁, h₂, ht => by
    cases hν with
    | direct hY =>
      subst hY
      cases hP with
      | direct hE' =>
        cases h₁
        cases h₂
        simp only [Term.positionsIn] at ht
        refine ⟨fun y₁ y₂ hy₁ hy₂ => hleaf _ _ _ _ _ _ _ _ _ _ hE' hA₁ hA₂ ht hy₁ hy₂,
          fun hs' => ?_⟩
        obtain ⟨k, hk⟩ := hs
        exact (hEq _ _ _ hE' _ k hk.computes (hs' ▸ hk)).elim
  | .codata (decl := decl) (D := D) (T := T) (qs := qs₀) (ls := ls₀) (ps := ps₀) (as := as₀) h hI
      hA _ hs hκ _ Eb hEb hA₀ Sb hSb _ hb hm, _, hν, _, hP, _, _, _, t₁, t₂, _, _, hA₁, hA₂, h₁,
      h₂, ht => by
    subst hA
    cases hν with
    | @inst νs _ _ hνs =>
      obtain ⟨ls₂, as₂', _, rfl, hls, -, hdir, hpre, P, hP₀, hu, hPd⟩ := hP.codata_inv hd h hI
      obtain ⟨hdecl, hT, rfl⟩ := id h
      obtain ⟨ls₁, as₁, rfl, hls₁, has₁⟩ := hA₁.symm.inst_inv_right
      obtain ⟨ls₂', as₂, rfl, hls₂, has₂⟩ := hA₂.symm.inst_inv_right
      obtain ⟨hI₁, Ss₁', gs₁', rfl, hin₁, -, hpo₀, hind, hm₁⟩ := h₁.codata_red hd h hI.toAsMany
      obtain ⟨hI₂, Ss₂', gs₂', rfl, -, -, -, -, hm₂⟩ := h₂.codata_red hd h hI.toAsMany
      have hpo : ∀ (e : Scope.Entry) (x : Var decl.scope e), Nesting.ofArgs _ x ≠ .plain →
          Destructors.Positive (fun _ _ => True) x (T.body hI.inst) := fun e x hx => (hpo₀ e x hx).2
      simp only [Term.positionsIn] at ht
      have hls' : Level.ListEquiv ls₁ ls₂' := hls₁.trans (hls.trans hls₂.symm)
      -- The instances that `P` relates have the uniform arguments of the maps.
      have hu' := fun hnpl B₁ B₂ (hB : P T.name B₁ B₂) =>
        have ⟨bs₁, bs₂, e₁, e₂⟩ := hu hnpl _ B₁ B₂ hB
        (⟨_, _, bs₁, bs₂, hls₁.symm, e₁.inst_uniform has₁.symm, e₂.inst_uniform has₂.symm⟩ :
          ∃ (l₁ l₂ : List (Level 0)) (bs₁ bs₂ : Args 0 [] decl.varyingParams),
            Level.ListEquiv l₁ ls₁ ∧
            Term.LevelEquiv B₁ (.inst T.name qs₀ l₁ ps₀
              ((as₁.uniform decl.varying).withVarying bs₁)) ∧
            Term.LevelEquiv B₂ (.inst T.name qs₀ l₂ ps₀
              ((as₂.uniform decl.varying).withVarying bs₂)))
      have hQ₀ : decl.MappedStates sig ι names r κ T.name qs₀ ps₀ P _ Ss₁ ls₁ as₁ as₂
          (.inst T.name qs₀ ls₀ ps₀ as₀) t₁ t₂ as₁ as₂ :=
        ⟨ls₀, ls₂, as₀, as₂', Term.LevelEquiv.refl _, hls₁.symm, hP₀, has₁.symm, has₂.symm,
          by rw [InstanceArgs.withVarying_split]; exact has₁.symm,
          by rw [InstanceArgs.withVarying_split]; exact has₂.symm, ht⟩
      -- The maps of equal states are related, by coinduction.
      let Q : BlockFamily := fun D' b a => D' = T.name ∧
        ∃ (x₁ x₂ : Term 0 []) (a₁ a₂ : InstanceArgs 0 [] decl.scope),
          a = (.corec Grade.one T.name qs₀ ls₁ ps₀ a₁ (.cons x₁ .nil) Ss₁' gs₁',
            .corec Grade.one T.name qs₀ ls₂' ps₀ a₂ (.cons x₂ .nil) Ss₂' gs₂') ∧
          decl.MappedStates sig ι names r κ T.name qs₀ ps₀ P νs Ss₁ ls₁ as₁ as₂ b x₁ x₂ a₁ a₂
      refine ⟨fun y₁ y₂ hy₁ hy₂ => ⟨_, _, (hy₁ _).2 (Whnf.corec ..).computes,
        (hy₂ _).2 (Whnf.corec ..).computes, Family.gfp_near (Q := Q) hEb.isPer
          (CodataType.BlockBisim.step hb) ?_ ⟨rfl, _, _, _, _, rfl, hQ₀⟩⟩,
        fun hs' => absurd (hs.symm.trans hs') nofun⟩
      have hX := IndexRel.Near.exists_respects hEb.isPer Q
      rintro _ b hEbb _ ⟨rfl, x₁, x₂, a₁, a₂, rfl, lb, lb₂, b₁, b₂, hb₀, hlb, hPb, hba₁, hba₂, hbs₁,
        hbs₂, hx⟩
      have hEB := hEb.levelEquiv _ _ _ _ hEbb hb₀
      have hI₀ := hI₁.levelEquiv hlb.symm
      have hin : b₁.InstancesAt _ := (hbs₁.symm.instancesAt
        (InstanceArgs.instancesAt_withVarying decl.varying _ (fun e x hx => (hpo₀ e x hx).1) hin₁
          _))
      let c₁ := (as₁.uniform decl.varying).withVarying (a₁.varying decl.varying)
      let c₂ := (as₂.uniform decl.varying).withVarying (a₂.varying decl.varying)
      let c₁' := ((InstanceArgs.positionsIn names κ r Ss₁ νs as₁).uniform
        decl.varying).withVarying (a₁.varying decl.varying)
      let c₂' := ((InstanceArgs.positionsIn names κ r Ss₂ νs as₂).uniform
        decl.varying).withVarying (a₂.varying decl.varying)
      let v₁ := Term.corec Grade.one T.name qs₀ ls₁ ps₀ a₁ (.cons x₁ .nil) Ss₁' gs₁'
      let v₂ := Term.corec Grade.one T.name qs₀ ls₂' ps₀ a₂ (.cons x₂ .nil) Ss₂' gs₂'
      have eq : ∀ {d : Name} {p q ς : Grade} {ps' : List Parameter} {Ξ : Scope}
          {Θ : Telescope decl.levels Ξ ps'} {B : Term decl.levels (Ξ.extend ps'.length)}
          {ψ : ResultOwnership Grade ps'.length} (hpos : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ),
          (hpos.substLevels hI₀.levelSubst).sort.quality = hpos.sort.quality := fun hpos =>
        congrArg Universe.quality (hpos.sort_substLevels _)
      -- The observations of the states compute alike whatever the instance that they carry.
      have hf : ∀ {d : Name} {p q ς : Grade} {ps' : List Parameter} {Ξ : Scope}
          {Θ : Telescope decl.levels Ξ ps'} {B : Term decl.levels (Ξ.extend ps'.length)}
          {ψ : ResultOwnership Grade ps'.length} (hpos : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ),
          B.nest (fun _ => none) (Nesting.liftN ps'.length (hpos.nesting (Nesting.ofArgs νs))) =
            .plain → (decl.sort hI.inst).quality = .type → hpos.sort.quality = .type →
          ∀ (us : Args 0 [] ps') w,
            (Computesι sig ι ((x₁.observation T.name qs₀ ls₁ ps₀ c₁ d ps').subst us.toSubst) w ↔
              Computesι sig ι ((x₁.observation T.name qs₀ ls₁ ps₀ c₁' d ps').subst us.toSubst)
                w) ∧
            (Computesι sig ι ((x₂.observation T.name qs₀ ls₂' ps₀ c₂ d ps').subst us.toSubst) w ↔
              Computesι sig ι ((x₂.observation T.name qs₀ ls₂' ps₀ c₂' d ps').subst us.toSubst)
                w) := fun hpos _ hq hq' us w =>
        ⟨hx.observation_iff hd h hI₀ _ _ _ _ hpos hq hq' us w,
          hx.symm.observation_iff hd h hI₀ _ _ _ _ hpos hq hq' us w⟩
      refine (CodataType.BlockBisim.step hb _ hX T.name b _ hEB _).2 ⟨T, hT, rfl,
        v₁.observation T.name qs₀ ls₁ ps₀ a₁, v₂.observation T.name qs₀ ls₂' ps₀ a₂,
        ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩, ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩, ?_⟩
      have hleafX : ∀ {A y₁ y₂ x₁ x₂ : Term 0 []} {a₁ a₂ : InstanceArgs 0 [] decl.scope},
          Computesι sig ι y₁ (.corec Grade.one T.name qs₀ ls₁ ps₀ a₁ (.cons x₁ .nil) Ss₁' gs₁') →
          Computesι sig ι y₂ (.corec Grade.one T.name qs₀ ls₂' ps₀ a₂ (.cons x₂ .nil) Ss₂' gs₂') →
          (∀ A', Term.LevelEquiv A A' → decl.MappedStates sig ι names r κ T.name qs₀ ps₀ P νs Ss₁
            ls₁ as₁ as₂ A' x₁ x₂ a₁ a₂) →
          BlockFamily.leaf sig ι (fun D c a => ∃ b, Q D b a ∧ IndexRel.Near Eb D b c) T.name A
            y₁ y₂ := fun hy₁ hy₂ hA A' hA' =>
        ⟨_, _, hy₁, hy₂, A', ⟨rfl, _, _, _, _, rfl, hA A' hA'⟩, .inl rfl⟩
      -- The observations of the maps at the types that the observations of the states give.
      obtain ⟨õ₁, hõ₁⟩ := Destructors.exists_mapObservations (hd.destructors_nodup h) hdir
        hI₁.levelSubst a₁ (x₁.observation T.name qs₀ ls₁ ps₀ c₁)
        (v₁.observation T.name qs₀ ls₁ ps₀ a₁) (x₁.observation T.name qs₀ ls₁ ps₀ c₁') qs₀ ls₁ ps₀
        Ss₁' gs₁'
      obtain ⟨õ₂, hõ₂⟩ := Destructors.exists_mapObservations (hd.destructors_nodup h) hdir
        hI₂.levelSubst a₂ (x₂.observation T.name qs₀ ls₂' ps₀ c₂)
        (v₂.observation T.name qs₀ ls₂' ps₀ a₂) (x₂.observation T.name qs₀ ls₂' ps₀ c₂') qs₀ ls₂'
        ps₀ Ss₂' gs₂'
      have hS₀ := (NestDesRel.resumed hd hEq hleaf rfl
        (hSb _ hX T hT lb hI₀ b₁ ((hEb.isPer _).right hEB)) (hdir.substLevels _)
        (Nesting.ofArgs_rel₃ hνs) (hPd T hT lb lb₂ hI₀ b₁ b₂ hPb) (o₁ := õ₁) (o₂ := õ₂)
        (f₁ := x₁.observation T.name qs₀ ls₁ ps₀ c₁) (f₂ := x₂.observation T.name qs₀ ls₂' ps₀ c₂)
        (by
          intro d p q ς ps' Ξ Θ B ψ hpos
          refine Destructors.Pos.substLevels_rec hI₀.levelSubst (T.body hI.inst) ?_ Ξ Θ B ψ hpos
          intro Ξ Θ B ψ hpos hB ts us hts hq
          rw [Term.blockNest_substLevels] at hB
          simp only [Destructors.Pos.obsSubst_posSubstLevels_eq, hpos.nesting_substLevels,
            Term.nest_substLevels, eq] at hts hq ⊢
          rw [(hõ₁ hpos).1 hB, (hõ₂ hpos).1 hB]
          exact ResumedObservation.codata hd h hI₀ hlb (hlb.trans hls') hdir hpo hind hm₁ hm₂ hbs₁
            hbs₂ hin hx hpos hB (fun _ => hκ) ts us hts)
        (by
          intro d p q ς ps' Ξ Θ B ψ hpos
          refine Destructors.Pos.substLevels_rec hI₀.levelSubst (T.body hI.inst) ?_ Ξ Θ B ψ hpos
          intro Ξ Θ B ψ hpos hB ts us hts hsort
          rw [Term.blockNest_substLevels] at hB
          simp only [Destructors.Pos.obsSubst_posSubstLevels_eq, eq] at hts hsort ⊢
          obtain ⟨hq, l₁, l₂, a₁', a₂', e₁, e₂, hnext⟩ := TypeDeclaration.MappedStates.next hd h hI₀
            hI₁ hI₂ hlb (hlb.trans hls') hdir hpo hind
            (hu' fun hpl => nomatch (hpl.pos hpos).symm.trans hB) (hPd T hT lb lb₂ hI₀ b₁ b₂ hPb)
            hba₁ hba₂ hin hx hf hpos hB ((hm₁ hpos).1 hB) hts hsort
          refine ⟨?_, fun hq' => nomatch hq'.symm.trans (hq.trans hκ)⟩
          rw [(hõ₁ hpos).2 hB ts e₁, (hõ₂ hpos).2 hB us e₂]
          exact hleafX (Whnf.corec ..).computes (Whnf.corec ..).computes hnext)).1
      refine NestDesRel.replace hd
        (hSb _ hX T hT lb hI₀ b₁ ((hEb.isPer _).right hEB)) (hdir.substLevels _) hS₀ ?_
      intro d p q ς ps' Ξ Θ B ψ hpos
      refine Destructors.Pos.substLevels_rec hI₀.levelSubst (T.body hI.inst) ?_ Ξ Θ B ψ hpos
      intro Ξ Θ B ψ hpos
      rw [Term.blockNest_substLevels]
      refine ⟨fun hB => ⟨((hõ₁ hpos).1 hB).symm, ((hõ₂ hpos).1 hB).symm⟩,
        fun hB ts us hts hsort => ?_⟩
      simp only [Destructors.Pos.obsSubst_posSubstLevels_eq, eq] at hts hsort ⊢
      have hnpl : ¬(T.body hI.inst).Plain decl.names := fun hpl =>
        nomatch (hpl.pos hpos).symm.trans hB
      obtain ⟨hq, l₁, l₂, a₁', a₂', e₁, e₂, hnext⟩ := TypeDeclaration.MappedStates.next hd h hI₀
        hI₁ hI₂ hlb (hlb.trans hls') hdir hpo hind (hu' hnpl) (hPd T hT lb lb₂ hI₀ b₁ b₂ hPb)
        hba₁ hba₂ hin hx (l₁ := ls₁) (l₂ := ls₂') (c₁ := c₁') (c₂ := c₂')
        (f₂ := v₂.observation T.name qs₀ ls₂' ps₀ a₂)
        (fun hpos hB _ hq us w => ⟨hm₁.plain_iff hdir hpos hB hq a₁ x₁ us w,
          hm₂.plain_iff hdir hpos hB hq a₂ x₂ us w⟩) hpos hB ((hm₁ hpos).1 hB) hts hsort
      exact hleafX
        ((Computesι.redStar_iff hd (((hm₁ hpos).2 a₁ x₁).2 hB (hpre hnpl) (hq.trans hκ) hκ ts e₁)).2
          (Whnf.corec ..).computes)
        ((Computesι.redStar_iff hd (((hm₂ hpos).2 a₂ x₂).2 hB (hpre hnpl) (hq.trans hκ) hκ us e₂)).2
          (Whnf.corec ..).computes) hnext
  | .codataProp (decl := decl) (D := D) (T := T) (qs := qs₀) (ls := ls₀) (ps := ps₀) (as := as₀)
      h hI hA _ _ _ Eb hEb hA₀ Sb hSb _ hb hm, _, hν, _, hP, _, _, _, t₁, t₂, w₁, w₂, hA₁, hA₂, h₁,
      h₂, ht => by
    subst hA
    cases hν with
    | @inst νs _ _ hνs =>
      obtain ⟨ls₂, as₂', _, rfl, hls, -, hdir, hpre, P, hP₀, hu, hPd⟩ := hP.codata_inv hd h hI
      obtain ⟨hdecl, hT, rfl⟩ := id h
      obtain ⟨ls₁, as₁, rfl, hls₁, has₁⟩ := hA₁.symm.inst_inv_right
      obtain ⟨ls₂', as₂, rfl, hls₂, has₂⟩ := hA₂.symm.inst_inv_right
      obtain ⟨hI₁, Ss₁', gs₁', rfl, hin₁, -, hpo₀, hind, hm₁⟩ := h₁.codata_red hd h hI.toAsMany
      obtain ⟨hI₂, Ss₂', gs₂', rfl, -, -, -, -, hm₂⟩ := h₂.codata_red hd h hI.toAsMany
      have hpo : ∀ (e : Scope.Entry) (x : Var decl.scope e), Nesting.ofArgs _ x ≠ .plain →
          Destructors.Positive (fun _ _ => True) x (T.body hI.inst) := fun e x hx => (hpo₀ e x hx).2
      simp only [Term.positionsIn] at ht
      have hls' : Level.ListEquiv ls₁ ls₂' := hls₁.trans (hls.trans hls₂.symm)
      -- The instances that `P` relates have the uniform arguments of the maps.
      have hu' := fun hnpl B₁ B₂ (hB : P T.name B₁ B₂) =>
        have ⟨bs₁, bs₂, e₁, e₂⟩ := hu hnpl _ B₁ B₂ hB
        (⟨_, _, bs₁, bs₂, hls₁.symm, e₁.inst_uniform has₁.symm, e₂.inst_uniform has₂.symm⟩ :
          ∃ (l₁ l₂ : List (Level 0)) (bs₁ bs₂ : Args 0 [] decl.varyingParams),
            Level.ListEquiv l₁ ls₁ ∧
            Term.LevelEquiv B₁ (.inst T.name qs₀ l₁ ps₀
              ((as₁.uniform decl.varying).withVarying bs₁)) ∧
            Term.LevelEquiv B₂ (.inst T.name qs₀ l₂ ps₀
              ((as₂.uniform decl.varying).withVarying bs₂)))
      have hQ₀ : decl.MappedStates sig ι names r κ T.name qs₀ ps₀ P _ Ss₁ ls₁ as₁ as₂
          (.inst T.name qs₀ ls₀ ps₀ as₀) t₁ t₂ as₁ as₂ :=
        ⟨ls₀, ls₂, as₀, as₂', Term.LevelEquiv.refl _, hls₁.symm, hP₀, has₁.symm, has₂.symm,
          by rw [InstanceArgs.withVarying_split]; exact has₁.symm,
          by rw [InstanceArgs.withVarying_split]; exact has₂.symm, ht⟩
      -- The truths of the instances of the maps, by coinduction.
      let Q : BlockTruths := fun D' b _ => D' = T.name ∧
        ∃ (x₁ x₂ : Term 0 []) (a₁ a₂ : InstanceArgs 0 [] decl.scope),
          decl.MappedStates sig ι names r κ T.name qs₀ ps₀ P νs Ss₁ ls₁ as₁ as₂ b x₁ x₂ a₁ a₂
      have htr : CodataType.blockTruth decl.codataTypes Eb Sb T.name
          (.inst T.name qs₀ ls₀ ps₀ as₀) := by
        refine Family.gfp_near (Q := Q) hEb.isPer (CodataType.BlockBisim.truthStep hb) ?_
          ⟨rfl, _, _, _, _, hQ₀⟩
        have hX := IndexRel.Near.exists_respects hEb.isPer Q
        rintro _ b hEbb _ ⟨rfl, x₁, x₂, a₁, a₂, lb, lb₂, b₁, b₂, hb₀, hlb, hPb, hba₁, hba₂, hbs₁,
          hbs₂, hx⟩
        have hEB := hEb.levelEquiv _ _ _ _ hEbb hb₀
        have hI₀ := hI₁.levelEquiv hlb.symm
        have hin : b₁.InstancesAt _ := (hbs₁.symm.instancesAt
          (InstanceArgs.instancesAt_withVarying decl.varying _ (fun e x hx => (hpo₀ e x hx).1) hin₁
            _))
        let c₁ := (as₁.uniform decl.varying).withVarying (a₁.varying decl.varying)
        let c₂ := (as₂.uniform decl.varying).withVarying (a₂.varying decl.varying)
        let c₁' := ((InstanceArgs.positionsIn names κ r Ss₁ νs as₁).uniform
          decl.varying).withVarying (a₁.varying decl.varying)
        let c₂' := ((InstanceArgs.positionsIn names κ r Ss₂ νs as₂).uniform
          decl.varying).withVarying (a₂.varying decl.varying)
        let v₁ := Term.corec Grade.one T.name qs₀ ls₁ ps₀ a₁ (.cons x₁ .nil) Ss₁' gs₁'
        let v₂ := Term.corec Grade.one T.name qs₀ ls₂' ps₀ a₂ (.cons x₂ .nil) Ss₂' gs₂'
        have eq : ∀ {d : Name} {p q ς : Grade} {ps' : List Parameter} {Ξ : Scope}
            {Θ : Telescope decl.levels Ξ ps'} {B : Term decl.levels (Ξ.extend ps'.length)}
            {ψ : ResultOwnership Grade ps'.length} (hpos : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ),
            (hpos.substLevels hI₀.levelSubst).sort.quality = hpos.sort.quality := fun hpos =>
          congrArg Universe.quality (hpos.sort_substLevels _)
        -- The observations of the states compute alike whatever the instance that they carry.
        have hf : ∀ {d : Name} {p q ς : Grade} {ps' : List Parameter} {Ξ : Scope}
            {Θ : Telescope decl.levels Ξ ps'} {B : Term decl.levels (Ξ.extend ps'.length)}
            {ψ : ResultOwnership Grade ps'.length} (hpos : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ),
            B.nest (fun _ => none) (Nesting.liftN ps'.length (hpos.nesting (Nesting.ofArgs νs))) =
              .plain → (decl.sort hI.inst).quality = .type → hpos.sort.quality = .type →
            ∀ (us : Args 0 [] ps') w,
              (Computesι sig ι ((x₁.observation T.name qs₀ ls₁ ps₀ c₁ d ps').subst us.toSubst) w ↔
                Computesι sig ι ((x₁.observation T.name qs₀ ls₁ ps₀ c₁' d ps').subst us.toSubst)
                  w) ∧
              (Computesι sig ι ((x₂.observation T.name qs₀ ls₂' ps₀ c₂ d ps').subst us.toSubst) w ↔
                Computesι sig ι ((x₂.observation T.name qs₀ ls₂' ps₀ c₂' d ps').subst us.toSubst)
                  w) := fun hpos _ hq hq' us w =>
          ⟨hx.observation_iff hd h hI₀ _ _ _ _ hpos hq hq' us w,
            hx.symm.observation_iff hd h hI₀ _ _ _ _ hpos hq hq' us w⟩
        refine (CodataType.BlockBisim.truthStep hb _ hX T.name b _ hEB _).2 ⟨T, hT, rfl,
          x₁.observation T.name qs₀ ls₁ ps₀ c₁, ?_⟩
        refine (NestDesRel.resumed hd hEq hleaf rfl
          (hSb _ hX T hT lb hI₀ b₁ ((hEb.isPer _).right hEB)) (hdir.substLevels _)
          (Nesting.ofArgs_rel₃ hνs) (hPd T hT lb lb₂ hI₀ b₁ b₂ hPb)
          (o₁ := v₁.observation T.name qs₀ ls₁ ps₀ a₁)
          (o₂ := v₂.observation T.name qs₀ ls₂' ps₀ a₂)
          (f₁ := x₁.observation T.name qs₀ ls₁ ps₀ c₁)
          (f₂ := x₂.observation T.name qs₀ ls₂' ps₀ c₂)
          (by
            intro d p q ς ps' Ξ Θ B ψ hpos
            refine Destructors.Pos.substLevels_rec hI₀.levelSubst (T.body hI.inst) ?_ Ξ Θ B ψ hpos
            intro Ξ Θ B ψ hpos hB ts us hts hq
            rw [Term.blockNest_substLevels] at hB
            simp only [Destructors.Pos.obsSubst_posSubstLevels_eq, hpos.nesting_substLevels,
              Term.nest_substLevels, eq] at hts hq ⊢
            exact ResumedObservation.codata hd h hI₀ hlb (hlb.trans hls') hdir hpo hind hm₁ hm₂ hbs₁
              hbs₂ hin hx hpos hB (fun hq' => absurd hq (by rw [hq']; decide)) ts us hts)
          (by
            intro d p q ς ps' Ξ Θ B ψ hpos
            refine Destructors.Pos.substLevels_rec hI₀.levelSubst (T.body hI.inst) ?_ Ξ Θ B ψ hpos
            intro Ξ Θ B ψ hpos hB ts us hts hsort
            rw [Term.blockNest_substLevels] at hB
            simp only [Destructors.Pos.obsSubst_posSubstLevels_eq, eq] at hts hsort ⊢
            obtain ⟨-, _, _, _, _, -, -, hnext⟩ := TypeDeclaration.MappedStates.next hd h hI₀
              hI₁ hI₂ hlb (hlb.trans hls') hdir hpo hind
              (hu' fun hpl => nomatch (hpl.pos hpos).symm.trans hB)
              (hPd T hT lb lb₂ hI₀ b₁ b₂ hPb) hba₁ hba₂ hin hx hf hpos hB
              ((hm₁ hpos).1 hB) hts hsort
            have hl := fun A' hA' => (⟨A', ⟨rfl, _, _, _, _, hnext A' hA'⟩, .inl rfl⟩ :
              ∃ b, Q T.name b () ∧ IndexRel.Near Eb T.name b A')
            exact ⟨hl, fun _ _ _ => hl⟩)).2 rfl _ _
      exact ⟨fun _ _ _ _ => htr, fun _ _ _ => htr⟩
  | .data (decl := decl) (D := D) (T := T) (qs := qs₀) (ls := ls₀) (ps := ps₀) (as := as₀)
      (νs := νs) h hI hA _ hs hκ _
      Et hEt hA₀ St hSt _ hbt hmt,
      _, hν, _, hP, _, _, _, t₁, t₂, w₁, w₂, hA₁, hA₂, h₁, h₂, ht => by
    subst hA
    cases hν with
    | @inst νs' _ _ hνs =>
      obtain ⟨ls₂, as₂, -, rfl, hls, a₁, a₂, -, ha, hNTP⟩ := NestPos.data_inv hd h hI hP
      obtain ⟨ls₁, as₁, rfl, hls₁, has₁⟩ := hA₁.symm.inst_inv_right
      obtain ⟨ls₂', as₂', rfl, hls₂, has₂⟩ := hA₂.symm.inst_inv_right
      have hI' := hI.levelEquiv hls₁.symm
      have hI₂ := hI.levelEquiv (hls.trans hls₂.symm)
      obtain ⟨Cs₁, us₁, rfl, hia₁, hpos₁, hus₁, hut₁⟩ :=
        h₁.inst_data hd.interpret h.interpret hI'
      obtain ⟨Cs₂, us₂, rfl, hia₂, hpos₂, hus₂, hut₂⟩ :=
        h₂.inst_data hd.interpret h.interpret hI₂
      simp only [Term.positionsIn] at ht
      obtain ⟨ns, Es, Ss, hEs, hEs₀, hSs, hbs, -, v₁, v₂, hv₁, hv₂, hrel⟩ :=
        ValidEqTerm₀.data_blockRel h hI.toAsMany hκ ht
      have hκ₁ : (hI'.sort).quality = .type := hκ
      have hκ₂ : hI₂.sort.quality = .type := hκ
      have hu₁ : ∀ (e : Scope.Entry) (x : Var decl.scope e), Nesting.ofArgs νs' x ≠ .plain →
          x.level < decl.uniformScope.length := fun e x hx => (hpos₁ e x hx).1
      have hu₂ : ∀ (e : Scope.Entry) (x : Var decl.scope e), Nesting.ofArgs νs' x ≠ .plain →
          x.level < decl.uniformScope.length := fun e x hx => (hpos₂ e x hx).1
      -- The instances of the block at the values of the levels of the instance.
      let ρ : Fin decl.levels → Nat := fun i => (hI.levelSubst i).closedValue
      let lsL : List (Level 0) := List.ofFn fun i => Level.ofNat (ρ i)
      have hlL : lsL.length = decl.levels := List.length_ofFn
      let L : Fin decl.levels → Level 0 := lsL.getFin hlL
      have hgL : L = fun i => Level.ofNat (ρ i) := List.getFin_ofFn _ hlL
      have hL₀ : Level.ListEquiv ls₀ lsL := Level.ListEquiv.of_getFin hI.levels hlL fun i => by
        show _ ≈ L i
        rw [hgL]
        exact Level.equivalence.symm (Level.ofNat_closedValue _)
      have hIL := hI.levelEquiv hL₀
      have hL₁ : ∀ i, L i ≈ hI'.levelSubst i := fun i => by
        rw [hgL]
        exact Level.equivalence.trans (Level.ofNat_closedValue _)
          (hls₁.symm.getFin hI.levels hI'.levels i)
      have hL₂ : ∀ i, L i ≈ hI₂.levelSubst i := fun i => by
        rw [hgL]
        exact Level.equivalence.trans (Level.ofNat_closedValue _)
          ((hls.trans hls₂.symm).getFin hI.levels hI₂.levels i)
      let P₁ := InstanceArgs.positionsIn names κ r Ss₁ νs' as₁
      let P₂ := InstanceArgs.positionsIn names κ r Ss₂ νs' as₂'
      let κ₁ := hI'.sort
      let κ₂ := hI₂.sort
      let cC : Name → Args 0 [] decl.varyingParams → Term 0 [] := fun D' bs =>
        .inst D' qs₀ lsL ps₀ ((as₀.uniform decl.varying).withVarying bs)
      let cB : Name → Args 0 [] decl.varyingParams → Term 0 [] := fun D' bs =>
        .inst D' qs₀ lsL ps₀
          (InstanceArgs.positionsIn names κ r Ss₁ νs' ((as₀.uniform decl.varying).withVarying bs))
      -- The arguments that vary of each side pair a source instance with a target instance.
      let I : Args 0 [] decl.varyingParams × Args 0 [] decl.varyingParams → Name → Term 0 [] →
          Term 0 [] → Prop := fun w D' b c =>
        ∃ bs₁ bs₂ : Args 0 [] decl.varyingParams,
          EqSubst sig ι ((decl.params hI.inst).atLevels ρ)
            ((a₁.uniform decl.varying).withVarying bs₁).toSubst
            ((a₂.uniform decl.varying).withVarying bs₂).toSubst ∧
          Term.LevelEquiv b (cB D' bs₁) ∧ Term.LevelEquiv c (cC D' bs₁) ∧
          Args.LevelEquiv bs₁ w.1 ∧ Args.LevelEquiv bs₂ w.2
      -- The maps of each side compute to the related terms.
      let ρr : Args 0 [] decl.varyingParams × Args 0 [] decl.varyingParams → Name →
          Term 0 [] × Term 0 [] → Term 0 [] × Term 0 [] → Prop := fun w D' a a' =>
        Computesι sig ι (.recursor Grade.one Grade.one Grade.one D' qs₀ ls₁ ps₀
          ((P₁.uniform decl.varying).withVarying w.1) a.1 κ₁ Cs₁ us₁) a'.1 ∧
        Computesι sig ι (.recursor Grade.one Grade.one Grade.one D' qs₀ ls₂' ps₀
          ((P₂.uniform decl.varying).withVarying w.2) a.2 κ₂ Cs₂ us₂) a'.2
      have hI₀ : I (P₁.varying decl.varying, P₂.varying decl.varying) D
          (.inst D qs₀ ls₀ ps₀ (InstanceArgs.positionsIn names κ r Ss₁ νs' as₀))
          (.inst D qs₀ ls₀ ps₀ as₀) := by
        refine ⟨as₀.varying decl.varying, as₂.varying decl.varying, ha, ?_, ?_, ?_, ?_⟩
        · dsimp only [cB]
          rw [InstanceArgs.withVarying_split]
          exact .inst D qs₀ ps₀ hL₀ (InstanceArgs.LevelEquiv.refl _)
        · dsimp only [cC]
          rw [InstanceArgs.withVarying_split]
          exact .inst D qs₀ ps₀ hL₀ (InstanceArgs.LevelEquiv.refl _)
        · show Args.LevelEquiv _
            ((InstanceArgs.positionsIn names κ r Ss₁ νs' as₁).varying decl.varying)
          rw [InstanceArgs.varying_positionsIn _ _ _ _ _ _ _ hu₁]
          exact (has₁.symm.split decl.varying).2
        · show Args.LevelEquiv _
            ((InstanceArgs.positionsIn names κ r Ss₂ νs' as₂').varying decl.varying)
          rw [InstanceArgs.varying_positionsIn _ _ _ _ _ _ _ hu₂]
          exact (has₂.symm.split decl.varying).2
      refine (fun hex => ?_) (Family.lfp_exists_at I ρr hEs.isPer hEt.isPer hbs.step hmt ?_ hI₀
        hrel)
      · obtain ⟨⟨z₁, z₂⟩, ⟨hz₁, hz₂⟩, hY⟩ := hex
        rw [InstanceArgs.withVarying_split] at hz₁ hz₂
        have hw₁ := (Computesι.redStar_iff hd (RedStar.recursor hv₁.1 hκ₁)).2 hz₁
        have hw₂ := (Computesι.redStar_iff hd (RedStar.recursor hv₂.1 hκ₂)).2 hz₂
        exact ⟨fun y₁ y₂ hy₁ hy₂ => ⟨z₁, z₂, (hy₁ z₁).2 hw₁, (hy₂ z₂).2 hw₂, hY hA₀⟩,
          fun hs' => absurd (hs.symm.trans hs') nofun⟩
      intro X Y hX hY _ IH w D' b c hb hI a hstep
      obtain ⟨bs₁, bs₂, hEqb, hbB, hcC, hw₁, hw₂⟩ := hI
      obtain ⟨v₁', v₂'⟩ := a
      obtain ⟨T', hT', rfl, con, hcon, fs₁, fs₂, hf₁, hf₂, hSf⟩ := hstep
      -- The source at the instance of the block at the values of the levels.
      have hEb : Es T'.name b (cB T'.name bs₁) := hEs.levelEquiv _ _ _ _ hb hbB
      have hSf' := (hbs X hX T' hT' con hcon _ _ hEb fs₁ fs₂).1 hSf
      have hTs := hSs X hX T' hT' con hcon lsL hIL _ ((hEs.isPer _).right hEb)
      obtain ⟨ts₁, ts₂, rfl, rfl⟩ := TelRel.exists_args hd hTs _ _ hSf'
      obtain ⟨i, j, hi, -⟩ := TypeDeclaration.exists_cases hT' hcon
      obtain ⟨_, _, _, _, _, rfl⟩ := hf₁
      obtain ⟨_, _, _, _, _, rfl⟩ := hf₂
      obtain ⟨rs₁, ws₁, hR₁, hred₁, hW₁⟩ := Term.Resumed.data_red h.interpret hI'
        hus₁ hut₁ hi
        ((P₁.uniform decl.varying).withVarying w.1) ts₁ (r' := Grade.one) (ς := Grade.one)
        (χ := Grade.one) hκ₁ (D' := T'.name)
      obtain ⟨rs₂, ws₂, hR₂, hred₂, hW₂⟩ := Term.Resumed.data_red h.interpret hI₂
        hus₂ hut₂ hi
        ((P₂.uniform decl.varying).withVarying w.2) ts₂ (r' := Grade.one) (ς := Grade.one)
        (χ := Grade.one) hκ₂ (D' := T'.name)
      refine ⟨(_, _), ⟨(Computesι.red_iff hd hred₁).2 (Whnf.ctor ..).computes,
        (Computesι.red_iff hd hred₂).2 (Whnf.ctor ..).computes⟩, fun hEc => ?_⟩
      -- The target at the instance of the block at the values of the levels.
      have hEc' : Et T'.name c (cC T'.name bs₁) := hEt.levelEquiv _ _ _ _ hEc hcC
      refine ((DataType.BlockBisim.step hbt) Y hY T'.name c _ hEc' _).2 ⟨T', hT', rfl, con, hcon,
        ws₁, ws₂, ⟨_, _, _, _, _, rfl⟩, ⟨_, _, _, _, _, rfl⟩, ?_⟩
      have hσ := InstanceArgs.positionsOf_toSubst (names := names) (κ := κ) (r := r) Ss₁ νs' _
        (InstanceArgs.instancesAt_withVarying decl.varying νs' hu₁ (has₁.instancesAt hia₁) bs₁)
      have hθ := InstanceArgs.positionsOf_toSubst (names := names) (κ := κ) (r := r) Ss₂ νs' _
        (InstanceArgs.instancesAt_withVarying decl.varying νs' hu₂ (has₂.instancesAt hia₂) bs₂)
      have hΘ₁ : Telescope.LevelEquiv (((con.fields hI.inst).substLevels L).subst
          ((as₀.uniform decl.varying).withVarying bs₁).toSubst)
          (con.fieldsAt hI.inst hI'.levelSubst ((as₁.uniform decl.varying).withVarying
            (((P₁.uniform decl.varying).withVarying w.1).varying decl.varying))) := by
        rw [InstanceArgs.varying_withVarying]
        exact Telescope.LevelEquiv.subst (InstanceArgs.LevelEquiv.toSubst
          (InstanceArgs.LevelEquiv.withVarying (has₁.symm.split decl.varying).1 hw₁))
          (Telescope.substLevels_levelEquiv hL₁ _)
      have hΘ₂ : Telescope.LevelEquiv (((con.fields hI.inst).substLevels L).subst
          ((as₂.uniform decl.varying).withVarying bs₂).toSubst)
          (con.fieldsAt hI.inst hI₂.levelSubst ((as₂'.uniform decl.varying).withVarying
            (((P₂.uniform decl.varying).withVarying w.2).varying decl.varying))) := by
        rw [InstanceArgs.varying_withVarying]
        exact Telescope.LevelEquiv.subst (InstanceArgs.LevelEquiv.toSubst
          (InstanceArgs.LevelEquiv.withVarying (has₂.symm.split decl.varying).1 hw₂))
          (Telescope.substLevels_levelEquiv hL₂ _)
      have hΘr₁ : Telescope.LevelEquiv (((con.fields hI.inst).substLevels L).subst
          (InstanceArgs.positionsIn names κ r Ss₁ νs'
            ((as₀.uniform decl.varying).withVarying bs₁)).toSubst)
          (con.fieldsAt hI.inst hI'.levelSubst ((P₁.uniform decl.varying).withVarying w.1)) := by
        rw [InstanceArgs.positionsIn_withVarying names κ r Ss₁ decl.varying νs' hu₁]
        exact Telescope.LevelEquiv.subst (InstanceArgs.LevelEquiv.toSubst
          (InstanceArgs.LevelEquiv.withVarying ((InstanceArgs.LevelEquiv.positionsIn names r
            κ.quality (Level.equivalence.refl _) (States.LevelEquiv.refl _) νs'
            has₁.symm).split decl.varying).1 hw₁))
          (Telescope.substLevels_levelEquiv hL₁ _)
      have hΘr₂ : Telescope.LevelEquiv (((con.fields hI.inst).substLevels L).subst
          (InstanceArgs.positionsIn names κ r Ss₂ νs'
            ((as₂.uniform decl.varying).withVarying bs₂)).toSubst)
          (con.fieldsAt hI.inst hI₂.levelSubst
            ((P₂.uniform decl.varying).withVarying w.2)) := by
        rw [InstanceArgs.positionsIn_withVarying names κ r Ss₂ decl.varying νs' hu₂]
        exact Telescope.LevelEquiv.subst (InstanceArgs.LevelEquiv.toSubst
          (InstanceArgs.LevelEquiv.withVarying ((InstanceArgs.LevelEquiv.positionsIn names r
            κ.quality (Level.equivalence.refl _) (States.LevelEquiv.refl _) νs'
            has₂.symm).split decl.varying).1 hw₂))
          (Telescope.substLevels_levelEquiv hL₂ _)
      refine (TelRel.resumed hd hEq hleaf (s := .type) (dnames := decl.names)
        (Lt := BlockFamily.leaf sig ι Y) (Ls := BlockFamily.leaf sig ι X)
        (P := decl.EqualInstances sig ι hI.toAsMany ρ as₀ as₂ a₁ a₂)
        (nv := decl.varying) (μ := Nest.ofArgs νs') L ?_ (fun h => nomatch h)
        (hSt Y hY T' hT' con hcon lsL hIL _ ((hEt.isPer _).right hEc')) decl.scope
        (con.fields hI.inst)
        (Nesting.ofArgs νs') (Nesting.ofArgs νs) _ _ _ _ rfl (fun _ => rfl)
        (Nesting.ofArgs_rel₃ hνs) hσ hθ (fun e x hx => (hpos₁ e x hx).2.2 T' hT' con hcon)
        (hgL ▸ hNTP T' hT' con hcon bs₁ bs₂ hEqb) _ hTs ts₁ ts₂ hSf' _ _ _ _ _ _ _ _ _ _ _ _ hΘ₁ hΘ₂
        hΘr₁ hΘr₂ hW₁ hW₂ hR₁ rfl hR₂ rfl).1
      -- The recursive fields: their recursive results are the maps at their instances.
      intro Ψ Λ σ σ' θ₂ θ₂' hσ' hθ' B D'' _ hBμ hBpos t₁' t₂' hX' hPB _ _ _ _ _ _ _ _ a₁r a₂r
        hBr₁ hBr₂ A' hA'
      obtain ⟨bs₁', bs₂', hEqb', hB₁, hB₂⟩ := hPB
      rw [TypeDeclaration.blockInstance_atLevels_toSubst] at hB₁ hB₂
      have e₁ := Term.subst_positionsOf L B hσ' hBpos
      have e₂ := Term.subst_positionsOf L B hθ' hBpos
      rw [hBμ] at e₁ e₂
      obtain ⟨lsx, ax, hBx, hlsx, haxs⟩ := hB₁.inst_inv_right
      obtain ⟨lsy, ay, hBy, -, hays⟩ := hB₂.inst_inv_right
      rw [hBx, Term.positionsIn_ofArgs_inst] at e₁
      rw [hBy, Term.positionsIn_ofArgs_inst] at e₂
      rw [e₁] at hBr₁ hX'
      rw [e₂] at hBr₂
      have hv₁ := Term.LevelEquiv.inst_varying (Δ := decl.uniformScope) (n := decl.varying) hBr₁
      have hv₂ := Term.LevelEquiv.inst_varying (Δ := decl.uniformScope) (n := decl.varying) hBr₂
      rw [InstanceArgs.varying_positionsIn _ _ _ _ _ _ _ hu₁] at hv₁
      rw [InstanceArgs.varying_positionsIn _ _ _ _ _ _ _ hu₂] at hv₂
      have hbs₁' : Args.LevelEquiv bs₁' (ax.varying decl.varying) :=
        InstanceArgs.varying_withVarying (as₀.uniform decl.varying) bs₁' ▸
          (haxs.symm.split decl.varying).2
      have hbs₂' : Args.LevelEquiv bs₂' (ay.varying decl.varying) :=
        InstanceArgs.varying_withVarying (as₂.uniform decl.varying) bs₂' ▸
          (hays.symm.split decl.varying).2
      obtain ⟨y₁, y₂, hy₁, hy₂, hXv⟩ := hX' _ (Term.LevelEquiv.refl _)
      obtain ⟨⟨z₁, z₂⟩, ⟨hz₁, hz₂⟩, hYz⟩ := IH (a₁r.varying decl.varying, a₂r.varying decl.varying)
        D'' _ A' (y₁, y₂) hXv ⟨bs₁', bs₂', hEqb', .inst D'' qs₀ ps₀ hlsx
          (InstanceArgs.LevelEquiv.positionsIn names r κ.quality (Level.equivalence.refl _)
            (States.LevelEquiv.refl _) νs' haxs), hA'.symm.trans hB₁, hbs₁'.trans hv₁,
          hbs₂'.trans hv₂⟩
      refine ⟨z₁, z₂, ?_, ?_, hYz⟩
      · rw [Term.recursorAt_motiveAt, InstanceArgs.uniform_withVarying]
        exact (Computesι.redStar_iff hd (RedStar.recursor hy₁.1 hκ₁)).2 hz₁
      · rw [Term.recursorAt_motiveAt, InstanceArgs.uniform_withVarying]
        exact (Computesι.redStar_iff hd (RedStar.recursor hy₂.1 hκ₂)).2 hz₂
  | .dataProp (decl := decl) (D := D) (T := T) (qs := qs₀) (ls := ls₀) (ps := ps₀) (as := as₀)
      (νs := νs) h hI hA _ hκ _ Et hEt hA₀ St hSt _ hbt hmt,
      _, hν, _, hP, _, _, _, t₁, t₂, w₁, w₂, hA₁, hA₂, h₁, h₂, ht => by
    subst hA
    cases hν with
    | @inst νs' _ _ hνs =>
      obtain ⟨ls₂, as₂, -, rfl, hls, a₁, a₂, -, ha, hNTP⟩ := NestPos.data_inv hd h hI hP
      obtain ⟨ls₁, as₁, rfl, hls₁, has₁⟩ := hA₁.symm.inst_inv_right
      obtain ⟨ls₂', as₂', rfl, hls₂, has₂⟩ := hA₂.symm.inst_inv_right
      have hI' := hI.levelEquiv hls₁.symm
      have hI₂ := hI.levelEquiv (hls.trans hls₂.symm)
      obtain ⟨Cs₁, us₁, rfl, hia₁, hpos₁, hus₁, hut₁⟩ :=
        h₁.inst_data hd.interpret h.interpret hI'
      obtain ⟨Cs₂, us₂, rfl, hia₂, hpos₂, hus₂, hut₂⟩ :=
        h₂.inst_data hd.interpret h.interpret hI₂
      simp only [Term.positionsIn] at ht
      obtain ⟨ns, Es, Ss, hEs, hEs₀, hSs, hbs, -, htrue⟩ := ValidEqTerm₀.dataProp_truth h
        hI.toAsMany hκ ht
      have hu₁ : ∀ (e : Scope.Entry) (x : Var decl.scope e), Nesting.ofArgs νs' x ≠ .plain →
          x.level < decl.uniformScope.length := fun e x hx => (hpos₁ e x hx).1
      have hu₂ : ∀ (e : Scope.Entry) (x : Var decl.scope e), Nesting.ofArgs νs' x ≠ .plain →
          x.level < decl.uniformScope.length := fun e x hx => (hpos₂ e x hx).1
      -- The instances of the block at the values of the levels of the instance.
      let ρ : Fin decl.levels → Nat := fun i => (hI.levelSubst i).closedValue
      let lsL : List (Level 0) := List.ofFn fun i => Level.ofNat (ρ i)
      have hlL : lsL.length = decl.levels := List.length_ofFn
      let L : Fin decl.levels → Level 0 := lsL.getFin hlL
      have hgL : L = fun i => Level.ofNat (ρ i) := List.getFin_ofFn _ hlL
      have hL₀ : Level.ListEquiv ls₀ lsL := Level.ListEquiv.of_getFin hI.levels hlL fun i => by
        show _ ≈ L i
        rw [hgL]
        exact Level.equivalence.symm (Level.ofNat_closedValue _)
      have hIL := hI.levelEquiv hL₀
      have hL₁ : ∀ i, L i ≈ hI'.levelSubst i := fun i => by
        rw [hgL]
        exact Level.equivalence.trans (Level.ofNat_closedValue _)
          (hls₁.symm.getFin hI.levels hI'.levels i)
      have hL₂ : ∀ i, L i ≈ hI₂.levelSubst i := fun i => by
        rw [hgL]
        exact Level.equivalence.trans (Level.ofNat_closedValue _)
          ((hls.trans hls₂.symm).getFin hI.levels hI₂.levels i)
      let P₁ := InstanceArgs.positionsIn names κ r Ss₁ νs' as₁
      let P₂ := InstanceArgs.positionsIn names κ r Ss₂ νs' as₂'
      let cC : Name → Args 0 [] decl.varyingParams → Term 0 [] := fun D' bs =>
        .inst D' qs₀ lsL ps₀ ((as₀.uniform decl.varying).withVarying bs)
      let cB : Name → Args 0 [] decl.varyingParams → Term 0 [] := fun D' bs =>
        .inst D' qs₀ lsL ps₀
          (InstanceArgs.positionsIn names κ r Ss₁ νs' ((as₀.uniform decl.varying).withVarying bs))
      -- The arguments that vary of each side pair a source instance with a target instance.
      let I : Args 0 [] decl.varyingParams × Args 0 [] decl.varyingParams → Name → Term 0 [] →
          Term 0 [] → Prop := fun w D' b c =>
        ∃ bs₁ bs₂ : Args 0 [] decl.varyingParams,
          EqSubst sig ι ((decl.params hI.inst).atLevels ρ)
            ((a₁.uniform decl.varying).withVarying bs₁).toSubst
            ((a₂.uniform decl.varying).withVarying bs₂).toSubst ∧
          Term.LevelEquiv b (cB D' bs₁) ∧ Term.LevelEquiv c (cC D' bs₁) ∧
          Args.LevelEquiv bs₁ w.1 ∧ Args.LevelEquiv bs₂ w.2
      have hI₀ : I (P₁.varying decl.varying, P₂.varying decl.varying) D
          (.inst D qs₀ ls₀ ps₀ (InstanceArgs.positionsIn names κ r Ss₁ νs' as₀))
          (.inst D qs₀ ls₀ ps₀ as₀) := by
        refine ⟨as₀.varying decl.varying, as₂.varying decl.varying, ha, ?_, ?_, ?_, ?_⟩
        · dsimp only [cB]
          rw [InstanceArgs.withVarying_split]
          exact .inst D qs₀ ps₀ hL₀ (InstanceArgs.LevelEquiv.refl _)
        · dsimp only [cC]
          rw [InstanceArgs.withVarying_split]
          exact .inst D qs₀ ps₀ hL₀ (InstanceArgs.LevelEquiv.refl _)
        · show Args.LevelEquiv _
            ((InstanceArgs.positionsIn names κ r Ss₁ νs' as₁).varying decl.varying)
          rw [InstanceArgs.varying_positionsIn _ _ _ _ _ _ _ hu₁]
          exact (has₁.symm.split decl.varying).2
        · show Args.LevelEquiv _
            ((InstanceArgs.positionsIn names κ r Ss₂ νs' as₂').varying decl.varying)
          rw [InstanceArgs.varying_positionsIn _ _ _ _ _ _ _ hu₂]
          exact (has₂.symm.split decl.varying).2
      -- Each recursor is read at a universe of types: the truths ignore the terms it computes.
      let κT : Universe 0 := ⟨.type, Level.ofNat 0⟩
      refine (fun hex => ?_) (Family.lfp_exists_at I (fun _ _ (_ _ : Unit) => True) hEs.isPer
        hEt.isPer (DataType.BlockBisim.truthStep hbs) hmt ?_ hI₀ htrue)
      · obtain ⟨_, -, hY⟩ := hex
        exact ⟨fun _ _ _ _ => hY hA₀, fun _ _ _ => hY hA₀⟩
      intro X Y hX hY _ IH w D' b c hb hI _ hstep
      obtain ⟨bs₁, bs₂, hEqb, hbB, hcC, hw₁, hw₂⟩ := hI
      obtain ⟨T', hT', rfl, con, hcon, fs, hSf⟩ := hstep
      -- The source at the instance of the block at the values of the levels.
      have hEb : Es T'.name b (cB T'.name bs₁) := hEs.levelEquiv _ _ _ _ hb hbB
      have hSf' := (hbs X hX T' hT' con hcon _ _ hEb fs fs).1 hSf
      have hTs := hSs X hX T' hT' con hcon lsL hIL _ ((hEs.isPer _).right hEb)
      obtain ⟨ts, -, rfl, -⟩ := TelRel.exists_args hd hTs _ _ hSf'
      obtain ⟨i, j, hi, -⟩ := TypeDeclaration.exists_cases hT' hcon
      obtain ⟨rs₁, ws₁, hR₁, -, hW₁⟩ := Term.Resumed.data_red h.interpret hI' hus₁
        hut₁ hi
        ((P₁.uniform decl.varying).withVarying w.1) ts (r' := Grade.one) (ς := Grade.one)
        (χ := Grade.one) (κ' := κT) rfl (D' := T'.name) (qs'' := qs₀) (ls'' := ls₀) (ps'' := ps₀)
        (as'' := as₀) (Cs := Cs₁)
      obtain ⟨rs₂, ws₂, hR₂, -, hW₂⟩ := Term.Resumed.data_red h.interpret hI₂ hus₂
        hut₂ hi
        ((P₂.uniform decl.varying).withVarying w.2) ts (r' := Grade.one) (ς := Grade.one)
        (χ := Grade.one) (κ' := κT) rfl (D' := T'.name) (qs'' := qs₀) (ls'' := ls₀) (ps'' := ps₀)
        (as'' := as₀) (Cs := Cs₂)
      refine ⟨(), trivial, fun hEc => ?_⟩
      -- The target at the instance of the block at the values of the levels.
      have hEc' : Et T'.name c (cC T'.name bs₁) := hEt.levelEquiv _ _ _ _ hEc hcC
      refine ((DataType.BlockBisim.truthStep hbt) Y hY T'.name c _ hEc' ()).2
        ⟨T', hT', rfl, con, hcon, ws₁, ?_⟩
      have hσ := InstanceArgs.positionsOf_toSubst (names := names) (κ := κ) (r := r) Ss₁ νs' _
        (InstanceArgs.instancesAt_withVarying decl.varying νs' hu₁ (has₁.instancesAt hia₁) bs₁)
      have hθ := InstanceArgs.positionsOf_toSubst (names := names) (κ := κ) (r := r) Ss₂ νs' _
        (InstanceArgs.instancesAt_withVarying decl.varying νs' hu₂ (has₂.instancesAt hia₂) bs₂)
      have hΘ₁ : Telescope.LevelEquiv (((con.fields hI.inst).substLevels L).subst
          ((as₀.uniform decl.varying).withVarying bs₁).toSubst)
          (con.fieldsAt hI.inst hI'.levelSubst ((as₁.uniform decl.varying).withVarying
            (((P₁.uniform decl.varying).withVarying w.1).varying decl.varying))) := by
        rw [InstanceArgs.varying_withVarying]
        exact Telescope.LevelEquiv.subst (InstanceArgs.LevelEquiv.toSubst
          (InstanceArgs.LevelEquiv.withVarying (has₁.symm.split decl.varying).1 hw₁))
          (Telescope.substLevels_levelEquiv hL₁ _)
      have hΘ₂ : Telescope.LevelEquiv (((con.fields hI.inst).substLevels L).subst
          ((as₂.uniform decl.varying).withVarying bs₂).toSubst)
          (con.fieldsAt hI.inst hI₂.levelSubst ((as₂'.uniform decl.varying).withVarying
            (((P₂.uniform decl.varying).withVarying w.2).varying decl.varying))) := by
        rw [InstanceArgs.varying_withVarying]
        exact Telescope.LevelEquiv.subst (InstanceArgs.LevelEquiv.toSubst
          (InstanceArgs.LevelEquiv.withVarying (has₂.symm.split decl.varying).1 hw₂))
          (Telescope.substLevels_levelEquiv hL₂ _)
      have hΘr₁ : Telescope.LevelEquiv (((con.fields hI.inst).substLevels L).subst
          (InstanceArgs.positionsIn names κ r Ss₁ νs'
            ((as₀.uniform decl.varying).withVarying bs₁)).toSubst)
          (con.fieldsAt hI.inst hI'.levelSubst ((P₁.uniform decl.varying).withVarying w.1)) := by
        rw [InstanceArgs.positionsIn_withVarying names κ r Ss₁ decl.varying νs' hu₁]
        exact Telescope.LevelEquiv.subst (InstanceArgs.LevelEquiv.toSubst
          (InstanceArgs.LevelEquiv.withVarying ((InstanceArgs.LevelEquiv.positionsIn names r
            κ.quality (Level.equivalence.refl _) (States.LevelEquiv.refl _) νs'
            has₁.symm).split decl.varying).1 hw₁))
          (Telescope.substLevels_levelEquiv hL₁ _)
      have hΘr₂ : Telescope.LevelEquiv (((con.fields hI.inst).substLevels L).subst
          (InstanceArgs.positionsIn names κ r Ss₂ νs'
            ((as₂.uniform decl.varying).withVarying bs₂)).toSubst)
          (con.fieldsAt hI.inst hI₂.levelSubst
            ((P₂.uniform decl.varying).withVarying w.2)) := by
        rw [InstanceArgs.positionsIn_withVarying names κ r Ss₂ decl.varying νs' hu₂]
        exact Telescope.LevelEquiv.subst (InstanceArgs.LevelEquiv.toSubst
          (InstanceArgs.LevelEquiv.withVarying ((InstanceArgs.LevelEquiv.positionsIn names r
            κ.quality (Level.equivalence.refl _) (States.LevelEquiv.refl _) νs'
            has₂.symm).split decl.varying).1 hw₂))
          (Telescope.substLevels_levelEquiv hL₂ _)
      refine (TelRel.resumed hd hEq hleaf (s := .prop) (dnames := decl.names)
        (Lt := BlockTruths.leaf Y) (Ls := BlockTruths.leaf X)
        (P := decl.EqualInstances sig ι hI.toAsMany ρ as₀ as₂ a₁ a₂) (nv := decl.varying)
        (μ := Nest.ofArgs νs') L ?_ (fun _ _ _ _ _ _ _ h => h)
        (hSt Y hY T' hT' con hcon lsL hIL _ ((hEt.isPer _).right hEc')) decl.scope
        (con.fields hI.inst) (Nesting.ofArgs νs') (Nesting.ofArgs νs) _ _ _ _ rfl (fun _ => rfl)
        (Nesting.ofArgs_rel₃ hνs) hσ hθ (fun e x hx => (hpos₁ e x hx).2.2 T' hT' con hcon)
        (hgL ▸ hNTP T' hT' con hcon bs₁ bs₂ hEqb) _ hTs ts ts hSf' _ _ _ _ _ _ _ _ _ _ _ _ hΘ₁ hΘ₂
        hΘr₁ hΘr₂ hW₁ hW₂ hR₁ rfl hR₂ rfl).2 rfl
      -- The recursive fields: the truths of their instances.
      intro Ψ Λ σ σ' θ₂ θ₂' hσ' hθ' B D'' _ hBμ hBpos t₁' t₂' hX' hPB _ _ _ _ _ _ _ _ a₁r a₂r
        hBr₁ hBr₂ A' hA'
      obtain ⟨bs₁', bs₂', hEqb', hb', hc', hv₁, hv₂⟩ :=
        TypeDeclaration.EqualInstances.positions_inv hu₁ hσ' hθ' L hBμ hBpos hPB hBr₁ hBr₂
      obtain ⟨_, -, hYz⟩ := IH (a₁r.varying decl.varying, a₂r.varying decl.varying) D'' _ A' ()
        (hX' _ (Term.LevelEquiv.refl _)) ⟨bs₁', bs₂', hEqb', hb', hA'.symm.trans hc', hv₁, hv₂⟩
      exact hYz
termination_by structural h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => h

/-- The observations `o₁` and `o₂` are related by the equality `S` of the destructors `d̄` at the
nestings `ν` of their scope, whose positions hold the relation `R`, when the observation by each
destructor, at equal arguments and at the observations `f₁` and `f₂` by the destructors before it,
computes as the resumption of equal observations, as `NestRel.resumed` asks, or, at a recursive
destructor, when the relation `Lf` of the block relates the observations; at propositions, `S`
relates any observations. -/
theorem NestDesRel.resumed (hd : sig.Distinct) {E : IndexRel (Term 0 [])} {R : Name → NestLeaf}
    (hEq : ∀ D A₁ A₂, E D A₁ A₂ → ∀ v k, Computesι sig ι A₁ v → ¬v.IsTypeOfSort sig .prop k)
    (hleaf : ∀ χ' D A₁ A₂ A₁' A₂' x₁ x₂ y₁ y₂, E D A₁ A₂ → Term.LevelEquiv A₁ A₁' →
      Term.LevelEquiv A₂ A₂' →
      ValidEqTerm₀ sig ι x₁ x₂ (Term.positionAt names κ r χ' Ss₁ D A₁) →
      (∀ z, Computesι sig ι y₁ z ↔
        Computesι sig ι (Term.observed names (some D) r qs ls ps A₁' Ss₁ gs₁ κ χ' x₁) z) →
      (∀ z, Computesι sig ι y₂ z ↔
        Computesι sig ι (Term.observed names (some D) r qs ls ps A₂' Ss₂ gs₂ κ χ' x₂) z) →
      R D A₁ y₁ y₂)
    {mark : Name → Option NestLeaf} {dnames : List Name} {D₀ : Name} {Lf : Name → NestLeaf}
    (hmark : mark = Nest.marks dnames Lf) {Pb : Name → Term 0 [] → Term 0 [] → Prop} {n : Nat}
    {s : Quality} :
    {Γ : Scope} → {nms : List Name} → {ds : Destructors 0 Γ nms} →
      {ν' : Nesting NestLeaf Γ} → {θ₁ θ₂ : Subst 0 [] Γ} → {S : ObsRel} →
      NestDesRel sig ι n (fun m _ => levelRel sig ι m) s mark @ν' ds @θ₁ S →
      ds.Direct dnames D₀ →
      ∀ {ν : Nesting Name Γ}, Nesting.Rel (fun D Y => Y = R D) @ν @ν' →
      NestDesPos sig ι E .map Pb (Nest.marks dnames id) (Nest.marks dnames id) @ν @ν ds @θ₁
        @θ₂ →
      ∀ {o₁ o₂ f₁ f₂ : Observations},
      (∀ (d : Name) (p q ς : Grade) (ps' : List Parameter) (Ξ : Scope) (Θ : Telescope 0 Ξ ps')
        (B : Term 0 (Ξ.extend ps'.length)) (ψ : ResultOwnership Grade ps'.length)
        (hpos : ds.Pos d p q ς Ξ Θ B ψ), B.blockNest dnames = .plain → ∀ (ts us : Args 0 [] ps'),
        EqSubst sig ι (Context.empty.append (Θ.subst (hpos.obsSubst f₁ θ₁)))
          ts.toSubst us.toSubst →
        hpos.sort.quality ≤ s →
        ResumedObservation sig ι names r qs ls ps κ Grade.one Ss₁ Ss₂ gs₁ gs₂
          (B.nest (fun _ => none) (Nesting.liftN ps'.length (hpos.nesting @ν)))
          (B.subst (Subst.append (hpos.obsSubst f₁ θ₁) ts.toSubst))
          (B.subst (Subst.append (hpos.obsSubst f₂ θ₂) us.toSubst))
          hpos.sort.quality ((f₁ d ps').subst ts.toSubst) ((f₂ d ps').subst us.toSubst)
          ((o₁ d ps').subst ts.toSubst) ((o₂ d ps').subst us.toSubst)) →
      (∀ {d : Name} {p q ς : Grade} {ps' : List Parameter} {Ξ : Scope} {Θ : Telescope 0 Ξ ps'}
        {B : Term 0 (Ξ.extend ps'.length)} {ψ : ResultOwnership Grade ps'.length}
        (hpos : ds.Pos d p q ς Ξ Θ B ψ), B.blockNest dnames = .direct D₀ →
        ∀ (ts us : Args 0 [] ps'),
        EqSubst sig ι (Context.empty.append (Θ.subst (hpos.obsSubst f₁ θ₁)))
          ts.toSubst us.toSubst →
        (∃ k, (B.subst (Subst.append (hpos.obsSubst f₁ θ₁) ts.toSubst)).IsTypeOfSort sig
          hpos.sort.quality k) →
        Lf D₀ (B.subst (Subst.append (hpos.obsSubst f₁ θ₁) ts.toSubst))
            ((o₁ d ps').subst ts.toSubst) ((o₂ d ps').subst us.toSubst) ∧
          (hpos.sort.quality = .prop → ∀ x y,
            Lf D₀ (B.subst (Subst.append (hpos.obsSubst f₁ θ₁) ts.toSubst)) x y)) →
      S o₁ o₂ ∧ (s = .prop → ∀ o o', S o o')
  | _, _, _, _, _, _, _, .nil, _, _, _, _, _, _, _, _, _, _ => by
    exact ⟨trivial, fun _ _ _ => trivial⟩
  | _, _, _, ν', θ₁, θ₂, _,
      .cons (d := d) (ps := ps') (p := p) (q := q) (ς := ς) (Θ := Θ) (B := B) (κ := κ') (ψ := ψ)
        (ds := ds) (SΘ := SΘ) hν' hΘ F hF hκ hBresp G hG hresp _,
      hdir, ν, hν, hP, o₁, o₂, f₁, f₂, hv, hrv => by
    have ih := levelRel_isPer_lt (ι := ι) hd n
    have hB : B.blockNest dnames = .plain := hdir.cons_inv.1.resolve_right fun hB => by
      have h := (Term.nest_marks_of_blockNest_direct dnames Lf (Nesting.liftN ps'.length @ν') hB).1
      rw [← hmark, hν'] at h
      exact nomatch h
    have hm₀ : B.nest mark (Nesting.liftN ps'.length ν') =
        B.nest (fun _ => none) (Nesting.liftN ps'.length ν') := by
      rw [hmark]
      exact Term.nest_marks_of_blockNest dnames Lf (fun _ _ => rfl) _ B hB
    have hνB := Term.nest_rel_of_nest_eq (Nesting.liftN_rel₃ ps'.length hν) B hm₀
    have hqs : κ'.quality = .prop ∨ κ'.quality = .type := by cases κ'.quality <;> simp
    have hplain : B.nest (fun _ => none) (Nesting.liftN ps'.length ν) = .plain :=
      hνB.eq_plain.1.1 hν'
    have hSp := TelRel.isPer hd ih (fun _ => .plain) hΘ
    have hFp : ∀ ts : Args 0 [] ps', SΘ ts.terms ts.terms → IsPer (F ts.terms) :=
      fun ts hts => NestRel.isPer hd ih .plain (hF ts hts)
    have hEp := AbstractionRel.isPer hSp hFp hBresp
    have hprop : κ'.quality = .prop → ∀ ts : Args 0 [] ps', SΘ ts.terms ts.terms →
        ComputesToProp sig ι (B.subst (Subst.append θ₁ ts.toSubst)) :=
      fun hq ts hts => by
        cases hF ts hts with
        | plain hA hF' => exact ⟨_, hA, hF'.isProp hq⟩
    -- The data at two equal arguments, where the resumptions are the observations.
    have data : ∀ ts us : Args 0 [] ps', SΘ ts.terms us.terms →
        ∃ x₁ x₂, ValidEqTerm₀ sig ι x₁ x₂
            (B.subst (Subst.append θ₁ ts.toSubst)) ∧
          (κ'.quality = .type →
            (∀ z, Computesι sig ι ((f₁ d ps').subst ts.toSubst) z ↔ Computesι sig ι x₁ z) ∧
            (∀ z, Computesι sig ι ((f₂ d ps').subst us.toSubst) z ↔ Computesι sig ι x₂ z) ∧
            (∀ z, Computesι sig ι ((o₁ d ps').subst ts.toSubst) z ↔ Computesι sig ι x₁ z) ∧
            ∀ z, Computesι sig ι ((o₂ d ps').subst us.toSubst) z ↔ Computesι sig ι x₂ z) :=
      fun ts us hts => by
        obtain ⟨_, _, x₁, x₂, w₁, w₂, -, -, h₁, h₂, hx, hc⟩ :=
          hv d p q ς ps' _ Θ B ψ .here hB ts us ((TelRel.eqSubst_iff_plain hd hΘ ts us).1 hts) hκ
        simp only [Destructors.Pos.nesting] at h₁ h₂ hx
        rw [hplain] at h₁ h₂ hx
        cases h₁
        cases h₂
        simp only [Term.positionsIn] at hx
        exact ⟨x₁, x₂, hx, hc⟩
    -- The relation of the result relates the terms that compute as equal observations.
    have hrel : ∀ ts us : Args 0 [] ps', SΘ ts.terms us.terms → ∀ y₁ y₂ x₁ x₂,
        ValidEqTerm₀ sig ι x₁ x₂ (B.subst (Subst.append θ₁ ts.toSubst)) →
        (κ'.quality = .type →
          (∀ z, Computesι sig ι y₁ z ↔ Computesι sig ι x₁ z) ∧
          ∀ z, Computesι sig ι y₂ z ↔ Computesι sig ι x₂ z) →
        F ts.terms y₁ y₂ := fun ts us hts y₁ y₂ x₁ x₂ hx hc => by
      cases hF ts (hSp.left hts) with
      | plain hA hF' =>
        refine (hF'.congr_computes ?_).2 (hF'.of_validEqTerm hA hx)
        rcases hqs with hq | hq
        · exact .inl hq
        · exact .inr (hc hq)
    have hfo : AbstractionRel SΘ F (f₁ d ps') (o₁ d ps') := fun ts us hts => by
      obtain ⟨x₁, x₂, hx, hc⟩ := data ts us hts
      obtain ⟨x₁', x₂', hx', hc'⟩ := data us us (hSp.right hts)
      have h₁ := hrel ts us hts _ ((f₂ d ps').subst us.toSubst) x₁ x₂ hx
        fun hq => ⟨(hc hq).1, (hc hq).2.1⟩
      have h₂ := (hBresp _ _ hts _ _).2 (hrel us us (hSp.right hts) ((o₁ d ps').subst us.toSubst)
        ((f₂ d ps').subst us.toSubst) x₁' x₂' hx' fun hq => ⟨(hc' hq).2.2.1, (hc' hq).2.1⟩)
      exact (hFp ts (hSp.left hts)).trans h₁ ((hFp ts (hSp.left hts)).symm h₂)
    have hPtail : NestDesPos sig ι E .map Pb (Nest.marks dnames id) (Nest.marks dnames id)
        (Nesting.lift (e := .secondOrder ps' ψ) @ν)
        (Nesting.lift (e := .secondOrder ps' ψ) @ν) ds
        (Subst.snoc (e := .secondOrder ps' ψ) θ₁ (f₁ d ps'))
        (Subst.snoc (e := .secondOrder ps' ψ) θ₂ (f₂ d ps')) := by
      cases hP with
      | recursive hy₁ => simp [Term.blockNest, Term.nest, hy₁] at hB
      | nested _ _ hG' => exact hG' _ _
      | cons _ _ hG' =>
        refine hG' _ _ fun τ₁ τ₂ hτ => ?_
        obtain ⟨ts, rfl⟩ := Subst.exists_args ps' @τ₁
        obtain ⟨us, rfl⟩ := Subst.exists_args ps' @τ₂
        have hts := (TelRel.eqSubst_iff_plain hd hΘ ts us).2 hτ
        obtain ⟨x₁, x₂, hx, hc⟩ := data ts us hts
        rcases hqs with hq | hq
        · exact hx.prop_any hd (hprop hq ts (hSp.left hts))
        · exact (((hx.congr_computes hd (.inr fun z => ((hc hq).1 z).symm)).symm.congr_computes
            hd (.inr fun z => ((hc hq).2.1 z).symm))).symm
    have hrec := NestDesRel.resumed hd hEq hleaf hmark (hG (f₁ d ps') (hEp.left hfo))
      hdir.cons_inv.2 (Nesting.lift_rel₃ hν) hPtail (o₁ := o₁) (o₂ := o₂)
      (fun d' p' q' ς' ps'' Ξ' Θ' B' ψ' hpos => hv d' p' q' ς' ps'' Ξ' Θ' B' ψ' (.there hpos))
      fun hpos => hrv (.there hpos)
    refine ⟨⟨fun ts us hts => ?_, (hresp _ _ hfo o₁ o₂).1 hrec.1⟩, fun hs o o' => ?_⟩
    · obtain ⟨x₁, x₂, hx, hc⟩ := data ts us hts
      exact hrel ts us hts _ _ x₁ x₂ hx fun hq => ⟨(hc hq).2.2.1, (hc hq).2.2.2⟩
    · have hq : κ'.quality = .prop := by
        subst hs
        revert hκ
        show κ'.quality ≤ .prop → _
        cases κ'.quality
        · exact fun h => absurd h (by decide)
        · exact fun _ => rfl
      have hany : ∀ g g' : Term 0 (Scope.extend [] ps'.length), AbstractionRel SΘ F g g' :=
        fun g g' ts us hts => by
          obtain ⟨x₁, x₂, hx, -⟩ := data ts us hts
          exact hrel ts us hts _ _ x₁ x₂ hx fun h => absurd (hq.symm.trans h) (by decide)
      exact ⟨hany _ _, (hresp _ _ (hany (f₁ d ps') (o d ps')) o o').1 (hrec.2 hs o o')⟩
  | _, _, _, ν', θ₁, θ₂, _,
      .nested (d := d) (ps := ps') (p := p) (q := q) (ς := ς) (Θ := Θ) (B := B) (κ := κ') (ψ := ψ)
        (ds := ds) (SΘ := SΘ) hν' hΘ F hF hκ hBresp G hG hκB,
      hdir, ν, hν, hP, o₁, o₂, f₁, f₂, hv, hrv => by
    have ih := levelRel_isPer_lt (ι := ι) hd n
    have hqs : κ'.quality = .prop ∨ κ'.quality = .type := by cases κ'.quality <;> simp
    have hmk : B.nest (Nest.marks dnames id) (Nesting.liftN ps'.length ν) ≠ .plain := by
      rcases hdir.cons_inv.1 with hB | hB
      · rw [Term.nest_marks_of_blockNest dnames id (fun _ _ => rfl) _ B hB]
        rw [hmark, Term.nest_marks_of_blockNest dnames Lf (fun _ _ => rfl) _ B hB] at hν'
        exact fun h => hν' ((Term.nest_rel₃ (Nesting.liftN_rel₃ ps'.length hν) B).eq_plain.1.2 h)
      · rw [(Term.nest_marks_of_blockNest_direct dnames id _ hB).1]
        exact nofun
    have hSp := TelRel.isPer hd ih (fun _ => .plain) hΘ
    have hPos : B.blockNest dnames = .plain → ∀ ts us : Args 0 [] ps', SΘ ts.terms us.terms →
        NestPos sig ι E .map (B.nest (fun _ => none) (Nesting.liftN ps'.length ν))
          (B.nest (fun _ => none) (Nesting.liftN ps'.length ν))
          (B.subst (Subst.append θ₁ ts.toSubst))
          (B.subst (Subst.append θ₂ us.toSubst)) := fun hB ts us hts => by
      cases hP with
      | cons hν₁ _ _ =>
        exact absurd hν₁ hmk
      | recursive hy₁ => simp [Term.blockNest, Term.nest, hy₁] at hB
      | nested _ hP _ =>
        have h := hP _ _ ((TelRel.eqSubst_iff_plain hd hΘ ts us).1 hts)
        exact h
    have hPtail : NestDesPos sig ι E .map Pb (Nest.marks dnames id) (Nest.marks dnames id)
        (Nesting.lift (e := .secondOrder ps' ψ) @ν)
        (Nesting.lift (e := .secondOrder ps' ψ) @ν) ds
        (Subst.snoc (e := .secondOrder ps' ψ) θ₁ (f₁ d ps'))
        (Subst.snoc (e := .secondOrder ps' ψ) θ₂ (f₂ d ps')) := by
      cases hP with
      | cons hν₁ _ _ =>
        exact absurd hν₁ hmk
      | recursive _ _ _ hG' => exact hG' _ _
      | nested _ _ hG' => exact hG' _ _
    have hres : ∀ ts us : Args 0 [] ps', SΘ ts.terms us.terms →
        (κ'.quality = .type → F ts.terms ((o₁ d ps').subst ts.toSubst)
          ((o₂ d ps').subst us.toSubst)) ∧
        (κ'.quality = .prop → ∀ x y, F ts.terms x y) := fun ts us hts => by
      have hsort := hκB ts (hSp.left hts)
      have hF' := hF ts (hSp.left hts)
      rcases hdir.cons_inv.1.symm with hB | hB
      · have hl := hrv .here hB ts us ((TelRel.eqSubst_iff_plain hd hΘ ts us).1 hts) hsort
        rw [hmark,
          (Term.nest_marks_of_blockNest_direct dnames Lf (Nesting.liftN ps'.length @ν') hB).1]
          at hF'
        simp only [Destructors.Pos.obsSubst] at hl
        generalize B.subst (Subst.append θ₁ ts.toSubst) = A at hF' hl
        generalize F ts.terms = F' at hF' ⊢
        cases hF'
        exact ⟨fun _ => hl.1, hl.2⟩
      have hm₀ : B.nest mark (Nesting.liftN ps'.length ν') =
          B.nest (fun _ => none) (Nesting.liftN ps'.length ν') := by
        rw [hmark]
        exact Term.nest_marks_of_blockNest dnames Lf (fun _ _ => rfl) _ B hB
      obtain ⟨_, _, x₁, x₂, w₁, w₂, hA₁, hA₂, h₁, h₂, hx, hc⟩ :=
        hv d p q ς ps' _ Θ B ψ .here hB ts us ((TelRel.eqSubst_iff_plain hd hΘ ts us).1 hts) hκ
      have ih' := NestRel.resumed hd hEq hleaf (hF ts (hSp.left hts))
        (Term.nest_rel_of_nest_eq (Nesting.liftN_rel₃ ps'.length hν) B hm₀)
        (hPos hB ts us hts) hA₁
        hA₂ h₁ h₂ hx
      exact ⟨fun hq => ih'.1 _ _ (hc hq).2.2.1 (hc hq).2.2.2, ih'.2⟩
    have hrec := NestDesRel.resumed hd hEq hleaf hmark (hG (f₁ d ps')) hdir.cons_inv.2
      (Nesting.lift_rel₃ hν) hPtail (o₁ := o₁) (o₂ := o₂)
      (fun d' p' q' ς' ps'' Ξ' Θ' B' ψ' hpos => hv d' p' q' ς' ps'' Ξ' Θ' B' ψ' (.there hpos))
      fun hpos => hrv (.there hpos)
    have hqs' : κ'.quality = .prop ∨ κ'.quality = .type := by cases κ'.quality <;> simp
    refine ⟨⟨fun ts us hts => ?_, hrec.1⟩, fun hs o o' => ⟨fun ts us hts => ?_, hrec.2 hs o o'⟩⟩
    · rcases hqs' with hq | hq
      · exact (hres ts us hts).2 hq _ _
      · exact (hres ts us hts).1 hq
    · have hq : κ'.quality = .prop := by
        subst hs
        revert hκ
        show κ'.quality ≤ .prop → _
        cases κ'.quality
        · exact fun h => absurd h (by decide)
        · exact fun _ => rfl
      exact (hres ts us hts).2 hq _ _
termination_by structural _ _ _ _ _ _ _ h => h


/-- The terms `w̄₁` and `w̄₂` that rebuild two constructors of a data type from equal terms `t̄₁`
and `t̄₂` of their fields `Θ`, at the levels `L`, are related by the equality `S` of the fields at
the substitution `σ` of their scope, whose variables have the nestings `Λ`, whose positions hold
the relation `R`, and whose recursive fields hold `Lt`.
The terms of the fields are equal at the substitution `σ'` that gives the types of the positions of
`σ`, where the recursive fields hold `Ls`, and `hrec` relates the recursive results of the recursive
fields.
At propositions, where `Lt` relates any two terms when it relates two, `S` also relates `w̄₁` to
itself: it holds the truth of the proposition. -/
theorem TelRel.resumed (hd : sig.Distinct) {E : IndexRel (Term 0 [])} {R : Name → NestLeaf}
    (hEq : ∀ D A₁ A₂, E D A₁ A₂ → ∀ v k, Computesι sig ι A₁ v → ¬v.IsTypeOfSort sig .prop k)
    (hleaf : ∀ χ' D A₁ A₂ A₁' A₂' x₁ x₂ y₁ y₂, E D A₁ A₂ → Term.LevelEquiv A₁ A₁' →
      Term.LevelEquiv A₂ A₂' →
      ValidEqTerm₀ sig ι x₁ x₂ (Term.positionAt names κ r χ' Ss₁ D A₁) →
      (∀ z, Computesι sig ι y₁ z ↔
        Computesι sig ι (Term.observed names (some D) r qs ls ps A₁' Ss₁ gs₁ κ χ' x₁) z) →
      (∀ z, Computesι sig ι y₂ z ↔
        Computesι sig ι (Term.observed names (some D) r qs ls ps A₂' Ss₂ gs₂ κ χ' x₂) z) →
      R D A₁ y₁ y₂)
    {n n' : Nat} {s s' : Quality} {dnames : List Name} {Lt Ls : Name → NestLeaf}
    {P : Name → Term 0 [] → Term 0 [] → Prop} {nv : Nat} {μ : Nest Name}
    {v₁ v₂ : Lifting.Variables} {ρ₁ ρ₂ : Lifting 0 [] []}
    {φ₁ φ₂ : Name → Term 0
      ((Scope.extend [] (List.replicate nv (⟨.zero, .zero⟩ : Parameter)).length).extend 1)}
    {k' : Nat} (L : Fin k' → Level 0) {marks : Name → Nat → Prop}
    (hrec : ∀ {Ψ : Scope} (Λ : Nesting Name Ψ) (σ σ' θ₂ θ₂' : Subst 0 [] Ψ),
      Subst.PositionsOf names κ r Grade.one Ss₁ Λ σ σ' →
      Subst.PositionsOf names κ r Grade.one Ss₂ Λ θ₂ θ₂' →
      ∀ (B : Term k' Ψ) (D : Name), B.blockNest dnames = .direct D →
      B.nest (fun _ => none) @Λ = μ →
      (∀ (e : Scope.Entry) (x : Var Ψ e), Λ x ≠ .plain → Term.Positive marks x B) →
      ∀ t₁ t₂, Ls D ((B.substLevels L).subst σ') t₁ t₂ →
      P D ((B.substLevels L).subst σ) ((B.substLevels L).subst θ₂) →
      ∀ {Ξ₁ Ξ₂ : Scope} {qs₁ qs₂ : List Quality} {ls₁ ls₂ : List (Level 0)} {ps₁ ps₂ : List Grade}
        (a₁ : InstanceArgs 0 [] (Ξ₁.extend nv)) (a₂ : InstanceArgs 0 [] (Ξ₂.extend nv)),
        Term.LevelEquiv ((B.substLevels L).subst σ') (.inst D qs₁ ls₁ ps₁ a₁) →
        Term.LevelEquiv ((B.substLevels L).subst θ₂') (.inst D qs₂ ls₂ ps₂ a₂) →
        Lt D ((B.substLevels L).subst σ) ((φ₁ D).motiveAt (a₁.varying nv) t₁)
          ((φ₂ D).motiveAt (a₂.varying nv) t₂))
    (hLt : s = .prop → ∀ D A x₁ y₁ x₂ y₂, Lt D A x₁ y₁ → Lt D A x₂ y₂) :
    {pps : List Parameter} → {Θt : Telescope 0 [] pps} → {rs : Nat → Nest NestLeaf} →
      {St : FieldsRel} → TelRel sig ι n (fun m _ => levelRel sig ι m) s rs Θt St →
      ∀ (Ψ : Scope) (Θ : Telescope k' Ψ pps) (Λ : Nesting Name Ψ) (Λl : Nesting NestLeaf Ψ)
        (σ σ' θ₂ θ₂' : Subst 0 [] Ψ), Θt = (Θ.substLevels L).subst σ →
      (∀ i, rs i = ((Θ.nestIn (Nest.marks dnames Lt) @Λl)[i]?).getD .plain) →
      Nesting.Rel (fun D Y => Y = R D) @Λ @Λl →
      Subst.PositionsOf names κ r Grade.one Ss₁ Λ σ σ' →
      Subst.PositionsOf names κ r Grade.one Ss₂ Λ θ₂ θ₂' →
      (∀ (e : Scope.Entry) (x : Var Ψ e), Λ x ≠ .plain → Telescope.Positive marks x Θ) →
      NestTelPos sig ι E .map P (Nest.marks dnames id) (Nest.marks dnames id) @Λ @Λ
        (Θ.substLevels L) @σ @θ₂ →
      ∀ (Ss' : FieldsRel), TelRel sig ι n' (fun m _ => levelRel sig ι m) s'
        (fun i => (((Θ.nest dnames)[i]?).getD .plain).map Ls) ((Θ.substLevels L).subst σ') Ss' →
      ∀ (ts₁ ts₂ : Args 0 [] pps), Ss' ts₁.terms ts₂.terms →
      ∀ (Θ₁ Θ₂ Θr₁ Θr₂ : Telescope 0 [] pps) (ys₁ ys₂ ws₁ ws₂ : Terms 0 [])
        (pr₁ pr₂ : List Parameter) (rs₁ : Args 0 [] pr₁) (rs₂ : Args 0 [] pr₂),
      Telescope.LevelEquiv ((Θ.substLevels L).subst σ) Θ₁ →
      Telescope.LevelEquiv ((Θ.substLevels L).subst θ₂) Θ₂ →
      Telescope.LevelEquiv ((Θ.substLevels L).subst σ') Θr₁ →
      Telescope.LevelEquiv ((Θ.substLevels L).subst θ₂') Θr₂ →
      Terms.Resumed (sig.interpret ι) names r qs ls ps κ nv μ Ss₁ gs₁ (Θ.nest dnames)
        (Θ.nestIn (fun _ => none) @Λ) (Θ₁.typesAt ts₁) ts₁.terms ys₁ ws₁ →
      Terms.Resumed (sig.interpret ι) names r qs ls ps κ nv μ Ss₂ gs₂ (Θ.nest dnames)
        (Θ.nestIn (fun _ => none) @Λ) (Θ₂.typesAt ts₂) ts₂.terms ys₂ ws₂ →
      Terms.ResultTerms (sig.interpret ι) v₁ ρ₁ φ₁ (Θ.nest dnames) pps (Θr₁.typesAt ts₁)
        ts₁.terms rs₁ → ys₁ = rs₁.terms →
      Terms.ResultTerms (sig.interpret ι) v₂ ρ₂ φ₂ (Θ.nest dnames) pps (Θr₂.typesAt ts₂)
        ts₂.terms rs₂ → ys₂ = rs₂.terms →
      St ws₁ ws₂ ∧ (s = .prop → St ws₁ ws₁)
  | _, _, _, _, .nil =>
    fun Ψ Θ Λ Λl σ σ' θ₂ θ₂' hΘt hrsΘ hΛ hσ hθ hpos hP Ss' hS ts₁ ts₂ hts
      Θ₁ Θ₂ Θr₁ Θr₂ ys₁ ys₂ ws₁ ws₂ pr₁ pr₂ rs₁ rs₂ hΘ₁ hΘ₂ hΘr₁ hΘr₂ h₁ h₂ hr₁ hy₁ hr₂ hy₂ => by
    cases Θ
    cases Θ₁
    cases Θ₂
    cases ts₁
    cases ts₂
    cases h₁
    cases h₂
    exact ⟨trivial, fun _ => trivial⟩
  | _, _, _, _, .cons hA hF G hG _ hrs =>
    have ihG := fun a h => TelRel.resumed hd hEq hleaf L hrec hLt (hG a h)
    fun Ψ Θ Λ Λl σ σ' θ₂ θ₂' hΘt hrsΘ hΛ hσ hθ hpos hP Ss' hS ts₁ ts₂ hts
      Θ₁ Θ₂ Θr₁ Θr₂ ys₁ ys₂ ws₁ ws₂ pr₁ pr₂ rs₁ rs₂ hΘ₁ hΘ₂ hΘr₁ hΘr₂ h₁ h₂ hr₁ hy₁ hr₂ hy₂ => by
    cases Θ with
    | cons q p B Θr => ?_
    simp only [Telescope.substLevels, Telescope.subst] at hΘt hP
    simp only [Telescope.substLevels, Telescope.subst, Telescope.nest] at hS
    simp only [Telescope.substLevels, Telescope.subst] at hΘ₁ hΘ₂ hΘr₁ hΘr₂
    simp only [Telescope.nest, Telescope.nestIn] at h₁ h₂ hr₁ hr₂
    cases hΘt
    cases ts₁ with
    | cons t₁ ts₁ => ?_
    cases ts₂ with
    | cons t₂ ts₂ => ?_
    cases hΘ₁ with
    | cons _ _ hA₁ hΘ₁ => ?_
    cases hΘ₂ with
    | cons _ _ hA₂ hΘ₂ => ?_
    cases hΘr₁ with
    | cons _ _ hAr₁ hΘr₁ => ?_
    cases hΘr₂ with
    | cons _ _ hAr₂ hΘr₂ => ?_
    simp only [Telescope.typesAt, Args.terms] at h₁ h₂ hr₁ hr₂ hts
    have hrs0 : B.nest (Nest.marks dnames Lt) @Λl = .plain := (hrsΘ 0).symm.trans hrs
    have hposB : ∀ (e : Scope.Entry) (x : Var Ψ e), Λ x ≠ .plain → Term.Positive marks x B :=
      fun e x hx => (hpos e x hx).cons_inv.1
    generalize hnb : B.blockNest dnames = nb at h₁ h₂ hr₁ hr₂ hS
    generalize hnu : B.nest (fun _ => none) @Λ = nu at h₁ h₂
    cases h₁ with
    | recursive _ _ =>
      rw [(Term.nest_marks_of_blockNest_direct dnames Lt Λl hnb).1] at hrs0
      exact nomatch hrs0
    | positioned hν _ _ =>
      rw [Term.nest_marks_of_blockNest dnames Lt (fun _ _ => rfl) Λl B hnb] at hrs0
      exact (hν (hnu ▸ (Term.nest_rel₃ hΛ B).eq_plain.1.1 hrs0)).elim
    | plain h₁ => ?_
    cases h₂ with
    | positioned hν _ _ => exact absurd rfl hν
    | plain h₂ => ?_
    cases hr₁ with
    | plain hr₁ => ?_
    cases hr₂ with
    | plain hr₂ => ?_
    cases hS with
    | nested hrs' => exact (hrs' rfl).elim
    | cons hA' hF' G' hG' _ _ => ?_
    obtain ⟨ht, hts⟩ := hts
    have heq : (B.substLevels L).subst σ' = (B.substLevels L).subst σ :=
      Term.subst_positionsOf_plain (names := names) (κ := κ) (r := r) L hσ hposB hnu
    rw [heq] at hA'
    cases Computesι.det hd hA hA'
    have hFF := FieldRel.unique hd (levelRel_isPer_lt hd (max n n'))
      (hF.levelLe (Nat.le_max_left n n')) _ _ (hF'.levelLe (Nat.le_max_right n n'))
    have hFt := (hFF t₁ t₂).2 ht
    have hFp := FieldRel.isPer hd (levelRel_isPer_lt hd n) hF
    have hF'p := FieldRel.isPer hd (levelRel_isPer_lt hd n') hF'
    have hval := hF.validEqTerm hd hA hFt
    have hP' := (NestTelPos.inv_unmarked ((Term.nest_substLevels _ L B).trans hnb) hP).2 t₁ t₂
      fun _ => hval
    have hS' := hG' t₁ (hF'p.left ht)
    rw [Telescope.subst_lift_single_snoc] at hS'
    have ih := ihG t₁ (hFp.left hFt) _ Θr
      (Nesting.lift (e := .var) @Λ) (Nesting.lift (e := .var) @Λl)
      (Subst.snoc (e := .var) σ t₁) (Subst.snoc (e := .var) σ' t₁) (Subst.snoc (e := .var) θ₂ t₂)
      (Subst.snoc (e := .var) θ₂' t₂) (Telescope.subst_lift_single_snoc σ t₁ _)
      (fun i => by rw [hrsΘ (i + 1)]; rfl) (Nesting.lift_rel₃ hΛ) (hσ.snoc (e₀ := .var) t₁)
      (hθ.snoc (e₀ := .var) t₂)
      (fun e x hx => ?_) hP' _ hS' ts₁ ts₂ hts _ _ _ _ _ _ _ _ _ _ _ _
      (hΘ₁.rest_snoc t₁) (hΘ₂.rest_snoc t₂)
      (hΘr₁.rest_snoc t₁) (hΘr₂.rest_snoc t₂) h₁ h₂ hr₁ hy₁ hr₂ hy₂
    · exact ⟨⟨hFt, ih.1⟩, fun hs => ⟨FieldRel.prop_const hs hF _ _ _ _ hFt, ih.2 hs⟩⟩
    cases x with
    | zero => exact absurd rfl hx
    | succ y => exact (hpos e y hx).cons_inv.2
  | _, _, rs, _, .nested hrs hF G hG =>
    have ihF := fun {ν} hν {A₂} hP {χ A₁' A₂' t₁ t₂ w₁ w₂} =>
      NestRel.resumed hd hEq hleaf hF (ν := ν) hν (A₂ := A₂) hP (χ := χ) (A₁' := A₁')
        (A₂' := A₂') (t₁ := t₁) (t₂ := t₂) (w₁ := w₁) (w₂ := w₂)
    have ihG := fun a => TelRel.resumed hd hEq hleaf L hrec hLt (hG a)
    fun Ψ Θ Λ Λl σ σ' θ₂ θ₂' hΘt hrsΘ hΛ hσ hθ hpos hP Ss' hS ts₁ ts₂ hts
      Θ₁ Θ₂ Θr₁ Θr₂ ys₁ ys₂ ws₁ ws₂ pr₁ pr₂ rs₁ rs₂ hΘ₁ hΘ₂ hΘr₁ hΘr₂ h₁ h₂ hr₁ hy₁ hr₂ hy₂ => by
    cases Θ with
    | cons q p B Θr => ?_
    simp only [Telescope.substLevels, Telescope.subst] at hΘt hP
    simp only [Telescope.substLevels, Telescope.subst, Telescope.nest] at hS
    simp only [Telescope.substLevels, Telescope.subst] at hΘ₁ hΘ₂ hΘr₁ hΘr₂
    simp only [Telescope.nest, Telescope.nestIn] at h₁ h₂ hr₁ hr₂
    cases hΘt
    cases ts₁ with
    | cons t₁ ts₁ => ?_
    cases ts₂ with
    | cons t₂ ts₂ => ?_
    cases hΘ₁ with
    | cons _ _ hA₁ hΘ₁ => ?_
    cases hΘ₂ with
    | cons _ _ hA₂ hΘ₂ => ?_
    cases hΘr₁ with
    | cons _ _ hAr₁ hΘr₁ => ?_
    cases hΘr₂ with
    | cons _ _ hAr₂ hΘr₂ => ?_
    simp only [Telescope.typesAt, Args.terms] at h₁ h₂ hr₁ hr₂ hts
    have hrs0 : rs 0 = B.nest (Nest.marks dnames Lt) @Λl := hrsΘ 0
    have hposB : ∀ (e : Scope.Entry) (x : Var Ψ e), Λ x ≠ .plain → Term.Positive marks x B :=
      fun e x hx => (hpos e x hx).cons_inv.1
    have hrest : ∀ i, rs (i + 1) =
        ((Θr.nestIn (Nest.marks dnames Lt) (Nesting.lift (e := .var) @Λl))[i]?).getD .plain :=
      fun i => by rw [hrsΘ (i + 1)]; rfl
    have hposr : ∀ (e : Scope.Entry) (x : Var (.var :: Ψ) e),
        Nesting.lift (e := .var) @Λ x ≠ .plain → Telescope.Positive marks x Θr := fun e x hx => by
      cases x with
      | zero => exact absurd rfl hx
      | succ y => exact (hpos e y hx).cons_inv.2
    have hb' := fun {nb : Nest Name} (h : B.blockNest dnames = nb) =>
      (Term.nest_substLevels (Nest.marks dnames id) L B).trans h
    generalize hnb : B.blockNest dnames = nb at h₁ h₂ hr₁ hr₂ hS
    generalize hnu : B.nest (fun _ => none) @Λ = nu at h₁ h₂
    cases h₁ with
    | plain _ =>
      rw [hrs0, Term.nest_marks_of_blockNest dnames Lt (fun _ _ => rfl) Λl B hnb] at hrs
      exact (hrs ((Term.nest_rel₃ hΛ B).eq_plain.1.2 hnu)).elim
    | positioned hν hw h₁ =>
      cases h₂ with
      | plain _ => exact absurd rfl hν
      | positioned _ hw₂ h₂ => ?_
      cases hr₁ with
      | plain hr₁ => ?_
      cases hr₂ with
      | plain hr₂ => ?_
      cases hS with
      | nested hrs' => exact (hrs' rfl).elim
      | cons hA' hF' G' hG' _ _ => ?_
      obtain ⟨ht, hts⟩ := hts
      have hF'p := FieldRel.isPer hd (levelRel_isPer_lt hd n') hF'
      have hval := hF'.validEqTerm hd hA' ht
      rw [Term.subst_positionsOf (names := names) (κ := κ) (r := r) L B hσ hposB, hnu] at hval
      have hPP := NestTelPos.inv_unmarked (hb' hnb) hP
      simp only [Term.nest_substLevels, hnu] at hPP
      have hνrel : Nest.Rel (fun D Y => Y = R D) nu (rs 0) := by
        rw [hrs0, Term.nest_marks_of_blockNest dnames Lt (fun _ _ => rfl) Λl B hnb, ← hnu]
        exact Term.nest_rel₃ hΛ B
      have ih := ihF hνrel (hPP.1 hν) hA₁ hA₂ hw hw₂ hval
      have hS' := hG' t₁ (hF'p.left ht)
      rw [Telescope.subst_lift_single_snoc] at hS'
      have ihr := ihG t₁
        _ Θr (Nesting.lift (e := .var) @Λ) (Nesting.lift (e := .var) @Λl)
        (Subst.snoc (e := .var) σ t₁) (Subst.snoc (e := .var) σ' t₁)
        (Subst.snoc (e := .var) θ₂ t₂) (Subst.snoc (e := .var) θ₂' t₂)
        (Telescope.subst_lift_single_snoc σ t₁ _) hrest (Nesting.lift_rel₃ hΛ)
        (hσ.snoc (e₀ := .var) t₁) (hθ.snoc (e₀ := .var) t₂) hposr
        (hPP.2 t₁ t₂ fun h => absurd h hν) _ hS' ts₁ ts₂ hts _ _ _ _ _ _ _ _ _ _ _ _
        (hΘ₁.rest_snoc t₁) (hΘ₂.rest_snoc t₂) (hΘr₁.rest_snoc t₁)
        (hΘr₂.rest_snoc t₂) h₁ h₂ hr₁ hy₁ hr₂ hy₂
      exact ⟨⟨ih.1 _ _ (fun _ => .rfl) (fun _ => .rfl), ihr.1⟩,
        fun hs => ⟨ih.2 hs _ _, ihr.2 hs⟩⟩
    | recursive _ h₁ =>
      cases h₂ with
      | recursive _ h₂ => ?_
      cases hr₁ with
      | recursive hr₁ => ?_
      cases hr₂ with
      | recursive hr₂ => ?_
      simp only [Args.terms] at hy₁ hy₂
      rw [Terms.cons.injEq] at hy₁ hy₂
      obtain ⟨e₁, hy₁⟩ := hy₁
      obtain ⟨e₂, hy₂⟩ := hy₂
      subst e₁ e₂
      cases hS with
      | cons _ _ _ _ _ hrs' => exact nomatch hrs'
      | nested _ hF' G' hG' => ?_
      have hF'' : NestRel sig ι n' (fun m _ => levelRel sig ι m) s' (.direct (Ls _))
          ((B.substLevels L).subst σ') _ := hF'
      cases hF'' with
      | direct _ => ?_
      obtain ⟨ht, hts⟩ := hts
      rw [hrs0, (Term.nest_marks_of_blockNest_direct dnames Lt Λl hnb).1] at hF
      cases hF with
      | direct _ => ?_
      have hPP := NestTelPos.inv_marked (hb' hnb) hP
      have hS' := hG' t₁
      rw [Telescope.subst_lift_single_snoc] at hS'
      have hr := hrec Λ σ σ' θ₂ θ₂' hσ hθ B _ hnb hnu hposB t₁ t₂ ht hPP.1 _ _ hAr₁ hAr₂
      have ihr := ihG t₁
        _ Θr (Nesting.lift (e := .var) @Λ) (Nesting.lift (e := .var) @Λl)
        (Subst.snoc (e := .var) σ t₁) (Subst.snoc (e := .var) σ' t₁)
        (Subst.snoc (e := .var) θ₂ t₂) (Subst.snoc (e := .var) θ₂' t₂)
        (Telescope.subst_lift_single_snoc σ t₁ _) hrest (Nesting.lift_rel₃ hΛ)
        (hσ.snoc (e₀ := .var) t₁) (hθ.snoc (e₀ := .var) t₂) hposr (hPP.2 t₁ t₂) _ hS' ts₁ ts₂ hts
        _ _ _ _ _ _ _ _ _ _ _ _
        (hΘ₁.rest_snoc t₁) (hΘ₂.rest_snoc t₂) (hΘr₁.rest_snoc t₁)
        (hΘr₂.rest_snoc t₂) h₁ h₂ hr₁ hy₁ hr₂ hy₂
      exact ⟨⟨hr, ihr.1⟩, fun hs => ⟨hLt hs _ _ _ _ _ _ hr, ihr.2 hs⟩⟩
termination_by structural _ _ _ _ h => h

end

end Resumed

/-- The relation of an instance of a codata type that computes to a proposition relates any terms
when it relates two. -/
theorem NestRel.inst_prop (hd : sig.Distinct) {n : Nat} {below : LevelRel.Below n} {s : Quality}
    {νs : List (Nest NestLeaf)} {A : Term 0 []} {F : TermRel}
    (h : NestRel sig ι n below s (.inst νs) A F) (hp : ComputesToProp sig ι A)
    {x y x' y' : Term 0 []} (hF : F x y) : F x' y' := by
  cases h with
  | codata h hI hA _ _ hκ =>
    subst hA
    obtain ⟨v, hv, m, b, hb⟩ := hp
    cases Computesι.det hd hv (Whnf.inst ..).computes
    exact absurd (((levelRel_prop_iff.1 hb).isTypeOfSort.unique hd
      (.inst h.1 (h.2.2 ▸ TypeDeclaration.codata_name_mem_names h.2.1) hI rfl)).1.trans hκ)
      nofun
  | data h hI hA _ _ hκ =>
    subst hA
    obtain ⟨v, hv, m, b, hb⟩ := hp
    cases Computesι.det hd hv (Whnf.inst ..).computes
    exact absurd (((levelRel_prop_iff.1 hb).isTypeOfSort.unique hd
      (.inst h.1 (h.2.2 ▸ TypeDeclaration.name_mem_names h.2.1) hI rfl)).1.trans hκ)
      nofun
  | codataProp | dataProp => exact hF

/-- The corecursors of the block from related states, at related instances whose arguments that
do not vary are those of `as₁` at `σ₁`, are equal at their instance: the closed part of `(corec_≡)`,
which the relation of run time also reads, at every state that an observation resumes into. -/
theorem ValidEqTerm₀.corecStates (hd : sig.Distinct) {decl : TypeDeclaration}
    (hdecl : .typeDeclaration decl ∈ sig) (hv : ValidTypeDeclaration sig ι decl)
    {qs : List Quality} {ls₁ : List (Level 0)} {ps : List Grade}
    (hI : decl.AsMany qs ls₁ ps)
    (hadm : decl.constraint hI.inst) (hpre' : decl.HasPositions hI.inst → sig.HasPrelude)
    (hnq : decl.HasNested hI.inst → (decl.sort hI.inst).quality = .type)
    {r : Grade}
    (hres : decl.Resumes (sig.interpret ι) hI r)
    {Γ : Scope} {ctx : Context 0 Γ} {as₁ : InstanceArgs 0 Γ decl.scope}
    {Ss₁ Ss₂ : States 0 Γ} {gs₁ gs₂ : DestructorBranches 0 Γ}
    (hSs : ∀ j T', decl.codataTypes[j]? = some T' →
      ∃ (ps'' : List Parameter) (S₁' S₂' : Telescope 0 (Γ.extend decl.varyingParams.length) ps''),
        Ss₁.get j = some ⟨decl.varyingParams.length, ps'', S₁'⟩ ∧
        Ss₂.get j = some ⟨decl.varyingParams.length, ps'', S₂'⟩)
    (hg : CorecBranchesEqValid sig ι ctx decl qs ls₁ ps hI as₁ r Ss₁ gs₁ gs₂)
    {σ₁ σ₂ : Subst 0 [] Γ} (hσ : EqSubst sig ι ctx σ₁ σ₂) {j₀ : Nat}
    {T₀ : CodataType decl.sorts decl.grades decl.levels decl.scope} {ps₀ : List Parameter}
    {S₀ : Telescope 0 (Γ.extend decl.varyingParams.length) ps₀}
    {a₀ a₀' : InstanceArgs 0 [] decl.scope} {ts₀ ts₀' : Args 0 [] ps₀}
    (hj₀ : decl.codataTypes[j₀]? = some T₀)
    (hS₀ : Ss₁.get j₀ = some ⟨decl.varyingParams.length, ps₀, S₀⟩)
    (ha₀ : EqSubst sig ι hI.params
      a₀.toSubst a₀'.toSubst)
    (hu₀ : InstanceArgs.LevelEquiv (a₀.uniform decl.varying)
      ((as₁.subst σ₁).uniform decl.varying))
    (hts₀ : EqSubst sig ι (Context.empty.append
      (S₀.subst (Subst.append σ₁ (a₀.varying decl.varying).toSubst))) ts₀.toSubst ts₀'.toSubst) :
    ValidEqTerm₀ sig ι (.corec r T₀.name qs ls₁ ps a₀ ts₀.terms (Ss₁.subst σ₁) (gs₁.subst σ₁))
      (.corec r T₀.name qs ls₁ ps a₀' ts₀'.terms (Ss₂.subst σ₂) (gs₂.subst σ₂))
      (.inst T₀.name qs ls₁ ps a₀) := by
  have hnd := hd.nodup hdecl
  have hn := TypeDeclaration.codataTypes_nodup hnd
  let L := hI.levelSubst
  let ρ : Fin decl.levels → Nat := fun i => (L i).closedValue
  have hCE : Context.LevelEquiv ((decl.params hI.inst).substLevels L)
      ((decl.params hI.inst).atLevels ρ) :=
    Context.substLevels_levelEquiv
      (fun i => Level.equivalence.symm (Level.ofNat_closedValue (L i))) _
  have hlev : ∀ {a a₂ a' a'₂ : InstanceArgs 0 [] decl.scope},
      EqSubst sig ι ((decl.params hI.inst).substLevels L) a.toSubst a₂.toSubst →
      InstanceArgs.LevelEquiv a a' → InstanceArgs.LevelEquiv a₂ a'₂ →
      EqSubst sig ι ((decl.params hI.inst).substLevels L) a'.toSubst a'₂.toSubst :=
    fun h h₁ h₂ => EqSubst.levelEquiv hCE.symm (EqSubst.levelEquiv_subst
      (hv.params hI.inst hadm ρ) h₁.toSubst h₂.toSubst (EqSubst.levelEquiv hCE h))
  let corecPairs : Name → InstanceArgs 0 [] decl.scope → TermRel := fun D' a v w =>
    ∃ (j : Nat) (T' : CodataType decl.sorts decl.grades decl.levels decl.scope)
      (ps'' : List Parameter) (S' : Telescope 0 (Γ.extend decl.varyingParams.length) ps'')
      (a₂ : InstanceArgs 0 [] decl.scope) (ts₁ ts₂ : Args 0 [] ps''),
      decl.codataTypes[j]? = some T' ∧ T'.name = D' ∧
      Ss₁.get j = some ⟨decl.varyingParams.length, ps'', S'⟩ ∧
      EqSubst sig ι ((decl.params hI.inst).substLevels L) a.toSubst a₂.toSubst ∧
      InstanceArgs.LevelEquiv (a.uniform decl.varying) ((as₁.subst σ₁).uniform decl.varying) ∧
      EqSubst sig ι (Context.empty.append
        (S'.subst (Subst.append σ₁ (a.varying decl.varying).toSubst))) ts₁.toSubst ts₂.toSubst ∧
      v = .corec r D' qs ls₁ ps a ts₁.terms (Ss₁.subst σ₁) (gs₁.subst σ₁) ∧
      w = .corec r D' qs ls₁ ps a₂ ts₂.terms (Ss₂.subst σ₂) (gs₂.subst σ₂)
  refine ValidEqTerm₀.corec hd hdecl hv hI hadm corecPairs ?_ (List.mem_of_getElem? hj₀)
    ⟨j₀, T₀, ps₀, S₀, a₀', ts₀, ts₀', hj₀, rfl, hS₀, ha₀, hu₀, hts₀, rfl, rfl⟩
  rintro T' hT' a v w ⟨j, T'', ps'', S', a₂, ts₁, ts₂, hj, hn', hSj, ha, hu, hts, rfl, rfl⟩
  cases List.eq_of_nodup_map hn (List.mem_of_getElem? hj) hT' hn'
  -- Equal positions at related instances of the block resume to corecursors that the candidate
  -- relates, or to equal terms already built.
  have hleaf : sig.HasPrelude → ∀ (χ : Grade) (D'' : Name)
      (A₁ A₂ A₁' A₂' A₁'' x₁ x₂ y₁ y₂ : Term 0 []), D'' ∈ decl.names →
      ((decl.params hI.inst).atLevels ρ).positionRel sig ι
        (fun D => (decl.blockInstance hI.inst D (.identity decl.scope)).atLevels ρ)
        decl.varying a.toSubst a₂.toSubst D'' A₁ A₂ →
      Term.LevelEquiv A₁ A₁' → Term.LevelEquiv A₂ A₂' → Term.LevelEquiv A₁ A₁'' →
      ValidEqTerm₀ sig ι x₁ x₂ (Term.positionAt decl.names
        ((decl.sort hI.inst).substLevels L) r χ (Ss₁.subst σ₁) D'' A₁'') →
      ((decl.sort hI.inst).quality = .type → ∀ z, Computesι sig ι y₁ z ↔
        Computesι sig ι (Term.observed decl.names (some D'') r qs ls₁ ps A₁' (Ss₁.subst σ₁)
          (gs₁.subst σ₁) ((decl.sort hI.inst).substLevels L) χ x₁) z) →
      ((decl.sort hI.inst).quality = .type → ∀ z, Computesι sig ι y₂ z ↔
        Computesι sig ι (Term.observed decl.names (some D'') r qs ls₁ ps A₂' (Ss₂.subst σ₂)
          (gs₂.subst σ₂) ((decl.sort hI.inst).substLevels L) χ x₂) z) →
      (∃ v' w', ((decl.sort hI.inst).quality = .type →
          Computesι sig ι y₁ v' ∧ Computesι sig ι y₂ w') ∧
        ((∃ a', Term.LevelEquiv (.inst D'' qs ls₁ ps a') A₁ ∧ corecPairs D'' a' v' w') ∨
          (decl.sort hI.inst).quality = .prop ∧ ValidEqTerm₀ sig ι v' w' A₁)) ∨
        ValidEqTerm₀ sig ι y₁ y₂ A₁ := by
    intro hpr χ D'' A₁ A₂ A₁' A₂' A₁'' x₁ x₂ y₁ y₂ hD hE hA₁' hA₂' hA₁'' hx hy₁ hy₂
    obtain ⟨T₃, hT₃, rfl⟩ := TypeDeclaration.mem_names_of_codataTypes hT' hD
    obtain ⟨j₃, hj₃⟩ := List.mem_iff_getElem?.1 hT₃
    obtain ⟨ps₃, S₃, S₃', hS₃, hS₃'⟩ := hSs j₃ T₃ hj₃
    have hst₁ : (Ss₁.subst σ₁).stateOf decl.names T₃.name =
        some ⟨decl.varyingParams.length, ps₃, S₃.subst (Subst.liftN _ σ₁), Ss₁.sorts j₃⟩ := by
      rw [States.stateOf_subst, States.stateOf_of_get hnd hj₃ hS₃]
      rfl
    have hst₂ : (Ss₂.subst σ₂).stateOf decl.names T₃.name =
        some ⟨decl.varyingParams.length, ps₃, S₃'.subst (Subst.liftN _ σ₂), Ss₂.sorts j₃⟩ := by
      rw [States.stateOf_subst, States.stateOf_of_get hnd hj₃ hS₃']
      rfl
    obtain ⟨lsa, lsw, a', a'₂, rfl, rfl, hlsa, -, haw, hua, -⟩ :=
      decl.positionRel_inv_args hI (hv.params hI.inst hadm _) hE
    obtain ⟨_, a'', rfl, -, hab⟩ := hA₁'.symm.inst_inv_right
    obtain ⟨_, a₂'', rfl, -, hab₂⟩ := hA₂'.symm.inst_inv_right
    obtain ⟨_, a''', rfl, -, hab₃⟩ := hA₁''.symm.inst_inv_right
    simp only [Term.positionAt, hst₁, Term.varyingTerms, InstanceArgs.varyingTerms_varyingParams,
      Telescope.instantiateTerms_terms] at hx
    simp only [Term.observed, hst₁, InstanceArgs.varyingTerms_varyingParams,
      Telescope.instantiateTerms_terms] at hy₁
    simp only [Term.observed, hst₂, InstanceArgs.varyingTerms_varyingParams,
      Telescope.instantiateTerms_terms] at hy₂
    rcases ValidEqTerm₀.positions_inv hpr hx with
      ⟨z₁, z₂, ⟨_, _, _, _, _, hz₁⟩, ⟨_, _, _, _, _, hz₂⟩, hz⟩ |
      ⟨t₁, t₂, ⟨_, _, _, _, _, ht₁⟩, ⟨_, _, _, _, _, ht₂⟩, ht⟩
    · obtain ⟨us₁, us₂, hp₁, hp₂, hus⟩ := ValidEqTerm₀.pack_inv hpr _ _ _ hz
      rw [Telescope.subst_liftN_subst₀_closed] at hus
      have hvar : Subst.LevelEquiv (a'''.varying decl.varying).toSubst
          (a''.varying decl.varying).toSubst :=
        (InstanceArgs.LevelEquiv.split decl.varying (hab₃.trans hab.symm)).2.toSubst
      exact .inl ⟨_, _, fun hs =>
        ⟨(hy₁ hs _).2 ⟨RedStar.resume_next hpr hz₁.1 us₁ hp₁ hs, .corec _ _ _ _ _ _ _ _ _⟩,
          (hy₂ hs _).2 ⟨RedStar.resume_next hpr hz₂.1 us₂ hp₂ hs, .corec _ _ _ _ _ _ _ _ _⟩⟩,
        .inl ⟨a'', .inst _ _ _ hlsa hab, j₃, T₃, ps₃, S₃, a₂'', us₁, us₂, hj₃, rfl, hS₃,
          hlev haw hab.symm hab₂.symm,
          ((InstanceArgs.LevelEquiv.split decl.varying hab).1.trans hua).trans hu,
          EqSubst.levelEquiv (Context.LevelEquiv.append .empty
            (Telescope.LevelEquiv.subst (Subst.LevelEquiv.append (Subst.LevelEquiv.refl _) hvar)
              (Telescope.LevelEquiv.refl _))) hus, rfl, rfl⟩⟩
    · have ht' := ht.levelEquiv (Term.LevelEquiv.refl _) (Term.LevelEquiv.refl _) hA₁''.symm
      cases hs : (decl.sort hI.inst).quality
      · have e₁ := fun z => (hy₁ hs z).trans
          (Computesι.redStar_iff hd (RedStar.resume_done hpr ht₁.1 hs))
        have e₂ := fun z => (hy₂ hs z).trans
          (Computesι.redStar_iff hd (RedStar.resume_done hpr ht₂.1 hs))
        exact .inr ((ht'.congr_computes hd (.inr fun z => (e₁ z).symm)).symm.congr_computes hd
          (.inr fun z => (e₂ z).symm)).symm
      · exact .inl ⟨t₁, t₂, nofun, .inr ⟨rfl, ht'⟩⟩
  refine ⟨a₂, r, r, ts₁.terms, ts₂.terms, Ss₁.subst σ₁, Ss₂.subst σ₂, gs₁.subst σ₁,
    gs₂.subst σ₂, ha, rfl, rfl,
    fun d p q ς ps₁ Ξ Θ B ψ hpos bs₁ bs₂ hbs hcp hrq hri hnp => ?_⟩
  have h₀' : sig.HasCodataType T'.name decl T' := ⟨hdecl, List.mem_of_getElem? hj, rfl⟩
  have hmem := TypeDeclaration.mem_codataCases_of hj hpos.mem
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hmem
  let c : decl.CodataCase hI.inst := ⟨i, j, T', d, p, q, ς, ps₁, Ξ, Θ, B, ψ, hi, hpos⟩
  obtain ⟨g₁, g₂, hg₁, hg₂⟩ := hg.1 c ps'' S' hSj
  have hθ : Subst.LevelEquiv _ _ :=
    hpos.obsSubstOf_corec_withVarying (ls := ls₁) r hu ts₁.terms (Ss₁.subst σ₁) (gs₁.subst σ₁)
  have hbs' := EqSubst.levelEquiv (Context.LevelEquiv.append .empty
    (Telescope.LevelEquiv.subst hθ (Telescope.LevelEquiv.refl _))) hbs
  rw [← InstanceArgs.boundVarying_subst_append,
    ← States.subst_rename_weakenN_append σ₁ (a.varying decl.varying),
    ← DestructorBranches.subst_rename_weakenN_append σ₁ (a.varying decl.varying)] at hbs'
  have hb := ValidEqTerm₀.corecBranch hpos
    (hg.2 c ps'' S' g₁ g₂ hSj hg₁ hg₂)
    (EqSubst.append_varyingTelescope hI.inst L as₁ hσ ha hu) hts hbs'
  rw [InstanceArgs.boundVarying_subst_append, States.subst_rename_weakenN_append,
    DestructorBranches.subst_rename_weakenN_append] at hb
  have hTba : Term.LevelEquiv
      ((B.substLevels L).subst (Subst.append (hpos.obsSubstOf T'.name qs ls₁ ps
        (((as₁.subst σ₁).uniform decl.varying).withVarying (a.varying decl.varying))
        (.corec r T'.name qs ls₁ ps
          (((as₁.subst σ₁).uniform decl.varying).withVarying (a.varying decl.varying))
          ts₁.terms (Ss₁.subst σ₁) (gs₁.subst σ₁))) bs₁.toSubst))
      ((B.substLevels L).subst (Subst.append (hpos.obsSubstOf T'.name qs ls₁ ps a
        (.corec r T'.name qs ls₁ ps a ts₁.terms (Ss₁.subst σ₁) (gs₁.subst σ₁)))
        bs₁.toSubst)) :=
    Term.LevelEquiv.subst (Subst.LevelEquiv.append hθ.symm (Subst.LevelEquiv.refl _))
      (Term.LevelEquiv.refl _)
  -- The observations of the corecursors step to the resumptions of their branches.
  obtain ⟨w₁, hw₁⟩ := hres hj hpos (Subst.append (hpos.obsSubstOf T'.name qs ls₁ ps a
      (.corec r T'.name qs ls₁ ps a ts₁.terms (Ss₁.subst σ₁) (gs₁.subst σ₁))) bs₁.toSubst)
    (Ss₁.subst σ₁) (gs₁.subst σ₁) (g₁.subst (Subst.append (Subst.append (Subst.append σ₁
      (a.varying decl.varying).toSubst) ts₁.toSubst) bs₁.toSubst))
  obtain ⟨w₂, hw₂⟩ := hres hj hpos (Subst.append (hpos.obsSubstOf T'.name qs ls₁ ps a₂
      (.corec r T'.name qs ls₁ ps a₂ ts₂.terms (Ss₂.subst σ₂) (gs₂.subst σ₂))) bs₂.toSubst)
    (Ss₂.subst σ₂) (gs₂.subst σ₂) (g₂.subst (Subst.append (Subst.append (Subst.append σ₂
      (a₂.varying decl.varying).toSubst) ts₂.toSubst) bs₂.toSubst))
  have hred₁ := fun hκ => Red.beta_corec (ι := ι) hd h₀' hI hi hpos hκ hg₁ σ₁ ts₁ bs₁
    (D' := T'.name) (qs' := qs) (ls' := ls₁) (ps'' := ps) (as' := a) (hw := hw₁)
  have hred₂ := fun hκ => Red.beta_corec (ι := ι) hd h₀' hI hi hpos hκ hg₂ σ₂ ts₂ bs₂
    (D' := T'.name) (qs' := qs) (ls' := ls₁) (ps'' := ps) (as' := a₂) (hw := hw₂)
  have hpr : B.blockNest decl.names ≠ .plain → sig.HasPrelude := fun hN =>
    hpre' ⟨j, T', hpos.index, hj, by rw [hpos.nestAt_index]; exact hN⟩
  cases hbn : B.blockNest decl.names with
  | plain =>
    rw [hbn] at hw₁ hw₂
    cases hw₁
    cases hw₂
    simp only [Term.branchResult, hbn, Term.positionsIn] at hb
    replace hb := hb.levelEquiv (Term.LevelEquiv.refl _) (Term.LevelEquiv.refl _) hTba
    cases hq : hpos.sort.quality
    · exact .inl (((ValidEqTerm₀.red_iff hd (hred₂ hq)).2
        ((ValidEqTerm₀.red_iff hd (hred₁ hq)).2 hb).symm).symm)
    · exact .inl (hb.prop_any hd (hcp (Term.blockName_eq_none_of_plain hbn) hq))
  | direct D'' =>
    have hbn' := (Term.blockNest_eq_direct B).1 hbn
    have hq := hrq D'' hbn'
    rw [hbn] at hw₁ hw₂
    cases hw₁
    cases hw₂
    simp only [Term.branchResult, hbn, Term.positionsIn] at hb
    rcases hleaf (hpr (hbn ▸ nofun)) _ D'' _ _ _ _ _ _ _ _ _ (Term.blockName_mem hbn')
        (hri D'' hbn' _ _ hbs) (Term.LevelEquiv.refl _) (Term.LevelEquiv.refl _) hTba.symm hb
        (fun hs _ => Computesι.red_iff hd (hred₁ (hq.trans hs)))
        (fun hs _ => Computesι.red_iff hd (hred₂ (hq.trans hs))) with h | h
    · exact .inr (.inl ⟨D'', hbn', h⟩)
    · exact .inl h
  | inst νs =>
    have hbn' : B.blockName decl.names = none := by
      cases hb' : B.blockName decl.names with
      | none => rfl
      | some _ => exact nomatch hbn.symm.trans ((Term.blockNest_eq_direct B).2 hb')
    have hpr' := hpr (hbn ▸ nofun)
    have hq' := hnq ⟨j, T', hpos.index, νs, hj, (hpos.nestAt_index _).trans hbn⟩
    refine .inr (.inr ⟨νs, rfl, fun R _ hleaf' F hF => ?_⟩)
    rw [hbn] at hw₁ hw₂
    replace hb := hb.levelEquiv (Term.LevelEquiv.refl _) (Term.LevelEquiv.refl _)
      (Term.LevelEquiv.branchResult _ _ _ _ _ _ hTba)
    simp only [Term.branchResult, hbn] at hb
    -- The positions are instances of the block, which is a universe of types.
    have hEq : ∀ D A₁ A₂, (D ∈ decl.names ∧ ((decl.params hI.inst).atLevels ρ).positionRel
        sig ι (fun D => (decl.blockInstance hI.inst D (.identity decl.scope)).atLevels ρ)
        decl.varying a.toSubst a₂.toSubst D A₁ A₂) →
        ∀ v k, Computesι sig ι A₁ v → ¬v.IsTypeOfSort sig .prop k := by
      rintro D A₁ A₂ ⟨hD, hE⟩ v k hcv hk
      obtain ⟨T₃, hT₃, rfl⟩ := TypeDeclaration.mem_names_of_codataTypes hT' hD
      obtain ⟨lsa, -, a', -, rfl, -, hlsa, -⟩ :=
        decl.positionRel_inv_args hI (hv.params hI.inst hadm _) hE
      cases Computesι.det hd hcv (Whnf.inst ..).computes
      exact absurd ((hk.unique hd (.inst hdecl (TypeDeclaration.codata_name_mem_names hT₃)
        (hI.levelEquiv hlsa) rfl)).1.trans hq') nofun
    have hres' := NestRel.resumed hd hEq
      (fun χ' D A₁ A₂ A₁' A₂' x₁ x₂ y₁ y₂ hE h₁ h₂ hx hy₁ hy₂ =>
        hleaf' D A₁ A₂ y₁ y₂ hE.1 hE.2 (hleaf hpr' χ' D A₁ A₂ A₁' A₂' A₁ x₁ x₂ y₁ y₂ hE.1 hE.2 h₁
          h₂ (Term.LevelEquiv.refl _) hx (fun _ => hy₁) fun _ => hy₂))
      hF (Nest.rel_map (r := fun D Y => Y = R D) (f := R) (fun _ => rfl) _)
      ((hnp νs hbn _ _ hbs).restrict (hbn ▸ Term.blockNest_all decl.names B))
      (Term.LevelEquiv.refl _) (Term.LevelEquiv.refl _) hw₁ hw₂ hb
    cases hq : hpos.sort.quality
    · exact hres'.1 _ _ (fun _ => Computesι.red_iff hd (hred₁ hq))
        (fun _ => Computesι.red_iff hd (hred₂ hq))
    · exact NestRel.inst_prop hd hF (hcp hbn' hq)
        (hres'.1 _ _ (fun _ => Iff.rfl) fun _ => Iff.rfl)

/-- `(corec_≡)` keeps the meaning.

ADE: [`prod-congᵛ`][ADE], in `Definition/LogicalRelation/Substitution/Introductions/Sigma.agda`. -/
theorem ValidEqTermΓ.corec {sigT : Signature} {Γ : Scope} {ctx : Context 0 Γ}
    (hent : sig.ValidEntries ι sigT) {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sigT.HasCodataType D decl T) {qs : List Quality} {ls₁ ls₂ : List (Level 0)}
    {ps : List Grade} (hI₁ : decl.AsMany qs ls₁ ps)
    (hI₂ : decl.AsMany qs ls₂ ps)
    (hadm : decl.constraint hI₁.inst)
    (hpre : decl.HasPositions hI₁.inst → sigT.HasPrelude)
    (hnq : decl.HasNested hI₁.inst → (decl.sort hI₁.inst).quality = .type)
    {r : Grade}
    (hres : decl.Resumes (sig.interpret ι) hI₁ r)
    {as₁ as₂ : InstanceArgs 0 Γ decl.scope}
    (has : ValidEqInstanceArgsΓ sig ι ctx as₁ as₂
      hI₁.params)
    (hls : ∀ i, hI₁.levelSubst i ≈ hI₂.levelSubst i)
    {Ss₁ Ss₂ : States 0 Γ} {gs₁ gs₂ : DestructorBranches 0 Γ} {h' : Nat}
    {ps' : List Parameter} {S₁ : Telescope 0 (Γ.extend decl.varyingParams.length) ps'}
    {ss₁ ss₂ : Args 0 Γ ps'} (hh : decl.codataTypes[h']? = some T)
    (hS₁ : Ss₁.get h' = some ⟨decl.varyingParams.length, ps', S₁⟩)
    (hss : ValidEqArgsΓ sig ι ctx ss₁ ss₂ (S₁.subst₀ (as₁.varying decl.varying).toSubst₀))
    (hSs : ∀ j T', decl.codataTypes[j]? = some T' →
      ∃ (ps'' : List Parameter) (S₁' S₂' : Telescope 0 (Γ.extend decl.varyingParams.length) ps''),
        Ss₁.get j = some ⟨decl.varyingParams.length, ps'', S₁'⟩ ∧
        Ss₂.get j = some ⟨decl.varyingParams.length, ps'', S₂'⟩)
    (hg : CorecBranchesEqValid sig ι ctx decl qs ls₁ ps hI₁ as₁ r Ss₁ gs₁ gs₂) :
    ValidEqTermΓ sig ι ctx (.corec r D qs ls₁ ps as₁ ss₁.terms Ss₁ gs₁)
      (.corec r D qs ls₂ ps as₂ ss₂.terms Ss₂ gs₂) (.inst D qs ls₁ ps as₁) := by
  obtain ⟨h₀, hv⟩ := hent.hasCodataType h
  have hctx := has.1
  have hd := hctx.distinct
  have hD : T.name = D := h.2.2
  subst hD
  have hpre' : decl.HasPositions hI₁.inst → sig.HasPrelude :=
    fun he e he' => (hent e (hpre he e he')).1
  have hcl : ∀ σ₁ σ₂, EqSubst sig ι ctx σ₁ σ₂ →
      ValidEqTerm₀ sig ι
        (.corec r T.name qs ls₁ ps (as₁.subst σ₁) (ss₁.subst σ₁).terms (Ss₁.subst σ₁)
          (gs₁.subst σ₁))
        (.corec r T.name qs ls₁ ps (as₂.subst σ₂) (ss₂.subst σ₂).terms (Ss₂.subst σ₂)
          (gs₂.subst σ₂))
        (.inst T.name qs ls₁ ps (as₁.subst σ₁)) := fun σ₁ σ₂ hσ => by
    have hss₀ : EqSubst sig ι (Context.empty.append (S₁.subst (Subst.append σ₁
        ((as₁.subst σ₁).varying decl.varying).toSubst))) (ss₁.subst σ₁).toSubst
        (ss₂.subst σ₂).toSubst := by
      have h := hss.2 σ₁ σ₂ hσ
      rwa [Telescope.subst_subst₀_toSubst₀, ← InstanceArgs.varying_subst,
        Telescope.subst_liftN_subst₀_closed] at h
    exact ValidEqTerm₀.corecStates hd h₀.1 hv hI₁ hadm hpre' hnq hres hSs hg hσ hh hS₁
      (has.2 σ₁ σ₂ hσ) (InstanceArgs.LevelEquiv.refl _) hss₀
  refine ⟨⟨hctx, fun σ₁ σ₂ hσ => ?_⟩, fun σ₁ σ₂ hσ => ?_⟩
  · have hI := (ValidEqTerm₀.instCodata hd h₀ hv hI₁ hadm (has.2 σ₁ σ₂ hσ)).trans
      (ValidEqTerm₀.instCodata hd h₀ hv hI₁ hadm (has.2 σ₂ σ₂ (hσ.right hctx))).symm
    show ValidEqType₀ sig ι (.inst T.name qs ls₁ ps (as₁.subst σ₁))
      (.inst T.name qs ls₁ ps (as₁.subst σ₂))
    revert hI
    rw [TypeDeclaration.AsMany.sort, TypeDeclaration.sortAt, Universe.substLevels]
    cases (decl.sort hI₁.inst).quality
    · exact ValidEqTerm₀.univType
    · exact ValidEqTerm₀.propType
  · rw [Term.corec_subst, Term.corec_subst]
    exact (hcl σ₁ σ₂ hσ).levelEquiv (Term.LevelEquiv.refl _)
      (.corec r T.name qs ps (Level.ListEquiv.of_getFin hI₁.levels hI₂.levels hls)
        (InstanceArgs.LevelEquiv.refl _) (Terms.LevelEquiv.refl _) (States.LevelEquiv.refl _)
        (DestructorBranches.LevelEquiv.refl _))
      (Term.LevelEquiv.refl _)

/-- `(corec)` keeps the meaning. -/
theorem ValidTermΓ.corec {sigT : Signature} {Γ : Scope} {ctx : Context 0 Γ}
    (hent : sig.ValidEntries ι sigT) {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sigT.HasCodataType D decl T) {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hI : decl.AsMany qs ls ps)
    (hadm : decl.constraint hI.inst)
    (hpre : decl.HasPositions hI.inst → sigT.HasPrelude)
    (hnq : decl.HasNested hI.inst → (decl.sort hI.inst).quality = .type)
    {r : Grade}
    (hres : decl.Resumes (sig.interpret ι) hI r)
    {as : InstanceArgs 0 Γ decl.scope}
    (has : ValidInstanceArgsΓ sig ι ctx as
      hI.params)
    {Ss : States 0 Γ} {gs : DestructorBranches 0 Γ} {h' : Nat} {ps' : List Parameter}
    {S : Telescope 0 (Γ.extend decl.varyingParams.length) ps'} {ss : Args 0 Γ ps'}
    (hh : decl.codataTypes[h']? = some T)
    (hS : Ss.get h' = some ⟨decl.varyingParams.length, ps', S⟩)
    (hss : ValidArgsΓ sig ι ctx ss (S.subst₀ (as.varying decl.varying).toSubst₀))
    (hSs : ∀ j T', decl.codataTypes[j]? = some T' →
      ∃ (ps'' : List Parameter) (S' : Telescope 0 (Γ.extend decl.varyingParams.length) ps''),
        Ss.get j = some ⟨decl.varyingParams.length, ps'', S'⟩)
    (hg : CorecBranchesValid sig ι ctx decl qs ls ps hI as r Ss gs) :
    ValidTermΓ sig ι ctx (.corec r D qs ls ps as ss.terms Ss gs) (.inst D qs ls ps as) :=
  ValidEqTermΓ.corec hent h hI hI hadm hpre hnq hres has (fun _ => Level.equivalence.refl _)
    hh hS
    hss (fun j T' hj => have ⟨ps'', S', hS'⟩ := hSs j T' hj; ⟨ps'', S', S', hS', hS'⟩) hg

/-- `(β)` keeps the meaning.

ADE: [`β-redᵛ`][ADE], in `Definition/LogicalRelation/Substitution/Introductions/Pi.agda`.

ADE: [`Σ-β₁ᵛ`][ADE], in `Definition/LogicalRelation/Substitution/Introductions/Sigma/Strong.agda`.

ADE: [`Σ-β₂ᵛ`][ADE], in
`Definition/LogicalRelation/Substitution/Introductions/Sigma/Strong.agda`. -/
theorem ValidEqTermΓ.beta {sigT : Signature} {Γ : Scope} {ctx : Context 0 Γ}
    (hent : sig.ValidEntries ι sigT) {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sigT.HasCodataType D decl T) {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hI : decl.AsMany qs ls ps)
    (hadm : decl.constraint hI.inst)
    (hpre : decl.HasPositions hI.inst → sigT.HasPrelude)
    (hnq : decl.HasNested hI.inst → (decl.sort hI.inst).quality = .type)
    {r : Grade}
    (hres : decl.Resumes (sig.interpret ι) hI r)
    {as : InstanceArgs 0 Γ decl.scope}
    (has : ValidInstanceArgsΓ sig ι ctx as
      hI.params)
    {Ss : States 0 Γ} {gs : DestructorBranches 0 Γ} {h' i : Nat} {ps' : List Parameter}
    {S : Telescope 0 (Γ.extend decl.varyingParams.length) ps'} {ss : Args 0 Γ ps'} {d : Name}
    {p q ς : Grade} {ps₀ : List Parameter} {Ξ₀ : Scope} {Θ₀ : Telescope decl.levels Ξ₀ ps₀}
    {B₀ : Term decl.levels (Ξ₀.extend ps₀.length)} {ψ₀ : ResultOwnership Grade ps₀.length}
    {g : Term 0 (((Γ.extend decl.varyingParams.length).extend ps'.length).extend ps₀.length)}
    {bs : Args 0 Γ ps₀} (hh : decl.codataTypes[h']? = some T)
    (hS : Ss.get h' = some ⟨decl.varyingParams.length, ps', S⟩)
    (hss : ValidArgsΓ sig ι ctx ss (S.subst₀ (as.varying decl.varying).toSubst₀))
    (hi : decl.codataCases[i]? = some (h', T, d))
    (hpos : (T.body hI.inst).Pos d p q ς Ξ₀ Θ₀ B₀ ψ₀)
    (hgi : gs.get i = some ⟨decl.varyingParams.length, ps'.length, ps₀.length, g⟩)
    (hbs : ValidArgsΓ sig ι ctx bs ((Θ₀.substLevels hI.levelSubst).subst
      (hpos.obsSubstOf D qs ls ps as (Term.corec r D qs ls ps as ss.terms Ss gs))))
    (hSs : ∀ j T', decl.codataTypes[j]? = some T' →
      ∃ (ps'' : List Parameter) (S' : Telescope 0 (Γ.extend decl.varyingParams.length) ps''),
        Ss.get j = some ⟨decl.varyingParams.length, ps'', S'⟩)
    (hg : CorecBranchesValid sig ι ctx decl qs ls ps hI as r Ss gs) {w : Term 0 Γ}
    (hw : Term.Resumed (sig.interpret ι) decl.names r qs ls ps
      hI.sort
      (ψ₀.constant.getD .unrestrictedUnrestricted) Ss gs (B₀.blockNest decl.names)
      (((B₀.substLevels hI.levelSubst).subst
        (Subst.liftN _ (hpos.obsSubstOf D qs ls ps as
          (Term.corec r D qs ls ps as ss.terms Ss gs)))).instantiate bs)
      (((g.instantiate ((bs.rename (Ren.weakenN _)).rename (Ren.weakenN ps'.length))).instantiate
        (ss.rename (Ren.weakenN _))).instantiate (as.varying decl.varying)) w) :
    ValidEqTermΓ sig ι ctx (.obs D qs ls ps as (.corec r D qs ls ps as ss.terms Ss gs) d bs.terms) w
      (((B₀.substLevels hI.levelSubst).subst
        (Subst.liftN _ (hpos.obsSubstOf D qs ls ps as
          (Term.corec r D qs ls ps as ss.terms Ss gs)))).instantiate bs) := by
  have hc := ValidTermΓ.corec hent h hI hadm hpre hnq hres has hh hS hss hSs hg
  have hobs := ValidEqTermΓ.obs hent h hI hI hadm hpos has (fun _ => Level.equivalence.refl _)
    hc hbs
  obtain ⟨h₀, hv⟩ := hent.hasCodataType h
  have hctx := has.1
  have hd := hctx.distinct
  have hD : T.name = D := h.2.2
  subst hD
  refine ⟨hobs.1, fun σ₁ σ₂ hσ => ?_⟩
  cases hq : hpos.sort.quality
  case prop =>
    have hσ₁ := hσ.left hctx
    have scope_subst {a} (x : Var Ξ₀ a) := hpos.obsSubstOf_subst σ₁ T.name qs ls ps as
      (.corec r T.name qs ls ps as ss.terms Ss gs) x
    have hbs' := hbs.2 σ₁ σ₁ hσ₁
    rw [Telescope.subst_subst_of scope_subst] at hbs'
    have hp : ComputesToProp sig ι ((((B₀.substLevels hI.levelSubst).subst
        (Subst.liftN _ (hpos.obsSubstOf T.name qs ls ps as
          (Term.corec r T.name qs ls ps as ss.terms Ss gs)))).instantiate bs).subst σ₁) := by
      rw [Term.instantiate_subst, Term.subst_subst_of (Subst.liftN_subst_of _ scope_subst)]
      exact (ValidEqTerm₀.obs hd h₀ hv hI hadm hpos (has.2 σ₁ σ₁ hσ₁) (hc.2 σ₁ σ₁ hσ₁)
        hbs').2.2 hq
    exact (hobs.2 σ₁ σ₂ hσ).prop_any hd hp
  have scope_subst₂ : ∀ {a} (x : Var Ξ₀ a),
      (hpos.obsSubstOf T.name qs ls ps as (.corec r T.name qs ls ps as ss.terms Ss gs) x).subst
        (Subst.liftN a.params.length σ₂) =
      hpos.obsSubstOf T.name qs ls ps (as.subst σ₂) (.corec r T.name qs ls ps (as.subst σ₂)
        (ss.subst σ₂).terms (Ss.subst σ₂) (gs.subst σ₂)) x := fun x => by
    rw [hpos.obsSubstOf_subst]
    simp only [Term.subst, ← Args.terms_subst]
  have hw₂ := hw.subst σ₂
  rw [Term.instantiate₃_subst_closed, Term.instantiate_subst,
    Term.subst_subst_of (Subst.liftN_subst_of _ scope_subst₂), Term.instantiate_eq_subst,
    Term.subst_append, ← InstanceArgs.varying_subst] at hw₂
  have hred := Red.beta_corec (ι := ι) hd h₀ hI hi hpos hq hgi σ₂ (ss.subst σ₂) (bs.subst σ₂)
    (D' := T.name) (qs' := qs) (ls' := ls) (ps'' := ps) (as' := as.subst σ₂) (hw := hw₂)
  have h₁ := hobs.2 σ₁ σ₂ hσ
  simp only [Term.subst, ← Args.terms_subst] at h₁
  have h₂ := ((ValidEqTerm₀.red_iff hd hred).1 h₁.symm).symm
  simp only [Term.subst, ← Args.terms_subst]
  exact h₂

end

end Sic.Core
