module

public import Sic.Core.RunTime.Relation
public import Sic.Core.Soundness.Corecursors.NestedMaps
import Sic.Core.Meaning.Equality.Nesting
import Sic.Core.Meaning.RunTime.Nesting
import Sic.Core.Meaning.Uniqueness.Per
import Sic.Core.Positivity.Substitution
import Sic.Core.RunTime.Relation.DeclaredTypes
import Sic.Core.Soundness.Substitution
import Sic.Core.Substitution.Nesting
import Sic.Core.Syntax.Signature

/-!
# Sources of the Resumptions at Run Time

This module reads the relation of run time that a nesting gives a type of annex 21 of RFC 36 at the
value that a resumption takes: an observed value destructor by destructor, and a value of a
constructor field by field.
At an instance of a declared type, the relation is thus read without the relation of its levels: the
values of a codata type are in a family consistent with its destructors, and those of a data type in
each family closed under its constructors.
A type without position and an instance with positions are read alike.

ADE have no declared types, and no nesting.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {sig : Signature} {ι : Interpretation} {P : Program}

/-! ## Sources of the Destructors and of the Fields -/

/-- The term `t` runs as the value at `a` at the type `A` by the relation that the nesting `τ` gives
it: that of its position when it is one, or that of `A` as a type of some level at this nesting. -/
def RunNestAs (sig : Signature) (ι : Interpretation) (P : Program) (τ : Nest RunNestLeaf)
    (A : Term 0 []) : RunRel :=
  fun H t a => (∃ Y, τ = .direct Y ∧ Y A H t a) ∨
    ∃ n R, RunNestRel sig ι P n (fun m _ => levelRel sig ι m) τ A R ∧ R H t a

/-- A term of a type without position runs by the relation of this type. -/
theorem RunNestAs.plain_iff (hd : sig.Distinct) {A t : Term 0 []} {H : Heap} {a : Nat} :
    RunNestAs sig ι P .plain A H t a ↔ RunsAs sig ι P H t a A := by
  constructor
  · rintro (⟨_, h, _⟩ | ⟨n, R, hR, h⟩)
    · exact nomatch h
    · cases hR with
      | plain hA hR => exact hR.runsAs hA h
  · intro h
    obtain ⟨n, v, R, hA, hR⟩ : ∃ n v R, Computesι sig ι A v ∧
        RunFieldRel sig ι P n (fun m _ => levelRel sig ι m) v R := by
      obtain ⟨v, hA, ⟨n, b, hp⟩ | ⟨R, hR, -⟩⟩ := h
      · exact ⟨n + 1, v, _, hA, .propBelow n (Nat.lt_succ_self n) hp⟩
      · cases hR with
        | univ n hR => exact ⟨n + 1, v, _, hA, .univBelow n (Nat.lt_succ_self n) hR⟩
        | prop n b hp _ => exact ⟨n + 1, v, _, hA, .propBelow n (Nat.lt_succ_self n) hp⟩
    exact .inr ⟨n, R, .plain hA hR, hR.of_runsAs hd hA h⟩

/-- A term of a position runs by the relation of this position. -/
theorem RunNestAs.direct_inv {Y : RunNestLeaf} {A t : Term 0 []} {H : Heap} {a : Nat}
    (h : RunNestAs sig ι P (.direct Y) A H t a) : Y A H t a := by
  rcases h with ⟨Y', h, h'⟩ | ⟨n, R, hR, h⟩
  · cases h
    exact h'
  · exact (hR.direct_inv rfl H t a).1 h

/-- The value at `a` has the observations `o`: at a destructor whose result has no position, the
observation at equal arguments is equal to itself, and the result computes to a proposition when the
sort of the destructor is one of propositions; and at a destructor that is not erased, the
observation of the value evaluates, at any arguments that run, to a value that the observation of
`o` runs as, by the relation that its nesting gives the result type. -/
def RunDesSource (sig : Signature) (ι : Interpretation) (P : Program) (D : Name)
    (m : Name → Option RunNestLeaf) {Γ : Scope} (ν : Nesting RunNestLeaf Γ) {ns : List Name}
    (ds : Destructors 0 Γ ns) (θ : Subst 0 [] Γ) (H : Heap) (o : Observations) (a : Nat) : Prop :=
  ∀ (d : Name) (p q ς : Grade) (ps : List Parameter) (Ξ : Scope) (Θ : Telescope 0 Ξ ps)
    (B : Term 0 (Ξ.extend ps.length)) (ψ : ResultOwnership Grade ps.length)
    (hpos : ds.Pos d p q ς Ξ Θ B ψ),
    (B.nest m (Nesting.liftN ps.length (hpos.nesting @ν)) = .plain → ∀ ts us : Args 0 [] ps,
      EqSubst sig ι (Context.empty.append (Θ.subst (hpos.obsSubst o θ))) ts.toSubst us.toSubst →
      ValidEqTerm₀ sig ι ((o d ps).subst ts.toSubst) ((o d ps).subst us.toSubst)
          (B.subst (Subst.append (hpos.obsSubst o θ) ts.toSubst)) ∧
        (hpos.sort.quality = .prop →
          ComputesToProp sig ι (B.subst (Subst.append (hpos.obsSubst o θ) ts.toSubst)))) ∧
    (p ∉ Mode.oneOne.erased → ∃ i, sig.destructorCase D d = some i ∧
      ∀ H', H.Extends H' → ∀ (ts : Args 0 [] ps) (bs : List Nat),
      EqSubst sig ι (Context.empty.append (Θ.subst (hpos.obsSubst o θ))) ts.toSubst ts.toSubst →
      RunsAsArgs sig ι P H' (Parameter.grades ps) ts bs (Θ.subst (hpos.obsSubst o θ)) →
      ∀ ϖ, ∃ w H'' tr, EvalObs P ϖ H' a i (ψ.map Grade.run) ς.run (ps.map (·.usage.run))
          (ps.map (·.requirement.run)) bs w H'' tr ∧
        RunNestAs sig ι P (B.nest m (Nesting.liftN ps.length (hpos.nesting @ν)))
          (B.subst (Subst.append (hpos.obsSubst o θ) ts.toSubst)) H'' ((o d ps).subst ts.toSubst) w)

/-- The relation of the observations of an instance with positions gives the source of these
observations. -/
theorem RunNestDesRel.source (hd : sig.Distinct) {n : Nat} {D : Name}
    {m : Name → Option RunNestLeaf} :
    {Γ : Scope} → {ν : Nesting RunNestLeaf Γ} → {ns : List Name} → {ds : Destructors 0 Γ ns} →
      {θ : Subst 0 [] Γ} → {S : RunObsRel} →
      RunNestDesRel sig ι P n (fun m _ => levelRel sig ι m) D m @ν ds @θ S →
      ∀ {H : Heap} {o : Observations} {a : Nat}, S H o a →
        RunDesSource sig ι P D m @ν ds @θ H o a
  | _, _, _, _, _, _, .nil, _, _, _, _ => fun _ _ _ _ _ _ _ _ _ hpos => nomatch hpos
  | _, _, _, _, _, _, .cons (ps := ps₀) (SΘ := SΘ) hi hν hΘ hRΘ F R hF hR G hG hresp hκB, H, o, a,
      ⟨hA, hrun, hS⟩ => by
    intro d p q ς ps Ξ Θ B ψ hpos
    cases hpos with
    | here =>
      refine ⟨fun _ ts us hts => ?_, fun hp => ⟨_, hi, fun H' hH' ts bs hts hbs ϖ => ?_⟩⟩
      · have hts' := (TelRel.eqSubst_iff_plain hd hΘ ts us).2 hts
        have hF' := hF ts
          ((TelRel.isPer hd (levelRel_isPer_lt hd n) (fun _ => .plain) hΘ).left hts')
        exact ⟨(NestRel.plain_validEqTerm_iff hd hF' _ _).1 (hA ts us hts'),
          fun hq => hF'.computesToProp hq⟩
      · have hbs' := RunTelRel.of_runsAsArgs_plain hd hRΘ _
          (fun _ _ hl h => by rwa [Parameter.grades_of_getElem? hl]) ts hts bs hbs
        have htt := (TelRel.eqSubst_iff_plain hd hΘ ts ts).2 hts
        obtain ⟨w, H'', tr, hev, hw⟩ := hrun hp H' hH' ts bs hbs' ϖ
        exact ⟨w, H'', tr, hev, .inr ⟨n, _, hν ▸ hR ts htt, hw⟩⟩
    | there hpos => exact RunNestDesRel.source hd (hG _ hA) hS d p q ς ps Ξ Θ B ψ hpos
  | _, _, _, _, _, _, .nested (ps := ps₀) (SΘ := SΘ) hi hν hΘ hRΘ R hR G hG hκB, H, o, a,
      ⟨hrun, hS⟩ => by
    intro d p q ς ps Ξ Θ B ψ hpos
    cases hpos with
    | here =>
      refine ⟨fun h => absurd h hν, fun hp => ⟨_, hi, fun H' hH' ts bs hts hbs ϖ => ?_⟩⟩
      have hbs' := RunTelRel.of_runsAsArgs_plain hd hRΘ _
        (fun _ _ hl h => by rwa [Parameter.grades_of_getElem? hl]) ts hts bs hbs
      have htt := (TelRel.eqSubst_iff_plain hd hΘ ts ts).2 hts
      obtain ⟨w, H'', tr, hev, hw⟩ := hrun hp H' hH' ts bs hbs' ϖ
      exact ⟨w, H'', tr, hev, .inr ⟨n, _, hR ts htt, hw⟩⟩
    | there hpos => exact RunNestDesRel.source hd (hG _) hS d p q ς ps Ξ Θ B ψ hpos

/-- The relation of the observations of a codata type gives the source of these observations, at the
nestings that it reads. -/
theorem RunDesRel.source (hd : sig.Distinct) {n : Nat} {D : Name}
    {m : Name → Option RunNestLeaf} :
    {Γ : Scope} → {ν : Nesting RunNestLeaf Γ} → {ns : List Name} → {ds : Destructors 0 Γ ns} →
      {θ : Subst 0 [] Γ} → {rs : Nat → Nest RunNestLeaf} → {S : RunObsRel} →
      RunDesRel sig ι P n (fun m _ => levelRel sig ι m) D rs ds @θ S →
      (∀ i, rs i = ds.nestInAt m @ν i) → ∀ {H : Heap} {o : Observations} {a : Nat}, S H o a →
        RunDesSource sig ι P D m @ν ds @θ H o a
  | _, _, _, _, _, _, _, .nil, _, _, _, _, _ => fun _ _ _ _ _ _ _ _ _ hpos => nomatch hpos
  | _, ν, _, _, _, _, _, .cons (ps := ps₀) (B := B₀) (SΘ := SΘ) hi hΘ hRΘ F R hB hF hR G hG hresp
      hrs hκB, h, H, o, a, ⟨hA, hrun, hS⟩ => by
    have hν : B₀.nest m (Nesting.liftN ps₀.length @ν) = .plain := (h 0).symm.trans hrs
    intro d p q ς ps Ξ Θ B ψ hpos
    cases hpos with
    | here =>
      refine ⟨fun _ ts us hts => ?_, fun hp => ⟨_, hi, fun H' hH' ts bs hts hbs ϖ => ?_⟩⟩
      · have hts' := (TelRel.eqSubst_iff_plain hd hΘ ts us).2 hts
        have htt := (TelRel.isPer hd (levelRel_isPer_lt hd n) (fun _ => .plain) hΘ).left hts'
        obtain ⟨_, hv⟩ := hB ts htt
        have hF' := NestRel.plain hv (hF ts htt _ hv)
        exact ⟨(NestRel.plain_validEqTerm_iff hd hF' _ _).1 (hA ts us hts'),
          fun hq => hF'.computesToProp hq⟩
      · have hbs' := RunTelRel.of_runsAsArgs_plain hd hRΘ _
          (fun _ _ hl h => by rwa [Parameter.grades_of_getElem? hl]) ts hts bs hbs
        have htt := (TelRel.eqSubst_iff_plain hd hΘ ts ts).2 hts
        obtain ⟨w, H'', tr, hev, hw⟩ := hrun hp H' hH' ts bs hbs' ϖ
        obtain ⟨_, hv⟩ := hB ts htt
        exact ⟨w, H'', tr, hev, .inr ⟨n, _, hν ▸ .plain hv (hR ts htt _ hv), hw⟩⟩
    | there hpos =>
      exact RunDesRel.source hd (hG _ hA) (fun i => h (i + 1)) hS d p q ς ps Ξ Θ B ψ hpos
  | _, ν, _, _, _, _, _, .recursive (ps := ps₀) (B := B₀) hi hrs hRΘ R hR G hG, h, H, o, a,
      ⟨hrun, hS⟩ => by
    have hν : B₀.nest m (Nesting.liftN ps₀.length @ν) = _ := (h 0).symm.trans hrs
    intro d p q ς ps Ξ Θ B ψ hpos
    cases hpos with
    | here =>
      refine ⟨(fun h => nomatch hν.symm.trans h),
        fun hp => ⟨_, hi, fun H' hH' ts bs hts hbs ϖ => ?_⟩⟩
      have hbs' := RunTelRel.of_runsAsArgs_plain hd hRΘ _
        (fun _ _ hl h => by rwa [Parameter.grades_of_getElem? hl]) ts hts bs hbs
      obtain ⟨w, H'', tr, hev, hw⟩ := hrun hp H' hH' ts bs hbs' ϖ
      exact ⟨w, H'', tr, hev, .inl ⟨_, hν, (hR ts _ _ hbs' _ _ _).1 hw⟩⟩
    | there hpos => exact RunDesRel.source hd (hG _) (fun i => h (i + 1)) hS d p q ς ps Ξ Θ B ψ hpos
  | _, ν, _, _, _, rs, _, .nested (ps := ps₀) (B := B₀) hi hrs hRΘ R hR G hG, h, H, o, a,
      ⟨hrun, hS⟩ => by
    have h₀ : rs 0 = B₀.nest m (Nesting.liftN ps₀.length @ν) := h 0
    intro d p q ς ps Ξ Θ B ψ hpos
    cases hpos with
    | here =>
      refine ⟨(fun h => nomatch (h₀.symm.trans hrs).symm.trans h),
        fun hp => ⟨_, hi, fun H' hH' ts bs hts hbs ϖ => ?_⟩⟩
      have hbs' := RunTelRel.of_runsAsArgs_plain hd hRΘ _
        (fun _ _ hl h => by rwa [Parameter.grades_of_getElem? hl]) ts hts bs hbs
      obtain ⟨w, H'', tr, hev, hw⟩ := hrun hp H' hH' ts bs hbs' ϖ
      exact ⟨w, H'', tr, hev, .inr ⟨n, _, h₀ ▸ hR ts _ _ hbs', hw⟩⟩
    | there hpos => exact RunDesRel.source hd (hG _) (fun i => h (i + 1)) hS d p q ς ps Ξ Θ B ψ hpos

/-- The terms `t̄` of the fields run as the values at `ā` one by one, by the relation that its
nesting gives the type of each field that is not erased, which computes to a type, read at the terms
`t̄` of the fields before it; a term whose type has no position is equal to itself. -/
def RunTelSource (sig : Signature) (ι : Interpretation) (P : Program)
    (m : Name → Option RunNestLeaf) :
    {Γ : Scope} → Nesting RunNestLeaf Γ → {ps : List Parameter} → Telescope 0 Γ ps →
      Subst 0 [] Γ → Heap → Terms 0 [] → List Nat → Prop
  | _, _, [], .nil, _, _, .nil, [] => True
  | _, ν, _ :: _, .cons _ p A Θ, θ, H, .cons t ts, a :: as =>
    (A.nest m @ν = .plain → ValidEqTerm₀ sig ι t t (A.subst θ)) ∧
      (p.usage ∉ Mode.oneOne.erased →
        RunNestAs sig ι P (A.nest m @ν) (A.subst θ) H t a ∧ (A.subst θ).ComputesToType sig ι) ∧
      RunTelSource sig ι P m (Nesting.lift @ν) Θ (Subst.snoc (e := .var) θ t) H ts as
  | _, _, _, _, _, _, _, _ => False

theorem RunTelSource.length_eq {m : Name → Option RunNestLeaf} :
    {ps : List Parameter} → {Γ : Scope} → {ν : Nesting RunNestLeaf Γ} → {Θ : Telescope 0 Γ ps} →
      {θ : Subst 0 [] Γ} → {H : Heap} → {ts : Terms 0 []} → {as : List Nat} →
      RunTelSource sig ι P m @ν Θ @θ H ts as → ts.length = ps.length
  | [], _, _, .nil, _, _, ts, as, h => by
    cases ts <;> cases as <;> first | rfl | exact h.elim
  | _ :: _, _, _, .cons _ _ _ _, _, _, ts, as, h => by
    cases ts with
    | nil => exact h.elim
    | cons t ts =>
    cases as with
    | nil => exact h.elim
    | cons a as => exact congrArg (· + 1) (RunTelSource.length_eq h.2.2)

/-- The relation of the fields gives the source of these fields, when the types used compute to
types. -/
theorem RunTelRel.source (hd : sig.Distinct) {n : Nat} {m : Name → Option RunNestLeaf} :
    {ps : List Parameter} → {Γ : Scope} → {ν : Nesting RunNestLeaf Γ} → (Θ : Telescope 0 Γ ps) →
      {θ : Subst 0 [] Γ} → {rs : Nat → Nest RunNestLeaf} → {S : RunFieldsRel} →
      RunTelRel sig ι P n (fun m _ => levelRel sig ι m) rs (Θ.subst θ) S →
      (∀ i, rs i = Θ.nestInAt m @ν i) → ∀ {H : Heap} {ts : Terms 0 []} {as : List Nat},
      S H ts as → (Θ.subst θ).UsedTypes sig ι ts → RunTelSource sig ι P m @ν Θ @θ H ts as
  | [], _, _, .nil, _, _, _, h, _, H, ts, as, hS, _ => by
    cases h
    cases ts <;> cases as <;> first | trivial | exact hS.elim
  | _ :: _, _, ν, .cons _ _ A Θ, θ, rs, _, h, hr, H, ts, as, hS, hu => by
    have h₀ : rs 0 = A.nest m @ν := hr 0
    rw [Telescope.subst] at h hu
    cases h with
    | cons hA hF hR G hG hrs =>
      cases ts with
      | nil => exact hS.elim
      | cons t ts =>
      cases as with
      | nil => exact hS.elim
      | cons a as =>
      refine ⟨fun _ => (NestRel.plain_validEqTerm_iff hd (.plain hA hF) _ _).1 hS.1.1,
        fun hp => ⟨.inr ⟨n, _, (h₀.symm.trans hrs) ▸ .plain hA hR, hS.1.2 hp⟩, hu.1 hp⟩, ?_⟩
      have h' := hG t hS.1.1
      have hu := hu.2
      rw [Telescope.subst_lift_single_snoc] at h' hu
      exact RunTelRel.source hd Θ h' (fun i => hr (i + 1)) hS.2 hu
    | nested hrs hR G hG hκ =>
      cases ts with
      | nil => exact hS.elim
      | cons t ts =>
      cases as with
      | nil => exact hS.elim
      | cons a as =>
      refine ⟨fun h => absurd (h₀.trans h) hrs,
        fun hp => ⟨.inr ⟨n, _, h₀ ▸ hR, hS.1 hp⟩, hu.1 hp⟩, ?_⟩
      have h' := hG t
      have hu := hu.2
      rw [Telescope.subst_lift_single_snoc] at h' hu
      exact RunTelRel.source hd Θ h' (fun i => hr (i + 1)) hS.2 hu

/-! ## Sources at the Positions of a Resumption -/

section

variable (sig ι P) (names : List Name) (κ : Universe 0) (r : Grade) (Ss : States 0 [])

/-- `RunDesSource` at the nestings `ν` of positions `β`: the value of a position `b` runs by the
relation `σ b` at its type, whose own positions, at `q b`, hold the types of the positions of the
states `Ss`. -/
def RunDesSourceAt {β : Type} (q : β → Nest Name) (σ : β → Nest RunNestLeaf) (D : Name)
    (m : Name → Option β) {Γ : Scope} (ν : Nesting β Γ) {ns : List Name}
    (ds : Destructors 0 Γ ns) (θ : Subst 0 [] Γ) (H : Heap) (o : Observations) (a : Nat) : Prop :=
  ∀ (d : Name) (p q' ς : Grade) (ps : List Parameter) (Ξ : Scope) (Θ : Telescope 0 Ξ ps)
    (B : Term 0 (Ξ.extend ps.length)) (ψ : ResultOwnership Grade ps.length)
    (hpos : ds.Pos d p q' ς Ξ Θ B ψ),
    (B.nest m (Nesting.liftN ps.length (hpos.nesting @ν)) = .plain → ∀ ts us : Args 0 [] ps,
      EqSubst sig ι (Context.empty.append (Θ.subst (hpos.obsSubst o θ))) ts.toSubst us.toSubst →
      ValidEqTerm₀ sig ι ((o d ps).subst ts.toSubst) ((o d ps).subst us.toSubst)
          (B.subst (Subst.append (hpos.obsSubst o θ) ts.toSubst)) ∧
        (hpos.sort.quality = .prop →
          ComputesToProp sig ι (B.subst (Subst.append (hpos.obsSubst o θ) ts.toSubst)))) ∧
    (p ∉ Mode.oneOne.erased → ∃ i, sig.destructorCase D d = some i ∧
      ∀ H', H.Extends H' → ∀ (ts : Args 0 [] ps) (bs : List Nat),
      EqSubst sig ι (Context.empty.append (Θ.subst (hpos.obsSubst o θ))) ts.toSubst ts.toSubst →
      RunsAsArgs sig ι P H' (Parameter.grades ps) ts bs (Θ.subst (hpos.obsSubst o θ)) →
      ∀ ϖ, ∃ w H'' tr, EvalObs P ϖ H' a i (ψ.map Grade.run) ς.run (ps.map (·.usage.run))
          (ps.map (·.requirement.run)) bs w H'' tr ∧
        RunNestAs sig ι P ((B.nest m (Nesting.liftN ps.length (hpos.nesting @ν))).bind σ)
          ((B.subst (Subst.append (hpos.obsSubst o θ) ts.toSubst)).positionsIn names κ r Grade.one
            Ss ((B.nest m (Nesting.liftN ps.length (hpos.nesting @ν))).bind q))
          H'' ((o d ps).subst ts.toSubst) w)

/-- `RunTelSource` at the nestings `ν` of positions `β`, as `RunDesSourceAt`. -/
def RunTelSourceAt {β : Type} (q : β → Nest Name) (σ : β → Nest RunNestLeaf)
    (m : Name → Option β) :
    {Γ : Scope} → Nesting β Γ → {ps : List Parameter} → Telescope 0 Γ ps →
      Subst 0 [] Γ → Heap → Terms 0 [] → List Nat → Prop
  | _, _, [], .nil, _, _, .nil, [] => True
  | _, ν, _ :: _, .cons _ p A Θ, θ, H, .cons t ts, a :: as =>
    (A.nest m @ν = .plain → ValidEqTerm₀ sig ι t t (A.subst θ)) ∧
      (p.usage ∉ Mode.oneOne.erased →
        RunNestAs sig ι P ((A.nest m @ν).bind σ)
          ((A.subst θ).positionsIn names κ r Grade.one Ss ((A.nest m @ν).bind q)) H t a ∧
        ((A.subst θ).positionsIn names κ r Grade.one Ss
          ((A.nest m @ν).bind q)).ComputesToType sig ι) ∧
      RunTelSourceAt q σ m (Nesting.lift @ν) Θ (Subst.snoc (e := .var) θ t) H ts as
  | _, _, _, _, _, _, _, _ => False

end

variable {names : List Name} {κ : Universe 0} {r : Grade} {Ss : States 0 []}

/-- The source of the observations of a type whose positions hold the types of the positions of the
states is their source at the positions of a resumption. -/
theorem RunDesSource.sourceAt {β : Type} {q : β → Nest Name} {σ : β → Nest RunNestLeaf} {D : Name}
    {m : Name → Option β} {m₀ : Name → Option RunNestLeaf} {Γ : Scope} {ν : Nesting β Γ}
    {τ₀ : Nesting RunNestLeaf Γ} {Λ : Nesting Name Γ} {ns : List Name} {ds : Destructors 0 Γ ns}
    {θ θ₀ : Subst 0 [] Γ} {H : Heap} {o : Observations} {a : Nat}
    (h : RunDesSource sig ι P D m₀ @τ₀ ds @θ₀ H o a) (hm : Nest.MarksBind σ m m₀)
    (hν : ∀ (e : Scope.Entry) (x : Var Γ e), (ν x).bind σ = τ₀ x)
    (hds : DesPositions q m @ν @Λ ds)
    (hθ : Subst.PositionsOf names κ r Grade.one Ss Λ θ θ₀) :
    RunDesSourceAt sig ι P names κ r Ss q σ D m @ν ds @θ H o a := by
  intro d p q' ς ps Ξ Θ B ψ hpos
  have hB := hpos.nest_of_nestInAt (Nest.bind q) hds.2
  have hτ := Term.nest_bind σ hm (Nesting.liftN_bind σ ps.length (hpos.nesting_bind σ hν)) B
  have hφ := hpos.positionsOf o hθ
  have hΘ : Θ.subst (hpos.obsSubst o θ₀) = Θ.subst (hpos.obsSubst o θ) :=
    Telescope.subst_eq_of_avoids fun {e} y => by
      by_cases hy : hpos.nesting @Λ y = .plain
      · have he := (hφ e y).2
        dsimp only at he
        rw [he, hy, Term.positionsIn_plain]
        exact .inl rfl
      · exact .inr (hpos.avoids hds.1 e y hy)
  have hB' := fun ts : Args 0 [] ps =>
    Term.subst_positionsOf Level.var B (hφ.append ts.toSubst) (hpos.positive hds.1)
  simp only [Term.substLevels_var, hB] at hB'
  obtain ⟨h₁, h₂⟩ := h d p q' ς ps Ξ Θ B ψ hpos
  simp only [← hτ, hB', hΘ] at h₁ h₂
  refine ⟨fun hp ts us hts => ?_, h₂⟩
  simp only [hp, Nest.bind, Term.positionsIn_plain] at h₁
  exact h₁ trivial ts us hts

/-- `RunDesSource.sourceAt` of the fields. -/
theorem RunTelSource.sourceAt {β : Type} {q : β → Nest Name} {σ : β → Nest RunNestLeaf}
    {m : Name → Option β} {m₀ : Name → Option RunNestLeaf} (hm : Nest.MarksBind σ m m₀) :
    {ps : List Parameter} → {Γ : Scope} → {ν : Nesting β Γ} →
    {τ₀ : Nesting RunNestLeaf Γ} → {Λ : Nesting Name Γ} → {Θ : Telescope 0 Γ ps} →
    {θ θ₀ : Subst 0 [] Γ} → {H : Heap} → {ts : Terms 0 []} → {as : List Nat} →
    RunTelSource sig ι P m₀ @τ₀ Θ @θ₀ H ts as →
    (∀ (e : Scope.Entry) (x : Var Γ e), (ν x).bind σ = τ₀ x) →
    TelPositions q m @ν @Λ Θ → Subst.PositionsOf names κ r Grade.one Ss Λ θ θ₀ →
    RunTelSourceAt sig ι P names κ r Ss q σ m @ν Θ @θ H ts as
  | [], _, _, _, _, .nil, _, _, _, ts, as, h, _, _, _ => by
    cases ts <;> cases as <;> first | trivial | exact h.elim
  | _ :: _, _, ν, _, Λ, .cons _ _ A Θ, θ, θ₀, _, ts, as, h, hν, hΘ, hθ => by
    cases ts with
    | nil => exact h.elim
    | cons t ts =>
    cases as with
    | nil => exact h.elim
    | cons a as =>
    obtain ⟨h₁, h₂, h₃⟩ := h
    have hA : A.nest (fun _ => none) @Λ = (A.nest m @ν).bind q := hΘ.2 0
    have hτ := Term.nest_bind σ hm hν A
    have hA' := Term.subst_positionsOf Level.var A hθ fun e x hx => (hΘ.1 e x hx).cons_inv.1
    rw [Term.substLevels_var, hA] at hA'
    rw [← hτ, hA'] at h₁ h₂
    refine ⟨fun hp => ?_, h₂, ?_⟩
    · have h₁ := h₁ (by rw [hp]; rfl)
      rw [hp] at h₁
      simpa only [Nest.bind, Term.positionsIn_plain] using h₁
    · exact RunTelSource.sourceAt hm h₃ (Nesting.lift_bind σ hν)
        ⟨fun e x hx => by
          cases x with
          | zero => exact absurd rfl hx
          | succ x => exact (hΘ.1 e x hx).cons_inv.2, fun i => hΘ.2 (i + 1)⟩
        (hθ.snoc (e₀ := .var) t)

/-! ## Sources at an Instance of a Declared Type -/

section

variable {decl : TypeDeclaration} {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}

/-- The term `t` of the instance `A` of the codata type `D` computes to a term that a family `X₀`
relates to the value at `a`, each element of which is a corecursor at an instance of the block and a
value that has its observations at the nestings `τ̄` of the arguments, with `X₀` at the positions of
the block. -/
def RunCodataSource (sig : Signature) (ι : Interpretation) (P : Program)
    (hI : decl.AsMany qs ls ps) (τs : List (Nest RunNestLeaf)) (D : Name) (A : Term 0 []) :
    RunRel := fun H t a =>
  ∃ X₀ : RunBlockFamily, RunRel.computed sig ι (fun H v a => X₀ D A (H, v, a)) H t a ∧
    ∀ D b H v a, X₀ D b (H, v, a) → ∃ T' ∈ decl.codataTypes, ∃ (ls' : List (Level 0))
      (hI' : decl.AsMany qs ls' ps) (as' : InstanceArgs 0 [] decl.scope),
      T'.name = D ∧ b = .inst T'.name qs ls' ps as' ∧ ∃ o, v.CorecObservations T'.name o ∧
        RunDesSource sig ι P T'.name (Nest.marks decl.names (RunBlockFamily.leaf sig ι X₀))
          (Nesting.ofArgs τs) ((T'.body hI.inst).substLevels hI'.levelSubst) as'.toSubst H o a

/-- The term `t` of the instance `A` of the data type `D` computes to a term that is, with the value
at `a`, in each family `C` closed under the constructors: `C` relates a term of a constructor and a
value of this constructor whose fields run at the nestings `τ̄` of the arguments, with a family that
`C` contains at the positions of the block. -/
def RunDataSource (sig : Signature) (ι : Interpretation) (P : Program)
    (hI : decl.AsMany qs ls ps) (τs : List (Nest RunNestLeaf)) (D : Name) (A : Term 0 []) :
    RunRel := fun H t a =>
  ∃ v, Computesι sig ι t v ∧ ∀ C : RunBlockFamily,
    (∀ X : RunBlockFamily, (∀ D b x, X D b x → C D b x) → ∀ T' ∈ decl.dataTypes,
      ∀ c ∈ T'.constructors, ∀ (ls' : List (Level 0)) (hI' : decl.AsMany qs ls' ps)
      (as' : InstanceArgs 0 [] decl.scope) (H : Heap) (ts : Terms 0 []) (as : List Nat)
      (v : Term 0 []) (a i : Nat), v.IsCtor T'.name c.name ts →
      sig.constructorCase T'.name c.name = some i →
      H[a]? = some (.ctor i ((c.params hI.inst).map (·.usage.run))
        ((c.params hI.inst).map (·.requirement.run)) as) →
      RunTelSource sig ι P (Nest.marks decl.names (RunBlockFamily.leaf sig ι X))
        (Nesting.ofArgs τs) ((c.fields hI.inst).substLevels hI'.levelSubst) as'.toSubst H ts as →
      C T'.name (.inst T'.name qs ls' ps as') (H, v, a)) → C D A (H, v, a)

variable {hI : decl.AsMany qs ls ps} {τs : List (Nest RunNestLeaf)} {E : IndexRel (Term 0 [])}
  {D : Name} {A : Term 0 []}

/-- The relation of a block of codata types gives the source of its terms. -/
theorem RunCodataSource.of_runBlockRel
    {S : RunBlockFamily → CodataType decl.sorts decl.grades decl.levels decl.scope → Term 0 [] →
      RunObsRel} (hE : decl.IndexData qs ls ps E) (hA : E D A A)
    (hS : ∀ X : RunBlockFamily, X.Respects E → ∀ T' ∈ decl.codataTypes,
      ∀ (ls' : List (Level 0)) (hI' : decl.AsMany qs ls' ps) (as' : InstanceArgs 0 [] decl.scope),
      E T'.name (.inst T'.name qs ls' ps as') (.inst T'.name qs ls' ps as') → ∀ H o a,
      S X T' (.inst T'.name qs ls' ps as') H o a →
        RunDesSource sig ι P T'.name (Nest.marks decl.names (RunBlockFamily.leaf sig ι X))
          (Nesting.ofArgs τs) ((T'.body hI.inst).substLevels hI'.levelSubst) as'.toSubst H o a)
    (hr : ∀ X : RunBlockFamily, X.Respects E → ∀ T' ∈ decl.codataTypes, ∀ A', E T'.name A' A' →
      ∀ H o a, S X T' A' H o a ↔ S (X.restrict E) T' A' H o a)
    (hm : Family.Mono E (CodataType.runBlockStep decl.codataTypes S)) {H : Heap} {t : Term 0 []}
    {a : Nat} (h : (CodataType.runBlockRel decl.codataTypes E S D A).computed sig ι H t a) :
    RunCodataSource sig ι P hI τs D A H t a := by
  obtain ⟨v, hv, hx⟩ := h
  refine ⟨Family.restrict (Family.gfp E (CodataType.runBlockStep decl.codataTypes S)) E,
    ⟨v, hv, hA, hx⟩, ?_⟩
  rintro D b H v a ⟨hE', hx⟩
  obtain ⟨T', hT', rfl, o, ho, hS'⟩ := Family.gfp_consistent hm _ _ hE' _ hx
  obtain ⟨ls', hI', as', rfl⟩ := hE.inst hI hE'
  exact ⟨T', hT', ls', hI', as', rfl, rfl, o, ho,
    hS _ (Family.Respects.restrict hE.isPer Family.gfp_respects) T' hT' ls' hI' as'
      hE' _ _ _ ((hr _ Family.gfp_respects T' hT' _ hE' _ _ _).1 hS')⟩

/-- The relation of a block of data types gives the source of its terms. -/
theorem RunDataSource.of_runBlockRel
    {S : RunBlockFamily → Constructor decl.sorts decl.grades decl.levels decl.scope → Term 0 [] →
      RunFieldsRel} (hE : decl.IndexData qs ls ps E) (hA : E D A A)
    (hS : ∀ X : RunBlockFamily, X.Respects E → ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors,
      ∀ (ls' : List (Level 0)) (hI' : decl.AsMany qs ls' ps) (as' : InstanceArgs 0 [] decl.scope),
      E T'.name (.inst T'.name qs ls' ps as') (.inst T'.name qs ls' ps as') → ∀ H ts as,
      S X c (.inst T'.name qs ls' ps as') H ts as →
        RunTelSource sig ι P (Nest.marks decl.names (RunBlockFamily.leaf sig ι X))
          (Nesting.ofArgs τs) ((c.fields hI.inst).substLevels hI'.levelSubst) as'.toSubst H ts as)
    (hb : ∀ X : RunBlockFamily, X.Respects E → ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors,
      ∀ A₁ A₂, E T'.name A₁ A₂ → ∀ H ts as, S X c A₁ H ts as ↔ S X c A₂ H ts as)
    {H : Heap} {t : Term 0 []} {a : Nat}
    (h : (DataType.runBlockRel sig hI.inst decl.dataTypes E S D A).computed sig ι H t a) :
    RunDataSource sig ι P hI τs D A H t a := by
  obtain ⟨v, hv, hx⟩ := h
  refine ⟨v, hv, fun C hC => ?_⟩
  refine Family.lfp_induct (F := DataType.runBlockStep sig hI.inst decl.dataTypes S) C hE.isPer
    (fun X hX _ _ _ hA x =>
    DataType.runBlockStep_congr (fun T hT hD c hc => hb X hX T hT c hc _ _ (hD ▸ hA)) x)
    (fun X hX hXC D b hEb a h => ?_) hA hx
  obtain ⟨ls', hI', as', rfl⟩ := hE.inst hI hEb
  obtain ⟨T', hT', rfl, c, hc, i, ts, as, hv, hi, hcell, hS'⟩ := h
  exact hC X hXC T' hT' c hc ls' hI' as' _ ts as _ _ i hv hi hcell
    (hS X hX T' hT' c hc ls' hI' as' hEb _ _ _ hS')

end

section

variable {decl : TypeDeclaration} {D : Name} {qs : List Quality} {ls : List (Level 0)}
  {ps : List Grade} {as : InstanceArgs 0 [] decl.scope} {τs : List (Nest RunNestLeaf)}
  {t : Term 0 []} {H : Heap} {a : Nat}

/-- The relation of a canonical instance at the nestings `τ̄` of its arguments is that of a type
without position, when no argument has one, or that of an instance with positions. -/
theorem RunNestAs.inst_inv (hd : sig.Distinct) {A : Term 0 []} (hw : Whnf (sig.interpret ι) A)
    (h : RunNestAs sig ι P (Nest.ofArgs τs) A H t a) :
    (τs.all Nest.isPlain = true ∧ ∃ n R, RunFieldRel sig ι P n (fun m _ => levelRel sig ι m) A R ∧
      R H t a) ∨ ∃ n R, RunNestRel sig ι P n (fun m _ => levelRel sig ι m) (.inst τs) A R ∧
        R H t a := by
  unfold Nest.ofArgs at h
  split at h
  · rename_i hall
    obtain ⟨_, h', -⟩ | ⟨n, R, hR, ht⟩ := h
    · exact nomatch h'
    · cases hR with
      | plain hA hR =>
        cases Computesι.det hd hA hw.computes
        exact .inl ⟨hall, n, R, hR, ht⟩
  · obtain ⟨_, h', -⟩ | h := h
    · exact nomatch h'
    · exact .inr h

/-- The source of a term of an instance of a codata type that is a type. -/
theorem RunNestAs.codata_inv (hd : sig.Distinct)
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) (hI : decl.AsMany qs ls ps) (hκ : hI.sort.quality = .type)
    (hs : RunNestAs sig ι P (Nest.ofArgs τs) (.inst D qs ls ps as) H t a) :
    RunCodataSource sig ι P hI τs D (.inst D qs ls ps as) H t a := by
  obtain ⟨hall, n, R, hR, ht⟩ | ⟨n, R, hR, ht⟩ := hs.inst_inv hd (.inst ..)
  · obtain ⟨m, hm', _, hu, rfl⟩ := RunFieldRel.codata_type hd h hI.toAsMany hκ hR
    cases hu with
    | data h' _ hA' => exact (hd.inst_data_codata h' h hA'.symm).elim
    | codata h' _ hA' _ _ E hE hA₀ S hS hr hb hm =>
      obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.codataInst_unique h h' hA'
      refine .of_runBlockRel hE hA₀ (fun X hX T' hT' ls' hI' as' hE' H o a => ?_) hr hm ht
      refine RunDesRel.source hd (hS X hX T' hT' ls' hI' as' hE') fun i => ?_
      rw [Destructors.nestInAt_substLevels]
      exact (Destructors.nestInAt_plain _ _ (Nesting.ofArgs_all_plain hall) _ i).symm
  · cases hR with
    | data h' _ hA' | dataProp h' _ hA' => exact (hd.inst_data_codata h' h hA'.symm).elim
    | codata h' _ hA' _ _ _ E hE hA₀ S hS hr hb hm =>
      obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.codataInst_unique h h' hA'
      exact .of_runBlockRel hE hA₀ (fun X hX T' hT' ls' hI' as' hE' H o a =>
        RunNestDesRel.source hd (hS X hX T' hT' ls' hI' as' hE')) hr hm ht
    | codataProp h' _ hA' _ hκ' =>
      obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.codataInst_unique h h' hA'
      exact nomatch hκ.symm.trans hκ'

/-- The source of a term of an instance of a data type that is a type. -/
theorem RunNestAs.data_inv (hd : sig.Distinct)
    {T : DataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasDataType D decl T) (hI : decl.AsMany qs ls ps) (hκ : hI.sort.quality = .type)
    (hs : RunNestAs sig ι P (Nest.ofArgs τs) (.inst D qs ls ps as) H t a) :
    RunDataSource sig ι P hI τs D (.inst D qs ls ps as) H t a := by
  obtain ⟨hall, n, R, hR, ht⟩ | ⟨n, R, hR, ht⟩ := hs.inst_inv hd (.inst ..)
  · obtain ⟨m, hm', _, hu, rfl⟩ := RunFieldRel.data_type hd h hI.toAsMany hκ hR
    cases hu with
    | codata h' _ hA' => exact (hd.inst_data_codata h h' hA').elim
    | data h' _ hA' _ _ E hE hA₀ S hS hr hb hm hq =>
      obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.dataInst_unique h h' hA'
      refine .of_runBlockRel hE hA₀ (fun X hX T' hT' c hc ls' hI' as' hE' H ts as h => ?_) hb ht
      refine RunTelRel.source hd _ (hS X hX T' hT' c hc ls' hI' as' hE') (fun i => ?_) h
        (hq X hX T' hT' c hc ls' hI' as' hE' _ _ _ h)
      rw [Telescope.nestInAt_substLevels]
      exact (Telescope.nestInAt_plain _ _ (Nesting.ofArgs_all_plain hall) _ i).symm
  · cases hR with
    | codata h' _ hA' | codataProp h' _ hA' => exact (hd.inst_data_codata h h' hA').elim
    | data h' _ hA' _ _ _ E hE hA₀ S hS hr hb hm hq =>
      obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.dataInst_unique h h' hA'
      refine .of_runBlockRel hE hA₀ (fun X hX T' hT' c hc ls' hI' as' hE' H ts as h => ?_) hb ht
      refine RunTelRel.source hd _ (hS X hX T' hT' c hc ls' hI' as' hE') (fun i => ?_) h
        (hq X hX T' hT' c hc ls' hI' as' hE' _ _ _ h)
      rw [Telescope.nestInAt_substLevels]
    | dataProp h' _ hA' _ hκ' =>
      obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.dataInst_unique h h' hA'
      exact nomatch hκ.symm.trans hκ'

end

end Sic.Core
