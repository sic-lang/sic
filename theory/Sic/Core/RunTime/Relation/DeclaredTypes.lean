module

public import Sic.Core.RunTime.Relation
public import Sic.Core.Soundness.DeclaredTypes
import Sic.Core.Erasure.Renaming
import Sic.Core.Meaning.Judgments
import Sic.Core.Meaning.Uniqueness
import Sic.Core.RunTime.Monotonicity
import Sic.Core.RunTime.Relation.Levels
import Sic.Core.Soundness.Substitution
import Sic.Core.Syntax.Signature

/-!
# Run Time of the Declared Types

This module states that the constructors of the data types of a meaningful declaration are valid at
run time: a constructor applied to arguments of its fields, allocated with the addresses of their
values, is related to its address at its instance, when each argument is related to its address at
the type of its field, as `(®_μ)` relates it once unfolded, `(®_c)` relating the fields by the
relation of run time of the telescope of the fields, whose recursive fields are related by `(®_μ)`,
as their types, the instances of the block, say.
Conversely, the relation of run time of an instance of a data type of a type is `(®_μ)` of its
block, and the arguments that the relation of the fields relates to addresses are related to them at
their fields, which the recursors read.

The relation of run time of the fields that the graph gives is that of the fields at the values of
the levels, which the meaning of the declaration makes meaningful, and whose positions hold the
instances of the block with the relations `(®_μ)`, their relations of run time, so that the
arguments are related at these fields, then at the fields at the levels of the instance, which
differ from them only by levels of the same values.

ADE prove the validity of their constructors at run time in the modules of
`Graded/Erasure/LogicalRelation/Fundamental/`, one module for each type.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

section

variable {sig : Signature} {ι : Interpretation} {P : Program}

/-! ## Relations of the Fields

The type of a field that the graph gives has a relation of run time, which relates a term to an
address exactly when the relation of the field does, and so do those of a nesting and of a
telescope. -/

theorem RunFieldRel.of_runsAs (hd : sig.Distinct) {n : Nat} {v A t : Term 0 []} {R : RunRel}
    {H : Heap} {b : Nat} (hR : RunFieldRel sig ι P n (fun m _ => levelRel sig ι m) v R)
    (hA : Computesι sig ι A v) (h : RunsAs sig ι P H t b A) : R H t b := by
  obtain ⟨v', hA', h⟩ := h
  cases Computesι.det hd hA hA'
  have huniv : ∀ m R₀, (levelRel sig ι m).run P v R₀ → R₀.computed sig ι H t b :=
    fun m R₀ hR₀ => by
      rcases h with ⟨_, _, hp⟩ | ⟨Q, hQ, htQ⟩
      · exact (RunUnivRel.not_prop hd (levelRel_run_iff.1 hR₀) (levelRel_prop_iff.1 hp)).elim
      · rw [HasRun.eq hd hQ (.univ m hR₀)] at htQ
        exact htQ
  cases hR with
  | univ h' => exact huniv n _ (levelRel_run_iff.2 h')
  | univBelow m _ h' => exact huniv m _ h'
  | prop _ => trivial
  | propBelow _ _ _ => trivial

theorem RunFieldRel.hasRun {n : Nat} {v : Term 0 []} {R : RunRel}
    (h : RunFieldRel sig ι P n (fun m _ => levelRel sig ι m) v R) : ∃ R', HasRun sig ι P v R' := by
  cases h with
  | univ h => exact ⟨_, .univ n (levelRel_run_iff.2 h)⟩
  | univBelow m _ h => exact ⟨_, .univ m h⟩
  | prop h => exact ⟨_, .prop n _ (levelRel_prop_iff.2 h) fun _ _ _ => trivial⟩
  | propBelow m _ h => exact ⟨_, .prop m _ h fun _ _ _ => trivial⟩

/-- The relation of run time of a proposition holds of every term. -/
theorem RunFieldRel.true_of_isProp (hd : sig.Distinct) {n : Nat} {v : Term 0 []} {R : RunRel}
    (hR : RunFieldRel sig ι P n (fun m _ => levelRel sig ι m) v R) (hv : IsProp sig ι v) :
    ∀ H t a, R H t a := by
  obtain ⟨k, b, hk⟩ := hv
  cases hR with
  | univ h => exact absurd (levelRel_prop_iff.1 hk) fun hk => h.not_prop hd hk
  | univBelow _ _ h =>
    exact absurd (levelRel_prop_iff.1 hk) fun hk => (levelRel_run_iff.1 h).not_prop hd hk
  | prop _ | propBelow _ _ _ => exact fun _ _ _ => trivial

theorem RunFieldRel.runsAs {n : Nat} {v A t : Term 0 []} {R : RunRel} {H : Heap} {b : Nat}
    (hR : RunFieldRel sig ι P n (fun m _ => levelRel sig ι m) v R) (hA : Computesι sig ι A v)
    (h : R H t b) : RunsAs sig ι P H t b A := by
  cases hR with
  | univ h' => exact ⟨v, hA, .inr ⟨_, .univ n (levelRel_run_iff.2 h'), h⟩⟩
  | univBelow m _ h' => exact ⟨v, hA, .inr ⟨_, .univ m h', h⟩⟩
  | prop h' => exact ⟨v, hA, .inl ⟨n, _, levelRel_prop_iff.2 h'⟩⟩
  | propBelow m _ h' => exact ⟨v, hA, .inl ⟨m, _, h'⟩⟩

/-- Relations at the positions that are the relations of run time of their instances agree with
the relation of run time that the graph of the nestings gives a type without position. -/
theorem Nest.All.runsAs_plain (hd : sig.Distinct) {n : Nat} {τ : Nest RunNestLeaf}
    (hτ : Nest.All (fun Y => ∀ A H t a, Y A H t a ↔ RunsAs sig ι P H t a A) τ) :
    Nest.All (fun Y => ∀ A R', RunNestRel sig ι P n (fun m _ => levelRel sig ι m) .plain A R' →
      ∀ H t a, Y A H t a ↔ R' H t a) τ :=
  Nest.Rel₃.imp (fun Y _ _ hY A R' h' H t a => by
    cases h' with
    | plain hc hR => exact (hY A H t a).trans ⟨hR.of_runsAs hd hc, hR.runsAs hc⟩) hτ

theorem RunNestRel.of_runsAs (hd : sig.Distinct) {n : Nat} {τ : Nest RunNestLeaf}
    {A t : Term 0 []} {R : RunRel} {H : Heap} {b : Nat}
    (h : RunNestRel sig ι P n (fun m _ => levelRel sig ι m) τ A R)
    (hτ : Nest.All (fun Y => ∀ A H t a, Y A H t a ↔ RunsAs sig ι P H t a A) τ)
    (hA : (∃ νs, τ = .inst νs) → ∃ κ₁ : Universe 0, κ₁.quality ≤ .type ∧
      κ₁.level.closedValue ≤ n ∧ ValidEqTerm₀ sig ι A A (.sort κ₁))
    (hr : RunsAs sig ι P H t b A) : R H t b := by
  have hsort : (∃ νs, τ = .inst νs) → R H t b := fun hi => by
    obtain ⟨_, _, hn, hv⟩ := hA hi
    obtain ⟨_, _, R', hc, _, hR', _⟩ := hv.runFieldRel P hn
    exact levelRel_runNest_agree_nest hd h (hτ.runsAs_plain hd) (.plain hc hR') H t b
      (hR'.of_runsAs hd hc hr)
  cases h with
  | plain hc hR => exact hR.of_runsAs hd hc hr
  | direct =>
    cases hτ with
    | direct hY => exact (hY _ H t b).2 hr
  | codata | codataProp | data | dataProp => exact hsort ⟨_, rfl⟩

theorem RunTelRel.of_runsAsArgs (hd : sig.Distinct) {n : Nat} {H : Heap} :
    {ps : List Parameter} → {Θ : Telescope 0 [] ps} → {S : RunFieldsRel} →
      {rs : Nat → Nest RunNestLeaf} →
      RunTelRel sig ι P n (fun m _ => levelRel sig ι m) rs Θ S →
      Θ.NestHeads sig ι n .type (fun i => ∃ νs, rs i = .inst νs) →
      (∀ i, Nest.All (fun Y => ∀ A H t a, Y A H t a ↔ RunsAs sig ι P H t a A) (rs i)) →
      (g : Nat → Grade) →
      (∀ l p, ps[l]? = some p → p.usage ∉ Mode.oneOne.erased → g l ∉ Mode.oneOne.erased) →
      (ts : Args 0 [] ps) → EqSubst sig ι (Context.empty.append Θ) ts.toSubst ts.toSubst →
      (bs : List Nat) → RunsAsArgs sig ι P H g ts bs Θ → S H ts.terms bs
  | [], .nil, _, _, h', _, _, _, _, .nil, _, [], _ => by cases h'; trivial
  | [], .nil, _, _, _, _, _, _, _, .nil, _, _ :: _, h => (h : False).elim
  | _ :: _, .cons _ _ _ _, _, _, _, _, _, _, _, .cons _ _, _, [], h => (h : False).elim
  | _ :: _, .cons _ _ _ _, _, _, h', hH, hτ, g, hg, .cons t ts, h, b :: bs, hargs => by
    obtain ⟨ht, hts⟩ := EqSubst.args_cons_iff.1 h
    obtain ⟨hb, hbs⟩ := hargs
    rw [Telescope.NestHeads] at hH
    have hg' : ∀ l (p : Parameter), _ → p.usage ∉ Mode.oneOne.erased →
        g (l + 1) ∉ Mode.oneOne.erased :=
      fun l p hl => hg (l + 1) p hl
    cases h' with
    | cons hA hF hRf G hG _ =>
      have hFtt := hF.of_validEqTerm hA ht
      exact And.intro ⟨hFtt, fun hp => hRf.of_runsAs hd hA (hb (hg 0 _ rfl hp))⟩
        (RunTelRel.of_runsAsArgs hd (hG t hFtt) (hH.2 t ht) (fun i => hτ (i + 1)) _ hg' ts hts
          bs hbs)
    | nested hrs hRn G hG =>
      exact And.intro (fun hp => hRn.of_runsAs hd (hτ 0) hH.1 (hb (hg 0 _ rfl hp)))
        (RunTelRel.of_runsAsArgs hd (hG t) (hH.2 t ht) (fun i => hτ (i + 1)) _ hg' ts hts bs
          hbs)

theorem RunTelRel.of_runsAsArgs_plain (hd : sig.Distinct) {n : Nat} {H : Heap}
    {ps : List Parameter} {Θ : Telescope 0 [] ps} {S : RunFieldsRel}
    (h : RunTelRel sig ι P n (fun m _ => levelRel sig ι m) (fun _ => .plain) Θ S) (g : Nat → Grade)
    (hg : ∀ l p, ps[l]? = some p → p.usage ∉ Mode.oneOne.erased → g l ∉ Mode.oneOne.erased)
    (ts : Args 0 [] ps) (hts : EqSubst sig ι (Context.empty.append Θ) ts.toSubst ts.toSubst)
    (bs : List Nat) (hbs : RunsAsArgs sig ι P H g ts bs Θ) : S H ts.terms bs :=
  RunTelRel.of_runsAsArgs hd h (Telescope.nestHeads_of_not _ fun _ ⟨_, h⟩ => nomatch h)
    (fun _ => .plain) g hg ts hts bs hbs

theorem RunNestRel.runsAs {n : Nat} {τ : Nest RunNestLeaf} {A t : Term 0 []} {R : RunRel}
    {H : Heap} {b : Nat} (h : RunNestRel sig ι P n (fun m _ => levelRel sig ι m) τ A R)
    (hτ : Nest.All (fun Y => ∀ A H t a, Y A H t a ↔ RunsAs sig ι P H t a A) τ)
    (hA : (∃ νs, τ = .inst νs) → ∃ κ₁ : Universe 0, κ₁.quality ≤ .type ∧
      κ₁.level.closedValue ≤ n ∧ ValidEqTerm₀ sig ι A A (.sort κ₁))
    (ht : ValidEqTerm₀ sig ι t t A) (hr : R H t b) : RunsAs sig ι P H t b A := by
  have hd : sig.Distinct := ht.1.1
  have hsort : (∃ νs, τ = .inst νs) → RunsAs sig ι P H t b A := fun hi => by
    obtain ⟨_, hs, hn, hv⟩ := hA hi
    obtain ⟨_, _, E, hc, _, hE, _, _⟩ := hv.fieldRel hs hn
    obtain ⟨_, _, R', hc', _, hR', _⟩ := hv.runFieldRel P hn
    cases Computesι.det hd hc hc'
    exact hR'.runsAs hc (levelRel_runNest_agree_plain hd h (hτ.runsAs_plain hd) (.plain hc hR')
      (.plain hc hE) H t b (hE.of_validEqTerm hc ht) hr)
  cases h with
  | plain hc hR => exact hR.runsAs hc hr
  | direct =>
    cases hτ with
    | direct hY => exact (hY _ H t b).1 hr
  | codata | codataProp | data | dataProp => exact hsort ⟨_, rfl⟩

theorem RunsAsArgs.of_runTelRel {n : Nat} {H : Heap} :
    {ps : List Parameter} → {Θ : Telescope 0 [] ps} → {S : RunFieldsRel} →
      {rs : Nat → Nest RunNestLeaf} →
      RunTelRel sig ι P n (fun m _ => levelRel sig ι m) rs Θ S →
      Θ.NestHeads sig ι n .type (fun i => ∃ νs, rs i = .inst νs) →
      (∀ i, Nest.All (fun Y => ∀ A H t a, Y A H t a ↔ RunsAs sig ι P H t a A) (rs i)) →
      (g : Nat → Grade) →
      (∀ l p, ps[l]? = some p → g l ∉ Mode.oneOne.erased → p.usage ∉ Mode.oneOne.erased) →
      (ts : Args 0 [] ps) → EqSubst sig ι (Context.empty.append Θ) ts.toSubst ts.toSubst →
      (bs : List Nat) → S H ts.terms bs → RunsAsArgs sig ι P H g ts bs Θ
  | [], .nil, _, _, _, _, _, _, _, .nil, _, [], _ => trivial
  | [], .nil, _, _, h', _, _, _, _, .nil, _, _ :: _, h => by cases h'; exact (h : False).elim
  | _ :: _, .cons _ _ _ _, _, _, h', _, _, _, _, .cons _ _, _, [], h => by
    cases h' <;> exact (h : False).elim
  | _ :: _, .cons _ _ _ _, _, _, h', hH, hτ, g, hg, .cons t ts, h, b :: bs, hS => by
    obtain ⟨ht, hts⟩ := EqSubst.args_cons_iff.1 h
    rw [Telescope.NestHeads] at hH
    have hg' : ∀ l (p : Parameter), _ → g (l + 1) ∉ Mode.oneOne.erased →
        p.usage ∉ Mode.oneOne.erased :=
      fun l p hl => hg (l + 1) p hl
    cases h' with
    | cons hA _ hRf G hG _ =>
      obtain ⟨⟨hFtt, hb⟩, hbs⟩ := hS
      exact And.intro (fun hp => hRf.runsAs hA (hb (hg 0 _ rfl hp)))
        (RunsAsArgs.of_runTelRel (hG t hFtt) (hH.2 t ht) (fun i => hτ (i + 1)) _ hg' ts hts bs
          hbs)
    | nested hrs hRn G hG =>
      obtain ⟨hb, hbs⟩ := hS
      exact And.intro (fun hp => hRn.runsAs (hτ 0) hH.1 ht (hb (hg 0 _ rfl hp)))
        (RunsAsArgs.of_runTelRel (hG t) (hH.2 t ht) (fun i => hτ (i + 1)) _ hg' ts hts bs hbs)

theorem RunsAsArgs.of_runTelRel_plain {n : Nat} {H : Heap} {ps : List Parameter}
    {Θ : Telescope 0 [] ps} {S : RunFieldsRel}
    (h : RunTelRel sig ι P n (fun m _ => levelRel sig ι m) (fun _ => .plain) Θ S) (g : Nat → Grade)
    (hg : ∀ l p, ps[l]? = some p → g l ∉ Mode.oneOne.erased → p.usage ∉ Mode.oneOne.erased)
    (ts : Args 0 [] ps) (hts : EqSubst sig ι (Context.empty.append Θ) ts.toSubst ts.toSubst)
    (bs : List Nat) (hS : S H ts.terms bs) : RunsAsArgs sig ι P H g ts bs Θ :=
  RunsAsArgs.of_runTelRel h (Telescope.nestHeads_of_not _ fun _ ⟨_, h⟩ => nomatch h)
    (fun _ => .plain) g hg ts hts bs hS

theorem RunsAsArgs.length {H : Heap} : {ps : List Parameter} → {g : Nat → Grade} →
    {ts : Args 0 [] ps} → {bs : List Nat} → {Θ : Telescope 0 [] ps} →
    RunsAsArgs sig ι P H g ts bs Θ → bs.length = ps.length
  | [], _, .nil, [], .nil, _ => rfl
  | _ :: _, _, .cons _ _, _ :: _, .cons _ _ _ _, h => congrArg (· + 1) (RunsAsArgs.length h.2)
  | [], _, .nil, _ :: _, .nil, h => (h : False).elim
  | _ :: _, _, .cons _ _, [], .cons _ _ _ _, h => (h : False).elim

/-! ## Relations of the Declared Types

The relation of run time of an instance of a data type or of a codata type of a type is the relation
of its block, the least or the greatest family that respects a relation between the instances of the
block and is closed under, or consistent with, the clauses of its constructors or of its destructors
on the support of that relation. -/

theorem HasRun.data (hd : sig.Distinct) {decl : TypeDeclaration} {D : Name}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} (h : sig.HasDataType D decl T)
    {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    {as : InstanceArgs 0 [] decl.scope} {R : RunRel}
    (hR : HasRun sig ι P (.inst D qs ls ps as) R)
    (hs : (decl.sort hqp.inst).quality = .type) :
    ∃ (n : Nat) (E : IndexRel (Term 0 []))
      (S : RunBlockFamily → Constructor decl.sorts decl.grades decl.levels decl.scope →
        Term 0 [] → RunFieldsRel),
      decl.IndexData qs ls ps E ∧ E D (.inst D qs ls ps as) (.inst D qs ls ps as) ∧
      (∀ X : RunBlockFamily, X.Respects E → ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors,
        ∀ (ls' : List (Level 0)) (hI' : decl.AsMany qs ls' ps)
          (as' : InstanceArgs 0 [] decl.scope),
        E T'.name (.inst T'.name qs ls' ps as') (.inst T'.name qs ls' ps as') →
        RunTelRel sig ι P n (fun m _ => levelRel sig ι m)
          (fun i => ((c.fields hqp.inst).nestAt decl.names i).map (X.leaf sig ι))
          (c.fieldsAt hqp.inst hI'.levelSubst as') (S X c (.inst T'.name qs ls' ps as'))) ∧
      (∀ X : RunBlockFamily, X.Respects E → ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors,
        ∀ A A', E T'.name A A' → ∀ H ts as, S X c A H ts as ↔ S X c A' H ts as) ∧
      Family.Mono E (DataType.runBlockStep sig hqp.inst decl.dataTypes S) ∧
      R = DataType.runBlockRel sig hqp.inst decl.dataTypes E S D (.inst D qs ls ps as) := by
  cases hR with
  | prop n b hb _ =>
    cases levelRel_prop_iff.1 hb with
    | data h' _ hv' hs' =>
      obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.dataInst_unique h h' hv'
      exact nomatch hs.symm.trans hs'
    | codata hc _ hv' => exact (hd.inst_data_codata h hc hv').elim
  | univ n hn =>
    cases levelRel_run_iff.1 hn with
    | data h' _ hv' _ _ E hE hv₀ S hS _ hb hm =>
      obtain ⟨rfl, rfl, -, rfl, rfl, rfl, ⟨⟩⟩ := hd.dataInst_unique h h' hv'
      exact ⟨n, E, S, hE, hv₀, hS, hb, hm, rfl⟩
    | codata hc _ hv' => exact (hd.inst_data_codata h hc hv').elim

theorem HasRun.codata (hd : sig.Distinct) {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} (h : sig.HasCodataType D decl T)
    {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hI : decl.AsMany qs ls ps)
    {as : InstanceArgs 0 [] decl.scope} {R : RunRel}
    (hR : HasRun sig ι P (.inst D qs ls ps as) R)
    (hs : (decl.sort hI.inst).quality = .type) :
    ∃ (n : Nat) (E : IndexRel (Term 0 []))
      (S : RunBlockFamily → CodataType decl.sorts decl.grades decl.levels decl.scope →
        Term 0 [] → RunObsRel),
      hI.sort.level.closedValue = n ∧
      decl.IndexData qs ls ps E ∧ E D (.inst D qs ls ps as) (.inst D qs ls ps as) ∧
      (∀ X : RunBlockFamily, X.Respects E → ∀ T' ∈ decl.codataTypes,
        ∀ (ls' : List (Level 0)) (hI' : decl.AsMany qs ls' ps)
          (as' : InstanceArgs 0 [] decl.scope),
        E T'.name (.inst T'.name qs ls' ps as') (.inst T'.name qs ls' ps as') →
        RunDesRel sig ι P n (fun m _ => levelRel sig ι m) T'.name
          (fun i => ((T'.body hI.inst).nestAt decl.names i).map (X.leaf sig ι))
          ((T'.body hI.inst).substLevels hI'.levelSubst) as'.toSubst
          (S X T' (.inst T'.name qs ls' ps as'))) ∧
      (∀ X : RunBlockFamily, X.Respects E → ∀ T' ∈ decl.codataTypes,
        ∀ A A', E T'.name A A' → ∀ H o a, S X T' A H o a ↔ S X T' A' H o a) ∧
      Family.Mono E (CodataType.runBlockStep decl.codataTypes S) ∧
      R = CodataType.runBlockRel decl.codataTypes E S D (.inst D qs ls ps as) := by
  cases hR with
  | prop n b hb _ =>
    cases levelRel_prop_iff.1 hb with
    | data hc _ hv' => exact (hd.inst_data_codata hc h hv'.symm).elim
    | codata h' _ hv' hs' =>
      obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.codataInst_unique h h' hv'
      exact nomatch hs.symm.trans hs'
  | univ n hn =>
    cases levelRel_run_iff.1 hn with
    | data hc _ hv' => exact (hd.inst_data_codata hc h hv'.symm).elim
    | codata h' _ hv' _ hn E hE hv₀ S hS _ hb hm =>
      obtain ⟨rfl, rfl, -, rfl, rfl, rfl, ⟨⟩⟩ := hd.codataInst_unique h h' hv'
      exact ⟨n, E, S, hn, hE, hv₀, hS, hb, hm, rfl⟩

/-! ## Constructors

A constructor applied to arguments of its fields is related to its address exactly when each
argument is related to its address at its field. -/

/-- The relation that reads the names of a block as the relation of run time of the instance and
the other names by relations that are the same at instances equal up to the values of their levels
is itself the same at such instances. -/
theorem RunNestLeaf.levelInvariant_runsAsOr (hd : sig.Distinct) {names : List Name}
    {Q : Name → RunNestLeaf} (hQ : ∀ D, Term.LevelInvariant (Q D)) (D : Name) :
    Term.LevelInvariant fun B H t a =>
      (D ∈ names → RunsAs sig ι P H t a B) ∧ (D ∉ names → Q D B H t a) := fun B B' hB => by
  funext H t a
  dsimp only
  rw [hQ D B B' hB]
  exact propext (and_congr (imp_congr_right fun _ =>
    ⟨(·.levelEquiv hd hB), (·.levelEquiv hd hB.symm)⟩) .rfl)

/-- The relation of run time of the fields of a constructor at an instance of its type, given at
its positions by relations that are, at each instance of the support of the relation between the
instances, the relation of run time of that instance, is that of the arguments of its fields, read
by the relation of run time of the fields at the values of the levels. -/
theorem ValidTypeDeclaration.runFieldsRelAt_runsAs (hd : sig.Distinct) {decl : TypeDeclaration}
    (hdecl : .typeDeclaration decl ∈ sig) (hv : ValidTypeDeclaration sig ι decl)
    {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hI : decl.AsMany qs ls ps)
    (hadm : decl.constraint hI.inst) (hs : (decl.sort hI.inst).quality = .type)
    {Q : Name → RunNestLeaf} (hinv : ∀ D, Term.LevelInvariant (Q D))
    (hresp : ∀ D B₁ B₂, decl.instanceRel sig ι hI.inst (fun i => (hI.levelSubst i).closedValue) D
      B₁ B₂ → Q D B₁ = Q D B₂)
    (hval : ∀ D ∈ decl.names, ∀ B,
      decl.instanceRel sig ι hI.inst (fun i => (hI.levelSubst i).closedValue) D B B →
        ∀ H t a, Q D B H t a ↔ RunsAs sig ι P H t a B)
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} (hT : T ∈ decl.dataTypes)
    {c : Constructor decl.sorts decl.grades decl.levels decl.scope} (hc : c ∈ T.constructors)
    {as : InstanceArgs 0 [] decl.scope}
    (hA : decl.instanceRel sig ι hI.inst (fun i => (hI.levelSubst i).closedValue) T.name
      (.inst T.name qs ls ps as) (.inst T.name qs ls ps as)) :
    ∃ S, RunTelRel sig ι P (((decl.sort hI.inst).atLevels
          fun i => (hI.levelSubst i).closedValue).level.closedValue)
        (fun m _ => levelRel sig ι m)
        (fun i => ((c.fields hI.inst).nestAt decl.names i).map
          fun D B H t a => (D ∈ decl.names → RunsAs sig ι P H t a B) ∧
            (D ∉ decl.names → Q D B H t a))
        (((c.fields hI.inst).atLevels fun i => (hI.levelSubst i).closedValue).subst as.toSubst)
        S ∧
      Telescope.NestHeads sig ι (((decl.sort hI.inst).atLevels
          fun i => (hI.levelSubst i).closedValue).level.closedValue) .type
        (fun i => ∃ νs, ((c.fields hI.inst).nestAt decl.names i).map
          (fun D B H t a => (D ∈ decl.names → RunsAs sig ι P H t a B) ∧
            (D ∉ decl.names → Q D B H t a)) = .inst νs)
        (((c.fields hI.inst).atLevels fun i => (hI.levelSubst i).closedValue).subst as.toSubst) ∧
      (∀ i, Nest.All (fun Y => ∀ A H t a, Y A H t a ↔ RunsAs sig ι P H t a A)
        (((c.fields hI.inst).nestAt decl.names i).map
          fun D B H t a => (D ∈ decl.names → RunsAs sig ι P H t a B) ∧
            (D ∉ decl.names → Q D B H t a))) ∧
      decl.runFieldsRelAt sig ι hI P Q c (.inst T.name qs ls ps as) = S := by
  have hE := decl.instanceRel_indexData (sig := sig) (ι := ι) hI (hv.params hI.inst hadm _)
  obtain ⟨_, _, _, _, h₁, h₂, -, -, has⟩ :=
    decl.instanceRel_inv hI (hv.params hI.inst hadm _) hA
  cases h₁
  cases h₂
  let V : Name → RunNestLeaf := fun D B H t a =>
    (D ∈ decl.names → RunsAs sig ι P H t a B) ∧ (D ∉ decl.names → Q D B H t a)
  have hVQ : ∀ D B₁ B₂, decl.instanceRel sig ι hI.inst (fun i => (hI.levelSubst i).closedValue) D
      B₁ B₂ → ∀ H t a, V D B₁ H t a ↔ Q D B₂ H t a := fun D B₁ B₂ hB H t a => by
    rw [← hresp D B₁ B₂ hB]
    have h₁ := (hE.isPer D).left hB
    exact ⟨fun ⟨h, h'⟩ =>
        if hD : D ∈ decl.names then (hval D hD B₁ h₁ H t a).2 (h hD) else h' hD,
      fun h => ⟨fun hD => (hval D hD B₁ h₁ H t a).1 h, fun _ => h⟩⟩
  obtain ⟨S', h₁, h₂⟩ := (hv.fieldsAtClosedLevels hI hadm has T hT c hc).runTelRel hd P hs
    V Q (RunNestLeaf.levelInvariant_runsAsOr hd hinv) hinv hVQ (fun _ _ _ h => by exact h.1)
  refine ⟨S', h₁, (hs ▸ hv.nestHeads hd hdecl hT hc hI hadm has).imp
      fun _ h => h.elim fun _ h => Nest.map_eq_inst h,
    fun i => Nest.All.map_rel₃
      (r := fun (Y : RunNestLeaf) _ _ => ∀ A H t a, Y A H t a ↔ RunsAs sig ι P H t a A)
      (fun D hD A H t a => ⟨fun h => h.1 hD, fun h => ⟨fun _ => h, fun h' => absurd hD h'⟩⟩)
      (Telescope.nestAt_all decl.names _ i), ?_⟩
  exact TypeDeclaration.runFieldsRelAt_eq hd hI
    (RunTelRel.fieldsAt_of_atLevels_equiv hd hinv (Level.ListEquiv.refl _) h₂)

/-- The relation of run time of the block at an instance of a data type, read at an instance of
the support of the relation between the instances. -/
theorem ValidTypeDeclaration.runBlockRel_runsAs (hd : sig.Distinct) {decl : TypeDeclaration}
    (hdecl : .typeDeclaration decl ∈ sig) (hv : ValidTypeDeclaration sig ι decl)
    {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hI : decl.AsMany qs ls ps)
    (hadm : decl.constraint hI.inst) (hs : (decl.sort hI.inst).quality = .type)
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} (hT : T ∈ decl.dataTypes)
    {B : Term 0 []}
    (hB : decl.instanceRel sig ι hI.inst (fun i => (hI.levelSubst i).closedValue) T.name B B)
    (H : Heap) (t : Term 0 []) (a : Nat) :
    RunRel.computed sig ι (DataType.runBlockRel sig hI.inst decl.dataTypes
        (decl.instanceRel sig ι hI.inst fun i => (hI.levelSubst i).closedValue)
        (fun X => decl.runFieldsRelAt sig ι hI P (X.leaf sig ι)) T.name B) H t a ↔
      RunsAs sig ι P H t a B := by
  have hE := decl.instanceRel_indexData (sig := sig) (ι := ι) hI (hv.params hI.inst hadm _)
  obtain ⟨ls', as', hls', rfl⟩ := hE.support _ _ hB
  have hU := hv.runUnivRel_at hd hdecl hI hadm hs P hT hls'.symm hB
  have hc : Computesι sig ι (.inst T.name qs ls' ps as') (.inst T.name qs ls' ps as') :=
    (Whnf.inst ..).computes
  have hR := RunFieldRel.univ hU
  exact ⟨hR.runsAs hc, hR.of_runsAs hd hc⟩

/-- The terms of the fields without position that the relation of run time relates to addresses are
equal to themselves at their fields. -/
theorem RunTelRel.eqSubst_of_plain (hd : sig.Distinct) {n : Nat} :
    {ps : List Parameter} → {Θ : Telescope 0 [] ps} → {rs : Nat → Nest RunNestLeaf} →
      {S : RunFieldsRel} → RunTelRel sig ι P n (fun m _ => levelRel sig ι m) rs Θ S →
      (∀ i, rs i = .plain) → {H : Heap} → {ts : Terms 0 []} → {bs : List Nat} → S H ts bs →
      ∃ us : Args 0 [] ps, ts = us.terms ∧
        EqSubst sig ι (Context.empty.append Θ) us.toSubst us.toSubst
  | _, _, _, _, .nil, _, _, ts, bs, h => by
    cases ts <;> cases bs <;>
      first | exact ⟨.nil, rfl, (EqSubst.empty_iff _ _).2 trivial⟩ | exact h.elim
  | _, _, _, _, .cons hA hF _ _ hG _, hrs, _, ts, bs, h => by
    cases ts with
    | nil => exact h.elim
    | cons t ts =>
    cases bs with
    | nil => exact h.elim
    | cons b bs =>
    obtain ⟨us, rfl, hus⟩ :=
      RunTelRel.eqSubst_of_plain hd (hG t h.1.1) (fun i => hrs (i + 1)) h.2
    exact ⟨.cons t us, rfl, EqSubst.args_cons_iff.2
      ⟨(NestRel.plain_validEqTerm_iff hd (.plain hA hF) t t).1 h.1.1, hus⟩⟩
  | _, _, _, _, .nested hrs' .., hrs, _, _, _, _ => absurd (hrs 0) hrs'

theorem RunsAs.ctor_inv (hd : sig.Distinct) {decl : TypeDeclaration} {D : Name}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} (h : sig.HasDataType D decl T)
    {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hI : decl.AsMany qs ls ps)
    (hs : (decl.sort hI.inst).quality = .type)
    (hnr : ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors, ∀ i,
      (c.fields hI.inst).nestAt decl.names i = .plain)
    {as : InstanceArgs 0 [] decl.scope} {H : Heap} {t : Term 0 []} {a : Nat}
    (ht : RunsAs sig ι P H t a (.inst D qs ls ps as)) :
    ∃ T' ∈ decl.dataTypes, T'.name = D ∧ ∃ con ∈ T'.constructors,
      ∃ (ts : Args 0 [] (con.params hI.inst)) (i : Nat) (bs : List Nat),
        (∃ (qs' : List Quality) (ls' : List (Level 0)) (ps' : List Grade) (Δ' : Scope)
          (as' : InstanceArgs 0 [] Δ'),
          Computesι sig ι t (.ctor D qs' ls' ps' as' con.name ts.terms)) ∧
        sig.constructorCase D con.name = some i ∧
        H[a]? = some (.ctor i ((con.params hI.inst).map (·.usage.run))
          ((con.params hI.inst).map (·.requirement.run)) bs) ∧
        EqSubst sig ι (Context.empty.append (con.fieldsAt hI.inst hI.levelSubst as))
          ts.toSubst ts.toSubst ∧
        RunsAsArgs sig ι P H (Parameter.grades (con.params hI.inst)) ts bs
          (con.fieldsAt hI.inst hI.levelSubst as) := by
  have hw : Computesι sig ι (.inst D qs ls ps as) (.inst D qs ls ps as) :=
    (Whnf.inst ..).computes
  obtain ⟨v, hcv, hor⟩ := ht
  cases Computesι.det hd hw hcv
  rcases hor with ⟨k, b, hk⟩ | ⟨R, hR, w, htw, hrel⟩
  · cases levelRel_prop_iff.1 hk with
    | data h' _ hv' hs' =>
      obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.dataInst_unique h h' hv'
      exact nomatch hs.symm.trans hs'
    | codata hc' _ hv' => exact (hd.inst_data_codata h hc' hv').elim
  obtain ⟨n, E, S, hE, hv₀, hS, hb, hm, rfl⟩ := HasRun.data hd h hI.toAsMany hR hs
  obtain ⟨T', hT', rfl, c, hc, i, fs, bs, ⟨_, _, _, _, _, rfl⟩, hi, ha, hSc⟩ :=
    DataType.runBlockRel_inv hE.isPer hm hb hv₀ hrel
  have hS' := hS (Family.lfp E (DataType.runBlockStep sig hI.inst decl.dataTypes S))
    Family.lfp_respects T' hT' c hc ls hI as hv₀
  obtain ⟨ts, rfl, hts⟩ := RunTelRel.eqSubst_of_plain hd hS'
    (fun j => by rw [hnr T' hT' c hc j]; rfl) hSc
  exact ⟨T', hT', rfl, c, hc, ts, i, bs, ⟨_, _, _, _, _, htw⟩, hi, ha, hts,
    RunsAsArgs.of_runTelRel hS'
      (Telescope.nestHeads_of_not _ fun j ⟨_, h⟩ => by
        rw [hnr T' hT' c hc j] at h
        exact nomatch h)
      (fun j => by rw [hnr T' hT' c hc j]; exact .plain) _
      (fun _ _ hI' hgl => (Parameter.grades_of_getElem? hI') ▸ hgl) ts hts bs hSc⟩

/-- The rule `(c)` at run time, for closed terms. -/
theorem RunsAs.ctor (hd : sig.Distinct) {decl : TypeDeclaration} {D : Name}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope}
    {con : Constructor decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasDataType D decl T) (hv : ValidTypeDeclaration sig ι decl)
    (hc : con ∈ T.constructors) {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hI : decl.AsMany qs ls ps)
    (hadm : decl.constraint hI.inst) {as : InstanceArgs 0 [] decl.scope}
    (has : EqSubst sig ι hI.params
      as.toSubst as.toSubst)
    {ts : Args 0 [] (con.params hI.inst)}
    (hts : EqSubst sig ι (Context.empty.append (con.fieldsAt hI.inst hI.levelSubst as))
      ts.toSubst ts.toSubst)
    {i : Nat} (hi : sig.constructorCase D con.name = some i) {H : Heap} {a : Nat} {bs : List Nat}
    (ha : H[a]? = some (.ctor i ((con.params hI.inst).map (·.usage.run))
      ((con.params hI.inst).map (·.requirement.run)) bs))
    (hbs : RunsAsArgs sig ι P H (Parameter.grades (con.params hI.inst)) ts bs
      (con.fieldsAt hI.inst hI.levelSubst as)) :
    RunsAs sig ι P H (.ctor D qs ls ps as con.name ts.terms) a (.inst D qs ls ps as) := by
  obtain ⟨hdecl, hT, rfl⟩ := h
  have hw : ∀ D', Computesι sig ι (.inst D' qs ls ps as) (.inst D' qs ls ps as) :=
    fun _ => (Whnf.inst ..).computes
  cases hs : (decl.sort hI.inst).quality
  · have hE := decl.instanceRel_indexData (sig := sig) (ι := ι) hI
      (hv.params hI.inst hadm _)
    have hA := decl.instanceRel_inst (sig := sig) (ι := ι) hI T.name has
    have hA₀ := (hE.isPer T.name).left hA
    have hU := hv.runUnivRel_at hd hdecl hI hadm hs P hT (Level.ListEquiv.refl _) hA₀
    have hlfp := Family.lfp_respects
      (E := decl.instanceRel sig ι hI.inst fun i => (hI.levelSubst i).closedValue)
      (F := DataType.runBlockStep sig hI.inst decl.dataTypes
        fun X => decl.runFieldsRelAt sig ι hI P (X.leaf sig ι))
    refine ⟨_, hw _, .inr ⟨_, .univ _ (levelRel_run_iff.2 hU), _, (Whnf.ctor ..).computes,
      DataType.runBlockRel_fold (hv.runBlockMono hd hI hadm hs P) hT hA₀
        ⟨con, hc, i, ts.terms, bs, ⟨qs, ls, ps, _, as, rfl⟩, hi, ha, ?_⟩⟩⟩
    obtain ⟨S', h₁, hH, hτ, heq⟩ := hv.runFieldsRelAt_runsAs hd hdecl hI hadm hs
      (Q := RunBlockFamily.leaf sig ι (Family.lfp
        (decl.instanceRel sig ι hI.inst fun i => (hI.levelSubst i).closedValue)
        (DataType.runBlockStep sig hI.inst decl.dataTypes
          fun X => decl.runFieldsRelAt sig ι hI P (X.leaf sig ι))))
      (fun D _ _ h => RunBlockFamily.leaf_levelEquiv _ D h)
      (fun D B₁ B₂ hB => funext fun H => funext fun t => funext fun a => propext <| by
        rw [RunBlockFamily.leaf_iff hE.keepsSupport hlfp ((hE.isPer D).left hB),
          RunBlockFamily.leaf_iff hE.keepsSupport hlfp ((hE.isPer D).right hB),
          hlfp.eq hB])
      (fun D hD B hB H t a => by
        obtain ⟨T', hT', rfl⟩ := TypeDeclaration.mem_names_of_dataTypes hT hD
        rw [RunBlockFamily.leaf_iff hE.keepsSupport hlfp hB]
        exact hv.runBlockRel_runsAs hd hdecl hI hadm hs hT' hB H t a) hT hc hA₀
    rw [heq]
    exact RunTelRel.of_runsAsArgs hd h₁ hH hτ _
      (fun _ _ hl hp => (Parameter.grades_of_getElem? hl).symm ▸ hp) ts
      ((con.eqSubst_fields_atLevels hI as).2 hts) bs
      (RunsAsArgs.levelEquiv hd (con.fields_atLevels_subst hI as).symm hbs)
  · have hP := hv.propRel hd hdecl hI hadm has hs T hT
    exact ⟨_, hw _, .inl ⟨_, _, levelRel_prop_iff.2 hP.1⟩⟩

/-- The arguments that the relation of run time of the fields of a constructor at an instance of
its type relates to addresses, with the relation of run time of the block at its positions, are
related to them at their fields. -/
theorem RunsAsArgs.of_runFieldsRelAt (hd : sig.Distinct) {decl : TypeDeclaration}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope}
    {con : Constructor decl.sorts decl.grades decl.levels decl.scope}
    (hdecl : .typeDeclaration decl ∈ sig) (hv : ValidTypeDeclaration sig ι decl)
    (hT : T ∈ decl.dataTypes) (hc : con ∈ T.constructors)
    {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hI : decl.AsMany qs ls ps)
    (hadm : decl.constraint hI.inst) {as : InstanceArgs 0 [] decl.scope}
    (has : EqSubst sig ι hI.params
      as.toSubst as.toSubst)
    (hs : (decl.sort hI.inst).quality = .type)
    {ts : Args 0 [] (con.params hI.inst)}
    (hts : EqSubst sig ι (Context.empty.append (con.fieldsAt hI.inst hI.levelSubst as))
      ts.toSubst ts.toSubst)
    (g : Nat → Grade) (hg : ∀ l p, (con.params hI.inst)[l]? = some p →
      g l ∉ Mode.oneOne.erased → p.usage ∉ Mode.oneOne.erased)
    {H : Heap} {bs : List Nat}
    (h : decl.runFieldsRelAt sig ι hI P
      (RunBlockFamily.leaf sig ι (Family.lfp
        (decl.instanceRel sig ι hI.inst fun i => (hI.levelSubst i).closedValue)
        (DataType.runBlockStep sig hI.inst decl.dataTypes
          fun X => decl.runFieldsRelAt sig ι hI P (X.leaf sig ι))))
      con (.inst T.name qs ls ps as) H ts.terms bs) :
    RunsAsArgs sig ι P H g ts bs (con.fieldsAt hI.inst hI.levelSubst as) := by
  have hE := decl.instanceRel_indexData (sig := sig) (ι := ι) hI (hv.params hI.inst hadm _)
  have hA₀ := (hE.isPer T.name).left
    (decl.instanceRel_inst (sig := sig) (ι := ι) hI T.name has)
  have hlfp := Family.lfp_respects
    (E := decl.instanceRel sig ι hI.inst fun i => (hI.levelSubst i).closedValue)
    (F := DataType.runBlockStep sig hI.inst decl.dataTypes
      fun X => decl.runFieldsRelAt sig ι hI P (X.leaf sig ι))
  obtain ⟨S', h₁, hH, hτ, heq⟩ := hv.runFieldsRelAt_runsAs hd hdecl hI hadm hs
    (Q := RunBlockFamily.leaf sig ι (Family.lfp
      (decl.instanceRel sig ι hI.inst fun i => (hI.levelSubst i).closedValue)
      (DataType.runBlockStep sig hI.inst decl.dataTypes
        fun X => decl.runFieldsRelAt sig ι hI P (X.leaf sig ι))))
    (fun D _ _ h => RunBlockFamily.leaf_levelEquiv _ D h)
    (fun D B₁ B₂ hB => funext fun H => funext fun t => funext fun a => propext <| by
      rw [RunBlockFamily.leaf_iff hE.keepsSupport hlfp ((hE.isPer D).left hB),
        RunBlockFamily.leaf_iff hE.keepsSupport hlfp ((hE.isPer D).right hB),
        hlfp.eq hB])
    (fun D hD B hB H t a => by
      obtain ⟨T', hT', rfl⟩ := TypeDeclaration.mem_names_of_dataTypes hT hD
      rw [RunBlockFamily.leaf_iff hE.keepsSupport hlfp hB]
      exact hv.runBlockRel_runsAs hd hdecl hI hadm hs hT' hB H t a) hT hc hA₀
  rw [heq] at h
  exact RunsAsArgs.levelEquiv hd (con.fields_atLevels_subst hI as)
    (RunsAsArgs.of_runTelRel h₁ hH hτ g hg ts
      ((con.eqSubst_fields_atLevels hI as).2 hts) bs h)

/-- The rule `(c)` at run time. -/
theorem RunValidRen.ctor (hd : sig.Distinct) {Γ : Scope} {hΓ : Γ.FirstOrder} {ctx : Context 0 Γ}
    {γ : GradeVector Γ.length} {decl : TypeDeclaration} {D : Name}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope}
    {con : Constructor decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasDataType D decl T) (hv : ValidTypeDeclaration sig ι decl)
    (hc : con ∈ T.constructors) {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hI : decl.AsMany qs ls ps)
    (hadm : decl.constraint hI.inst) {as : InstanceArgs 0 Γ decl.scope}
    (has : ValidInstanceArgsΓ sig ι ctx as
      hI.params)
    {ts : Args 0 Γ (con.params hI.inst)}
    (hts : ValidArgsΓ sig ι ctx ts (con.fieldsAt hI.inst hI.levelSubst as))
    (hrun : RunValidArgsRen sig ι P hΓ ctx γ ts
      (con.fieldsAt hI.inst hI.levelSubst as)) :
    RunValidRen sig ι P hΓ ctx γ (.ctor D qs ls ps as con.name ts.terms) (.inst D qs ls ps as) := by
  intro w σ H E V hσ hEV hE _ g E' hg
  have hfg := hd.fieldParams h hc hI.toAsMany
  obtain ⟨hdecl, hT, rfl⟩ := h
  obtain ⟨i, hi⟩ := Signature.constructorCase_of_mem hdecl hT hc
  have he : (Term.ctor T.name qs ls ps as con.name ts.terms).erase sig Mode.oneOne.erased hΓ =
      .ctor i (ts.terms.erase sig Mode.oneOne.erased hΓ (con.params hI.inst)) := by
    rw [Term.erase, hi, hfg]
    rfl
  obtain ⟨bs, H', R, hevs, hH', hruns⟩ := hrun w σ H E V hσ hEV hE g E' hg
  have hev := Eval.ctor (i := i) hevs
  rw [Targets.multiplicities_rename, Targets.requirements_rename,
    Args.multiplicities_erase sig Mode.oneOne.erased hΓ ts,
    Args.requirements_erase sig Mode.oneOne.erased hΓ ts] at hev
  have hH'' : H'.Extends
      (H' ++ [.ctor i ((con.params hI.inst).map (·.usage.run))
        ((con.params hI.inst).map (·.requirement.run)) bs]) :=
    List.prefix_append _ _
  refine ⟨H'.length, _, R, by rw [he]; exact hev, hH'.trans hH'', ?_⟩
  have hts' := hts.2 σ σ hσ
  rw [Constructor.fieldsAt_subst] at hts' hruns
  have hc' := RunsAs.ctor hd ⟨hdecl, hT, rfl⟩ hv hc hI hadm (has.2 σ σ hσ) hts' hi
    List.getElem?_concat_length (hruns.mono hd hH'')
  rw [Args.terms_subst] at hc'
  exact hc'

end

end Sic.Core
