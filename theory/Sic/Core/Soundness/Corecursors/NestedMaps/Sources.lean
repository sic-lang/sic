module

public import Sic.Core.Meaning.Equality.Properties
import Sic.Core.Meaning.Equality.Nesting
import Sic.Core.Meaning.Uniqueness.Per
import Sic.Core.Soundness.Corecursors
import Sic.Core.Soundness.DeclaredTypes
import Sic.Core.Substitution.Nesting
import Sic.Core.Substitution.Nesting.Binding
import Sic.Core.Syntax.Signature

/-!
# Sources of the Resumptions

This module reads the relation that a nesting gives a type of annex 21 of RFC 36 at the terms that a
map resumes: two related observations of a codata type are related destructor by destructor, and two
related terms of the fields of a constructor field by field.
At an instance of a declared type, the relation is thus read without the relation of its levels:
the terms of a codata type are related by a family consistent with its destructors, and those of a
data type by each family closed under its constructors.
A type without position and an instance with positions are read alike, so that a resumption, which
may replace the positions of a type without position, reads one source.

ADE have no declared types, and no nesting.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading
open Sic.Math (IsPer)

variable {sig : Signature} {ι : Interpretation}

/-! ## Sources of the Destructors and of the Fields -/

/-- Two terms compute to the same canonical terms. -/
abbrev Term.Alike (sig : Signature) (ι : Interpretation) (t u : Term 0 []) : Prop :=
  ∀ z, Computesι sig ι t z ↔ Computesι sig ι u z

/-- The terms `t` and `u` are related by the relation that the nesting `τ` gives the type `A`: that
of its position when it is one, or that of `A` as a type of some sort at this nesting. -/
def NestEq (sig : Signature) (ι : Interpretation) (τ : Nest NestLeaf) (A t u : Term 0 []) : Prop :=
  (∃ Y, τ = .direct Y ∧ Y A t u) ∨
    ∃ n s F, NestRel sig ι n (fun m _ => levelRel sig ι m) s τ A F ∧ F t u

/-- The relation that a nesting without position gives a type is the equality of its terms. -/
theorem NestEq.plain_iff (hd : sig.Distinct) {A t u : Term 0 []} :
    NestEq sig ι .plain A t u ↔ ValidEqTerm₀ sig ι t u A := by
  constructor
  · rintro (⟨_, h, _⟩ | ⟨n, s, F, hF, h⟩)
    · exact nomatch h
    · exact (NestRel.plain_validEqTerm_iff hd hF t u).1 h
  · intro h
    obtain ⟨-, v, -, R, hv, -, hR, -⟩ := h.1
    obtain ⟨n, s, F, hF⟩ : ∃ n s F, FieldRel sig ι n (fun m _ => levelRel sig ι m) s v F := by
      cases hR with
      | univ n h => exact ⟨_, _, _, .univBelow rfl n (Nat.lt_succ_self n) h⟩
      | prop n b h => exact ⟨_, .type, _, .propBelow n (Nat.lt_succ_self n) h⟩
    exact .inr ⟨n, s, F, .plain hv hF, hF.of_validEqTerm hv h⟩

theorem NestEq.direct_inv {Y : NestLeaf} {A t u : Term 0 []}
    (h : NestEq sig ι (.direct Y) A t u) : Y A t u := by
  rcases h with ⟨Y', h, h'⟩ | ⟨n, s, F, hF, h⟩
  · cases h
    exact h'
  · exact (hF.direct_inv rfl t u).1 h

/-- The observations `o₁` and `o₂` are related by each destructor, at equal arguments, by the
relation that its nesting gives its result type, read at the observations `o₁` by the destructors
before it.
At a result without position, the observations `o₁` at equal arguments are equal, and the type
computes to a proposition when the sort of the destructor is one of propositions. -/
def DesSource (sig : Signature) (ι : Interpretation) (m : Name → Option NestLeaf) {Γ : Scope}
    (ν : Nesting NestLeaf Γ) {ns : List Name} (ds : Destructors 0 Γ ns) (θ : Subst 0 [] Γ)
    (o₁ o₂ : Observations) : Prop :=
  ∀ (d : Name) (p q ς : Grade) (ps : List Parameter) (Ξ : Scope) (Θ : Telescope 0 Ξ ps)
    (B : Term 0 (Ξ.extend ps.length)) (ψ : ResultOwnership Grade ps.length)
    (hpos : ds.Pos d p q ς Ξ Θ B ψ) (ts us : Args 0 [] ps),
    EqSubst sig ι (Context.empty.append (Θ.subst (hpos.obsSubst o₁ θ))) ts.toSubst us.toSubst →
    NestEq sig ι (B.nest m (Nesting.liftN ps.length (hpos.nesting @ν)))
        (B.subst (Subst.append (hpos.obsSubst o₁ θ) ts.toSubst)) ((o₁ d ps).subst ts.toSubst)
        ((o₂ d ps).subst us.toSubst) ∧
      (B.nest m (Nesting.liftN ps.length (hpos.nesting @ν)) = .plain →
        ValidEqTerm₀ sig ι ((o₁ d ps).subst ts.toSubst) ((o₁ d ps).subst us.toSubst)
            (B.subst (Subst.append (hpos.obsSubst o₁ θ) ts.toSubst)) ∧
          (hpos.sort.quality = .prop →
            ComputesToProp sig ι (B.subst (Subst.append (hpos.obsSubst o₁ θ) ts.toSubst))))

theorem NestRel.computesToProp {n : Nat} {s : Quality} {A : Term 0 []} {F : TermRel}
    (hs : s = .prop) (h : NestRel sig ι n (fun m _ => levelRel sig ι m) s .plain A F) :
    ComputesToProp sig ι A := by
  cases h with
  | plain hA hF => exact ⟨_, hA, hF.isProp hs⟩

/-- The equality of the destructors at the nestings of their scope relates them one by one. -/
theorem NestDesRel.source (hd : sig.Distinct) {n : Nat} {s : Quality} {m : Name → Option NestLeaf} :
    {Γ : Scope} → {ν : Nesting NestLeaf Γ} → {ns : List Name} → {ds : Destructors 0 Γ ns} →
      {θ : Subst 0 [] Γ} → {S : ObsRel} →
      NestDesRel sig ι n (fun m _ => levelRel sig ι m) s m @ν ds @θ S → ∀ {o₁ o₂ : Observations},
      S o₁ o₂ → DesSource sig ι m @ν ds @θ o₁ o₂
  | _, _, _, _, _, _, .nil, _, _, _ => fun _ _ _ _ _ _ _ _ _ hpos => nomatch hpos
  | _, _, _, _, _, _, .cons (ps := ps₀) (SΘ := SΘ) hν hΘ F hF _ hBresp G hG _ _, o₁, o₂,
      ⟨hA, hS⟩ => by
    have ih := levelRel_isPer_lt (ι := ι) hd n
    have hSp := TelRel.isPer hd ih (fun _ => .plain) hΘ
    have hEp := AbstractionRel.isPer hSp
      (fun ts hts => NestRel.isPer hd ih .plain (hF ts hts)) hBresp
    intro d p q ς ps Ξ Θ B ψ hpos ts us hts
    cases hpos with
    | here =>
      have hts' := (TelRel.eqSubst_iff_plain hd hΘ ts us).2 hts
      have hF' := hF ts (hSp.left hts')
      refine ⟨.inr ⟨n, _, _, hν ▸ hF', hA ts us hts'⟩, fun _ =>
        ⟨?_, fun hq => hF'.computesToProp hq⟩⟩
      exact (NestRel.plain_validEqTerm_iff hd hF' _ _).1 (hEp.left hA ts us hts')
    | there hpos =>
      exact NestDesRel.source hd (hG _ (hEp.left hA)) hS d p q ς ps Ξ Θ B ψ hpos ts us hts
  | _, _, _, _, _, _, .nested hν hΘ F hF _ hBresp G hG _, o₁, o₂, ⟨hA, hS⟩ => by
    have ih := levelRel_isPer_lt (ι := ι) hd n
    have hSp := TelRel.isPer hd ih (fun _ => .plain) hΘ
    intro d p q ς ps Ξ Θ B ψ hpos ts us hts
    cases hpos with
    | here =>
      have hts' := (TelRel.eqSubst_iff_plain hd hΘ ts us).2 hts
      exact ⟨.inr ⟨n, _, _, hF ts (hSp.left hts'), hA ts us hts'⟩, fun h => absurd h hν⟩
    | there hpos =>
      exact NestDesRel.source hd (hG _) hS d p q ς ps Ξ Θ B ψ hpos ts us hts

/-- The equality of the destructors of an instance without nesting relates them one by one. -/
theorem DesRel.source (hd : sig.Distinct) {n : Nat} {s : Quality} {m : Name → Option NestLeaf} :
    {Γ : Scope} → {ν : Nesting NestLeaf Γ} → {ns : List Name} → {ds : Destructors 0 Γ ns} →
      {θ : Subst 0 [] Γ} → {rs : Nat → Nest NestLeaf} → {S : ObsRel} →
      DesRel sig ι n (fun m _ => levelRel sig ι m) s rs ds @θ S →
      (∀ i, rs i = ds.nestInAt m @ν i) → ∀ {o₁ o₂ : Observations},
      S o₁ o₂ → DesSource sig ι m @ν ds @θ o₁ o₂
  | _, _, _, _, _, _, _, .nil, _, _, _, _ => fun _ _ _ _ _ _ _ _ _ hpos => nomatch hpos
  | _, ν, _, _, _, rs, _, .cons (ps := ps₀) (B := B₀) (SΘ := SΘ) hΘ F hB hF _ hBresp G hG _ hrs _,
      h, o₁, o₂, ⟨hA, hS⟩ => by
    have ih := levelRel_isPer_lt (ι := ι) hd n
    have hν : B₀.nest m (Nesting.liftN ps₀.length @ν) = .plain := (h 0).symm.trans hrs
    have hSp := TelRel.isPer hd ih (fun _ => .plain) hΘ
    have hF₀ : ∀ ts : Args 0 [] ps₀, SΘ ts.terms ts.terms →
        NestRel sig ι n (fun m _ => levelRel sig ι m) _ .plain _ (F ts.terms) := fun ts hts =>
      have ⟨_, hv⟩ := hB ts hts
      .plain hv (hF ts hts _ hv)
    have hEp := AbstractionRel.isPer hSp
      (fun ts hts => NestRel.isPer hd ih .plain (hF₀ ts hts)) hBresp
    intro d p q ς ps Ξ Θ B ψ hpos ts us hts
    cases hpos with
    | here =>
      have hts' := (TelRel.eqSubst_iff_plain hd hΘ ts us).2 hts
      have hF' := hF₀ ts (hSp.left hts')
      refine ⟨.inr ⟨n, _, _, hν ▸ hF', hA ts us hts'⟩, fun _ =>
        ⟨?_, fun hq => hF'.computesToProp hq⟩⟩
      exact (NestRel.plain_validEqTerm_iff hd hF' _ _).1 (hEp.left hA ts us hts')
    | there hpos =>
      exact DesRel.source hd (hG _ (hEp.left hA)) (fun i => h (i + 1)) hS d p q ς ps Ξ Θ B ψ hpos ts
        us hts
  | _, ν, _, _, _, rs, _, .recursive (ps := ps₀) (B := B₀) hrs hΘ F hF _ G hG, h, o₁, o₂,
      ⟨hA, hS⟩ => by
    have ih := levelRel_isPer_lt (ι := ι) hd n
    have hν : B₀.nest m (Nesting.liftN ps₀.length @ν) = _ := (h 0).symm.trans hrs
    have hSp := TelRel.isPer hd ih (fun _ => .plain) hΘ
    intro d p q ς ps Ξ Θ B ψ hpos ts us hts
    cases hpos with
    | here =>
      have hts' := (TelRel.eqSubst_iff_plain hd hΘ ts us).2 hts
      exact ⟨.inl ⟨_, hν, (hF ts (hSp.left hts') _ _).1 (hA ts us hts')⟩,
        fun h => nomatch hν.symm.trans h⟩
    | there hpos =>
      exact DesRel.source hd (hG _) (fun i => h (i + 1)) hS d p q ς ps Ξ Θ B ψ hpos ts us hts
  | _, ν, _, _, _, rs, _, .nested (ps := ps₀) (B := B₀) hrs hΘ F hF _ G hG, h, o₁, o₂,
      ⟨hA, hS⟩ => by
    have ih := levelRel_isPer_lt (ι := ι) hd n
    have h₀ : rs 0 = B₀.nest m (Nesting.liftN ps₀.length @ν) := h 0
    have hν := h₀.symm.trans hrs
    have hSp := TelRel.isPer hd ih (fun _ => .plain) hΘ
    intro d p q ς ps Ξ Θ B ψ hpos ts us hts
    cases hpos with
    | here =>
      have hts' := (TelRel.eqSubst_iff_plain hd hΘ ts us).2 hts
      exact ⟨.inr ⟨n, _, _, h₀ ▸ hF ts (hSp.left hts'), hA ts us hts'⟩,
        fun h => nomatch hν.symm.trans h⟩
    | there hpos =>
      exact DesRel.source hd (hG _) (fun i => h (i + 1)) hS d p q ς ps Ξ Θ B ψ hpos ts us hts

/-- The terms `t̄` and `ū` of the fields are related one by one, by the relation that its nesting
gives the type of each field, read at the terms `t̄` of the fields before it; a term of `t̄` whose
type has no position is equal to itself. -/
def TelSource (sig : Signature) (ι : Interpretation) (m : Name → Option NestLeaf) :
    {Γ : Scope} → Nesting NestLeaf Γ → {ps : List Parameter} → Telescope 0 Γ ps → Subst 0 [] Γ →
      Terms 0 [] → Terms 0 [] → Prop
  | _, _, [], .nil, _, .nil, .nil => True
  | _, ν, _ :: _, .cons _ _ A Θ, θ, .cons t ts, .cons u us =>
    NestEq sig ι (A.nest m @ν) (A.subst θ) t u ∧
      (A.nest m @ν = .plain → ValidEqTerm₀ sig ι t t (A.subst θ)) ∧
      TelSource sig ι m (Nesting.lift @ν) Θ (Subst.snoc (e := .var) θ t) ts us
  | _, _, _, _, _, _, _ => False

theorem Telescope.subst_lift_snoc {Γ : Scope} {ps : List Parameter}
    (Θ : Telescope 0 (.var :: Γ) ps) (θ : Subst 0 [] Γ) (a : Term 0 []) :
    (Θ.subst (Subst.lift θ)).subst₀ (Subst₀.single a) = Θ.subst (Subst.snoc (e := .var) θ a) := by
  rw [Telescope.subst_lift_single]
  exact Telescope.subst_congr (fun x => by cases x <;> rfl) Θ

/-- The equality of the fields at the nestings of their scope relates them one by one. -/
theorem TelRel.source (hd : sig.Distinct) {n : Nat} {s : Quality} {m : Name → Option NestLeaf} :
    {ps : List Parameter} → {Γ : Scope} → {ν : Nesting NestLeaf Γ} → (Θ : Telescope 0 Γ ps) →
      {θ : Subst 0 [] Γ} → {rs : Nat → Nest NestLeaf} → {S : FieldsRel} →
      TelRel sig ι n (fun m _ => levelRel sig ι m) s rs (Θ.subst θ) S →
      (∀ i, rs i = Θ.nestInAt m @ν i) → ∀ {ts us : Terms 0 []},
      S ts us → TelSource sig ι m @ν Θ @θ ts us
  | [], _, _, .nil, _, _, _, h, _, ts, us, hS => by
    cases h
    cases ts <;> cases us <;> first | trivial | exact hS.elim
  | _ :: _, _, ν, .cons _ _ A Θ, θ, rs, _, h, hr, ts, us, hS => by
    have ih := levelRel_isPer_lt (ι := ι) hd n
    have h₀ : rs 0 = A.nest m @ν := hr 0
    rw [Telescope.subst] at h
    cases h with
    | cons hA hF G hG hresp hrs =>
      cases ts with
      | nil => exact hS.elim
      | cons t ts =>
      cases us with
      | nil => exact hS.elim
      | cons u us =>
      have hF' := NestRel.plain hA hF
      have htt := (NestRel.isPer hd ih .plain hF').left hS.1
      refine ⟨.inr ⟨n, _, _, (h₀.symm.trans hrs) ▸ hF', hS.1⟩,
        fun _ => (NestRel.plain_validEqTerm_iff hd hF' _ _).1 htt, ?_⟩
      have h' := hG t htt
      rw [Telescope.subst_lift_snoc] at h'
      exact TelRel.source hd Θ h' (fun i => hr (i + 1)) hS.2
    | nested hrs hF G hG =>
      cases ts with
      | nil => exact hS.elim
      | cons t ts =>
      cases us with
      | nil => exact hS.elim
      | cons u us =>
      refine ⟨.inr ⟨n, _, _, h₀ ▸ hF, hS.1⟩, fun h => absurd (h₀.trans h) hrs, ?_⟩
      have h' := hG t
      rw [Telescope.subst_lift_snoc] at h'
      exact TelRel.source hd Θ h' (fun i => hr (i + 1)) hS.2

/-! ## Sources at an Instance of a Declared Type -/

section

variable {decl : TypeDeclaration} {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}

/-- The terms `t` and `u` of the instance `A` of the codata type `D` compute to terms that a family
`X₀` relates at `A`, whose elements are corecursors at an instance of the block, related by each
destructor at the nestings `τ̄` of the arguments, with `X₀` at the positions of the block. -/
def CodataSource (sig : Signature) (ι : Interpretation) (hI : decl.AsMany qs ls ps)
    (τs : List (Nest NestLeaf)) (D : Name) (A t u : Term 0 []) : Prop :=
  ∃ X₀ : BlockFamily, TermRel.computed sig ι (fun v w => X₀ D A (v, w)) t u ∧
    ∀ D b v w, X₀ D b (v, w) → ∃ T' ∈ decl.codataTypes, ∃ (ls' : List (Level 0))
      (hI' : decl.AsMany qs ls' ps) (as' : InstanceArgs 0 [] decl.scope),
      T'.name = D ∧ b = .inst T'.name qs ls' ps as' ∧
        ∃ o₁ o₂, v.CorecObservations T'.name o₁ ∧ w.CorecObservations T'.name o₂ ∧
        DesSource sig ι (Nest.marks decl.names (BlockFamily.leaf sig ι X₀)) (Nesting.ofArgs τs)
          ((T'.body hI.inst).substLevels hI'.levelSubst) as'.toSubst o₁ o₂

/-- The instance `A` of the proposition `D` declared as a codata type is one of truths `X₀`, each of
which has observations related to themselves by each destructor at the nestings `τ̄` of the
arguments, with `X₀` at the positions of the block. -/
def CodataTruthSource (sig : Signature) (ι : Interpretation) (hI : decl.AsMany qs ls ps)
    (τs : List (Nest NestLeaf)) (D : Name) (A : Term 0 []) : Prop :=
  ∃ X₀ : BlockTruths, X₀ D A () ∧
    ∀ D b, X₀ D b () → ∃ T' ∈ decl.codataTypes, ∃ (ls' : List (Level 0))
      (hI' : decl.AsMany qs ls' ps) (as' : InstanceArgs 0 [] decl.scope),
      T'.name = D ∧ b = .inst T'.name qs ls' ps as' ∧
        ∃ o, DesSource sig ι (Nest.marks decl.names X₀.leaf) (Nesting.ofArgs τs)
          ((T'.body hI.inst).substLevels hI'.levelSubst) as'.toSubst o o

/-- The terms `t` and `u` of the instance `A` of the data type `D` compute to terms that are in each
family `C` closed under the constructors: `C` relates two terms of a constructor whose fields are
related at the nestings `τ̄` of the arguments, with a family that `C` contains at the positions of
the block. -/
def DataSource (sig : Signature) (ι : Interpretation) (hI : decl.AsMany qs ls ps)
    (τs : List (Nest NestLeaf)) (D : Name) (A t u : Term 0 []) : Prop :=
  ∃ v w, Computesι sig ι t v ∧ Computesι sig ι u w ∧ ∀ C : BlockFamily,
    (∀ X : BlockFamily, (∀ D b a, X D b a → C D b a) → ∀ T' ∈ decl.dataTypes,
      ∀ c ∈ T'.constructors, ∀ (ls' : List (Level 0)) (hI' : decl.AsMany qs ls' ps)
      (as' : InstanceArgs 0 [] decl.scope) (ts us : Terms 0 []) (v w : Term 0 []),
      v.IsCtor T'.name c.name ts → w.IsCtor T'.name c.name us →
      TelSource sig ι (Nest.marks decl.names (BlockFamily.leaf sig ι X)) (Nesting.ofArgs τs)
        ((c.fields hI.inst).substLevels hI'.levelSubst) as'.toSubst ts us →
      C T'.name (.inst T'.name qs ls' ps as') (v, w)) → C D A (v, w)

/-- The instance `A` of the proposition `D` declared as a data type is in all truths `C` closed
under the constructors: `C` holds at an instance when a constructor has fields related to themselves
at the nestings `τ̄` of the arguments, with truths that `C` contains at the positions of the
block. -/
def DataTruthSource (sig : Signature) (ι : Interpretation) (hI : decl.AsMany qs ls ps)
    (τs : List (Nest NestLeaf)) (D : Name) (A : Term 0 []) : Prop :=
  ∀ C : BlockTruths, (∀ X : BlockTruths, (∀ D b a, X D b a → C D b a) → ∀ T' ∈ decl.dataTypes,
      ∀ c ∈ T'.constructors, ∀ (ls' : List (Level 0)) (hI' : decl.AsMany qs ls' ps)
      (as' : InstanceArgs 0 [] decl.scope) (ts : Terms 0 []),
      TelSource sig ι (Nest.marks decl.names X.leaf) (Nesting.ofArgs τs)
        ((c.fields hI.inst).substLevels hI'.levelSubst) as'.toSubst ts ts →
      C T'.name (.inst T'.name qs ls' ps as') ()) → C D A ()

variable {hI : decl.AsMany qs ls ps} {τs : List (Nest NestLeaf)} {E : IndexRel (Term 0 [])}
  {D : Name} {A : Term 0 []}

theorem CodataSource.of_blockRel
    {S : BlockFamily → CodataType decl.sorts decl.grades decl.levels decl.scope → Term 0 [] →
      ObsRel} (hE : decl.IndexData qs ls ps E) (hA : E D A A)
    (hS : ∀ X : BlockFamily, X.Respects E → ∀ T' ∈ decl.codataTypes,
      ∀ (ls' : List (Level 0)) (hI' : decl.AsMany qs ls' ps) (as' : InstanceArgs 0 [] decl.scope),
      E T'.name (.inst T'.name qs ls' ps as') (.inst T'.name qs ls' ps as') → ∀ o₁ o₂,
      S X T' (.inst T'.name qs ls' ps as') o₁ o₂ →
        DesSource sig ι (Nest.marks decl.names (BlockFamily.leaf sig ι X)) (Nesting.ofArgs τs)
          ((T'.body hI.inst).substLevels hI'.levelSubst) as'.toSubst o₁ o₂)
    (hr : ∀ X : BlockFamily, X.Respects E → ∀ T' ∈ decl.codataTypes, ∀ A', E T'.name A' A' →
      ∀ o₁ o₂, S X T' A' o₁ o₂ ↔ S (X.restrict E) T' A' o₁ o₂)
    (hm : Family.Mono E (CodataType.blockStep decl.codataTypes S)) {t u : Term 0 []}
    (h : (CodataType.blockRel decl.codataTypes E S D A).computed sig ι t u) :
    CodataSource sig ι hI τs D A t u := by
  obtain ⟨v, w, hv, hw, hvw⟩ := h
  refine ⟨Family.restrict (Family.gfp E (CodataType.blockStep decl.codataTypes S)) E,
    ⟨v, w, hv, hw, hA, hvw⟩, ?_⟩
  rintro D b v w ⟨hE', hvw⟩
  obtain ⟨T', hT', rfl, o₁, o₂, ho₁, ho₂, hS'⟩ := Family.gfp_consistent hm _ _ hE' _ hvw
  obtain ⟨ls', hI', as', rfl⟩ := hE.inst hI hE'
  exact ⟨T', hT', ls', hI', as', rfl, rfl, o₁, o₂, ho₁, ho₂,
    hS _ (Family.Respects.restrict hE.isPer Family.gfp_respects) T' hT' ls' hI' as'
      hE' _ _ ((hr _ Family.gfp_respects T' hT' _ hE' _ _).1 hS')⟩

theorem CodataTruthSource.of_blockTruth
    {S : BlockTruths → CodataType decl.sorts decl.grades decl.levels decl.scope → Term 0 [] →
      ObsRel} (hE : decl.IndexData qs ls ps E) (hA : E D A A)
    (hS : ∀ X : BlockTruths, X.Respects E → ∀ T' ∈ decl.codataTypes,
      ∀ (ls' : List (Level 0)) (hI' : decl.AsMany qs ls' ps) (as' : InstanceArgs 0 [] decl.scope),
      E T'.name (.inst T'.name qs ls' ps as') (.inst T'.name qs ls' ps as') → ∀ o₁ o₂,
      S X T' (.inst T'.name qs ls' ps as') o₁ o₂ →
        DesSource sig ι (Nest.marks decl.names X.leaf) (Nesting.ofArgs τs)
          ((T'.body hI.inst).substLevels hI'.levelSubst) as'.toSubst o₁ o₂)
    (hr : ∀ X : BlockTruths, X.Respects E → ∀ T' ∈ decl.codataTypes, ∀ A', E T'.name A' A' →
      ∀ o₁ o₂, S X T' A' o₁ o₂ ↔ S (X.restrict E) T' A' o₁ o₂)
    (hm : Family.Mono E (CodataType.blockTruthStep decl.codataTypes S))
    (h : CodataType.blockTruth decl.codataTypes E S D A) : CodataTruthSource sig ι hI τs D A := by
  refine ⟨Family.restrict (Family.gfp E (CodataType.blockTruthStep decl.codataTypes S)) E,
    ⟨hA, h⟩, ?_⟩
  rintro D b ⟨hE', hvw⟩
  obtain ⟨T', hT', rfl, o, hS'⟩ := Family.gfp_consistent hm _ _ hE' _ hvw
  obtain ⟨ls', hI', as', rfl⟩ := hE.inst hI hE'
  exact ⟨T', hT', ls', hI', as', rfl, rfl, o,
    hS _ (Family.Respects.restrict hE.isPer Family.gfp_respects) T' hT' ls' hI' as'
      hE' _ _ ((hr _ Family.gfp_respects T' hT' _ hE' _ _).1 hS')⟩

theorem DataSource.of_blockRel
    {S : BlockFamily → Constructor decl.sorts decl.grades decl.levels decl.scope → Term 0 [] →
      FieldsRel} (hE : decl.IndexData qs ls ps E) (hA : E D A A)
    (hS : ∀ X : BlockFamily, X.Respects E → ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors,
      ∀ (ls' : List (Level 0)) (hI' : decl.AsMany qs ls' ps) (as' : InstanceArgs 0 [] decl.scope),
      E T'.name (.inst T'.name qs ls' ps as') (.inst T'.name qs ls' ps as') → ∀ ts us,
      S X c (.inst T'.name qs ls' ps as') ts us →
        TelSource sig ι (Nest.marks decl.names (BlockFamily.leaf sig ι X)) (Nesting.ofArgs τs)
          ((c.fields hI.inst).substLevels hI'.levelSubst) as'.toSubst ts us)
    (hb : DataType.BlockBisim decl.dataTypes E S) {t u : Term 0 []}
    (h : (DataType.blockRel decl.dataTypes E S D A).computed sig ι t u) :
    DataSource sig ι hI τs D A t u := by
  obtain ⟨v, w, hv, hw, hvw⟩ := h
  refine ⟨v, w, hv, hw, fun C hC => ?_⟩
  refine Family.lfp_induct C hE.isPer hb.step (fun X hX hXC D b hEb a h => ?_) hA hvw
  obtain ⟨ls', hI', as', rfl⟩ := hE.inst hI hEb
  obtain ⟨T', hT', rfl, c, hc, ts, us, hv, hw, hS'⟩ := h
  exact hC X hXC T' hT' c hc ls' hI' as' ts us _ _ hv hw
    (hS X hX T' hT' c hc ls' hI' as' hEb _ _ hS')

theorem DataTruthSource.of_blockTruth
    {S : BlockTruths → Constructor decl.sorts decl.grades decl.levels decl.scope → Term 0 [] →
      FieldsRel} (hE : decl.IndexData qs ls ps E) (hA : E D A A)
    (hS : ∀ X : BlockTruths, X.Respects E → ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors,
      ∀ (ls' : List (Level 0)) (hI' : decl.AsMany qs ls' ps) (as' : InstanceArgs 0 [] decl.scope),
      E T'.name (.inst T'.name qs ls' ps as') (.inst T'.name qs ls' ps as') → ∀ ts us,
      S X c (.inst T'.name qs ls' ps as') ts us →
        TelSource sig ι (Nest.marks decl.names X.leaf) (Nesting.ofArgs τs)
          ((c.fields hI.inst).substLevels hI'.levelSubst) as'.toSubst ts us)
    (hb : DataType.BlockBisim decl.dataTypes E S)
    (h : DataType.blockTruth decl.dataTypes E S D A) :
    DataTruthSource sig ι hI τs D A := by
  intro C hC
  refine Family.lfp_induct C hE.isPer hb.truthStep (fun X hX hXC D b hEb a h => ?_) hA h
  obtain ⟨ls', hI', as', rfl⟩ := hE.inst hI hEb
  obtain ⟨T', hT', rfl, c, hc, ts, hS'⟩ := h
  exact hC X hXC T' hT' c hc ls' hI' as' ts (hS X hX T' hT' c hc ls' hI' as' hEb _ _ hS')

end

section

variable {decl : TypeDeclaration} {D : Name} {qs : List Quality} {ls : List (Level 0)}
  {ps : List Grade} {as : InstanceArgs 0 [] decl.scope} {τs : List (Nest NestLeaf)}
  {t u : Term 0 []}

theorem NestEq.inst_inv (hd : sig.Distinct) {A : Term 0 []} (hw : Whnf (sig.interpret ι) A)
    (h : NestEq sig ι (Nest.ofArgs τs) A t u) :
    (τs.all Nest.isPlain = true ∧ ∃ n s F, FieldRel sig ι n (fun m _ => levelRel sig ι m) s A F ∧
      F t u) ∨ ∃ n s F, NestRel sig ι n (fun m _ => levelRel sig ι m) s (.inst τs) A F ∧ F t u := by
  unfold Nest.ofArgs at h
  split at h
  · rename_i hall
    obtain ⟨_, h', -⟩ | ⟨n, s, F, hF, htu⟩ := h
    · exact nomatch h'
    · cases hF with
      | plain hA hF =>
        cases Computesι.det hd hA hw.computes
        exact .inl ⟨hall, n, s, F, hF, htu⟩
  · obtain ⟨_, h', -⟩ | h := h
    · exact nomatch h'
    · exact .inr h

/-- The source of two related terms of an instance of a codata type of a sort of types, at the
nestings of its arguments. -/
theorem NestEq.codata_inv (hd : sig.Distinct)
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) (hI : decl.AsMany qs ls ps) (hκ : hI.sort.quality = .type)
    (hs : NestEq sig ι (Nest.ofArgs τs) (.inst D qs ls ps as) t u) :
    CodataSource sig ι hI τs D (.inst D qs ls ps as) t u := by
  obtain ⟨hall, n, s, F, hF, htu⟩ | ⟨n, s, F, hF, htu⟩ := hs.inst_inv hd (.inst ..)
  · obtain ⟨m, hm', _, hu, rfl⟩ := FieldRel.codata_type hd h hI.toAsMany hκ hF
    cases hu with
    | data h' _ hA' => exact (hd.inst_data_codata h' h hA'.symm).elim
    | codata h' _ hA' _ _ E hE hA₀ S hS hr hb hm =>
      obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.codataInst_unique h h' hA'
      refine .of_blockRel hE hA₀ (fun X hX T' hT' ls' hI' as' hE' o₁ o₂ => ?_) hr hm htu
      refine DesRel.source hd (hS X hX T' hT' ls' hI' as' hE') fun i => ?_
      rw [Destructors.nestInAt_substLevels]
      exact (Destructors.nestInAt_plain _ _ (Nesting.ofArgs_all_plain hall) _ i).symm
  · cases hF with
    | data h' _ hA' | dataProp h' _ hA' => exact (hd.inst_data_codata h' h hA'.symm).elim
    | codata h' _ hA' _ _ _ _ E hE hA₀ S hS hr hb hm =>
      obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.codataInst_unique h h' hA'
      exact .of_blockRel hE hA₀ (fun X hX T' hT' ls' hI' as' hE' o₁ o₂ =>
        NestDesRel.source hd (hS X hX T' hT' ls' hI' as' hE')) hr hm htu
    | codataProp h' _ hA' _ hκ' =>
      obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.codataInst_unique h h' hA'
      exact nomatch hκ.symm.trans hκ'

/-- The source of two related terms of an instance of a codata type of a sort of propositions, at
the nestings of its arguments. -/
theorem NestEq.codataProp_inv (hd : sig.Distinct)
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) (hI : decl.AsMany qs ls ps) (hκ : hI.sort.quality = .prop)
    (hs : NestEq sig ι (Nest.ofArgs τs) (.inst D qs ls ps as) t u) :
    CodataTruthSource sig ι hI τs D (.inst D qs ls ps as) := by
  obtain ⟨hall, n, s, F, hF, htu⟩ | ⟨n, s, F, hF, htu⟩ := hs.inst_inv hd (.inst ..)
  · obtain ⟨m, hm', _, hu, rfl⟩ := FieldRel.codata_prop hd h hI.toAsMany hκ hF
    cases hu with
    | data h' _ hA' => exact (hd.inst_data_codata h' h hA'.symm).elim
    | codata h' _ hA' _ _ E hE hA₀ S hS hr hb hm =>
      obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.codataInst_unique h h' hA'
      refine .of_blockTruth hE hA₀ (fun X hX T' hT' ls' hI' as' hE' o₁ o₂ => ?_) hr hm htu
      refine DesRel.source hd (hS X hX T' hT' ls' hI' as' hE') fun i => ?_
      rw [Destructors.nestInAt_substLevels]
      exact (Destructors.nestInAt_plain _ _ (Nesting.ofArgs_all_plain hall) _ i).symm
  · cases hF with
    | data h' _ hA' | dataProp h' _ hA' => exact (hd.inst_data_codata h' h hA'.symm).elim
    | codataProp h' _ hA' _ _ _ E hE hA₀ S hS hr hb hm =>
      obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.codataInst_unique h h' hA'
      exact .of_blockTruth hE hA₀ (fun X hX T' hT' ls' hI' as' hE' o₁ o₂ =>
        NestDesRel.source hd (hS X hX T' hT' ls' hI' as' hE')) hr hm htu
    | codata h' _ hA' _ _ hκ' =>
      obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.codataInst_unique h h' hA'
      exact nomatch hκ.symm.trans hκ'

/-- The source of two related terms of an instance of a data type of a sort of types, at the
nestings of its arguments. -/
theorem NestEq.data_inv (hd : sig.Distinct)
    {T : DataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasDataType D decl T) (hI : decl.AsMany qs ls ps) (hκ : hI.sort.quality = .type)
    (hs : NestEq sig ι (Nest.ofArgs τs) (.inst D qs ls ps as) t u) :
    DataSource sig ι hI τs D (.inst D qs ls ps as) t u := by
  obtain ⟨hall, n, s, F, hF, htu⟩ | ⟨n, s, F, hF, htu⟩ := hs.inst_inv hd (.inst ..)
  · obtain ⟨m, hm', _, hu, rfl⟩ := FieldRel.data_type hd h hI.toAsMany hκ hF
    cases hu with
    | codata h' _ hA' => exact (hd.inst_data_codata h h' hA').elim
    | data h' _ hA' _ _ E hE hA₀ S hS hr hb hm =>
      obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.dataInst_unique h h' hA'
      refine .of_blockRel hE hA₀ (fun X hX T' hT' c hc ls' hI' as' hE' ts us => ?_) hb htu
      refine TelRel.source hd _ (hS X hX T' hT' c hc ls' hI' as' hE') fun i => ?_
      rw [Telescope.nestInAt_substLevels]
      exact (Telescope.nestInAt_plain _ _ (Nesting.ofArgs_all_plain hall) _ i).symm
  · cases hF with
    | codata h' _ hA' | codataProp h' _ hA' => exact (hd.inst_data_codata h h' hA').elim
    | data h' _ hA' _ _ _ _ E hE hA₀ S hS hr hb hm =>
      obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.dataInst_unique h h' hA'
      refine .of_blockRel hE hA₀ (fun X hX T' hT' c hc ls' hI' as' hE' ts us => ?_) hb htu
      refine TelRel.source hd _ (hS X hX T' hT' c hc ls' hI' as' hE') fun i => ?_
      rw [Telescope.nestInAt_substLevels]
    | dataProp h' _ hA' _ hκ' =>
      obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.dataInst_unique h h' hA'
      exact nomatch hκ.symm.trans hκ'

/-- The source of two related terms of an instance of a data type of a sort of propositions, at the
nestings of its arguments. -/
theorem NestEq.dataProp_inv (hd : sig.Distinct)
    {T : DataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasDataType D decl T) (hI : decl.AsMany qs ls ps) (hκ : hI.sort.quality = .prop)
    (hs : NestEq sig ι (Nest.ofArgs τs) (.inst D qs ls ps as) t u) :
    DataTruthSource sig ι hI τs D (.inst D qs ls ps as) := by
  obtain ⟨hall, n, s, F, hF, htu⟩ | ⟨n, s, F, hF, htu⟩ := hs.inst_inv hd (.inst ..)
  · obtain ⟨m, hm', _, hu, rfl⟩ := FieldRel.data_prop hd h hI.toAsMany hκ hF
    cases hu with
    | codata h' _ hA' => exact (hd.inst_data_codata h h' hA').elim
    | data h' _ hA' _ _ E hE hA₀ S hS hr hb hm =>
      obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.dataInst_unique h h' hA'
      refine .of_blockTruth hE hA₀ (fun X hX T' hT' c hc ls' hI' as' hE' ts us => ?_) hb htu
      refine TelRel.source hd _ (hS X hX T' hT' c hc ls' hI' as' hE') fun i => ?_
      rw [Telescope.nestInAt_substLevels]
      exact (Telescope.nestInAt_plain _ _ (Nesting.ofArgs_all_plain hall) _ i).symm
  · cases hF with
    | codata h' _ hA' | codataProp h' _ hA' => exact (hd.inst_data_codata h h' hA').elim
    | dataProp h' _ hA' _ _ _ E hE hA₀ S hS hr hb hm =>
      obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.dataInst_unique h h' hA'
      refine .of_blockTruth hE hA₀ (fun X hX T' hT' c hc ls' hI' as' hE' ts us => ?_) hb htu
      refine TelRel.source hd _ (hS X hX T' hT' c hc ls' hI' as' hE') fun i => ?_
      rw [Telescope.nestInAt_substLevels]
    | data h' _ hA' _ _ hκ' =>
      obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.dataInst_unique h h' hA'
      exact nomatch hκ.symm.trans hκ'

end

end Sic.Core
