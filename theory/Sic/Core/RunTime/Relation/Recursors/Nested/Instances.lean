module

public import Sic.Core.RunTime.Relation.Recursors.Nested.Resumed
public import Sic.Core.RunTime.Relation.Recursors.Nested.Shapes
public import Sic.Core.Soundness.Recursors.Nested.Instances
import Sic.Core.Erasure.Renaming
import Sic.Core.Meaning.Equality.Nesting
import Sic.Core.Meaning.Levels
import Sic.Core.Results.Agreement
import Sic.Core.RunTime.Relation.Computation
import Sic.Core.RunTime.Relation.DeclaredTypes
import Sic.Core.RunTime.Relation.Levels
import Sic.Core.RunTime.Relation.Observations
import Sic.Core.Shape.Results.Lifting
import Sic.Core.Soundness.Closed
import Sic.Core.Soundness.Corecursors.CodataMaps
import Sic.Core.Soundness.Recursors.Nested.Marked
import Sic.Core.Soundness.Substitution
import Sic.Core.Substitution.Nesting
import Sic.Core.Syntax.Signature

/-!
# Run Time of the Recursive Results at an Instance of a Codata Type

This module states that the recursive result of a term of an instance of a codata type runs when
those of its observations do.
The evaluation builds for it the closure of the shape of the lifting, whose branch for a destructor
observes the field and builds the result of the observation.
At a recursive destructor, the result is the closure itself, on the field rebound to the observation
of the field, and the coinduction relates it to the corecursor of the lifting at the observation.
At a nested destructor, it is the closure of another lifting, below which the closure of the first
one resumes each result at its mark, rebinding the field in the same way.

ADE have no declared types, no liftings and no resumptions.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

/-- The recursive result of `o`, of type `A` and related at run time by `Q`, resumes at run time
when the positions of the lifted type are resumed, as `NestedResultOracle` states it of its
equality: for each name `N` that the nestings `ns` do not hold, and each lifting that agrees with
that of the results at the other names, the result at the nesting `ν N` resumes when those of the
terms that `V` relates do. -/
def NestedRunOracle (sig : Signature) (ι : Interpretation) (P : Program) (v : Lifting.Variables)
    (ρ₁ : Lifting 0 [] []) (φ : BlockResults 0 []) (block : Name → Option Shape.Motive)
    (ρ ϱ : Multiplicity) {m₀ : Nat} (Ns₀ : TargetBranches m₀) (E₀ : List Nat) (Hb : Heap)
    (ns : List (Nest Name)) (V : Term 0 [] → Term 0 [] → RunRel → Prop) (ν : Name → Nest Name)
    (A o : Term 0 []) (Q : RunRel) : Prop :=
  ∀ ⦃N : Name⦄, (∀ μ ∈ ns, ¬ μ.Holds N) →
    ∀ {ρ₁' τ₁ : Lifting 0 [] []} {φ' : BlockResults 0 []},
      Lifting.AgreesOn (· ≠ N) ρ₁' ρ₁ → (∀ E, E ≠ N → φ E = φ' E) →
      Lifting.TypesOf N.only ρ₁' ρ₁' τ₁ τ₁ → ρ₁'.BlockShapes (Shape.setSelf block N) →
      τ₁.BlockShapes (Shape.setSelf block N) →
      ∀ {a : ResumeAction Name}, a.Closed sig ι → ∀ {Rs : Name → NestLeaf}
        {Y : Name → RunNestLeaf} {m₁ : Nat} {E₁ : List Nat} {Ps₁ : TargetCorecBranches m₁},
        (∀ B s Q', V B s Q' →
          NestedResumesAt sig ι P v ρ₁' τ₁ φ' (Shape.setSelf block N) ρ ϱ Ns₀ E₀ Hb N.only a Rs Y
            E₁ Ps₁ (.direct N) B s Q') →
        NestedResumesAt sig ι P v ρ₁' τ₁ φ' (Shape.setSelf block N) ρ ϱ Ns₀ E₀ Hb N.only a Rs Y
          E₁ Ps₁ (ν N) A o Q

variable {sig : Signature} {ι : Interpretation} {P : Program} {v : Lifting.Variables}
  {ρ₁ : Lifting 0 [] []} {φ : BlockResults 0 []} {block : Name → Option Shape.Motive}
  {ρ ϱ : Multiplicity} {m₀ : Nat} {Ns₀ : TargetBranches m₀} {E₀ : List Nat} {Hb : Heap}

/-- The term `s` of the type `B`, which `Q` relates at run time, is at a point of `C`: when run time
uses the multiplicity `ρ`, `Q` relates `s` to an address at any heap that extends one where it does,
and `C` relates `s` at the arguments that vary of `B`, an instance of `n` such arguments, once `Q`
relates it to some address. -/
def VaryingAt (n : Nat) (ρ : Multiplicity)
    (C : Args 0 [] (List.replicate n ⟨.zero, .zero⟩) → Term 0 [] → RunRel → Prop)
    (B s : Term 0 []) (Q : RunRel) : Prop :=
  (ρ ≠ .zero → Q.Monotone) ∧ ((ρ ≠ .zero → ∃ H a, Q H s a) →
    ∀ {D' : Name} {Δ : Scope} {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
      (cs : InstanceArgs 0 [] (Δ.extend n)), B = .inst D' qs ls ps cs → C (cs.varying n) s Q)

/-- The recursive results of the terms of the instances of a codata type run, at every point of a
relation `C` between the arguments that vary, the terms and the relations of run time of their
instances, by coinduction on `(®_ν)` of the lifting.
The closures of the branches are those of the environments that `Ev` holds of.
An observation by a recursive or nested destructor rebinds the field of the closure to the address
of a term that the oracle `horacle` puts at a point of `C`, so that the field is the variable `0` of
the path `O` when the type is not plain, the hypothesis `hEv`.
The result of a recursive destructor is the one at the mark of the lifting itself, and that of a
nested destructor holds this mark below other types: both are the results at the mark, resumed by
the closure of the lifting. -/
theorem NestedRunsAt.inst_coind (he : LiftingPremises sig ι)
    (hr : ρ ≠ .zero → v.recursion ∉ Mode.oneOne.erased)
    (hb : ρ₁.BlockShapes block) {ns : List (Nest Name)}
    (hbn : ∀ E, (Nest.inst ns).Holds E → ∀ m, block E = some m → m.next.isOpen = false)
    {n : Nat} {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hI : decl.AsMany qs ls ps) {as : InstanceArgs 0 [] decl.uniformScope}
    (hadm : decl.constraint hI.inst)
    (hpre : ¬ (T.body hI.inst).Plain decl.names → sig.HasPrelude)
    (hlift : (T.body hI.inst).Liftable sig decl.names D)
    (C : Args 0 [] decl.varyingParams → Term 0 [] → RunRel → Prop)
    (horacle : ∀ bs t R, C bs t R → ∀ (d : Name) (p q ς : Grade) (ps₁ : List Parameter)
      (Ξ : Scope) (Θ : Telescope decl.levels Ξ ps₁) (B : Term decl.levels (Ξ.extend ps₁.length))
      (ψ : ResultOwnership Grade ps₁.length)
      (hpos : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ), p ∉ Mode.oneOne.erased →
      ∃ i, sig.destructorCase D d = some i ∧
        ObservedAt sig ι P ρ n i ψ ς ((Θ.substLevels hI.levelSubst).subst
            (hpos.obsSubstOf D qs ls ps (as.withVarying bs) t))
          (t.observation D qs ls ps (as.withVarying bs) d ps₁) t R fun ts Rb =>
          ∀ A o, A = (B.substLevels hI.levelSubst).subst
              (Subst.append (hpos.obsSubstOf D qs ls ps (as.withVarying bs) t) ts.toSubst) →
            o = (t.observation D qs ls ps (as.withVarying bs) d ps₁).subst ts.toSubst →
          (B.blockNest decl.names = .plain → NestedRunsAt sig ι P v ρ₁ φ block ρ ϱ Ns₀ E₀ Hb
            (B.nest (fun _ => none) (Nesting.liftN ps₁.length (hpos.nesting (Nesting.ofArgs ns))))
              A o Rb) ∧
          (B.blockNest decl.names ≠ .plain → v.quality = .type →
            NestedResultOracle sig ι v ρ₁ ρ₁ φ φ ns (fun _ _ _ _ => True)
              (fun N => B.nest (Nest.marks [D] fun _ => N)
                (Nesting.liftN ps₁.length (hpos.nesting (Nesting.ofArgs ns)))) A A o o ∧
            NestedRunOracle sig ι P v ρ₁ φ block ρ ϱ Ns₀ E₀ Hb ns (VaryingAt decl.varying ρ C)
              (fun N => B.nest (Nest.marks [D] fun _ => N)
                (Nesting.liftN ps₁.length (hpos.nesting (Nesting.ofArgs ns)))) A o Rb))
    {m : Nat} {g : TargetRen m m₀} {O : Target m} (Ev : List Nat → Prop)
    (hEv : ∀ E, Ev E →
      (∀ x : Fin m₀, ∃ y : Fin m, g x = some y ∧ E[(y : Nat)]? = E₀[(x : Nat)]?) ∧
      (¬ (T.body hI.inst).Plain decl.names → ∃ c₀ E', E = c₀ :: E' ∧ ∀ c, Ev (c :: E') ∧
        ∀ (Q : RunRel) (t : Term 0 []) (H : Heap) (π : Multiplicity) (a : Nat),
          H[c]? = some (.cell π a) → Q.Monotone → Q H t a → O.RunsTo P Q t (c :: E') H))
    {bs : Args 0 [] decl.varyingParams} {t : Term 0 []} {R : RunRel} (hC : C bs t R)
    {E : List Nat} (hE : Ev E) :
    NestedRunsFrom sig ι P v ρ₁ φ block ρ ϱ Ns₀ Hb g E O (.inst ns)
      (.inst D qs ls ps (as.withVarying bs)) t R := by
  intro hfit e A' mr ms hres hL hsh hrun hval H hHb hO ϖ H₁ hH₁
  obtain ⟨hd, hord, hU, hresu⟩ := he
  have hρ₁ : ∀ {a} (x : Var [] a), ρ₁.motive x = none := fun x => nomatch x
  have hid₁ : ∀ {a} (x : Var [] a), ρ₁.ren x = x := fun x => nomatch x
  have hhold := hlift.holdsOnly
  obtain ⟨_, S, ms₁, Δ', as', nms, body, gs₁, rfl, has₁, hvn₁, hLm, hgs₁, hgt₁, hgp₁, hnN,
    hgm₁⟩ := hres.inst_inv hd h
  have hDn : D ∈ decl.names := h.2.2 ▸ TypeDeclaration.codata_name_mem_names h.2.1
  obtain ⟨rfl, rfl⟩ := hL.inst_lifted hd h hρ₁ hI has₁
  have hmsU := has₁
  rw [InstanceArgs.uniform_withVarying] at has₁
  simp only [InstanceArgs.varying_withVarying] at hval hrun ⊢
  have hLB : ∀ b, (as.withVarying b).liftingBound decl =
      (as.withVarying bs).liftingBound decl := fun b => by
    rw [InstanceArgs.liftingBound_eq, InstanceArgs.liftingBound_eq,
      InstanceArgs.uniform_withVarying, InstanceArgs.uniform_withVarying]
  have hqpL := hI.toAsMany.lifting v has₁.length_eq
  let declL := decl.lifting D S nms body
  let TL : CodataType declL.sorts declL.grades declL.levels declL.scope := decl.liftingType D S body
  have hTL : sig.HasCodataType (Lifting.name D S) declL TL := Signature.hasCodataType_lifting hLm
  have hIL : declL.AsMany (qs ++ [v.quality]) (ls ++ ms₁.map (·.level)) (v.grades ps ms₁) :=
    hI.lifted D nms body v has₁.length_eq
  have hTLmem : TL ∈ declL.codataTypes := hTL.2.1
  have hLf := hord.lifts h.1 hDn hLm
  let I' : Instance (decl.sorts + 1) (decl.liftingGrades S) := hqpL.inst
  have hplainLD := hord.plain h.1 hDn hLm T h.2.1 h.2.2 hI.inst hadm
  obtain ⟨ms', hms', hmsA⟩ := hmsU.shapes (fun _ h => h)
    (hord.liftingsHaveShapes (md := .oneOne) (ax := Grade.run) hd sig [] rfl)
    (ν := Nesting.plain) (fun x => nomatch x) hb
  have hmsI := (InstanceArgs.shapes_split (ν := Nesting.plain) decl.varying (as.withVarying bs) ns
    hvn₁ (fun x hx => absurd rfl hx)).trans hms'
  rw [InstanceArgs.uniform_withVarying] at hms'
  have hne : S.zip ms' ≠ [] := fun h0 => by
    simp only [Term.shape, Nest.args, hmsI, h0] at hsh
    exact nomatch hsh
  have htop := Term.shape_not_isOpen hbn hsh
  rw [Term.shape_inst (fun _ h => by cases h) hmsI hne] at hsh
  obtain ⟨⟨σ, π⟩, hσ, rfl⟩ := Option.map_eq_some_iff.1 hsh
  have htop : Shape.motivesTop (S.zip ms') = true := by
    cases ht : Shape.motivesTop (S.zip ms') with
    | true => rfl
    | false => rw [ht] at htop; exact nomatch htop
  rw [htop] at hsh ⊢
  let Ps := σ.branches true ρ ϱ O (Ns₀.rename g)
  let H₂ : Heap := H₁ ++ [.corec m E Ps [] [] []]
  refine ⟨H₁.length, H₂, [], .corec .nil, List.prefix_append _ _, ?_⟩
  let L' := (ls ++ ms₁.map (·.level)).getFin (hI.length_lifted has₁.length_eq)
  let instL : Args 0 [] decl.varyingParams → Term 0 [] → Term 0 [] := fun b t =>
    .inst (Lifting.name D S) (qs ++ [v.quality]) (ls ++ ms₁.map (·.level)) (v.grades ps ms₁)
      (as'.withVarying (b.snocVarying t))
  let cor : Args 0 [] decl.varyingParams → Term 0 [] → Term 0 [] := fun b t =>
    .corec v.recursion (Lifting.name D S) (qs ++ [v.quality]) (ls ++ ms₁.map (·.level))
      (v.grades ps ms₁) (as'.withVarying (b.snocVarying t)) .nil
      (.cons (decl.varyingParams.length + 1) .nil [] .nil) gs₁
  let obs : Args 0 [] decl.varyingParams → Term 0 [] → Observations := fun b t =>
    (cor b t).observation (Lifting.name D S) (qs ++ [v.quality]) (ls ++ ms₁.map (·.level))
      (v.grades ps ms₁) (as'.withVarying (b.snocVarying t))
  have hcor : ∀ b t, (cor b t).CorecObservations (Lifting.name D S) (obs b t) :=
    fun _ _ => ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩
  have hwe : ∀ b t, Computesι sig ι (cor b t) (cor b t) := fun _ _ => Whnf.computes (.corec ..)
  have hIA : ∀ b t, Computesι sig ι (instL b t) (instL b t) := fun _ _ => (Whnf.inst ..).computes
  obtain ⟨vA, R', hcA, hR'⟩ := hrun
  cases Computesι.det hd (hIA bs t) hcA
  refine ⟨_, hIA bs t, ?_⟩
  cases hR' with
  | prop k b hk _ => exact .inl ⟨k, b, hk⟩
  | univ nR hR₀ =>
  have hs : (declL.sort I').quality = .type := by
    cases levelRel_run_iff.1 hR₀ with
    | data hc _ hv' => exact (hd.inst_data_codata hc hTL hv'.symm).elim
    | codata h' _ hv' hs' =>
      obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.codataInst_unique hTL h' hv'
      exact hs'
  have hvq : v.quality = .type := (hI.lifted_sort_quality D nms body v has₁.length_eq).symm.trans hs
  have hnp : ¬ ComputesToProp sig ι (instL bs t) := fun ⟨v', hv', k, b, hk⟩ => by
    cases Computesι.det hd (hIA bs t) hv'
    exact RunUnivRel.not_prop hd (levelRel_run_iff.1 hR₀) (levelRel_prop_iff.1 hk)
  obtain ⟨nR', Er, Sr, hnR, hEr, hEA, hSr, hrespr, -, _, hFr, rfl⟩ :=
    HasRun.codata hd hTL hIL (.univ nR hR₀) hs
  subst hnR
  obtain ⟨vE, w₁, w₂, RE, hvE, hw₁, hw₂, hRE, hRw⟩ := hval.2.1 hnp
  cases Computesι.det hd (hIA bs t) hvE
  cases Computesι.det hd (hwe bs t) hw₁
  cases Computesι.det hd (hwe bs t) hw₂
  obtain ⟨EE, hEEd, hEE, hcases⟩ := HasEq.instCodata_inv hd hTL hIL hRE
  obtain ⟨-, SE, hSE, hSEr, hbE, hmE, rfl⟩ :=
    hcases.resolve_right fun ⟨hsp, _⟩ => absurd (hs.symm.trans hsp) (by decide)
  let G := Family.gfp EE (CodataType.blockStep declL.codataTypes SE)
  have hGr : G.Respects EE := Family.gfp_respects
  have hEp := hEr.isPer
  -- The equality of the terms of the block does not read their levels.
  have hGl : ∀ {A x y : Term 0 []}, EE (Lifting.name D S) A A → G (Lifting.name D S) A (x, x) →
      Term.LevelEquiv x y → G (Lifting.name D S) A (y, y) := fun {A x y} hA hx hxy =>
    CodataType.blockRel_levelEquiv_of hEEd.isPer hEEd.isPer hmE hbE.step
      (fun X Y hX hY hXY T' hT' A hA₁ hA₂ o₁ o₂ o₁' o₂' hs ho₁ ho₂ => by
        obtain ⟨ls', hI', as', rfl⟩ := hEEd.inst hIL hA₁
        exact DesRel.rel_levelEquiv hd (levelRel_levelInvariant_lt hd _)
          (hSE X hX T' hT' ls' hI' as' hA₁) _ _ _ (hSE Y hY T' hT' ls' hI' as' hA₂)
          (fun _ => Nest.map_rel₃ (fun N A t u t' u' hx ht hu A' hA' => by
            obtain ⟨v₁, w₁, hc₁, hc₂, hX⟩ := hx A' hA'
            obtain ⟨v₂, hc₁', hv₂⟩ := Computes.levelEquiv hd.interpret hc₁ ht
            obtain ⟨w₂, hc₂', hw₂⟩ := Computes.levelEquiv hd.interpret hc₂ hu
            exact ⟨v₂, w₂, hc₁', hc₂', hXY N A' v₁ w₁ v₂ w₂ hX hv₂ hw₂⟩) _) hs ho₁ ho₂)
      hA hx hxy hxy
  let X : RunBlockFamily := fun N A' x => N = Lifting.name D S ∧ ∃ b t' Q Ec,
    C b t' Q ∧ Ev Ec ∧ (Er N A' A' → Er N (instL b t') A') ∧
    EE N (instL b t') (instL b t') ∧ G N (instL b t') (cor b t', cor b t') ∧
    Term.LevelEquiv (cor b t') x.2.1 ∧ x.1[x.2.2]? = some (.corec m Ec Ps [] [] []) ∧
    Hb.Extends x.1 ∧ (ρ ≠ .zero → π.run ≠ .zero → O.RunsTo P Q t' Ec x.1)
  have hdis : ∀ N A₁ A₂, Er N A₁ A₂ → ∀ A,
      ((Er N A₁ A₁ → Er N A A₁) ↔ (Er N A₂ A₂ → Er N A A₂)) :=
    fun N A₁ A₂ hA A => ⟨fun h' _ => (hEp N).trans (h' ((hEp N).left hA)) hA,
      fun h' _ => (hEp N).trans (h' ((hEp N).right hA)) ((hEp N).symm hA)⟩
  have hXr : X.Respects Er := fun N A₁ A₂ hA x => and_congr_right fun _ =>
    exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
      and_congr_right fun _ => and_congr_right fun _ => and_congr_left' (hdis N A₁ A₂ hA _)
  refine .inr ⟨_, .univ nR hR₀, _, hwe bs t,
    hFr.of_validEqTerm (hIA bs t) hval (hwe bs t) (hwe bs t), Family.gfp_greatest hXr
    (fun N A' hAA x hX => ?_) ⟨rfl, bs, t, R, E, hC, hE, fun h' => h', hEE, hRw, .refl _,
      by simp [H₂], (hHb.trans hH₁).trans (List.prefix_append _ _),
      fun hρ hπ _ f E' hE' ϖ' H₃ hH₃ =>
        hO hρ hπ f E' hE' ϖ' H₃ ((hH₁.trans (List.prefix_append _ _)).trans hH₃)⟩⟩
  obtain ⟨rfl, b, t', Q, Ec, hc, hEc, hor, hEEc, hGc, hx₁, hx₂, hHx, hOc⟩ := hX
  obtain ⟨Hx, vx, ax⟩ := x
  dsimp only at hx₁ hx₂ hHx hOc
  have hAc : Er (Lifting.name D S) (instL b t') A' := hor hAA
  have hAcc := (hEp _).left hAc
  suffices hkey : Sr X TL (instL b t') Hx (obs b t') ax by
    cases hx₁ with
    | corec _ _ _ _ hl₁ hasl hss hSs hgs =>
      refine ⟨TL, hTLmem, hTL.2.2, _, ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩,
        (hrespr X hXr TL hTLmem _ _ hAc _ _ _).1 (RunDesRel.rel_levelEquiv hd
          (fun m _ => levelRel_run_levelInvariant hd m)
          (hSr X hXr TL hTLmem _ hIL _ (hTL.2.2 ▸ hAcc)) _ _
          (hSr X hXr TL hTLmem _ hIL _ (hTL.2.2 ▸ hAcc))
          (fun _ => Nest.map_rel₃ (fun _ _ _ _ _ _ hl ht B hB => RunRel.computed_levelEquiv hd
            (fun _ _ _ ⟨hN, b, t', Q, Ec, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ hv =>
              ⟨hN, b, t', Q, Ec, h₁, h₂, h₃, h₄, h₅, h₆.trans hv, h₇⟩) (hl B hB) ht) _)
          (fun _ => Nest.map_rel₃
            (r := fun (x y _ : RunNestLeaf) => ∀ B B', Term.LevelEquiv B B' → x B = y B')
            (fun D _ _ hB => RunBlockFamily.leaf_levelEquiv _ D hB) _)
          Hx _ _ ax hkey fun d _ => ?_)⟩
      exact .obs _ _ _ d hl₁ (hasl.rename _)
        (Term.LevelEquiv.rename _ (.corec _ _ _ _ hl₁ hasl hss hSs hgs))
        (Terms.LevelEquiv.refl _)
  obtain ⟨T₀, hT₀, -, o₁, o₂, hc₁, hc₂, hSo⟩ := Family.gfp_consistent hmE _ _ hEEc _ hGc
  cases List.mem_singleton.1 hT₀
  cases hc₁.unique (hcor b t')
  cases hc₂.unique (hcor b t')
  let G' : BlockFamily := G.restrict EE
  have hDS := (hSE G' (Family.Respects.restrict hEEd.isPer hGr) TL hTLmem _ hIL _
      (hTL.2.2 ▸ hEEc)).source (ν := Nesting.plain)
    (m := Nest.marks declL.names (BlockFamily.leaf sig ι G')) hd (fun i => by
      rw [Destructors.nestInAt_substLevels]
      exact (Destructors.nestInAt_plain _ _ (fun _ _ => rfl) _ i).symm)
    ((hSEr G hGr TL hTLmem _ hEEc _ _).1 hSo)
  have hrsn : ∀ {β : Type} (f : Name → β) {d : Name} {p q ς : Grade} {ps : List Parameter}
      {Ξ : Scope} {Θ : Telescope declL.levels Ξ ps} {B : Term declL.levels (Ξ.extend ps.length)}
      {ψ : ResultOwnership Grade ps.length}
      (hpos : (TL.body hIL.inst).Pos d p q ς Ξ Θ B ψ),
      ((TL.body hIL.inst).nestAt declL.names (hpos.substLevels hIL.levelSubst).index).map f =
        (B.blockNest declL.names).map f := by
    intro _ f _ _ _ _ _ _ _ B _ hpos
    rw [← Term.blockNest_substLevels declL.names hIL.levelSubst B,
      ← (hpos.substLevels hIL.levelSubst).nestAt_index, Destructors.nestAt, Destructors.nestAt,
      Destructors.nest_substLevels]
  refine RunDesRel.of_positions hd _ (hSr X hXr TL hTLmem _ hIL _ (hTL.2.2 ▸ hAcc)) ?_ ?_
  · intro d' p' q' ς' ps₁'
    refine Destructors.Pos.substLevels_rec hIL.levelSubst (TL.body hIL.inst)
      (fun Ξ' Θ' B' ψ' hpos' hn ts' us' hts' => ((hDS d' p' q' ς' ps₁' _ _ _ _
        (hpos'.substLevels hIL.levelSubst) ts' us' hts').2 ?_).1)
    rw [Destructors.Pos.nest_marks_plain, Term.blockNest_substLevels]
    rw [hrsn] at hn
    exact Nest.map_eq_plain.2 (Nest.map_eq_plain.1 hn)
  intro d' p' q' ς' ps₁'
  refine Destructors.Pos.substLevels_rec hIL.levelSubst (TL.body hIL.inst)
    (fun Ξ' Θ' B' ψ' hpos' i' RΘ' hp' hi' hRΘ' H' hH' ts' bs' hts' R₂ hR₂ ϖ' => ?_)
  rw [hpos'.obsSubst_posSubstLevels_eq] at hRΘ' hR₂
  rw [hrsn] at hR₂
  obtain ⟨p, q, ς, ps₁, Ξ, Θ, B, ψ, hpos, g₁, hg₁⟩ := hgs₁ _ d' hpos'.getElem?_index
  obtain ⟨hpu, ts, Rt, mS, hts, hW, hEts, hmS, hget, m', g', E', O', Hd, hE', hHd, hO', hobs⟩ :=
    hord.obs_closure hd hr h hI hLm has₁ hnN hmsA hσ b t' hpos hpos' hp'
      (horacle b t' Q hc d' p q ς ps₁ Ξ Θ B ψ hpos) hx₂ (hEv Ec hEc).1 hOc hi' hRΘ' hH' ts' hts' ϖ'
  obtain ⟨hWp, hWm⟩ := hW _ _ rfl rfl
  have hi := hpos'.getElem?_index
  have hBL := hplainLD.pos hpos
  have hpos₀ : (T.body I'.lifted).Pos d' p q ς Ξ Θ B ψ := by
    rw [hI.toAsMany.lifted_inst hqpL]; exact hpos
  have hfitb : (as.withVarying b).Fits ns := by
    obtain ⟨_, _, _, _, _, _, heq, hfas⟩ := hfit
    cases heq
    exact .withVarying decl.varying ns (.of_withVarying decl.varying ns hfas) hvn₁ b
  have hHbd : Hb.Extends Hd := hHx.trans (hH'.trans hHd)
  have hiL := TypeDeclaration.lifting_codataCases (decl := decl) (D := D) (body := body) hi
  have hq₁ : hpos'.sort.quality = .type := ((hLf.pos_quality I' hpos').trans
    (congrArg Lifting.Variables.quality
      (hI.toAsMany.liftingVariables_inst v has₁.length_eq))).trans hvq
  have hsrc := hDS d' p' q' ς' _ _ _ _ _ (hpos'.substLevels hIL.levelSubst) ts' ts' (by
    rw [hpos'.obsSubst_posSubstLevels_eq]; exact hEts)
  rw [hpos'.obsSubst_posSubstLevels_eq, Destructors.Pos.nest_marks_plain,
    Term.blockNest_substLevels] at hsrc
  by_cases hBp : B.blockNest decl.names = .plain
  · have hBn' : B'.blockNest declL.names = .plain :=
      TypeDeclaration.Lifts.blockNest_plain hd h hLf _ hpos₀ hBp hBL hpos'
    rw [hBn'] at hR₂ hsrc
    have hval : ValidTerm₀ sig ι _ _ := (hsrc.2 rfl).1
    rw [← hLB b] at hgt₁
    have hN₁ := (hgt₁ _ d' p q ς ps₁ Ξ Θ B ψ g₁ hi hpos hBp hg₁).lifting_closed hvn₁ t' ts
    rw [InstanceArgs.varying_withVarying] at hN₁
    have hred : ∀ w, Computesι sig ι ((obs b t' d' ps₁').subst ts'.toSubst) w ↔
        Computesι sig ι ((g₁.subst (Subst.liftN ps₁.length (b.snocVarying t').toSubst)).subst
          ts.toSubst) w := fun w => by
      rw [Term.observation_subst_args, ← hts]
      exact Computesι.red_iff hd (Red.beta_state hTL hIL hiL hpos'
        ((hpos'.resultNest declL.names (hd.destructors_nodup hTL)).trans hBn')
        (hpos'.resultSort (hd.destructors_nodup hTL)) hq₁ hg₁
        (b.snocVarying t') (InstanceArgs.varyingTerms_withVarying _ _) ts
        (by rw [hts]; exact ⟨_, Term.instantiateTerms_terms _ ts'⟩))
    obtain ⟨_, hlift⟩ := hLf.observation_closed (v := v) hd h hI has₁ b t' hpos hBp hpos'
      (ts := ts) (ts' := ts') hts (obs b t')
    simp only [← Nesting.ofArgs_eq_liftN_drop decl.varying ns hvn₁] at hlift
    rw [hBp, Term.shape_plain_block (fun _ => none)] at hmS
    have hshape := TypeDeclaration.Lifts.shape_result hd h hLf (ρ := ρ₁) hI has₁
      b t' hms' hpos hBp hpos' ts (fun hA _ hν hbA =>
        (hA.shape_eq hd hord (md := .oneOne) (ax := Grade.run) hν hbA).imp fun _ h => h.1) hb
    rw [Term.subst_append, ← Nesting.ofArgs_eq_liftN_drop decl.varying ns hvn₁,
      Shape.motives_eq_liftN decl.varying fun ⟨i, _⟩ hp => has₁.lt i (List.of_mem_zip hp).1]
      at hshape
    have hmS' := hshape.trans hmS
    have hfB : ((B.substLevels hI.levelSubst).subst
        (Subst.append (hpos.obsSubstOf D qs ls ps (as.withVarying b) t') ts.toSubst)).Fits
        (B.nest (fun _ => none)
          (Nesting.liftN ps₁.length (hpos.nesting (Nesting.ofArgs ns)))) := by
      rw [← Term.subst_append]
      exact (Term.fits_nest _ _ _ (Subst.liftN_fits _ _ (hpos.obsSubst_fits hfitb.toSubst))
        B).subst _
    have hopen := Term.shape_not_isOpen (fun E hE => hbn E (by
      rcases hpos.holds_nest_args hE with ⟨_, h⟩ | ⟨_, hν, h⟩
      · exact nomatch h
      · exact .inst hν h)) hmS'
    have hnone := Shape.Next.resumption_of_isOpen hopen
    cases hR₂ with
    | plain hvB hRB =>
    obtain ⟨R'', hR''⟩ := hRB.hasRun
    obtain ⟨w', H₃, tr, hev, hext, hruns⟩ := hWp hBp g' E' O' hE' hfB _ _ _ mS hN₁ hlift
      hmS'
      ⟨_, R'', hvB, hR''⟩ (ValidEqTerm₀.congr_computes hd
        (ValidEqTerm₀.congr_computes hd hval (.inr hred)).symm (.inr hred))
      Hd hHbd hO' ϖ' Hd (List.prefix_refl _)
    exact ⟨w', H₃, tr, hobs w' H₃ tr hev w' H₃ (by rw [hnone]; split <;> exact .none),
      hRB.of_runsAs hd hvB ((RunsAs.congr_computes hred).2 hruns)⟩
  · obtain ⟨hWs, hWr⟩ := hWm hBp hvq
    have hnpl : ¬ (T.body hI.inst).Plain decl.names := fun hp => hBp (hp.pos hpos)
    have hpre' := hpre hnpl
    obtain ⟨mr, hps, hΘeq, hmk⟩ := TypeDeclaration.Lifts.observation_marked hd h hLf hI has₁ hnN b
      t' hpos hpos' (obs b t')
    subst hps
    have hL₁ := hmk ts ts' hts
    rw [← Nesting.ofArgs_eq_liftN_drop decl.varying ns hvn₁] at hL₁
    have hgm₁' := hgm₁ _ d' p q ς ps₁ Ξ Θ B ψ g₁ hi hpos hg₁
    unfold Lifting.inBranches at hgm₁'
    rw [← hLB b] at hgm₁'
    have hN₁ := Term.NestedResult.lifting_closed_marked hI has₁.length_eq hgm₁' hvn₁ t' ts
    rw [InstanceArgs.varying_withVarying] at hN₁
    have hNn : ∀ μ ∈ ns, ¬ μ.Holds (Lifting.name D S) := fun μ hμ hE => by
      rw [← List.take_append_drop decl.varying ns] at hμ
      rcases List.mem_append.1 hμ with hμ | hμ
      · cases hvn₁ μ hμ ▸ hE
      · exact hnN μ hμ hE
    have hnl : B'.blockNest declL.names =
        (B.nest (Nest.marks [D] fun _ => Lifting.name D S) (Nesting.liftN ps₁.length (hpos.nesting
          (Nesting.ofArgs ns)))).lifted (Name.only (Lifting.name D S)) := by
      rw [Nesting.ofArgs_eq_liftN_drop decl.varying ns hvn₁]
      exact TypeDeclaration.Lifts.nest_lifted_marked hd h hLf hI hρ₁ has₁ hpos (hhold.pos hpos)
        (hplainLD.pos hpos) hnN hpos'
    let X₁ : IndexRel (Term 0 []) := fun E A A' => E = Lifting.name D S ∧
      Term.LevelEquiv A A' ∧ ∃ b t, Term.LevelEquiv (instL b t) A
    have hX₁ : ∀ D A A' B B', X₁ D A A' → Term.LevelEquiv A B → Term.LevelEquiv A' B' →
        X₁ D B B' := fun _ _ _ _ _ ⟨hE, h₁, b, t, h₂⟩ hA hB =>
      ⟨hE, hA.symm.trans (h₁.trans hB), b, t, h₂.trans hA⟩
    have hκ₁ : hIL.sort.quality = .type := hs
    let Ss : States 0 [] := .cons (decl.varyingParams.length + 1) .nil [] .nil
    let a₁ : ResumeAction Name := ResumeAction.corec sig ι X₁ [Lifting.name D S] v.recursion
      (qs ++ [v.quality]) (ls ++ ms₁.map (·.level)) (v.grades ps ms₁) hIL.sort Ss gs₁
    have ha₁ : a₁.Closed sig ι := ResumeAction.corec_closed hX₁
    have hvl : decl.varyingParams.length + 1 = decl.varying + 1 :=
      congrArg (· + 1) List.length_replicate
    have hτ : Lifting.TypesOf (Name.only (Lifting.name D S))
        (ρ₁.set (Lifting.name D S) ((hI.blockLifted D S nms body v has₁.length_eq
          (as.withVarying b) as').positions hIL.sort v.recursion))
        (ρ₁.set (Lifting.name D S) ((hI.blockLifted D S nms body v has₁.length_eq
          (as.withVarying b) as').positions hIL.sort v.recursion))
        (ρ₁.set (Lifting.name D S)
          (hI.blockLifted D S nms body v has₁.length_eq (as.withVarying b) as'))
        (ρ₁.set (Lifting.name D S)
          (hI.blockLifted D S nms body v has₁.length_eq (as.withVarying b) as')) := by
      have hr : ρ₁.SameBlockResults ρ₁ := fun _ _ _ h₁ h₂ => by
        cases h₁.symm.trans h₂
        exact .refl _
      refine ⟨hr.set _ (.refl _), hr.set _ (.refl _), hr.set _ (.refl _), rfl, fun _ => rfl,
        fun E hE => ?_⟩
      have hE' : E ≠ Lifting.name D S := fun h' => by simp [Name.only, h'] at hE
      exact (ite_eq_right hE').trans (ite_eq_right hE').symm
    have hK := hWs hNn (Lifting.AgreesOn.of_set _ _ _).symm (Lifting.AgreesOn.of_set _ _ _).symm
      (fun E hE => (ite_eq_right hE).symm) (fun E hE => (ite_eq_right hE).symm) hτ ha₁
      (a₂ := fun _ _ _ _ => False) (fun _ _ _ _ _ _ _ _ _ _ h => h) (R := fun _ _ _ _ => True)
      (X₁ := X₁) (X₂ := fun _ _ _ => True) (fun B₁ s₁ B₂ s₂ _ => ?_) _ _ _ _ _ _ hN₁ hN₁ hL₁ hL₁
    rotate_left
    · intro e₁ e₂ C₁ C₂ m₁ m₂ h₁ h₂ hL₁ hL₂
      obtain ⟨_, _, _, _, _, cs₁, hB₁, rfl, -⟩ :=
        Term.NestedResult.motive_inst hI has₁.length_eq h₁ hL₁
      rw [Nest.lifted_only]
      refine ⟨fun D₁ D₂ h₁ h₂ => .direct ⟨rfl, h₁.symm.trans h₂, _, _, h₁⟩,
        fun _ _ _ _ => .direct trivial, fun _ _ _ _ _ _ _ _ _ _ _ hr₂ => ?_⟩
      cases hr₂ with
      | direct hr₂ => exact hr₂.elim
    have hK₁ := hK.1
    rw [← hnl] at hK₁
    have hadmL : declL.constraint hIL.inst := by
      have h' : I'.lifted = hI.inst := hI.toAsMany.lifted_inst hqpL
      exact ⟨(show decl.constraint I'.lifted from h' ▸ hadm),
        .inr ((Instance.AsMany.sorts_last_inst hqpL).trans hvq)⟩
    obtain ⟨z₁, hz₁, hr₁⟩ := Red.corec_resumed hd hTL hIL (hresu hTL hIL hadmL v.recursion)
      (h' := 0) rfl hiL hpos' hq₁ (ps₀ := ps₁) (List.length_map ..).symm hg₁ ts ts' hts
      (a := as'.withVarying (b.snocVarying t')) (Ss := Ss)
    have hν := Term.blockNest_bind_corec declL.names B'
    have hprop : ∀ E A A' n, X₁ E A A' → ¬ A.IsTypeOfSort sig .prop n := by
      rintro E A A' n ⟨-, -, b, t, hA⟩ hs
      obtain ⟨l, c, rfl, hl, -⟩ := hA.inst_inv_left
      exact Term.IsTypeOfSort.inst_not_prop hd hTL.1
        (hTL.2.2 ▸ TypeDeclaration.codata_name_mem_names hTL.2.1) (hIL.levelEquiv hl) hκ₁ hs
    have hP := (SamePositions.placed_corec hd hX₁ hν (hK₁ _ _ (.refl _) (.refl _)) hz₁).2
    have hR₁ := (hK₁ _ _ (.refl _) (.refl _)).res_corec hd hpre' hU hX₁ hprop hν hP hz₁
    have hstep : Res sig ι True true .direct a₁ (B'.blockNest declL.names) _ _
        ((obs b t' d' _).subst ts'.toSubst) :=
      hR₁.congr hd ha₁ (.refl _) (fun _ => by erw [InstanceArgs.varying_withVarying])
        fun w => by
          rw [Term.observation_subst_args]
          exact (Computesι.red_iff hd hr₁).symm
    have hshape := TypeDeclaration.Lifts.shape_marked hd h hLf hI has₁ hnN b t' hms' hpos hpos' ts
      (fun hA _ hν hbA => (hA.shape_eq hd hord (md := .oneOne) (ax := Grade.run) hν hbA).imp
        fun _ h => h.1) hb
    rw [← Nesting.ofArgs_eq_liftN_drop decl.varying ns hvn₁,
      Shape.motives_eq_liftN decl.varying fun ⟨i, _⟩ hp => has₁.lt i (List.of_mem_zip hp).1]
      at hshape
    have hmS' := hshape.trans hmS
    have hfB : ((B.substLevels hI.levelSubst).subst
        (Subst.append (hpos.obsSubstOf D qs ls ps (as.withVarying b) t') ts.toSubst)).Fits
        (B.nest (Nest.marks [D] fun _ => Lifting.name D S)
          (Nesting.liftN ps₁.length (hpos.nesting (Nesting.ofArgs ns)))) := by
      rw [← Term.subst_append]
      exact (Term.fits_nest _ _ _ (Subst.liftN_fits _ _ (hpos.obsSubst_fits hfitb.toSubst))
        B).subst _
    obtain ⟨w', H₃, tr, hev, -, c, H₄, hcr, -, hdone⟩ := hWr hNn
      (Lifting.AgreesOn.of_set _ _ _).symm (fun E hE => (ite_eq_right hE).symm) hτ
      (hb.setSelf _ rfl rfl)
      (hb.setSelf _ rfl rfl) ha₁
      (Rs := BlockFamily.leaf sig ι G') (Y := RunBlockFamily.leaf sig ι X) (E₁ := Ec) (Ps₁ := Ps)
      (fun B₂ s Q' hV => by
        intro _ e₂ A₂ m₂ msB h₁ hL hshB k₂ g₂ E₂ _ H₂ O₂ hHb₂ hO₂ ϖ₂ H₃ hH₃
        obtain ⟨_, _, _, _, _, cs, hB₂, rfl, _, _, _, _, rfl⟩ :=
          Term.NestedResult.motive_inst hI has₁.length_eq h₁ hL
        have hmsB : msB = ⟨.self, .unrestrictedUnrestricted, .linearLinear⟩ := by
          subst hB₂
          exact Option.some.inj (hshB.symm.trans (Shape.setSelf_self _ _))
        subst hmsB
        obtain ⟨c₀, Et, rfl, hnext⟩ := (hEv Ec hEc).2 hnpl
        obtain ⟨ℓ₁, H₄, tr₁, hev₁, hH₄, hQ⟩ : ∃ ℓ₁ H₄ tr₁,
            Eval P (ϖ₂ * .omega) H₃ E₂ (if ρ = .zero then .erased else O₂) ℓ₁ H₄ tr₁ ∧
              H₃.Extends H₄ ∧ (ρ ≠ .zero → Q' H₄ s ℓ₁) := by
          by_cases hρ : ρ = .zero
          · simp only [hρ, ↓reduceIte]
            exact ⟨_, _, _, .erased, List.prefix_append _ _, fun h' => absurd rfl h'⟩
          · obtain ⟨a, H₄, tr, hev, hext, hq⟩ := hO₂ hρ (by decide) some E₂
              (fun x => ⟨x, rfl, rfl⟩) (ϖ₂ * .omega) H₃ hH₃
            rw [Target.rename_id] at hev
            simp only [hρ, ↓reduceIte]
            exact ⟨a, H₄, tr, hev, hext, fun _ => hq⟩
        have hCs := hV.2 (fun hρ => ⟨H₄, ℓ₁, hQ hρ⟩) cs hB₂
        let H₅ : Heap := H₄ ++ [.ctor 0 [.omega] [.omega] [ℓ₁]]
        let H₆ : Heap := H₅ ++ [.cell .omega ℓ₁, .corec m (H₅.length :: Et) Ps [] [] []]
        refine ⟨H₄.length, H₅, tr₁ ++ [], Eval.ctor (.cons hev₁ .nil),
          hH₄.trans (List.prefix_append _ _), H₅.length + 1, H₆,
          .rebind (ϱ := .omega) rfl (by simp [H₅]), List.prefix_append _ _, ?_⟩
        intro k q w₁ hw₁ hNE n' R₃ hR₃ H₇ hH₇
        rw [Nest.lifted_only] at hw₁ hNE hR₃
        cases hR₃
        intro A₃ hA₃
        cases hw₁ with
        | direct hw₁ =>
        obtain ⟨A₁, x₁, χ₁, ⟨-, hA₁, -⟩, hx₁, hw₁⟩ := hw₁
        obtain ⟨l₁, c₁, rfl, hl₁, hc₁⟩ := hA₁.inst_inv_left
        have hcw := Term.observed_empty hpre' hvl _ hκ₁ hx₁ hw₁
        have hcq : Term.LevelEquiv (cor (cs.varying decl.varying) s) _ :=
          .corec _ _ _ _ (.refl _) hc₁ (.refl _) (.refl _) (.refl _)
        obtain ⟨hEEn, hGn⟩ : EE (Lifting.name D S) (instL (cs.varying decl.varying) s)
            (instL (cs.varying decl.varying) s) ∧ G (Lifting.name D S)
              (instL (cs.varying decl.varying) s) (cor (cs.varying decl.varying) s,
                cor (cs.varying decl.varying) s) := by
          rcases hNE with ⟨_, h, hY⟩ | ⟨_, _, _, hF, hF'⟩
          · cases h
            obtain ⟨_, _, hv₁, hv₂, hE, hg⟩ := hY _ (.refl _)
            cases Computesι.det hd hcw hv₁
            cases Computesι.det hd hcw hv₂
            exact ⟨hE, hGl hE hg hcq.symm⟩
          · cases hF
            obtain ⟨_, _, hv₁, hv₂, hE, hg⟩ := hF' _ (.refl _)
            cases Computesι.det hd hcw hv₁
            cases Computesι.det hd hcw hv₂
            exact ⟨hE, hGl hE hg hcq.symm⟩
        have hH₆ : H₄.Extends H₇ := (List.prefix_append _ _).trans
          ((List.prefix_append _ _).trans hH₇)
        refine ⟨_, hcw, rfl, cs.varying decl.varying, s, Q', H₅.length :: Et, hCs,
          (hnext H₅.length).1, fun h' => (hEp _).symm (hEr.levelEquiv _ _ _ _ h' hA₃.symm),
          hEEn, hGn, hcq, hH₇.getElem? (by simp [H₆]),
          hHb₂.trans (hH₃.trans (hH₄.trans hH₆)), fun hρ _ => ?_⟩
        exact (hnext H₅.length).2 Q' s H₇ .omega ℓ₁ (hH₇.getElem? (by simp [H₆])) (hV.1 hρ)
          (hV.1 hρ hH₆ (hQ hρ))) hfB _ _ _ mS hN₁ hL₁ hmS' g' E' hE' Hd O' hHbd hO' ϖ' Hd
      (List.prefix_refl _)
    have hleaf : ¬ mS.next.resumption.IsLeaf := by
      cases mS.next with
      | recursor | self => exact nofun
      | lifting top => cases top <;> exact nofun
    rw [← hnl] at hdone
    exact ⟨c, H₄, tr, hobs w' H₃ tr hev c H₄ (EvalResume.ownership hleaf hcr _),
      hdone _ hstep hsrc.1 _ _ hR₂ H₄ (List.prefix_refl _)⟩

end Sic.Core
