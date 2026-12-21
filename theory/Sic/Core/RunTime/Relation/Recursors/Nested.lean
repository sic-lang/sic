module

public import Sic.Core.Meaning.RunTime.Monotonicity
public import Sic.Core.RunTime.Relation
public import Sic.Core.Shape.Results.Substitution
public import Sic.Core.Soundness.Recursors.Nested
public import Sic.Core.Syntax.Signature
import Sic.Core.Erasure.Renaming
import Sic.Core.Lifting.Nesting
import Sic.Core.Meaning.Equality.Nesting
import Sic.Core.Meaning.Levels
import Sic.Core.Meaning.Levels.Results
import Sic.Core.Meaning.Uniqueness
import Sic.Core.RunTime.Monotonicity
import Sic.Core.RunTime.Relation.Computation
import Sic.Core.RunTime.Relation.DeclaredTypes
import Sic.Core.RunTime.Relation.Levels
import Sic.Core.RunTime.Relation.Observations
import Sic.Core.RunTime.Relation.Recursors.Nested.Branches
import Sic.Core.RunTime.Subsumption
import Sic.Core.Shape.Results.Factor
import Sic.Core.Shape.Results.Lifting
import Sic.Core.Soundness.Closed
import Sic.Core.Soundness.Substitution
import Sic.Core.Substitution.Nesting

/-!
# Run Time of the Nested Results

This module states the relation of run time of the recursive result of a nested field, `b.Ξ`: the
corecursor without state whose branches the evaluation builds from the shape `Ξ` and the branches of
the recursor, one for each destructor that the lifting keeps, each observing the field by the
destructor that it lifts and giving the recursor on this observation, or the corecursor of the next
lifting.

ADE have no nested fields.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

/-! ## Paths, Leaves and Nested Results at Run Time

A path runs to an address that a relation relates to a term, whatever the renaming, the weight and
the later heap, and the recursive result of a nested field, from such a path, gives a value related
to it at its type lifted. -/

section

variable (sig : Signature) (ι : Interpretation) (P : Program)

/-- The path `M` from a field, in the environment `E` and from the heap `H`, runs to an address that
`Q` relates to `t`, whatever the renaming of its variables, the weight and the heap that extends
`H`.
The built branches evaluate the path under their arguments, whose environment extends `E`. -/
def Target.RunsTo (Q : RunRel) (t : Term 0 []) {m : Nat} (E : List Nat) (H : Heap)
    (M : Target m) : Prop :=
  ∀ {m' : Nat} (f : TargetRen m' m) (E' : List Nat),
    (∀ x : Fin m, ∃ y : Fin m', f x = some y ∧ E'[(y : Nat)]? = E[(x : Nat)]?) →
      ∀ ϖ H₁, H.Extends H₁ →
      ∃ a H₂ tr, Eval P ϖ H₁ E' (M.rename f) a H₂ tr ∧ H₁.Extends H₂ ∧ Q H₂ t a

variable (v : Lifting.Variables) (ρ₁ : Lifting 0 [] []) {nv : Nat} (φ : ResultFamily nv)
  (block : Name → Option Shape.Motive) (ρ ϱ : Multiplicity) {m₀ : Nat}
  (Ns₀ : TargetBranches m₀) (E₀ : List Nat) (Hb : Heap)

/-- The recursive result `e` of the closed term `t` of the type `A`, whose nesting is `λ`, at run
time: when `A` lifted at `t` is a type with a relation of run time, of which `e` is a term, the body
of the shape of `A`, on a path that runs to an address that `Q` relates to `t` when the recursor and
the factor of the shape are used at run time, gives a value related to `e` at `A` lifted, in any
environment that binds the variables of the branches renamed as `E₀` binds them, from any heap that
extends the heap `Hb` in which the cells of `E₀` live.
The binder `ν` stands for `λ`. -/
def NestedRunsAt (ν : Nest Name) (A t : Term 0 []) (Q : RunRel) : Prop :=
  ∀ (e A' : Term 0 []) (mr : Lifting.Result 0) (ms : Shape.Motive),
    Term.NestedResult sig v ρ₁ φ ν A t e → Term.Lifts sig v ρ₁ ν t A A' mr →
    A.shape v (Signature.shapes v .oneOne Grade.run sig) block Nesting.plain ν = some ms →
    (∃ vA R', Computesι sig ι A' vA ∧ HasRun sig ι P vA R') → ValidTerm₀ sig ι e A' →
    ∀ {m : Nat} (g : TargetRen m m₀) (E : List Nat),
      (∀ x : Fin m₀, ∃ y : Fin m, g x = some y ∧ E[(y : Nat)]? = E₀[(x : Nat)]?) →
      ∀ (H : Heap) (O : Target m), Hb.Extends H →
      (ρ ≠ .zero → ms.factor.run ≠ .zero → O.RunsTo P Q t E H) → ∀ ϖ H₁, H.Extends H₁ →
        ∃ w H₂ tr, Eval P ϖ H₁ E (ms.next.body ρ ϱ O (Ns₀.rename g)) w H₂ tr ∧ H₁.Extends H₂ ∧
          RunsAs sig ι P H₂ e w A'

/-- The relation `x` given at a position that holds the type `D` of the block: at each closed
instance `A` that `EI` relates to itself, the recursive results of the terms of `A` run, as
`NestedRunsAt` states, from addresses that `x A` relates to them. -/
def RunResultLeaf (EI : IndexRel (Term 0 [])) (D : Name) (x : RunNestLeaf) : Prop :=
  ∀ A, EI D A A → ∀ t, ValidTerm₀ sig ι t A →
    NestedRunsAt sig ι P v ρ₁ φ block ρ ϱ Ns₀ E₀ Hb (.direct D) A t (x A)

end

/-! ## Levels of the Types

The shapes of two types equal up to their levels are the same, and the recursive results run at a
type as they run at any type equal to it up to its levels. -/

mutual

theorem Term.LevelEquiv.shape {k : Nat} (v : Lifting.Variables) (lookup : Shape.Lookup)
    (block : Name → Option Shape.Motive) :
    {Γ : Scope} → (Λ : Nesting Shape.Motive Γ) → (n : Nest Name) → {A A' : Term k Γ} →
      Term.LevelEquiv A A' → A.shape v lookup block Λ n = A'.shape v lookup block Λ n
  | _, _, _, _, _, .var _ _ => by simp only [Term.shape]
  | _, Λ, n, _, _, .inst _ _ _ _ has => by
    simp only [Term.shape, InstanceArgs.LevelEquiv.shapes v lookup block Λ n.args has]
  | _, _, _, _, _, .sort .. => rfl
  | _, _, _, _, _, .const .. => rfl
  | _, _, _, _, _, .ctor .. => rfl
  | _, _, _, _, _, .recursor .. => rfl
  | _, _, _, _, _, .obs .. => rfl
  | _, _, _, _, _, .corec .. => rfl
  | _, _, _, _, _, .equality .. => rfl
  | _, _, _, _, _, .reflProof .. => rfl
  | _, _, _, _, _, .transp .. => rfl
  | _, _, _, _, _, .propExt .. => rfl
  | _, _, _, _, _, .coind .. => rfl

theorem InstanceArgs.LevelEquiv.shapes {k : Nat} (v : Lifting.Variables) (lookup : Shape.Lookup)
    (block : Name → Option Shape.Motive) :
    {Γ : Scope} → (Λ : Nesting Shape.Motive Γ) → (ns : List (Nest Name)) → {Δ : Scope} →
      {as as' : InstanceArgs k Γ Δ} → InstanceArgs.LevelEquiv as as' →
      as.shapes v lookup block Λ ns = as'.shapes v lookup block Λ ns
  | _, _, _, _, _, _, .nil => rfl
  | _, Λ, ns, _, _, _, .snoc has h => by
    simp only [InstanceArgs.shapes, InstanceArgs.LevelEquiv.shapes v lookup block Λ ns.tail has,
      Term.LevelEquiv.shape v lookup block (Nesting.liftN _ Λ) (ns.headD .plain) h]

end

/-! ## Relations That Do Not Read the Computation

A relation of run time that the computation builds, or that the graph of the nestings gives, relates
the terms that compute as the terms that it relates. -/

section

variable {sig : Signature} {ι : Interpretation} {P : Program}

/-- The relation of run time `Q` relates the terms that compute as terms that it relates. -/
def RunLeafCongr (sig : Signature) (ι : Interpretation) (Q : RunRel) : Prop :=
  ∀ H a a' w, (∀ u, Computesι sig ι a u ↔ Computesι sig ι a' u) → (Q H a w ↔ Q H a' w)

/-- The relations of the leaf `Y` relate terms of types only. -/
def RunLeafOfTypes (sig : Signature) (ι : Interpretation) (Y : RunNestLeaf) : Prop :=
  ∀ B H t a, Y B H t a → B.ComputesToType sig ι

theorem RunRel.computed_leafCongr (R : RunRel) : RunLeafCongr sig ι (R.computed sig ι) :=
  fun _ _ _ _ h => ⟨fun ⟨u, hu, hR⟩ => ⟨u, (h u).1 hu, hR⟩, fun ⟨u, hu, hR⟩ => ⟨u, (h u).2 hu, hR⟩⟩

theorem RunNestRel.congr_computes {n : Nat} {τ : Nest RunNestLeaf} {A : Term 0 []} {R : RunRel}
    (hR : RunNestRel sig ι P n (fun m _ => levelRel sig ι m) τ A R)
    (hτ : Nest.All (fun Y => ∀ B, RunLeafCongr sig ι (Y B)) τ) : RunLeafCongr sig ι R := by
  cases hR with
  | plain _ hF =>
    cases hF with
    | univ _ | univBelow _ _ _ => exact RunRel.computed_leafCongr _
    | prop _ | propBelow _ _ _ => exact fun _ _ _ _ _ => .rfl
  | direct =>
    cases hτ with
    | direct h => exact h _
  | codata | data => exact RunRel.computed_leafCongr _
  | codataProp | dataProp => exact fun _ _ _ _ _ => .rfl

end

/-! ## Arguments of an Observation

The arguments of a telescope scaled by a grade are related at run time as those of the telescope, at
any addresses that agree with theirs at the positions used at run time, and an observation of a path
runs at such arguments. -/

section

variable {sig : Signature} {ι : Interpretation} {P : Program} {v : Lifting.Variables}
  {ρ₁ : Lifting 0 [] []} {nv : Nat} {φ : ResultFamily nv} {block : Name → Option Shape.Motive}
  {ρ ϱ : Multiplicity} {m₀ : Nat} {Ns₀ : TargetBranches m₀} {E₀ : List Nat} {Hb : Heap}

theorem RunTelRel.of_scale (hd : sig.Distinct) {n n' : Nat} {ps : List Parameter}
    {Θ : Telescope 0 [] ps} {r : Grade} {SΘ SΘ' : FieldsRel} {RΘ' : RunFieldsRel}
    (hΘ : TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain) Θ SΘ)
    (hΘ' : TelRel sig ι n' (fun m _ => levelRel sig ι m) .type (fun _ => .plain) (Θ.scale r) SΘ')
    (hRΘ' : RunTelRel sig ι P n' (fun m _ => levelRel sig ι m) (fun _ => .plain) (Θ.scale r) RΘ')
    (ts : Args 0 [] ps) (ts' : Args 0 [] (ps.map (Parameter.scale r))) (hts : ts.terms = ts'.terms)
    {H : Heap} {bs : List Nat} (hbs : RΘ' H ts'.terms bs) :
    SΘ ts.terms ts.terms ∧ bs.length = ps.length ∧
      ∀ RΘ, RunTelRel sig ι P n (fun m _ => levelRel sig ι m) (fun _ => .plain) Θ RΘ →
        (∀ p ∈ ps, p.usage ∉ Mode.oneOne.erased → (p.scale r).usage ∉ Mode.oneOne.erased) →
        ∀ H', H.Extends H' → ∀ as : List Nat, as.length = ps.length →
          (∀ l (h : l < ps.length), ps[l].usage.run ≠ .zero → as[l]? = bs[l]?) →
          RΘ H' ts.terms as := by
  have ihm := levelRel_isPer_lt (ι := ι) hd
  have hSΘ' : SΘ' ts'.terms ts'.terms :=
    RunTelRel.fieldsRel hd (ihm _) hRΘ' (fun _ => rfl) _ _ hΘ' (fun _ => rfl) H ts'.terms bs hbs
  have hSS := TelRel.unique hd (ihm _) (TelRel.levelLe (Nat.le_max_left n' n) hΘ') _ _
    (TelRel.levelLe (Nat.le_max_right n' n) (hΘ.scale r))
  have hSΘ : SΘ ts.terms ts.terms := (hSS _ _).1 (hts ▸ hSΘ')
  have heq' := (TelRel.eqSubst_iff_plain hd hΘ' ts' ts').1 hSΘ'
  have hargs' := RunsAsArgs.of_runTelRel_plain hRΘ'
    (Parameter.grades (ps.map (Parameter.scale r)))
    (fun _ _ h hu => by rw [Parameter.grades_of_getElem? h] at hu; exact hu) ts' heq' bs hbs
  have hlen : bs.length = ps.length := (RunsAsArgs.length hargs').trans (List.length_map _)
  refine ⟨hSΘ, hlen, fun RΘ hRΘ hus H' hH as hl hag => ?_⟩
  have heqΘ := (TelRel.eqSubst_iff_plain hd hΘ ts ts).1 hSΘ
  refine RunTelRel.of_runsAsArgs_plain hd hRΘ (Parameter.grades ps)
    (fun _ _ h hu => by rw [Parameter.grades_of_getElem? h]; exact hu) ts heqΘ as ?_
  have hpos : ∀ l, Parameter.grades ps l ∉ Mode.oneOne.erased →
      ∃ h : l < ps.length, ps[l].usage ∉ Mode.oneOne.erased := fun l hg => by
    by_cases hlc : l < ps.length
    · exact ⟨hlc, by rwa [Parameter.grades_of_getElem? (List.getElem?_eq_getElem hlc)] at hg⟩
    · have hz : Parameter.grades ps l = Grade.zero := by
        simp [Parameter.grades, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (Nat.le_of_not_lt hlc)]
      exact absurd ((hz ▸ (by decide : Grade.zero ∈ Mode.oneOne.erased))) hg
  refine RunsAsArgs.of_scale r ts ts' hts (RunsAsArgs.of_addrs (by rw [hl, hlen])
    (fun l hg => ?_) (RunsAsArgs.of_counted (g' := Parameter.grades ps) (fun l hg => ?_)
      (RunsAsArgs.mono hd hH hargs')))
  · obtain ⟨hlc, hu⟩ := hpos l hg
    exact hag l hlc fun h0 => hu ((Mode.erased_values.1 _).2 h0)
  · obtain ⟨hlc, hu⟩ := hpos l hg
    rw [Parameter.grades_of_getElem?
      (by rw [List.getElem?_map, List.getElem?_eq_getElem hlc]; rfl)]
    exact hus _ (List.getElem_mem hlc) hu

theorem Target.RunsTo.obs_args {R : RunRel} {t : Term 0 []} {m : Nat} {E : List Nat} {H : Heap}
    {O : Target m} (hO : O.RunsTo P R t E H) {ps : List Parameter} {i : Nat}
    {ψ : ResultOwnership Grade ps.length} {ς : Grade} {RΘ : RunFieldsRel}
    {Rb : Terms 0 [] → RunRel} {f : Term 0 (Scope.extend [] ps.length)}
    (hAbs : ∀ H a, R H t a → RunAbstractionRel P i ψ ς RΘ Rb f H a) (ts : Args 0 [] ps)
    {H' : Heap} (hH : H.Extends H') {πs : List Multiplicity} {bs : List Nat}
    (hlen : bs.length = ps.length) (hπs : πs.length = bs.length)
    (hrel : ∀ H'', H'.Extends H'' → ∀ as : List Nat, as.length = ps.length →
      (∀ l (h : l < ps.length), ps[l].usage.run ≠ .zero → as[l]? = bs[l]?) →
      RΘ H'' ts.terms as) :
    Target.RunsTo P (Rb ts.terms) (f.subst ts.toSubst)
      ((List.range' H'.length bs.length).reverse ++ E) (H'.bind πs bs)
      (.obs (O.rename (TargetRen.shift m (0 + ps.length))) i (ψ.map Grade.run) ς.run
        (Targets.ofVars (fun j => ps[j].usage.run) (fun j => ps[j].requirement.run)
          (Shape.argVar m ps.length))) := by
  intro m'' f' E'' hE'' ϖ₂ H₄ hH₄
  have hEy : ∀ x y, f' x = some y →
      E''[(y : Nat)]? = ((List.range' H'.length bs.length).reverse ++ E)[(x : Nat)]? :=
    fun x y h => by
      obtain ⟨y', hy', he⟩ := hE'' x
      rw [h] at hy'
      cases hy'
      exact he
  have hsome : ∀ x, (f' x).isSome := fun x => by
    obtain ⟨y, hy, -⟩ := hE'' x
    rw [hy]
    rfl
  let ys : Fin ps.length → Fin m'' := fun k => (f' (Shape.argVar m ps.length k)).get (hsome _)
  have hys : ∀ k, f' (Shape.argVar m ps.length k) = some (ys k) := fun _ =>
    (Option.some_get _).symm
  obtain ⟨a₀, H₅, tr₁, hev₁, hext₁, hR₀⟩ :=
    hO (fun x => (TargetRen.shift m (0 + ps.length) x).bind f') E''
    (fun x => by
      obtain ⟨y, hy, he⟩ := hE'' (x.addNat (0 + ps.length))
      refine ⟨y, hy, he.trans ?_⟩
      have e : ((x.addNat (0 + ps.length) : Fin _) : Nat) = (x : Nat) + bs.length := by
        rw [hlen]
        show (x : Nat) + (0 + ps.length) = _
        rw [Nat.zero_add]
      rw [e, List.getElem?_reverse_range'_append_right])
    ϖ₂ H₄ ((hH.trans (List.prefix_append _ _)).trans hH₄)
  have hcells : ∀ k : Fin ps.length, ps[k].usage.run ≠ .zero → ∃ c' π',
      E''[(ys k : Nat)]? = some c' ∧
        H₅[c']? = some (.cell π' (bs[(k : Nat)]'(by rw [hlen]; exact k.isLt))) := fun k _ => by
    have hk : (k : Nat) < bs.length := by rw [hlen]; exact k.isLt
    have hi : bs.reverse[ps.length - 1 - (k : Nat)]? = some bs[(k : Nat)] := by
      rw [List.getElem?_reverse (by rw [hlen]; omega),
        show bs.length - 1 - (ps.length - 1 - (k : Nat)) = k by omega,
        List.getElem?_eq_getElem hk]
    obtain ⟨c', π', hc', hc⟩ := (Heap.binds_bind H' hπs).reverse.getElem? hi
    refine ⟨c', π', ?_, Heap.Extends.getElem? (hH₄.trans hext₁) hc⟩
    rw [hEy _ _ (hys k)]
    show ((List.range' H'.length bs.length).reverse ++ E)[ps.length - 1 - (k : Nat)]? = _
    rw [List.getElem?_append_left (by simp; omega)]
    exact hc'
  obtain ⟨as₂, H₆, tr₂, hev₂, hext₂, hl₂, hk₂⟩ := Targets.evalAll_ofVars P ϖ₂ E''
    (fun j => ps[j].usage.run) (fun j => ps[j].requirement.run) ys H₅
    (fun k => bs[(k : Nat)]'(by rw [hlen]; exact k.isLt)) hcells
  have hRΘ₂ : RΘ H₆ ts.terms as₂ :=
    hrel H₆ ((List.prefix_append _ _).trans (hH₄.trans (hext₁.trans hext₂))) as₂ hl₂
      fun l hlc hu => by
        rw [hk₂ ⟨l, hlc⟩ hu, List.getElem?_eq_getElem (by rw [hlen]; exact hlc)]
  obtain ⟨w₃, H₇, tr₃, hobs, hRb⟩ := hAbs H₅ a₀ hR₀ H₆ hext₂ ts as₂ hRΘ₂ ϖ₂
  have hmul : List.ofFn (fun j : Fin ps.length => ps[j].usage.run) = ps.map (·.usage.run) :=
    List.ext_getElem (by simp) fun _ _ _ => by simp
  have hreq : List.ofFn (fun j : Fin ps.length => ps[j].requirement.run) =
      ps.map (·.requirement.run) :=
    List.ext_getElem (by simp) fun _ _ _ => by simp
  let Ms : Targets m'' := Targets.ofVars (fun j : Fin ps.length => ps[j].usage.run)
    (fun j : Fin ps.length => ps[j].requirement.run) ys
  have hobs' : EvalObs P ϖ₂ H₆ a₀ i (ψ.map Grade.run) ς.run Ms.multiplicities Ms.requirements as₂
      w₃ H₇ tr₃ := by
    rw [Targets.multiplicities_ofVars, Targets.requirements_ofVars, hmul, hreq]
    exact hobs
  have hev := Eval.obs hev₁ hev₂ hobs'
  refine ⟨w₃, H₇, tr₁ ++ (tr₂ ++ tr₃), ?_, Eval.extends hev, hRb⟩
  rw [Target.rename, Target.rename_rename, Targets.rename_ofVars f' _ _ _ ys hys]
  exact hev

/-! ## Nested Results of an Instance

The recursive result of a nested field runs at a type without position, at a type of the block, and
at an instance, whose arguments lifted have the shapes of their motives. -/

/-- The recursor is used at run time when `ρ` is not `0`, the hypothesis `hr`, since the lifting
scales the arguments of the destructors that it lifts by its grade, while the branches built read
them through the destructors lifted.
The shapes of the types of the block carry the factor `11ᵖ` and the ownerships of the motives that
`ρ₁` gives them, the hypothesis `hb`, so that the arguments lifted have the shapes of their motives,
at which the shape of the instance is that of the lifting of the result. -/
theorem NestedRunsAt.inst (hd : sig.Distinct) (hord : sig.LiftsInOrder)
    (hr : ρ ≠ .zero → v.recursion ∉ Mode.oneOne.erased)
    (hb : ρ₁.BlockShapes block)
    (hbn : ∀ E m, block E = some m → Shape.Motive.next m ≠ .self)
    {n : Nat} {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hI : decl.AsMany qs ls ps)
    {as : InstanceArgs 0 [] decl.scope}
    (hadm : decl.constraint hI.inst) (hrec : (T.body hI.inst).Plain decl.names)
    {ns : List (Nest Name)} {t : Term 0 []} {R : RunRel}
    (horacle : ∀ (d : Name) (p q ς : Grade) (ps₁ : List Parameter) (Ξ : Scope)
      (Θ : Telescope decl.levels Ξ ps₁) (B : Term decl.levels (Ξ.extend ps₁.length))
      (ψ : ResultOwnership Grade ps₁.length)
      (hpos : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ), p ∉ Mode.oneOne.erased →
      ∃ SΘ Rb i, sig.destructorCase D d = some i ∧
        TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain)
          ((Θ.substLevels hI.levelSubst).subst
            (hpos.obsSubstOf D qs ls ps as t)) SΘ ∧
        (ρ ≠ .zero → ∃ RΘ, RunTelRel sig ι P n (fun m _ => levelRel sig ι m) (fun _ => .plain)
          ((Θ.substLevels hI.levelSubst).subst
            (hpos.obsSubstOf D qs ls ps as t)) RΘ ∧
          ∀ H a, R H t a →
            RunAbstractionRel P i ψ ς RΘ Rb (t.observation D qs ls ps as d ps₁) H a) ∧
        ∀ ts : Args 0 [] ps₁, SΘ ts.terms ts.terms →
          NestedRunsAt sig ι P v ρ₁ φ block ρ ϱ Ns₀ E₀ Hb
            (B.nest (fun _ => none) (Nesting.liftN ps₁.length (hpos.nesting (Nesting.ofArgs ns))))
            ((B.substLevels hI.levelSubst).subst
              (Subst.append (hpos.obsSubstOf D qs ls ps as t) ts.toSubst))
            ((t.observation D qs ls ps as d ps₁).subst ts.toSubst) (Rb ts.terms)) :
    NestedRunsAt sig ι P v ρ₁ φ block ρ ϱ Ns₀ E₀ Hb (.inst ns) (.inst D qs ls ps as) t R := by
  intro e A' mA msO hres hL hsh hrun hval m g E hE H O hHb hO ϖ H₁ hH₁
  have hρ₁ : ∀ {a} (x : Var [] a), ρ₁.motive x = none := fun x => nomatch x
  have hid₁ : ∀ {a} (x : Var [] a), ρ₁.ren x = x := fun x => nomatch x
  obtain ⟨_, S, ms₁, Δ', as', nms, body, gs₁, rfl, has₁, hvn₁, hLm, hgs₁, hgt₁, -⟩ :=
    hres.inst_inv hd h
  have hDn : D ∈ decl.names := h.2.2 ▸ TypeDeclaration.codata_name_mem_names h.2.1
  obtain ⟨rfl, rfl⟩ := hL.inst_lifted hd h hρ₁ hI has₁
  have hqpL := hI.toAsMany.lifting v has₁.length_eq
  let declL := decl.lifting D S nms body
  let TL : CodataType declL.sorts declL.grades declL.levels declL.scope := decl.liftingType D S body
  have hTL : sig.HasCodataType (Lifting.name D S) declL TL := Signature.hasCodataType_lifting hLm
  have hIL : declL.AsMany (qs ++ [v.quality]) (ls ++ ms₁.map (·.level)) (v.grades ps ms₁) :=
    hI.lifted D nms body v has₁.length_eq
  have hTLmem : TL ∈ declL.codataTypes := hTL.2.1
  have hLf := hord.lifts h.1 hDn hLm
  let I' : Instance (decl.sorts + 1) (decl.liftingGrades S) := hqpL.inst
  have type_plain : ∀ T' ∈ decl.codataTypes, T'.name = D →
      (T'.body I'.lifted).Plain decl.names := fun T' hT' hn' => by
    cases eq_of_heq (hd.hasCodataType_unique ⟨h.1, hT', hn'⟩ h).2
    rw [hI.toAsMany.lifted_inst hqpL]
    exact hrec
  have hplainL : (TL.body I').Plain declL.names :=
    hLf.plain I' type_plain fun T' hT' hn' =>
      hord.plain h.1 hDn hLm T' hT' hn' _
        (by rw [hI.toAsMany.lifted_inst hqpL]; exact hadm)
  have hrs : ∀ {α : Type} (f : Name → α) (i : Nat),
      ((TL.body I').nestAt declL.names i).map f = .plain := fun f i => by
    rw [hplainL.nestAt i]
    rfl
  obtain ⟨ms', hms', hmsA⟩ := has₁.shapes (fun _ h => h)
    (hord.liftingsHaveShapes (md := .oneOne) (ax := Grade.run) hd sig [] rfl)
    (ν := Nesting.plain) (fun x => nomatch x) hb
  have hmsI := (InstanceArgs.shapes_split (ν := Nesting.plain) decl.varying as ns hvn₁
    (fun x hx => absurd rfl hx)).trans hms'
  have hne : S.zip ms' ≠ [] := fun h0 => by
    simp only [Term.shape, Nest.args, hmsI, h0] at hsh
    exact nomatch hsh
  rw [Term.shape_inst (fun _ h => by cases h) hmsI hne] at hsh
  obtain ⟨⟨σ, π⟩, hσ, rfl⟩ := Option.map_eq_some_iff.1 hsh
  let Ps := σ.branches ρ ϱ O (Ns₀.rename g)
  let H₂ : Heap := H₁ ++ [.corec m E Ps [] [] []]
  have hwH : H₂[H₁.length]? = some (.corec m E Ps [] [] []) := by simp [H₂]
  refine ⟨H₁.length, H₂, [], .corec .nil, List.prefix_append _ _, ?_⟩
  let L' := (ls ++ ms₁.map (·.level)).getFin (hI.length_lifted has₁.length_eq)
  let θ' : Subst 0 [] ((decl.uniformScope.lifted S).extend (decl.varying + 1)) :=
    (as'.withVarying ((as.varying decl.varying).snocVarying t)).toSubst
  generalize he : Term.corec v.recursion (Lifting.name D S) (qs ++ [v.quality])
    (ls ++ ms₁.map (·.level)) (v.grades ps ms₁) (as'.withVarying
      ((as.varying decl.varying).snocVarying t)) .nil
    (.cons (decl.varyingParams.length + 1) .nil [] .nil) gs₁ = e at hval ⊢
  let o' : Observations := e.observation (Lifting.name D S) (qs ++ [v.quality])
    (ls ++ ms₁.map (·.level)) (v.grades ps ms₁) (as'.withVarying
      ((as.varying decl.varying).snocVarying t))
  have hc' : e.CorecObservations (Lifting.name D S) o' :=
    ⟨_, _, _, _, _, _, _, _, _, he.symm, by subst he; rfl⟩
  have hwe : Computesι sig ι e e := Whnf.computes (he ▸ .corec ..)
  have hIA : Computesι sig ι
      (.inst (Lifting.name D S) (qs ++ [v.quality]) (ls ++ ms₁.map (·.level))
        (v.grades ps ms₁) (as'.withVarying ((as.varying decl.varying).snocVarying t)))
      (.inst (Lifting.name D S) (qs ++ [v.quality]) (ls ++ ms₁.map (·.level))
        (v.grades ps ms₁) (as'.withVarying ((as.varying decl.varying).snocVarying t))) :=
    (Whnf.inst ..).computes
  obtain ⟨vA, R', hcA, hR'⟩ := hrun
  cases Computesι.det hd hIA hcA
  refine ⟨_, hIA, ?_⟩
  cases hR' with
  | prop k b hk _ => exact .inl ⟨k, b, hk⟩
  | univ nR hU =>
    have hs : (declL.sort I').quality = .type := by
      cases levelRel_run_iff.1 hU with
      | data hc _ hv' => exact (hd.inst_data_codata hc hTL hv'.symm).elim
      | codata h' _ hv' hs' =>
        obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.codataInst_unique hTL h' hv'
        exact hs'
    have hnp : ¬ ComputesToProp sig ι
        (.inst (Lifting.name D S) (qs ++ [v.quality]) (ls ++ ms₁.map (·.level))
          (v.grades ps ms₁) (as'.withVarying
            ((as.varying decl.varying).snocVarying t))) := fun ⟨v', hv', k, b, hk⟩ => by
      cases Computesι.det hd hIA hv'
      exact RunUnivRel.not_prop hd (levelRel_run_iff.1 hU) (levelRel_prop_iff.1 hk)
    obtain ⟨nR', Er, Sr, hnR, hEr, hEA, hSr, hrespr, -, rfl⟩ :=
      HasRun.codata hd hTL hIL (.univ nR hU) hs
    subst hnR
    obtain ⟨vE, w₁, w₂, RE, hvE, hw₁, hw₂, hRE, hRw⟩ := hval.2.1 hnp
    cases Computesι.det hd hIA hvE
    cases Computesι.det hd hwe hw₁
    cases Computesι.det hd hwe hw₂
    obtain ⟨EE, -, hEE, hcases⟩ := HasEq.instCodata_inv hd hTL hIL hRE
    obtain ⟨-, SE, hSE, -, -, hmE, rfl⟩ :=
      hcases.resolve_right fun ⟨hsp, _⟩ => absurd (hs.symm.trans hsp) (by decide)
    obtain ⟨T₀, hT₀, -, o₁, o₂, hc₁, hc₂, hSo⟩ := Family.gfp_consistent hmE _ _ hEE _ hRw
    cases List.mem_singleton.1 hT₀
    obtain ⟨_, _, _, _, _, _, _, _, _, he₁, rfl⟩ := hc₁
    obtain ⟨_, _, _, _, _, _, _, _, _, he₂, rfl⟩ := hc₂
    obtain ⟨e₀, he₀⟩ : ∃ e₀, e₀ = e := ⟨e, rfl⟩
    subst he
    cases he₁
    cases he₂
    have hPos := DesRel.positions hd L' (TL.body I') (fun i => .inl (hrs _ i))
      (hSE _ Family.gfp_respects TL hTLmem _ hIL _ (hTL.2.2 ▸ hEE)) hSo
    let A₀ : Term 0 [] := .inst (Lifting.name D S) (qs ++ [v.quality]) (ls ++ ms₁.map (·.level))
      (v.grades ps ms₁) (as'.withVarying ((as.varying decl.varying).snocVarying t))
    let X : RunBlockFamily := fun N A' x =>
      N = Lifting.name D S ∧ Er N A₀ A' ∧ x.2.1 = e₀ ∧ x.2.2 = H₁.length ∧ H₂.Extends x.1
    have hXr : X.Respects Er := fun N A' A'' hA x => and_congr_right fun _ =>
      and_congr_left' ⟨fun h => (hEr.isPer N).trans h hA,
        fun h => (hEr.isPer N).trans h ((hEr.isPer N).symm hA)⟩
    refine .inr ⟨_, .univ nR hU, _, hwe, Family.gfp_greatest hXr
      (fun N A' _ x hX => ?_) ⟨rfl, hEA, he₀.symm, rfl, List.prefix_refl _⟩⟩
    obtain ⟨rfl, hAA', hx₁, hx₂, hHx⟩ := hX
    obtain ⟨Hx, vx, ax⟩ := x
    dsimp only at hx₁ hx₂ hHx
    subst hx₁ hx₂
    refine ⟨TL, hTLmem, hTL.2.2, o', he₀ ▸ hc', (hrespr X hXr TL hTLmem _ _ hAA' _ _ _).1
      (RunDesRel.of_positions hd L' (TL.body I') (fun i => .inl (hrs _ i))
        (hSr X hXr TL hTLmem _ hIL _ (hTL.2.2 ▸ hEA))
        (fun d p q ς ps Ξ Θ B ψ hpos _ SΘ hΘ ts us hts =>
          (hPos d p q ς ps Ξ Θ B ψ hpos SΘ hΘ ts us hts).1 (hrs _ _)) ?_
        fun _ _ _ _ _ _ _ _ _ _ _ h0 => nomatch h0.symm.trans (hrs _ _))⟩
    intro d' p' q' ς' ps₁' Ξ' Θ' B' ψ' hpos' _ i' SΘ' RΘ' hp'u hi' hΘ' hRΘ' H' hH' ts' bs hts'
      hfield ϖ'
    have hidx := hpos'.getElem?_index
    obtain ⟨p, q, ς, ps₁, Ξ, Θ, B, ψ, hpos, g₁, hg₁⟩ := hgs₁ _ d' hidx
    obtain ⟨mr, hps, hΘeq, hBL⟩ := TypeDeclaration.Lifts.observation (v := v) hd h hLf
      (ρ := ρ₁) hρ₁ hI has₁ (as.varying decl.varying) t hpos (hrec.pos hpos) hpos' o'
    subst hps
    have ht₁ : t.rename ρ₁.ren = t := Term.rename_id_of hid₁ t
    have hb₁ : (as.varying decl.varying).rename ρ₁.ren = as.varying decl.varying :=
      Args.rename_id_of hid₁ _
    rw (transparency := .default) [ht₁, hb₁, InstanceArgs.withVarying_split] at hΘeq hBL
    obtain ⟨σ₂, π₂, mS, rest, hσ₂, hmS, hp'g, hς', hps', hψ', hdrop, hfac⟩ :=
      hord.shapes_get hd h hLm has₁.nodup has₁.lt hI.toAsMany has₁.length_eq hmsA hpos hpos'
    rw [hrec.pos hpos, Term.shape_plain_block (fun _ => none)] at hmS
    have hmSn : mS.next.resumption = .none := by
      have hms'n := InstanceArgs.shapes_of_motives (P := fun m => m.next ≠ .self)
        (fun _ _ _ _ _ _ _ _ => nofun) hbn Nesting.motives_plain _ _ _ hms'
      have hn : mS.next ≠ .self := Term.shape_of_motives (P := fun m => m.next ≠ .self)
        (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ h => by cases h)
        (Nesting.motives_liftN _ (Nesting.motives_pos hpos (Nesting.motives_of_shapes _ hms'n)))
        _ B mS hmS
      cases hm : mS.next with
      | self => exact absurd hm hn
      | recursor _ | lifting _ => rfl
    rw [hσ] at hσ₂
    cases hσ₂
    have hiL : declL.codataCases[hpos'.index]? = some (0, TL, d') := by
      show (List.map (fun c => (0, TL, c)) TL.destructors ++ [])[hpos'.index]? = _
      rw [List.append_nil, List.getElem?_map, hidx]
      rfl
    obtain rfl : i' = hpos'.index :=
      Option.some.inj (hi'.symm.trans (hd.destructorCase_of_codataCases hLm hiL))
    have hpu : p ∉ Mode.oneOne.erased := fun hp₀ => hp'u ((Mode.erased_values.1 _).2
      (hp'g ▸ Lifting.resultGrade_run_eq_zero _ _ ((Mode.erased_values.1 _).1 hp₀)))
    have hprun : p'.run ≠ .zero := fun h0 => hp'u ((Mode.erased_values.1 p').2 h0)
    obtain ⟨SΘ, Rb, i, hi, hΘ, hRun, hNest⟩ := horacle d' p q ς ps₁ Ξ Θ B ψ hpos hpu
    rw [Telescope.rename_id_of hid₁] at hΘeq
    have hΘ'' : TelRel sig ι (declL.sortAt I' L').level.closedValue
        (fun m _ => levelRel sig ι m) .type (fun _ => .plain)
        (((Θ.substLevels hI.levelSubst).subst
          (hpos.obsSubstOf D qs ls ps as t)).scale
            (v.recursion * mr.factor)) SΘ' := hΘeq ▸ hΘ'
    have hRΘ'' : RunTelRel sig ι P (declL.sortAt I' L').level.closedValue
        (fun m _ => levelRel sig ι m) (fun _ => .plain)
        (((Θ.substLevels hI.levelSubst).subst
          (hpos.obsSubstOf D qs ls ps as t)).scale
            (v.recursion * mr.factor)) RΘ' := hΘeq ▸ hRΘ'
    obtain ⟨ts, hts⟩ := Args.exists_terms_map (Parameter.scale (v.recursion * mr.factor)) ps₁ ts'
    obtain ⟨hSΘ, hlen, hrel⟩ := RunTelRel.of_scale hd hΘ hΘ'' hRΘ'' ts ts' hts hts'
    have hSΘ' : SΘ' ts'.terms ts'.terms := RunTelRel.fieldsRel hd
      (levelRel_isPer_lt hd _)
      hRΘ' (fun _ => rfl) _ _ hΘ' (fun _ => rfl) H' ts'.terms bs hts'
    have hN := (hgt₁ _ d' p q ς ps₁ Ξ Θ B ψ g₁ hidx hpos
      (fun h => nomatch (hrec.pos hpos).symm.trans h) hg₁).lifting_closed hvn₁ t ts
    have hL'' := hBL.subst (Lifting.Substitutes.closedArgs ρ₁ ts)
    rw [Term.rename_id_of (Ren.liftN_id_of _ hid₁), Term.subst_append,
      Term.subst_toSubst_cast _ _ ts ts' hts, Term.subst_append,
      ← Nesting.ofArgs_eq_liftN_drop decl.varying ns hvn₁] at hL''
    have hshape := TypeDeclaration.Lifts.shape_result hd h hLf (ρ := ρ₁) hI has₁
      (as.varying decl.varying) t hms' hpos (hrec.pos hpos) hpos' ts (fun hA _ hν hbA =>
        (hA.shape_eq hd hord (md := .oneOne) (ax := Grade.run) hν hbA).imp fun _ h => h.1) hb
    rw [Term.subst_append, InstanceArgs.withVarying_split,
      ← Nesting.ofArgs_eq_liftN_drop decl.varying ns hvn₁,
      Shape.motives_eq_liftN decl.varying fun ⟨i, _⟩ hp => has₁.lt i (List.of_mem_zip hp).1]
      at hshape
    let w₁ := (g₁.subst (Subst.liftN ps₁.length
      ((as.varying decl.varying).snocVarying t).toSubst)).subst ts.toSubst
    obtain ⟨vB, FB, RB, hvB, hFB, hRB⟩ := hfield
    have hred : ∀ w, Computesι sig ι ((o' d' _).subst ts'.toSubst) w ↔
        Computesι sig ι w₁ w := fun w => by
      rw [Term.observation_subst_args, ← hts]
      exact Computesι.red_iff hd (Red.beta_state hTL hIL hiL hpos' (hplainL.resultNest _)
        (hpos'.resultSort (hd.destructors_nodup hTL)) ((hLf.pos_quality I' hpos').trans hs) hg₁
        ((as.varying decl.varying).snocVarying t) (InstanceArgs.varyingTerms_withVarying _ _) ts
        (by rw [hts]; exact ⟨_, Term.instantiateTerms_terms _ ts'⟩))
    have hvalI := FieldRel.validEqTerm hd hFB hvB ((hFB.congr_computes (.inr ⟨hred, hred⟩)).1
      ((hPos d' p' q' ς' _ Ξ' Θ' B' ψ' hpos' SΘ' hΘ' ts' ts' hSΘ').1 (hrs _ _) vB FB hvB hFB))
    obtain ⟨R'', hR''⟩ := hRB.hasRun
    have hP := Shape.branches_get ρ ϱ O (Ns₀.rename g) hpos'.index σ hdrop
    let c := ps₁.length
    let O' : Target (m + (0 + c)) :=
      .obs (O.rename (TargetRen.shift m (0 + c))) ((sig.destructorCase D d').getD 0)
        (ψ.map Grade.run) ς.run
        (Targets.ofVars (fun j => ps₁[j].usage.run) (fun j => ps₁[j].requirement.run)
          (Shape.argVar m c))
    let g' : TargetRen (m + (0 + c)) m₀ := fun x => (g x).bind (TargetRen.shift m (0 + c))
    let πs' : Fin c → Multiplicity := fun j =>
      ((Mode.oneOne ⊙ p').grade * (ps₁[j].scale (v.recursion * mS.factor)).usage).run
    let Hd := H'.bind ((List.ofFn (Fin.elim0 : Fin 0 → Multiplicity) ++ List.ofFn πs').map
      (ϖ' * ·)) ([] ++ bs)
    let E' := (List.range' H'.length ([] ++ bs).length).reverse ++ E
    have hlen' : ([] ++ bs).length = c := hlen
    have hE' : ∀ x : Fin m₀, ∃ y : Fin (m + (0 + c)), g' x = some y ∧
        E'[(y : Nat)]? = E₀[(x : Nat)]? := fun x => by
      obtain ⟨y, hy, he⟩ := hE x
      refine ⟨y.addNat (0 + c), by simp only [g', hy]; rfl, ?_⟩
      have e : ((y.addNat (0 + c) : Fin _) : Nat) = (y : Nat) + ([] ++ bs).length := by
        rw [hlen']
        show (y : Nat) + (0 + c) = _
        rw [Nat.zero_add]
      rw [e, List.getElem?_reverse_range'_append_right]
      exact he
    have hO' : ρ ≠ .zero → mS.factor.run ≠ .zero →
        O'.RunsTo P (Rb ts.terms)
          ((t.observation D qs ls ps as d' ps₁).subst ts.toSubst) E' Hd := by
      intro hρ hmf
      obtain ⟨RΘ, hRΘ, hAbs⟩ := hRun hρ
      have shape_factor_used : π.run ≠ .zero := fun h0 => by
        rcases Multiplicity.modality.zero.mul_eq_zero _ _ (hfac h0) with h1 | h1
        · exact hprun h1
        · exact hmf h1
      have hr' : v.recursion * mS.factor ∉ Mode.oneOne.erased :=
        fun h => hmf ((Mode.erased_values.1 _).1 ((Mode.erasesUncounted .oneOne).mul _ _ (hr hρ) h))
      have hus : ∀ p ∈ ps₁, p.usage ∉ Mode.oneOne.erased →
          (p.scale (v.recursion * mr.factor)).usage ∉ Mode.oneOne.erased := fun p hp hu => by
        rw [List.map_inj_left.1 hps' p hp]
        exact fun h => hu ((Mode.erasesUncounted .oneOne).mul _ _ hr' h)
      have hcase : (sig.destructorCase D d').getD 0 = i := by rw [hi]; rfl
      intro m'' f' E'' hE''
      exact Target.RunsTo.obs_args (i := (sig.destructorCase D d').getD 0)
        (πs := (List.ofFn (Fin.elim0 : Fin 0 → Multiplicity) ++ List.ofFn πs').map (ϖ' * ·))
        (hO hρ shape_factor_used) (by rw [hcase]; exact hAbs) ts
        (hH₁.trans ((List.prefix_append _ _).trans (hHx.trans hH'))) hlen (by simp [hlen]; rfl)
        (hrel RΘ hRΘ hus) f' E'' hE''
    obtain ⟨w'', H₃, tr, hev, hext, hrunI⟩ := hNest ts hSΘ w₁ _ mr mS hN hL''
      (hshape.trans hmS) ⟨vB, R'', hvB, hR''⟩ hvalI g' E' hE' Hd O'
      (hHb.trans (hH₁.trans ((List.prefix_append _ _).trans ((hHx.trans hH').trans
        (List.prefix_append _ _))))) hO' ϖ' Hd (List.prefix_refl _)
    have hbody : (if p'.run = .zero then (.erased : Target (m + (0 + c))) else
        mS.next.body ρ ϱ O' ((Ns₀.rename g).rename (TargetRen.shift m (0 + c)))) =
        mS.next.body ρ ϱ O' (Ns₀.rename g') := by
      simp only [hprun, ↓reduceIte]
      rw [TargetBranches.rename_rename]
    refine ⟨w'', H₃, tr, .beta (Heap.Extends.getElem? (hHx.trans hH') hwH) hP rfl hlen
      (fun j => j.elim0) (fun j => ?_) (fun j => j.elim0) (fun j => ?_)
      (congrArg (fun x : Σ c, ResultOwnership Grade c =>
        (⟨x.1, x.2.map Grade.run⟩ : Σ c, ResultOwnership Multiplicity c)) hψ')
      (hς' ▸ Multiplicity.le_refl' _) (hbody ▸ hev) (hmSn ▸ .none),
      (RunsAs.congr_computes hred).2 hrunI⟩
    · refine ⟨_, ?_, Multiplicity.le_refl' _⟩
      simp only [hps', List.map_map, List.getElem?_map, Mode.grade_odot_of_not_erased p' hp'u,
        Grade.modality.semiring.one_mul, List.getElem?_eq_getElem j.isLt]
      rfl
    · refine ⟨_, ?_, Multiplicity.le_refl' _⟩
      simp only [hps', List.map_map, List.getElem?_map, List.getElem?_eq_getElem j.isLt]
      rfl

theorem NestedRunsAt.plain (A t : Term 0 []) (R : RunRel) :
    NestedRunsAt sig ι P v ρ₁ φ block ρ ϱ Ns₀ E₀ Hb .plain A t R :=
  fun _ _ _ _ _ hL => (hL.not_avoidsLifted rfl fun x _ => nomatch x).elim

/-- An instance of a data type, whose nesting is that of an instance, has no recursive result. -/
theorem NestedRunsAt.data (hd : sig.Distinct) {decl : TypeDeclaration} {D : Name}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} (h : sig.HasDataType D decl T)
    {qs : List Quality} {ls : List (Level 0)} {ps : List Grade} {as : InstanceArgs 0 [] decl.scope}
    {ns : List (Nest Name)} (t : Term 0 []) (R : RunRel) :
    NestedRunsAt sig ι P v ρ₁ φ block ρ ϱ Ns₀ E₀ Hb (.inst ns) (.inst D qs ls ps as) t R := by
  intro _ _ _ _ he
  generalize hA : Term.inst D qs ls ps as = A at he
  cases he with
  | inst h' => exact (hd.inst_data_codata h h' hA).elim

theorem NestedRunsAt.direct {D : Name} {x : RunNestLeaf}
    {EI : IndexRel (Term 0 [])} (hx : RunResultLeaf sig ι P v ρ₁ φ block ρ ϱ Ns₀ E₀ Hb EI D x)
    {A t : Term 0 []} (hA : EI D A A) (ht : ValidTerm₀ sig ι t A) :
    NestedRunsAt sig ι P v ρ₁ φ block ρ ϱ Ns₀ E₀ Hb (.direct D) A t (x A) :=
  hx A hA t ht

/-! ## Destructors That Do Not Read the Computation

The relation of a destructor at run time relates an address to a body that computes as a body that
it relates to this address, when the relations of its results do not read the computation. -/

theorem RunAbstractionRel.congr_computes {ps : List Parameter} {i : Nat}
    {ψ : ResultOwnership Grade ps.length} {ς : Grade} {RΘ : RunFieldsRel}
    {Rb : Terms 0 [] → RunRel} {f g : Term 0 (Scope.extend [] ps.length)} {H : Heap} {a : Nat}
    (hRb : ∀ H' (ts : Args 0 [] ps) bs, RΘ H' ts.terms bs → RunLeafCongr sig ι (Rb ts.terms))
    (hfg : ∀ τ w, Computesι sig ι (f.subst τ) w ↔ Computesι sig ι (g.subst τ) w)
    (h : RunAbstractionRel P i ψ ς RΘ Rb g H a) : RunAbstractionRel P i ψ ς RΘ Rb f H a :=
  fun H' hH ts bs hts ϖ =>
    let ⟨w, H'', tr, hev, hR⟩ := h H' hH ts bs hts ϖ
    ⟨w, H'', tr, hev, (hRb H' ts bs hts H'' _ _ w fun u => hfg ts.toSubst u).2 hR⟩

/-- The relation of run time of an abstraction holds of any abstraction whose observation evaluates
as that of another, when the relation of its result does not read the terms. -/
theorem RunAbstractionRel.of_irrelevant {ps : List Parameter} {i : Nat}
    {ψ : ResultOwnership Grade ps.length} {ς : Grade} {RΘ : RunFieldsRel}
    {Rb : Terms 0 [] → RunRel} {f g : Term 0 (Scope.extend [] ps.length)} {H : Heap} {a : Nat}
    (hRb : ∀ H' (ts : Args 0 [] ps) bs, RΘ H' ts.terms bs →
      ∀ H'' t t' w, Rb ts.terms H'' t w → Rb ts.terms H'' t' w)
    (h : RunAbstractionRel P i ψ ς RΘ Rb g H a) : RunAbstractionRel P i ψ ς RΘ Rb f H a :=
  fun H' hH ts bs hts ϖ =>
    let ⟨w, H'', tr, hev, hw⟩ := h H' hH ts bs hts ϖ
    ⟨w, H'', tr, hev, hRb H' ts bs hts _ _ _ _ hw⟩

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

/-- The relation of run time of a type at a nesting with a position, whose relations at its
positions relate terms of types only, does not read the terms when the type computes to a
proposition. -/
theorem RunNestRel.irrelevant_of_prop (hd : sig.Distinct) {n : Nat} {τ : Nest RunNestLeaf}
    {A : Term 0 []} {R : RunRel} (hR : RunNestRel sig ι P n (fun m _ => levelRel sig ι m) τ A R)
    (hτ : τ ≠ .plain)
    (hτq : Nest.All (RunLeafOfTypes sig ι) τ)
    (hA : ∃ v, Computesι sig ι A v ∧ ∃ k, v.IsTypeOfSort sig .prop k) :
    ∀ H t t' a, R H t a → R H t' a := by
  obtain ⟨v, hv, k, hk⟩ := hA
  cases hR with
  | plain => exact absurd rfl hτ
  | direct =>
    cases hτq with
    | direct hT =>
      intro H t _ a hY
      obtain ⟨_, hk'⟩ := hT _ H t a hY v hv
      exact nomatch (hk.unique hd hk').1
  | codata h hI hA _ hκ =>
    subst hA
    cases Computesι.det hd (Whnf.inst ..).computes hv
    have hq := (hk.unique hd
      (.inst h.1 (h.2.2 ▸ TypeDeclaration.codata_name_mem_names h.2.1) hI rfl)).1
    rw [hκ] at hq
    exact nomatch hq
  | data h hI hA _ hκ =>
    subst hA
    cases Computesι.det hd (Whnf.inst ..).computes hv
    have hq := (hk.unique hd
      (.inst h.1 (h.2.2 ▸ TypeDeclaration.name_mem_names h.2.1) hI rfl)).1
    rw [hκ] at hq
    exact nomatch hq
  | codataProp | dataProp => exact fun _ _ _ _ _ => trivial

end

/-! ## Observations of a Term of an Instance

A term of an instance of a codata type that has a meaning gives its observations the relation of the
destructors that the meaning reads. -/

section

variable {sig : Signature} {ι : Interpretation}

theorem ValidTerm₀.desRel (hd : sig.Distinct) {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hI : decl.AsMany qs ls ps)
    {as : InstanceArgs 0 [] decl.scope}
    (hκ : (decl.sort hI.inst).quality = .type)
    (hrec : (T.body hI.inst).Plain decl.names)
    {t : Term 0 []} (ht : ValidTerm₀ sig ι t (.inst D qs ls ps as)) :
    ∃ (rs : Nat → Nest NestLeaf) (SE : ObsRel), (∀ i, rs i = .plain) ∧
      DesRel sig ι hI.sort.level.closedValue
        (fun m _ => levelRel sig ι m) .type rs
        ((T.body hI.inst).substLevels hI.levelSubst) as.toSubst SE ∧
      SE (t.observation D qs ls ps as) (t.observation D qs ls ps as) := by
  have hinst : Computesι sig ι (.inst D qs ls ps as) (.inst D qs ls ps as) :=
    (Whnf.inst ..).computes
  obtain ⟨hdecl, hT, rfl⟩ := id h
  obtain ⟨-, v₀, -, R₀, hv₀, -, hR₀, -, -⟩ := ht.1
  cases Computesι.det hd hinst hv₀
  have hnp : ¬ ComputesToProp sig ι (.inst T.name qs ls ps as) := fun ⟨_, hA', _, _, hk⟩ => by
    cases Computesι.det hd hinst hA'
    cases levelRel_prop_iff.1 hk with
    | data hc _ hv' => exact (hd.inst_data_codata hc h hv'.symm).elim
    | codata h' _ hv' hs' =>
      obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.codataInst_unique h h' hv'
      exact nomatch hκ.symm.trans hs'
  obtain ⟨E, -, hEA, hcases⟩ := HasEq.instCodata_inv hd h hI hR₀
  obtain ⟨-, Se, hSe, -, -, hm, rfl⟩ :=
    hcases.resolve_right fun ⟨hs', _⟩ => nomatch hκ.symm.trans hs'
  obtain ⟨v₁, w₁, w₂, R', hv₁, hw₁, hw₂, hR', hrel⟩ := ht.2.1 hnp
  cases Computesι.det hd hinst hv₁
  cases Computesι.det hd hw₁ hw₂
  have hrel' := (HasEq.unique hd hR' hR₀ w₁ w₁).1 hrel
  obtain ⟨o₁, o₂, hc₁, hc₂, ho⟩ := CodataType.blockRel_unfold hm
    (TypeDeclaration.codataTypes_nodup (hd.nodup hdecl)) hT hEA hrel'
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩ := hc₁
  obtain ⟨_, _, _, _, _, _, _, _, _, he, rfl⟩ := hc₂
  cases he
  have hrs : ∀ i, ((T.body hI.inst).nestAt decl.names i).map
      (BlockFamily.leaf sig ι (Family.gfp E (CodataType.blockStep decl.codataTypes Se))) =
        .plain := fun i => by
    rw [hrec.nestAt i]
    rfl
  have hDes := hSe _ (Family.gfp_respects (F := CodataType.blockStep decl.codataTypes Se)) T hT
    ls hI as hEA
  rcases ObsEquiv.of_computes (s := .type) hd h hI.toAsMany hI.levelSubst (ls := ls) (as := as) hw₁
    ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩ with hf | hf
  · exact nomatch hf
  have hf' : ObsEquiv sig ι .type ((T.body hI.inst).substLevels hI.levelSubst) _
      (t.observation T.name qs ls ps as) :=
    .inr fun hpos hq τ w => (hf hpos hq τ w).symm
  refine ⟨_, _, hrs, hDes, DesRel.obsEquiv hd (κ := ⟨.type, .zero⟩) (names := [])
    (E := fun _ _ _ => True) (Pos := fun _ _ _ => True) (rs' := fun _ => .plain)
    (nested := fun _ => false) (.inr rfl) (fun _ h => nomatch h) (.inl hrs)
    (fun i Y hi => by rw [hrs i] at hi; cases hi) hDes ho hf' hf'⟩

end

/-! ## Nested Results at Run Time

The recursive result of a nested field runs at every nesting, by induction on the graph of the
nestings of run time. -/

section

variable {sig : Signature} {ι : Interpretation} {P : Program} {v : Lifting.Variables}
  {ρ₁ : Lifting 0 [] []} {nv : Nat} {φ : ResultFamily nv} {block : Name → Option Shape.Motive}
  {ρ ϱ : Multiplicity} {m₀ : Nat} {Ns₀ : TargetBranches m₀} {E₀ : List Nat} {Hb : Heap}
  {EI : IndexRel (Term 0 [])}

theorem NestedRunsAt.levelEquiv (hd : sig.Distinct) {ν : Nest Name} {A A₂ t : Term 0 []}
    {Q : RunRel} (h : NestedRunsAt sig ι P v ρ₁ φ block ρ ϱ Ns₀ E₀ Hb ν A t Q)
    (hA : Term.LevelEquiv A A₂) : NestedRunsAt sig ι P v ρ₁ φ block ρ ϱ Ns₀ E₀ Hb ν A₂ t Q := by
  intro e₂ A₂' mr₂ ms hres₂ hL₂ hsh₂ hrun hval m g E hE H O hHb hO ϖ H₁ hH₁
  have hρ₁ : ∀ {a} (x : Var [] a), ρ₁.motive x = none := fun x => nomatch x
  obtain ⟨e, hres, he⟩ := hres₂.levelEquiv hd (Lifting.LevelEquiv.refl _) hρ₁
    (fun _ => Term.LevelEquiv.refl _) hA.symm (Term.LevelEquiv.refl t)
  obtain ⟨A', mr, hL, hA', -⟩ := hL₂.levelEquiv (Lifting.LevelEquiv.refl _) hρ₁
    (Term.LevelEquiv.refl t) hA.symm
  have hsh := (Term.LevelEquiv.shape v _ block Nesting.plain ν hA).trans hsh₂
  have hrun' : ∃ vA R', Computesι sig ι A' vA ∧ HasRun sig ι P vA R' := by
    obtain ⟨vA, R', hc, hR⟩ := hrun
    obtain ⟨v', hc', hv⟩ := Computes.levelEquiv hd.interpret hc hA'
    exact ⟨v', R', hc', hR.levelEquiv hd hv⟩
  obtain ⟨w, H₂, tr, hev, hext, hruns⟩ := h e A' mr ms hres hL hsh hrun'
    (ValidEqTerm₀.levelEquiv hval he he hA') g E hE H O hHb hO ϖ H₁ hH₁
  exact ⟨w, H₂, tr, hev, hext,
      RunsAs.levelEquiv hd hA'.symm (RunsAs.term_levelEquiv hd he.symm hruns)⟩

mutual

theorem RunNestRel.nestedRuns (hd : sig.Distinct) (hord : sig.LiftsInOrder)
    (hr : v.recursion ∉ Mode.oneOne.erased)
    (hb : ρ₁.BlockShapes block)
    (hbn : ∀ E m, block E = some m → Shape.Motive.next m ≠ .self)
    (hprop : sig.ErasesPropDestructors)
    {n : Nat} {τ : Nest RunNestLeaf} {A : Term 0 []} {R : RunRel} :
    RunNestRel sig ι P n (fun m _ => levelRel sig ι m) τ A R →
      Nest.All (fun Y => ∀ B, RunLeafCongr sig ι (Y B)) τ →
      Nest.All (RunLeafOfTypes sig ι) τ → Nest.All Term.LevelInvariant τ →
      ∀ {ν : Nest Name}, Nest.Rel (RunResultLeaf sig ι P v ρ₁ φ block ρ ϱ Ns₀ E₀ Hb EI) ν τ →
      NestPos sig ι EI false ν ν A A →
      ∀ t, ValidTerm₀ sig ι t A → NestedRunsAt sig ι P v ρ₁ φ block ρ ϱ Ns₀ E₀ Hb ν A t R
  | .plain _ _, _, _, _, _, hν, _, _, _ => by
    cases hν with
    | plain => exact NestedRunsAt.plain _ _ _
  | .direct (Y := Y), _, _, _, _, hν, hP, _, ht => by
    cases hν with
    | direct hx =>
      cases hP with
      | direct hA => exact NestedRunsAt.direct hx hA ht
  | .codata (decl := decl) (T := T) (qs := qs) (ls := ls) (ps := ps) (as := as) h hI hA hadm hκ _
      Eb _ hA₀ Sb hSb _ _ hm, hτ, hτq, hτl, _, hν, hP, t, ht => by
    subst hA
    cases hν with
    | inst hνs =>
      obtain ⟨_, _, _, ⟨⟩, -, hrec, hSP⟩ := hP.inst_inv hd h hI
      obtain ⟨hdecl, hT, rfl⟩ := id h
      cases hτ with
      | inst hτs =>
        cases hτq with
        | inst hτqs =>
        cases hτl with
        | inst hτls =>
        obtain ⟨_, _, hrs, hDes, hSf⟩ := ValidTerm₀.desRel hd h hI hκ hrec ht
        refine NestedRunsAt.inst (n := n) hd hord (fun _ => hr) hb hbn h hI hadm hrec
          fun d p q ς ps₁ Ξ Θ B ψ hpos hpu => ?_
        obtain ⟨SΘ, RΘ, Rb, i, hi, hΘ, hRΘ, hAbs, hN⟩ := RunNestDesRel.nestedRuns hd hord hr
          hb hbn hprop (hpos.substLevels hI.levelSubst)
          (hSb (Family.gfp Eb (CodataType.runBlockStep decl.codataTypes Sb)) Family.gfp_respects
            T hT ls hI as hA₀)
          ((Destructors.Plain.substLevels _ hrec).nestInAt_marks _ _)
          (Nesting.ofArgs_rel₃ hτs) (Nesting.ofArgs_rel₃ hτqs) (Nesting.ofArgs_rel₃ hτls)
          (Nesting.ofArgs_rel₃ hνs)
          hSP
          hrs hDes hSf hpu
          (funext fun _ => funext fun x => (hpos.obsSubst_posSubstLevels _ _ _ x).symm)
          (hpos.nest_substLevels _ _)
        exact ⟨SΘ, Rb, i, hi, hΘ, fun _ => ⟨RΘ, hRΘ, fun H a ⟨_, hu, hw⟩ =>
            have ⟨o, hco, hSo⟩ := CodataType.runBlockRel_unfold hm
              (TypeDeclaration.codataTypes_nodup (hd.nodup hdecl)) hT hA₀ hw
            hAbs H o a (ObsEquiv.of_computes hd h hI.toAsMany _ hu hco) hSo⟩, hN⟩
  | .codataProp h hI hA hadm hκ _, _, _, _, _, hν, hP, _, _ => by
    subst hA
    cases hν with
    | inst _ =>
      obtain ⟨_, _, _, ⟨⟩, -, hrec, -⟩ := hP.inst_inv hd h hI
      exact NestedRunsAt.inst (n := n) hd hord (fun _ => hr) hb hbn h hI hadm hrec
        fun _ _ _ _ _ _ _ _ _ hpos hpu => absurd (hprop h hI.toAsMany hadm hκ hpos) hpu
  | .data h _ hA .., _, _, _, _, hν, _, _, _
  | .dataProp h _ hA .., _, _, _, _, hν, _, _, _ => by
    subst hA
    cases hν with
    | inst _ => exact NestedRunsAt.data hd h _ _
termination_by structural h _ _ _ _ _ _ _ => h

theorem RunNestDesRel.nestedRuns (hd : sig.Distinct) (hord : sig.LiftsInOrder)
    (hr : v.recursion ∉ Mode.oneOne.erased)
    (hb : ρ₁.BlockShapes block)
    (hbn : ∀ E m, block E = some m → Shape.Motive.next m ≠ .self)
    (hprop : sig.ErasesPropDestructors)
    {mark : Name → Option RunNestLeaf} {Pb : Name → Term 0 [] → Term 0 [] → Prop}
    {n : Nat} {D : Name} {d : Name} {p q ς : Grade} {ps : List Parameter} :
    {Γ : Scope} → {nms : List Name} → {ds : Destructors 0 Γ nms} → {Ξ : Scope} →
      {Θ : Telescope 0 Ξ ps} → {B : Term 0 (Ξ.extend ps.length)} →
      {ψ : ResultOwnership Grade ps.length} → (hpos : ds.Pos d p q ς Ξ Θ B ψ) →
      {ν' : Nesting RunNestLeaf Γ} → {θ : Subst 0 [] Γ} → {S : RunObsRel} →
      RunNestDesRel sig ι P n (fun m _ => levelRel sig ι m) D mark @ν' ds @θ S →
      (∀ i, ds.nestInAt mark @ν' i = ds.nestInAt (fun _ => none) @ν' i) →
      Nesting.All (fun Y => ∀ B, RunLeafCongr sig ι (Y B)) @ν' →
      Nesting.All (RunLeafOfTypes sig ι) @ν' → Nesting.All Term.LevelInvariant @ν' →
      {ν : Nesting Name Γ} →
      Nesting.Rel (RunResultLeaf sig ι P v ρ₁ φ block ρ ϱ Ns₀ E₀ Hb EI) @ν @ν' →
      NestDesPos sig ι EI Pb (fun _ => none) (fun _ => none) @ν @ν ds @θ @θ → {nE : Nat} →
        {rs : Nat → Nest NestLeaf} →
        (∀ i, rs i = .plain) → {SE : ObsRel} →
      DesRel sig ι nE (fun m _ => levelRel sig ι m) .type rs ds @θ SE →
      {f : Observations} → SE f f → p ∉ Mode.oneOne.erased →
      ∀ {σ : (e : Scope.Entry) → Var Ξ e → Term 0 (Scope.extend [] e.params.length)},
      (σ = fun _ x => hpos.obsSubst f θ x) → ∀ {νB : Nest Name},
      νB = B.nest (fun _ => none) (Nesting.liftN ps.length (hpos.nesting @ν)) →
      ∃ SΘ RΘ Rb i, sig.destructorCase D d = some i ∧
        TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain)
          (Θ.subst fun {e} x => σ e x) SΘ ∧
        RunTelRel sig ι P n (fun m _ => levelRel sig ι m) (fun _ => .plain)
          (Θ.subst fun {e} x => σ e x) RΘ ∧
        (∀ H o a, ObsEquiv sig ι .type ds f o → S H o a →
          RunAbstractionRel P i ψ ς RΘ Rb (f d ps) H a) ∧
        ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms →
          NestedRunsAt sig ι P v ρ₁ φ block ρ ϱ Ns₀ E₀ Hb νB
            (B.subst (Subst.append (fun {e} x => σ e x) ts.toSubst)) ((f d ps).subst ts.toSubst)
            (Rb ts.terms)
  | _, _, _, _, _, B, _, .here, _, _, _,
      .cons (SΘ := SΘ) (RΘ := RΘ) (i := i) (κ := κ) hi hν hΘ hRΘ _ R hF hR _ _ _ _, hm, _, _, _,
      _, hRel, _,
      _, _, _, _, _, f, _, hpu, _, hσ, _, hνB => by
    subst hσ hνB
    have htt : ∀ H' (ts : Args 0 [] ps) bs, RΘ H' ts.terms bs → SΘ ts.terms ts.terms :=
      fun H' ts bs hts => RunTelRel.fieldsRel hd (levelRel_isPer_lt hd _) hRΘ (fun _ => rfl) _ _
        hΘ (fun _ => rfl) H' ts.terms bs hts
    refine ⟨SΘ, RΘ, R, i, hi, hΘ, hRΘ, fun H o a ho hSo => ?_, fun ts _ => ?_⟩
    · cases hq : κ.quality with
      | prop =>
        refine RunAbstractionRel.of_irrelevant (fun H' ts bs hts => ?_) (hSo.2.1 hpu)
        cases hF ts (htt H' ts bs hts) with
        | plain hA hF' =>
          cases hR ts (htt H' ts bs hts) with
          | plain hA' hR' =>
            cases Computesι.det hd hA hA'
            exact fun _ _ _ _ _ => hR'.true_of_isProp hd (hF'.isProp hq) _ _ _
      | type =>
        refine RunAbstractionRel.congr_computes (fun H' ts bs hts =>
          RunNestRel.congr_computes (hR ts (htt H' ts bs hts)) .plain) (fun τ w => ?_)
          (hSo.2.1 hpu)
        rcases ho with ho | ho
        · exact nomatch ho
        · exact ho .here hq τ w
    · simp only [Destructors.Pos.nesting]
      rw [((Term.nest_rel_of_nest_eq (Nesting.liftN_rel₃ ps.length hRel) B (hm 0)).eq_plain.1.1
        hν)]
      exact NestedRunsAt.plain _ _ _
  | _, _, _, _, _, B, _, .here, _, _, _,
      .nested (SΘ := SΘ) (RΘ := RΘ) (i := i) (κ := κ) hi hνp hΘ hRΘ R hR _ _ _, hm, hAll, hAllq,
      hAllL, _, hRel, hP, nE, _, hrs, _, hE, f, hSf, hpu, _, hσ, _, hνB => by
    subst hσ hνB
    have h0 := hm 0
    dsimp only [Destructors.nestInAt] at h0
    have hAllB := Term.nest_all (p := fun Y : RunNestLeaf => ∀ B, RunLeafCongr sig ι (Y B))
      (mark := fun _ => none) (fun _ _ h => nomatch h) (Nesting.liftN_rel₃ ps.length hAll) B
    have hAllqB := Term.nest_all (p := RunLeafOfTypes sig ι)
      (mark := fun _ => none) (fun _ _ h => nomatch h) (Nesting.liftN_rel₃ ps.length hAllq) B
    have hAllLB := Term.nest_all (p := Term.LevelInvariant)
      (mark := fun _ => none) (fun _ _ h => nomatch h) (Nesting.liftN_rel₃ ps.length hAllL) B
    rw [← h0] at hAllB hAllqB hAllLB
    refine DesRel.cons_inv hE (hrs 0) (fun _ hΘE _ hBE hFE _ _ _ _ _ hκBE hSf => ?_) hSf
    have htE : ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms → _ := fun ts hts =>
      (TelRel.unique hd (levelRel_isPer_lt hd _) (TelRel.levelLe (Nat.le_max_left n nE) hΘ) _ _
        (TelRel.levelLe (Nat.le_max_right n nE) hΘE) _ _).1 hts
    have htt : ∀ H' (ts : Args 0 [] ps) bs, RΘ H' ts.terms bs → SΘ ts.terms ts.terms :=
      fun H' ts bs hts => RunTelRel.fieldsRel hd (levelRel_isPer_lt hd _) hRΘ (fun _ => rfl) _ _
        hΘ (fun _ => rfl) H' ts.terms bs hts
    refine ⟨SΘ, RΘ, R, i, hi, hΘ, hRΘ, fun H o a ho hSo => ?_, fun ts hts => ?_⟩
    · cases hq : κ.quality with
      | prop =>
        refine RunAbstractionRel.of_irrelevant (fun H' ts bs hts => ?_) (hSo.1 hpu)
        obtain ⟨vB, hvB⟩ := hBE ts (htE ts (htt H' ts bs hts))
        exact (hR ts (htt H' ts bs hts)).irrelevant_of_prop hd hνp hAllqB
          ⟨vB, hvB, hq ▸ hκBE ts (htE ts (htt H' ts bs hts)) vB hvB⟩
      | type =>
        refine RunAbstractionRel.congr_computes (fun H' ts bs hts =>
          RunNestRel.congr_computes (hR ts (htt H' ts bs hts)) hAllB) (fun τ w => ?_) (hSo.1 hpu)
        rcases ho with ho | ho
        · exact nomatch ho
        · exact ho .here hq τ w
    · obtain ⟨vB, hvB⟩ := hBE ts (htE ts hts)
      have hRelB := Term.nest_rel_of_nest_eq (Nesting.liftN_rel₃ ps.length hRel) B h0
      refine RunNestRel.nestedRuns hd hord hr hb hbn hprop (hR ts hts) hAllB hAllqB hAllLB
        hRelB ?_ _
        (FieldRel.validEqTerm hd (hFE ts (htE ts hts) vB hvB) hvB (hSf.1 ts ts (htE ts hts)))
      cases hP with
      | cons hν₁ _ _ => exact absurd (hRelB.plain_of_plain hν₁) hνp
      | nested _ hB _ => exact hB _ _ ((TelRel.eqSubst_iff_plain hd hΘ ts ts).1 hts)
      | recursive hy₁ => exact nomatch hy₁
  | _, _, _, _, _, _, _, .there (d' := d') (ps' := ps') hp, _, _, _,
      .cons (SΘ := SΘ) (κ := κ) _ _ hΘ _ F _ hF _ G hG hresp _, hm, hAll, hAllq, hAllL, _, hRel,
      hP,
      nE, _, hrs,
      _, hE, f, hSf, hpu, _, hσ, _, hνB => by
    refine DesRel.cons_inv hE (hrs 0) (fun SΘE hΘE FE _ hFE _ _ _ hGE _ _ hSf => ?_) hSf
    have ihE := levelRel_isPer_lt (ι := ι) hd (max n nE)
    have hSp := TelRel.isPer hd (levelRel_isPer_lt hd _) (fun _ => .plain) hΘ
    have hFv : ∀ ts : Args 0 [] ps', SΘ ts.terms ts.terms → ∃ v,
        Computesι sig ι _ v ∧
        FieldRel sig ι n (fun m _ => levelRel sig ι m) κ.quality v (F ts.terms) :=
      fun ts hts => by
        cases hF ts hts with
        | plain hA hF' => exact ⟨_, hA, hF'⟩
    have hAf : AbstractionRel SΘ F (f d' ps') (f d' ps') := fun ts us hts => by
      have htt := hSp.left hts
      obtain ⟨vB, hvB, hFB⟩ := hFv ts htt
      have htsE := (TelRel.unique hd ihE (TelRel.levelLe (Nat.le_max_left n nE) hΘ) _ _
        (TelRel.levelLe (Nat.le_max_right n nE) hΘE) _ _).1 hts
      have httE := (TelRel.unique hd ihE (TelRel.levelLe (Nat.le_max_left n nE) hΘ) _ _
        (TelRel.levelLe (Nat.le_max_right n nE) hΘE) _ _).1 htt
      exact (FieldRel.unique hd ihE ((hFE ts httE vB hvB).levelLe (Nat.le_max_right n nE)) _ _
        (hFB.levelLe (Nat.le_max_left n nE)) _ _).1 (hSf.1 ts us htsE)
    obtain ⟨SΘ₁, RΘ₁, Rb, i, hi, hΘ₁, hRΘ₁, hAbs, hN⟩ := RunNestDesRel.nestedRuns (Pb := Pb) hd hord
      hr hb hbn hprop hp (hG _ hAf) (fun i => hm (i + 1)) (Nesting.lift_rel₃ hAll)
      (Nesting.lift_rel₃ hAllq)
      (Nesting.lift_rel₃ hAllL) (Nesting.lift_rel₃ hRel)
      (by
        cases hP with
        | cons _ _ hG' => exact hG' _ _ (AbstractionRel.validEqTerm hd hΘ hF hAf)
        | nested _ _ hG' => exact hG' _ _
        | recursive hy₁ => exact nomatch hy₁)
      (fun i => hrs (i + 1)) (hGE _ hSf.1) hSf.2 hpu hσ hνB
    refine ⟨SΘ₁, RΘ₁, Rb, i, hi, hΘ₁, hRΘ₁, fun H o a ho hSo => hAbs H o a ho.tail ?_, hN⟩
    have hfo : AbstractionRel SΘ F (f d' ps') (o d' ps') :=
      (AbstractionRel.congr_computes hSp
        (fun ts hts => (hFv ts hts).imp fun _ h => h.2)
        ((ho.head (fun h => nomatch h) (by cases κ.quality <;> simp)).imp_right fun h =>
          ⟨fun _ _ => .rfl, h⟩)).1 hAf
    exact (hresp _ _ hfo H o a).2 hSo.2.2
  | _, _, _, _, _, _, _, .there (d' := d') (ps' := ps') hp, _, _, _, .nested _ hν _ _ _ _ _ hG _,
      hm, hAll, hAllq, hAllL, _, hRel, hP, _, _, hrs, _, hE, f, hSf, hpu, _, hσ, _, hνB => by
    cases hE with
    | recursive hrs' | nested hrs' => rw [hrs 0] at hrs'; cases hrs'
    | cons _ _ _ _ _ _ _ hGE _ _ =>
      obtain ⟨SΘ₁, RΘ₁, Rb, i, hi, hΘ₁, hRΘ₁, hAbs, hN⟩ :=
        RunNestDesRel.nestedRuns (Pb := Pb) hd hord hr hb hbn hprop hp (hG (f d' ps'))
        (fun i => hm (i + 1)) (Nesting.lift_rel₃ hAll)
        (Nesting.lift_rel₃ hAllq)
        (Nesting.lift_rel₃ hAllL) (Nesting.lift_rel₃ hRel)
        (by
          cases hP with
          | cons hν₁ _ _ =>
            exact absurd ((Term.nest_rel_of_nest_eq (Nesting.liftN_rel₃ _ hRel) _
              (hm 0)).plain_of_plain hν₁) hν
          | nested _ _ hG' => exact hG' _ _
          | recursive hy₁ => exact nomatch hy₁)
        (fun i => hrs (i + 1)) (hGE _ hSf.1) hSf.2 hpu hσ hνB
      exact ⟨SΘ₁, RΘ₁, Rb, i, hi, hΘ₁, hRΘ₁, fun H o a ho hSo => hAbs H o a ho.tail hSo.2, hN⟩
termination_by structural _ _ _ _ _ _ _ _ _ _ _ h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => h

end

theorem RunsAs.nested (hd : sig.Distinct) (hord : sig.LiftsInOrder)
    (hr : v.recursion ∉ Mode.oneOne.erased)
    (hb : ρ₁.BlockShapes block)
    (hbn : ∀ E m, block E = some m → Shape.Motive.next m ≠ .self)
    (hprop : sig.ErasesPropDestructors)
    {n : Nat} {τ : Nest RunNestLeaf} {A : Term 0 []} {R : RunRel}
    (hR : RunNestRel sig ι P n (fun m _ => levelRel sig ι m) τ A R)
    (hτ : Nest.All (fun Y => ∀ B, RunLeafCongr sig ι (Y B)) τ)
    (hτq : Nest.All (RunLeafOfTypes sig ι) τ)
    (hτm : Nest.All (fun Y => ∀ B, (Y B).Monotone) τ) (hτl : Nest.All Term.LevelInvariant τ)
    {ν : Nest Name} (hν : Nest.Rel (RunResultLeaf sig ι P v ρ₁ φ block ρ ϱ Ns₀ E₀ Hb EI) ν τ)
    (hP : NestPos sig ι EI false ν ν A A)
    {t e A' : Term 0 []} (ht : ValidTerm₀ sig ι t A) {mr : Lifting.Result 0}
    (hres : Term.NestedResult sig v ρ₁ φ ν A t e) (hL : Term.Lifts sig v ρ₁ ν t A A' mr)
    {σ : Shape} {π χ : Grade}
    (hsh : A.shape v (Signature.shapes v .oneOne Grade.run sig) block Nesting.plain ν =
      some ⟨.lifting σ, π, χ⟩)
    (hrun : ∃ vA R', Computesι sig ι A' vA ∧ HasRun sig ι P vA R') (hval : ValidTerm₀ sig ι e A')
    {c : Nat} {H : Heap} (hHb : Hb.Extends H)
    (hc : π.run ≠ .zero → ∃ π' a, H[c]? = some (.cell π' a) ∧ R H t a) (ϖ : Multiplicity)
    (H₁ : Heap) (hH₁ : H.Extends H₁) :
    ∃ w H₂ tr, Eval P ϖ H₁ (c :: E₀) (Target.nested ρ ϱ σ Ns₀) w H₂ tr ∧ H₁.Extends H₂ ∧
      RunsAs sig ι P H₂ e w A' := by
  have hmono : R.Monotone := levelRel_runNest_mono hd hR hτm
  refine RunNestRel.nestedRuns hd hord hr hb hbn hprop hR hτ hτq hτl hν hP t ht e A' mr _
      hres hL hsh hrun
    hval (TargetRen.shift m₀ 1) (c :: E₀) (fun x => ⟨x.addNat 1, rfl, List.getElem?_cons_succ⟩) H
    (.var 0) hHb (fun _ hπ m' f E' hE' ϖ' H' hH' => ?_) ϖ H₁ hH₁
  obtain ⟨π', a, hca, hRa⟩ := hc hπ
  obtain ⟨y, hy, hE0⟩ := hE' 0
  refine ⟨a, H', [c], ?_, List.prefix_refl _, hmono hH' hRa⟩
  simp only [Target.rename, hy]
  exact .var hE0 (Heap.Extends.getElem? hH' hca)

end

end Sic.Core
