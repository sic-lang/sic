module

public import Sic.Core.Meaning.Equality.Properties
public import Sic.Core.Meaning.RunTime.Monotonicity
public import Sic.Core.RunTime.Relation
public import Sic.Core.Shape.Results.Substitution
public import Sic.Core.Soundness.Recursors.Nested
public import Sic.Core.Syntax.Signature
import Sic.Core.Erasure.Renaming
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
import Sic.Core.Soundness.Corecursors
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

/-- The variable `0` runs to the address that its cell binds, which a monotone relation relates to
`t`. -/
theorem Target.RunsTo.var_zero {Q : RunRel} (hQ : Q.Monotone) {t : Term 0 []} {c : Nat}
    {E : List Nat} {H : Heap} {π : Multiplicity} {a : Nat} (hc : H[c]? = some (.cell π a))
    (hQa : Q H t a) {m : Nat} : (Target.var (n := m + 1) 0).RunsTo P Q t (c :: E) H :=
  fun f E' hE' _ H' hH' => by
    obtain ⟨y, hy, hE0⟩ := hE' 0
    refine ⟨a, H', [c], ?_, List.prefix_refl _, hQ hH' hQa⟩
    simp only [Target.rename, hy]
    exact .var hE0 (Heap.Extends.getElem? hH' hc)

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

/-- A type of the block of a lifting at its own head has the shape `self`. -/
theorem Term.shape_selfBlock_direct {k : Nat} {lookup : Shape.Lookup} {names : List Name}
    {D : Name} {Γ : Scope} {Λ : Nesting Shape.Motive Γ} {B : Term k Γ} {m : Shape.Motive}
    (hB : B.blockNest names = .direct D)
    (h : B.shape v lookup (Shape.selfBlock D) Λ (.direct D) = some m) :
    m = ⟨.self, .unrestrictedUnrestricted, .linearLinear⟩ := by
  cases B
  case var => simp [Term.blockNest, Term.nest, Nesting.plain] at hB
  case inst E _ _ _ _ => exact Shape.selfBlock_of (P := (· = _)) rfl D E m h
  all_goals simp [Term.shape] at h

/-- The recursive results of the terms of the instances of a codata type that is plain or
recursive, at every point of a relation `C` between the arguments that vary, the terms and the
relations of run time of their instances, by coinduction on `(®_ν)` of the lifting.
The closures of the branches are those of the environments that `Ev` holds of.
An observation by a recursive destructor rebinds the field of the closure to the address of its
result, which the oracle `horacle` puts at a point of `C`, so that the field is the variable `0` of
the path `O` when the type is not plain, the hypothesis `hEv`. -/
theorem NestedRunsAt.inst_coind (hd : sig.Distinct) (hord : sig.LiftsInOrder)
    (hr : ρ ≠ .zero → v.recursion ∉ Mode.oneOne.erased)
    (hb : ρ₁.BlockShapes block)
    (hbn : ∀ E m, block E = some m → Shape.Motive.next m ≠ .self)
    {n : Nat} {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hI : decl.AsMany qs ls ps) {as : InstanceArgs 0 [] decl.uniformScope}
    (hadm : decl.constraint hI.inst)
    (hpre : ¬ (T.body hI.inst).Plain decl.names → sig.HasPrelude) {ns : List (Nest Name)}
    (C : Args 0 [] decl.varyingParams → Term 0 [] → RunRel → Prop)
    (horacle : ∀ bs t R, C bs t R → ∀ (d : Name) (p q ς : Grade) (ps₁ : List Parameter)
      (Ξ : Scope) (Θ : Telescope decl.levels Ξ ps₁) (B : Term decl.levels (Ξ.extend ps₁.length))
      (ψ : ResultOwnership Grade ps₁.length)
      (hpos : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ), p ∉ Mode.oneOne.erased →
      ∃ SΘ Rb i, sig.destructorCase D d = some i ∧
        TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain)
          ((Θ.substLevels hI.levelSubst).subst
            (hpos.obsSubstOf D qs ls ps (as.withVarying bs) t)) SΘ ∧
        (ρ ≠ .zero → ∃ RΘ, RunTelRel sig ι P n (fun m _ => levelRel sig ι m) (fun _ => .plain)
          ((Θ.substLevels hI.levelSubst).subst
            (hpos.obsSubstOf D qs ls ps (as.withVarying bs) t)) RΘ ∧
          ∀ H a, R H t a → RunAbstractionRel P i ψ ς RΘ Rb
            (t.observation D qs ls ps (as.withVarying bs) d ps₁) H a) ∧
        ∀ ts : Args 0 [] ps₁, SΘ ts.terms ts.terms →
          (B.blockNest decl.names ≠ .direct D →
            NestedRunsAt sig ι P v ρ₁ φ block ρ ϱ Ns₀ E₀ Hb
              (B.nest (fun _ => none)
                (Nesting.liftN ps₁.length (hpos.nesting (Nesting.ofArgs ns))))
              ((B.substLevels hI.levelSubst).subst
                (Subst.append (hpos.obsSubstOf D qs ls ps (as.withVarying bs) t) ts.toSubst))
              ((t.observation D qs ls ps (as.withVarying bs) d ps₁).subst ts.toSubst)
              (Rb ts.terms)) ∧
          (B.blockNest decl.names = .direct D →
            ∀ {Δ : Scope} {qs' : List Quality} {ls' : List (Level 0)} {ps' : List Grade}
              (cs : InstanceArgs 0 [] (Δ.extend decl.varying)),
              (B.substLevels hI.levelSubst).subst
                  (Subst.append (hpos.obsSubstOf D qs ls ps (as.withVarying bs) t) ts.toSubst) =
                .inst D qs' ls' ps' cs →
              C (cs.varying decl.varying)
                ((t.observation D qs ls ps (as.withVarying bs) d ps₁).subst ts.toSubst)
                (Rb ts.terms) ∧ (Rb ts.terms).Monotone))
    {m : Nat} {g : TargetRen m m₀} {O : Target m} (Ev : List Nat → Prop)
    (hEv : ∀ E, Ev E →
      (∀ x : Fin m₀, ∃ y : Fin m, g x = some y ∧ E[(y : Nat)]? = E₀[(x : Nat)]?) ∧
      (¬ (T.body hI.inst).Plain decl.names → ∃ c₀ E', E = c₀ :: E' ∧ ∀ c, Ev (c :: E') ∧
        ∀ (Q : RunRel) (t : Term 0 []) (H : Heap) (π : Multiplicity) (a : Nat),
          H[c]? = some (.cell π a) → Q.Monotone → Q H t a → O.RunsTo P Q t (c :: E') H))
    {bs : Args 0 [] decl.varyingParams} {t : Term 0 []} {R : RunRel} (hC : C bs t R)
    {e A' : Term 0 []} {mr : Lifting.Result 0} {ms : Shape.Motive}
    (hres : Term.NestedResult sig v ρ₁ φ (.inst ns) (.inst D qs ls ps (as.withVarying bs)) t e)
    (hL : Term.Lifts sig v ρ₁ (.inst ns) t (.inst D qs ls ps (as.withVarying bs)) A' mr)
    (hsh : (Term.inst D qs ls ps (as.withVarying bs)).shape v
      (Signature.shapes v .oneOne Grade.run sig) block Nesting.plain (.inst ns) = some ms)
    (hrun : ∃ vA R', Computesι sig ι A' vA ∧ HasRun sig ι P vA R')
    (hval : ValidTerm₀ sig ι e A') {E : List Nat} (hE : Ev E) {H : Heap} (hHb : Hb.Extends H)
    (hO : ρ ≠ .zero → ms.factor.run ≠ .zero → O.RunsTo P R t E H) (ϖ : Multiplicity)
    (H₁ : Heap) (hH₁ : H.Extends H₁) :
    ∃ w H₂ tr, Eval P ϖ H₁ E (ms.next.body ρ ϱ O (Ns₀.rename g)) w H₂ tr ∧ H₁.Extends H₂ ∧
      RunsAs sig ι P H₂ e w A' := by
  have hρ₁ : ∀ {a} (x : Var [] a), ρ₁.motive x = none := fun x => nomatch x
  have hid₁ : ∀ {a} (x : Var [] a), ρ₁.ren x = x := fun x => nomatch x
  obtain ⟨_, S, ms₁, Δ', as', nms, body, gs₁, rfl, has₁, hvn₁, hLm, hgs₁, hgt₁, hgp₁⟩ :=
    hres.inst_inv hd h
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
  have hdir := hord.directCodata h.1 hDn hLm T h.2.1 h.2.2 hI.inst
  have hplainLD := hord.plain h.1 hDn hLm T h.2.1 h.2.2 hI.inst hadm
  have hdirL : (TL.body I').Direct declL.names (Lifting.name D S) :=
    Destructors.Direct.of_pos fun d' _ _ _ _ _ _ _ _ hpos' => by
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hpos'.mem
      obtain ⟨p, q, ς, ps₁, Ξ, Θ, B, ψ, hpos, -⟩ := hgs₁ i d' hi
      have hpos₀ : (T.body I'.lifted).Pos d' p q ς Ξ Θ B ψ := by
        rw [hI.toAsMany.lifted_inst hqpL]; exact hpos
      rcases hdir.pos hpos with hB | hB
      · exact .inl (TypeDeclaration.Lifts.blockNest_plain hd h hLf _ hpos₀ hB (hplainLD.pos hpos)
          hpos')
      · exact .inr (TypeDeclaration.Lifts.blockNest_direct hd h hLf _ hpos₀ hB hpos')
  have hrs : ∀ {α : Type} (f : Name → α) (i : Nat),
      ((TL.body I').nestAt declL.names i).map f = .plain ∨
        ∃ Y, ((TL.body I').nestAt declL.names i).map f = .direct Y := fun f i => by
    rcases hdirL.nestAt i with h0 | h0 <;> rw [h0]
    · exact .inl rfl
    · exact .inr ⟨_, rfl⟩
  obtain ⟨ms', hms', hmsA⟩ := hmsU.shapes (fun _ h => h)
    (hord.liftingsHaveShapes (md := .oneOne) (ax := Grade.run) hd sig [] rfl)
    (ν := Nesting.plain) (fun x => nomatch x) hb
  have hmsI := (InstanceArgs.shapes_split (ν := Nesting.plain) decl.varying (as.withVarying bs) ns
    hvn₁ (fun x hx => absurd rfl hx)).trans hms'
  rw [InstanceArgs.uniform_withVarying] at hms'
  have hne : S.zip ms' ≠ [] := fun h0 => by
    simp only [Term.shape, Nest.args, hmsI, h0] at hsh
    exact nomatch hsh
  rw [Term.shape_inst (fun _ h => by cases h) hmsI hne] at hsh
  obtain ⟨⟨σ, π⟩, hσ, rfl⟩ := Option.map_eq_some_iff.1 hsh
  let Ps := σ.branches ρ ϱ O (Ns₀.rename g)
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
  | univ nR hU =>
    have hs : (declL.sort I').quality = .type := by
      cases levelRel_run_iff.1 hU with
      | data hc _ hv' => exact (hd.inst_data_codata hc hTL hv'.symm).elim
      | codata h' _ hv' hs' =>
        obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.codataInst_unique hTL h' hv'
        exact hs'
    have hnp : ¬ ComputesToProp sig ι (instL bs t) := fun ⟨v', hv', k, b, hk⟩ => by
      cases Computesι.det hd (hIA bs t) hv'
      exact RunUnivRel.not_prop hd (levelRel_run_iff.1 hU) (levelRel_prop_iff.1 hk)
    obtain ⟨nR', Er, Sr, hnR, hEr, hEA, hSr, hrespr, -, rfl⟩ :=
      HasRun.codata hd hTL hIL (.univ nR hU) hs
    subst hnR
    obtain ⟨vE, w₁, w₂, RE, hvE, hw₁, hw₂, hRE, hRw⟩ := hval.2.1 hnp
    cases Computesι.det hd (hIA bs t) hvE
    cases Computesι.det hd (hwe bs t) hw₁
    cases Computesι.det hd (hwe bs t) hw₂
    obtain ⟨EE, hEEd, hEE, hcases⟩ := HasEq.instCodata_inv hd hTL hIL hRE
    obtain ⟨-, SE, hSE, hSEr, -, hmE, rfl⟩ :=
      hcases.resolve_right fun ⟨hsp, _⟩ => absurd (hs.symm.trans hsp) (by decide)
    let G := Family.gfp EE (CodataType.blockStep declL.codataTypes SE)
    have hEp := hEr.isPer
    let X : RunBlockFamily := fun N A' x => N = Lifting.name D S ∧ ∃ b t' Q Ec,
      C b t' Q ∧ Ev Ec ∧ (Er N A' A' → Er N (instL b t') A') ∧
      EE N (instL b t') (instL b t') ∧ G N (instL b t') (cor b t', cor b t') ∧
      x.2.1 = cor b t' ∧ x.1[x.2.2]? = some (.corec m Ec Ps [] [] []) ∧ Hb.Extends x.1 ∧
      (ρ ≠ .zero → π.run ≠ .zero → O.RunsTo P Q t' Ec x.1)
    have hdis : ∀ N A₁ A₂, Er N A₁ A₂ → ∀ A,
        ((Er N A₁ A₁ → Er N A A₁) ↔ (Er N A₂ A₂ → Er N A A₂)) :=
      fun N A₁ A₂ hA A => ⟨fun h' _ => (hEp N).trans (h' ((hEp N).left hA)) hA,
        fun h' _ => (hEp N).trans (h' ((hEp N).right hA)) ((hEp N).symm hA)⟩
    have hXr : X.Respects Er := fun N A₁ A₂ hA x => and_congr_right fun _ =>
      exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
        and_congr_right fun _ => and_congr_right fun _ => and_congr_left' (hdis N A₁ A₂ hA _)
    refine .inr ⟨_, .univ nR hU, _, hwe bs t, Family.gfp_greatest hXr
      (fun N A' hAA x hX => ?_) ⟨rfl, bs, t, R, E, hC, hE, fun h' => h', hEE, hRw, rfl,
        by simp [H₂], (hHb.trans hH₁).trans (List.prefix_append _ _),
        fun hρ hπ _ f E' hE' ϖ' H₃ hH₃ =>
          hO hρ hπ f E' hE' ϖ' H₃ ((hH₁.trans (List.prefix_append _ _)).trans hH₃)⟩⟩
    obtain ⟨rfl, b, t', Q, Ec, hc, hEc, hor, hEEc, hGc, hx₁, hx₂, hHx, hOc⟩ := hX
    obtain ⟨Hx, vx, ax⟩ := x
    dsimp only at hx₁ hx₂ hHx hOc
    subst hx₁
    have hAc : Er (Lifting.name D S) (instL b t') A' := hor hAA
    have hAcc := (hEp _).left hAc
    obtain ⟨T₀, hT₀, -, o₁, o₂, hc₁, hc₂, hSo⟩ := Family.gfp_consistent hmE _ _ hEEc _ hGc
    cases List.mem_singleton.1 hT₀
    obtain ⟨_, _, _, _, _, _, _, _, _, he₁, rfl⟩ := hc₁
    obtain ⟨_, _, _, _, _, _, _, _, _, he₂, rfl⟩ := hc₂
    cases he₁
    cases he₂
    have hGr : G.Respects EE := Family.gfp_respects
    have hDE := hSE G hGr TL hTLmem _ hIL _ (hTL.2.2 ▸ hEEc)
    have hPos := DesRel.positions hd L' (TL.body I') (hrs _) hDE hSo
    have hPosR := DesRel.positions hd L' (TL.body I') (hrs _)
      (hSE _ (Family.Respects.restrict hEEd.isPer hGr) TL hTLmem _ hIL _
        (hTL.2.2 ▸ hEEc)) ((hSEr G hGr TL hTLmem _ hEEc _ _).1 hSo)
    refine ⟨TL, hTLmem, hTL.2.2, obs b t', hcor b t', (hrespr X hXr TL hTLmem _ _ hAc _ _ _).1
      (RunDesRel.of_positions hd L' (TL.body I') (hrs _)
        (hSr X hXr TL hTLmem _ hIL _ (hTL.2.2 ▸ hAcc))
        (fun d p q ς ps Ξ Θ B ψ hpos h0 SΘ hΘ ts us hts =>
          (hPos d p q ς ps Ξ Θ B ψ hpos SΘ hΘ ts us hts).1
            (Nest.map_eq_plain.2 (Nest.map_eq_plain.1 h0))) ?_ ?_)⟩
    · intro d' p' q' ς' ps₁' Ξ' Θ' B' ψ' hpos' hpl i' SΘ' RΘ' hp'u hi' hΘ' hRΘ' H' hH' ts' bs'
        hts' hfield ϖ'
      have hidx := hpos'.getElem?_index
      obtain ⟨p, q, ς, ps₁, Ξ, Θ, B, ψ, hpos, g₁, hg₁⟩ := hgs₁ _ d' hidx
      have hpos₀ : (T.body I'.lifted).Pos d' p q ς Ξ Θ B ψ := by
        rw [hI.toAsMany.lifted_inst hqpL]; exact hpos
      have hBL := hplainLD.pos hpos
      have hBp : B.blockNest decl.names = .plain := by
        rcases hdir.pos hpos with hB | hB
        · exact hB
        · exact nomatch (Nest.map_eq_plain.1 hpl).symm.trans
            ((Destructors.Pos.nestAt_index declL.names hpos').trans
              (TypeDeclaration.Lifts.blockNest_direct hd h hLf _ hpos₀ hB hpos'))
      obtain ⟨mr, hps, hΘeq, hBL'⟩ := TypeDeclaration.Lifts.observation (v := v) hd h hLf
        (ρ := ρ₁) hρ₁ hI has₁ b t' hpos hBp hpos' (obs b t')
      subst hps
      have ht₁ : t'.rename ρ₁.ren = t' := Term.rename_id_of hid₁ t'
      have hb₁ : b.rename ρ₁.ren = b := Args.rename_id_of hid₁ _
      rw (transparency := .default) [ht₁, hb₁] at hΘeq hBL'
      obtain ⟨σ₂, π₂, mS, rest, hσ₂, hmS, hp'g, hς', hps', hψ', hdrop, hfac⟩ :=
        hord.shapes_get hd h hLm has₁.nodup has₁.lt hI.toAsMany has₁.length_eq hmsA hpos hpos'
      rw [hBp, Term.shape_plain_block (fun _ => none)] at hmS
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
      obtain ⟨SΘ, Rb, i, hi, hΘ, hRun, hNest⟩ := horacle b t' Q hc d' p q ς ps₁ Ξ Θ B ψ hpos hpu
      rw [Telescope.rename_id_of hid₁] at hΘeq
      have hΘ'' : TelRel sig ι (declL.sortAt I' L').level.closedValue
          (fun m _ => levelRel sig ι m) .type (fun _ => .plain)
          (((Θ.substLevels hI.levelSubst).subst
            (hpos.obsSubstOf D qs ls ps (as.withVarying b) t')).scale
              (v.recursion * mr.factor)) SΘ' := hΘeq ▸ hΘ'
      have hRΘ'' : RunTelRel sig ι P (declL.sortAt I' L').level.closedValue
          (fun m _ => levelRel sig ι m) (fun _ => .plain)
          (((Θ.substLevels hI.levelSubst).subst
            (hpos.obsSubstOf D qs ls ps (as.withVarying b) t')).scale
              (v.recursion * mr.factor)) RΘ' := hΘeq ▸ hRΘ'
      obtain ⟨ts, hts⟩ := Args.exists_terms_map (Parameter.scale (v.recursion * mr.factor)) ps₁ ts'
      obtain ⟨hSΘ, hlen, hrel⟩ := RunTelRel.of_scale hd hΘ hΘ'' hRΘ'' ts ts' hts hts'
      have hSΘ' : SΘ' ts'.terms ts'.terms := RunTelRel.fieldsRel hd
        (levelRel_isPer_lt hd _)
        hRΘ' (fun _ => rfl) _ _ hΘ' (fun _ => rfl) H' ts'.terms bs' hts'
      have hBnd : B.blockNest decl.names ≠ .direct D := fun h' => nomatch hBp.symm.trans h'
      rw [← hLB b] at hgt₁
      have hN := (hgt₁ _ d' p q ς ps₁ Ξ Θ B ψ g₁ hidx hpos hBnd hg₁).lifting_closed hvn₁ t' ts
      rw [InstanceArgs.varying_withVarying] at hN
      have hL'' := hBL'.subst (Lifting.Substitutes.closedArgs ρ₁ ts)
      rw [Term.rename_id_of (Ren.liftN_id_of _ hid₁), Term.subst_append,
        Term.subst_toSubst_cast _ _ ts ts' hts, Term.subst_append,
        ← Nesting.ofArgs_eq_liftN_drop decl.varying ns hvn₁] at hL''
      have hshape := TypeDeclaration.Lifts.shape_result hd h hLf (ρ := ρ₁) hI has₁
        b t' hms' hpos hBp hpos' ts (fun hA _ hν hbA =>
          (hA.shape_eq hd hord (md := .oneOne) (ax := Grade.run) hν hbA).imp fun _ h => h.1) hb
      rw [Term.subst_append, ← Nesting.ofArgs_eq_liftN_drop decl.varying ns hvn₁,
        Shape.motives_eq_liftN decl.varying fun ⟨i, _⟩ hp => has₁.lt i (List.of_mem_zip hp).1]
        at hshape
      let w₁ := (g₁.subst (Subst.liftN ps₁.length (b.snocVarying t').toSubst)).subst ts.toSubst
      obtain ⟨vB, FB, RB, hvB, hFB, hRB⟩ := hfield
      have hred : ∀ w, Computesι sig ι ((obs b t' d' _).subst ts'.toSubst) w ↔
          Computesι sig ι w₁ w := fun w => by
        rw [Term.observation_subst_args, ← hts]
        exact Computesι.red_iff hd (Red.beta_state hTL hIL hiL hpos'
          ((hpos'.resultNest declL.names (hd.destructors_nodup hTL)).trans
            (TypeDeclaration.Lifts.blockNest_plain hd h hLf _ hpos₀ hBp hBL hpos'))
          (hpos'.resultSort (hd.destructors_nodup hTL)) ((hLf.pos_quality I' hpos').trans hs) hg₁
          (b.snocVarying t') (InstanceArgs.varyingTerms_withVarying _ _) ts
          (by rw [hts]; exact ⟨_, Term.instantiateTerms_terms _ ts'⟩))
      have hvalI := FieldRel.validEqTerm hd hFB hvB ((hFB.congr_computes (.inr ⟨hred, hred⟩)).1
        ((hPos d' p' q' ς' _ Ξ' Θ' B' ψ' hpos' SΘ' hΘ' ts' ts' hSΘ').1
          (Nest.map_eq_plain.2 (Nest.map_eq_plain.1 hpl)) vB FB hvB hFB))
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
        (ϖ' * ·)) ([] ++ bs')
      let E' := (List.range' H'.length ([] ++ bs').length).reverse ++ Ec
      have hlen' : ([] ++ bs').length = c := hlen
      have hE' : ∀ x : Fin m₀, ∃ y : Fin (m + (0 + c)), g' x = some y ∧
          E'[(y : Nat)]? = E₀[(x : Nat)]? := fun x => by
        obtain ⟨y, hy, he⟩ := (hEv Ec hEc).1 x
        refine ⟨y.addNat (0 + c), by simp only [g', hy]; rfl, ?_⟩
        have e : ((y.addNat (0 + c) : Fin _) : Nat) = (y : Nat) + ([] ++ bs').length := by
          rw [hlen']
          show (y : Nat) + (0 + c) = _
          rw [Nat.zero_add]
        rw [e, List.getElem?_reverse_range'_append_right]
        exact he
      have hO' : ρ ≠ .zero → mS.factor.run ≠ .zero →
          O'.RunsTo P (Rb ts.terms)
            ((t'.observation D qs ls ps (as.withVarying b) d' ps₁).subst ts.toSubst) E' Hd := by
        intro hρ hmf
        obtain ⟨RΘ, hRΘ, hAbs⟩ := hRun hρ
        have shape_factor_used : π.run ≠ .zero := fun h0 => by
          rcases Multiplicity.modality.zero.mul_eq_zero _ _ (hfac h0) with h1 | h1
          · exact hprun h1
          · exact hmf h1
        have hr' : v.recursion * mS.factor ∉ Mode.oneOne.erased :=
          fun h => hmf ((Mode.erased_values.1 _).1
            ((Mode.erasesUncounted .oneOne).mul _ _ (hr hρ) h))
        have hus : ∀ p ∈ ps₁, p.usage ∉ Mode.oneOne.erased →
            (p.scale (v.recursion * mr.factor)).usage ∉ Mode.oneOne.erased := fun p hp hu => by
          rw [List.map_inj_left.1 hps' p hp]
          exact fun h => hu ((Mode.erasesUncounted .oneOne).mul _ _ hr' h)
        have hcase : (sig.destructorCase D d').getD 0 = i := by rw [hi]; rfl
        intro m'' f' E'' hE''
        exact Target.RunsTo.obs_args (i := (sig.destructorCase D d').getD 0)
          (πs := (List.ofFn (Fin.elim0 : Fin 0 → Multiplicity) ++ List.ofFn πs').map (ϖ' * ·))
          (hOc hρ shape_factor_used) (by rw [hcase]; exact hAbs) ts hH' hlen (by simp [hlen]; rfl)
          (hrel RΘ hRΘ hus) f' E'' hE''
      obtain ⟨w'', H₃, tr, hev, hext, hrunI⟩ := (hNest ts hSΘ).1 hBnd w₁ _ mr mS hN hL''
        (hshape.trans hmS) ⟨vB, R'', hvB, hR''⟩ hvalI g' E' hE' Hd O'
        (hHx.trans (hH'.trans (List.prefix_append _ _))) hO' ϖ' Hd (List.prefix_refl _)
      have hbody : (if p'.run = .zero then (.erased : Target (m + (0 + c))) else
          mS.next.body ρ ϱ O' ((Ns₀.rename g).rename (TargetRen.shift m (0 + c)))) =
          mS.next.body ρ ϱ O' (Ns₀.rename g') := by
        simp only [hprun, ↓reduceIte]
        rw [TargetBranches.rename_rename]
      refine ⟨w'', H₃, tr, .beta (Heap.Extends.getElem? hH' hx₂) hP rfl hlen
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
    · intro d' p' q' ς' ps₁' Ξ' Θ' B' ψ' hpos' Y hY i' RΘ' hp'u hi' hRΘ' H' hH' ts' bs' hts' ϖ'
      have hidx := hpos'.getElem?_index
      obtain ⟨p, q, ς, ps₁, Ξ, Θ, B, ψ, hpos, g₁, hg₁⟩ := hgs₁ _ d' hidx
      have hpos₀ : (T.body I'.lifted).Pos d' p q ς Ξ Θ B ψ := by
        rw [hI.toAsMany.lifted_inst hqpL]; exact hpos
      have hBL := hplainLD.pos hpos
      have hB : B.blockNest decl.names = .direct D := by
        rcases hdir.pos hpos with hB | hB
        · exact nomatch (congrArg (Nest.map (RunBlockFamily.leaf sig ι X))
            ((Destructors.Pos.nestAt_index declL.names hpos').trans
              (TypeDeclaration.Lifts.blockNest_plain hd h hLf _ hpos₀ hB hBL hpos'))).symm.trans hY
        · exact hB
      have hnd : (TL.body I').nestAt declL.names hpos'.index = .direct (Lifting.name D S) :=
        (Destructors.Pos.nestAt_index declL.names hpos').trans
          (TypeDeclaration.Lifts.blockNest_direct hd h hLf _ hpos₀ hB hpos')
      have hY' := (congrArg (Nest.map (RunBlockFamily.leaf sig ι X)) hnd).symm.trans hY
      cases hY'
      have hnpl : ¬ (T.body hI.inst).Plain decl.names := fun hp =>
        nomatch (hp.pos hpos).symm.trans hB
      obtain ⟨mr, hps, hΘeq, hred₁⟩ := RedStar.lifting_recursive (ι := ι) hd (hpre hnpl) h hLf
        hLm hρ₁ hI has₁ b t' hidx hpos hB hpos' hg₁
        (hgp₁ _ d' p q ς ps₁ Ξ Θ B ψ g₁ hidx hpos hB hg₁)
      subst hps
      obtain ⟨σ₂, π₂, mS, rest, hσ₂, hmS, hp'g, hς', hps', hψ', hdrop, hfac⟩ :=
        hord.shapes_get hd h hLm has₁.nodup has₁.lt hI.toAsMany has₁.length_eq hmsA hpos hpos'
      rw [hB] at hmS
      obtain rfl := Term.shape_selfBlock_direct hB hmS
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
      obtain ⟨SΘ, Rb, i, hi, hΘ, hRun, hNest⟩ := horacle b t' Q hc d' p q ς ps₁ Ξ Θ B ψ hpos hpu
      obtain ⟨SΘs, hΘs⟩ := DesRel.telRel L' (TL.body I') (hrs _) hDE hSo hpos'
      have hΘs'' : TelRel sig ι hIL.sort.level.closedValue (fun m _ => levelRel sig ι m) .type
          (fun _ => .plain) (((Θ.substLevels hI.levelSubst).subst
            (hpos.obsSubstOf D qs ls ps (as.withVarying b) t')).scale
              (v.recursion * mr.factor)) SΘs := hΘeq ▸ hΘs
      have hRΘ'' : RunTelRel sig ι P hIL.sort.level.closedValue
          (fun m _ => levelRel sig ι m) (fun _ => .plain)
          (((Θ.substLevels hI.levelSubst).subst
            (hpos.obsSubstOf D qs ls ps (as.withVarying b) t')).scale
              (v.recursion * mr.factor)) RΘ' := hΘeq ▸ hRΘ'
      obtain ⟨ts, hts⟩ := Args.exists_terms_map (Parameter.scale (v.recursion * mr.factor)) ps₁ ts'
      obtain ⟨hSΘ, hlen, hrel⟩ := RunTelRel.of_scale hd hΘ hΘs'' hRΘ'' ts ts' hts hts'
      have hSΘs : SΘs ts'.terms ts'.terms := RunTelRel.fieldsRel hd (levelRel_isPer_lt hd _)
        hRΘ' (fun _ => rfl) _ _ hΘs (fun _ => rfl) H' ts'.terms bs' hts'
      obtain ⟨_, _, _, _, cs, hA₁, hAL, hr₁⟩ := hred₁ ts ts' hts
      obtain ⟨hCn, hmon⟩ := (hNest ts hSΘ).2 hB cs hA₁
      let t'' := (t'.observation D qs ls ps (as.withVarying b) d' ps₁).subst ts.toSubst
      have hcomp : Computesι sig ι ((obs b t' d' _).subst ts'.toSubst)
          (cor (cs.varying decl.varying) t'') := by
        refine ⟨?_, Whnf.corec ..⟩
        rw [Term.observation_subst_args, ← hts]
        exact hr₁ hs ((hLf.pos_quality I' hpos').trans hs)
      have hstat := (hPosR d' p' q' ς' _ Ξ' Θ' B' ψ' hpos' SΘs hΘs ts' ts' hSΘs).2 _
        (congrArg (Nest.map _) hnd)
      obtain ⟨_, _, hv₁, hv₂, hEEn, hGn⟩ := hstat (instL (cs.varying decl.varying) t'')
        ((congrArg (Term.LevelEquiv · (instL (cs.varying decl.varying) t'')) hAL).mpr
          (Term.LevelEquiv.refl _))
      cases Computesι.det hd hcomp hv₁
      cases Computesι.det hd hcomp hv₂
      obtain ⟨c₀, Et, rfl, hnext⟩ := (hEv Ec hEc).2 hnpl
      have hP := Shape.branches_get ρ ϱ O (Ns₀.rename g) hpos'.index σ hdrop
      let c := ps₁.length
      let O' : Target (m + (0 + c)) :=
        .obs (O.rename (TargetRen.shift m (0 + c))) ((sig.destructorCase D d').getD 0)
          (ψ.map Grade.run) ς.run
          (Targets.ofVars (fun j => ps₁[j].usage.run) (fun j => ps₁[j].requirement.run)
            (Shape.argVar m c))
      let πs' : Fin c → Multiplicity := fun j =>
        ((Mode.oneOne ⊙ p').grade *
          (ps₁[j].scale (v.recursion * Grade.unrestrictedUnrestricted)).usage).run
      let Hd := H'.bind ((List.ofFn (Fin.elim0 : Fin 0 → Multiplicity) ++ List.ofFn πs').map
        (ϖ' * ·)) ([] ++ bs')
      let E' := (List.range' H'.length ([] ++ bs').length).reverse ++ c₀ :: Et
      have hO' : ρ ≠ .zero → O'.RunsTo P (Rb ts.terms) t'' E' Hd := by
        intro hρ
        obtain ⟨RΘ, hRΘ, hAbs⟩ := hRun hρ
        have hmf : Grade.unrestrictedUnrestricted.run ≠ .zero := by decide
        have shape_factor_used : π.run ≠ .zero := fun h0 => by
          rcases Multiplicity.modality.zero.mul_eq_zero _ _ (hfac h0) with h1 | h1
          · exact hprun h1
          · exact hmf h1
        have hr' : v.recursion * Grade.unrestrictedUnrestricted ∉ Mode.oneOne.erased :=
          fun h => hmf ((Mode.erased_values.1 _).1
            ((Mode.erasesUncounted .oneOne).mul _ _ (hr hρ) h))
        have hus : ∀ p ∈ ps₁, p.usage ∉ Mode.oneOne.erased →
            (p.scale (v.recursion * mr.factor)).usage ∉ Mode.oneOne.erased := fun p hp hu => by
          rw [List.map_inj_left.1 hps' p hp]
          exact fun h => hu ((Mode.erasesUncounted .oneOne).mul _ _ hr' h)
        have hcase : (sig.destructorCase D d').getD 0 = i := by rw [hi]; rfl
        intro m'' f' E'' hE''
        exact Target.RunsTo.obs_args (i := (sig.destructorCase D d').getD 0)
          (πs := (List.ofFn (Fin.elim0 : Fin 0 → Multiplicity) ++ List.ofFn πs').map (ϖ' * ·))
          (hOc hρ shape_factor_used) (by rw [hcase]; exact hAbs) ts hH' hlen (by simp [hlen]; rfl)
          (hrel RΘ hRΘ hus) f' E'' hE''
      obtain ⟨ℓ₁, H₃, tr₁, hev₁, hH₃, hQ⟩ : ∃ ℓ₁ H₃ tr₁,
          Eval P (ϖ' * .omega) Hd E' (if ρ = .zero then .erased else O') ℓ₁ H₃ tr₁ ∧
            Hd.Extends H₃ ∧ (ρ ≠ .zero → Rb ts.terms H₃ t'' ℓ₁) := by
        by_cases hρ : ρ = .zero
        · simp only [hρ, ↓reduceIte]
          exact ⟨_, _, _, .erased, List.prefix_append _ _, fun h' => absurd rfl h'⟩
        · obtain ⟨a, H₃, tr, hev, hext, hq⟩ := hO' hρ some E' (fun x => ⟨x, rfl, rfl⟩)
            (ϖ' * .omega) Hd (List.prefix_refl _)
          rw [Target.rename_id] at hev
          simp only [hρ, ↓reduceIte]
          exact ⟨a, H₃, tr, hev, hext, fun _ => hq⟩
      let H₄ : Heap := H₃ ++ [.ctor 0 [.omega] [.omega] [ℓ₁]]
      let H₅ : Heap := H₄ ++ [.cell .omega ℓ₁, .corec m (H₄.length :: Et) Ps [] [] []]
      have hev₂ : Eval P ϖ' Hd E'
          (Shape.Next.self.body ρ ϱ O' (Ns₀.rename (fun x => (g x).bind
            (TargetRen.shift m (0 + c))))) H₃.length H₄ (tr₁ ++ []) :=
        Eval.ctor (.cons hev₁ .nil)
      have hbody : (if p'.run = .zero then (.erased : Target (m + (0 + c))) else
          Shape.Next.self.body ρ ϱ O' ((Ns₀.rename g).rename (TargetRen.shift m (0 + c)))) =
          Shape.Next.self.body ρ ϱ O' (Ns₀.rename (fun x => (g x).bind
            (TargetRen.shift m (0 + c)))) := by
        simp only [hprun, ↓reduceIte]
        rw [TargetBranches.rename_rename]
      have hH₅ : H₃.Extends H₅ := (List.prefix_append _ _).trans (List.prefix_append _ _)
      refine ⟨H₄.length + 1, H₅, tr₁ ++ [], .beta (Heap.Extends.getElem? hH' hx₂) hP rfl hlen
        (fun j => j.elim0) (fun j => ?_) (fun j => j.elim0) (fun j => ?_)
        (congrArg (fun x : Σ c, ResultOwnership Grade c =>
          (⟨x.1, x.2.map Grade.run⟩ : Σ c, ResultOwnership Multiplicity c)) hψ')
        (hς' ▸ Multiplicity.le_refl' _) (hbody ▸ hev₂)
        (.rebind (ϱ := .omega) rfl (by simp [H₄])), ?_⟩
      · refine ⟨_, ?_, Multiplicity.le_refl' _⟩
        simp only [hps', List.map_map, List.getElem?_map, Mode.grade_odot_of_not_erased p' hp'u,
          Grade.modality.semiring.one_mul, List.getElem?_eq_getElem j.isLt]
        rfl
      · refine ⟨_, ?_, Multiplicity.le_refl' _⟩
        simp only [hps', List.map_map, List.getElem?_map, List.getElem?_eq_getElem j.isLt]
        rfl
      intro A'' hA''
      have hA₃ := (congrArg (Term.LevelEquiv · A'') hAL).mp hA''
      have hHb₅ : Hb.Extends H₅ := hHx.trans (hH'.trans ((List.prefix_append _ _).trans
        (hH₃.trans hH₅)))
      refine ⟨_, hcomp, rfl, cs.varying decl.varying, t'', Rb ts.terms, H₄.length :: Et, hCn,
        (hnext H₄.length).1, fun h' => (hEp _).symm (hEr.levelEquiv _ _ _ _ h' hA₃.symm),
        hEEn, hGn, rfl, by simp [H₅], hHb₅, fun hρ _ => ?_⟩
      exact (hnext H₄.length).2 (Rb ts.terms) t'' H₅ .omega ℓ₁ (by simp [H₅, H₄]) hmon
        (hmon hH₅ (hQ hρ))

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
  obtain ⟨au, bs, rfl⟩ : ∃ au bs, as = InstanceArgs.withVarying au bs :=
    ⟨_, _, (InstanceArgs.withVarying_split decl.varying as).symm⟩
  exact NestedRunsAt.inst_coind hd hord hr hb hbn h hI hadm (fun hp => absurd hrec hp)
    (fun bs' t' R' => bs' = bs ∧ t' = t ∧ R' = R)
    (fun _ _ _ ⟨hbs, ht, hR⟩ d p q ς ps₁ Ξ Θ B ψ hpos hpu => by
      subst hbs ht hR
      obtain ⟨SΘ, Rb, i, hi, hΘ, hRun, hN⟩ := horacle d p q ς ps₁ Ξ Θ B ψ hpos hpu
      exact ⟨SΘ, Rb, i, hi, hΘ, hRun, fun ts hts =>
        ⟨fun _ => hN ts hts, fun hB => nomatch (hrec.pos hpos).symm.trans hB⟩⟩)
    (· = E) (fun _ hE' => by subst hE'; exact ⟨hE, fun hp => absurd hrec hp⟩) ⟨rfl, rfl, rfl⟩
    hres hL hsh hrun hval rfl hHb hO ϖ H₁ hH₁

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

/-- A term of an instance of a codata type whose sort is a type computes to a canonical term that
`(eq_ν)` relates to itself, at a relation `E` between the instances of its block whose support holds
the instance, and at destructors that the graph of the sort gives at each instance of this
support. -/
theorem ValidTerm₀.codata_inv (hd : sig.Distinct) {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hI : decl.AsMany qs ls ps)
    {as : InstanceArgs 0 [] decl.scope}
    (hκ : (decl.sort hI.inst).quality = .type)
    {t : Term 0 []} (ht : ValidTerm₀ sig ι t (.inst D qs ls ps as)) :
    ∃ (E : IndexRel (Term 0 []))
      (S : BlockFamily → CodataType decl.sorts decl.grades decl.levels decl.scope → Term 0 [] →
        ObsRel),
      decl.IndexData qs ls ps E ∧ E D (.inst D qs ls ps as) (.inst D qs ls ps as) ∧
      (∀ X : BlockFamily, X.Respects E → ∀ T' ∈ decl.codataTypes,
        ∀ (ls' : List (Level 0)) (hI' : decl.AsMany qs ls' ps)
          (as' : InstanceArgs 0 [] decl.scope),
        E T'.name (.inst T'.name qs ls' ps as') (.inst T'.name qs ls' ps as') →
        DesRel sig ι hI.sort.level.closedValue (fun m _ => levelRel sig ι m) .type
          (fun i => ((T'.body hI.inst).nestAt decl.names i).map (X.leaf sig ι))
          ((T'.body hI.inst).substLevels hI'.levelSubst) as'.toSubst
          (S X T' (.inst T'.name qs ls' ps as'))) ∧
      CodataType.BlockRestricts decl.codataTypes E S ∧
      Family.Mono E (CodataType.blockStep decl.codataTypes S) ∧
      ∃ w, Computesι sig ι t w ∧
        CodataType.blockRel decl.codataTypes E S D (.inst D qs ls ps as) w w := by
  have hinst : Computesι sig ι (.inst D qs ls ps as) (.inst D qs ls ps as) :=
    (Whnf.inst ..).computes
  obtain ⟨-, v₀, -, R₀, hv₀, -, hR₀, -, -⟩ := ht.1
  cases Computesι.det hd hinst hv₀
  have hnp : ¬ ComputesToProp sig ι (.inst D qs ls ps as) := fun ⟨_, hA', _, _, hk⟩ => by
    cases Computesι.det hd hinst hA'
    cases levelRel_prop_iff.1 hk with
    | data hc _ hv' => exact (hd.inst_data_codata hc h hv'.symm).elim
    | codata h' _ hv' hs' =>
      obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.codataInst_unique h h' hv'
      exact nomatch hκ.symm.trans hs'
  obtain ⟨E, hE, hEA, hcases⟩ := HasEq.instCodata_inv hd h hI hR₀
  obtain ⟨-, Se, hSe, hr, -, hm, rfl⟩ :=
    hcases.resolve_right fun ⟨hs', _⟩ => nomatch hκ.symm.trans hs'
  obtain ⟨v₁, w₁, w₂, R', hv₁, hw₁, hw₂, hR', hrel⟩ := ht.2.1 hnp
  cases Computesι.det hd hinst hv₁
  cases Computesι.det hd hw₁ hw₂
  exact ⟨E, Se, hE, hEA, hSe, hr, hm, w₁, hw₁, (HasEq.unique hd hR' hR₀ w₁ w₁).1 hrel⟩

theorem ValidTerm₀.desRel (hd : sig.Distinct) {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hI : decl.AsMany qs ls ps)
    {as : InstanceArgs 0 [] decl.scope}
    (hκ : (decl.sort hI.inst).quality = .type)
    {t : Term 0 []} (ht : ValidTerm₀ sig ι t (.inst D qs ls ps as)) :
    ∃ (rs : Nat → Nest NestLeaf) (SE : ObsRel) (g : Observations),
      (∀ i, ((T.body hI.inst).substLevels hI.levelSubst).nestAt decl.names i = .plain →
        rs i = .plain) ∧
      DesRel sig ι hI.sort.level.closedValue
        (fun m _ => levelRel sig ι m) .type rs
        ((T.body hI.inst).substLevels hI.levelSubst) as.toSubst SE ∧
      SE g g ∧
      ObsEquiv sig ι .type ((T.body hI.inst).substLevels hI.levelSubst)
        (t.observation D qs ls ps as) g := by
  obtain ⟨E, Se, -, hEA, hSe, -, hm, w₁, hw₁, hrel'⟩ := ValidTerm₀.codata_inv hd h hI hκ ht
  obtain ⟨hdecl, hT, rfl⟩ := id h
  obtain ⟨o₁, o₂, hc₁, hc₂, ho⟩ := CodataType.blockRel_unfold hm
    (TypeDeclaration.codataTypes_nodup (hd.nodup hdecl)) hT hEA hrel'
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩ := hc₁
  obtain ⟨_, _, _, _, _, _, _, _, _, he, rfl⟩ := hc₂
  cases he
  have hrs : ∀ i, ((T.body hI.inst).substLevels hI.levelSubst).nestAt decl.names i = .plain →
      ((T.body hI.inst).nestAt decl.names i).map
        (BlockFamily.leaf sig ι (Family.gfp E (CodataType.blockStep decl.codataTypes Se))) =
          .plain := fun i hi => by
    rw [Destructors.nestAt, Destructors.nest_substLevels] at hi
    rw [Destructors.nestAt, hi]
    rfl
  have hDes := hSe _ (Family.gfp_respects (F := CodataType.blockStep decl.codataTypes Se)) T hT
    ls hI as hEA
  exact ⟨_, _, _, hrs, hDes, ho,
    ObsEquiv.of_computes (s := .type) hd h hI.toAsMany hI.levelSubst (ls := ls) (as := as) hw₁
      ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩⟩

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
      Eb _ hA₀ Sb hSb _ _ hm _, hτ, hτq, hτl, _, hν, hP, t, ht => by
    subst hA
    cases hν with
    | inst hνs =>
      obtain ⟨_, _, _, ⟨⟩, -, hrec, -, -, P', hP', -, hS⟩ := hP.codata_inv hd h hI
      obtain ⟨hdecl, hT, rfl⟩ := id h
      cases hτ with
      | inst hτs =>
        cases hτq with
        | inst hτqs =>
        cases hτl with
        | inst hτls =>
        obtain ⟨_, _, _, hrs, hDes, hSg, hfg⟩ := ValidTerm₀.desRel hd h hI hκ ht
        refine NestedRunsAt.inst (n := n) hd hord (fun _ => hr) hb hbn h hI hadm (hrec rfl)
          fun d p q ς ps₁ Ξ Θ B ψ hpos hpu => ?_
        obtain ⟨SΘ, RΘ, Rb, i, hi, hΘ, -, hRΘ, hAbs, hN⟩ := RunNestDesRel.nestedRuns hd hord hr
          hb hbn hprop rfl (hpos.substLevels hI.levelSubst)
          (hSb (Family.gfp Eb (CodataType.runBlockStep decl.codataTypes Sb)) Family.gfp_respects
            T hT ls hI as hA₀)
          (((hrec rfl).substLevels _).direct T.name)
          (fun hnp => absurd ((hrec rfl).substLevels _) hnp)
          (Nesting.ofArgs_rel₃ hτs) (Nesting.ofArgs_rel₃ hτqs) (Nesting.ofArgs_rel₃ hτls)
          (Nesting.ofArgs_rel₃ hνs)
          (hS T hT ls ls hI as as hP')
          hrs hDes hSg hfg hpu
          (funext fun _ => funext fun x => (hpos.obsSubst_posSubstLevels _ _ _ x).symm)
          (hpos.nest_substLevels _ _)
        exact ⟨SΘ, Rb, i, hi, hΘ, fun _ => ⟨RΘ, hRΘ, fun H a ⟨_, hu, hw⟩ =>
            have ⟨o, hco, hSo⟩ := CodataType.runBlockRel_unfold hm
              (TypeDeclaration.codataTypes_nodup (hd.nodup hdecl)) hT hA₀ hw
            hAbs H o a (ObsEquiv.of_computes hd h hI.toAsMany _ hu hco) hSo⟩,
          fun ts hts => (hN ts hts).1 ((Term.blockNest_substLevels _ _ B).trans
            ((hrec rfl).pos hpos))⟩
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
    {names : List Name} {D₀ : Name} {lf : Name → RunNestLeaf} {mark : Name → Option RunNestLeaf}
    (hmark : mark = Nest.marks names lf) {Pb : Name → Term 0 [] → Term 0 [] → Prop}
    {n : Nat} {D : Name} {d : Name} {p q ς : Grade} {ps : List Parameter} :
    {Γ : Scope} → {nms : List Name} → {ds : Destructors 0 Γ nms} → {Ξ : Scope} →
      {Θ : Telescope 0 Ξ ps} → {B : Term 0 (Ξ.extend ps.length)} →
      {ψ : ResultOwnership Grade ps.length} → (hpos : ds.Pos d p q ς Ξ Θ B ψ) →
      {ν' : Nesting RunNestLeaf Γ} → {θ : Subst 0 [] Γ} → {S : RunObsRel} →
      RunNestDesRel sig ι P n (fun m _ => levelRel sig ι m) D mark @ν' ds @θ S →
      ds.Direct names D₀ →
      (¬ ds.Plain names →
        (∀ y A, RunLeafCongr sig ι (lf y A)) ∧ ∀ y, RunLeafOfTypes sig ι (lf y)) →
      Nesting.All (fun Y => ∀ B, RunLeafCongr sig ι (Y B)) @ν' →
      Nesting.All (RunLeafOfTypes sig ι) @ν' → Nesting.All Term.LevelInvariant @ν' →
      {ν : Nesting Name Γ} →
      Nesting.Rel (RunResultLeaf sig ι P v ρ₁ φ block ρ ϱ Ns₀ E₀ Hb EI) @ν @ν' →
      NestDesPos sig ι EI Pb (Nest.marks names id) (Nest.marks names id) @ν @ν ds @θ @θ →
        {nE : Nat} → {rs : Nat → Nest NestLeaf} →
        (∀ i, ds.nestAt names i = .plain → rs i = .plain) → {SE : ObsRel} →
      DesRel sig ι nE (fun m _ => levelRel sig ι m) .type rs ds @θ SE →
      {f g : Observations} → SE g g → ObsEquiv sig ι .type ds f g → p ∉ Mode.oneOne.erased →
      ∀ {σ : (e : Scope.Entry) → Var Ξ e → Term 0 (Scope.extend [] e.params.length)},
      (σ = fun _ x => hpos.obsSubst f θ x) → ∀ {νB : Nest Name},
      νB = B.nest (fun _ => none) (Nesting.liftN ps.length (hpos.nesting @ν)) →
      ∃ SΘ RΘ Rb i, sig.destructorCase D d = some i ∧
        TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain)
          (Θ.subst fun {e} x => σ e x) SΘ ∧
        (∃ SΘE, TelRel sig ι nE (fun m _ => levelRel sig ι m) .type (fun _ => .plain)
          (Θ.subst fun {e} x => σ e x) SΘE ∧ ∀ ts us, SΘ ts us → SΘE ts us) ∧
        RunTelRel sig ι P n (fun m _ => levelRel sig ι m) (fun _ => .plain)
          (Θ.subst fun {e} x => σ e x) RΘ ∧
        (∀ H o a, ObsEquiv sig ι .type ds f o → S H o a →
          RunAbstractionRel P i ψ ς RΘ Rb (f d ps) H a) ∧
        ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms →
          (B.blockNest names = .plain →
            NestedRunsAt sig ι P v ρ₁ φ block ρ ϱ Ns₀ E₀ Hb νB
              (B.subst (Subst.append (fun {e} x => σ e x) ts.toSubst)) ((f d ps).subst ts.toSubst)
              (Rb ts.terms)) ∧
          (∀ y, B.blockNest names = .direct y →
            Rb ts.terms = lf y (B.subst (Subst.append (fun {e} x => σ e x) ts.toSubst)) ∧
              Pb y (B.subst (Subst.append (fun {e} x => σ e x) ts.toSubst))
                (B.subst (Subst.append (fun {e} x => σ e x) ts.toSubst)) ∧
              ∃ k, (B.subst (Subst.append (fun {e} x => σ e x) ts.toSubst)).IsTypeOfSort sig
                hpos.sort.quality k)
  | _, _, _, _, _, B, _, .here, _, _, _,
      .cons (SΘ := SΘ) (RΘ := RΘ) (i := i) (κ := κ) hi hν hΘ hRΘ _ R hF hR _ _ _ _, _, _, _, _,
      _, _, hRel, _,
      _, _, _, _, hE, f, _, _, _, hpu, _, hσ, _, hνB => by
    subst hσ hνB hmark
    have htt : ∀ H' (ts : Args 0 [] ps) bs, RΘ H' ts.terms bs → SΘ ts.terms ts.terms :=
      fun H' ts bs hts => RunTelRel.fieldsRel hd (levelRel_isPer_lt hd _) hRΘ (fun _ => rfl) _ _
        hΘ (fun _ => rfl) H' ts.terms bs hts
    refine ⟨SΘ, RΘ, R, i, hi, hΘ, DesRel.headTelRel hd (levelRel_isPer_lt hd _) hΘ hE, hRΘ,
      fun H o a ho hSo => ?_, fun ts _ => ⟨fun hpl => ?_, fun y hy => ?_⟩⟩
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
      rw [((Term.nest_rel_of_nest_eq (Nesting.liftN_rel₃ ps.length hRel) B
        (Term.nest_marks_of_blockNest names lf (fun _ _ => rfl) _ B hpl)).eq_plain.1.1 hν)]
      exact NestedRunsAt.plain _ _ _
    · rw [(Term.nest_marks_of_blockNest_direct names lf _ hy).1] at hν
      exact nomatch hν
  | _, _, _, _, _, B, _, .here, ν', θ, _,
      .nested (SΘ := SΘ) (RΘ := RΘ) (i := i) (κ := κ) hi hνp hΘ hRΘ R hR _ _ hκB, hds, hlf, hAll,
      hAllq, hAllL, ν, hRel, hP, nE, _, hrs, _, hE, f, g, hSg, hfg, hpu, _, hσ, _, hνB => by
    subst hσ hνB
    have htt : ∀ H' (ts : Args 0 [] ps) bs, RΘ H' ts.terms bs → SΘ ts.terms ts.terms :=
      fun H' ts bs hts => RunTelRel.fieldsRel hd (levelRel_isPer_lt hd _) hRΘ (fun _ => rfl) _ _
        hΘ (fun _ => rfl) H' ts.terms bs hts
    rcases hds.cons_inv.1 with hpl | hy
    · have h0 : B.nest mark (Nesting.liftN ps.length ν') =
          B.nest (fun _ => none) (Nesting.liftN ps.length ν') := by
        rw [hmark]
        exact Term.nest_marks_of_blockNest names lf (fun _ _ => rfl) _ B hpl
      have hAllB := Term.nest_all (p := fun Y : RunNestLeaf => ∀ B, RunLeafCongr sig ι (Y B))
        (mark := fun _ => none) (fun _ _ h => nomatch h) (Nesting.liftN_rel₃ ps.length hAll) B
      have hAllqB := Term.nest_all (p := RunLeafOfTypes sig ι)
        (mark := fun _ => none) (fun _ _ h => nomatch h) (Nesting.liftN_rel₃ ps.length hAllq) B
      have hAllLB := Term.nest_all (p := Term.LevelInvariant)
        (mark := fun _ => none) (fun _ _ h => nomatch h) (Nesting.liftN_rel₃ ps.length hAllL) B
      rw [← h0] at hAllB hAllqB hAllLB
      refine DesRel.cons_inv hE (hrs 0 hpl)
        (fun _ hΘE _ hBE hFE _ _ _ _ _ hκBE hSg => ?_) hSg
      have hSf := (AbstractionRel.of_obsEquiv (TelRel.isPer hd (levelRel_isPer_lt hd _)
        (fun _ => .plain) hΘE) (fun ts hts => have ⟨v, hv⟩ := hBE ts hts; ⟨v, hFE ts hts v hv⟩)
        hfg hSg.1).1
      have htE : ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms → _ := fun ts hts =>
        (TelRel.unique hd (levelRel_isPer_lt hd _) (TelRel.levelLe (Nat.le_max_left n nE) hΘ) _ _
          (TelRel.levelLe (Nat.le_max_right n nE) hΘE) _ _).1 hts
      refine ⟨SΘ, RΘ, R, i, hi, hΘ, DesRel.headTelRel hd (levelRel_isPer_lt hd _) hΘ hE, hRΘ,
        fun H o a ho hSo => ?_,
        fun ts hts => ⟨fun _ => ?_, fun y hy => (nomatch hpl.symm.trans hy)⟩⟩
      · cases hq : κ.quality with
        | prop =>
          refine RunAbstractionRel.of_irrelevant (fun H' ts bs hts => ?_) (hSo.1 hpu)
          obtain ⟨vB, hvB⟩ := hBE ts (htE ts (htt H' ts bs hts))
          exact (hR ts (htt H' ts bs hts)).irrelevant_of_prop hd hνp hAllqB
            ⟨vB, hvB, hq ▸ hκBE ts (htE ts (htt H' ts bs hts)) vB hvB⟩
        | type =>
          refine RunAbstractionRel.congr_computes (fun H' ts bs hts =>
            RunNestRel.congr_computes (hR ts (htt H' ts bs hts)) hAllB) (fun τ w => ?_)
            (hSo.1 hpu)
          rcases ho with ho | ho
          · exact nomatch ho
          · exact ho .here hq τ w
      · obtain ⟨vB, hvB⟩ := hBE ts (htE ts hts)
        have hRelB := Term.nest_rel_of_nest_eq (Nesting.liftN_rel₃ ps.length hRel) B h0
        refine RunNestRel.nestedRuns hd hord hr hb hbn hprop (hR ts hts) hAllB hAllqB hAllLB
          hRelB ?_ _
          (FieldRel.validEqTerm hd (hFE ts (htE ts hts) vB hvB) hvB (hSf ts ts (htE ts hts)))
        cases hP with
        | cons hν₁ _ _ =>
          rw [Term.nest_marks_of_blockNest names id (fun _ _ => rfl) _ B hpl] at hν₁
          exact absurd (hRelB.plain_of_plain hν₁) hνp
        | nested _ hB _ => exact hB _ _ ((TelRel.eqSubst_iff_plain hd hΘ ts ts).1 hts)
        | recursive hy₁ =>
          revert hpl hy₁
          simp only [Term.blockNest, Term.nest, Nest.marks]
          split <;> simp
    · have hmk : B.nest mark (Nesting.liftN ps.length ν') = .direct (lf D₀) := by
        rw [hmark]
        exact (Term.nest_marks_of_blockNest_direct names lf _ hy).1
      obtain ⟨hlc, hlq⟩ := hlf fun hpl => nomatch hpl.cons_inv.1.symm.trans hy
      have hRe : ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms →
          R ts.terms = lf D₀ (B.subst (Subst.append θ ts.toSubst)) := fun ts hts => by
        have key : ∀ {τ A Q}, RunNestRel sig ι P n (fun m _ => levelRel sig ι m) τ A Q →
            τ = .direct (lf D₀) → Q = lf D₀ A := by
          intro τ A Q h e
          cases h with
          | direct => cases e; rfl
          | _ => cases e
        exact key (hR ts hts) hmk
      refine ⟨SΘ, RΘ, R, i, hi, hΘ, DesRel.headTelRel hd (levelRel_isPer_lt hd _) hΘ hE, hRΘ,
        fun H o a ho hSo => ?_,
        fun ts hts => ⟨fun hpl => (nomatch hpl.symm.trans hy), fun y hy' => ?_⟩⟩
      · cases hq : κ.quality with
        | prop =>
          refine RunAbstractionRel.of_irrelevant (fun H' ts bs hts => ?_) (hSo.1 hpu)
          obtain ⟨k, hk⟩ := hκB ts (htt H' ts bs hts)
          exact (hR ts (htt H' ts bs hts)).irrelevant_of_prop hd hνp
            (by rw [hmk]; exact .direct (hlq D₀))
            ⟨_, hk.computes, k, hq ▸ hk⟩
        | type =>
          refine RunAbstractionRel.congr_computes (fun H' ts bs hts =>
            RunNestRel.congr_computes (hR ts (htt H' ts bs hts))
              (by rw [hmk]; exact .direct (hlc D₀)))
            (fun τ w => ?_) (hSo.1 hpu)
          rcases ho with ho | ho
          · exact nomatch ho
          · exact ho .here hq τ w
      · cases hy.symm.trans hy'
        refine ⟨hRe ts hts, ?_, hκB ts hts⟩
        cases hP with
        | cons hν₁ _ _ =>
          rw [(Term.nest_marks_of_blockNest_direct names id _ hy).1] at hν₁
          exact nomatch hν₁
        | nested hm _ _ =>
          rw [(Term.nest_marks_of_blockNest_direct names id _ hy).1] at hm
          exact absurd hm.symm ((Term.nest_marks_of_blockNest_direct names id _ hy).2 _)
        | recursive hy₁ _ hP' _ =>
          have e := (Term.nest_marks_of_blockNest_direct names id
            (Nesting.liftN ps.length ν) hy).1
          simp only [Term.nest, hy₁, id] at e
          cases e
          exact hP' _ _ ((TelRel.eqSubst_iff_plain hd hΘ ts ts).1 hts)
  | _, _, _, _, _, _, _, .there (d' := d') (ps' := ps') hp, _, _, _,
      .cons (B := B') (SΘ := SΘ) (κ := κ) _ hν hΘ _ F _ hF _ G hG hresp _, hds, hlf, hAll, hAllq,
      hAllL, _, hRel, hP, nE, _, hrs, _, hE, f, g, hSg, hfg, hpu, _, hσ, _, hνB => by
    have hpl : B'.blockNest names = .plain := hds.cons_inv.1.resolve_right fun hy => by
      rw [hmark, (Term.nest_marks_of_blockNest_direct names lf _ hy).1] at hν
      exact nomatch hν
    refine DesRel.cons_inv hE (hrs 0 hpl)
      (fun SΘE hΘE FE hBE hFE _ _ _ hGE hrespE _ hSg => ?_) hSg
    obtain ⟨hSf, hfgE⟩ := AbstractionRel.of_obsEquiv (TelRel.isPer hd (levelRel_isPer_lt hd _)
      (fun _ => .plain) hΘE) (fun ts hts => have ⟨v, hv⟩ := hBE ts hts; ⟨v, hFE ts hts v hv⟩)
      hfg hSg.1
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
        (hFB.levelLe (Nat.le_max_left n nE)) _ _).1 (hSf ts us htsE)
    obtain ⟨SΘ₁, RΘ₁, Rb, i, hi, hΘ₁, hΘE₁, hRΘ₁, hAbs, hN⟩ :=
      RunNestDesRel.nestedRuns (Pb := Pb) hd hord hr hb hbn hprop hmark hp (hG _ hAf) hds.cons_inv.2
      (fun hnp => hlf fun hpl' => hnp (hpl'.cons_inv.2))
      (Nesting.lift_rel₃ hAll) (Nesting.lift_rel₃ hAllq)
      (Nesting.lift_rel₃ hAllL) (Nesting.lift_rel₃ hRel)
      (by
        cases hP with
        | cons _ _ hG' => exact hG' _ _ (AbstractionRel.validEqTerm hd hΘ hF hAf)
        | nested _ _ hG' => exact hG' _ _
        | recursive _ _ _ hG' => exact hG' _ _)
      (fun i => hrs (i + 1)) (hGE _ hSf) ((hrespE _ _ hfgE g g).2 hSg.2) hfg.tail hpu hσ hνB
    refine ⟨SΘ₁, RΘ₁, Rb, i, hi, hΘ₁, hΘE₁, hRΘ₁, fun H o a ho hSo => hAbs H o a ho.tail ?_, hN⟩
    have hfo : AbstractionRel SΘ F (f d' ps') (o d' ps') :=
      (AbstractionRel.congr_computes hSp
        (fun ts hts => (hFv ts hts).imp fun _ h => h.2)
        ((ho.head (fun h => nomatch h) (by cases κ.quality <;> simp)).imp_right fun h =>
          ⟨fun _ _ => .rfl, h⟩)).1 hAf
    exact (hresp _ _ hfo H o a).2 hSo.2.2
  | _, _, _, _, _, _, _, .there (d' := d') (ps' := ps') hp, _, _, _,
      .nested (B := B') _ hν _ _ _ _ _ hG _, hds, hlf, hAll, hAllq, hAllL, _, hRel, hP,
      nE, rs, hrs, _, hE, f, g, hSg, hfg, hpu, _, hσ, _, hνB => by
    have ih := fun {G' : ObsRel} (hGE : DesRel sig ι nE (fun m _ => levelRel sig ι m) .type
        (fun i => rs (i + 1)) _ _ G') (hG'g : G' g g) =>
      RunNestDesRel.nestedRuns (Pb := Pb) hd hord hr hb hbn hprop hmark hp (hG (f d' ps'))
        hds.cons_inv.2 (fun hnp => hlf fun hpl' => hnp (hpl'.cons_inv.2))
        (Nesting.lift_rel₃ hAll) (Nesting.lift_rel₃ hAllq)
        (Nesting.lift_rel₃ hAllL) (Nesting.lift_rel₃ hRel)
        (by
          subst hmark
          cases hP with
          | cons hν₁ _ _ =>
            rcases hds.cons_inv.1 with hpl | hy
            · rw [Term.nest_marks_of_blockNest names id (fun _ _ => rfl) _ B' hpl] at hν₁
              exact absurd ((Term.nest_rel_of_nest_eq (Nesting.liftN_rel₃ _ hRel) B'
                (Term.nest_marks_of_blockNest names lf (fun _ _ => rfl) _ B' hpl)).plain_of_plain
                hν₁) hν
            · rw [(Term.nest_marks_of_blockNest_direct names id _ hy).1] at hν₁
              exact nomatch hν₁
          | nested _ _ hG' => exact hG' _ _
          | recursive _ _ _ hG' => exact hG' _ _)
        (fun i => hrs (i + 1)) hGE hG'g hfg.tail hpu hσ hνB
    cases hE with
    | cons hΘE FE hBE hFE _ _ _ hGE hrespE _ =>
      obtain ⟨hSf, hfgE⟩ := AbstractionRel.of_obsEquiv
        (TelRel.isPer hd (levelRel_isPer_lt hd _) (fun _ => .plain) hΘE)
        (fun ts hts => have ⟨v, hv⟩ := hBE ts hts; ⟨v, hFE ts hts v hv⟩) hfg hSg.1
      obtain ⟨SΘ₁, RΘ₁, Rb, i, hi, hΘ₁, hΘE₁, hRΘ₁, hAbs, hN⟩ :=
        ih (hGE _ hSf) ((hrespE _ _ hfgE g g).2 hSg.2)
      exact ⟨SΘ₁, RΘ₁, Rb, i, hi, hΘ₁, hΘE₁, hRΘ₁, fun H o a ho hSo => hAbs H o a ho.tail hSo.2, hN⟩
    | recursive _ _ _ _ _ _ hGE | nested _ _ _ _ _ _ hGE =>
      obtain ⟨SΘ₁, RΘ₁, Rb, i, hi, hΘ₁, hΘE₁, hRΘ₁, hAbs, hN⟩ := ih (hGE _) hSg.2
      exact ⟨SΘ₁, RΘ₁, Rb, i, hi, hΘ₁, hΘE₁, hRΘ₁, fun H o a ho hSo => hAbs H o a ho.tail hSo.2, hN⟩
termination_by structural _ _ _ _ _ _ _ _ _ _ _ h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => h

end

/-- The recursive result of a nested field whose type is an instance of a codata type that is plain
or recursive, at the top of its nesting: the field is the variable `0` of the branches, which the
observation by a recursive destructor rebinds to its result, at every point of the relation `C` that
the oracle `horacle` closes. -/
theorem RunsAs.nestedDirect (hd : sig.Distinct) (hord : sig.LiftsInOrder)
    (hr : v.recursion ∉ Mode.oneOne.erased)
    (hb : ρ₁.BlockShapes block)
    (hbn : ∀ E m, block E = some m → Shape.Motive.next m ≠ .self)
    {n : Nat} {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hI : decl.AsMany qs ls ps) {as : InstanceArgs 0 [] decl.uniformScope}
    (hadm : decl.constraint hI.inst)
    (hpre : ¬ (T.body hI.inst).Plain decl.names → sig.HasPrelude) {ns : List (Nest Name)}
    (C : Args 0 [] decl.varyingParams → Term 0 [] → RunRel → Prop)
    (horacle : ∀ bs t R, C bs t R → ∀ (d : Name) (p q ς : Grade) (ps₁ : List Parameter)
      (Ξ : Scope) (Θ : Telescope decl.levels Ξ ps₁) (B : Term decl.levels (Ξ.extend ps₁.length))
      (ψ : ResultOwnership Grade ps₁.length)
      (hpos : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ), p ∉ Mode.oneOne.erased →
      ∃ SΘ Rb i, sig.destructorCase D d = some i ∧
        TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain)
          ((Θ.substLevels hI.levelSubst).subst
            (hpos.obsSubstOf D qs ls ps (as.withVarying bs) t)) SΘ ∧
        (ρ ≠ .zero → ∃ RΘ, RunTelRel sig ι P n (fun m _ => levelRel sig ι m) (fun _ => .plain)
          ((Θ.substLevels hI.levelSubst).subst
            (hpos.obsSubstOf D qs ls ps (as.withVarying bs) t)) RΘ ∧
          ∀ H a, R H t a → RunAbstractionRel P i ψ ς RΘ Rb
            (t.observation D qs ls ps (as.withVarying bs) d ps₁) H a) ∧
        ∀ ts : Args 0 [] ps₁, SΘ ts.terms ts.terms →
          (B.blockNest decl.names ≠ .direct D →
            NestedRunsAt sig ι P v ρ₁ φ block ρ ϱ Ns₀ E₀ Hb
              (B.nest (fun _ => none)
                (Nesting.liftN ps₁.length (hpos.nesting (Nesting.ofArgs ns))))
              ((B.substLevels hI.levelSubst).subst
                (Subst.append (hpos.obsSubstOf D qs ls ps (as.withVarying bs) t) ts.toSubst))
              ((t.observation D qs ls ps (as.withVarying bs) d ps₁).subst ts.toSubst)
              (Rb ts.terms)) ∧
          (B.blockNest decl.names = .direct D →
            ∀ {Δ : Scope} {qs' : List Quality} {ls' : List (Level 0)} {ps' : List Grade}
              (cs : InstanceArgs 0 [] (Δ.extend decl.varying)),
              (B.substLevels hI.levelSubst).subst
                  (Subst.append (hpos.obsSubstOf D qs ls ps (as.withVarying bs) t) ts.toSubst) =
                .inst D qs' ls' ps' cs →
              C (cs.varying decl.varying)
                ((t.observation D qs ls ps (as.withVarying bs) d ps₁).subst ts.toSubst)
                (Rb ts.terms) ∧ (Rb ts.terms).Monotone))
    {bs : Args 0 [] decl.varyingParams} {t : Term 0 []} {R : RunRel} (hC : C bs t R)
    (hRm : R.Monotone) {e A' : Term 0 []} {mr : Lifting.Result 0}
    (hres : Term.NestedResult sig v ρ₁ φ (.inst ns) (.inst D qs ls ps (as.withVarying bs)) t e)
    (hL : Term.Lifts sig v ρ₁ (.inst ns) t (.inst D qs ls ps (as.withVarying bs)) A' mr)
    {σ : Shape} {π χ : Grade}
    (hsh : (Term.inst D qs ls ps (as.withVarying bs)).shape v
      (Signature.shapes v .oneOne Grade.run sig) block Nesting.plain (.inst ns) =
        some ⟨.lifting σ, π, χ⟩)
    (hrun : ∃ vA R', Computesι sig ι A' vA ∧ HasRun sig ι P vA R') (hval : ValidTerm₀ sig ι e A')
    {c : Nat} {H : Heap} (hHb : Hb.Extends H)
    (hc : π.run ≠ .zero → ∃ π' a, H[c]? = some (.cell π' a) ∧ R H t a) (ϖ : Multiplicity)
    (H₁ : Heap) (hH₁ : H.Extends H₁) :
    ∃ w H₂ tr, Eval P ϖ H₁ (c :: E₀) (Target.nested ρ ϱ σ Ns₀) w H₂ tr ∧ H₁.Extends H₂ ∧
      RunsAs sig ι P H₂ e w A' :=
  NestedRunsAt.inst_coind hd hord (fun _ => hr) hb hbn h hI hadm hpre C horacle
    (g := TargetRen.shift m₀ 1) (O := .var 0) (fun E => ∃ c, E = c :: E₀)
    (fun _ ⟨_, hE⟩ => hE ▸ ⟨fun x => ⟨x.addNat 1, rfl, List.getElem?_cons_succ⟩,
      fun _ => ⟨_, E₀, rfl, fun c' => ⟨⟨c', rfl⟩, fun _ _ _ _ _ hca hQm hQ =>
        Target.RunsTo.var_zero hQm hca hQ⟩⟩⟩)
    hC hres hL hsh hrun hval ⟨c, rfl⟩ hHb (fun _ hπ =>
      have ⟨_, _, hca, hRa⟩ := hc hπ
      Target.RunsTo.var_zero hRm hca hRa) ϖ H₁ hH₁

/-- The recursive result of a nested field at the top of its nesting, on the variable `0` of the
branches, which holds the address of its term: a type whose destructors are recursive is read
coinductively, at the instances that the support of its index relation holds, which the results of
its recursive destructors stay in. -/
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
    {top : Bool} (hP : NestPos sig ι EI top ν ν A A)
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
  have hfin : NestPos sig ι EI false ν ν A A → ∃ w H₂ tr,
      Eval P ϖ H₁ (c :: E₀) (Target.nested ρ ϱ σ Ns₀) w H₂ tr ∧ H₁.Extends H₂ ∧
        RunsAs sig ι P H₂ e w A' := fun hP' => by
    refine RunNestRel.nestedRuns hd hord hr hb hbn hprop hR hτ hτq hτl hν hP' t ht e A' mr _
        hres hL hsh hrun hval (TargetRen.shift m₀ 1) (c :: E₀)
        (fun x => ⟨x.addNat 1, rfl, List.getElem?_cons_succ⟩) H (.var 0) hHb (fun _ hπ => ?_) ϖ
        H₁ hH₁
    obtain ⟨π', a, hca, hRa⟩ := hc hπ
    exact Target.RunsTo.var_zero hmono hca hRa
  cases hR with
  | plain => exact hfin (by cases hν; cases hP; exact .plain)
  | direct => exact hfin (by cases hν; cases hP with | direct h => exact .direct h)
  | data h _ hA | dataProp h _ hA =>
    subst hA
    exact hfin (NestPos.false_of_data hd h hP)
  | @codataProp decl D T qs ls ps as _ _ h hI hA hadm hκ _ =>
    subst hA
    by_cases hpl : (T.body hI.inst).Plain decl.names
    · exact hfin (NestPos.false_of_plain hd h hI hpl hP)
    cases hν with
    | inst _ =>
    obtain ⟨_, _, _, ⟨⟩, -, -, -, hpre, -⟩ := hP.codata_inv hd h hI
    exact RunsAs.nestedDirect (n := n) hd hord hr hb hbn h hI (as := as.uniform decl.varying) hadm
      hpre (fun _ _ _ => True)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ hpos hpu => absurd (hprop h hI.toAsMany hadm hκ hpos) hpu)
      (bs := as.varying decl.varying) trivial hmono (by rwa [InstanceArgs.withVarying_split])
      (by rwa [InstanceArgs.withVarying_split]) (by rwa [InstanceArgs.withVarying_split]) hrun
      hval hHb hc ϖ H₁ hH₁
  | @codata decl D T qs ls ps as _ _ h hI hA hadm hκ hn Eb hEb hA₀ Sb hSb hrb hbb hm hcl =>
    subst hA
    by_cases hpl : (T.body hI.inst).Plain decl.names
    · exact hfin (NestPos.false_of_plain hd h hI hpl hP)
    cases hν with
    | inst hνs =>
    cases hτ with
    | inst hτs =>
    cases hτq with
    | inst hτqs =>
    cases hτl with
    | inst hτls =>
    cases hτm with
    | inst hτms =>
    obtain ⟨hdecl, hT, rfl⟩ := id h
    obtain ⟨_, _, _, ⟨⟩, -, -, hD, hpre, P', hP', hu, hS⟩ := hP.codata_inv hd h hI
    have hnd := TypeDeclaration.codataTypes_nodup (hd.nodup hdecl)
    let Xr : RunBlockFamily :=
      (Family.gfp Eb (CodataType.runBlockStep decl.codataTypes Sb)).restrict Eb
    have hXr : Xr.Respects Eb := Family.Respects.restrict hEb.isPer Family.gfp_respects
    have hcongr : ∀ y B, RunLeafCongr sig ι (Xr.leaf sig ι y B) := fun _ _ H a a' w hc =>
      forall_congr' fun _ => imp_congr_right fun _ => RunRel.computed_leafCongr _ H a a' w hc
    have htypes : ∀ y, RunLeafOfTypes sig ι (Xr.leaf sig ι y) := fun _ B _ _ _ hl w hw => by
      obtain ⟨_, -, hEB, hg⟩ := hl B (.refl B)
      obtain ⟨T', hT', rfl, -⟩ := Family.gfp_consistent hm _ B hEB _ hg
      obtain ⟨ls', as', hls', rfl⟩ := hEb.support _ _ hEB
      cases Computesι.det hd (Whnf.inst ..).computes hw
      have hk := Term.IsTypeOfSort.inst (sig := sig) h.1
        (TypeDeclaration.codata_name_mem_names hT') (hI.levelEquiv hls'.symm) (as := as') rfl
      rw [show (hI.levelEquiv hls'.symm).sort.quality = .type from hκ] at hk
      exact ⟨_, hk⟩
    have hleafMono : ∀ B, (Xr.leaf sig ι T.name B).Monotone := fun _ _ _ hH _ _ hl A₁ hA₁ => by
      obtain ⟨u, hu, hEA, hg⟩ := hl A₁ hA₁
      obtain ⟨ls', as', hls', rfl⟩ := hEb.support _ _ hEA
      have hls'' := hls'.symm.getFin hI.levels (hI.levelEquiv hls'.symm).levels
      have hR' : RunNestRel sig ι P n (fun m _ => levelRel sig ι m) (.inst _) _ _ :=
        .codata h (hI.levelEquiv hls'.symm) rfl hadm hκ
          ((Level.closedValue_subst_equiv hls'' _) ▸ hn) Eb (hEb.ofListEquiv hls'.symm) hEA Sb hSb
          hrb hbb hm ((Level.closedValue_subst_equiv hls'' _) ▸ hcl)
      obtain ⟨u', hu', hg'⟩ := levelRel_runNest_mono hd hR' (.inst hτms) hH ⟨u, hu, hg⟩
      exact ⟨u', hu', hEA, hg'⟩
    obtain ⟨Es, Ss, hEs, hEsA, hSs, hrs, hms, w₀, hw₀, hrel₀⟩ := ValidTerm₀.codata_inv hd h hI hκ ht
    let Xs : BlockFamily := (Family.gfp Es (CodataType.blockStep decl.codataTypes Ss)).restrict Es
    have hXs : Xs.Respects Es := Family.Respects.restrict hEs.isPer Family.gfp_respects
    have hYs : ∀ B a a' b b', (∀ w, Computesι sig ι a w ↔ Computesι sig ι a' w) →
        (∀ w, Computesι sig ι b w ↔ Computesι sig ι b' w) →
        (Xs.leaf sig ι T.name B a b ↔ Xs.leaf sig ι T.name B a' b') := fun _ _ _ _ _ ha hb =>
      ⟨fun H A₁ hA₁ => have ⟨v, w, hv, hw, hx⟩ := H A₁ hA₁; ⟨v, w, (ha v).1 hv, (hb w).1 hw, hx⟩,
        fun H A₁ hA₁ => have ⟨v, w, hv, hw, hx⟩ := H A₁ hA₁; ⟨v, w, (ha v).2 hv, (hb w).2 hw, hx⟩⟩
    refine RunsAs.nestedDirect (n := n) hd hord hr hb hbn h hI (as := as.uniform decl.varying) hadm
      hpre
      (fun bs t' R' => ∃ B, P' T.name B B ∧
        Term.LevelEquiv B (.inst T.name qs ls ps ((as.uniform decl.varying).withVarying bs)) ∧
        Eb T.name B B ∧ (∀ H a, R' H t' a → Xr.leaf sig ι T.name B H t' a) ∧
        TermRel.computed sig ι (fun v w => Xs T.name B (v, w)) t' t')
      (fun bs t' R' ⟨B, hPB, e, hEbB, hRl, w₁, w₂, hc₁, hc₂, hEsB, hg⟩ d p q ς ps₁ Ξ Θ B' ψ hpos
          hpu => ?_)
      (bs := as.varying decl.varying)
      ⟨_, hP', by rw [InstanceArgs.withVarying_split]; exact .refl _, hA₀,
        fun H a ⟨u, hu, hg⟩ A₁ hA₁ =>
          have hAA := hEb.levelEquiv _ _ _ _ hA₀ hA₁
          ⟨u, hu, (hEb.isPer _).right hAA, (Family.gfp_respects _ _ _ hAA _).1 hg⟩,
        w₀, w₀, hw₀, hw₀, hEsA, hrel₀⟩
      hmono (by rwa [InstanceArgs.withVarying_split]) (by rwa [InstanceArgs.withVarying_split])
      (by rwa [InstanceArgs.withVarying_split]) hrun hval hHb hc ϖ H₁ hH₁
    obtain ⟨lB, aB, rfl, hlB, haB⟩ := e.inst_inv_right
    have hIB := hI.levelEquiv hlB.symm
    cases Computesι.det hd hc₁ hc₂
    obtain ⟨o, o₂, hw₁, hw₂, hSo⟩ := CodataType.blockRel_unfold hms hnd hT hEsB hg
    cases hw₁.unique hw₂
    have hSo' := (hrs _ Family.gfp_respects T hT _ hEsB o o).1 hSo
    have hDes := hSs Xs hXs T hT lB hIB aB hEsB
    have hfg := ObsEquiv.of_computes (s := .type) hd h hI.toAsMany hIB.levelSubst (ls := ls)
      (as := (as.uniform decl.varying).withVarying bs) hc₁ hw₁
    have hrsB : ∀ i, ((T.body hI.inst).substLevels hIB.levelSubst).nestAt decl.names i = .plain →
        ((T.body hI.inst).nestAt decl.names i).map (Xs.leaf sig ι) = .plain := fun i hi => by
      rw [Destructors.nestAt, Destructors.nest_substLevels] at hi
      rw [Destructors.nestAt, hi]
      rfl
    obtain ⟨SΘ, RΘ, Rb, i, hi, hΘ, ⟨SΘE, hΘE, hinc⟩, hRΘ, hAbs, hN⟩ := RunNestDesRel.nestedRuns hd
      hord hr hb hbn hprop rfl (hpos.substLevels hIB.levelSubst) (hSb Xr hXr T hT lB hIB aB hEbB)
      (hD.substLevels _) (fun _ => ⟨hcongr, htypes⟩) (Nesting.ofArgs_rel₃ hτs)
      (Nesting.ofArgs_rel₃ hτqs) (Nesting.ofArgs_rel₃ hτls) (Nesting.ofArgs_rel₃ hνs)
      (hS T hT lB lB hIB aB aB hPB) hrsB hDes hSo' hfg hpu
      (funext fun _ => funext fun x => (hpos.obsSubst_posSubstLevels _ _ _ x).symm)
      (hpos.nest_substLevels _ _)
    refine ⟨SΘ, Rb, i, hi, Destructors.Pos.telRel_atLevels hd hIB hlB haB hpos hΘ,
      fun _ => ⟨RΘ, RunTelRel.levelEquiv hd (levelRel_levelInvariant_lt hd n) hRΘ
        (hpos.telescope_atLevels hIB hlB haB) (fun _ => .plain), fun H a hRa => ?_⟩,
      fun ts hts => ⟨fun hne => ?_, fun hB' _ _ _ _ cs e' => ?_⟩⟩
    · obtain ⟨u, hu, -, hgu⟩ := hRl H a hRa _ (.refl _)
      obtain ⟨o', hco, hSo''⟩ := CodataType.runBlockRel_unfold hm hnd hT hEbB hgu
      exact hAbs H o' a (ObsEquiv.of_computes hd h hI.toAsMany _ hu hco)
        ((hrb _ Family.gfp_respects T hT _ hEbB H o' a).1 hSo'')
    · exact NestedRunsAt.levelEquiv hd ((hN ts hts).1 ((Term.blockNest_substLevels _ _ B').trans
        ((hD.pos hpos).resolve_right hne))) (Destructors.Pos.result_atLevels hIB hlB haB hpos ts)
    · have hBd := (Term.blockNest_substLevels _ hIB.levelSubst B').trans hB'
      obtain ⟨hRb, hPb, k, hk⟩ := (hN ts hts).2 T.name hBd
      obtain ⟨_, -, h₁, -⟩ := hu hpl _ _ _ hPb
      have f₁ := Destructors.Pos.result_atLevels (D := T.name) (t := t') hIB hlB haB hpos ts
      rw [e'] at f₁
      have hσ : (fun {_} x => (hpos.substLevels hIB.levelSubst).obsSubst
          (t'.observation T.name qs ls ps ((as.uniform decl.varying).withVarying bs)) aB.toSubst x :
            Subst 0 [] Ξ) =
          fun {_} x => hpos.obsSubst
            (t'.observation T.name qs ls ps ((as.uniform decl.varying).withVarying bs)) aB.toSubst x
          := by
        funext _ x
        exact hpos.obsSubst_posSubstLevels _ _ _ x
      have hEbB' := hcl hpl lB hIB aB hEbB _ hrsB _ hDes _ _ hSo' hfg
        (hpos.substLevels hIB.levelSubst) hBd SΘE (hσ ▸ hΘE) ts (hinc _ _ hts)
      rw [hσ] at hEbB'
      obtain ⟨ls'', as'', hls'', he''⟩ := hEb.support _ _ hEbB'
      rw [he''] at hk
      have hk' := Term.IsTypeOfSort.inst (sig := sig) h.1
        (TypeDeclaration.codata_name_mem_names hT) (hI.levelEquiv hls''.symm) (as := as'') rfl
      have hq : hpos.sort.quality = .type := by
        have hq' := (hk.unique hd hk').1
        rw [Destructors.Pos.sort_substLevels] at hq'
        exact hq'.trans hκ
      have hst := DesRel.recursiveAt hd hIB.levelSubst hYs (T.body hI.inst) hDes hSo'
        hfg hpos hq (by
          show ((T.body hI.inst).nestAt decl.names hpos.index).map _ = _
          rw [hpos.nestAt_index, hB']
          rfl) SΘE hΘE ts (hinc _ _ hts)
      refine ⟨⟨_, hPb, h₁.withVarying_of_inst f₁, hEbB', fun H a hRa => hRb ▸ hRa,
        hst _ (.refl _)⟩, hRb ▸ hleafMono _⟩

end

end Sic.Core
