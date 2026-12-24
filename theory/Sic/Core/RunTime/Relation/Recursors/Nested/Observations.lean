module

public import Sic.Core.Meaning.RunTime.Monotonicity
public import Sic.Core.RunTime.Relation
import Sic.Core.Erasure.Renaming
import Sic.Core.Meaning.Equality.Nesting
import Sic.Core.Meaning.Uniqueness.Per
import Sic.Core.RunTime.Monotonicity
import Sic.Core.RunTime.Relation.DeclaredTypes
import Sic.Core.RunTime.Relation.Recursors.Nested.Branches
import Sic.Core.RunTime.Subsumption
import Sic.Core.Soundness.Recursors.Nested

/-!
# Observations of a Nested Result at Run Time

This module states when the recursive result of a nested field runs, on a path from the field, and
how an observation of the corecursor that the evaluation builds for it runs, by the branch built
for the destructor observed.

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

variable (v : Lifting.Variables) (ρ₁ : Lifting 0 [] []) (φ : BlockResults 0 [])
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
  {ρ₁ : Lifting 0 [] []} {φ : BlockResults 0 []} {block : Name → Option Shape.Motive}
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

end

/-! ## Branches Observed

An observation of a corecursor whose branches are built from a shape evaluates the body of the shape
of the destructor, on the path of the destructor lifted, and resumes its value when the shape stands
at the top. -/

theorem Shape.obs_branch {P : Program}
    {v : Lifting.Variables} {ρ ϱ : Multiplicity} {m₀ : Nat} {Ns₀ : TargetBranches m₀}
    {E₀ : List Nat} {top : Bool} {σ rest : Shape} {k i m : Nat} {g : TargetRen m m₀}
    {O : Target m} {ps₁ ps₁' : List Parameter} {p' ς ς' χ : Grade} {next : Shape.Next}
    {fac : Grade} {ψ : ResultOwnership Grade ps₁.length}
    {ψ' : ResultOwnership Grade ps₁'.length}
    (hdrop : σ.drop k = .cons i ps₁.length p'.run (fun j => ps₁[j].usage.run)
      (fun j => ps₁[j].requirement.run)
      (fun j => ((Mode.oneOne ⊙ p').grade * (ps₁[j].scale (v.recursion * fac)).usage).run)
      (fun j => ps₁[j].requirement.run) ((Lifting.resultOwnership χ _).map Grade.run)
      v.requirement.run (ψ.map Grade.run) ς.run next rest)
    (hp' : p' ∉ Mode.oneOne.erased) (hς' : ς' = v.requirement)
    (hps' : ps₁' = ps₁.map (Parameter.scale (v.recursion * fac)))
    (hψ' : (⟨_, ψ'⟩ : Σ c, ResultOwnership Grade c) =
      ⟨ps₁.length, Lifting.resultOwnership χ ps₁.length⟩)
    {Ec : List Nat} {H : Heap} {a : Nat}
    (hcell : H[a]? = some (.corec m Ec (σ.branches top ρ ϱ O (Ns₀.rename g)) [] [] []))
    (hE : ∀ x : Fin m₀, ∃ y : Fin m, g x = some y ∧ Ec[(y : Nat)]? = E₀[(x : Nat)]?)
    {Q : RunRel} {t : Term 0 []}
    (hO : ρ ≠ .zero → fac.run ≠ .zero → O.RunsTo P Q t Ec H)
    {Rb : Terms 0 [] → RunRel} {f : Term 0 (Scope.extend [] ps₁.length)} {ts : Args 0 [] ps₁}
    {H' : Heap} (hH' : H.Extends H') {bs : List Nat} (hlen : bs.length = ps₁.length)
    (hAbs : ρ ≠ .zero → fac.run ≠ .zero → ∃ RΘ,
      (∀ H a, Q H t a → RunAbstractionRel P i ψ ς RΘ Rb f H a) ∧
      ∀ H'', H'.Extends H'' → ∀ as : List Nat, as.length = ps₁.length →
        (∀ l (h : l < ps₁.length), ps₁[l].usage.run ≠ .zero → as[l]? = bs[l]?) →
        RΘ H'' ts.terms as)
    (ϖ : Multiplicity) :
    ∃ (m' : Nat) (g' : TargetRen m' m₀) (E' : List Nat) (O' : Target m') (Hd : Heap),
      (∀ x : Fin m₀, ∃ y : Fin m', g' x = some y ∧ E'[(y : Nat)]? = E₀[(x : Nat)]?) ∧
      H'.Extends Hd ∧
      (ρ ≠ .zero → fac.run ≠ .zero → O'.RunsTo P (Rb ts.terms) (f.subst ts.toSubst) E' Hd) ∧
      ∀ w H₃ tr, Eval P ϖ Hd E' (next.body ρ ϱ O' (Ns₀.rename g')) w H₃ tr → ∀ w' H₄,
        EvalResume H₃ m Ec (σ.branches top ρ ϱ O (Ns₀.rename g))
          (if top then next.resumption else .none)
          ((Lifting.resultOwnership χ ps₁.length).map Grade.run) w w' H₄ →
        EvalObs P ϖ H' a k (ψ'.map Grade.run) ς'.run (ps₁'.map (·.usage.run))
          (ps₁'.map (·.requirement.run)) bs w' H₄ tr := by
  subst hς' hps'
  have hP := Shape.branches_get top ρ ϱ O (Ns₀.rename g) k σ hdrop
  have hprun : p'.run ≠ .zero := fun h0 => hp' ((Mode.erased_values.1 p').2 h0)
  let c := ps₁.length
  let πs' : Fin c → Multiplicity := fun j =>
    ((Mode.oneOne ⊙ p').grade * (ps₁[j].scale (v.recursion * fac)).usage).run
  refine ⟨m + (0 + c), fun x => (g x).bind (TargetRen.shift m (0 + c)),
    (List.range' H'.length ([] ++ bs).length).reverse ++ Ec,
    .obs (O.rename (TargetRen.shift m (0 + c))) i (ψ.map Grade.run) ς.run
      (Targets.ofVars (fun j => ps₁[j].usage.run) (fun j => ps₁[j].requirement.run)
        (Shape.argVar m c)),
    H'.bind ((List.ofFn (Fin.elim0 : Fin 0 → Multiplicity) ++ List.ofFn πs').map (ϖ * ·))
      ([] ++ bs), fun x => ?_, List.prefix_append _ _, fun hρ hf => ?_,
    fun w H₃ tr hev w' H₄ hr => ?_⟩
  · obtain ⟨y, hy, he⟩ := hE x
    refine ⟨y.addNat (0 + c), by simp only [hy]; rfl, ?_⟩
    have e : ((y.addNat (0 + c) : Fin _) : Nat) = (y : Nat) + ([] ++ bs).length := by
      show (y : Nat) + (0 + ps₁.length) = (y : Nat) + bs.length
      rw [Nat.zero_add, hlen]
    rw [e, List.getElem?_reverse_range'_append_right]
    exact he
  · obtain ⟨RΘ, hAbs, hrel⟩ := hAbs hρ hf
    intro m'' f' E'' hE''
    exact Target.RunsTo.obs_args
      (πs := (List.ofFn (Fin.elim0 : Fin 0 → Multiplicity) ++ List.ofFn πs').map (ϖ * ·))
      (hO hρ hf) hAbs ts hH' hlen (by simp [hlen]; rfl) hrel f' E'' hE''
  · have hbody : (if p'.run = .zero then (.erased : Target (m + (0 + c))) else
        next.body ρ ϱ (.obs (O.rename (TargetRen.shift m (0 + c))) i (ψ.map Grade.run) ς.run
          (Targets.ofVars (fun j => ps₁[j].usage.run) (fun j => ps₁[j].requirement.run)
            (Shape.argVar m c))) ((Ns₀.rename g).rename (TargetRen.shift m (0 + c)))) =
        next.body ρ ϱ (.obs (O.rename (TargetRen.shift m (0 + c))) i (ψ.map Grade.run) ς.run
          (Targets.ofVars (fun j => ps₁[j].usage.run) (fun j => ps₁[j].requirement.run)
            (Shape.argVar m c)))
          (Ns₀.rename fun x => (g x).bind (TargetRen.shift m (0 + c))) := by
      simp only [hprun, ↓reduceIte]
      rw [TargetBranches.rename_rename]
    refine .beta (hH'.getElem? hcell) hP rfl hlen
      (fun j => j.elim0) (fun j => ?_) (fun j => j.elim0) (fun j => ?_)
      (congrArg (fun x : Σ c, ResultOwnership Grade c =>
        (⟨x.1, x.2.map Grade.run⟩ : Σ c, ResultOwnership Multiplicity c)) hψ')
      (Multiplicity.le_refl' _) (hbody ▸ hev) hr
    · refine ⟨_, ?_, Multiplicity.le_refl' _⟩
      simp only [List.map_map, List.getElem?_map, Mode.grade_odot_of_not_erased p' hp',
        Grade.modality.semiring.one_mul, List.getElem?_eq_getElem j.isLt]
      rfl
    · refine ⟨_, ?_, Multiplicity.le_refl' _⟩
      simp only [List.map_map, List.getElem?_map, List.getElem?_eq_getElem j.isLt]
      rfl

end Sic.Core
