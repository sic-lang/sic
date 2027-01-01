module

public import Sic.Core.Lifting.Shape
public import Sic.Core.Results.Positions
public import Sic.Core.Syntax.Grades

/-!
# Recursive Results

This module defines the recursive results of the fields of a constructor, which a branch of a
recursor binds after the fields: a result for each recursive field, of the motive of its type at the
field, and one for each field nested below a codata type, of the type of the field lifted at the
field, where each type of the block has its motive.

The nesting of the fields, which the declaration gives, tells which fields are recursive, which are
nested, and where the types of the block are in the types of the nested ones.
The grades of the recursive results, which the usage of a branch of a recursor reads, are at the
positions of these fields.
The results are a relation, as the lifting is: a nested field whose type has no lifting, since the
signature does not declare it, has no result.

The computation of a recursor on a constructor gives these results their terms: the recursor on the
term of a recursive field, and, for the term of a nested field, the corecursor of the lifting of its
type, whose branches are the results of the observations of the term, down to the terms of the types
of the block.
The result of an observation follows the result of its destructor at the arguments of the instance,
which is not a part of the type of the field, so that these terms are a relation by rules too.

The RFC names the variables, so that the type of a field is a type in the context of the fields and
of the results, and writes the result `ℱ(D, t)` of a term of a type of the block for any `ℱ`.
With de Bruijn indices, `ℱ` at a type is a term over a variable, renamed under the arguments of a
destructor, and the types of the fields are renamed in the scope of all the fields, and the lifting
of the block is taken under the fields and weakened under each result.

ADE have no declared types, and no recursive results of this form.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {k : Nat}

/-! ## Block of a Recursor

The lifting of the block of a recursor gives each type of the block its motive. -/

/-- The lifting of the scope of a recursor in itself, which lifts no variable and gives the types of
the block whose names are `names` their motives in `C̄`, over the `n` parameters that vary `Θ` and
the instance at the uniform arguments of `ā` and at the new variables of these parameters, of the
factor `11ᵖ`, since its recursive result is the recursor on the field. -/
def Lifting.ofMotives {Γ Δ : Scope} (names : List Name) (qs : List Quality) (ls : List (Level k))
    (ps : List Grade) {n : Nat} (Θ : Telescope k Γ (List.replicate n ⟨.zero, .zero⟩))
    (as : InstanceArgs k Γ (Δ.extend n)) (l : Level k) (χ : Grade) (Cs : Motives k Γ) :
    Lifting k Γ Γ where
  ren := fun x => x
  motive := fun _ => none
  block := fun D =>
    if D ∈ names then
      match Cs.get (names.idxOf D) with
      | some ⟨n', C⟩ =>
        if h : n' = (List.replicate n (⟨.zero, .zero⟩ : Parameter)).length then
          some ⟨n, Θ, .inst D qs ls ps (as.boundVarying n), h ▸ C, l, .linearLinear, χ⟩
        else none
      | none => none
    else none

/-- The lifting of the scope of the branches of a recursor on the block `decl`, at the instance
`s̄', l̄', p̄'` of its variables that `hI` gives and the arguments `ā`: the scope of the recursor
extended by the parameters that vary, in which the types of the block have their motives in `C̄`, at
the uniform arguments of `ā` and at the new variables of these parameters. -/
def TypeDeclaration.motivesLifting {Γ : Scope} (decl : TypeDeclaration) {qs : List Quality}
    {ls : List (Level k)} {ps : List Grade} (hI : decl.AsMany qs ls ps)
    (as : InstanceArgs k Γ decl.scope) (l : Level k) (χ : Grade) (Cs : Motives k Γ) :
    Lifting k (Γ.extend decl.varyingParams.length) (Γ.extend decl.varyingParams.length) :=
  Lifting.ofMotives decl.names qs ls ps
    (hI.varyingTelescope (as.boundVarying decl.varying))
    (as.boundVarying decl.varying) l χ (Cs.rename (Ren.weakenN _))

theorem Lifting.ofMotives_block_inv {Γ Δ : Scope} {names : List Name} {qs : List Quality}
    {ls : List (Level k)} {ps : List Grade} {n : Nat}
    {Θ : Telescope k Γ (List.replicate n ⟨.zero, .zero⟩)} {as : InstanceArgs k Γ (Δ.extend n)}
    {l : Level k} {χ : Grade} {Cs : Motives k Γ} {D : Name} {b : Lifting.BlockMotive k Γ Γ}
    (h : (Lifting.ofMotives names qs ls ps Θ as l χ Cs).block D = some b) :
    D ∈ names ∧ ∃ C, Cs.get (names.idxOf D) = some ⟨_, C⟩ ∧
      b = ⟨n, Θ, .inst D qs ls ps (as.boundVarying n), C, l, .linearLinear, χ⟩ := by
  unfold Lifting.ofMotives at h
  by_cases hD : D ∈ names
  · simp only [hD, ↓reduceIte] at h
    split at h
    · next n' C hC =>
      split at h
      · next hn =>
        subst hn
        exact ⟨hD, C, hC, (Option.some.inj h).symm⟩
      · cases h
    · cases h
  · simp only [hD, ↓reduceIte] at h
    cases h

/-- The lifting of the motives reads only the uniform arguments of the instance. -/
theorem Lifting.ofMotives_of_uniform {Γ Δ : Scope} (names : List Name) (qs : List Quality)
    (ls : List (Level k)) (ps : List Grade) {n : Nat}
    (Θ : Telescope k Γ (List.replicate n ⟨.zero, .zero⟩)) {as as' : InstanceArgs k Γ (Δ.extend n)}
    (l : Level k) (χ : Grade) (Cs : Motives k Γ) (h : as.uniform n = as'.uniform n) :
    Lifting.ofMotives names qs ls ps Θ as l χ Cs =
      Lifting.ofMotives names qs ls ps Θ as' l χ Cs := by
  unfold Lifting.ofMotives
  rw [InstanceArgs.boundVarying_of_uniform h]

/-! ## Types of the Fields

The types of the fields are read in the scope of all the fields of the constructor. -/

/-- The types of the entries of the telescope `Θ`, in order, each in the scope of all the entries.
-/
def Telescope.types : {Γ : Scope} → {ps : List Parameter} → Telescope k Γ ps →
    Terms k (Γ.extend ps.length)
  | _, [], .nil => .nil
  | _, _ :: ps, .cons _ _ A Θ => .cons (A.rename (Ren.weakenN (ps.length + 1))) Θ.types

theorem Telescope.get_types_isSome : {Γ : Scope} → {ps : List Parameter} →
    (Θ : Telescope k Γ ps) → (l : Nat) → (Θ.types.get l).isSome ↔ l < ps.length
  | _, [], .nil, _ => by simp [Telescope.types, Terms.get]
  | _, _ :: _, .cons _ _ _ _, 0 => by simp [Telescope.types, Terms.get]
  | _, _ :: _, .cons _ _ _ Θ, l + 1 => by
    simp only [Telescope.types, Terms.get, List.length_cons, Nat.add_lt_add_iff_right]
    exact Telescope.get_types_isSome Θ l

/-! ## Recursive Results

The types of the recursive results follow the nesting of the fields, one for each field whose
nesting has a position. -/

/--
The recursive results `Θ'` of the fields `x̄`, whose types are `Ā`, whose nestings are `λ̄` and
whose entries have the parameters `ps`, in a signature, where `ρ` gives the types of the block their
motives and `v` the variables of the liftings, with their factors `πs`, which multiply the uses of
the results.
-/
inductive Terms.ResultTypes (sig : Signature) (v : Lifting.Variables) :
    {Δ' Δ : Scope} → Lifting k Δ' Δ → List (Nest Name) → List Parameter → Terms k Δ → Terms k Δ →
      {ps' : List Parameter} → Telescope k Δ' ps' → List Grade → Prop where
  /-- No field.
  RFC: `\uparrow_{\Theta\varepsilon}` -/
  | nil {Δ' Δ : Scope} {ρ : Lifting k Δ' Δ} : Terms.ResultTypes sig v ρ [] [] .nil .nil .nil []
  /-- A field without position, which has no result.
  RFC: `\uparrow_{\Theta\bot}` -/
  | plain {Δ' Δ : Scope} {ρ : Lifting k Δ' Δ} {ns : List (Nest Name)} {p : Parameter}
      {ps ps' : List Parameter} {A x : Term k Δ} {As xs : Terms k Δ} {Θ' : Telescope k Δ' ps'}
      {πs : List Grade} (h : Terms.ResultTypes sig v ρ ns ps As xs Θ' πs) :
      Terms.ResultTypes sig v ρ (.plain :: ns) (p :: ps) (.cons A As) (.cons x xs) Θ' πs
  /-- A recursive field `x` of the type `D` of the block: `y : C_D[x / z]`, the motive of `D` at the
  field, with the factor `11ᵖ`, since the recursion is on the field itself.
  RFC: `\uparrow_{\Theta T}` -/
  | recursive {Δ' Δ : Scope} {ρ : Lifting k Δ' Δ} {D : Name} {ns : List (Nest Name)}
      {p : Parameter} {ps ps' : List Parameter} {x : Term k Δ} {As xs : Terms k Δ}
      {b : Lifting.BlockMotive k Δ' Δ} {qs : List Quality} {ls : List (Level k)}
      {ps₀ : List Grade} {Ξ : Scope} {as : InstanceArgs k Δ (Ξ.extend b.varying)}
      {Θ' : Telescope k (.var :: Δ') ps'} {πs : List Grade}
      (hD : ρ.block D = some b) (h : Terms.ResultTypes sig v ρ.weaken ns ps As xs Θ' πs) :
      Terms.ResultTypes sig v ρ (.direct D :: ns) (p :: ps) (.cons (.inst D qs ls ps₀ as) As)
        (.cons x xs)
        (.cons Grade.zero p (b.motive.motiveAt ((as.varying b.varying).rename ρ.ren)
          (x.rename ρ.ren)) Θ')
        (Grade.linearLinear :: πs)
  /-- A nested field `x : A`, whose nesting is that of an instance: `y : A'`, the type `A` lifted at
  the field, with the factor `π` of the lifting.
  RFC: `\uparrow_{\Theta\lambda}` -/
  | nested {Δ' Δ : Scope} {ρ : Lifting k Δ' Δ} {ms ns : List (Nest Name)} {p : Parameter}
      {ps ps' : List Parameter} {A x : Term k Δ} {As xs : Terms k Δ} {A' : Term k Δ'}
      {m : Lifting.Result k} {Θ' : Telescope k (.var :: Δ') ps'} {πs : List Grade}
      (hA : Term.Lifts sig v ρ (.inst ms) (x.rename ρ.ren) A A' m)
      (h : Terms.ResultTypes sig v ρ.weaken ns ps As xs Θ' πs) :
      Terms.ResultTypes sig v ρ (.inst ms :: ns) (p :: ps) (.cons A As) (.cons x xs)
        (.cons Grade.zero p A' Θ') (m.factor :: πs)

/-- The recursive results `Θ'` of the fields of the constructor `c` at the instance `I`, at the
levels `ls` and at the arguments `ā`, in a block whose types have the names `names`, in the scope
`Γ` extended by its fields, where `ρ` gives the types of the block their motives in `Γ`, with their
factors `πs`, one for each result. -/
def Constructor.ResultTypes {j g k' : Nat} {Δ Γ : Scope} (sig : Signature) (v : Lifting.Variables)
    (c : Constructor j g k' Δ) (I : Instance j g) (names : List Name) (ls : Fin k' → Level k)
    (as : InstanceArgs k Γ Δ) (ρ : Lifting k Γ Γ) {ps' : List Parameter}
    (Θ' : Telescope k (Γ.extend (c.params I).length) ps') (πs : List Grade) : Prop :=
  Terms.ResultTypes sig v (ρ.liftN (c.params I).length) ((c.fields I).nest names) (c.params I)
    (c.fieldsAt I ls as).types (Args.bound (Γ := Γ) (c.params I)).terms Θ' πs

theorem Terms.ResultTypes.params_eq {sig : Signature} {v : Lifting.Variables} :
    {Δ' Δ : Scope} → {ρ : Lifting k Δ' Δ} → {ns : List (Nest Name)} → {ps : List Parameter} →
      {As xs : Terms k Δ} → {ps' : List Parameter} → {R : Telescope k Δ' ps'} → {πs : List Grade} →
      Terms.ResultTypes sig v ρ ns ps As xs R πs → ps' = Telescope.nestResultParams ns ps
  | _, _, _, _, _, _, _, _, _, _, .nil => rfl
  | _, _, _, _, _, _, _, _, _, _, .plain h => h.params_eq
  | _, _, _, _, _, _, _, _, _, _, .recursive _ h => congrArg _ h.params_eq
  | _, _, _, _, _, _, _, _, _, _, .nested _ h => congrArg _ h.params_eq

theorem Terms.ResultTypes.length_factors {sig : Signature} {v : Lifting.Variables} :
    {Δ' Δ : Scope} → {ρ : Lifting k Δ' Δ} → {ns : List (Nest Name)} → {ps : List Parameter} →
      {As xs : Terms k Δ} → {ps' : List Parameter} → {R : Telescope k Δ' ps'} → {πs : List Grade} →
      Terms.ResultTypes sig v ρ ns ps As xs R πs →
        πs.length = (Telescope.nestResultParams ns ps).length
  | _, _, _, _, _, _, _, _, _, _, .nil => rfl
  | _, _, _, _, _, _, _, _, _, _, .plain h => h.length_factors
  | _, _, _, _, _, _, _, _, _, _, .recursive _ h => congrArg (· + 1) h.length_factors
  | _, _, _, _, _, _, _, _, _, _, .nested _ h => congrArg (· + 1) h.length_factors

/-! ## Grades of the Recursive Results

The grades of the recursive results are read at the positions of the fields that they follow, and
extend the vectors of grades of a branch. -/

/-- `e_b`: the grade of the recursive result of the field at each position `b` of the fields whose
nestings are `λ̄`, the first field at `0`, read from the grades `es` of the recursive results in
order. -/
def Telescope.resultGrades : List (Nest Name) → List Grade → Nat → Grade
  | .plain :: _, _, 0 => Grade.zero
  | .plain :: ns, es, b + 1 => Telescope.resultGrades ns es b
  | _ :: _, e :: _, 0 => e
  | _ :: ns, _ :: es, b + 1 => Telescope.resultGrades ns es b
  | _, _, _ => Grade.zero

theorem Telescope.resultGrades_nil : (ns : List (Nest Name)) → (l : Nat) →
    Telescope.resultGrades ns [] l = Grade.zero
  | [], _ | .direct _ :: _, _ | .inst _ :: _, _ | .plain :: _, 0 => rfl
  | .plain :: ns, l + 1 => Telescope.resultGrades_nil ns l

theorem Telescope.resultGrades_of_nestPositions : (ns : List (Nest Name)) → (es : List Grade) →
    (o j l : Nat) → (Telescope.nestPositions ns o)[j]? = some (o + l) →
      Telescope.resultGrades ns es l = es.getD j Grade.zero
  | [], _, _, _, _, h => nomatch h
  | .plain :: ns, es, o, j, l, h => by
    rw [Telescope.nestPositions_plain] at h
    cases l with
    | zero => exact absurd (Telescope.le_of_mem_nestPositions (List.mem_of_getElem? h)) (by omega)
    | succ l =>
      rw [show o + (l + 1) = o + 1 + l by omega] at h
      exact Telescope.resultGrades_of_nestPositions ns es (o + 1) j l h
  | .direct _ :: ns, es, o, j, l, h | .inst _ :: ns, es, o, j, l, h => by
    rw [Telescope.nestPositions_cons rfl] at h
    cases j with
    | zero =>
      have hl : l = 0 := by
        have := Option.some.inj h
        omega
      subst hl
      cases es <;> rfl
    | succ j =>
      rw [List.getElem?_cons_succ] at h
      cases l with
      | zero =>
        exact absurd (Telescope.le_of_mem_nestPositions (List.mem_of_getElem? h)) (by omega)
      | succ l =>
        rw [show o + (l + 1) = o + 1 + l by omega] at h
        cases es with
        | nil => exact Telescope.resultGrades_nil _ _
        | cons e es => exact Telescope.resultGrades_of_nestPositions ns es (o + 1) j l h

/-- The field at a position without recursive result has no grade for one. -/
theorem Telescope.resultGrades_of_not_mem : (ns : List (Nest Name)) → (es : List Grade) →
    (o l : Nat) → o + l ∉ Telescope.nestPositions ns o →
      Telescope.resultGrades ns es l = Grade.zero
  | [], _, _, _, _ | .plain :: _, _, _, 0, _ => rfl
  | .plain :: ns, es, o, l + 1, h => by
    rw [Telescope.nestPositions_plain, show o + (l + 1) = o + 1 + l by omega] at h
    exact Telescope.resultGrades_of_not_mem ns es (o + 1) l h
  | .direct _ :: ns, es, o, l, h | .inst _ :: ns, es, o, l, h => by
    rw [Telescope.nestPositions_cons rfl] at h
    cases l with
    | zero => exact absurd List.mem_cons_self h
    | succ l =>
      rw [show o + (l + 1) = o + 1 + l by omega] at h
      cases es with
      | nil => exact Telescope.resultGrades_nil _ _
      | cons e es =>
        exact Telescope.resultGrades_of_not_mem ns es (o + 1) l fun hm =>
          h (List.mem_cons_of_mem _ hm)

theorem Telescope.resultGrades_of_index {ns : List (Nest Name)} {es πs : List Grade} {j l : Nat}
    (hj : (Telescope.nestPositions ns 0)[j]? = some l) {e π : Grade} (he : es[j]? = some e)
    (hπ : πs[j]? = some π) :
    Telescope.resultGrades ns es l = e ∧
      Telescope.resultGrades ns (List.zipWith (· * ·) es πs) l = e * π := by
  have hj' : (Telescope.nestPositions ns 0)[j]? = some (0 + l) := by rw [Nat.zero_add]; exact hj
  refine ⟨?_, ?_⟩
  · rw [Telescope.resultGrades_of_nestPositions ns es 0 j l hj', List.getD_eq_getElem?_getD, he]
    rfl
  · rw [Telescope.resultGrades_of_nestPositions ns _ 0 j l hj', List.getD_eq_getElem?_getD,
      List.getElem?_zipWith, he, hπ]
    rfl

/-- `γ • e_{b₁} • … • e_{bₙ}`: the vector `γ` extended by the grade `e b` of the recursive result
of each field that has one, at its position `b` in the fields whose entries have the parameters `ps`
and whose nestings are `λ̄`, the first field at `0`, in order.
The binder `ns` stands for `λ̄`.
Its counterpart in ADE applies once for each variable.

ADE: [`_∙_`][ADE], in `Graded/Context.agda`. -/
def _root_.Sic.Grading.GradeVector.extendResults {Γ : Scope} (γ : GradeVector Γ.length)
    (e : Nat → Grade) : (ns : List (Nest Name)) → (ps : List Parameter) →
      GradeVector (Γ.extend (Telescope.nestResultParams ns ps).length).length
  | .plain :: ns, _ :: ps => extendResults γ (fun b => e (b + 1)) ns ps
  | .direct _ :: ns, _ :: ps | .inst _ :: ns, _ :: ps =>
    extendResults (Γ := .var :: Γ) (γ ∙ e 0) (fun b => e (b + 1)) ns ps
  | [], _ | .plain :: _, [] | .direct _ :: _, [] | .inst _ :: _, [] => γ

theorem _root_.Sic.Grading.GradeVector.extendResults_resultGrades {Γ : Scope} :
    (γ : GradeVector Γ.length) → (ns : List (Nest Name)) → (ps : List Parameter) →
    (es : List Grade) →
    γ.extendResults (Telescope.resultGrades ns es) ns ps =
      γ.extendGrades (fun l => es.getD l Grade.zero) (Telescope.nestResultParams ns ps)
  | γ, .plain :: ns, _ :: ps, es => extendResults_resultGrades γ ns ps es
  | γ, .direct _ :: ns, _ :: ps, e :: es | γ, .inst _ :: ns, _ :: ps, e :: es =>
    extendResults_resultGrades (Γ := .var :: Γ) (γ ∙ e) ns ps es
  | γ, .direct _ :: ns, _ :: ps, [] | γ, .inst _ :: ns, _ :: ps, [] => by
    have h := extendResults_resultGrades (Γ := .var :: Γ) (γ ∙ Grade.zero) ns ps []
    rw [funext (Telescope.resultGrades_nil ns)] at h
    exact h
  | _, [], _, _ | _, .plain :: _, [], _ | _, .direct _ :: _, [], _
  | _, .inst _ :: _, [], _ => rfl

theorem _root_.Sic.Grading.GradeVector.extendResults_addNat {Γ : Scope} (γ : GradeVector Γ.length)
    (e : Nat → Grade) : (ns : List (Nest Name)) → (ps : List Parameter) → (x : Fin Γ.length) →
      γ.extendResults e ns ps ((x.addNat (Telescope.nestResultParams ns ps).length).cast
        (Scope.length_extend Γ _).symm) = γ x
  | .direct _ :: ns, _ :: ps, x | .inst _ :: ns, _ :: ps, x => extendResults_addNat_cons
    (extendResults_addNat (Γ := .var :: Γ) (γ ∙ e 0) (fun l => e (l + 1)) ns ps ·.succ) x
  | .plain :: ns, _ :: ps, x => extendResults_addNat γ (fun l => e (l + 1)) ns ps x
  | [], _, _ | .direct _ :: _, [], _ | .inst _ :: _, [], _ | .plain :: _, [], _ => rfl
where
  extendResults_addNat_cons {Γ : Scope} {n : Nat} {δ : GradeVector (Γ.extend (n + 1)).length}
      {γ : GradeVector Γ.length}
      (h : ∀ x : Fin Γ.length, δ ((x.succ.addNat n).cast (Scope.length_extend (.var :: Γ) _).symm) =
        γ x) (x : Fin Γ.length) :
      δ ((x.addNat (n + 1)).cast (Scope.length_extend Γ _).symm) = γ x := by
    have he : ((x.addNat (n + 1)).cast (Scope.length_extend Γ _).symm :
          Fin (Γ.extend (n + 1)).length) =
        (x.succ.addNat n).cast (Scope.length_extend (.var :: Γ) _).symm :=
      Fin.ext (show x.val + (n + 1) = (x.val + 1) + n by omega)
    rw [he]
    exact h x

theorem _root_.Sic.Grading.GradeVector.extendGrades_extendResults_addNat {Γ : Scope}
    (γ : GradeVector Γ.length) (g e : Nat → Grade) (ns : List (Nest Name)) (ps : List Parameter)
    (x : Fin Γ.length) :
    (γ.extendGrades g ps).extendResults e ns ps
        ((x.addNat (ps.length + (Telescope.nestResultParams ns ps).length)).cast
          (Scope.length_extend_extend Γ _ _).symm) = γ x := by
  have he : ((x.addNat (ps.length + (Telescope.nestResultParams ns ps).length)).cast
      (Scope.length_extend_extend Γ _ _).symm :
        Fin ((Γ.extend ps.length).extend (Telescope.nestResultParams ns ps).length).length) =
      ((((x.addNat ps.length).cast (Scope.length_extend Γ ps.length).symm).addNat
        (Telescope.nestResultParams ns ps).length).cast (Scope.length_extend _ _).symm) :=
    Fin.ext (show x.val + (ps.length + (Telescope.nestResultParams ns ps).length) =
      (x.val + ps.length) + (Telescope.nestResultParams ns ps).length by omega)
  rw [he, GradeVector.extendResults_addNat, GradeVector.extendGrades_addNat]

theorem _root_.Sic.Grading.GradeVector.extendParams_extendGrades_extendResults_addNat {Γ : Scope}
    (γ : GradeVector Γ.length) (r : Grade) (vs : List Parameter) (g e : Nat → Grade)
    (ns : List (Nest Name)) (ps : List Parameter) (x : Fin Γ.length) :
    ((γ.extendParams r vs).extendGrades g ps).extendResults e ns ps
        ((x.addNat (vs.length + ps.length + (Telescope.nestResultParams ns ps).length)).cast
          (Scope.length_extend_extend_extend Γ _ _ _).symm) = γ x := by
  have he : ((x.addNat (vs.length + ps.length + (Telescope.nestResultParams ns ps).length)).cast
      (Scope.length_extend_extend_extend Γ _ _ _).symm :
        Fin (((Γ.extend vs.length).extend ps.length).extend
          (Telescope.nestResultParams ns ps).length).length) =
      ((((x.addNat vs.length).cast (Scope.length_extend Γ _).symm).addNat
        (ps.length + (Telescope.nestResultParams ns ps).length)).cast
          (Scope.length_extend_extend _ _ _).symm) :=
    Fin.ext (by simp only [Fin.val_cast, Fin.val_addNat]; omega)
  rw [he, GradeVector.extendGrades_extendResults_addNat, GradeVector.extendParams_addNat]

theorem _root_.Sic.Grading.GradeVector.extendResults_outer {Γ : Scope} (γ : GradeVector Γ.length)
    (r : Grade) (vs : List Parameter) (g e : Nat → Grade) (ns : List (Nest Name))
    (ps : List Parameter) {x : Fin Γ.length}
    {y : Fin (((Γ.extend vs.length).extend ps.length).extend
      (Telescope.nestResultParams ns ps).length).length}
    (hy : (y : Nat) =
      x + (vs.length + ps.length + (Telescope.nestResultParams ns ps).length)) :
    ((γ.extendParams r vs).extendGrades g ps).extendResults e ns ps y = γ x := by
  rw [← GradeVector.extendParams_extendGrades_extendResults_addNat γ r vs g e ns ps x]
  exact congrArg _ (Fin.ext hy)

/-- The variable of the field at the position `l`, the first one at `0`, has the grade `g l`. -/
theorem _root_.Sic.Grading.GradeVector.extendResults_field {Γ : Scope} (γ : GradeVector Γ.length)
    (g e : Nat → Grade) (ns : List (Nest Name)) (ps : List Parameter) {l : Nat} (hl : l < ps.length)
    {y : Fin ((Γ.extend ps.length).extend (Telescope.nestResultParams ns ps).length).length}
    (hy : (y : Nat) + (l + 1) = ps.length + (Telescope.nestResultParams ns ps).length) :
    (γ.extendGrades g ps).extendResults e ns ps y = g l := by
  have hlen := Scope.length_extend Γ ps.length
  have he : y = ((⟨ps.length - 1 - l, by omega⟩ : Fin (Γ.extend ps.length).length).addNat
      (Telescope.nestResultParams ns ps).length).cast (Scope.length_extend _ _).symm :=
    Fin.ext (by simp only [Fin.val_cast, Fin.val_addNat]; omega)
  rw [he, GradeVector.extendResults_addNat, GradeVector.extendGrades_lt _ _ _ _ (by
    dsimp only
    omega)]
  congr 1
  dsimp only
  omega

/-- The variable of the recursive result at the position `j`, the first one at `0`, has the grade of
`es` at this position. -/
theorem _root_.Sic.Grading.GradeVector.extendResults_result {Γ : Scope} (γ : GradeVector Γ.length)
    (ns : List (Nest Name)) (ps : List Parameter) (es : List Grade) {j : Nat}
    {y : Fin (Γ.extend (Telescope.nestResultParams ns ps).length).length}
    (hy : (y : Nat) + (j + 1) = (Telescope.nestResultParams ns ps).length) :
    γ.extendResults (Telescope.resultGrades ns es) ns ps y = es.getD j Grade.zero := by
  rw [GradeVector.extendResults_resultGrades, GradeVector.extendGrades_lt _ _ _ _ (by omega)]
  congr 1
  omega

/-- `e_{b₁} + … + e_{bₙ}`: the sum of the grades `e b` of the recursive results of the fields whose
nestings `λ̄` have a position, at their positions `b`, the first field at `0`. -/
def Telescope.resultSum (e : Nat → Grade) : List (Nest Name) → Grade
  | [] => Grade.zero
  | .plain :: ns => Telescope.resultSum (fun b => e (b + 1)) ns
  | _ :: ns => e 0 + Telescope.resultSum (fun b => e (b + 1)) ns

/-- The sum of the grades of the recursive results, read at the positions of their fields, is that
of their list. -/
theorem Telescope.resultSum_resultGrades : (ns : List (Nest Name)) → (ps : List Parameter) →
    (es : List Grade) → ns.length = ps.length →
      es.length = (Telescope.nestResultParams ns ps).length →
        Telescope.resultSum (Telescope.resultGrades ns es) ns = es.foldr (· + ·) Grade.zero
  | [], [], [], _, _ => rfl
  | .plain :: ns, _ :: ps, es, h, he =>
    Telescope.resultSum_resultGrades ns ps es (Nat.succ.inj h) he
  | .direct _ :: ns, _ :: ps, e :: es, h, he | .inst _ :: ns, _ :: ps, e :: es, h, he =>
    congrArg (e + ·)
      (Telescope.resultSum_resultGrades ns ps es (Nat.succ.inj h) (Nat.succ.inj he))

/-! ## Terms of the Recursive Results

The terms of the recursive results follow their types: the recursor on a recursive field, and the
corecursor of the lifting on a nested field, whose branches observe the binder of its last parameter
that varies. -/

/-- `(ā_u, x̄)`: the instance at the uniform arguments of `as`, at the new variables `x̄` of the
parameters that vary of the type declaration `decl` and under the new variable `y` after them: the
instance that the branches of the corecursor of a lifting of `decl` observe `y` at. -/
abbrev InstanceArgs.liftingBound {Γ : Scope} (decl : TypeDeclaration)
    (as : InstanceArgs k Γ decl.scope) :
    InstanceArgs k (Γ.extend (decl.varyingParams.length + 1)) decl.scope :=
  (as.boundVarying decl.varying).rename (Ren.weakenTop _)

/-- The instance that the branches of the corecursor of a lifting observe is at the uniform
arguments, under all the new variables, and at the new variables `x̄`. -/
theorem InstanceArgs.liftingBound_eq {Γ : Scope} (decl : TypeDeclaration)
    (as : InstanceArgs k Γ decl.scope) :
    as.liftingBound decl =
      ((as.uniform decl.varying).rename (Ren.weakenN (decl.varyingParams.length + 1))).withVarying
        ((Args.bound decl.varyingParams).rename (Ren.weakenTop _)) := by
  rw [InstanceArgs.liftingBound, InstanceArgs.boundVarying, InstanceArgs.withVarying_rename]
  exact congrArg (fun as₀ => InstanceArgs.withVarying as₀ _)
    (InstanceArgs.rename_rename_of (fun x => Ren.weakenTop_weakenN _ x) _)

/-- `y`: the new variable of the last parameter that varies of a lifting, after those `x̄` of the
parameters that vary of the type declaration `decl`. -/
abbrev TypeDeclaration.liftingTop {Γ : Scope} (decl : TypeDeclaration) :
    Term k (Γ.extend (decl.varyingParams.length + 1)) :=
  .var₀ (Var.top _)

/-! ## Results of the Types of a Block

The recursive results are over what gives the terms of each type of the block their results.
A lifting gives its own type one more result in the branches of its corecursor, the position of the
empty state, over the parameters that vary of this type, whose number differs from that of the
outer block: each result has its own number of parameters. -/

/-- `ℱ`: what gives each type `D` of a block, by its name, the result `(x̄, z). ℱ(D, x̄, z)` of a
term `z` of this type at the arguments `x̄` of its parameters that vary, with their number. -/
abbrev BlockResults (k : Nat) (Γ : Scope) : Type :=
  Name → (n : Nat) ×
    Term k ((Γ.extend (List.replicate n (⟨.zero, .zero⟩ : Parameter)).length).extend 1)

/-- The results `ℱ` of the types of a block that all have `n` parameters that vary. -/
def BlockResults.ofBlock {Γ : Scope} {n : Nat}
    (ℱ : Name → Term k
      ((Γ.extend (List.replicate n (⟨.zero, .zero⟩ : Parameter)).length).extend 1)) :
    BlockResults k Γ :=
  fun E => ⟨n, ℱ E⟩

/-- The results `ℱ` under `m` new variables. -/
def BlockResults.weakenN {Γ : Scope} (m : Nat) (ℱ : BlockResults k Γ) :
    BlockResults k (Γ.extend m) :=
  fun E => ⟨(ℱ E).1, (ℱ E).2.rename (Ren.liftN 1 (Ren.liftN _ (Ren.weakenN m)))⟩

/-- `ℱ, N ↦ (x̄, z). e`: the results `ℱ` with the result `e`, over `n` parameters that vary, for the
type of the name `N`. -/
def BlockResults.set {Γ : Scope} (ℱ : BlockResults k Γ) (N : Name) (n : Nat)
    (e : Term k ((Γ.extend (List.replicate n (⟨.zero, .zero⟩ : Parameter)).length).extend 1)) :
    BlockResults k Γ :=
  fun E => if E = N then ⟨n, e⟩ else ℱ E

/-- `ρ, N ↦ b`: the lifting `ρ` with the motive `b` for the type of the name `N`. -/
def Lifting.set {Γ' Γ : Scope} (ρ : Lifting k Γ' Γ) (N : Name) (b : Lifting.BlockMotive k Γ' Γ) :
    Lifting k Γ' Γ :=
  { ρ with block := fun E => if E = N then some b else ρ.block E }

/-! ## Branches of the Corecursor of a Lifting

A destructor of a type may give this type itself, or hold it below another type.
The lifting has the lifting itself there, and the branch of the corecursor has the position of its
empty state, from which an observation resumes the corecursor: a branch is the recursive result of
the observation, where the type itself has the lifting for its motive and this position for its
result.
A position of this type is marked by the name of the lifting, which no other type of the signature
has, so that it differs from the types of the outer block. -/

/-- `(x̄, z). N.{s̄; l̄; p̄} (ā', x̄, z)`: the lifting `N` of a type of the type declaration `decl`
at the uniform arguments `ā'`, over new variables `x̄` of the parameters that vary of `decl` and a
new variable `z` of a term of the type. -/
def TypeDeclaration.liftedInstanceAt {Γ Δ' : Scope} (decl : TypeDeclaration) (N : Name)
    (qs : List Quality) (ls : List (Level k)) (ps : List Grade) (as' : InstanceArgs k Γ Δ') :
    Term k ((Γ.extend decl.varyingParams.length).extend 1) :=
  .inst N qs ls ps
    ((as'.rename (fun x => .succ (Ren.weakenN decl.varyingParams.length x))).withVarying
      (Args.snocVarying ((Args.bound decl.varyingParams).rename Ren.weaken) (.var₀ .zero)))

/-- The motive `T` of the type `D` of the type declaration `decl` at the instance `ā`, where `T` is
the lifting of `D`, of the level `l`: its factor is `ωωᵖ`, a closed form that allows any number of
observations of its recursive results whatever the grades of its destructors are, and its ownership
the `11ᵖ` of a new value, a corecursor, as `TypeDeclaration.liftingBlock` states at the variables of
the lifting. -/
def TypeDeclaration.AsMany.liftedMotive {Γ : Scope} {decl : TypeDeclaration} {qs : List Quality}
    {ls : List (Level k)} {ps : List Grade} (hI : decl.AsMany qs ls ps) (D : Name) (l : Level k)
    (as : InstanceArgs k Γ decl.scope)
    (T : Term k ((Γ.extend decl.varyingParams.length).extend 1)) : Lifting.BlockMotive k Γ Γ where
  varying := decl.varying
  telescope := hI.varyingTelescope as
  type := hI.typeAt D as
  motive := T
  level := l
  factor := .unrestrictedUnrestricted
  ownership := .linearLinear

/-- The lifting `ρ` in the branches of the corecursor, of the grade `r`, of the lifting `N` of the
type `D` of `decl` at the instance `ā`, under the variables `x̄` of the parameters that vary and `y`
of the term: a term of `D` has the type of the positions of this corecursor, in the sort `κ`, at the
lifting `T`. -/
def Lifting.inBranches {Γ : Scope} {decl : TypeDeclaration} {qs : List Quality}
    {ls : List (Level k)} {ps : List Grade} (ρ : Lifting k Γ Γ) (hI : decl.AsMany qs ls ps)
    (D N : Name) (κ : Universe k) (r : Grade) (as : InstanceArgs k Γ decl.scope)
    (T : Term k (((Γ.extend (decl.varyingParams.length + 1)).extend
      decl.varyingParams.length).extend 1)) :
    Lifting k (Γ.extend (decl.varyingParams.length + 1))
      (Γ.extend (decl.varyingParams.length + 1)) :=
  (ρ.liftN (decl.varyingParams.length + 1)).set N
    ((hI.liftedMotive D κ.level (as.liftingBound decl) T).positions κ r)

/-- The results `ℱ` in the branches of the corecursor, of the grade `r`, of the lifting `N` of a
type of `decl`: a term of this type has the position of the empty state of this corecursor, in the
sort `κ`, at the lifting `T`.
RFC: `\mathcal{F}_{\uparrow}` -/
def BlockResults.inBranches {Γ : Scope} (ℱ : BlockResults k Γ) (decl : TypeDeclaration) (N : Name)
    (κ : Universe k) (r : Grade)
    (T : Term k (((Γ.extend (decl.varyingParams.length + 1)).extend
      decl.varyingParams.length).extend 1)) :
    BlockResults k (Γ.extend (decl.varyingParams.length + 1)) :=
  (ℱ.weakenN (decl.varyingParams.length + 1)).set N decl.varying
    (Term.emptyPosition κ r Grade.linearLinear T)

/--
The recursive result `t'` of the term `t` of the type `A`, whose nesting is `λ`, in a signature,
where `ℱ` gives each type `D` of the block the result `(x̄, z). ℱ(D, x̄, z)` of a term `z` of this
type at the arguments `x̄` of its parameters that vary, `ρ` the motives of these types and `v` the
variables of the liftings.
-/
inductive Term.NestedResult (sig : Signature) (v : Lifting.Variables) :
    {Γ : Scope} → Lifting k Γ Γ → BlockResults k Γ → Nest Name → Term k Γ → Term k Γ → Term k Γ →
      Prop where
  /-- A term of an instance of a declared type, at a position that holds the type `E` of the block:
  `ℱ` at `E`, at the arguments that vary of the instance and at the term.
  The position tells that the uniform arguments of the instance are those that the motive of the
  type is over, which a well-formed declaration ensures, so the rule does not compare them.
  RFC: `\mathsf{res}_T` -/
  | block {Γ : Scope} {ρ : Lifting k Γ Γ} {ℱ : BlockResults k Γ} {t : Term k Γ} {Δ : Scope}
      {E D : Name} {qs : List Quality} {ls : List (Level k)} {ps : List Grade}
      {as : InstanceArgs k Γ (Δ.extend (ℱ E).1)} {b : Lifting.BlockMotive k Γ Γ}
      (hE : ρ.block E = some b) :
      Term.NestedResult sig v ρ ℱ (.direct E) (.inst D qs ls ps as) t
        ((ℱ E).2.motiveAt (as.varying (ℱ E).1) t)
  /-- A term of an instance of a codata type whose nesting is not a position, of which a uniform
  argument at least is lifted: the corecursor of the lifting of this instance at the arguments that
  vary of the instance and at the term, with one state, empty, over the parameters that vary of the
  lifting, whose branch of each destructor of the lifting is the result of the observation of the
  binder `y` of the term by the destructor of the same name of the type, at the binders `x̄` of the
  arguments that vary.
  The type itself has the position of the empty state for its result there, so that the branch of a
  recursive destructor is this position at the lifting of the result of the observation, and that of
  a nested destructor holds these positions below another corecursor.
  The name `N` of the lifting marks the type itself, and no outer position holds it.
  The arguments that vary have no position, so that their binders have none either.
  The nestings of the uniform arguments and the uniform arguments are named apart, so that the
  premise on their lifting is a structural subterm.
  RFC: `\mathsf{res}_D` -/
  | inst {Γ : Scope} {ρ : Lifting k Γ Γ} {ℱ : BlockResults k Γ} {ν : Nest Name} {t : Term k Γ}
      {decl : TypeDeclaration}
      {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {Δ' : Scope} {D : Name}
      {qs : List Quality} {ls : List (Level k)} {ms : List (Lifting.Result k)} {ps : List Grade}
      {as : InstanceArgs k Γ decl.scope} {S : List Nat} {as' : InstanceArgs k Γ Δ'}
      {ns : List Name}
      {body : decl.LiftingBody S ns}
      {gs : DestructorBranches k Γ} {νs : List (Nest Name)}
      {asu : InstanceArgs k Γ decl.uniformScope}
      (h : sig.HasCodataType D decl T) (hn : ∀ E, ν ≠ .direct E)
      (hI : decl.AsMany qs ls ps) (hνs : ν.args.drop decl.varying = νs)
      (hasu : as.uniform decl.varying = asu) (has : InstanceArgs.Lifts sig v ρ νs asu S ms as')
      (hvn : ∀ μ ∈ ν.args.take decl.varying, μ = .plain) (hS : S ≠ [])
      (hL : .typeDeclaration (decl.lifting D S ns body) ∈ sig)
      (hgl : gs.length = ns.length)
      (hgs : ∀ i d, ns[i]? = some d →
        ∃ (p q ς : Grade) (ps₁ : List Parameter) (Ξ : Scope) (Θ : Telescope decl.levels Ξ ps₁)
          (B : Term decl.levels (Ξ.extend ps₁.length)) (ψ : ResultOwnership Grade ps₁.length)
          (_ : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ) (g : _),
        gs.get i = some ⟨decl.varyingParams.length + 1, 0, ps₁.length, g⟩)
      (hN : ∀ μ ∈ νs, ¬ μ.Holds (Lifting.name D S))
      (hgt : ∀ i d (p q ς : Grade) (ps₁ : List Parameter) (Ξ : Scope)
        (Θ : Telescope decl.levels Ξ ps₁) (B : Term decl.levels (Ξ.extend ps₁.length))
        (ψ : ResultOwnership Grade ps₁.length)
        (g : Term k (((Γ.extend (decl.varyingParams.length + 1)).extend 0).extend ps₁.length)),
        ns[i]? = some d → (hd : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ) →
        gs.get i = some ⟨decl.varyingParams.length + 1, 0, ps₁.length, g⟩ →
        Term.NestedResult sig v
          ((ρ.inBranches hI D (Lifting.name D S) (hI.lifted D ns body v has.length_eq).sort
            v.recursion as (decl.liftedInstanceAt (Lifting.name D S) (qs ++ [v.quality])
              (ls ++ ms.map (·.level)) (v.grades ps ms)
              (as'.rename (Ren.weakenN (decl.varyingParams.length + 1))))).liftN ps₁.length)
          ((ℱ.inBranches decl (Lifting.name D S) (hI.lifted D ns body v has.length_eq).sort
            v.recursion (decl.liftedInstanceAt (Lifting.name D S) (qs ++ [v.quality])
              (ls ++ ms.map (·.level)) (v.grades ps ms)
              (as'.rename (Ren.weakenN (decl.varyingParams.length + 1))))).weakenN ps₁.length)
          (B.nest (Nest.marks [D] fun _ => Lifting.name D S)
            (Nesting.liftN ps₁.length (hd.nesting (Nesting.liftN decl.varying
              (Nesting.ofArgs νs)))))
          ((B.substLevels hI.levelSubst).subst
            (Subst.liftN _ (hd.obsSubstOf D qs ls ps (as.liftingBound decl) decl.liftingTop)))
          (decl.liftingTop.observation D qs ls ps (as.liftingBound decl) d ps₁) g) :
      Term.NestedResult sig v ρ ℱ ν (.inst D qs ls ps as) t
        (.corec v.recursion (Lifting.name D S) (qs ++ [v.quality]) (ls ++ ms.map (·.level))
          (v.grades ps ms) (as'.withVarying ((as.varying decl.varying).snocVarying t)) .nil
          (.cons (decl.varyingParams.length + 1) .nil [] .nil) gs)

/-- A term of an instance of a declared type, at a position whose result the results `ℱ` give as `r`
over `n` parameters that vary, has the result `r` at the arguments that vary of the instance. -/
theorem Term.NestedResult.block_of {sig : Signature} {v : Lifting.Variables} {Γ : Scope}
    {ρ : Lifting k Γ Γ} {ℱ : BlockResults k Γ} {t : Term k Γ} {Δ : Scope} {E D : Name}
    {qs : List Quality} {ls : List (Level k)} {ps : List Grade} {n : Nat}
    {r : Term k ((Γ.extend (List.replicate n (⟨.zero, .zero⟩ : Parameter)).length).extend 1)}
    {as : InstanceArgs k Γ (Δ.extend n)} {b : Lifting.BlockMotive k Γ Γ} (hE : ρ.block E = some b)
    (hr : ℱ E = ⟨n, r⟩) :
    Term.NestedResult sig v ρ ℱ (.direct E) (.inst D qs ls ps as) t
      (r.motiveAt (as.varying n) t) := by
  have h : ∀ x : (n : Nat) ×
      Term k ((Γ.extend (List.replicate n (⟨.zero, .zero⟩ : Parameter)).length).extend 1),
      ℱ E = x → ∀ as : InstanceArgs k Γ (Δ.extend x.1),
        Term.NestedResult sig v ρ ℱ (.direct E) (.inst D qs ls ps as) t
          (x.2.motiveAt (as.varying x.1) t) := by
    rintro _ rfl as
    exact .block hE
  exact h _ hr as

/-- The recursive result of a term at a position that holds a type of the block is the result of
this type at the arguments that vary of its instance. -/
theorem Term.NestedResult.inv_direct {sig : Signature} {v : Lifting.Variables} {Γ : Scope}
    {ρ : Lifting k Γ Γ} {ℱ : BlockResults k Γ} {E : Name} {A t e : Term k Γ}
    (h : Term.NestedResult sig v ρ ℱ (.direct E) A t e) :
    ∃ (Δ : Scope) (D : Name) (qs : List Quality) (ls : List (Level k)) (ps : List Grade)
      (as : InstanceArgs k Γ (Δ.extend (ℱ E).1)),
      A = .inst D qs ls ps as ∧ e = (ℱ E).2.motiveAt (as.varying (ℱ E).1) t := by
  cases h with
  | block _ => exact ⟨_, _, _, _, _, _, rfl, rfl⟩
  | inst _ hn => exact absurd rfl (hn E)

theorem Telescope.get_typesAt_isSome {Γ : Scope} : {ps : List Parameter} →
    (Θ : Telescope k Γ ps) → (ts : Args k Γ ps) → (l : Nat) →
      ((Θ.typesAt ts).get l).isSome ↔ l < ps.length
  | [], .nil, .nil, _ => by simp [Telescope.typesAt, Terms.get]
  | _ :: _, .cons _ _ _ _, .cons _ _, 0 => by simp [Telescope.typesAt, Terms.get]
  | _ :: _, .cons _ _ _ Θ, .cons t ts, l + 1 => by
    simp only [Telescope.typesAt, Terms.get, List.length_cons, Nat.add_lt_add_iff_right]
    exact Telescope.get_typesAt_isSome (Θ.subst₀ (Subst₀.single t)) ts l

/--
The recursive results `t̄'` of the terms `t̄` of fields, whose types are `Ā`, whose nestings are
`λ̄` and whose entries have the parameters `ps`, in a signature, where `ℱ` gives each type `D` of
the block the result `(x̄, z). ℱ(D, x̄, z)` of a term of this type at the arguments `x̄` of its `n`
parameters that vary: the arguments of the telescope of the recursive results.
-/
inductive Terms.ResultTerms (sig : Signature) (v : Lifting.Variables) {Γ : Scope} {n : Nat}
    (ρ : Lifting k Γ Γ)
    (ℱ : Name → Term k
      ((Γ.extend (List.replicate n (⟨.zero, .zero⟩ : Parameter)).length).extend 1)) :
    List (Nest Name) → List Parameter → Terms k Γ → Terms k Γ → {ps' : List Parameter} →
      Args k Γ ps' → Prop where
  /-- No field.
  RFC: `\mathsf{res}_{\Theta\varepsilon}` -/
  | nil : Terms.ResultTerms sig v ρ ℱ [] [] .nil .nil .nil
  /-- A field without position, which has no result.
  RFC: `\mathsf{res}_{\Theta\bot}` -/
  | plain {ns : List (Nest Name)} {p : Parameter} {ps ps' : List Parameter} {A t : Term k Γ}
      {As ts : Terms k Γ} {ts' : Args k Γ ps'} (h : Terms.ResultTerms sig v ρ ℱ ns ps As ts ts') :
      Terms.ResultTerms sig v ρ ℱ (.plain :: ns) (p :: ps) (.cons A As) (.cons t ts) ts'
  /-- The term `t` of a recursive field of the type `D` of the block, whose instance has the
  arguments `b̄` that vary: `ℱ(D, b̄, t)`.
  RFC: `\mathsf{res}_{\Theta T}` -/
  | recursive {D : Name} {ns : List (Nest Name)} {p : Parameter} {ps ps' : List Parameter}
      {qs : List Quality} {ls : List (Level k)} {ps₀ : List Grade} {Ξ : Scope}
      {as : InstanceArgs k Γ (Ξ.extend n)} {t : Term k Γ} {As ts : Terms k Γ} {ts' : Args k Γ ps'}
      (h : Terms.ResultTerms sig v ρ ℱ ns ps As ts ts') :
      Terms.ResultTerms sig v ρ ℱ (.direct D :: ns) (p :: ps) (.cons (.inst D qs ls ps₀ as) As)
        (.cons t ts) (.cons (p := p) ((ℱ D).motiveAt (as.varying n) t) ts')
  /-- The term `t` of a nested field, whose nesting is that of an instance: its recursive result.
  RFC: `\mathsf{res}_{\Theta\lambda}` -/
  | nested {ms ns : List (Nest Name)} {p : Parameter} {ps ps' : List Parameter} {A t e : Term k Γ}
      {As ts : Terms k Γ} {ts' : Args k Γ ps'}
      (he : Term.NestedResult sig v ρ (.ofBlock ℱ) (.inst ms) A t e)
      (h : Terms.ResultTerms sig v ρ ℱ ns ps As ts ts') :
      Terms.ResultTerms sig v ρ ℱ (.inst ms :: ns) (p :: ps) (.cons A As) (.cons t ts)
        (.cons (p := p) e ts')

/-- The recursive results `t̄'` of the terms `t̄` of the fields of the constructor `c` at the
instance `I`, at the levels `ls` and at the arguments `ā`, in a block whose types have the names
`names`. -/
def Constructor.ResultTerms {j g k' : Nat} {Δ Γ : Scope} (sig : Signature)
    (v : Lifting.Variables) (c : Constructor j g k' Δ) (I : Instance j g) (names : List Name)
    (ls : Fin k' → Level k) (as : InstanceArgs k Γ Δ) (ρ : Lifting k Γ Γ) {n : Nat}
    (φ : Name → Term k ((Γ.extend (List.replicate n (⟨.zero, .zero⟩ : Parameter)).length).extend 1))
    (ts : Args k Γ (c.params I)) {ps' : List Parameter} (ts' : Args k Γ ps') : Prop :=
  Terms.ResultTerms sig v ρ φ ((c.fields I).nest names) (c.params I)
    ((c.fieldsAt I ls as).typesAt ts) ts.terms ts'

theorem Terms.ResultTerms.params_eq {sig : Signature} {v : Lifting.Variables} {Γ : Scope}
    {ρ : Lifting k Γ Γ} {n : Nat}
    {φ : Name → Term k
      ((Γ.extend (List.replicate n (⟨.zero, .zero⟩ : Parameter)).length).extend 1)} :
    {ns : List (Nest Name)} → {ps : List Parameter} → {As ts : Terms k Γ} →
      {ps' : List Parameter} → {rs : Args k Γ ps'} → Terms.ResultTerms sig v ρ φ ns ps As ts rs →
        ps' = Telescope.nestResultParams ns ps
  | _, _, _, _, _, _, .nil => rfl
  | _, _, _, _, _, _, .plain h => h.params_eq
  | _, _, _, _, _, _, .recursive h => congrArg _ h.params_eq
  | _, _, _, _, _, _, .nested _ h => congrArg _ h.params_eq

/-- The recursive result of a recursive field is its nested result at the position. -/
theorem Terms.ResultTerms.inv_direct {sig : Signature} {v : Lifting.Variables} {Γ : Scope}
    {ρ : Lifting k Γ Γ} {nv : Nat}
    {ℱ : Name → Term k
      ((Γ.extend (List.replicate nv (⟨.zero, .zero⟩ : Parameter)).length).extend 1)}
    {D : Name} {ns : List (Nest Name)} {p : Parameter} {ps ps' : List Parameter}
    {A t e : Term k Γ} {As ts : Terms k Γ} {rs : Args k Γ ps'} {b : Lifting.BlockMotive k Γ Γ}
    (h : Terms.ResultTerms sig v ρ ℱ (.direct D :: ns) (p :: ps) (.cons A As) (.cons t ts)
      (.cons (p := p) e rs))
    (hb : ρ.block D = some b) :
    Term.NestedResult sig v ρ (.ofBlock ℱ) (.direct D) A t e ∧
      Terms.ResultTerms sig v ρ ℱ ns ps As ts rs := by
  cases h with
  | recursive h => exact ⟨.block hb, h⟩

theorem Telescope.resultTerms_of_plain {sig : Signature} {v : Lifting.Variables} {k' : Nat}
    {Γ : Scope} {ρ : Lifting k Γ Γ} {n : Nat}
    {φ : Name → Term k ((Γ.extend (List.replicate n (⟨.zero, .zero⟩ : Parameter)).length).extend 1)}
    (names : List Name) :
    {Ξ : Scope} → {ps : List Parameter} → (Θ' : Telescope k' Ξ ps) → (Θ : Telescope k Γ ps) →
      (ts : Args k Γ ps) → (∀ ν ∈ Θ'.nest names, ν = .plain) →
        Terms.ResultTerms sig v ρ φ (Θ'.nest names) ps (Θ.typesAt ts) ts.terms .nil
  | _, [], .nil, .nil, .nil, _ => .nil
  | _, _ :: _, .cons _ _ A Θ', .cons _ _ _ Θ, .cons _ ts, h => by
    show Terms.ResultTerms sig v ρ φ (A.blockNest names :: Θ'.nest names) _ (.cons _ _)
      (.cons _ _) .nil
    rw [h (A.blockNest names) List.mem_cons_self]
    exact .plain (Telescope.resultTerms_of_plain names Θ' _ ts
      fun ν hν => h ν (List.mem_cons_of_mem _ hν))

/-! ## Contexts and Types of the Branches of a Recursor

The premises of the rules of the recursors type the motives and the branches in the contexts that
the declaration gives them at the instance. -/

namespace TypeDeclaration.AsMany

variable {decl : TypeDeclaration} {qs : List Quality} {ls : List (Level k)} {ps : List Grade}
  {Γ : Scope}

/-- `Γ, Θ_{Δ'_nu}, z : T_j`: the context `ctx` extended by the parameters `Θ_{Δ'_nu}` that vary of
the declaration at the instance and by the term `z` of the type `D` of the block, the context of its
motive. -/
abbrev motiveContext (hI : decl.AsMany qs ls ps) (ctx : Context k Γ)
    (as : InstanceArgs k Γ decl.scope) (D : Name) :
    Context k ((Γ.extend decl.varyingParams.length).extend 1) :=
  (ctx.append (hI.varyingTelescope as)).var (hI.typeAt D as)

/-- `Γ, Θ_{Δ'_nu}, Θ'_ji, Θ^↑_ji`: the context `ctx` extended by the parameters `Θ_{Δ'_nu}` that
vary of the declaration at the instance, by the fields `Θ'_ji` of the constructor `con` at the
instance and by its recursive results `R`, the context of its branch. -/
abbrev branchContext (hI : decl.AsMany qs ls ps) (ctx : Context k Γ)
    (as : InstanceArgs k Γ decl.scope)
    (con : Constructor decl.sorts decl.grades decl.levels decl.scope)
    (R : Telescope k ((Γ.extend decl.varyingParams.length).extend (con.params hI.inst).length)
      (con.nestResultParams hI.inst decl.names)) :
    Context k (((Γ.extend decl.varyingParams.length).extend (con.params hI.inst).length).extend
      (con.nestResultParams hI.inst decl.names).length) :=
  ((ctx.append (hI.varyingTelescope as)).append
    (con.fieldsAt hI.inst hI.levelSubst (as.boundVarying decl.varying))).append R

/-- `C_j[T_j.c_ji(ȳ_ji) / z]`: the motive `C` at the constructor of the case `c` applied to the
variables of its fields, the type of its branch. -/
abbrev branchType (hI : decl.AsMany qs ls ps)
    (C : Term k ((Γ.extend decl.varyingParams.length).extend 1))
    (as : InstanceArgs k Γ decl.scope) (c : decl.DataCase) :
    Term k (((Γ.extend decl.varyingParams.length).extend (c.con.params hI.inst).length).extend
      (c.con.nestResultParams hI.inst decl.names).length) :=
  (C.atCtor c.T'.name qs ls ps (as.boundVarying decl.varying) c.con.name
    (c.con.params hI.inst)).rename (Ren.weakenN _)

end TypeDeclaration.AsMany

end Sic.Core
