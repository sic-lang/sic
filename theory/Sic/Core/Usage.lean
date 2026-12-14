module

public import Sic.Core.Results
public import Sic.Core.Resumption

/-!
# Usage

This module defines the judgment of usage of annex 17 of RFC 36, `Σ; γ ⊢ t ▶ m`: checked in the mode
`m`, the term `t` uses each variable of its scope as the grade that `γ` gives it allows.
Usage is defined on the term and the signature alone, whose binders and entries carry the grades: a
second-order variable uses its arguments with the grades of the parameters of its telescope, which
its scope gives.

The usage of an instance of a declared type checks its arguments in the mode `00ᵐ`.
So do the usages of an equality and of its proofs for their parts, since every erasure removes
them, and that of a transport for all its parts but its term, which it erases to.
The usage of a type declaration checks the telescopes of its constructors or of its destructors, at
each instance, whatever their uses of the parameters, with judgments defined here.
The usage of a signature does not check the destructors of a lifting of annex 13, which may not be
well used.

ADE have no second-order variables, no constants, no sorts of propositions and no declared types.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

mutual

/-- `Σ; γ ⊢ t ▶ m`: checked in the mode `m`, the term `t` uses its variables as `γ` allows.

ADE: [`_▸[_]_`][ADE], in `Graded/Usage.agda`. -/
inductive Usage (sig : Signature) : {k : Nat} → {Γ : Scope} → GradeVector Γ.length → Mode →
    Term k Γ → Prop where
  /--
  The application `x[t̄]` uses `x` with the grade of the mode, and each argument `tⱼ` with the grade
  `pⱼ` of its entry, checked in the mode `m ⊙ pⱼ`.
  A variable with an empty telescope uses itself only.
  Its counterparts in ADE are for a variable and for an application.
  RFC: `\mathsf{var}_{X▶}`

  ADE: [`var`][ADE], in `Graded/Usage.agda`.

  ADE: [`_∘ₘ_`][ADE], in `Graded/Usage.agda`.
  -/
  | var {k : Nat} {Γ : Scope} {e : Scope.Entry} {x : Var Γ e} {ts : Args k Γ e.params} {m : Mode}
      {δ : GradeVector Γ.length} (hts : UsageArgs sig δ m ts) :
      Usage sig ((GradeVector.update 𝟘ᶜ x.toFin m.grade) +ᶜ δ) m (.var x ts)
  /-- A constant, defined or declared, uses no variable, in a mode `m₁` that the mode `m₂` of its
  entry allows.
  Its counterpart in ADE is for the definitions.
  RFC: `f_{▶}`

  ADE: [`defn`][ADE], in `Graded/Usage.agda`. -/
  | const {k : Nat} {Γ : Scope} {f : Name} {j k' g : Nat} {m₁ m₂ : Mode} {p : Grade}
      {A : Instance j g → Term k' []} {κ : Instance j g → Universe k'} {qs : List Quality}
      {ls : List (Level k)} {ps : List Grade} (h : sig.HasConstant f j k' g m₂ p A κ)
      (hm : m₁ ·ᵐ m₂ = m₁) :
      Usage sig 𝟘ᶜ m₁ (.const f qs ls ps : Term k Γ)
  /-- A sort uses no variable.
  RFC: `\kappa_{▶}`

  ADE: [`Uₘ`][ADE], in `Graded/Usage.agda`. -/
  | sort {k : Nat} {Γ : Scope} {κ : Universe k} {m : Mode} : Usage sig 𝟘ᶜ m (.sort κ : Term k Γ)
  /-- An instance of a declared type, a type, which every erasure removes, uses no variable, in
  every mode: its arguments are checked in the mode `00ᵐ`, as the motives of a recursor and the
  states of a corecursor are, so that it counts no use on either axis.
  RFC: `D_{▶}` -/
  | inst {k : Nat} {Γ : Scope} {decl : TypeDeclaration} {D : Name}
      {qs : List Quality} {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ decl.scope}
      {m : Mode} (h : sig.HasDeclaredType D decl) (has : UsageInstanceArgs sig 𝟘ᶜ .zeroZero as) :
      Usage sig 𝟘ᶜ m (.inst D qs ls ps as)
  /-- A constructor uses the variables of the terms of its fields, each checked in the mode of the
  grade of its field and counted with this grade, as the arguments of its telescope do.
  The instance that it carries uses none.
  RFC: `c_{▶}` -/
  | ctor {k : Nat} {Γ : Scope} {decl : TypeDeclaration} {D : Name}
      {T : DataType decl.sorts decl.grades decl.levels decl.scope}
      {con : Constructor decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ decl.scope} {m : Mode}
      {γ : GradeVector Γ.length} (h : sig.HasDataType D decl T) (hc : con ∈ T.constructors)
      (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
      {ts : Args k Γ (con.params hqp.inst)} (hts : UsageArgs sig γ m ts) :
      Usage sig γ m (.ctor D qs ls ps as con.name ts.terms)
  /-- A recursor uses the variables of its term `r` times, the term checked in the mode `m ⊙ r`, and
  those of its branches.
  Each branch uses the variables of the scope as `δs i`, the variable of the field at the position
  `b` with the grade `q'_b` and that of its recursive result with the grade `⌜m⌝ · e_b`, for the
  grade `e_b` that the branch gives it.
  The grade of the mode scales the grades of the recursive results, as it scales every other grade
  that the syntax fixes, so that a branch counts the uses of its results in the mode in which it is
  checked.
  A use of the recursive result of a field runs the recursion on it again, as many times as the
  factor of the result, `11ᵖ` for a recursive field and the factor of the lifting of its type for a
  nested one, each of which uses the field `r` times and the variables of the scope as `δ`, so that
  each result counts its grade in the mode times its factor.
  The uses of a field and of its result must cover `⌜m⌝ · r` times the grade of the field at the
  instance, and `δ` the uses of each branch and of its recursive results.
  The bound `δ` lies in the image of the mode, `δ ≤ ⌜m⌝ · δ`, which the premises on the branches do
  not give on a block without constructor, whose recursor has no branch.
  Its motives, which are types, use no variable, checked in the mode `00ᵐ`.
  In the mode `11ᵐ`, a recursor on a block of which a type has two constructors or more uses its
  term at run time, whose constructor chooses the branch.
  A recursor on a block of propositions that has a constructor, whose motives are then propositions,
  builds a proof from a proof, and is checked only in a mode other than `11ᵐ`, as an observation
  whose result is a proof, since a proof is related to no value at run time that a recursor could
  eliminate.
  RFC: `\mathsf{rec}_{▶}`

  ADE: [`natrec-no-nrₘ`][ADE], in `Graded/Usage.agda`.

  ADE: [`prodrecₘ`][ADE], in `Graded/Usage.agda`.

  ADE: [`unitrecₘ`][ADE], in `Graded/Usage.agda`.

  ADE: [`emptyrecₘ`][ADE], in `Graded/Usage.agda`. -/
  | recursor {k : Nat} {Γ : Scope} {decl : TypeDeclaration} {D : Name}
      {T : DataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ decl.scope} {r ς χ' : Grade}
      {κ : Universe k} {t : Term k Γ} {Cs : Motives k Γ} {us : Branches k Γ} {m : Mode}
      {γ δ : GradeVector Γ.length} {δs : Nat → GradeVector Γ.length} {gs : Nat → Nat → Grade}
      {πs : Nat → List Grade}
      (h : sig.HasDataType D decl T) (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
      (hl : ls.length = decl.levels)
      (hC : ∀ j n (C : Term k ((Γ.extend n).extend 1)), Cs.get j = some ⟨n, C⟩ →
        Usage sig 𝟘ᶜ .zeroZero C)
      (ht : Usage sig γ (m ⊙ r) t) (hul : us.length = decl.cases.length)
      (hus : ∀ i j T' con, decl.cases[i]? = some (j, T', con) →
        ∃ u, us.get i = some ⟨decl.varyingParams.length, (con.params hqp.inst).length,
          (con.nestResultParams hqp.inst decl.names).length, u⟩)
      (hR : ∀ i j T' con, decl.cases[i]? = some (j, T', con) →
        ∃ R : Telescope k ((Γ.extend decl.varyingParams.length).extend (con.params hqp.inst).length)
            (con.nestResultParams hqp.inst decl.names),
          Constructor.ResultTypes sig ⟨κ.quality, r, ς⟩ con hqp.inst decl.names
            (ls.getFin hl) (as.boundVarying decl.varying)
            (decl.motivesLifting hqp.inst qs ls ps hl as κ.level χ' Cs) R (πs i))
      (hu : ∀ i j T' con u, decl.cases[i]? = some (j, T', con) →
        us.get i = some ⟨decl.varyingParams.length, (con.params hqp.inst).length,
          (con.nestResultParams hqp.inst decl.names).length, u⟩ →
        Usage sig ((((δs i).extendParams (m.grade * r) decl.varyingParams).extendGrades (gs i)
            (con.params hqp.inst)).extendResults
          (Telescope.resultGrades ((con.fields hqp.inst).nest decl.names)
            ((us.grades i).map (m.grade * ·)))
          ((con.fields hqp.inst).nest decl.names)
          (con.params hqp.inst)) m u)
      (hg : ∀ i j T' con l (p : Parameter), decl.cases[i]? = some (j, T', con) →
        (con.params hqp.inst)[l]? = some p →
        m.grade * r * p.usage ≤ gs i l +
          (Telescope.resultGrades ((con.fields hqp.inst).nest decl.names)
            (List.zipWith (· * ·) ((us.grades i).map (m.grade * ·)) (πs i)) l) * r)
      (hχ : ∀ i j T' con, decl.cases[i]? = some (j, T', con) →
        δ ≤ᶜ δs i +ᶜ Telescope.resultSum
          (Telescope.resultGrades ((con.fields hqp.inst).nest decl.names)
            (List.zipWith (· * ·) ((us.grades i).map (m.grade * ·)) (πs i)))
          ((con.fields hqp.inst).nest decl.names) ·ᶜ δ)
      (hδm : δ ≤ᶜ m.grade ·ᶜ δ)
      (hr : m = .oneOne → (∃ T' ∈ decl.dataTypes, 2 ≤ T'.constructors.length) → r.mode = .oneOne)
      (hprop : (decl.sort hqp.inst).quality = .prop → decl.cases ≠ [] →
        m ≠ .oneOne) :
      Usage sig ((r ·ᶜ γ) +ᶜ δ) m (.recursor r ς χ' D qs ls ps as t κ Cs us)
  /-- An observation uses the variables of its term once, the term checked in the mode `m`, and
  those of its arguments as the arguments of the telescope of the destructor at the instance do.
  The mode must allow the grade `p` of the destructor, as the mode of a constant must, so that a
  result without use at run time is observed only in a term without use at run time.
  The instance that it carries uses none.
  RFC: `d_{▶}`

  ADE: [`_∘ₘ_`][ADE], in `Graded/Usage.agda`.

  ADE: [`fstₘ`][ADE], in `Graded/Usage.agda`.

  ADE: [`sndₘ`][ADE], in `Graded/Usage.agda`. -/
  | obs {k : Nat} {Γ : Scope} {decl : TypeDeclaration} {D : Name}
      {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ decl.scope} {t : Term k Γ}
      {d : Name} {p q ς : Grade} {ps' : List Parameter} {Ξ : Scope}
      {Θ : Telescope decl.levels Ξ ps'} {B : Term decl.levels (Ξ.extend ps'.length)}
      {ψ : ResultOwnership Grade ps'.length} {m : Mode} {γ δ : GradeVector Γ.length}
      (h : sig.HasCodataType D decl T) (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
      (hd : (T.body hqp.inst).Pos d p q ς Ξ Θ B ψ)
      (ht : Usage sig γ m t) {bs : Args k Γ ps'} (hbs : UsageArgs sig δ m bs)
      (hm : m ·ᵐ p.mode = m) :
      Usage sig (γ +ᶜ δ) m (.obs D qs ls ps as t d bs.terms)
  /-- A corecursor uses the variables of its state `r` times, the state checked in the mode `m ⊙ r`,
  and those of its branches, each checked in the mode `m' = m ⊙ p` of the grade `p` of its
  destructor, with uses `δs i` counted `p` times.
  One of them runs at each observation, so that the corecursor uses the variables as a lower bound
  `δ` of these uses allows.
  The observation resumes the positions of the result that the branch gives into the corecursor,
  which uses the variables again at each of them, or gives the term already built, so that `δ` is
  also a lower bound of the uses of the branch plus those of the corecursor times the factor of the
  resumed nesting of the result, both counted `p` times, as the eliminator of the natural numbers of
  ADE bounds its uses by those of its branch for the successor plus its own uses again.
  The bound `δ` lies in the image of the mode, `δ ≤ ⌜m⌝ · δ`, which the bounds by the branches do
  not give on a block without destructor, whose corecursor has no branch.
  Each branch uses the variable of an entry of the state as `⌜m'⌝ · r` times the grade of the entry
  allows, and that of an argument as `⌜m'⌝` times the grade of its entry allows.
  Its states, which are types, use no variable, checked in the mode `00ᵐ`, and the instance that it
  carries uses none.
  A destructor whose result nests the types of the block below another declared type has a grade
  without use at run time, since the erasure gives no resumption through a map.
  RFC: `\mathsf{corec}_{▶}` -/
  | corec {k : Nat} {Γ : Scope} {decl : TypeDeclaration} {D : Name}
      {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ decl.scope} {r : Grade}
      {Ss : States k Γ} {gs : DestructorBranches k Γ} {h' : Nat} {ps' : List Parameter}
      {S : Telescope k (Γ.extend decl.varyingParams.length) ps'} {ss : Args k Γ ps'} {m : Mode}
        {γ δ : GradeVector Γ.length}
      {δs : Nat → GradeVector Γ.length} (h : sig.HasCodataType D decl T)
      (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
      (hh : decl.codataTypes[h']? = some T)
        (hS : Ss.get h' = some ⟨decl.varyingParams.length, ps', S⟩)
      (hSu : ∀ j n (ps'' : List Parameter) (S' : Telescope k (Γ.extend n) ps''),
        Ss.get j = some ⟨n, ps'', S'⟩ → UsageTelescope sig 𝟘ᶜ .zeroZero S')
      (hss : UsageArgs sig γ (m ⊙ r) ss) (hgl : gs.length = decl.codataCases.length)
      (hSl : Ss.length = decl.codataTypes.length)
      (hSs : ∀ j T', decl.codataTypes[j]? = some T' →
        ∃ (ps'' : List Parameter) (S' : Telescope k (Γ.extend decl.varyingParams.length) ps''),
          Ss.get j = some ⟨decl.varyingParams.length, ps'', S'⟩)
      (hgs : ∀ i j T' d (ps'' : List Parameter)
        (S' : Telescope k (Γ.extend decl.varyingParams.length) ps''),
        decl.codataCases[i]? = some (j, T', d) → Ss.get j =
          some ⟨decl.varyingParams.length, ps'', S'⟩ →
        ∀ (p q ς : Grade) (ps₁ : List Parameter) (Ξ : Scope) (Θ : Telescope decl.levels Ξ ps₁)
          (B : Term decl.levels (Ξ.extend ps₁.length)) (ψ : ResultOwnership Grade ps₁.length),
        (T'.body hqp.inst).Pos d p q ς Ξ Θ B ψ →
        ∃ g, gs.get i = some ⟨decl.varyingParams.length, ps''.length, ps₁.length, g⟩)
      (hgu : ∀ i j T' d (ps'' : List Parameter)
        (S' : Telescope k (Γ.extend decl.varyingParams.length) ps'') (p q ς : Grade)
        (ps₁ : List Parameter) (Ξ : Scope) (Θ : Telescope decl.levels Ξ ps₁)
        (B : Term decl.levels (Ξ.extend ps₁.length)) (ψ : ResultOwnership Grade ps₁.length)
        (g : Term k (((Γ.extend decl.varyingParams.length).extend ps''.length).extend ps₁.length)),
        decl.codataCases[i]? = some (j, T', d) → Ss.get j =
          some ⟨decl.varyingParams.length, ps'', S'⟩ →
        (T'.body hqp.inst).Pos d p q ς Ξ Θ B ψ →
        gs.get i = some ⟨decl.varyingParams.length, ps''.length, ps₁.length, g⟩ →
        Usage sig ((((δs i).extendParams ((m ⊙ p).grade * r) decl.varyingParams).extendParams
          ((m ⊙ p).grade * r) ps'').extendParams (m ⊙ p).grade ps₁)
          (m ⊙ p) g)
      (hδ : ∀ i j T' d (p q ς : Grade) (ps₁ : List Parameter) (Ξ : Scope)
        (Θ : Telescope decl.levels Ξ ps₁) (B : Term decl.levels (Ξ.extend ps₁.length))
        (ψ : ResultOwnership Grade ps₁.length), decl.codataCases[i]? = some (j, T', d) →
        (T'.body hqp.inst).Pos d p q ς Ξ Θ B ψ → δ ≤ᶜ p ·ᶜ δs i)
      (hδr : ∀ i j T' d (p q ς : Grade) (ps₁ : List Parameter) (Ξ : Scope)
        (Θ : Telescope decl.levels Ξ ps₁) (B : Term decl.levels (Ξ.extend ps₁.length))
        (ψ : ResultOwnership Grade ps₁.length), decl.codataCases[i]? = some (j, T', d) →
        (T'.body hqp.inst).Pos d p q ς Ξ Θ B ψ →
        δ ≤ᶜ (p ·ᶜ δs i) +ᶜ ((p * (sig.resumedNestAt D qs ps i).factor) ·ᶜ δ))
      (hδm : δ ≤ᶜ m.grade ·ᶜ δ)
      (hnr : ∀ T' ∈ decl.codataTypes, ∀ {d : Name} {p q ς : Grade} {ps₁ : List Parameter}
        {Ξ : Scope} {Θ : Telescope decl.levels Ξ ps₁} {B : Term decl.levels (Ξ.extend ps₁.length)}
        {ψ : ResultOwnership Grade ps₁.length} {νs : List (Nest Name)},
        (T'.body hqp.inst).Pos d p q ς Ξ Θ B ψ → B.blockNest decl.names = .inst νs →
        p.mode ≠ .oneOne) :
      Usage sig ((r ·ᶜ γ) +ᶜ δ) m (.corec r D qs ls ps as ss.terms Ss gs)
  /-- An equality, a type, which every erasure removes, uses no variable, in every mode: its type
  and its two terms are checked in the mode `00ᵐ`, as the arguments of an instance are.
  Its counterpart in ADE applies only under their option `Id-erased`, which erases every part of
  the identity types, as Sic always does.
  RFC: `\sim_{▶}`

  ADE: [`Id₀ₘ`][ADE], in `Graded/Usage.agda`. -/
  | equality {k : Nat} {Γ : Scope} {s : Quality} {l : Level k} {A t u : Term k Γ} {m : Mode}
      (hA : Usage sig 𝟘ᶜ .zeroZero A) (ht : Usage sig 𝟘ᶜ .zeroZero t)
      (hu : Usage sig 𝟘ᶜ .zeroZero u) :
      Usage sig 𝟘ᶜ m (.equality s l A t u)
  /-- A proof by reflexivity, absent at run time as every proof, uses no variable, in every mode:
  its type and its term are checked in the mode `00ᵐ`.
  Its counterpart in ADE carries neither a type nor a term, so that it has no premise.
  RFC: `\mathsf{refl}_{\sim▶}`

  ADE: [`rflₘ`][ADE], in `Graded/Usage.agda`. -/
  | reflProof {k : Nat} {Γ : Scope} {s : Quality} {l : Level k} {A t : Term k Γ} {m : Mode}
      (hA : Usage sig 𝟘ᶜ .zeroZero A) (ht : Usage sig 𝟘ᶜ .zeroZero t) :
      Usage sig 𝟘ᶜ m (.refl s l A t)
  /-- A transport uses the variables as its term `u`, checked in the mode of the transport, which
  erases to the erasure of `u`.
  The type and the two terms of the equality, the motive and the proof, which every erasure
  removes, are checked in the mode `00ᵐ`.
  Its counterpart in ADE applies only when their option `erased-matches-for-J` is `all`, which
  erases every part but the transported term, as Sic always does, and its motive also binds the
  proof.
  RFC: `\mathsf{transp}_{▶}`

  ADE: [`J₀ₘ₂`][ADE], in `Graded/Usage.agda`. -/
  | transp {k : Nat} {Γ : Scope} {A t₁ t₂ t u : Term k Γ} {C : Term k (Γ.extend 1)}
      {κ : Universe k} {m : Mode} {γ : GradeVector Γ.length}
      (hA : Usage sig 𝟘ᶜ .zeroZero A) (ht₁ : Usage sig 𝟘ᶜ .zeroZero t₁)
      (ht₂ : Usage sig 𝟘ᶜ .zeroZero t₂) (hC : Usage sig 𝟘ᶜ .zeroZero C)
      (ht : Usage sig 𝟘ᶜ .zeroZero t) (hu : Usage sig γ m u) :
      Usage sig γ m (.transp A t₁ t₂ C κ t u)
  /-- A proof of the equality of two propositions, absent at run time as every proof, uses no
  variable, in every mode: its propositions and its two implications are checked in the mode `00ᵐ`.
  RFC: `\mathsf{propext}_{▶}` -/
  | propExt {k : Nat} {Γ : Scope} {l : Level k} {A B : Term k Γ} {t u : Term k (Γ.extend 1)}
      {m : Mode} (hA : Usage sig 𝟘ᶜ .zeroZero A) (hB : Usage sig 𝟘ᶜ .zeroZero B)
      (ht : Usage sig 𝟘ᶜ .zeroZero t) (hu : Usage sig 𝟘ᶜ .zeroZero u) :
      Usage sig 𝟘ᶜ m (.propExt l A B t u)
  /-- A proof by coinduction, absent at run time as every proof, uses no variable, in every mode:
  the arguments of its instance, its two terms, its relations, its proof and its branches are
  checked in the mode `00ᵐ`.
  RFC: `\mathsf{coind}_{▶}` -/
  | coind {k : Nat} {Γ Δ : Scope} {D : Name} {qs : List Quality} {ls : List (Level k)}
      {ps : List Grade} {as : InstanceArgs k Γ Δ} {t₁ t₂ t : Term k Γ}
      {n : Nat} {As : Terms k ((Γ.extend n).extend 2)} {gs : DestructorBranches k Γ} {m : Mode}
      (has : UsageInstanceArgs sig 𝟘ᶜ .zeroZero as) (ht₁ : Usage sig 𝟘ᶜ .zeroZero t₁)
      (ht₂ : Usage sig 𝟘ᶜ .zeroZero t₂)
      (hAs : ∀ j A, As.get j = some A → Usage sig 𝟘ᶜ .zeroZero A)
      (ht : Usage sig 𝟘ᶜ .zeroZero t)
      (hgs : ∀ i v m' a (g : Term k (((Γ.extend v).extend m').extend a)),
        gs.get i = some ⟨v, m', a, g⟩ → Usage sig 𝟘ᶜ .zeroZero g) :
      Usage sig 𝟘ᶜ m (.coind D qs ls ps as t₁ t₂ n As t gs)
  /-- A term may be given grades lower than its uses.
  RFC: `\mathsf{sub}_{▶}`

  ADE: [`sub`][ADE], in `Graded/Usage.agda`. -/
  | sub {k : Nat} {Γ : Scope} {γ δ : GradeVector Γ.length} {m : Mode} {t : Term k Γ}
      (h : Usage sig γ m t) (hle : δ ≤ᶜ γ) : Usage sig δ m t

/-- `Σ; γ ⊢ t̄ ▶ p̄; m`: checked in the mode `m`, the arguments `t̄` of a telescope whose parameters
have the grades `p̄` use the variables of their scope as `γ` allows. -/
inductive UsageArgs (sig : Signature) : {k : Nat} → {Γ : Scope} → {ps : List Parameter} →
    GradeVector Γ.length → Mode → Args k Γ ps → Prop where
  /-- No argument uses no variable.
  RFC: `\mathsf{tel}_{\varepsilon▶}` -/
  | nil {k : Nat} {Γ : Scope} {m : Mode} : UsageArgs sig 𝟘ᶜ m (.nil : Args k Γ [])
  /-- The first argument, of grade `p.usage`, checked in the mode `m ⊙ p.usage`, and the others.
  RFC: `\mathsf{tel}_{,▶}` -/
  | cons {k : Nat} {Γ : Scope} {p : Parameter} {ps : List Parameter} {t : Term k Γ}
      {ts : Args k Γ ps} {m : Mode} {γ δ : GradeVector Γ.length} (ht : Usage sig γ (m ⊙ p.usage) t)
      (hts : UsageArgs sig δ m ts) :
      UsageArgs sig ((p.usage ·ᶜ γ) +ᶜ δ) m (.cons t ts : Args k Γ (p :: ps))

/-- `Σ; γ ⊢ ā ▶ m`: checked in the mode `m`, the arguments `ā` of an instance use the variables of
their scope as `γ` allows. -/
inductive UsageInstanceArgs (sig : Signature) : {k : Nat} → {Γ Δ : Scope} → GradeVector Γ.length →
    Mode → InstanceArgs k Γ Δ → Prop where
  /-- No argument uses no variable.
  RFC: `\mathsf{arg}_{\varepsilon▶}` -/
  | nil {k : Nat} {Γ : Scope} {m : Mode} : UsageInstanceArgs sig 𝟘ᶜ m (.nil : InstanceArgs k Γ [])
  /-- The arguments of the parameters before a variable, and its argument, checked in the mode `m`.
  RFC: `\mathsf{arg}_{x▶}` -/
  | var {k : Nat} {Γ Δ : Scope} {as : InstanceArgs k Γ Δ} {a : Term k Γ} {m : Mode}
      {γ δ : GradeVector Γ.length} (has : UsageInstanceArgs sig γ m as) (ha : Usage sig δ m a) :
      UsageInstanceArgs sig (γ +ᶜ δ) m (.snoc (e := .var) as a)
  /-- The arguments of the parameters before a second-order variable, and the abstraction for it,
  whose term, checked in the mode `m`, uses each variable of the telescope as its grade `pᵢ`
  allows, as `⌜m⌝ · pᵢ`.
  RFC: `\mathsf{arg}_{X▶}` -/
  | secondOrder {k : Nat} {Γ Δ : Scope} {ps : List Parameter} {ψ : ResultOwnership Grade ps.length}
      {as : InstanceArgs k Γ Δ} {B : Term k (Γ.extend ps.length)} {m : Mode}
      {γ δ : GradeVector Γ.length} (has : UsageInstanceArgs sig γ m as)
      (hB : Usage sig (δ.extendParams m.grade ps) m B) :
      UsageInstanceArgs sig (γ +ᶜ δ) m (.snoc (e := .secondOrder ps ψ) as B)

/-- `Σ; γ ⊢ Θ ▶ m`: checked in the mode `m`, the types of the telescope `Θ` use the variables of its
scope as `γ` allows.
Its counterpart in ADE applies once for each entry.

ADE: [`ΠΣₘ`][ADE], in `Graded/Usage.agda`. -/
inductive UsageTelescope (sig : Signature) : {k : Nat} → {Γ : Scope} → {ps : List Parameter} →
    GradeVector Γ.length → Mode → Telescope k Γ ps → Prop where
  /-- The empty telescope uses no variable.
  RFC: `\Theta_{\varepsilon▶}` -/
  | nil {k : Nat} {Γ : Scope} {m : Mode} : UsageTelescope sig 𝟘ᶜ m (.nil : Telescope k Γ [])
  /-- The type of the first entry, checked in the mode `m ⊙ p`, and the types after it, which use
  its variable as `⌜m⌝ · q` allows.
  RFC: `\Theta_{,▶}` -/
  | cons {k : Nat} {Γ : Scope} {ps : List Parameter} {q : Grade} {p : Parameter} {A : Term k Γ}
      {Θ : Telescope k (.var :: Γ) ps} {m : Mode} {γ δ : GradeVector Γ.length}
      (hA : Usage sig γ (m ⊙ p.usage) A)
      (hΘ : UsageTelescope sig (Γ := .var :: Γ) (δ ∙ (m.grade * q)) m Θ) :
      UsageTelescope sig ((p.usage ·ᶜ γ) +ᶜ δ) m (.cons q p A Θ)
  /-- A telescope may be given grades lower than its uses.
  RFC: `\mathsf{sub}_{\Theta▶}` -/
  | sub {k : Nat} {Γ : Scope} {ps : List Parameter} {Θ : Telescope k Γ ps} {m : Mode}
      {γ δ : GradeVector Γ.length} (h : UsageTelescope sig γ m Θ) (hle : δ ≤ᶜ γ) :
      UsageTelescope sig δ m Θ

end

/-- `Σ; γ ⊢ c̄ ▶ m`: checked in the mode `m`, the telescopes of the constructors `c̄` of a data
type, at the instance `ι`, use the variables of their scope as `γ` allows, the uses of all the
constructors added, since the type mentions all of them. -/
inductive UsageConstructors (sig : Signature) {j g k : Nat} {Δ : Scope} (ι : Instance j g) :
    GradeVector Δ.length → Mode → List (Constructor j g k Δ) → Prop where
  /-- No constructor uses no variable.
  RFC: `\bar c_{\varepsilon▶}` -/
  | nil {m : Mode} : UsageConstructors sig ι 𝟘ᶜ m []
  /-- The telescope of the first constructor, and those of the others.
  RFC: `\bar c_{|▶}` -/
  | cons {c : Constructor j g k Δ} {cs : List (Constructor j g k Δ)} {m : Mode}
      {γ δ : GradeVector Δ.length} (hΘ : UsageTelescope sig γ m (c.fields ι))
      (hcs : UsageConstructors sig ι δ m cs) : UsageConstructors sig ι (γ +ᶜ δ) m (c :: cs)

/-- `Σ; γ ⊢ d̄ ▶ m`: checked in the mode `m`, the destructors `d̄` of a codata type use the
variables of their scope as `γ` allows.
Its counterpart in ADE applies once for each destructor.

ADE: [`ΠΣₘ`][ADE], in `Graded/Usage.agda`. -/
inductive UsageDestructors (sig : Signature) {k : Nat} : {Γ : Scope} → {ns : List Name} →
    GradeVector Γ.length → Mode → Destructors k Γ ns → Prop where
  /-- No destructor uses no variable.
  RFC: `\bar d_{\varepsilon▶}` -/
  | nil {Γ : Scope} {m : Mode} : UsageDestructors sig 𝟘ᶜ m (.nil : Destructors k Γ [])
  /-- The arguments and the result of the first destructor, checked in the mode `m' = m ⊙ p`, the
  result using each argument `xᵢ` as `⌜m'⌝ · qᵢ` allows, and the destructors after it, which use it
  as `⌜m⌝ · q` allows.
  RFC: `\bar d_{|▶}` -/
  | cons {Γ : Scope} {d : Name} {ns : List Name} {ps : List Parameter} {p q ς : Grade}
      {Θ : Telescope k Γ ps} {B : Term k (Γ.extend ps.length)} {κ : Universe k}
      {ψ : ResultOwnership Grade ps.length}
      {ds : Destructors k (.secondOrder ps ψ :: Γ) ns} {m : Mode} {γ δ η : GradeVector Γ.length}
      (hΘ : UsageTelescope sig γ (m ⊙ p) Θ)
      (hB : Usage sig (δ.extendTelescope (m ⊙ p).grade Θ) (m ⊙ p) B)
      (hds : UsageDestructors sig (Γ := .secondOrder ps ψ :: Γ) (η ∙ (m.grade * q)) m ds) :
      UsageDestructors sig ((p ·ᶜ (γ +ᶜ δ)) +ᶜ η) m (.cons (d := d) p q ς Θ B κ ψ ds)
  /-- Destructors may be given grades lower than their uses.
  RFC: `\mathsf{sub}_{\bar d▶}` -/
  | sub {Γ : Scope} {ns : List Name} {ds : Destructors k Γ ns} {m : Mode}
      {γ δ : GradeVector Γ.length} (h : UsageDestructors sig γ m ds) (hle : δ ≤ᶜ γ) :
      UsageDestructors sig δ m ds

/-- `⊢ Σ ▶`: the entries of the signature use the variables as their grades allow, at each instance
of their sort and grade variables.
A type declaration is checked in the signature extended by it, which declares the types of the
block that its constructors or its destructors name.
-/
inductive UsageSig : Signature → Prop where
  /-- The empty signature.
  RFC: `\mathsf{sig}_{\varnothing▶}` -/
  | empty : UsageSig []
  /-- A constant definition, whose body uses no variable.
  RFC: `\mathsf{sig}_{\mathsf{def}▶}` -/
  | constantDefinition {sig : Signature} {d : ConstantDefinition} (h : UsageSig sig)
      (hu : ∀ ι, Usage sig 𝟘ᶜ d.mode (d.body ι)) : UsageSig (.constantDefinition d :: sig)
  /-- A constant declaration, which has no body.
  RFC: `\mathsf{sig}_{\mathsf{decl}▶}` -/
  | constantDeclaration {sig : Signature} {c : ConstantDeclaration} (h : UsageSig sig) :
      UsageSig (.constantDeclaration c :: sig)
  /-- A block of data types, with the uses `γ` of the constructors of each type at each instance.
  RFC: `\mathsf{sig}_{\mathsf{data}▶}` -/
  | data {sig : Signature} {decl : TypeDeclaration}
      {Ts : List (DataType decl.sorts decl.grades decl.levels decl.scope)} (h : UsageSig sig)
      (hb : decl.body = .data Ts)
      (hu : ∀ ι, decl.constraint ι → ∀ T ∈ decl.dataTypes, ∃ γ,
        UsageConstructors (.typeDeclaration decl :: sig) ι γ .oneOne T.constructors) :
      UsageSig (.typeDeclaration decl :: sig)
  /-- A block of codata types, with the uses `γ` of the destructors of each type at each instance.
  RFC: `\mathsf{sig}_{\mathsf{codata}▶}` -/
  | codata {sig : Signature} {decl : TypeDeclaration}
      {Ts : List (CodataType decl.sorts decl.grades decl.levels decl.scope)} (h : UsageSig sig)
      (hb : decl.body = .codata Ts)
      (hu : ∀ ι, decl.constraint ι → ∀ T ∈ decl.codataTypes, ∃ γ,
        UsageDestructors (.typeDeclaration decl :: sig) γ .oneOne (T.body ι)) :
      UsageSig (.typeDeclaration decl :: sig)
  /-- The lifting of a codata type of a block of the signature, whose destructors are not checked,
  since the lifting replaces each destructor on which a later one depends by an observation of its
  term, so that the destructors lifted of a well-used type may not be well used.
  RFC: `\mathsf{sig}_{\mathsf{lift}▶}` -/
  | lifting {sig : Signature} {decl : TypeDeclaration} {F : Name} {S : List Nat} {ns : List Name}
      {body : decl.LiftingBody S ns}
      (h : UsageSig sig) (hd : .typeDeclaration decl ∈ sig) (hl : decl.Lifts sig F S body) :
      UsageSig (.typeDeclaration (decl.lifting F S ns body) :: sig)

end Sic.Core
