module

public import Sic.Core.Results.Substitution
public import Sic.Core.Soundness.Corecursors
import Sic.Core.Lifting.Functionality
import Sic.Core.Lifting.Observations
import Sic.Core.Meaning.Levels
import Sic.Core.Meaning.Levels.Results
import Sic.Core.Meaning.Uniqueness.Per
import Sic.Core.Results.Agreement
import Sic.Core.Soundness.Nesting.Positions
import Sic.Core.Soundness.Substitution
import Sic.Core.Substitution.Nesting
import Sic.Core.Syntax.Signature

/-!
# Statement of the Soundness of the Recursive Results

This module states that the recursive results of two terms at a type of a given nesting are equal
terms of this type lifted at the first term, and gathers what its proof reads of the equality and
of the liftings of an instance of a codata type.
The modules below it prove the statement: at an instance in
`Sic/Core/Soundness/Recursors/Nested/Instances.lean`, from the resumptions of
`Sic/Core/Soundness/Recursors/Nested/Resumed.lean`, and at every type in
`Sic/Core/Soundness/Recursors/Nested/Equality.lean`.

The recursive results at an instance of a codata type are corecursors of its lifting, whose state
holds the term.
Their observations step to the branches of their destructors at this state.
The equality of the destructors of a type is read destructor by destructor, and the positions of
the types of a field are read off the relation between the two types.

The second term is of an instance of the type of the first one at other levels and arguments, of
the same shape, which is all that its result reads of it.

ADE have no declared types, and no recursive results of this form.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

section

variable {sig : Signature} {ι : Interpretation}

/-! ## Relations That Do Not Read the Computation

The graph of the nestings relates the terms that compute as terms that it relates, and any terms
when the quality is that of the propositions, when the relations given at its positions do. -/

/-- The relation given at a position relates, at each type of a sort, the terms that compute as
terms that it relates, and any terms when the sort is of the quality of the propositions, and is the
same at two types equal up to their levels. -/
def LeafCongr (sig : Signature) (ι : Interpretation) (x : NestLeaf) : Prop :=
  (∀ A s, (∃ k, A.IsTypeOfSort sig s k) → ∀ a a' b b',
    (s = .prop ∨ ((∀ w, Computesι sig ι a w ↔ Computesι sig ι a' w) ∧
      ∀ w, Computesι sig ι b w ↔ Computesι sig ι b' w)) → (x A a b ↔ x A a' b')) ∧
    ∀ A A', Term.LevelEquiv A A' → x A = x A'

/-- The relation that a family of the types of a block, which relates terms only at types of a sort
of the quality of the types, gives at the positions of one of them. -/
theorem LeafCongr.blockFamily (hd : sig.Distinct) {X : BlockFamily}
    (hX : ∀ D A v w, X D A (v, w) → ∃ k, A.IsTypeOfSort sig .type k) (D : Name) :
    LeafCongr sig ι (X.leaf sig ι D) := by
  refine ⟨?_, fun A A' h => funext fun a => funext fun b => propext
    ⟨fun H B hB => H B (h.trans hB), fun H B hB => H B (h.symm.trans hB)⟩⟩
  intro A s ⟨k, hk⟩ a a' b b' h
  rcases h with rfl | ⟨ha, hb⟩
  · have hno : ¬ BlockFamily.leaf sig ι X D A a b ∧ ¬ BlockFamily.leaf sig ι X D A a' b' :=
      ⟨fun H => by
        obtain ⟨_, _, _, _, hx⟩ := H A (Term.LevelEquiv.refl A)
        obtain ⟨_, hk'⟩ := hX _ _ _ _ hx
        exact absurd (hk.unique hd hk').1 (by decide),
      fun H => by
        obtain ⟨_, _, _, _, hx⟩ := H A (Term.LevelEquiv.refl A)
        obtain ⟨_, hk'⟩ := hX _ _ _ _ hx
        exact absurd (hk.unique hd hk').1 (by decide)⟩
    exact ⟨fun H => (hno.1 H).elim, fun H => (hno.2 H).elim⟩
  · exact ⟨fun H A' hA' =>
        have ⟨v, w, hv, hw, hx⟩ := H A' hA'
        ⟨v, w, (ha v).1 hv, (hb w).1 hw, hx⟩,
      fun H A' hA' =>
        have ⟨v, w, hv, hw, hx⟩ := H A' hA'
        ⟨v, w, (ha v).2 hv, (hb w).2 hw, hx⟩⟩

/-- The relation that the truths of the propositions of a block give at the positions of one of
them. -/
theorem LeafCongr.blockTruths (X : BlockTruths) (D : Name) : LeafCongr sig ι (X.leaf D) :=
  ⟨fun _ _ _ _ _ _ _ _ => .rfl, fun _ _ h => funext fun _ => funext fun _ => propext
    ⟨fun H B hB => H B (h.trans hB), fun H B hB => H B (h.symm.trans hB)⟩⟩

theorem NestRel.congr_computes {n : Nat} {s : Quality} {τ : Nest NestLeaf} {A : Term 0 []}
    {F : TermRel} (hF : NestRel sig ι n (fun m _ => levelRel sig ι m) s τ A F)
    (hτ : Nest.All (fun x => LeafCongr sig ι x) τ) {a a' b b' : Term 0 []}
    (h : s = .prop ∨ ((∀ w, Computesι sig ι a w ↔ Computesι sig ι a' w) ∧
      ∀ w, Computesι sig ι b w ↔ Computesι sig ι b' w)) : F a b ↔ F a' b' := by
  cases hF with
  | plain _ hF => exact hF.congr_computes h
  | direct hs =>
    cases hτ with
    | direct hR => exact hR.1 _ _ hs a a' b b' h
  | codata _ _ _ _ hs | data _ _ _ _ hs =>
    rcases h with h | ⟨ha, hb⟩
    · exact absurd (hs.symm.trans h) (by decide)
    · simp only [TermRel.computed, ha, hb]
  | codataProp | dataProp => exact .rfl

/-! ## Telescopes Used More

A telescope scaled by a grade has the substitutions and the equality of the fields of the telescope,
and the terms of arguments do not depend on the parameters that they are given for. -/

theorem Telescope.scale_subst₀ {k : Nat} (r : Grade) :
    {Γ Δ : Scope} → {ps : List Parameter} → (σ : Subst₀ k Γ Δ) → (Θ : Telescope k Δ ps) →
      (Θ.scale r).subst₀ σ = (Θ.subst₀ σ).scale r
  | _, _, _, _, .nil => rfl
  | _, _, _, σ, .cons _ p A Θ =>
    congrArg (Telescope.cons .unrestrictedUnrestricted (p.scale r) (A.subst₀ σ))
      (Telescope.scale_subst₀ r (Subst₀.lift σ) Θ)

theorem TelRel.scale {n : Nat} (r : Grade) {s : Quality} :
    {rs : Nat → Nest NestLeaf} → {ps : List Parameter} → {Θ : Telescope 0 [] ps} →
      {S : FieldsRel} → TelRel sig ι n (fun m _ => levelRel sig ι m) s rs Θ S →
        TelRel sig ι n (fun m _ => levelRel sig ι m) s rs (Θ.scale r) S
  | _, _, _, _, .nil => .nil
  | _, _, _, _, .cons hA hF G hG hresp hrs =>
    .cons hA hF G (fun a ha => by
      rw [Telescope.scale_subst₀]
      exact (hG a ha).scale r) hresp hrs
  | _, _, _, _, .nested hrs hF G hG =>
    .nested hrs hF G fun a => by
      rw [Telescope.scale_subst₀]
      exact (hG a).scale r

theorem Args.exists_terms_map {k : Nat} {Γ : Scope} (f : Parameter → Parameter) :
    (ps : List Parameter) → (ts' : Args k Γ (ps.map f)) → ∃ ts : Args k Γ ps, ts.terms = ts'.terms
  | [], .nil => ⟨.nil, rfl⟩
  | _ :: ps, .cons t ts' =>
    have ⟨ts, h⟩ := Args.exists_terms_map f ps ts'
    ⟨.cons t ts, congrArg (Terms.cons t) h⟩

theorem Args.exists_terms_of_length {k : Nat} {Γ : Scope} :
    (ps ps' : List Parameter) → ps.length = ps'.length → (ts : Args k Γ ps) →
      ∃ ts' : Args k Γ ps', ts'.terms = ts.terms
  | [], [], _, .nil => ⟨.nil, rfl⟩
  | _ :: ps, _ :: ps', h, .cons t ts =>
    have ⟨ts', h'⟩ := Args.exists_terms_of_length ps ps' (Nat.succ.inj h) ts
    ⟨.cons t ts', congrArg (Terms.cons t) h'⟩

theorem Term.instantiateTerms_cast {k : Nat} {Γ : Scope} {n m : Nat} (h : n = m)
    (g : Term k (Γ.extend n)) (ts : Terms k Γ) :
    (h ▸ g : Term k (Γ.extend m)).instantiateTerms ts = g.instantiateTerms ts := by
  subst h
  rfl

theorem Term.subst_toSubst_cast {k : Nat} {ps ps' : List Parameter} (h : ps'.length = ps.length)
    (X : Term k (Scope.extend [] ps'.length)) (ts : Args k [] ps) (ts' : Args k [] ps')
    (hts : ts.terms = ts'.terms) :
    (h ▸ X : Term k (Scope.extend [] ps.length)).subst ts.toSubst = X.subst ts'.toSubst := by
  rw [← Term.instantiate_eq_subst, ← Term.instantiate_eq_subst]
  apply Option.some.inj
  rw [← Term.instantiateTerms_terms, ← Term.instantiateTerms_terms, hts,
    Term.instantiateTerms_cast h X]

/-! ## Corecursors Whose Branches Bind Their State

When the branches of a corecursor bind the variables of its state, after its arguments that vary, an
observation of it steps to the branch of its destructor at these arguments and at this state.
A corecursor whose branches bind its arguments that vary alone is the case of an empty state. -/

/-- The branch of a corecursor at the closed arguments `b̄` that vary, at the closed state `s̄` and
at the closed arguments of an observation. -/
theorem Term.instantiateTerms₃_branch {pv pz ps₁ : List Parameter} {tb : Terms 0 []}
    (g : Term 0 (((Scope.extend [] pv.length).extend pz.length).extend ps₁.length))
    (bs : Args 0 [] pv) (hbs : tb = bs.terms) (ss : Args 0 [] pz) (ts : Args 0 [] ps₁) :
    Term.instantiateTerms₃ g tb ss.terms ts.terms =
      some ((g.subst (Subst.liftN ps₁.length (Subst.append bs.toSubst ss.toSubst))).subst
        ts.toSubst) := by
  let σ₀ : Subst 0 [] [] := fun {_} y => nomatch y
  have hσ : ∀ {a} (x : Var ((Scope.extend [] pv.length).extend pz.length) a),
      Subst.append (Subst.append σ₀ bs.toSubst) ss.toSubst x =
        Subst.append bs.toSubst ss.toSubst x := fun x => by
    have h' :=
      Subst.append_liftN_rename (fun y => y) (Subst.append_empty σ₀ bs.toSubst) ss.toSubst x
    rwa [Ren.liftN_id_of _ (fun _ => rfl)] at h'
  have h := Term.instantiateTerms₃_subst_append σ₀ g bs ss ts
  rw [Term.subst_id_of (Subst.liftN_id_of _ (Subst.liftN_id_of _ (Subst.liftN_id_of _
    fun y => by cases y)))] at h
  rw [hbs]
  refine h.trans (congrArg some ((Term.subst_congr (fun x => ?_) g).trans
    (Term.subst_append _ ts.toSubst g).symm))
  have h' := Subst.append_liftN_rename (fun y => y) hσ ts.toSubst x
  rwa [Ren.liftN_id_of _ (fun _ => rfl)] at h'

/-- An observation of a corecursor whose branch binds the variables of its state steps to
this branch, at the arguments `b̄` that vary of the corecursor, at its state `s̄` and at the
arguments of the observation. -/
theorem Red.beta_states {decl : TypeDeclaration}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h₀ : sig.HasCodataType T.name decl T) {qs : List Quality} {ls : List (Level 0)}
    {ps : List Grade} (hI : decl.AsMany qs ls ps)
    {as : InstanceArgs 0 [] decl.scope} {r : Grade}
    {Ss : States 0 []} {gs : DestructorBranches 0 []} {j i : Nat} {d : Name}
    (hi : decl.codataCases[i]? = some (j, T, d)) {p q ς : Grade} {ps₀ : List Parameter}
    {Ξ : Scope} {Θ : Telescope decl.levels Ξ ps₀} {B : Term decl.levels (Ξ.extend ps₀.length)}
    {ψ : ResultOwnership Grade ps₀.length} (hpos : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ)
    (hP : (T.body hI.inst).resultNest decl.names d = .plain)
    {κ_B : Universe decl.levels} (hB : (T.body hI.inst).resultSort d = some κ_B)
    (hκ : κ_B.quality = .type) {pv pz ps₁ : List Parameter}
    {g : Term 0 (((Scope.extend [] pv.length).extend pz.length).extend ps₁.length)}
    (hg : gs.get i = some ⟨pv.length, pz.length, ps₁.length, g⟩) (bs : Args 0 [] pv)
    (hbs : as.varyingTerms pv.length .nil = bs.terms) (ss : Args 0 [] pz) (ts : Args 0 [] ps₁)
    (hT : ∃ T', ((B.substLevels hI.levelSubst).subst
      (Subst.liftN _ (hpos.obsSubstOf T.name qs ls ps
      as (.corec r T.name qs ls ps as ss.terms Ss gs)))).instantiateTerms ts.terms = some T')
    {Δ' : Scope} {D' : Name} {qs' : List Quality} {ls' : List (Level 0)} {ps'' : List Grade}
    {as' : InstanceArgs 0 [] Δ'} :
    Red (sig.interpret ι)
      (.obs D' qs' ls' ps'' as' (.corec r T.name qs ls ps as ss.terms Ss gs) d ts.terms)
      ((g.subst (Subst.liftN ps₁.length (Subst.append bs.toSubst ss.toSubst))).subst
        ts.toSubst) := by
  obtain ⟨_, hT'⟩ := hT
  refine Red.beta (sig := sig.interpret ι) (D' := D') (qs' := qs') (ls' := ls') (ps' := ps'')
    (as' := as') (r := r) (as := as) (Ss := Ss)
    (List.mem_map_of_mem (f := Entry.interpret ι) h₀.1) hi rfl hI hg
    (Term.instantiateTerms₃_branch g bs hbs ss ts) hpos hT' hB hκ ?_
  rw [hP]
  exact .plain

/-- An observation of a corecursor whose state is empty steps to the branch of its destructor, at
the arguments `b̄` that vary of the corecursor and at the arguments of the observation. -/
theorem Red.beta_state {decl : TypeDeclaration}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h₀ : sig.HasCodataType T.name decl T) {qs : List Quality} {ls : List (Level 0)}
    {ps : List Grade} (hI : decl.AsMany qs ls ps)
    {as : InstanceArgs 0 [] decl.scope} {r : Grade}
    {Ss : States 0 []} {gs : DestructorBranches 0 []} {j i : Nat} {d : Name}
    (hi : decl.codataCases[i]? = some (j, T, d)) {p q ς : Grade} {ps₀ : List Parameter}
    {Ξ : Scope} {Θ : Telescope decl.levels Ξ ps₀} {B : Term decl.levels (Ξ.extend ps₀.length)}
    {ψ : ResultOwnership Grade ps₀.length} (hpos : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ)
    (hP : (T.body hI.inst).resultNest decl.names d = .plain)
    {κ_B : Universe decl.levels} (hB : (T.body hI.inst).resultSort d = some κ_B)
    (hκ : κ_B.quality = .type) {pv ps₁ : List Parameter}
    {g : Term 0 (((Scope.extend [] pv.length).extend 0).extend ps₁.length)}
    (hg : gs.get i = some ⟨pv.length, 0, ps₁.length, g⟩) (bs : Args 0 [] pv)
    (hbs : as.varyingTerms pv.length .nil = bs.terms) (ts : Args 0 [] ps₁)
    (hT : ∃ T', ((B.substLevels hI.levelSubst).subst
      (Subst.liftN _ (hpos.obsSubstOf T.name qs ls ps
      as (.corec r T.name qs ls ps as .nil Ss gs)))).instantiateTerms ts.terms = some T')
    {Δ' : Scope} {D' : Name} {qs' : List Quality} {ls' : List (Level 0)} {ps'' : List Grade}
    {as' : InstanceArgs 0 [] Δ'} :
    Red (sig.interpret ι)
      (.obs D' qs' ls' ps'' as' (.corec r T.name qs ls ps as .nil Ss gs) d ts.terms)
      ((g.subst (Subst.liftN ps₁.length bs.toSubst)).subst ts.toSubst) := by
  have h := Red.beta_states (ι := ι) h₀ hI hi hpos hP hB hκ (pz := []) hg bs hbs .nil ts hT
    (D' := D') (qs' := qs') (ls' := ls') (ps'' := ps'') (as' := as')
  have e : g.subst (Subst.liftN ps₁.length (Subst.append bs.toSubst (Args.nil (k := 0)).toSubst)) =
      g.subst (Subst.liftN ps₁.length bs.toSubst) :=
    Term.subst_congr (Subst.liftN_congr _ fun x =>
      Subst.append_weakenN (n := 0) bs.toSubst (Args.nil (k := 0)).toSubst x) g
  exact e ▸ h

/-- An observation of a corecursor, by a destructor recursive to its own type, whose branch binds
the variables of its state and computes to a new state `z̄`, steps to the corecursor from `z̄`, at
the arguments of the instance that the result of the destructor gives. -/
theorem RedStar.beta_recursive (hd : sig.Distinct) (hpre : sig.HasPrelude)
    {decl : TypeDeclaration}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h₀ : sig.HasCodataType T.name decl T) {qs : List Quality} {ls : List (Level 0)}
    {ps : List Grade} (hI : decl.AsMany qs ls ps)
    {as : InstanceArgs 0 [] decl.scope} {r : Grade}
    {Ss : States 0 []} {gs : DestructorBranches 0 []} {j i : Nat} {d : Name}
    (hi : decl.codataCases[i]? = some (j, T, d)) {p q ς : Grade} {ps₀ : List Parameter}
    {Ξ : Scope} {Θ : Telescope decl.levels Ξ ps₀} {B : Term decl.levels (Ξ.extend ps₀.length)}
    {ψ : ResultOwnership Grade ps₀.length} (hpos : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ)
    (hrec : B.blockNest decl.names = .direct T.name)
    {n : Nat} {ps' : List Parameter} {S : Telescope 0 (Scope.extend [] n) ps'}
    {κs : List (Universe 0)} (hSs : Ss.stateOf decl.names T.name = some ⟨n, ps', S, κs⟩)
    {κ_B : Universe decl.levels} (hB : (T.body hI.inst).resultSort d = some κ_B)
    (hκ : κ_B.quality = .type) {pv pz ps₁ : List Parameter}
    {g : Term 0 (((Scope.extend [] pv.length).extend pz.length).extend ps₁.length)}
    (hg : gs.get i = some ⟨pv.length, pz.length, ps₁.length, g⟩) (bs : Args 0 [] pv)
    (hbs : as.varyingTerms pv.length .nil = bs.terms) (ss : Args 0 [] pz) (ts : Args 0 [] ps₁)
    {qs₁ : List Quality} {ls₁ : List (Level 0)} {ps₂ : List Grade} {Δ₁ : Scope}
    {as₁ : InstanceArgs 0 [] Δ₁}
    (hT : ((B.substLevels hI.levelSubst).subst
      (Subst.liftN _ (hpos.obsSubstOf T.name qs ls ps
      as (.corec r T.name qs ls ps as ss.terms Ss gs)))).instantiateTerms ts.terms =
        some (.inst T.name qs₁ ls₁ ps₂ as₁))
    {S' : Telescope 0 [] ps'} (hn : S.instantiateTerms (as₁.varyingTerms n .nil) = some S')
    (hsort : hI.sort.quality = .type)
    {qs₃ : List Quality} {ls₃ : List (Level 0)} {ps₃ : List Grade} {Δ₃ : Scope}
    {as₃ : InstanceArgs 0 [] Δ₃} {x : Term 0 []}
    (hv : RedStar (sig.interpret ι)
      ((g.subst (Subst.liftN ps₁.length (Subst.append bs.toSubst ss.toSubst))).subst ts.toSubst)
      (.ctor "Step" qs₃ ls₃ ps₃ as₃ "next" (.cons x .nil)))
    (zs : Args 0 [] ps') (hx : Term.Packs sig ι x zs.terms)
    {Δ' : Scope} {D' : Name} {qs' : List Quality} {ls' : List (Level 0)} {ps'' : List Grade}
    {as' : InstanceArgs 0 [] Δ'} :
    RedStar (sig.interpret ι)
      (.obs D' qs' ls' ps'' as' (.corec r T.name qs ls ps as ss.terms Ss gs) d ts.terms)
      (.corec r T.name qs ls ps as₁ zs.terms Ss gs) := by
  refine .step (u₁ := Term.observed decl.names (some T.name) r qs ls ps
    (.inst T.name qs₁ ls₁ ps₂ as₁) Ss gs hI.sort
    (((T.body hI.inst).resultConstant d).getD .unrestrictedUnrestricted)
    ((g.subst (Subst.liftN ps₁.length (Subst.append bs.toSubst ss.toSubst))).subst ts.toSubst))
    (Red.beta (sig := sig.interpret ι) (D' := D') (qs' := qs')
    (ls' := ls') (ps' := ps'') (as' := as') (r := r) (as := as) (Ss := Ss)
    (List.mem_map_of_mem (f := Entry.interpret ι) h₀.1) hi rfl hI hg
    (Term.instantiateTerms₃_branch g bs hbs ss ts) hpos hT hB hκ ?_) ?_
  · rw [hpos.resultNest decl.names (hd.destructors_nodup h₀), hrec]
    exact .block trivial
  · simp only [Term.observed, hSs, hn]
    exact RedStar.resume_next hpre hv zs hx hsort

/-! ## Corecursors of Liftings

The corecursor of a lifting binds its state in its branches, which observe, at its arguments that
vary, the instance and the term of the corecursor. -/

/-- The instance that the branches of the corecursor of a lifting observe, at closed arguments that
vary and a closed term, is the instance at these arguments. -/
theorem InstanceArgs.liftingBound_subst_snocVarying (decl : TypeDeclaration)
    (as : InstanceArgs 0 [] decl.scope) (t : Term 0 []) :
    (as.liftingBound decl).subst ((as.varying decl.varying).snocVarying t).toSubst = as := by
  rw [InstanceArgs.liftingBound,
    InstanceArgs.subst_rename_of
      (θ' := Subst.append (fun x => by cases x) (as.varying decl.varying).toSubst)
      (fun x => (Args.toSubst_snocVarying_weakenTop _ t x).trans (Subst.append_empty _ _ x).symm),
    InstanceArgs.boundVarying_subst_append, InstanceArgs.subst_id_of (fun x => by cases x),
    InstanceArgs.withVarying_split]

/-- The term that the branches of the corecursor of a lifting observe, at closed arguments that vary
and a closed term, is this term. -/
theorem TypeDeclaration.liftingTop_subst_snocVarying (decl : TypeDeclaration)
    (bs : Args 0 [] decl.varyingParams) (t : Term 0 []) :
    (decl.liftingTop (k := 0) (Γ := [])).subst (bs.snocVarying t).toSubst = t := by
  rw [TypeDeclaration.liftingTop, Term.var₀, Term.subst]
  show (Args.toSubst (bs.snocVarying t) (Var.top _)).instantiate .nil = t
  rw [Args.toSubst_snocVarying_top]
  exact (Term.instantiate_eq_subst (ps := []) t .nil).trans
    (Term.subst_id_of (fun x => by cases x) t)

/-! ## Equality of the Destructors, Position by Position

The equality of the destructors of a codata type relates two observations when, at each destructor,
it relates them at arguments that the equality of its telescope relates: by the equality of its
result when the destructor is not recursive, by the relation that the nesting gives its result when
it is recursive, and by the equality of its result at its nesting when it is nested.
The converse is stated for the destructors none of which is nested. -/

theorem DesRel.of_positions (hd : sig.Distinct) {n : Nat} {s : Quality} {k' : Nat}
    (L : Fin k' → Level 0) :
    {Γ : Scope} → {ns : List Name} → (ds : Destructors k' Γ ns) → {rs : Nat → Nest NestLeaf} →
      {θ : Subst 0 [] Γ} → {S : ObsRel} →
      DesRel sig ι n (fun m _ => levelRel sig ι m) s rs (ds.substLevels L) @θ S →
      {o₁ o₂ : Observations} →
      (∀ (d : Name) (p q ς : Grade) (ps : List Parameter) (Ξ : Scope) (Θ : Telescope k' Ξ ps)
        (B : Term k' (Ξ.extend ps.length)) (ψ : ResultOwnership Grade ps.length)
        (hpos : ds.Pos d p q ς Ξ Θ B ψ), rs hpos.index = .plain → ∀ SΘ : FieldsRel,
        TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain)
          ((Θ.substLevels L).subst (hpos.obsSubst o₁ θ)) SΘ →
        ∀ (ts us : Args 0 [] ps), SΘ ts.terms us.terms → ∀ (v : Term 0 []) (F : TermRel),
        Computesι sig ι
          ((B.substLevels L).subst (Subst.append (hpos.obsSubst o₁ θ) ts.toSubst)) v →
        FieldRel sig ι n (fun m _ => levelRel sig ι m) hpos.sort.quality v F →
        hpos.sort.quality ≤ s → F ((o₁ d ps).subst ts.toSubst) ((o₂ d ps).subst us.toSubst)) →
      (∀ (d : Name) (p q ς : Grade) (ps : List Parameter) (Ξ : Scope) (Θ : Telescope k' Ξ ps)
        (B : Term k' (Ξ.extend ps.length)) (ψ : ResultOwnership Grade ps.length)
        (hpos : ds.Pos d p q ς Ξ Θ B ψ) (Y : NestLeaf), rs hpos.index = .direct Y →
        ∀ SΘ : FieldsRel, TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain)
          ((Θ.substLevels L).subst (hpos.obsSubst o₁ θ)) SΘ →
        ∀ (ts us : Args 0 [] ps), SΘ ts.terms us.terms →
        Y ((B.substLevels L).subst (Subst.append (hpos.obsSubst o₁ θ) ts.toSubst))
          ((o₁ d ps).subst ts.toSubst) ((o₂ d ps).subst us.toSubst)) →
      (∀ (d : Name) (p q ς : Grade) (ps : List Parameter) (Ξ : Scope) (Θ : Telescope k' Ξ ps)
        (B : Term k' (Ξ.extend ps.length)) (ψ : ResultOwnership Grade ps.length)
        (hpos : ds.Pos d p q ς Ξ Θ B ψ) (νs : List (Nest NestLeaf)), rs hpos.index = .inst νs →
        ∀ SΘ : FieldsRel, TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain)
          ((Θ.substLevels L).subst (hpos.obsSubst o₁ θ)) SΘ →
        ∀ (ts us : Args 0 [] ps), SΘ ts.terms us.terms → ∀ F : TermRel,
        NestRel sig ι n (fun m _ => levelRel sig ι m) s (.inst νs)
          ((B.substLevels L).subst (Subst.append (hpos.obsSubst o₁ θ) ts.toSubst)) F →
        F ((o₁ d ps).subst ts.toSubst) ((o₂ d ps).subst us.toSubst)) →
      S o₁ o₂
  | _, _, .nil, _, _, _, h, _, _, _, _, _ => by
    cases h
    trivial
  | _, _, .cons (d := d) (ps := ps) p q ς Θ B _ ψ ds, rs, θ, _, h, o₁, o₂, hv, hy, hn => by
    have ih := levelRel_isPer_lt (ι := ι) hd n
    cases h with
    | @nested _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SΘ νs hrs hΘ F hF hBresp G hG =>
      have hSp := TelRel.isPer hd ih (fun _ => .plain) hΘ
      have hA : AbstractionRel SΘ F (o₁ d ps) (o₂ d ps) := fun ts us hts =>
        hn d p q ς ps _ Θ B ψ .here νs hrs SΘ hΘ ts us hts _ (hrs ▸ hF ts (hSp.left hts))
      exact ⟨hA, DesRel.of_positions hd L ds (hG _)
        (fun d' p' q' ς' ps' Ξ' Θ' B' ψ' hpos => hv d' p' q' ς' ps' Ξ' Θ' B' ψ' (.there hpos))
        (fun d' p' q' ς' ps' Ξ' Θ' B' ψ' hpos => hy d' p' q' ς' ps' Ξ' Θ' B' ψ' (.there hpos))
        fun d' p' q' ς' ps' Ξ' Θ' B' ψ' hpos => hn d' p' q' ς' ps' Ξ' Θ' B' ψ' (.there hpos)⟩
    | @recursive _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SΘ Y hrs hΘ F hF hBresp G hG =>
      have hSp := TelRel.isPer hd ih (fun _ => .plain) hΘ
      have hA : AbstractionRel SΘ F (o₁ d ps) (o₂ d ps) := fun ts us hts =>
        (hF ts (hSp.left hts) _ _).2 (hy d p q ς ps _ Θ B ψ .here Y hrs SΘ hΘ ts us hts)
      exact ⟨hA, DesRel.of_positions hd L ds (hG _)
        (fun d' p' q' ς' ps' Ξ' Θ' B' ψ' hpos => hv d' p' q' ς' ps' Ξ' Θ' B' ψ' (.there hpos))
        (fun d' p' q' ς' ps' Ξ' Θ' B' ψ' hpos => hy d' p' q' ς' ps' Ξ' Θ' B' ψ' (.there hpos))
        fun d' p' q' ς' ps' Ξ' Θ' B' ψ' hpos => hn d' p' q' ς' ps' Ξ' Θ' B' ψ' (.there hpos)⟩
    | @cons _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SΘ hΘ F hB hF hκ hBresp G hG hresp hrs0 =>
      have hSp := TelRel.isPer hd ih (fun _ => .plain) hΘ
      have hEp := AbstractionRel.isPer hSp (fun ts hts =>
        have ⟨v, hv'⟩ := hB ts hts
        FieldRel.isPer hd ih (hF ts hts v hv')) hBresp
      have hA : AbstractionRel SΘ F (o₁ d ps) (o₂ d ps) := fun ts us hts => by
        have htt := hSp.left hts
        obtain ⟨v, hv''⟩ := hB ts htt
        exact hv d p q ς ps _ Θ B ψ .here hrs0 SΘ hΘ ts us hts v _ hv'' (hF ts htt v hv'') hκ
      have hff := hEp.left hA
      exact ⟨hA, DesRel.of_positions hd L ds (hG _ hff)
        (fun d' p' q' ς' ps' Ξ' Θ' B' ψ' hpos => hv d' p' q' ς' ps' Ξ' Θ' B' ψ' (.there hpos))
        (fun d' p' q' ς' ps' Ξ' Θ' B' ψ' hpos => hy d' p' q' ς' ps' Ξ' Θ' B' ψ' (.there hpos))
        fun d' p' q' ς' ps' Ξ' Θ' B' ψ' hpos => hn d' p' q' ς' ps' Ξ' Θ' B' ψ' (.there hpos)⟩

theorem DesRel.positions (hd : sig.Distinct) {n : Nat} {s : Quality} {k' : Nat}
    (L : Fin k' → Level 0) :
    {Γ : Scope} → {ns : List Name} → (ds : Destructors k' Γ ns) → {rs : Nat → Nest NestLeaf} →
      (∀ i, rs i = .plain ∨ ∃ Y, rs i = .direct Y) → {θ : Subst 0 [] Γ} → {S : ObsRel} →
      DesRel sig ι n (fun m _ => levelRel sig ι m) s rs (ds.substLevels L) @θ S →
      {o : Observations} → S o o →
      ∀ (d : Name) (p q ς : Grade) (ps : List Parameter) (Ξ : Scope) (Θ : Telescope k' Ξ ps)
        (B : Term k' (Ξ.extend ps.length)) (ψ : ResultOwnership Grade ps.length)
        (hpos : ds.Pos d p q ς Ξ Θ B ψ) (SΘ : FieldsRel),
        TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain)
          ((Θ.substLevels L).subst (hpos.obsSubst o θ)) SΘ →
        ∀ (ts us : Args 0 [] ps), SΘ ts.terms us.terms →
        (rs hpos.index = .plain → ∀ (v : Term 0 []) (F : TermRel),
          Computesι sig ι
            ((B.substLevels L).subst (Subst.append (hpos.obsSubst o θ) ts.toSubst)) v →
          FieldRel sig ι n (fun m _ => levelRel sig ι m) hpos.sort.quality v F →
          F ((o d ps).subst ts.toSubst) ((o d ps).subst us.toSubst)) ∧
        ∀ Y, rs hpos.index = .direct Y →
          Y ((B.substLevels L).subst (Subst.append (hpos.obsSubst o θ) ts.toSubst))
            ((o d ps).subst ts.toSubst) ((o d ps).subst us.toSubst)
  | _, _, .nil, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpos, _, _, _, _, _ =>
    nomatch hpos
  | _, _, .cons _ _ _ _ _ _ _ ds, _, hN, _, _, h, _, ho, _, _, _, _, _, _, _, _, _, hpos, _, hΘ',
      ts, us, hts => by
    have ihm := levelRel_isPer_lt (ι := ι) hd n
    cases h with
    | nested hrs => rcases hN 0 with h0 | ⟨_, h0⟩ <;> rw [h0] at hrs <;> cases hrs
    | @recursive _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SΘ Y hrs hΘ F hF _ G hG =>
      obtain ⟨hA, hGo⟩ := ho
      cases hpos with
      | here =>
        have hts' := (TelRel.unique hd ihm hΘ' _ _ hΘ _ _).1 hts
        have hSp := TelRel.isPer hd ihm (fun _ => .plain) hΘ
        refine ⟨fun h0 => (nomatch hrs.symm.trans h0), fun Y' h0 => ?_⟩
        cases hrs.symm.trans h0
        exact (hF ts (hSp.left hts') _ _).1 (hA ts us hts')
      | there hpos' =>
        exact DesRel.positions hd L ds (fun i => hN (i + 1)) (hG _) hGo _ _ _ _ _ _ _ _ _ hpos'
          _ hΘ' ts us hts
    | @cons _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SΘ hΘ F hB hF _ _ G hG _ hrs =>
      obtain ⟨hA, hGo⟩ := ho
      cases hpos with
      | here =>
        have hts' := (TelRel.unique hd ihm hΘ' _ _ hΘ _ _).1 hts
        have hSp := TelRel.isPer hd ihm (fun _ => .plain) hΘ
        have htt := hSp.left hts'
        refine ⟨fun _ v _ hv hF' => ?_, fun Y' h0 => nomatch hrs.symm.trans h0⟩
        exact (FieldRel.unique hd ihm (hF ts htt v hv) _ _ hF' _ _).1 (hA ts us hts')
      | there hpos' =>
        exact DesRel.positions hd L ds (fun i => hN (i + 1)) (hG _ hA) hGo _ _ _ _ _ _ _ _ _ hpos'
          _ hΘ' ts us hts

/-- The relation of the destructors carries a telescope in `U_n` at each destructor that is plain or
recursive, at the observations that it relates. -/
theorem DesRel.telRel {n : Nat} {s : Quality} {k' : Nat} (L : Fin k' → Level 0) :
    {Γ : Scope} → {ns : List Name} → (ds : Destructors k' Γ ns) → {rs : Nat → Nest NestLeaf} →
      (∀ i, rs i = .plain ∨ ∃ Y, rs i = .direct Y) → {θ : Subst 0 [] Γ} → {S : ObsRel} →
      DesRel sig ι n (fun m _ => levelRel sig ι m) s rs (ds.substLevels L) @θ S →
      {o : Observations} → S o o →
      ∀ {d : Name} {p q ς : Grade} {ps : List Parameter} {Ξ : Scope} {Θ : Telescope k' Ξ ps}
        {B : Term k' (Ξ.extend ps.length)} {ψ : ResultOwnership Grade ps.length}
        (hpos : ds.Pos d p q ς Ξ Θ B ψ),
        ∃ SΘ, TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain)
          ((Θ.substLevels L).subst (hpos.obsSubst o θ)) SΘ
  | _, _, .nil, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpos => nomatch hpos
  | _, _, .cons _ _ _ _ _ _ _ ds, _, hN, _, _, h, _, ho, _, _, _, _, _, _, _, _, _, hpos => by
    cases h with
    | nested hrs => rcases hN 0 with h0 | ⟨_, h0⟩ <;> rw [h0] at hrs <;> cases hrs
    | recursive _ hΘ _ _ _ _ hG =>
      cases hpos with
      | here => exact ⟨_, hΘ⟩
      | there hpos' => exact DesRel.telRel L ds (fun i => hN (i + 1)) (hG _) ho.2 hpos'
    | cons hΘ _ _ _ _ _ _ hG _ _ =>
      cases hpos with
      | here => exact ⟨_, hΘ⟩
      | there hpos' => exact DesRel.telRel L ds (fun i => hN (i + 1)) (hG _ ho.1) ho.2 hpos'

/-- The relation of the destructors relates, at a recursive destructor whose result is a type, the
observations `f` by this destructor to themselves by the relation that the nesting gives its result,
when they compute as observations that it relates to themselves, at arguments that the equality of
its telescope at `f` relates. -/
theorem DesRel.recursiveAt (hd : sig.Distinct) {n : Nat} {k' : Nat} (L : Fin k' → Level 0)
    {d : Name} {p q ς : Grade} {ps : List Parameter} {Y : NestLeaf}
    (hY : ∀ A a a' b b', (∀ w, Computesι sig ι a w ↔ Computesι sig ι a' w) →
      (∀ w, Computesι sig ι b w ↔ Computesι sig ι b' w) → (Y A a b ↔ Y A a' b')) :
    {Γ : Scope} → {ns : List Name} → (ds : Destructors k' Γ ns) → {rs : Nat → Nest NestLeaf} →
      {θ : Subst 0 [] Γ} → {S : ObsRel} →
      DesRel sig ι n (fun m _ => levelRel sig ι m) .type rs (ds.substLevels L) @θ S →
      {o f : Observations} → S o o → ObsEquiv sig ι .type (ds.substLevels L) f o →
      ∀ {Ξ : Scope} {Θ : Telescope k' Ξ ps} {B : Term k' (Ξ.extend ps.length)}
        {ψ : ResultOwnership Grade ps.length} (hpos : ds.Pos d p q ς Ξ Θ B ψ),
        hpos.sort.quality = .type → rs hpos.index = .direct Y → ∀ SΘ : FieldsRel,
        TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain)
          ((Θ.substLevels L).subst (hpos.obsSubst f θ)) SΘ →
        ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms →
          Y ((B.substLevels L).subst (Subst.append (hpos.obsSubst f θ) ts.toSubst))
            ((f d ps).subst ts.toSubst) ((f d ps).subst ts.toSubst)
  | _, _, .nil, _, _, _, _, _, _, _, _, _, _, _, _, hpos, _, _, _, _, _, _ => nomatch hpos
  | _, _, .cons _ _ _ _ _ _ _ ds, _, _, _, h, o, f, ho, hfo, _, _, _, _, hpos, hq, hY0, SΘ',
      hΘ', ts, hts => by
    have ihm := levelRel_isPer_lt (ι := ι) hd n
    cases h with
    | nested hrs =>
      cases hpos with
      | here => exact nomatch hrs.symm.trans hY0
      | there hpos' =>
        rename_i hG
        exact DesRel.recursiveAt hd L hY ds (hG _) ho.2 hfo.tail hpos' hq hY0 SΘ' hΘ' ts hts
    | @recursive _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SΘ Y' hrs hΘ F hF _ G hG =>
      cases hpos with
      | here =>
        cases hrs.symm.trans hY0
        have hts' := (TelRel.unique hd ihm hΘ' _ _ hΘ _ _).1 hts
        have hSp := TelRel.isPer hd ihm (fun _ => .plain) hΘ
        have hc := (hfo.head (s' := .type) nofun (.inr hq)).resolve_left nofun ts.toSubst
        exact (hY _ _ _ _ _ hc hc).2 ((hF ts (hSp.left hts') _ _).1 (ho.1 ts ts hts'))
      | there hpos' =>
        exact DesRel.recursiveAt hd L hY ds (hG _) ho.2 hfo.tail hpos' hq hY0 SΘ' hΘ' ts hts
    | @cons _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SΘ hΘ F hB hF _ _ G hG hresp hrs =>
      cases hpos with
      | here => exact nomatch hrs.symm.trans hY0
      | there hpos' =>
        obtain ⟨hSf, hfoE⟩ := AbstractionRel.of_obsEquiv
          (TelRel.isPer hd ihm (fun _ => .plain) hΘ)
          (fun ts hts => have ⟨v, hv⟩ := hB ts hts; ⟨v, hF ts hts v hv⟩) hfo ho.1
        exact DesRel.recursiveAt hd L hY ds (hG _ hSf) ((hresp _ _ hfoE o o).2 ho.2) hfo.tail
          hpos' hq hY0 SΘ' hΘ' ts hts

end

section

variable {sig : Signature} {ι : Interpretation} {v : Lifting.Variables}

/-! ## Recursive Results and Liftings of an Instance

The recursive result of a term of an instance of a codata type and the lifting of an instance are
read off the instance, and a type that the graph reads as a field is a type. -/

theorem Term.emptyPosition_instantiate {k : Nat} {Γ : Scope} (κ : Universe k) (r χ : Grade) :
    {ps : List Parameter} → (T : Term k (Γ.extend ps.length)) → (ts : Args k Γ ps) →
      (Term.emptyPosition κ r χ T).instantiate ts = Term.emptyPosition κ r χ (T.instantiate ts)
  | [], _, .nil => rfl
  | _ :: _, T, .cons _ ts => Term.emptyPosition_instantiate κ r χ (T.subst₀ _) ts

theorem Term.emptyPosition_motiveAt {k : Nat} {Γ : Scope} (κ : Universe k) (r χ : Grade)
    {ps : List Parameter} (T : Term k ((Γ.extend ps.length).extend 1)) (bs : Args k Γ ps)
    (t : Term k Γ) :
    (Term.emptyPosition κ r χ T).motiveAt bs t = Term.emptyPosition κ r χ (T.motiveAt bs t) :=
  Term.emptyPosition_instantiate κ r χ (T.subst₀ _) bs

/-- The result of the type lifted in the branches of the corecursor of its lifting is a position of
the empty state. -/
theorem BlockResults.inBranches_weakenN_self {k : Nat} {Γ : Scope} (ℱ : BlockResults k Γ)
    (decl : TypeDeclaration) (N : Name) (κ : Universe k) (r : Grade)
    (T : Term k (((Γ.extend (decl.varyingParams.length + 1)).extend
      decl.varyingParams.length).extend 1)) (m : Nat) :
    ∃ (κ' : Universe k) (r' χ : Grade) (X : Term k _),
      ((ℱ.inBranches decl N κ r T).weakenN m N).2 = Term.emptyPosition κ' r' χ X := by
  unfold BlockResults.weakenN BlockResults.inBranches BlockResults.set
  rw [ite_eq_left rfl]
  exact ⟨_, _, _, _, rfl⟩

theorem Term.NestedResult.inst_inv {k : Nat} (hd : sig.Distinct) {Γ : Scope} {ρ : Lifting k Γ Γ}
    {φ : BlockResults k Γ}
    {ns : List (Nest Name)} {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) {qs : List Quality} {ls : List (Level k)} {ps : List Grade}
    {as : InstanceArgs k Γ decl.scope} {t e : Term k Γ}
    (hres : Term.NestedResult sig v ρ φ (.inst ns) (.inst D qs ls ps as) t e) :
    ∃ (hI : decl.AsMany qs ls ps)
      (S : List Nat) (ms : List (Lifting.Result k)) (Δ' : Scope) (as' : InstanceArgs k Γ Δ')
      (nms : List Name)
      (body : decl.LiftingBody S nms)
      (gs : DestructorBranches k Γ),
      e = .corec v.recursion (Lifting.name D S) (qs ++ [v.quality]) (ls ++ ms.map (·.level))
        (v.grades ps ms) (as'.withVarying ((as.varying decl.varying).snocVarying t)) .nil
        (.cons (decl.varyingParams.length + 1) .nil [] .nil) gs ∧
      ∃ has : InstanceArgs.Lifts sig v ρ (ns.drop decl.varying) (as.uniform decl.varying) S ms as',
      (∀ μ ∈ ns.take decl.varying, μ = .plain) ∧
      .typeDeclaration (decl.lifting D S nms body) ∈ sig ∧
      (∀ i d, nms[i]? = some d →
        ∃ (p q ς : Grade) (ps₁ : List Parameter) (Ξ : Scope) (Θ : Telescope decl.levels Ξ ps₁)
          (B : Term decl.levels (Ξ.extend ps₁.length)) (ψ : ResultOwnership Grade ps₁.length)
          (_ : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ) (g : _),
        gs.get i = some ⟨decl.varyingParams.length + 1, 0, ps₁.length, g⟩) ∧
      (∀ i d (p q ς : Grade) (ps₁ : List Parameter) (Ξ : Scope)
        (Θ : Telescope decl.levels Ξ ps₁) (B : Term decl.levels (Ξ.extend ps₁.length))
        (ψ : ResultOwnership Grade ps₁.length)
        (g : Term k (((Γ.extend (decl.varyingParams.length + 1)).extend 0).extend ps₁.length)),
        nms[i]? = some d → (hpos : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ) →
        B.blockNest decl.names = .plain →
        gs.get i = some ⟨decl.varyingParams.length + 1, 0, ps₁.length, g⟩ →
        Term.NestedResult sig v ((ρ.liftN (decl.varyingParams.length + 1)).liftN ps₁.length)
          ((φ.weakenN (decl.varyingParams.length + 1)).weakenN ps₁.length)
          (B.nest (fun _ => none)
            (Nesting.liftN ps₁.length
              (hpos.nesting (Nesting.liftN decl.varying (Nesting.ofArgs (ns.drop decl.varying))))))
          ((B.substLevels hI.levelSubst).subst
            (Subst.liftN _ (hpos.obsSubstOf D qs ls ps (as.liftingBound decl) decl.liftingTop)))
          (decl.liftingTop.observation D qs ls ps (as.liftingBound decl) d ps₁) g) ∧
      (∀ i d (p q ς : Grade) (ps₁ : List Parameter) (Ξ : Scope)
        (Θ : Telescope decl.levels Ξ ps₁) (B : Term decl.levels (Ξ.extend ps₁.length))
        (ψ : ResultOwnership Grade ps₁.length)
        (g : Term k (((Γ.extend (decl.varyingParams.length + 1)).extend 0).extend ps₁.length)),
        nms[i]? = some d → (T.body hI.inst).Pos d p q ς Ξ Θ B ψ →
        B.blockNest decl.names = .direct D →
        gs.get i = some ⟨decl.varyingParams.length + 1, 0, ps₁.length, g⟩ →
        ∃ (κ : Universe k) (r χ : Grade) (X : Term k _), g = Term.emptyPosition κ r χ X) ∧
      (∀ μ ∈ ns.drop decl.varying, ¬ μ.Holds (Lifting.name D S)) ∧
      ∀ i d (p q ς : Grade) (ps₁ : List Parameter) (Ξ : Scope)
        (Θ : Telescope decl.levels Ξ ps₁) (B : Term decl.levels (Ξ.extend ps₁.length))
        (ψ : ResultOwnership Grade ps₁.length)
        (g : Term k (((Γ.extend (decl.varyingParams.length + 1)).extend 0).extend ps₁.length)),
        nms[i]? = some d → (hpos : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ) →
        gs.get i = some ⟨decl.varyingParams.length + 1, 0, ps₁.length, g⟩ →
        Term.NestedResult sig v
          ((ρ.inBranches hI D (Lifting.name D S) (hI.lifted D nms body v has.length_eq).sort
            v.recursion as (decl.liftedInstanceAt (Lifting.name D S) (qs ++ [v.quality])
              (ls ++ ms.map (·.level)) (v.grades ps ms)
              (as'.rename (Ren.weakenN (decl.varyingParams.length + 1))))).liftN ps₁.length)
          ((φ.inBranches decl (Lifting.name D S) (hI.lifted D nms body v has.length_eq).sort
            v.recursion (decl.liftedInstanceAt (Lifting.name D S) (qs ++ [v.quality])
              (ls ++ ms.map (·.level)) (v.grades ps ms)
              (as'.rename (Ren.weakenN (decl.varyingParams.length + 1))))).weakenN ps₁.length)
          (B.nest (Nest.marks [D] fun _ => Lifting.name D S)
            (Nesting.liftN ps₁.length (hpos.nesting (Nesting.liftN decl.varying
              (Nesting.ofArgs (ns.drop decl.varying))))))
          ((B.substLevels hI.levelSubst).subst
            (Subst.liftN _ (hpos.obsSubstOf D qs ls ps (as.liftingBound decl) decl.liftingTop)))
          (decl.liftingTop.observation D qs ls ps (as.liftingBound decl) d ps₁) g := by
  generalize hA : Term.inst D qs ls ps as = A at hres
  cases hres with
  | inst h₂ _ hI₂ hνs hasu has₂ hvn _ hL₂ _ hgs₂ hN₂ hgt₂ =>
    injection hA with _ _ hD hqs hls hps has
    subst hD hqs hls hps
    obtain ⟨rfl, hT⟩ := hd.hasCodataType_unique h h₂
    cases eq_of_heq hT
    cases eq_of_heq has
    subst hνs hasu
    have hDn : D ∈ decl.names := h.2.2 ▸ TypeDeclaration.codata_name_mem_names h.2.1
    refine ⟨hI₂, _, _, _, _, _, _, _, rfl, has₂, hvn, hL₂, hgs₂,
      fun i d p q ς ps₁ Ξ Θ B ψ g hi hpos hB hg => ?_,
      fun i d p q ς ps₁ Ξ Θ B ψ g hi hpos hB hg => ?_, hN₂, hgt₂⟩
    · have h₀ := hgt₂ i d p q ς ps₁ Ξ Θ B ψ g hi hpos hg
      rw [Term.nest_of_unmarked (Nest.marks_singleton_eq_none hDn id _) (fun _ _ => rfl) _ B
        hB] at h₀
      refine h₀.agree (P := (· ≠ _)) (fun E hE hEN => ?_)
        ((Lifting.AgreesOn.of_set _ _ _).symm.liftN _) fun E hE =>
          BlockResults.weakenN_congr _ (ite_eq_right hE).symm
      rcases Term.holds_nest B hE with ⟨_, ⟨⟩⟩ | hE
      obtain ⟨ν, hν, h'⟩ := (Nesting.Holds.of_pos hpos (hE.of_liftN _) |>.of_liftN _).of_ofArgs
      exact hN₂ ν hν (hEN ▸ h')
    · have h₀ := hgt₂ i d p q ς ps₁ Ξ Θ B ψ g hi hpos hg
      obtain ⟨-, _, _, _, _, _, rfl⟩ := Term.blockNest_direct_inv B hB
      simp only [Term.nest, Nest.marks, List.mem_singleton, ite_true] at h₀
      obtain ⟨_, _, _, _, _, _, -, rfl⟩ := h₀.inv_direct
      obtain ⟨κ, r, χ, X, hX⟩ := BlockResults.inBranches_weakenN_self φ decl (Lifting.name _ _)
        _ v.recursion _ ps₁.length
      rw [hX]
      exact ⟨_, _, _, _, Term.emptyPosition_motiveAt _ _ _ _ _ _⟩

theorem Term.Lifts.inst_lifted (hd : sig.Distinct) {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} (h : sig.HasCodataType D decl T)
    {ρ : Lifting 0 [] []} (hρ : ∀ {a} (x : Var [] a), ρ.motive x = none) {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} (hI : decl.AsMany qs ls ps) {ns : List (Nest Name)}
    {as : InstanceArgs 0 [] decl.scope}
    {S : List Nat} {ms : List (Lifting.Result 0)} {Δ' : Scope} {as' : InstanceArgs 0 [] Δ'}
    (has : InstanceArgs.Lifts sig v ρ (ns.drop decl.varying) (as.uniform decl.varying) S ms as')
    {t A' : Term 0 []} {mA : Lifting.Result 0}
    (hL : Term.Lifts sig v ρ (.inst ns) t (.inst D qs ls ps as) A' mA) :
    Δ' = decl.uniformScope.lifted S ∧
      A' = .inst (Lifting.name D S) (qs ++ [v.quality]) (ls ++ ms.map (·.level)) (v.grades ps ms)
        (as'.withVarying ((as.varying decl.varying).snocVarying t)) := by
  obtain ⟨_, _, _, _, rfl, has', -⟩ :=
    hL.inst_inv hd (fun _ h => h) h.1 (h.2.2 ▸ TypeDeclaration.codata_name_mem_names h.2.1) hI
  obtain ⟨rfl, rfl, hsg⟩ := InstanceArgs.Lifts.unique hd has has'
  cases hsg
  have hqpL := hI.toAsMany.lifting v has.length_eq
  obtain ⟨hΔ, -⟩ := has.instantiates hρ S
    (fun i => (decl.liftingMotive S hqpL.inst i).substLevels
      ((ls ++ ms.map (·.level)).getFin (hI.length_lifted has.length_eq)))
    (fun _ _ => Iff.rfl)
    (fun j h₁ h₂ => TypeDeclaration.liftingMotive_inst has.nodup hI has.length_eq j h₁ h₂)
  refine ⟨hΔ, ?_⟩
  rw [Args.rename_id_of (fun x => by cases x)]

theorem FieldRel.validType {n : Nat} {s : Quality} {A v : Term 0 []} {F : TermRel}
    (hd : sig.Distinct) (hF : FieldRel sig ι n (fun m _ => levelRel sig ι m) s v F)
    (hA : Computesι sig ι A v) : ValidType₀ sig ι A := by
  cases hF with
  | univ _ hu =>
    exact ⟨hd, v, v, _, hA, hA, .univ n (levelRel_univ_iff.2 hu), .univ n (levelRel_univ_iff.2 hu),
      fun _ _ => .rfl⟩
  | univBelow _ m _ hu => exact ⟨hd, v, v, _, hA, hA, .univ m hu, .univ m hu, fun _ _ => .rfl⟩
  | prop hu =>
    exact ⟨hd, v, v, fun _ _ => _, hA, hA, .prop n _ (levelRel_prop_iff.2 hu) fun _ _ => .rfl,
      .prop n _ (levelRel_prop_iff.2 hu) fun _ _ => .rfl, fun _ _ => .rfl⟩
  | propBelow m _ hu =>
    exact ⟨hd, v, v, fun _ _ => _, hA, hA, .prop m _ hu fun _ _ => .rfl,
      .prop m _ hu fun _ _ => .rfl, fun _ _ => .rfl⟩

/-! ## Soundness of the Recursive Results

The recursive results of two terms of a nested field are equal terms of its type lifted.
They have none at a type without position and at an instance of a data type. -/

/-- The recursive results of the closed terms `t₁` and `t₂`, of the types `A₁` and `A₂`, whose
nesting is `λ`, are equal terms of `A₁` lifted at `t₁`, when this type lifted is a type: `ρ₁` and
`ρ₂` give the types of the block their motives, and `φ₁` and `φ₂` the results of the terms of these
types, on each side.
The binder `ν` stands for `λ`. -/
def ResultSoundAt (sig : Signature) (ι : Interpretation) (v : Lifting.Variables)
    (ρ₁ ρ₂ : Lifting 0 [] []) (φ₁ φ₂ : BlockResults 0 []) (ν : Nest Name)
    (A₁ A₂ t₁ t₂ : Term 0 []) : Prop :=
  ∀ (e₁ e₂ A' : Term 0 []) (m : Lifting.Result 0),
    Term.NestedResult sig v ρ₁ φ₁ ν A₁ t₁ e₁ → Term.NestedResult sig v ρ₂ φ₂ ν A₂ t₂ e₂ →
    Term.Lifts sig v ρ₁ ν t₁ A₁ A' m → ValidType₀ sig ι A' → ValidEqTerm₀ sig ι e₁ e₂ A'

/-- The relation `x` given at a position that holds the type `D` of the block relates, at two
instances of `D` that `E` relates, terms whose recursive results are equal terms of the motive of
`D` lifted at the first one. -/
def ResultLeaf (sig : Signature) (ι : Interpretation) (v : Lifting.Variables)
    (ρ₁ ρ₂ : Lifting 0 [] []) (φ₁ φ₂ : BlockResults 0 []) (E : IndexRel (Term 0 []))
    (D : Name) (x : NestLeaf) : Prop :=
  ∀ A₁ A₂, E D A₁ A₂ → ∀ a a', x A₁ a a' → ResultSoundAt sig ι v ρ₁ ρ₂ φ₁ φ₂ (.direct D) A₁ A₂ a a'

/-- A type without position lifts no closed term, and its recursive results are equal terms of
nothing. -/
theorem ResultSoundAt.plain {ρ₁ ρ₂ : Lifting 0 [] []} {φ₁ φ₂ : BlockResults 0 []}
    {A₁ A₂ t₁ t₂ : Term 0 []} : ResultSoundAt sig ι v ρ₁ ρ₂ φ₁ φ₂ .plain A₁ A₂ t₁ t₂ :=
  fun _ _ _ _ _ _ hL _ => (hL.not_avoidsLifted rfl fun x _ => nomatch x).elim

/-- An instance of a data type, whose nesting is that of an instance, has no recursive result. -/
theorem ResultSoundAt.data (hd : sig.Distinct) {decl : TypeDeclaration} {D : Name}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} (h : sig.HasDataType D decl T)
    {qs : List Quality} {ls : List (Level 0)} {ps : List Grade} {as : InstanceArgs 0 [] decl.scope}
    {ns : List (Nest Name)} {ρ₁ ρ₂ : Lifting 0 [] []} {φ₁ φ₂ : BlockResults 0 []}
    {A₂ t₁ t₂ : Term 0 []} :
    ResultSoundAt sig ι v ρ₁ ρ₂ φ₁ φ₂ (.inst ns) (.inst D qs ls ps as) A₂ t₁ t₂ := by
  intro _ _ _ _ h₁
  generalize hA : Term.inst D qs ls ps as = A at h₁
  cases h₁ with
  | inst h' => exact (hd.inst_data_codata h h' hA).elim

/-- Two abstractions for a destructor whose result has no position, which the equality of the
destructor relates, are equal terms of its result type at two equal substitutions of its
arguments. -/
theorem AbstractionRel.validEqTerm (hd : sig.Distinct) {n : Nat} {s : Quality} {Γ : Scope}
    {ps : List Parameter} {Θ : Telescope 0 Γ ps} {B : Term 0 (Γ.extend ps.length)}
    {θ : Subst 0 [] Γ} {SΘ : FieldsRel}
    (hΘ : TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain) (Θ.subst θ) SΘ)
    {F : Terms 0 [] → TermRel}
    (hF : ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms →
      NestRel sig ι n (fun m _ => levelRel sig ι m) s .plain (B.subst (Subst.append θ ts.toSubst))
        (F ts.terms))
    {g₁ g₂ : Term 0 (Scope.extend [] ps.length)} (hg : AbstractionRel SΘ F g₁ g₂)
    (τ₁ τ₂ : Subst 0 [] (Scope.extend [] ps.length))
    (hτ : EqSubst sig ι (Context.empty.append (Θ.subst θ)) τ₁ τ₂) :
    ValidEqTerm₀ sig ι (g₁.subst τ₁) (g₂.subst τ₂) (B.subst (Subst.append θ τ₁)) := by
  obtain ⟨ts, rfl⟩ := Subst.exists_args ps @τ₁
  obtain ⟨us, rfl⟩ := Subst.exists_args ps @τ₂
  have hts := (TelRel.eqSubst_iff_plain hd hΘ ts us).2 hτ
  have htt := (TelRel.isPer hd (levelRel_isPer_lt hd _) (fun _ => .plain) hΘ).left hts
  cases hF ts htt with
  | plain hA hF' => exact hF'.validEqTerm hd hA (hg ts us hts)

/-- The relation of the destructors, at observations `f` that compute as observations `o` that it
relates to themselves, relates `o` by the destructors after the first one, at the observation by
the first one in `f`. -/
theorem DesRel.tail_at (hd : sig.Distinct) {n : Nat} {rs : Nat → Nest NestLeaf} {Γ : Scope}
    {d : Name} {ns : List Name} {ps : List Parameter} {p q ς : Grade} {Θ : Telescope 0 Γ ps}
    {B : Term 0 (Γ.extend ps.length)} {κ : Universe 0} {ψ : ResultOwnership Grade ps.length}
    {ds : Destructors 0 (.secondOrder ps ψ :: Γ) ns} {θ : Subst 0 [] Γ} {S : ObsRel}
    (h : DesRel sig ι n (fun m _ => levelRel sig ι m) .type rs (.cons (d := d) p q ς Θ B κ ψ ds)
      @θ S)
    {o f : Observations} (ho : S o o)
    (hfo : ObsEquiv sig ι .type (.cons (d := d) p q ς Θ B κ ψ ds) f o) :
    ∃ S', DesRel sig ι n (fun m _ => levelRel sig ι m) .type (fun i => rs (i + 1)) ds
      (Subst.snoc (e := .secondOrder ps ψ) θ (f d ps)) S' ∧ S' o o := by
  cases h with
  | nested _ _ _ _ _ G hG => exact ⟨G, hG _, ho.2⟩
  | recursive _ _ _ _ _ G hG => exact ⟨G, hG _, ho.2⟩
  | cons hΘ F hB hF _ _ G hG hresp _ _ =>
    obtain ⟨hSf, hfoE⟩ := AbstractionRel.of_obsEquiv
      (TelRel.isPer hd (levelRel_isPer_lt (ι := ι) hd n) (fun _ => .plain) hΘ)
      (fun ts hts => have ⟨v, hv⟩ := hB ts hts; ⟨v, hF ts hts v hv⟩) hfo ho.1
    exact ⟨G (f d ps), hG _ hSf, (hresp _ _ hfoE o o).2 ho.2⟩

/-- The relation of the destructors, at observations `f` that compute as observations that it
relates to themselves, gives the observation by a first destructor without position in `f` the
equality of its result, at arguments that the equality of its telescope relates. -/
theorem DesRel.head_validEqTerm (hd : sig.Distinct) {n : Nat} {rs : Nat → Nest NestLeaf}
    {Γ : Scope} {d : Name} {ns : List Name} {ps : List Parameter} {p q ς : Grade}
    {Θ : Telescope 0 Γ ps} {B : Term 0 (Γ.extend ps.length)} {κ : Universe 0}
    {ψ : ResultOwnership Grade ps.length} {ds : Destructors 0 (.secondOrder ps ψ :: Γ) ns}
    {θ : Subst 0 [] Γ} {S : ObsRel}
    (h : DesRel sig ι n (fun m _ => levelRel sig ι m) .type rs (.cons (d := d) p q ς Θ B κ ψ ds)
      @θ S)
    (hrs : rs 0 = .plain) {o f : Observations} (ho : S o o)
    (hfo : ObsEquiv sig ι .type (.cons (d := d) p q ς Θ B κ ψ ds) f o)
    (τ₁ τ₂ : Subst 0 [] (Scope.extend [] ps.length))
    (hτ : EqSubst sig ι (Context.empty.append (Θ.subst θ)) τ₁ τ₂) :
    ValidEqTerm₀ sig ι ((f d ps).subst τ₁) ((f d ps).subst τ₂) (B.subst (Subst.append θ τ₁)) := by
  cases h with
  | nested hrs' | recursive hrs' => exact nomatch hrs.symm.trans hrs'
  | cons hΘ F hB hF _ _ _ _ _ _ _ =>
    obtain ⟨hSf, -⟩ := AbstractionRel.of_obsEquiv
      (TelRel.isPer hd (levelRel_isPer_lt (ι := ι) hd n) (fun _ => .plain) hΘ)
      (fun ts hts => have ⟨v, hv⟩ := hB ts hts; ⟨v, hF ts hts v hv⟩) hfo ho.1
    exact AbstractionRel.validEqTerm hd hΘ
      (fun ts hts => have ⟨v, hv⟩ := hB ts hts; .plain hv (hF ts hts v hv)) hSf τ₁ τ₂ hτ

theorem Term.subst_lift_toSubst_rename {ps : List Parameter} (ts : Args 0 [] ps) {m : Nat}
    (t : Term 0 ((Scope.extend [] m).extend 1)) :
    (t.rename (Ren.liftN 1 (Ren.liftN m (Ren.weakenN ps.length)))).subst
      (Subst.lift (Subst.liftN m ts.toSubst)) = t :=
  have h₀ : ∀ {a} (x : Var [] a), ts.toSubst (Ren.weakenN ps.length x) =
      (fun {_} y => nomatch y : Subst 0 [] []) x := fun x => nomatch x
  have h₁ : ∀ {a} (x : Var [] a), (fun {_} y => nomatch y : Subst 0 [] []) x = Var.eta x :=
    fun x => nomatch x
  (Term.subst_rename_of (Subst.liftN_rename_of 1 (Subst.liftN_rename_of m h₀)) t).trans
    (Term.subst_id_of (Subst.liftN_id_of 1 (Subst.liftN_id_of m h₁)) t)

/-- Closed results are the same under the new variables of closed arguments. -/
theorem BlockResults.weakenN_subst_closed {ps : List Parameter} (ts : Args 0 [] ps)
    (φ : BlockResults 0 []) : (φ.weakenN ps.length).subst ts.toSubst = φ :=
  funext fun E => congrArg (Sigma.mk _) (Term.subst_lift_toSubst_rename ts (φ E).2)

theorem HasEq.validEqTerm_whnf (hd : sig.Distinct) {A v t u : Term 0 []} {R : TermRel}
    (hA : Computesι sig ι A v) (hR : HasEq sig ι v R) (ht : Whnf (sig.interpret ι) t)
    (hu : Whnf (sig.interpret ι) u) (h : R t u) : ValidEqTerm₀ sig ι t u A :=
  ⟨⟨hd, v, v, R, hA, hA, hR, hR, fun _ _ => .rfl⟩,
    fun _ => ⟨v, t, u, R, hA, ht.computes, hu.computes, hR, h⟩,
    fun ⟨v', hv', _⟩ => by
      cases Computesι.det hd hA hv'
      exact ⟨v, R, hA, hR, h⟩⟩

/-- The recursive result that a branch of the corecursor of a lifting gives for the observation of
its term by a destructor, at the closed arguments that vary of an instance, a closed term and closed
arguments of the destructor, is that of the observation of this term at the instance, at the
nestings of the instance, when its arguments that vary have none. -/
theorem Term.NestedResult.lifting_closed {ρ : Lifting 0 [] []} {φ : BlockResults 0 []}
    {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} {I : Instance decl.sorts decl.grades}
    {L : Fin decl.levels → Level 0}
    {as : InstanceArgs 0 [] decl.scope} {ns : List (Nest Name)} {d : Name} {p q ς : Grade}
    {ps₁ : List Parameter} {Ξ : Scope} {Θ : Telescope decl.levels Ξ ps₁}
    {B : Term decl.levels (Ξ.extend ps₁.length)} {ψ : ResultOwnership Grade ps₁.length}
    {hpos : (T.body I).Pos d p q ς Ξ Θ B ψ}
    {g : Term 0 (((Scope.extend [] (decl.varyingParams.length + 1)).extend 0).extend ps₁.length)}
    (hN : Term.NestedResult sig v ((ρ.liftN (decl.varyingParams.length + 1)).liftN ps₁.length)
      ((φ.weakenN (decl.varyingParams.length + 1)).weakenN ps₁.length)
      (B.nest (fun _ => none)
        (Nesting.liftN ps₁.length
          (hpos.nesting (Nesting.liftN decl.varying (Nesting.ofArgs (ns.drop decl.varying))))))
      ((B.substLevels L).subst
        (Subst.liftN _ (hpos.obsSubstOf D qs ls ps (as.liftingBound decl) decl.liftingTop)))
      (decl.liftingTop.observation D qs ls ps (as.liftingBound decl) d ps₁) g)
    (hvn : ∀ μ ∈ ns.take decl.varying, μ = .plain) (t : Term 0 []) (ts : Args 0 [] ps₁) :
    Term.NestedResult sig v ρ φ
      (B.nest (fun _ => none) (Nesting.liftN ps₁.length (hpos.nesting (Nesting.ofArgs ns))))
      ((B.substLevels L).subst
        (Subst.append (hpos.obsSubstOf D qs ls ps as t) ts.toSubst))
      ((t.observation D qs ls ps as d ps₁).subst ts.toSubst)
      ((g.subst (Subst.liftN ps₁.length ((as.varying decl.varying).snocVarying t).toSubst)).subst
        ts.toSubst) := by
  let bs := (as.varying decl.varying).snocVarying t
  have h := (hN.subst ((Lifting.Substitutes.closedArgs ρ bs).liftN ps₁.length)).subst
    (Lifting.Substitutes.closedArgs ρ ts)
  erw [Term.observation_subst,
    Term.subst_subst_of (Subst.liftN_subst_of ps₁.length
      (hpos.obsSubstOf_subst bs.toSubst D qs ls ps (as.liftingBound decl) decl.liftingTop)),
    InstanceArgs.liftingBound_subst_snocVarying, TypeDeclaration.liftingTop_subst_snocVarying,
    Term.subst_append (hpos.obsSubstOf D qs ls ps as t) ts.toSubst,
    ← Nesting.ofArgs_eq_liftN_drop decl.varying ns hvn] at h
  have hφ : (BlockResults.subst (Subst.liftN ps₁.length bs.toSubst)
      ((φ.weakenN (decl.varyingParams.length + 1)).weakenN ps₁.length)).subst ts.toSubst = φ := by
    rw [BlockResults.weakenN_subst]
    erw [BlockResults.weakenN_subst_closed bs]
    exact BlockResults.weakenN_subst_closed ts φ
  erw [hφ] at h
  exact h

/-- An observation of the corecursor of a lifting, at closed arguments that vary and a closed term,
by a destructor that lifts a recursive destructor, whose branch gives an empty position, computes to
the corecursor of the lifting at the arguments that vary of the result of the destructor that it
lifts and at the observation of the term. -/
theorem RedStar.lifting_recursive (hd : sig.Distinct) (hpre : sig.HasPrelude)
    {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} (h : sig.HasCodataType D decl T)
    {S : List Nat} {nms : List Name} {body : decl.LiftingBody S nms}
    (hLf : decl.Lifts sig D S body) (hLm : .typeDeclaration (decl.lifting D S nms body) ∈ sig)
    {ρ : Lifting 0 [] []} (hρ : ∀ {a} (x : Var [] a), ρ.motive x = none) {qs : List Quality}
    {ls : List (Level 0)} {ms : List (Lifting.Result 0)} {ps : List Grade}
    (hI : decl.AsMany qs ls ps) {nsA : List (Nest Name)} {as : InstanceArgs 0 [] decl.uniformScope}
    {as' : InstanceArgs 0 [] (decl.uniformScope.lifted S)}
    (has : InstanceArgs.Lifts sig v ρ nsA as S ms as')
    (bs : Args 0 [] decl.varyingParams) (t : Term 0 []) {gs : DestructorBranches 0 []} {i : Nat}
    {d : Name} (hi : nms[i]? = some d) {p q ς : Grade} {ps₁ : List Parameter} {Ξ : Scope}
    {Θ : Telescope decl.levels Ξ ps₁} {B : Term decl.levels (Ξ.extend ps₁.length)}
    {ψ : ResultOwnership Grade ps₁.length} (hpos : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ)
    (hB : B.blockNest decl.names = .direct D) {p' q' ς' : Grade} {ps₁' : List Parameter}
    {Ξ' : Scope} {Θ' : Telescope (decl.levels + S.length) Ξ' ps₁'}
    {B' : Term (decl.levels + S.length) (Ξ'.extend ps₁'.length)}
    {ψ' : ResultOwnership Grade ps₁'.length}
    (hpos' : Destructors.Pos d p' q' ς' (body (hI.lifting v has.length_eq).inst) Ξ' Θ' B' ψ')
    {g : Term 0 (((Scope.extend [] (decl.varyingParams.length + 1)).extend 0).extend ps₁.length)}
    (hg : gs.get i = some ⟨decl.varyingParams.length + 1, 0, ps₁.length, g⟩)
    (hgp : ∃ (κ : Universe 0) (r χ : Grade) (X : Term 0 _), g = Term.emptyPosition κ r χ X) :
    ∃ (m : Lifting.Result 0) (hps : ps₁' = ps₁.map (Parameter.scale (v.recursion * m.factor))),
      (hps ▸ (Θ'.substLevels
            ((ls ++ ms.map (·.level)).getFin (hI.length_lifted has.length_eq))).subst
          (hpos'.obsSubstOf (Lifting.name D S) (qs ++ [v.quality]) (ls ++ ms.map (·.level))
            (v.grades ps ms) (as'.withVarying (bs.snocVarying t))
            (.corec v.recursion (Lifting.name D S) (qs ++ [v.quality]) (ls ++ ms.map (·.level))
              (v.grades ps ms) (as'.withVarying (bs.snocVarying t)) .nil
              (.cons (decl.varyingParams.length + 1) .nil [] .nil) gs)) :
        Telescope 0 [] (ps₁.map (Parameter.scale (v.recursion * m.factor)))) =
        ((Θ.substLevels hI.levelSubst).subst
          (hpos.obsSubstOf D qs ls ps (as.withVarying bs) t)).scale (v.recursion * m.factor) ∧
      ∀ (ts : Args 0 [] ps₁) (ts' : Args 0 [] ps₁'), ts.terms = ts'.terms →
      ∃ (Δ : Scope) (qs' : List Quality) (ls' : List (Level 0)) (ps' : List Grade)
        (cs : InstanceArgs 0 [] (Δ.extend decl.varying)),
        (B.substLevels hI.levelSubst).subst
            (Subst.append (hpos.obsSubstOf D qs ls ps (as.withVarying bs) t) ts.toSubst) =
          .inst D qs' ls' ps' cs ∧
        (B'.substLevels ((ls ++ ms.map (·.level)).getFin (hI.length_lifted has.length_eq))).subst
            (Subst.append (hpos'.obsSubstOf (Lifting.name D S) (qs ++ [v.quality])
              (ls ++ ms.map (·.level)) (v.grades ps ms) (as'.withVarying (bs.snocVarying t))
              (.corec v.recursion (Lifting.name D S) (qs ++ [v.quality]) (ls ++ ms.map (·.level))
                (v.grades ps ms) (as'.withVarying (bs.snocVarying t)) .nil
                (.cons (decl.varyingParams.length + 1) .nil [] .nil) gs)) ts'.toSubst) =
          .inst (Lifting.name D S) (qs ++ [v.quality]) (ls ++ ms.map (·.level)) (v.grades ps ms)
            (as'.withVarying ((cs.varying decl.varying).snocVarying
              ((t.observation D qs ls ps (as.withVarying bs) d ps₁).subst ts.toSubst))) ∧
        ((hI.lifted D nms body v has.length_eq).sort.quality = .type →
          hpos'.sort.quality = .type →
          ∀ {Δ'' : Scope} {D'' : Name} {qs'' : List Quality} {ls'' : List (Level 0)}
            {ps'' : List Grade} {as'' : InstanceArgs 0 [] Δ''},
          RedStar (sig.interpret ι)
            (.obs D'' qs'' ls'' ps'' as''
              (.corec v.recursion (Lifting.name D S) (qs ++ [v.quality]) (ls ++ ms.map (·.level))
                (v.grades ps ms) (as'.withVarying (bs.snocVarying t)) .nil
                (.cons (decl.varyingParams.length + 1) .nil [] .nil) gs) d ts.terms)
            (.corec v.recursion (Lifting.name D S) (qs ++ [v.quality]) (ls ++ ms.map (·.level))
              (v.grades ps ms) (as'.withVarying ((cs.varying decl.varying).snocVarying
                ((t.observation D qs ls ps (as.withVarying bs) d ps₁).subst ts.toSubst))) .nil
              (.cons (decl.varyingParams.length + 1) .nil [] .nil) gs)) := by
  have hid : ∀ {a} (x : Var [] a), ρ.ren x = x := fun x => nomatch x
  let declL := decl.lifting D S nms body
  let TL : CodataType declL.sorts declL.grades declL.levels declL.scope := decl.liftingType D S body
  have hTL : sig.HasCodataType (Lifting.name D S) declL TL := Signature.hasCodataType_lifting hLm
  have hiL : declL.codataCases[i]? = some (0, TL, d) := by
    show (List.map (fun c => (0, TL, c)) nms ++ [])[i]? = _
    rw [List.append_nil, List.getElem?_map, hi]
    rfl
  let e := Term.corec v.recursion (Lifting.name D S) (qs ++ [v.quality]) (ls ++ ms.map (·.level))
    (v.grades ps ms) (as'.withVarying (bs.snocVarying t)) .nil
    (.cons (decl.varyingParams.length + 1) .nil [] .nil) gs
  obtain ⟨m, rfl, hΘ, hres⟩ := TypeDeclaration.Lifts.observation_direct (v := v) hd h hLf hρ hI has
    bs t hpos hB hpos' (e.observation (Lifting.name D S) (qs ++ [v.quality])
      (ls ++ ms.map (·.level)) (v.grades ps ms) (as'.withVarying (bs.snocVarying t)))
  rw [Args.rename_id_of hid, Term.rename_id_of hid, Telescope.rename_id_of hid] at hΘ
  refine ⟨m, rfl, hΘ, fun ts ts' hts => ?_⟩
  obtain ⟨Δ, qs', ls', ps', bsB, rfl⟩ :=
    TypeDeclaration.Lifts.result_direct hd h hLf hI has.length_eq hpos hB hpos'
  let X := (bsB.substLevels hI.levelSubst).subst
    (Subst.liftN ps₁.length (hpos.obsSubstOf D qs ls ps (as.withVarying bs) t))
  have hR := hres X rfl
  rw [Term.rename_id_of hid, Args.rename_id_of hid, Args.rename_id_of (Ren.liftN_id_of _ hid),
    Term.rename_id_of (Ren.liftN_id_of _ hid)] at hR
  have hW : ((Term.inst (Lifting.name D S) (qs ++ [v.quality]) (ls ++ ms.map (·.level))
      (v.grades ps ms) ((as'.rename (Ren.weakenN ps₁.length)).withVarying
        ((X.varying decl.varying).snocVarying
          (t.observation D qs ls ps (as.withVarying bs) d ps₁))))).subst ts.toSubst =
      .inst (Lifting.name D S) (qs ++ [v.quality]) (ls ++ ms.map (·.level)) (v.grades ps ms)
        (as'.withVarying (((X.subst ts.toSubst).varying decl.varying).snocVarying
          ((t.observation D qs ls ps (as.withVarying bs) d ps₁).subst ts.toSubst))) := by
    simp only [Term.subst]
    rw [InstanceArgs.withVarying_subst, Args.snocVarying_subst, InstanceArgs.varying_subst,
      InstanceArgs.subst_rename_of (θ' := fun {_} (y : Var [] _) => nomatch y)
        (fun (x : Var [] _) => nomatch x),
      InstanceArgs.subst_id_of (fun (x : Var [] _) => nomatch x)]
    simp only [X, InstanceArgs.varying_subst]
  refine ⟨Δ, qs', _, ps', X.subst ts.toSubst, (Term.subst_append _ ts.toSubst _).symm, ?_,
    fun hsort hq => ?_⟩
  · rw [← Term.subst_append, ← Term.subst_toSubst_cast ((List.length_map _).trans rfl) _ ts ts' hts]
    simp only [Destructors.Pos.obsSubstOf]
    erw [hR]
    exact hW
  obtain ⟨κ', r', χ', X', rfl⟩ := hgp
  have hT : ((B'.substLevels (hI.lifted D nms body v has.length_eq).levelSubst).subst
      (Subst.liftN _ (hpos'.obsSubstOf (Lifting.name D S) (qs ++ [v.quality])
        (ls ++ ms.map (·.level)) (v.grades ps ms) (as'.withVarying (bs.snocVarying t))
          e))).instantiateTerms ts.terms =
      some (.inst (Lifting.name D S) (qs ++ [v.quality]) (ls ++ ms.map (·.level)) (v.grades ps ms)
        (as'.withVarying (((X.subst ts.toSubst).varying decl.varying).snocVarying
          ((t.observation D qs ls ps (as.withVarying bs) d ps₁).subst ts.toSubst)))) := by
    rw [← Term.instantiateTerms_cast ((List.length_map _).trans rfl)]
    simp only [Destructors.Pos.obsSubstOf]
    erw [hR, Term.instantiateTerms_terms, Term.instantiate_eq_subst, hW]
  intro Δ'' D'' qs'' ls'' ps'' as''
  exact RedStar.beta_recursive (ι := ι) (n := decl.varyingParams.length + 1) (S := .nil)
    (κs := []) (pz := []) (D' := D'')
    (qs' := qs'') (ls' := ls'') (ps'' := ps'') (as' := as'') hd hpre hTL
    (hI.lifted D nms body v has.length_eq) hiL hpos'
    (TypeDeclaration.Lifts.blockNest_direct hd h hLf _
      (by rw [hI.toAsMany.lifted_inst (hI.lifting v has.length_eq)]; exact hpos) hB hpos')
    (by simp [declL, TL, States.stateOf, TypeDeclaration.lifting, TypeDeclaration.names,
      TypeDeclaration.liftingType, States.get]; rfl)
    (hpos'.resultSort (hd.destructors_nodup hTL)) hq hg (bs.snocVarying t)
    (InstanceArgs.varyingTerms_withVarying _ _) .nil ts hT
    (by
      rw [show decl.varyingParams.length + 1 =
          (List.replicate (decl.varying + 1) (⟨.zero, .zero⟩ : Parameter)).length from rfl,
        InstanceArgs.varyingTerms_withVarying]
      exact (Telescope.instantiateTerms_terms _ _).trans rfl) hsort
    (.refl _) .nil
    (show Term.Packs sig ι (.ctor "Unit" [] [.zero] [] .nil "mk" .nil) .nil from
      by rw [Term.Packs.eq_1]; exact ⟨_, _, _, _, _, (Whnf.ctor ..).computes⟩)

theorem Destructors.Pos.nest_substLevels {α : Type} {k k' : Nat} (L : Fin k → Level k') {d : Name}
    {p q ς : Grade} {ps : List Parameter} :
    {Γ : Scope} → {nms : List Name} → {ds : Destructors k Γ nms} → {Ξ : Scope} →
      {Θ : Telescope k Ξ ps} → {B : Term k (Ξ.extend ps.length)} →
      {ψ : ResultOwnership Grade ps.length} → (hpos : ds.Pos d p q ς Ξ Θ B ψ) →
      (ν : Nesting α Γ) →
        B.nest (fun _ => none) (Nesting.liftN ps.length (hpos.nesting @ν)) =
          (B.substLevels L).nest (fun _ => none)
            (Nesting.liftN ps.length ((hpos.substLevels L).nesting @ν))
  | _, _, _, _, _, B, _, .here, _ => (Term.nest_substLevels (fun _ => none) L B).symm
  | _, _, _, _, _, _, _, .there h, _ => h.nest_substLevels L _

theorem Nest.Rel₃.cast {α β γ : Type} {r : α → β → γ → Prop} {n : Nest α} {m m' : Nest β}
    {o o' : Nest γ} (h : Nest.Rel₃ r n m o) (hm : m = m') (ho : o = o') : Nest.Rel₃ r n m' o' :=
  hm ▸ ho ▸ h

/-- The observations compute alike by the first destructor at any two substitutions of its
arguments, unless its result is a proposition, when the quality `s` bounds that of its result. -/
theorem ObsEquiv.at {s : Quality} {Γ : Scope} {d : Name} {ns : List Name} {ps : List Parameter}
    {p q ς : Grade} {Θ : Telescope 0 Γ ps} {B : Term 0 (Γ.extend ps.length)} {κ : Universe 0}
    {ψ : ResultOwnership Grade ps.length} {ds : Destructors 0 (.secondOrder ps ψ :: Γ) ns}
    {f₁ f₂ o₁ o₂ : Observations}
    (hf₁ : ObsEquiv sig ι s (.cons (d := d) p q ς Θ B κ ψ ds) f₁ o₁)
    (hf₂ : ObsEquiv sig ι s (.cons (d := d) p q ς Θ B κ ψ ds) f₂ o₂) (hκ : κ.quality ≤ s)
    (τ₁ τ₂ : Subst 0 [] (Scope.extend [] ps.length)) :
    κ.quality = .prop ∨ ((∀ w, Computesι sig ι ((f₁ d ps).subst τ₁) w ↔
      Computesι sig ι ((o₁ d ps).subst τ₁) w) ∧
      ∀ w, Computesι sig ι ((f₂ d ps).subst τ₂) w ↔ Computesι sig ι ((o₂ d ps).subst τ₂) w) := by
  have hq : κ.quality = .prop ∨ κ.quality = .type := by cases κ.quality <;> simp
  rcases hf₁.head hκ hq with h₁ | h₁
  · exact .inl h₁
  rcases hf₂.head hκ hq with h₂ | h₂
  · exact .inl h₂
  exact .inr ⟨h₁ τ₁, h₂ τ₂⟩

/-- A nest related to a nest without position has no position. -/
theorem Nest.Rel₃.eq_plain_of_plain {α β γ : Type} {r : α → β → γ → Prop} {n : Nest α}
    {m : Nest β} {o : Nest γ} (h : Nest.Rel₃ r n m o) (hm : m = .plain) : n = .plain := by
  subst hm
  cases h
  rfl

/-- Two types whose positions are related at a use that no map resumes, the first an instance of a
codata type, are instances of this type at levels of the same values, whose destructors meet the
condition of the liftings, and are plain at the use `below`, related by a family of the instances of
its block whose destructors hold related types at their positions, among which those of the block,
which the family relates. -/
theorem NestPos.codata_inv (hd : sig.Distinct) {tie : Bool} {α : Type}
    {E : α → Term 0 [] → Term 0 [] → Prop} {use : NestUse}
    {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hI : decl.AsMany qs ls ps)
    {as : InstanceArgs 0 [] decl.scope} {νs νs' : List (Nest α)} {A₂ : Term 0 []}
    (hP : NestPos sig ι tie E use (.inst νs) (.inst νs') (.inst D qs ls ps as) A₂)
    (huse : use ≠ .map) :
    ∃ (ls₂ : List (Level 0)) (as₂ : InstanceArgs 0 [] decl.scope) (_ : decl.AsMany qs ls₂ ps),
      A₂ = .inst D qs ls₂ ps as₂ ∧ Level.ListEquiv ls ls₂ ∧
      (use = .below → (T.body hI.inst).Plain decl.names) ∧
      (T.body hI.inst).Liftable sig decl.names D ∧
      (¬ (T.body hI.inst).Plain decl.names → sig.HasPrelude) ∧
      ∃ P : Name → Term 0 [] → Term 0 [] → Prop, P D (.inst D qs ls ps as) A₂ ∧
        (¬ (T.body hI.inst).Plain decl.names → ∀ y B₁ B₂, P y B₁ B₂ →
          ∃ bs₁ bs₂ : Args 0 [] decl.varyingParams,
            Term.LevelEquiv B₁ (.inst y qs ls ps ((as.uniform decl.varying).withVarying bs₁)) ∧
            Term.LevelEquiv B₂ (.inst y qs ls₂ ps ((as₂.uniform decl.varying).withVarying bs₂))) ∧
        ∀ T' ∈ decl.codataTypes, ∀ (ls₁' ls₂' : List (Level 0)) (hI' : decl.AsMany qs ls₁' ps)
          (as₁' as₂' : InstanceArgs 0 [] decl.scope),
          P T'.name (.inst T'.name qs ls₁' ps as₁') (.inst T'.name qs ls₂' ps as₂') →
          NestDesPos sig ι tie (Sum.elim E P) use.inner (Nest.marks decl.names .inr)
            (Nest.marks decl.names .inr) (innerNesting νs) (innerNesting νs')
            ((T'.body hI.inst).substLevels hI'.levelSubst) as₁'.toSubst as₂'.toSubst := by
  generalize hA : Term.inst D qs ls ps as = A at hP
  cases hP with
  | codata h₂ hI₂ _ hls hrec hlift hpre P _ _ _ ha hP hu hS =>
    injection hA with _ _ hD hqs hls' hps has
    subst hD hqs hls' hps
    obtain ⟨rfl, hT⟩ := hd.hasCodataType_unique h h₂
    cases eq_of_heq hT
    cases eq_of_heq has
    have hP := hP _ .refl _ _ ha
    rw [InstanceArgs.withVarying_split, InstanceArgs.withVarying_split] at hP
    exact ⟨_, _, hI₂.levelEquiv hls, rfl, hls, hrec, hlift huse, hpre, P, hP, hu, hS⟩
  | data h₂ => exact (hd.inst_data_codata h₂ h hA.symm).elim

/-- Two types of a nested field whose positions are related, the first an instance of a data type,
have related positions at the use `below`. -/
theorem NestPos.below_of_data (hd : sig.Distinct) {tie : Bool} {α : Type}
    {E : α → Term 0 [] → Term 0 [] → Prop}
    {decl : TypeDeclaration} {D : Name} {T : DataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasDataType D decl T) {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    {as : InstanceArgs 0 [] decl.scope} {ν₁ ν₂ : Nest α} {A₂ : Term 0 []}
    (hP : NestPos sig ι tie E .field ν₁ ν₂ (.inst D qs ls ps as) A₂) :
    NestPos sig ι tie E .below ν₁ ν₂ (.inst D qs ls ps as) A₂ := by
  generalize hA : Term.inst D qs ls ps as = A at hP ⊢
  cases hP with
  | plain => exact .plain
  | direct h' => exact .direct h'
  | codata h₂ => exact (hd.inst_data_codata h h₂ hA).elim
  | data h₂ hI hls hdir a₁ a₂ hctx ha hS => exact .data h₂ hI hls hdir a₁ a₂ hctx ha hS

/-- Two types of a nested field whose positions are related, the first an instance of a codata type
whose destructors are plain, have related positions at the use `below`. -/
theorem NestPos.below_of_plain (hd : sig.Distinct) {tie : Bool} {α : Type}
    {E : α → Term 0 [] → Term 0 [] → Prop}
    {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hI : decl.AsMany qs ls ps) (hpl : (T.body hI.inst).Plain decl.names)
    {as : InstanceArgs 0 [] decl.scope} {ν₁ ν₂ : Nest α} {A₂ : Term 0 []}
    (hP : NestPos sig ι tie E .field ν₁ ν₂ (.inst D qs ls ps as) A₂) :
    NestPos sig ι tie E .below ν₁ ν₂ (.inst D qs ls ps as) A₂ := by
  generalize hA : Term.inst D qs ls ps as = A at hP ⊢
  cases hP with
  | plain => exact .plain
  | direct h' => exact .direct h'
  | codata h₂ hI₂ hadm hls _ hlift hpre P a₁ a₂ hctx ha hP hu hS htie hvar hso =>
    injection hA with _ _ hD hqs hls' hps
    subst hD hqs hls' hps
    obtain ⟨rfl, hT⟩ := hd.hasCodataType_unique h h₂
    cases eq_of_heq hT
    exact .codata h₂ hI₂ hadm hls (fun _ => hpl) (fun _ => hlift nofun) hpre P a₁ a₂ hctx ha hP hu
      hS htie hvar hso
  | data h₂ => exact (hd.inst_data_codata h₂ h hA.symm).elim

/-- Two types whose positions are related at the use `below`, the first an instance of a codata
type, are instances of this type at levels of the same values, none of whose destructors is
recursive or nested. -/
theorem NestPos.inst_inv (hd : sig.Distinct) {tie : Bool} {α : Type}
    {E : α → Term 0 [] → Term 0 [] → Prop}
    {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hI : decl.AsMany qs ls ps)
    {as : InstanceArgs 0 [] decl.scope} {νs νs' : List (Nest α)} {A₂ : Term 0 []}
    (hP : NestPos sig ι tie E .below (.inst νs) (.inst νs') (.inst D qs ls ps as) A₂) :
    ∃ (ls₂ : List (Level 0)) (as₂ : InstanceArgs 0 [] decl.scope)
      (_ : decl.AsMany qs ls₂ ps),
      A₂ = .inst D qs ls₂ ps as₂ ∧ Level.ListEquiv ls ls₂ ∧ (T.body hI.inst).Plain decl.names ∧
        NestDesPos sig ι tie E .below (fun _ => none) (fun _ => none) (Nesting.ofArgs νs)
          (Nesting.ofArgs νs')
          ((T.body hI.inst).substLevels hI.levelSubst) as.toSubst as₂.toSubst := by
  obtain ⟨ls₂, as₂, hI₂, rfl, hls, hrec, -, -, P, hP, -, hS⟩ := hP.codata_inv hd h hI nofun
  exact ⟨ls₂, as₂, hI₂, rfl, hls, hrec rfl,
    (hS T h.2.1 _ _ hI as _ (h.2.2 ▸ hP)).of_plain ((hrec rfl).substLevels _)⟩

/-- The result of a destructor at the observations of a term of an instance whose arguments are
equal up to their levels to those at which the destructors are read is, up to its levels, its
result at the levels and the arguments of that instance. -/
theorem Destructors.Pos.result_atLevels {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
    {ls ls₁ : List (Level 0)} {ps : List Grade} (hI : decl.AsMany qs ls ps)
    (hls₁ : Level.ListEquiv ls ls₁) {as as₁ : InstanceArgs 0 [] decl.scope}
    (has₁ : InstanceArgs.LevelEquiv as as₁) {t : Term 0 []} {d : Name} {p q ς : Grade}
    {ps₁ : List Parameter} {Ξ : Scope} {Θ : Telescope decl.levels Ξ ps₁}
    {B : Term decl.levels (Ξ.extend ps₁.length)} {ψ : ResultOwnership Grade ps₁.length}
    (hpos : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ) (ts : Args 0 [] ps₁) :
    Term.LevelEquiv
      ((B.substLevels hI.levelSubst).subst
        (Subst.append (hpos.obsSubst (t.observation D qs ls₁ ps as₁) as.toSubst) ts.toSubst))
      ((B.substLevels (hI.levelEquiv hls₁).levelSubst).subst
        (Subst.append (hpos.obsSubstOf D qs ls₁ ps as₁ t) ts.toSubst)) :=
  Term.LevelEquiv.subst
    (Subst.LevelEquiv.append
      (Destructors.Pos.obsSubst_levelEquiv (fun _ _ => Term.LevelEquiv.refl _) hpos has₁.toSubst)
      (Subst.LevelEquiv.refl _))
    (Term.substLevels_levelEquiv (hls₁.getFin hI.levels (hI.levelEquiv hls₁).levels) B)

/-- The telescope of a destructor at the observations of a term of an instance whose arguments are
equal up to their levels to those at which the destructors are read is, up to its levels, its
telescope at the levels and the arguments of that instance. -/
theorem Destructors.Pos.telescope_atLevels {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
    {ls ls₁ : List (Level 0)} {ps : List Grade} (hI : decl.AsMany qs ls ps)
    (hls₁ : Level.ListEquiv ls ls₁) {as as₁ : InstanceArgs 0 [] decl.scope}
    (has₁ : InstanceArgs.LevelEquiv as as₁) {t : Term 0 []} {d : Name} {p q ς : Grade}
    {ps₁ : List Parameter} {Ξ : Scope} {Θ : Telescope decl.levels Ξ ps₁}
    {B : Term decl.levels (Ξ.extend ps₁.length)} {ψ : ResultOwnership Grade ps₁.length}
    (hpos : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ) :
    Telescope.LevelEquiv
      ((Θ.substLevels hI.levelSubst).subst
        (hpos.obsSubst (t.observation D qs ls₁ ps as₁) as.toSubst))
      ((Θ.substLevels (hI.levelEquiv hls₁).levelSubst).subst
        (hpos.obsSubstOf D qs ls₁ ps as₁ t)) :=
  Telescope.LevelEquiv.subst
    (Destructors.Pos.obsSubst_levelEquiv (fun _ _ => Term.LevelEquiv.refl _) hpos has₁.toSubst)
    (Telescope.substLevels_levelEquiv (hls₁.getFin hI.levels (hI.levelEquiv hls₁).levels) Θ)

/-- The telescope of a destructor at the observations of a term of an instance whose arguments are
equal up to their levels to those at which the destructors are read relates what it relates at the
levels and the arguments of that instance. -/
theorem Destructors.Pos.telRel_atLevels (hd : sig.Distinct) {n : Nat} {decl : TypeDeclaration}
    {D : Name} {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
    {ls ls₁ : List (Level 0)} {ps : List Grade} (hI : decl.AsMany qs ls ps)
    (hls₁ : Level.ListEquiv ls ls₁) {as as₁ : InstanceArgs 0 [] decl.scope}
    (has₁ : InstanceArgs.LevelEquiv as as₁) {t : Term 0 []} {d : Name} {p q ς : Grade}
    {ps₁ : List Parameter} {Ξ : Scope} {Θ : Telescope decl.levels Ξ ps₁}
    {B : Term decl.levels (Ξ.extend ps₁.length)} {ψ : ResultOwnership Grade ps₁.length}
    (hpos : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ) {SΘ : FieldsRel}
    (hΘ : TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain)
      ((Θ.substLevels hI.levelSubst).subst
        (hpos.obsSubst (t.observation D qs ls₁ ps as₁) as.toSubst)) SΘ) :
    TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain)
      ((Θ.substLevels (hI.levelEquiv hls₁).levelSubst).subst
        (hpos.obsSubstOf D qs ls₁ ps as₁ t)) SΘ :=
  TelRel.levelEquiv hd (levelRel_levelInvariant_lt hd n) hΘ
    (hpos.telescope_atLevels hI hls₁ has₁) (fun _ => .plain)

/-- A type equal up to its levels to an instance at the uniform arguments `as` and to an instance
whose last `n` parameters vary is equal up to its levels to the first instance at the arguments that
vary of the second. -/
theorem Term.LevelEquiv.withVarying_of_inst {Γ Δ Δ' : Scope} {n : Nat} {D D' : Name}
    {qs qs' : List Quality} {ls ls' : List (Level 0)} {ps ps' : List Grade}
    {as : InstanceArgs 0 Γ Δ} {bs : Args 0 Γ (List.replicate n ⟨.zero, .zero⟩)}
    {cs : InstanceArgs 0 Γ (Δ'.extend n)} {B : Term 0 Γ}
    (h : Term.LevelEquiv B (.inst D qs ls ps (as.withVarying bs)))
    (h' : Term.LevelEquiv B (.inst D' qs' ls' ps' cs)) :
    Term.LevelEquiv B (.inst D qs ls ps (as.withVarying (cs.varying n))) := by
  have hv := (h.symm.trans h').inst_varying
  rw [InstanceArgs.varying_withVarying] at hv
  exact h.trans (.inst _ _ _ (Level.ListEquiv.refl _)
    (InstanceArgs.LevelEquiv.withVarying (InstanceArgs.LevelEquiv.refl _) hv))

/-- The greatest family of the equalities of the types of a block of codata types, restricted to the
support of its relation, relates terms only at types of a sort of the quality of the types, when
the instances of the block are types. -/
theorem CodataType.gfp_restrict_isTypeOfSort {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} (h : sig.HasCodataType D decl T)
    {qs : List Quality} {ls : List (Level 0)} {ps : List Grade} (hI : decl.AsMany qs ls ps)
    (hκ : hI.sort.quality = .type) {E : IndexRel (Term 0 [])} (hE : decl.IndexData qs ls ps E)
    {S : BlockFamily → CodataType decl.sorts decl.grades decl.levels decl.scope → Term 0 [] →
      ObsRel}
    (hm : Family.Mono E (CodataType.blockStep decl.codataTypes S)) :
    ∀ D' A v w, (Family.gfp E (CodataType.blockStep decl.codataTypes S)).restrict E D' A (v, w) →
      ∃ k, A.IsTypeOfSort sig .type k := by
  intro D' A _ _ ⟨hA, hg⟩
  obtain ⟨T', hT', rfl, -⟩ := Family.gfp_consistent hm D' A hA _ hg
  obtain ⟨ls', as', hls', rfl⟩ := hE.support _ _ hA
  have hk := Term.IsTypeOfSort.inst (sig := sig) h.1
    (TypeDeclaration.codata_name_mem_names hT') (hI.levelEquiv hls'.symm) (as := as') rfl
  rw [show (hI.levelEquiv hls'.symm).sort.quality = .type from hκ] at hk
  exact ⟨_, hk⟩

end

end Sic.Core
