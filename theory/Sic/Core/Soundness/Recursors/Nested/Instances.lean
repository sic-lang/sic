module

public import Sic.Core.Soundness.Corecursors.Nested
public import Sic.Core.Soundness.Recursors.Nested.Premises
public import Sic.Core.Soundness.Recursors.Nested.Resumed
import Sic.Core.Lifting.Functionality
import Sic.Core.Meaning.Equality.Nesting
import Sic.Core.Meaning.Levels
import Sic.Core.Meaning.Uniqueness.Per
import Sic.Core.Nesting.Marks
import Sic.Core.Results.Agreement
import Sic.Core.Resumption.Positions
import Sic.Core.Soundness.Closed
import Sic.Core.Soundness.Recursors.Nested.Marked
import Sic.Core.Soundness.Substitution
import Sic.Core.Syntax.Signature

/-!
# Recursive Results at an Instance of a Codata Type

This module states that the recursive results of two terms of an instance of a codata type are
equal terms of the instance lifted, when those of their observations are.

At an instance of a codata type, the results are corecursors of its lifting, with one empty state
over the parameters that vary of the lifting, at the arguments that vary of the instance followed
by the term.
Their observations step to their branches, the results of the observations of the binder `y` of
the state, which the term instantiates, so that the equality of the destructors of the type relates
them.
The lifting has the destructors of the type whose results have a position, at the same arguments,
and its results are the results of these, lifted, so that the equality of its destructors, which the
meaning of the type lifted gives, relates the observations of the corecursors, destructor by
destructor.
At a recursive destructor, the observations are corecursors of the same lifting, and the coinduction
relates them.
At a nested destructor, they are the results at the mark of the lifting, resumed, which the
hypothesis at this destructor relates when it holds for each term that the coinduction relates.

The lifting records the results of its destructors in a sort of the quality of the motives: when
the motives are propositions, the observations of its corecursors take no step, and the equality of
their results, propositions, holds of any terms.
A proposition declared as a codata type has proofs that need not compute.
Its destructors relate some abstractions, and the results of its destructors are propositions, whose
truth holds of any term.

ADE have no declared types, and no recursive results of this form.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading
open Sic.Math (IsPer)

variable {sig : Signature} {ι : Interpretation} {v : Lifting.Variables}

/-! ## Results of the Destructors of an Instance -/

/-- The terms `s₁` and `s₂`, of types `A₁` and `A₂`, are related by `C` at the arguments that
vary of `A₁` and `A₂` when these are instances of `n` such arguments. -/
def AtVarying (n : Nat)
    (C : Args 0 [] (List.replicate n ⟨.zero, .zero⟩) → Term 0 [] →
      Args 0 [] (List.replicate n ⟨.zero, .zero⟩) → Term 0 [] → Prop)
    (A₁ s₁ A₂ s₂ : Term 0 []) : Prop :=
  ∀ {D₁ D₂ : Name} {Δ₁ Δ₂ : Scope} {qs₁ qs₂ : List Quality} {ls₁ ls₂ : List (Level 0)}
    {ps₁ ps₂ : List Grade}
    (cs₁ : InstanceArgs 0 [] (Δ₁.extend n)) (cs₂ : InstanceArgs 0 [] (Δ₂.extend n)),
    A₁ = .inst D₁ qs₁ ls₁ ps₁ cs₁ → A₂ = .inst D₂ qs₂ ls₂ ps₂ cs₂ →
      C (cs₁.varying n) s₁ (cs₂.varying n) s₂

/-- The recursive results of `o₁` and `o₂`, of types `A₁` and `A₂`, resume to equal terms when the
positions of the lifted type are resumed: for each name `N` that the nestings `ns` do not hold, and
each lifting that agrees with that of the results at the other names, the results at the nesting
`ν N` resume to equal terms when those of the terms that `V` relates do. -/
def NestedResultOracle (sig : Signature) (ι : Interpretation) (v : Lifting.Variables)
    (ρ₁ ρ₂ : Lifting 0 [] []) (φ₁ φ₂ : BlockResults 0 []) (ns : List (Nest Name))
    (V : Term 0 [] → Term 0 [] → Term 0 [] → Term 0 [] → Prop) (ν : Name → Nest Name)
    (A₁ A₂ o₁ o₂ : Term 0 []) : Prop :=
  ∀ ⦃N : Name⦄, (∀ μ ∈ ns, ¬ μ.Holds N) →
    ∀ {ρ₁' ρ₂' τ₁ τ₂ : Lifting 0 [] []} {φ₁' φ₂' : BlockResults 0 []},
      Lifting.AgreesOn (· ≠ N) ρ₁' ρ₁ → Lifting.AgreesOn (· ≠ N) ρ₂' ρ₂ →
      (∀ E, E ≠ N → φ₁ E = φ₁' E) → (∀ E, E ≠ N → φ₂ E = φ₂' E) →
      Lifting.TypesOf N.only ρ₁' ρ₂' τ₁ τ₂ →
      ∀ {a₁ a₂ : ResumeAction Name}, a₁.Closed sig ι → a₂.Closed sig ι →
        ∀ {R : Name → NestLeaf} {X₁ X₂ : Name → Term 0 [] → Term 0 [] → Prop},
          (∀ B₁ s₁ B₂ s₂, V B₁ s₁ B₂ s₂ →
            ResultResumedAt sig ι v ρ₁' ρ₂' τ₁ τ₂ φ₁' φ₂' N.only a₁ a₂ R X₁ X₂ (.direct N)
              B₁ B₂ s₁ s₂) →
          ResultResumedAt sig ι v ρ₁' ρ₂' τ₁ τ₂ φ₁' φ₂' N.only a₁ a₂ R X₁ X₂ (ν N) A₁ A₂ o₁ o₂

/-- The recursive results of the observations of `t₁` and `t₂` at each destructor of the codata type
`T`, at arguments that the equality of its telescope relates: those of a destructor that is not
recursive are equal terms, those of a recursive destructor are related by `V`, and those of a nested
destructor resume to equal terms when the terms that `V` relates do. -/
def ResultOracle (sig : Signature) (ι : Interpretation) (v : Lifting.Variables)
    (ρ₁ ρ₂ : Lifting 0 [] []) (φ₁ φ₂ : BlockResults 0 []) (n : Nat) {decl : TypeDeclaration}
    (D : Name) (T : CodataType decl.sorts decl.grades decl.levels decl.scope) {qs : List Quality}
    {ls₁ ls₂ : List (Level 0)} {ps : List Grade} (hI : decl.AsMany qs ls₁ ps)
    (hI₂ : decl.AsMany qs ls₂ ps) (ns : List (Nest Name))
    (V : Term 0 [] → Term 0 [] → Term 0 [] → Term 0 [] → Prop)
    (as₁ as₂ : InstanceArgs 0 [] decl.scope) (t₁ t₂ : Term 0 []) : Prop :=
  ∀ (d : Name) (p q ς : Grade) (ps₁ : List Parameter) (Ξ : Scope) (Θ : Telescope decl.levels Ξ ps₁)
    (B : Term decl.levels (Ξ.extend ps₁.length)) (ψ : ResultOwnership Grade ps₁.length)
    (hpos : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ),
    ∃ SΘ, TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain)
        ((Θ.substLevels hI.levelSubst).subst (hpos.obsSubstOf D qs ls₁ ps as₁ t₁)) SΘ ∧
      ∀ ts us : Args 0 [] ps₁, SΘ ts.terms us.terms → ∀ A₁ A₂ o₁ o₂ : Term 0 [],
        A₁ = (B.substLevels hI.levelSubst).subst
          (Subst.append (hpos.obsSubstOf D qs ls₁ ps as₁ t₁) ts.toSubst) →
        A₂ = (B.substLevels hI₂.levelSubst).subst
          (Subst.append (hpos.obsSubstOf D qs ls₂ ps as₂ t₂) us.toSubst) →
        o₁ = (t₁.observation D qs ls₁ ps as₁ d ps₁).subst ts.toSubst →
        o₂ = (t₂.observation D qs ls₂ ps as₂ d ps₁).subst us.toSubst →
        (B.blockNest decl.names = .plain → ResultSoundAt sig ι v ρ₁ ρ₂ φ₁ φ₂
          (B.nest (fun _ => none) (Nesting.liftN ps₁.length (hpos.nesting (Nesting.ofArgs ns))))
          A₁ A₂ o₁ o₂) ∧
        (B.blockNest decl.names = .direct D → V A₁ o₁ A₂ o₂) ∧
        (B.blockNest decl.names ≠ .plain → v.quality = .type →
          NestedResultOracle sig ι v ρ₁ ρ₂ φ₁ φ₂ ns V (fun N => B.nest (Nest.marks [D] fun _ => N)
            (Nesting.liftN ps₁.length (hpos.nesting (Nesting.ofArgs ns)))) A₁ A₂ o₁ o₂)

/-! ## Corecursors of a Lifting Resumed -/

theorem SamePositions.res_corec {e : Bool} (hd : sig.Distinct) (hpre : sig.HasPrelude)
    (hU : (sig.interpret ι).SecondPasses) {E E' : IndexRel (Term 0 [])}
    (hE : ∀ D A A' B B', E D A A' → Term.LevelEquiv A B → Term.LevelEquiv A' B' → E D B B')
    (hprop : ∀ D A A' n, E' D A A' → ¬A.IsTypeOfSort sig .prop n) {names : List Name} {r : Grade}
    {qs : List Quality} {ls : List (Level 0)} {ps : List Grade} {κ : Universe 0} {χ : Grade}
    {Ss : States 0 []} {gs : DestructorBranches 0 []} {ν : Nest Name}
    (hν : ν.bind (fun D => .direct (Position.corec D)) = ν.map .corec) {A A' t w : Term 0 []}
    (h : SamePositions sig ι e E ν A A')
    (hA : Term.Placed sig ι .direct (fun D A => ∃ A', E' D A A') ν A)
    (hw : Term.Resumed (sig.interpret ι) names r qs ls ps κ χ Ss gs (ν.map .corec) A' t w) :
    Res sig ι True e .direct (.corec sig ι E names r qs ls ps κ Ss gs) ν A t w := by
  refine (h.induction (PosInduction.resumed hd hpre hU)).2 (E₁ := fun D A => ∃ A', E' D A A')
    (g := fun D => .direct (.corec D)) (S := fun _ => Term.LevelEquiv) (A' := A')
    ⟨nofun, fun _ _ _ _ _ h₁ h₂ h => (h₁.symm.trans h).trans h₂, ResumeAction.corec_closed hE,
      ?_, ?_⟩ hA ?_ (hν ▸ hw)
  · rintro D A₁ A₂ A₃ χ x y - hA hr hw
    cases hw with
    | block =>
      refine ⟨A₃, x, χ, hE _ _ _ _ _ hA (.refl _) ?_, fun _ => .rfl, fun _ => .rfl⟩
      have h := hr.2 nofun fun x => Var.eta x
      rwa [Term.subst_id_of (fun _ => rfl), Term.subst_id_of (fun _ => rfl)] at h
  · rintro D A₁ ⟨_, hA⟩ ⟨n, hn⟩
    exact (hprop _ _ _ _ hA hn).elim
  · refine Term.ReadsAs.refl (fun _ _ => .refl _) ν ?_
    have h := hw.instancesAt
    rwa [Nest.source_corec] at h

/-- The positions of a type that a corecursor resumes, related to themselves, are placed, and those
of its nesting are the names at which it does. -/
theorem SamePositions.placed_corec {e : Bool} (hd : sig.Distinct) {E : IndexRel (Term 0 [])}
    (hE : ∀ D A A' B B', E D A A' → Term.LevelEquiv A B → Term.LevelEquiv A' B' → E D B B')
    {names : List Name} {r : Grade} {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    {κ : Universe 0} {χ : Grade} {Ss : States 0 []} {gs : DestructorBranches 0 []}
    {ν : Nest Name} (hν : ν.bind (fun D => .direct (Position.corec D)) = ν.map .corec)
    {A t w : Term 0 []} (h : SamePositions sig ι e E ν A A)
    (hw : Term.Resumed (sig.interpret ι) names r qs ls ps κ χ Ss gs (ν.map .corec) A t w) :
    ν.bind (fun D => .direct D) = ν ∧
      Term.Placed sig ι .direct (fun D A => ∃ A', E D A A') ν A := by
  have hs : ν.bind (fun D => .direct D) = ν := by
    have h := Nest.source_bind (fun D => .direct (Position.corec D)) ν
    rw [hν, Nest.source_corec] at h
    exact h.symm
  refine ⟨hs, h.induction (PosInduction.placed hd) (fun D => .direct (.corec D))
    (fun b _ _ _ h hA => hE b _ _ _ _ h hA (.refl _)) ?_ (hν ▸ hw.mapped)⟩
  have hin := hw.instancesAt
  rw [Nest.source_corec] at hin
  exact hs.symm ▸ hin

/-- An observation of a closed corecursor without state steps to the resumption of its branch. -/
theorem Red.corec_resumed (hd : sig.Distinct) {decl : TypeDeclaration}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h₀ : sig.HasCodataType T.name decl T) {qs : List Quality} {ls : List (Level 0)}
    {ps : List Grade} (hI : decl.AsMany qs ls ps) {a : InstanceArgs 0 [] decl.scope} {r : Grade}
    (hres : decl.Resumes (sig.interpret ι) hI r)
    {Ss : States 0 []} {gs : DestructorBranches 0 []} {h' i : Nat} {d : Name}
    (hh : decl.codataTypes[h']? = some T)
    (hi : decl.codataCases[i]? = some (h', T, d)) {p q ς : Grade} {ps₁ : List Parameter} {Ξ : Scope}
    {Θ : Telescope decl.levels Ξ ps₁} {B : Term decl.levels (Ξ.extend ps₁.length)}
    {ψ : ResultOwnership Grade ps₁.length} (hpos : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ)
    (hκ : hpos.sort.quality = .type) {ps₀ : List Parameter} (hps : ps₀.length = ps₁.length)
    {g : Term 0 (((Scope.extend [] decl.varyingParams.length).extend 0).extend ps₀.length)}
    (hg : gs.get i = some ⟨decl.varyingParams.length, 0, ps₀.length, g⟩)
    (ts₀ : Args 0 [] ps₀) (ts : Args 0 [] ps₁) (hts : ts₀.terms = ts.terms) :
    ∃ w, Term.Resumed (sig.interpret ι) decl.names r qs ls ps hI.sort
        (ψ.constant.getD .unrestrictedUnrestricted) Ss gs ((B.blockNest decl.names).map .corec)
        ((B.substLevels hI.levelSubst).subst (Subst.append
          (hpos.obsSubstOf T.name qs ls ps a (.corec r T.name qs ls ps a .nil Ss gs)) ts.toSubst))
        ((g.subst (Subst.liftN ps₀.length (a.varying decl.varying).toSubst)).subst ts₀.toSubst) w ∧
      ∀ {Δ' : Scope} {D' : Name} {qs' : List Quality} {ls' : List (Level 0)} {ps'' : List Grade}
        {as' : InstanceArgs 0 [] Δ'},
      Red (sig.interpret ι)
        (.obs D' qs' ls' ps'' as' (.corec r T.name qs ls ps a .nil Ss gs) d ts.terms) w := by
  let σ : Subst 0 [] [] := fun x => nomatch x
  have hid : ∀ {a} (x : Var [] a), σ x = Var.eta x := fun x => nomatch x
  have hSs : Ss.subst σ = Ss := States.subst_id_of hid Ss
  have hgs : gs.subst σ = gs := DestructorBranches.subst_id_of hid gs
  let g' : Term 0 (((Scope.extend [] decl.varyingParams.length).extend
    ([] : List Parameter).length).extend ps₁.length) := hps ▸ g
  have hg' : gs.get i = some ⟨decl.varyingParams.length, ([] : List Parameter).length,
      ps₁.length, g'⟩ := by
    have : ∀ (m : Nat) (h : ps₀.length = m), (some ⟨decl.varyingParams.length, 0, ps₀.length, g⟩ :
        Option (Σ n m a, Term 0 (((Scope.extend [] n).extend m).extend a))) =
          some ⟨decl.varyingParams.length, 0, m, h ▸ g⟩ := by
      rintro _ rfl
      rfl
    exact hg.trans (this _ hps)
  have hgg : g'.subst (Subst.append (Subst.append (Subst.append σ (a.varying decl.varying).toSubst)
      (Args.nil : Args 0 [] []).toSubst) ts.toSubst) =
      (g.subst (Subst.liftN ps₀.length (a.varying decl.varying).toSubst)).subst ts₀.toSubst := by
    let θ : Subst 0 [] ((Scope.extend [] decl.varyingParams.length).extend 0) := Subst.append
      (Subst.append σ (a.varying decl.varying).toSubst)
      (Args.nil : Args 0 [] []).toSubst
    have hθ : ∀ {e} (x : Var (Scope.extend [] decl.varyingParams.length) e),
        θ x = (a.varying decl.varying).toSubst x := fun x =>
      (show θ x = Subst.append σ (a.varying decl.varying).toSubst x from rfl).trans
        (Subst.append_empty _ _ x)
    have hc : ∀ (m : Nat) (h : ps₀.length = m), (h ▸ g : Term 0 (((Scope.extend []
        decl.varyingParams.length).extend 0).extend m)).subst (Subst.liftN m θ) =
          h ▸ g.subst (Subst.liftN ps₀.length θ) := by
      rintro _ rfl
      rfl
    refine (Term.subst_append θ ts.toSubst g').symm.trans ?_
    refine (congrArg (Term.subst ts.toSubst) (hc _ hps)).trans ?_
    refine (Term.subst_toSubst_cast hps _ ts ts₀ hts.symm).trans ?_
    exact congrArg (Term.subst ts₀.toSubst) (Term.subst_congr (Subst.liftN_congr _ hθ) g)
  obtain ⟨w, hw⟩ := hres hh hpos (Subst.append
    (hpos.obsSubstOf T.name qs ls ps a (.corec r T.name qs ls ps a .nil Ss gs)) ts.toSubst) Ss gs
    ((g.subst (Subst.liftN ps₀.length (a.varying decl.varying).toSubst)).subst ts₀.toSubst)
  refine ⟨w, hw, ?_⟩
  intro Δ' D' qs' ls' ps'' as'
  have := Red.beta_corec (ι := ι) hd h₀ hI (a := a) (r := r) (Ss := Ss) (gs := gs) hi hpos hκ hg' σ
    .nil ts (w := w)
    (D' := D') (qs' := qs') (ls' := ls') (ps'' := ps'') (as' := as') (by
      rw [hSs, hgs, hgg]
      exact hw)
  rw [hSs, hgs] at this
  exact this

/-! ## Recursive Results of Two Terms of an Instance -/

theorem ResultSoundAt.inst (he : LiftingPremises sig ι)
    {ρ₁ ρ₂ : Lifting 0 [] []} {φ₁ φ₂ : BlockResults 0 []} {n : Nat}
    {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) {qs : List Quality} {ls ls₂ : List (Level 0)}
    {ps : List Grade} (hI : decl.AsMany qs ls ps) (hI₂ : decl.AsMany qs ls₂ ps)
    (hls : Level.ListEquiv ls ls₂)
    (hpre : ¬ (T.body hI.inst).Plain decl.names → sig.HasPrelude)
    {as₁ as₂ : InstanceArgs 0 [] decl.uniformScope}
    (hadm : decl.constraint hI.inst) {ns : List (Nest Name)}
    (hlift : (T.body hI.inst).Liftable sig decl.names D)
    (hvq : ¬ (T.body hI.inst).Direct decl.names D → v.quality = .type)
    (hh : as₁.SameHeads Level.ListEquiv (ns.drop decl.varying) as₂)
    (hρ : ρ₁.SameBlockResults ρ₂)
    (C : Args 0 [] decl.varyingParams → Term 0 [] → Args 0 [] decl.varyingParams → Term 0 [] →
      Prop)
    (horacle : ∀ bs₁ t₁ bs₂ t₂, C bs₁ t₁ bs₂ t₂ →
      ResultOracle sig ι v ρ₁ ρ₂ φ₁ φ₂ n D T hI hI₂ ns (AtVarying decl.varying C)
        (as₁.withVarying bs₁) (as₂.withVarying bs₂) t₁ t₂)
    {bs₁ bs₂ : Args 0 [] decl.varyingParams} {t₁ t₂ : Term 0 []} (hC₀ : C bs₁ t₁ bs₂ t₂) :
    ResultSoundAt sig ι v ρ₁ ρ₂ φ₁ φ₂ (.inst ns) (.inst D qs ls ps (as₁.withVarying bs₁))
      (.inst D qs ls₂ ps (as₂.withVarying bs₂)) t₁ t₂ := by
  obtain ⟨hd, hord, hU, hres⟩ := he
  intro e₁ e₂ A' mA h₁ h₂ hL hA'
  have hρ₁ : ∀ {a} (x : Var [] a), ρ₁.motive x = none := fun x => nomatch x
  have hρ₂ : ∀ {a} (x : Var [] a), ρ₂.motive x = none := fun x => nomatch x
  have hid₁ : ∀ {a} (x : Var [] a), ρ₁.ren x = x := fun x => nomatch x
  obtain ⟨_, S, ms₁, Δ', as', nms, body, gs₁, rfl, has₁, hvn₁, hLm, hgs₁, hgt₁, hgp₁, hnN, hgm₁⟩ :=
    h₁.inst_inv hd h
  obtain ⟨_, S₂, ms₂, Δ₂', as₂', nms₂, body₂, gs₂, rfl, has₂, -, hLm₂, hgs₂, hgt₂, hgp₂, -, hgm₂⟩ :=
    h₂.inst_inv hd h
  obtain rfl := InstanceArgs.Lifts.positions_eq hρ₁ hρ₂ has₁ has₂
  have he := Entry.typeDeclaration.inj (hd.entry_unique hLm hLm₂ (n := Lifting.name D S)
    List.mem_cons_self List.mem_cons_self)
  obtain rfl := TypeDeclaration.lifting_destructors he
  obtain rfl := TypeDeclaration.lifting_body he
  have hDn : D ∈ decl.names := h.2.2 ▸ TypeDeclaration.codata_name_mem_names h.2.1
  obtain ⟨rfl, rfl⟩ := hL.inst_lifted hd h hρ₁ hI has₁
  rw [InstanceArgs.uniform_withVarying] at has₁ has₂
  simp only [InstanceArgs.varying_withVarying] at hA' ⊢
  have hLB₁ : ∀ b, (as₁.withVarying b).liftingBound decl =
      (as₁.withVarying bs₁).liftingBound decl := fun b => by
    rw [InstanceArgs.liftingBound_eq, InstanceArgs.liftingBound_eq,
      InstanceArgs.uniform_withVarying, InstanceArgs.uniform_withVarying]
  have hLB₂ : ∀ b, (as₂.withVarying b).liftingBound decl =
      (as₂.withVarying bs₂).liftingBound decl := fun b => by
    rw [InstanceArgs.liftingBound_eq, InstanceArgs.liftingBound_eq,
      InstanceArgs.uniform_withVarying, InstanceArgs.uniform_withVarying]
  have hqpL := hI.toAsMany.lifting v has₁.length_eq
  have hqpL₂ := hI.toAsMany.lifting v has₂.length_eq
  have hIL := hI.lifted D nms body v has₁.length_eq
  have hIL₂ := hI₂.lifted D nms body v has₂.length_eq
  obtain ⟨hΔ₂, -⟩ := has₂.instantiates hρ₂ S
    (fun i => (decl.liftingMotive S hqpL₂.inst i).substLevels
      ((ls₂ ++ ms₂.map (·.level)).getFin (hI₂.length_lifted has₂.length_eq)))
    (fun _ _ => Iff.rfl)
    (fun j h₁ h₂ => TypeDeclaration.liftingMotive_inst has₂.nodup hI₂ has₂.length_eq j h₁ h₂)
  subst hΔ₂
  let declL := decl.lifting D S nms body
  let TL : CodataType declL.sorts declL.grades declL.levels declL.scope := decl.liftingType D S body
  have hTL : sig.HasCodataType (Lifting.name D S) declL TL := Signature.hasCodataType_lifting hLm
  have hTLmem : TL ∈ declL.codataTypes := hTL.2.1
  have hLf := hord.lifts h.1 hDn hLm
  let I' : Instance (decl.sorts + 1) (decl.liftingGrades S) := hqpL.inst
  let I₂' : Instance (decl.sorts + 1) (decl.liftingGrades S) := hqpL₂.inst
  have hplainLD := hord.plain h.1 hDn hLm T h.2.1 h.2.2 hI.inst hadm
  have hhold := hlift.holdsOnly
  have hnl : ∀ {d' : Name} {p q ς : Grade} {ps₁ : List Parameter} {Ξ : Scope}
      {Θ : Telescope decl.levels Ξ ps₁} {B : Term decl.levels (Ξ.extend ps₁.length)}
      {ψ : ResultOwnership Grade ps₁.length} (hpos : (T.body hI.inst).Pos d' p q ς Ξ Θ B ψ)
      {p' q' ς' : Grade} {ps₁' : List Parameter} {Ξ' : Scope}
      {Θ' : Telescope (decl.levels + S.length) Ξ' ps₁'}
      {B' : Term (decl.levels + S.length) (Ξ'.extend ps₁'.length)}
      {ψ' : ResultOwnership Grade ps₁'.length},
      (body I').Pos d' p' q' ς' Ξ' Θ' B' ψ' → B'.blockNest declL.names =
        (B.nest (Nest.marks [D] fun _ => Lifting.name D S) (Nesting.liftN ps₁.length (hpos.nesting
          (Nesting.ofArgs ns)))).lifted (Name.only (Lifting.name D S)) := by
    intro d' p q ς ps₁ Ξ Θ B ψ hpos p' q' ς' ps₁' Ξ' Θ' B' ψ' hpos'
    rw [Nesting.ofArgs_eq_liftN_drop decl.varying ns hvn₁]
    exact TypeDeclaration.Lifts.nest_lifted_marked hd h hLf hI hρ₁ has₁ hpos (hhold.pos hpos)
      (hplainLD.pos hpos) hnN hpos'
  have hnl' : ∀ {d' : Name} {p q ς : Grade} {ps₁ : List Parameter} {Ξ : Scope}
      {Θ : Telescope decl.levels Ξ ps₁} {B : Term decl.levels (Ξ.extend ps₁.length)}
      {ψ : ResultOwnership Grade ps₁.length} (hpos : (T.body hI.inst).Pos d' p q ς Ξ Θ B ψ)
      {p' q' ς' : Grade} {ps₁' : List Parameter} {Ξ' : Scope}
      {Θ' : Telescope (decl.levels + S.length) Ξ' ps₁'}
      {B' : Term (decl.levels + S.length) (Ξ'.extend ps₁'.length)}
      {ψ' : ResultOwnership Grade ps₁'.length},
      (body I₂').Pos d' p' q' ς' Ξ' Θ' B' ψ' → B'.blockNest declL.names =
        (B.nest (Nest.marks [D] fun _ => Lifting.name D S) (Nesting.liftN ps₁.length (hpos.nesting
          (Nesting.ofArgs ns)))).lifted (Name.only (Lifting.name D S)) := by
    intro d' p q ς ps₁ Ξ Θ B ψ hpos p' q' ς' ps₁' Ξ' Θ' B' ψ' hpos'
    rw [Nesting.ofArgs_eq_liftN_drop decl.varying ns hvn₁]
    exact TypeDeclaration.Lifts.nest_lifted_marked hd h hLf hI₂ hρ₂ has₂ hpos (hhold.pos hpos)
      (hplainLD.pos hpos) hnN hpos'
  have hcls_plain : ∀ {d' : Name} {p q ς : Grade} {ps₁ : List Parameter} {Ξ : Scope}
      {Θ : Telescope decl.levels Ξ ps₁} {B : Term decl.levels (Ξ.extend ps₁.length)}
      {ψ : ResultOwnership Grade ps₁.length} (_ : (T.body hI.inst).Pos d' p q ς Ξ Θ B ψ)
      {p' q' ς' : Grade} {ps₁' : List Parameter} {Ξ' : Scope}
      {Θ' : Telescope (decl.levels + S.length) Ξ' ps₁'}
      {B' : Term (decl.levels + S.length) (Ξ'.extend ps₁'.length)}
      {ψ' : ResultOwnership Grade ps₁'.length},
      (body I').Pos d' p' q' ς' Ξ' Θ' B' ψ' → B'.blockNest declL.names = .plain →
        B.blockNest decl.names = .plain := by
    intro d' p q ς ps₁ Ξ Θ B ψ hpos p' q' ς' ps₁' Ξ' Θ' B' ψ' hpos' hp
    have hBh := hhold.pos hpos
    have hpos₀ : (T.body I'.lifted).Pos d' p q ς Ξ Θ B ψ := by
      rw [hI.toAsMany.lifted_inst hqpL]; exact hpos
    match hn : B.blockNest decl.names with
    | .plain => rfl
    | .direct E =>
      cases (show E = D from (hn ▸ hBh :))
      rw [TypeDeclaration.Lifts.blockNest_direct hd h hLf _ hpos₀ hn hpos'] at hp
      cases hp
    | .inst μs =>
      rw [hnl hpos hpos'] at hp
      have hN := Term.holds_of_marked (D := D) (a := Lifting.name D S)
        (Nesting.liftN ps₁.length (hpos.nesting (Nesting.ofArgs ns))) B
        fun h' => nomatch hn.symm.trans
          ((Term.nest_marks_singleton hDn id Nesting.plain B hBh).trans h')
      exact nomatch (hN.of_lifted hp).symm.trans (ite_eq_left rfl)
  have hcls_direct : ∀ {d' : Name} {p q ς : Grade} {ps₁ : List Parameter} {Ξ : Scope}
      {Θ : Telescope decl.levels Ξ ps₁} {B : Term decl.levels (Ξ.extend ps₁.length)}
      {ψ : ResultOwnership Grade ps₁.length} (_ : (T.body hI.inst).Pos d' p q ς Ξ Θ B ψ)
      {p' q' ς' : Grade} {ps₁' : List Parameter} {Ξ' : Scope}
      {Θ' : Telescope (decl.levels + S.length) Ξ' ps₁'}
      {B' : Term (decl.levels + S.length) (Ξ'.extend ps₁'.length)}
      {ψ' : ResultOwnership Grade ps₁'.length} {y : Name},
      (body I').Pos d' p' q' ς' Ξ' Θ' B' ψ' → B'.blockNest declL.names = .direct y →
        B.blockNest decl.names = .direct D := by
    intro d' p q ς ps₁ Ξ Θ B ψ hpos p' q' ς' ps₁' Ξ' Θ' B' ψ' y hpos' hp
    have hBh := hhold.pos hpos
    have hpos₀ : (T.body I'.lifted).Pos d' p q ς Ξ Θ B ψ := by
      rw [hI.toAsMany.lifted_inst hqpL]; exact hpos
    match hn : B.blockNest decl.names with
    | .plain =>
      rw [TypeDeclaration.Lifts.blockNest_plain hd h hLf _ hpos₀ hn (hplainLD.pos hpos) hpos']
        at hp
      cases hp
    | .direct E => exact congrArg _ (hn ▸ hBh :)
    | .inst μs =>
      rw [hnl hpos hpos'] at hp
      obtain ⟨z, hz⟩ := Nest.lifted_eq_direct hp
      exact (Term.nest_marks_ne_direct hDn _ _ B hn hz).elim
  have hsq : ∀ (ms : List (Lifting.Result 0)) (hm : ms.length = S.length),
      (hI.lifted D nms body v hm).sort.quality = v.quality :=
    fun ms hm => hI.lifted_sort_quality D nms body v hm
  let L' := (ls ++ ms₁.map (·.level)).getFin (hI.length_lifted has₁.length_eq)
  let instL : Args 0 [] decl.varyingParams → Term 0 [] → Term 0 [] := fun b t =>
    .inst (Lifting.name D S) (qs ++ [v.quality]) (ls ++ ms₁.map (·.level)) (v.grades ps ms₁)
      (as'.withVarying (b.snocVarying t))
  let instL₂ : Args 0 [] decl.varyingParams → Term 0 [] → Term 0 [] := fun b t =>
    .inst (Lifting.name D S) (qs ++ [v.quality]) (ls₂ ++ ms₂.map (·.level)) (v.grades ps ms₂)
      (as₂'.withVarying (b.snocVarying t))
  let cor₁ : Args 0 [] decl.varyingParams → Term 0 [] → Term 0 [] := fun b t =>
    .corec v.recursion (Lifting.name D S) (qs ++ [v.quality]) (ls ++ ms₁.map (·.level))
      (v.grades ps ms₁) (as'.withVarying (b.snocVarying t)) .nil
      (.cons (decl.varyingParams.length + 1) .nil [] .nil) gs₁
  let cor₂ : Args 0 [] decl.varyingParams → Term 0 [] → Term 0 [] := fun b t =>
    .corec v.recursion (Lifting.name D S) (qs ++ [v.quality]) (ls₂ ++ ms₂.map (·.level))
      (v.grades ps ms₂) (as₂'.withVarying (b.snocVarying t)) .nil
      (.cons (decl.varyingParams.length + 1) .nil [] .nil) gs₂
  let obs₁ : Args 0 [] decl.varyingParams → Term 0 [] → Observations := fun b t =>
    (cor₁ b t).observation (Lifting.name D S) (qs ++ [v.quality]) (ls ++ ms₁.map (·.level))
      (v.grades ps ms₁) (as'.withVarying (b.snocVarying t))
  let obs₂ : Args 0 [] decl.varyingParams → Term 0 [] → Observations := fun b t =>
    (cor₂ b t).observation (Lifting.name D S) (qs ++ [v.quality]) (ls₂ ++ ms₂.map (·.level))
      (v.grades ps ms₂) (as₂'.withVarying (b.snocVarying t))
  have hC : ∀ b₁ t₁' b₂ t₂', C b₁ t₁' b₂ t₂' →
      ∀ {nL : Nat} {s' : Quality} {lf : Name → NestLeaf} {S' : ObsRel} {o₂' : Observations},
      (∀ b₁' t₁'' b₂' t₂'' t u, C b₁' t₁'' b₂' t₂'' →
        (s' = .type → ∃ v w, Computesι sig ι t v ∧ Computesι sig ι u w ∧
          Term.LevelEquiv (cor₁ b₁' t₁'') v ∧ Term.LevelEquiv (cor₂ b₂' t₂'') w) →
        ∀ A, Term.LevelEquiv (instL b₁' t₁'') A → lf (Lifting.name D S) A t u) →
      v.quality = s' →
      DesRel sig ι nL (fun m _ => levelRel sig ι m) s'
        (fun i => ((body I').nestAt declL.names i).map lf) ((body I').substLevels L')
        (as'.withVarying (b₁.snocVarying t₁')).toSubst S' →
      ObsEquiv sig ι s' ((body I').substLevels L') o₂' (obs₂ b₂ t₂') →
      S' (obs₁ b₁ t₁') o₂' := by
    intro b₁ t₁' b₂ t₂' hc nL s' lf S' o₂' hleaf hsrt hDes hO
    rw [← hLB₁ b₁] at hgt₁
    rw [← hLB₂ b₂] at hgt₂
    refine DesRel.of_positions hd L' (body I') hDes ?_ ?_ ?_
    · intro d' p' q' ς' ps₁' Ξ' Θ' B' ψ' hpos' hpl SΘ' hΘ' ts' us' hts' vB F' hvB hF' hle
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hpos'.mem
      obtain ⟨p, q, ς, ps₁, Ξ, Θ, B, ψ, hpos, g₁, hg₁⟩ := hgs₁ i d' hi
      obtain ⟨_, _, _, ps₂, _, _, _, _, hpos₂, g₂, hg₂⟩ := hgs₂ i d' hi
      obtain ⟨-, rfl⟩ := hpos.params_unique (hd.destructors_nodup h) hpos₂
      have hBL := hplainLD.pos hpos
      have hpos₀ : (T.body I'.lifted).Pos d' p q ς Ξ Θ B ψ := by
        rw [hI.toAsMany.lifted_inst hqpL]; exact hpos
      have hBp : B.blockNest decl.names = .plain := by
        rw [hpos'.nestAt_index] at hpl
        exact hcls_plain hpos hpos' (Nest.map_eq_plain.1 hpl)
      obtain ⟨mr, hps, hΘeq, hBL'⟩ := TypeDeclaration.Lifts.observation (v := v) hd h hLf
        (ρ := ρ₁) hρ₁ hI has₁ b₁ t₁' hpos hBp hpos' (obs₁ b₁ t₁')
      subst hps
      have ht₁ : t₁'.rename ρ₁.ren = t₁' := Term.rename_id_of hid₁ t₁'
      have hb₁ : b₁.rename ρ₁.ren = b₁ := Args.rename_id_of hid₁ _
      rw (transparency := .default) [ht₁, hb₁] at hΘeq hBL'
      obtain ⟨SΘ, hΘ, hsound⟩ := horacle b₁ t₁' b₂ t₂' hc d' p q ς ps₁ Ξ Θ B ψ hpos
      have lifting_args : TelRel sig ι nL (fun m _ => levelRel sig ι m) .type (fun _ => .plain)
          (((Θ.substLevels hI.levelSubst).subst
            (hpos.obsSubstOf D qs ls ps (as₁.withVarying b₁) t₁')).scale
            (v.recursion * mr.factor)) SΘ' := by
        have e := hΘeq
        rw [Telescope.rename_id_of hid₁] at e
        exact e ▸ hΘ'
      have hSS := TelRel.unique hd (levelRel_isPer_lt hd _)
        (TelRel.levelLe (Nat.le_max_left nL n) lifting_args) _ _
        (TelRel.levelLe (Nat.le_max_right nL n) (hΘ.scale (v.recursion * mr.factor)))
      obtain ⟨ts, hts⟩ := Args.exists_terms_map (Parameter.scale (v.recursion * mr.factor)) ps₁ ts'
      obtain ⟨us, hus⟩ := Args.exists_terms_map (Parameter.scale (v.recursion * mr.factor)) ps₁ us'
      have hSΘ : SΘ ts.terms us.terms := (hSS _ _).1 (hts ▸ hus ▸ hts')
      have hN₁ := (hgt₁ i d' p q ς ps₁ Ξ Θ B ψ g₁ hi hpos hBp hg₁).lifting_closed hvn₁ t₁' ts
      have hN₂ := (hgt₂ i d' p q ς ps₁ Ξ Θ B ψ g₂ hi hpos hBp hg₂).lifting_closed hvn₁ t₂' us
      rw [InstanceArgs.varying_withVarying] at hN₁ hN₂
      have hL' := hBL'.subst (Lifting.Substitutes.closedArgs ρ₁ ts)
      rw [Term.rename_id_of (Ren.liftN_id_of _ hid₁), Term.subst_append,
        Term.subst_toSubst_cast _ _ ts ts' hts, Term.subst_append,
        ← Nesting.ofArgs_eq_liftN_drop decl.varying ns hvn₁] at hL'
      have hE := (hsound ts us hSΘ _ _ _ _ rfl rfl rfl rfl).1 hBp _ _ _ mr hN₁ hN₂ hL'
        (hF'.isType hd hvB)
      let w₁ := (g₁.subst (Subst.liftN ps₁.length (b₁.snocVarying t₁').toSubst)).subst ts.toSubst
      let w₂ := (g₂.subst (Subst.liftN ps₁.length (b₂.snocVarying t₂').toSubst)).subst us.toSubst
      have hFg : F' w₁ w₂ := hF'.of_validEqTerm hvB hE
      cases hq : hpos'.sort.quality with
      | prop => exact (hF'.congr_computes (.inl hq)).1 hFg
      | type => ?_
      have hiL : declL.codataCases[i]? = some (0, TL, d') := by
        show (List.map (fun c => (0, TL, c)) nms ++ [])[i]? = _
        rw [List.append_nil, List.getElem?_map, hi]
        rfl
      obtain ⟨_, _, _, _, _, _, _, _, ⟨hpos₂'⟩⟩ := Destructors.exists_pos (TL.body I₂') hpos'.mem
      obtain ⟨mr₂, hps₂, -, -⟩ := TypeDeclaration.Lifts.observation (v := v) hd h hLf (ρ := ρ₂)
        hρ₂ hI₂ has₂ b₂ t₂' hpos hBp hpos₂' (obs₂ b₂ t₂')
      subst hps₂
      obtain ⟨us₂, hus₂⟩ := Args.exists_terms_of_length ps₁
        (ps₁.map (Parameter.scale (v.recursion * mr₂.factor))) (List.length_map ..).symm us
      have hpos₀₂ : (T.body I₂'.lifted).Pos d' p q ς Ξ Θ B ψ := by
        rw [hI.toAsMany.lifted_inst hqpL₂]; exact hpos
      have hq₁ : hpos'.sort.quality = v.quality := (hLf.pos_quality I' hpos').trans
        (congrArg Lifting.Variables.quality (hI.toAsMany.liftingVariables_inst v has₁.length_eq))
      have hq₂ : hpos₂'.sort.quality = .type :=
        ((hLf.pos_quality I₂' hpos₂').trans
          (congrArg Lifting.Variables.quality
            (hI.toAsMany.liftingVariables_inst v has₂.length_eq))).trans
        (hq₁.symm.trans hq)
      have corec₁_steps : ∀ w, Computesι sig ι ((obs₁ b₁ t₁' d' _).subst ts'.toSubst) w ↔
          Computesι sig ι w₁ w := fun w => by
        rw [Term.observation_subst_args, ← hts]
        exact Computesι.red_iff hd (Red.beta_state hTL hIL hiL hpos'
          ((hpos'.resultNest declL.names (hd.destructors_nodup hTL)).trans
            (TypeDeclaration.Lifts.blockNest_plain hd h hLf _ hpos₀ hBp hBL hpos'))
          (hpos'.resultSort (hd.destructors_nodup hTL)) hq hg₁
          (b₁.snocVarying t₁') (InstanceArgs.varyingTerms_withVarying _ _) ts
          (by rw [hts]; exact ⟨_, Term.instantiateTerms_terms _ ts'⟩))
      have corec₂_steps : s' = .prop ∨ ∀ w, Computesι sig ι ((o₂' d' _).subst us'.toSubst) w ↔
          Computesι sig ι w₂ w := hO.imp_right fun hO' w =>
        (hO' (hpos'.substLevels L') (by rw [Destructors.Pos.sort_substLevels]; exact hq)
          us'.toSubst w).trans (by
          rw [Term.observation_subst_args, ← hus]
          exact Computesι.red_iff hd (Red.beta_state hTL hIL₂ hiL hpos₂'
            ((hpos₂'.resultNest declL.names (hd.destructors_nodup hTL)).trans
              (TypeDeclaration.Lifts.blockNest_plain hd h hLf _ hpos₀₂ hBp hBL hpos₂'))
            (hpos₂'.resultSort (hd.destructors_nodup hTL)) hq₂ hg₂
            (b₂.snocVarying t₂') (InstanceArgs.varyingTerms_withVarying _ _) us
            (by rw [← hus₂]; exact ⟨_, Term.instantiateTerms_terms _ us₂⟩)))
      exact (hF'.congr_computes (corec₂_steps.elim (fun h => .inl (hle h)) fun h₂ =>
        .inr ⟨corec₁_steps, h₂⟩)).2 hFg
    · intro d' p' q' ς' ps₁' Ξ' Θ' B' ψ' hpos' Y hY SΘ' hΘ' ts' us' hts'
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hpos'.mem
      obtain ⟨p, q, ς, ps₁, Ξ, Θ, B, ψ, hpos, g₁, hg₁⟩ := hgs₁ i d' hi
      obtain ⟨_, _, _, ps₂, _, _, _, _, hpos₂, g₂, hg₂⟩ := hgs₂ i d' hi
      obtain ⟨-, rfl⟩ := hpos.params_unique (hd.destructors_nodup h) hpos₂
      have hBL := hplainLD.pos hpos
      have hpos₀ : (T.body I'.lifted).Pos d' p q ς Ξ Θ B ψ := by
        rw [hI.toAsMany.lifted_inst hqpL]; exact hpos
      rw [hpos'.nestAt_index] at hY
      have hB : B.blockNest decl.names = .direct D := by
        obtain ⟨y, hy, -⟩ := Nest.map_eq_direct.1 hY
        exact hcls_direct hpos hpos' hy
      rw [TypeDeclaration.Lifts.blockNest_direct hd h hLf _ hpos₀ hB hpos'] at hY
      cases hY
      have hpre' := hpre fun hp => nomatch (hp.pos hpos).symm.trans hB
      obtain ⟨mr, hps, hΘeq, hred₁⟩ := RedStar.lifting_recursive (ι := ι) hd hpre' h hLf hLm hρ₁
        hI has₁ b₁ t₁' hi hpos hB hpos' hg₁ (hgp₁ i d' p q ς ps₁ Ξ Θ B ψ g₁ hi hpos hB hg₁)
      subst hps
      obtain ⟨SΘ, hΘ, hsound⟩ := horacle b₁ t₁' b₂ t₂' hc d' p q ς ps₁ Ξ Θ B ψ hpos
      have lifting_args : TelRel sig ι nL (fun m _ => levelRel sig ι m) .type (fun _ => .plain)
          (((Θ.substLevels hI.levelSubst).subst
            (hpos.obsSubstOf D qs ls ps (as₁.withVarying b₁) t₁')).scale
            (v.recursion * mr.factor)) SΘ' := by
        have e := hΘeq
        exact e ▸ hΘ'
      have hSS := TelRel.unique hd (levelRel_isPer_lt hd _)
        (TelRel.levelLe (Nat.le_max_left nL n) lifting_args) _ _
        (TelRel.levelLe (Nat.le_max_right nL n) (hΘ.scale (v.recursion * mr.factor)))
      obtain ⟨ts, hts⟩ := Args.exists_terms_map (Parameter.scale (v.recursion * mr.factor)) ps₁ ts'
      obtain ⟨us, hus⟩ := Args.exists_terms_map (Parameter.scale (v.recursion * mr.factor)) ps₁ us'
      have hSΘ : SΘ ts.terms us.terms := (hSS _ _).1 (hts ▸ hus ▸ hts')
      obtain ⟨_, _, _, _, _, _, _, _, ⟨hpos₂'⟩⟩ := Destructors.exists_pos (TL.body I₂') hpos'.mem
      obtain ⟨mr₂, hps₂, -, hred₂⟩ := RedStar.lifting_recursive (ι := ι) hd hpre' h hLf hLm hρ₂
        hI₂ has₂ b₂ t₂' hi hpos hB hpos₂' hg₂ (hgp₂ i d' p q ς ps₁ Ξ Θ B ψ g₂ hi hpos hB hg₂)
      subst hps₂
      obtain ⟨us₂, hus₂⟩ := Args.exists_terms_of_length ps₁
        (ps₁.map (Parameter.scale (v.recursion * mr₂.factor))) (List.length_map ..).symm us
      obtain ⟨_, _, _, _, cs₁, hA₁, hAL, hr₁⟩ := hred₁ ts ts' hts
      obtain ⟨_, _, _, _, cs₂, hA₂, -, hr₂⟩ := hred₂ us us₂ hus₂.symm
      rw [show (B'.substLevels L').subst (Subst.append (hpos'.obsSubst (obs₁ b₁ t₁')
          (as'.withVarying (b₁.snocVarying t₁')).toSubst) ts'.toSubst) = _ from hAL]
      refine hleaf _ _ _ _ _ _ ((hsound ts us hSΘ _ _ _ _ hA₁.symm hA₂.symm rfl rfl).2.1 hB cs₁ cs₂
        rfl rfl) (fun hs => ?_) _ (.refl _)
      have hq₁ : hpos'.sort.quality = .type := (hLf.pos_quality I' hpos').trans
        ((congrArg Lifting.Variables.quality
          (hI.toAsMany.liftingVariables_inst v has₁.length_eq)).trans (hsrt.trans hs))
      have hq₂ : hpos₂'.sort.quality = .type := (hLf.pos_quality I₂' hpos₂').trans
        ((congrArg Lifting.Variables.quality
          (hI.toAsMany.liftingVariables_inst v has₂.length_eq)).trans (hsrt.trans hs))
      refine ⟨_, _, ⟨?_, Whnf.corec ..⟩, ?_, .refl _, .refl _⟩
      · rw [Term.observation_subst_args, ← hts]
        exact hr₁ ((hsq _ has₁.length_eq).trans (hsrt.trans hs)) hq₁
      · refine (((hO.resolve_left (by rw [hs]; exact nofun)) (hpos'.substLevels L')
          (by rw [Destructors.Pos.sort_substLevels]; exact hq₁) us'.toSubst _).2 ?_)
        refine ⟨?_, Whnf.corec ..⟩
        rw [Term.observation_subst_args, ← hus]
        exact hr₂ ((hI₂.lifted_sort_quality D nms body v has₂.length_eq).trans (hsrt.trans hs)) hq₂
    · intro d' p' q' ς' ps₁' Ξ' Θ' B' ψ' hpos' νs' hY SΘ' hΘ' ts' us' hts' F hF
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hpos'.mem
      obtain ⟨p, q, ς, ps₁, Ξ, Θ, B, ψ, hpos, g₁, hg₁⟩ := hgs₁ i d' hi
      obtain ⟨_, _, _, ps₂, _, _, _, _, hpos₂, g₂, hg₂⟩ := hgs₂ i d' hi
      obtain ⟨-, rfl⟩ := hpos.params_unique (hd.destructors_nodup h) hpos₂
      have hBL := hplainLD.pos hpos
      have hpos₀ : (T.body I'.lifted).Pos d' p q ς Ξ Θ B ψ := by
        rw [hI.toAsMany.lifted_inst hqpL]; exact hpos
      rw [hpos'.nestAt_index] at hY
      have hBp : B.blockNest decl.names ≠ .plain := fun hB => by
        rw [TypeDeclaration.Lifts.blockNest_plain hd h hLf _ hpos₀ hB hBL hpos'] at hY
        cases hY
      have hBd : B.blockNest decl.names ≠ .direct D := fun hB => by
        rw [TypeDeclaration.Lifts.blockNest_direct hd h hLf _ hpos₀ hB hpos'] at hY
        cases hY
      have hvT : v.quality = .type := hvq fun hdir => (hdir.pos hpos).elim hBp hBd
      have hs : s' = .type := hsrt.symm.trans hvT
      have hpre' := hpre fun hp => hBp (hp.pos hpos)
      obtain ⟨mr, hps, hΘeq, hmk₁⟩ := TypeDeclaration.Lifts.observation_marked hd h hLf hI has₁
        hnN b₁ t₁' hpos hpos' (obs₁ b₁ t₁')
      subst hps
      obtain ⟨SΘ, hΘ, hsound⟩ := horacle b₁ t₁' b₂ t₂' hc d' p q ς ps₁ Ξ Θ B ψ hpos
      have lifting_args : TelRel sig ι nL (fun m _ => levelRel sig ι m) .type (fun _ => .plain)
          (((Θ.substLevels hI.levelSubst).subst
            (hpos.obsSubstOf D qs ls ps (as₁.withVarying b₁) t₁')).scale
            (v.recursion * mr.factor)) SΘ' := by
        have e := hΘeq
        exact e ▸ hΘ'
      have hSS := TelRel.unique hd (levelRel_isPer_lt hd _)
        (TelRel.levelLe (Nat.le_max_left nL n) lifting_args) _ _
        (TelRel.levelLe (Nat.le_max_right nL n) (hΘ.scale (v.recursion * mr.factor)))
      obtain ⟨ts, hts⟩ := Args.exists_terms_map (Parameter.scale (v.recursion * mr.factor)) ps₁ ts'
      obtain ⟨us, hus⟩ := Args.exists_terms_map (Parameter.scale (v.recursion * mr.factor)) ps₁ us'
      have hSΘ : SΘ ts.terms us.terms := (hSS _ _).1 (hts ▸ hus ▸ hts')
      obtain ⟨_, _, _, _, _, _, _, _, ⟨hpos₂'⟩⟩ := Destructors.exists_pos (TL.body I₂') hpos'.mem
      obtain ⟨mr₂, hps₂, -, hmk₂⟩ := TypeDeclaration.Lifts.observation_marked hd h hLf hI₂ has₂
        hnN b₂ t₂' hpos hpos₂' (obs₂ b₂ t₂')
      subst hps₂
      obtain ⟨us₂, hus₂⟩ := Args.exists_terms_of_length ps₁
        (ps₁.map (Parameter.scale (v.recursion * mr₂.factor))) (List.length_map ..).symm us
      have hL₁ := hmk₁ ts ts' hts
      have hL₂ := hmk₂ us us₂ hus₂.symm
      rw [← Nesting.ofArgs_eq_liftN_drop decl.varying ns hvn₁] at hL₁ hL₂
      have hgm₁' := hgm₁ i d' p q ς ps₁ Ξ Θ B ψ g₁ hi hpos hg₁
      have hgm₂' := hgm₂ i d' p q ς ps₁ Ξ Θ B ψ g₂ hi hpos hg₂
      unfold Lifting.inBranches at hgm₁' hgm₂'
      rw [← hLB₁ b₁] at hgm₁'
      rw [← hLB₂ b₂] at hgm₂'
      have hN₁ := Term.NestedResult.lifting_closed_marked hI has₁.length_eq hgm₁' hvn₁ t₁' ts
      have hN₂ := Term.NestedResult.lifting_closed_marked hI₂ has₂.length_eq hgm₂' hvn₁ t₂' us
      rw [InstanceArgs.varying_withVarying] at hN₁ hN₂
      have hnl₁ := hnl hpos hpos'
      have hnl₂ := hnl' hpos hpos₂'
      have hms := has₁.results_listEquiv hd has₂ hρ₁ hρ₂ hρ hh
      have hgr : v.grades ps ms₁ = v.grades ps ms₂ := by
        rw [Lifting.Variables.grades, Lifting.Variables.grades, hms.grades]
      have hlv := (TypeDeclaration.AsMany.sort_levelEquiv hIL hIL₂ hgr (hls.append hms.levels)).2
      have hNn : ∀ μ ∈ ns, ¬ μ.Holds (Lifting.name D S) := fun μ hμ hE => by
        rw [← List.take_append_drop decl.varying ns] at hμ
        rcases List.mem_append.1 hμ with hμ | hμ
        · cases hvn₁ μ hμ ▸ hE
        · exact hnN μ hμ hE
      let X₁ : IndexRel (Term 0 []) := fun E A A' => E = Lifting.name D S ∧
        Term.LevelEquiv A A' ∧ ∃ b t, Term.LevelEquiv (instL b t) A
      let X₂ : IndexRel (Term 0 []) := fun E A A' => E = Lifting.name D S ∧
        ∃ b₁ t₁ b₂ t₂, C b₁ t₁ b₂ t₂ ∧ Term.LevelEquiv (instL b₁ t₁) A ∧
          Term.LevelEquiv (instL₂ b₂ t₂) A'
      have hX₁ : ∀ D A A' B B', X₁ D A A' → Term.LevelEquiv A B → Term.LevelEquiv A' B' →
          X₁ D B B' := fun _ _ _ _ _ ⟨hE, h₁, b, t, h₂⟩ hA hB =>
        ⟨hE, hA.symm.trans (h₁.trans hB), b, t, h₂.trans hA⟩
      have hX₂ : ∀ D A A' B B', X₂ D A A' → Term.LevelEquiv A B → Term.LevelEquiv A' B' →
          X₂ D B B' := fun _ _ _ _ _ ⟨hE, b₁, t₁, b₂, t₂, hc, h₁, h₂⟩ hA hB =>
        ⟨hE, b₁, t₁, b₂, t₂, hc, h₁.trans hA, h₂.trans hB⟩
      let κ₁ := hIL.sort
      let κ₂ := hIL₂.sort
      have hκ₁ : κ₁.quality = .type := (hsq _ has₁.length_eq).trans hvT
      have hκ₂ : κ₂.quality = .type :=
        (hI₂.lifted_sort_quality D nms body v has₂.length_eq).trans hvT
      let Ss : States 0 [] := .cons (decl.varyingParams.length + 1) .nil [] .nil
      let a₁ : ResumeAction Name := ResumeAction.corec sig ι X₁ [Lifting.name D S] v.recursion
        (qs ++ [v.quality]) (ls ++ ms₁.map (·.level)) (v.grades ps ms₁) κ₁ Ss gs₁
      let a₂ : ResumeAction Name := ResumeAction.corec sig ι X₂ [Lifting.name D S] v.recursion
        (qs ++ [v.quality]) (ls₂ ++ ms₂.map (·.level)) (v.grades ps ms₂) κ₂ Ss gs₂
      have ha₁ : a₁.Closed sig ι := ResumeAction.corec_closed hX₁
      have ha₂ : a₂.Closed sig ι := ResumeAction.corec_closed hX₂
      have hK := (hsound ts us hSΘ _ _ _ _ rfl rfl rfl rfl).2.2 hBp hvT hNn
        (Lifting.AgreesOn.of_set _ _ _).symm (Lifting.AgreesOn.of_set _ _ _).symm
        (fun E hE => (ite_eq_right hE).symm) (fun E hE => (ite_eq_right hE).symm)
        (ρ₁' := ρ₁.set (Lifting.name D S) ((hI.blockLifted D S nms body v has₁.length_eq
          (as₁.withVarying b₁) as').positions κ₁ v.recursion))
        (ρ₂' := ρ₂.set (Lifting.name D S) ((hI₂.blockLifted D S nms body v has₂.length_eq
          (as₂.withVarying b₂) as₂').positions κ₂ v.recursion))
        (τ₁ := ρ₁.set (Lifting.name D S)
          (hI.blockLifted D S nms body v has₁.length_eq (as₁.withVarying b₁) as'))
        (τ₂ := ρ₂.set (Lifting.name D S)
          (hI₂.blockLifted D S nms body v has₂.length_eq (as₂.withVarying b₂) as₂'))
        ⟨hρ.set _ ⟨hlv, rfl, rfl⟩, hρ.set _ ⟨hlv, rfl, rfl⟩, hρ.set _ ⟨hlv, rfl, rfl⟩, ?_⟩
        ha₁ ha₂ (R := lf) (X₁ := X₁) (X₂ := X₂) ?_ _ _ _ _ _ _ hN₁ hN₂ hL₁ hL₂
      rotate_left
      · refine ⟨rfl, fun _ => rfl, fun E hE => ?_⟩
        have hE' : E ≠ Lifting.name D S := fun h' => by simp [Name.only, h'] at hE
        exact (ite_eq_right hE').trans (ite_eq_right hE').symm
      · intro B₁ s₁ B₂ s₂ hV e₁ e₂ C₁ C₂ m₁ m₂ h₁ h₂ hL₁ hL₂
        obtain ⟨_, _, _, _, _, cs₁, hB₁, rfl, _, _, _, _, rfl⟩ :=
          Term.NestedResult.motive_inst hI has₁.length_eq h₁ hL₁
        obtain ⟨_, _, _, _, _, cs₂, hB₂, rfl, _, _, _, _, rfl⟩ :=
          Term.NestedResult.motive_inst hI₂ has₂.length_eq h₂ hL₂
        have hc' := hV cs₁ cs₂ hB₁ hB₂
        rw [Nest.lifted_only]
        refine ⟨fun D₁ D₂ h₁ h₂ => .direct ⟨rfl, h₁.symm.trans h₂, _, _, h₁⟩,
          fun D₁ D₂ h₁ h₂ => .direct ⟨rfl, _, _, _, _, hc', h₁, h₂⟩, ?_⟩
        intro k k' q q₂ n s F w₁ w₂ hF hr₁ hr₂
        cases hr₁ with
        | direct hr₁ =>
        cases hr₂ with
        | direct hr₂ =>
        obtain ⟨A₁, x₁, χ₁, ⟨-, hA₁, -⟩, hx₁, hw₁⟩ := hr₁
        obtain ⟨A₂, x₂, χ₂, ⟨-, b₁, t₁, b₂, t₂, hc'', hi₁, hi₂⟩, hx₂, hw₂⟩ := hr₂
        have hi₁' := hi₁.trans hA₁
        obtain ⟨l₁, c₁, rfl, hl₁, hc₁⟩ := hi₁'.inst_inv_left
        obtain ⟨l₂, c₂, rfl, hl₂, hc₂⟩ := hi₂.inst_inv_left
        have hvl : decl.varyingParams.length + 1 = decl.varying + 1 :=
          congrArg (· + 1) List.length_replicate
        have hF' := hleaf b₁ t₁ b₂ t₂ w₁ w₂ hc'' (fun _ => ⟨_, _,
          Term.observed_empty hpre' hvl _ hκ₁ hx₁ hw₁, Term.observed_empty hpre' hvl _ hκ₂ hx₂ hw₂,
          .corec _ _ _ _ (.refl _) hc₁ (.refl _) (.refl _) (.refl _),
          .corec _ _ _ _ (.refl _) hc₂ (.refl _) (.refl _) (.refl _)⟩) _ hi₁
        cases hF
        exact hF'
      obtain ⟨hK₁, hK₂, hK₃⟩ := hK
      rw [← hnl₁] at hK₁ hK₂ hK₃
      have hiL : declL.codataCases[i]? = some (0, TL, d') := by
        show (List.map (fun c => (0, TL, c)) nms ++ [])[i]? = _
        rw [List.append_nil, List.getElem?_map, hi]
        rfl
      have hq₁ : hpos'.sort.quality = .type := (hLf.pos_quality I' hpos').trans
        ((congrArg Lifting.Variables.quality
          (hI.toAsMany.liftingVariables_inst v has₁.length_eq)).trans hvT)
      have hq₂ : hpos₂'.sort.quality = .type := (hLf.pos_quality I₂' hpos₂').trans
        ((congrArg Lifting.Variables.quality
          (hI.toAsMany.liftingVariables_inst v has₂.length_eq)).trans hvT)
      have hadmL : declL.constraint hIL.inst := by
        have h' : I'.lifted = hI.inst := hI.toAsMany.lifted_inst hqpL
        exact ⟨(show decl.constraint I'.lifted from h' ▸ hadm),
          .inr ((Instance.AsMany.sorts_last_inst hqpL).trans hvT)⟩
      have hadmL₂ : declL.constraint hIL₂.inst := by
        have h' : I₂'.lifted = hI.inst := hI.toAsMany.lifted_inst hqpL₂
        exact ⟨(show decl.constraint I₂'.lifted from h' ▸ hadm),
          .inr ((Instance.AsMany.sorts_last_inst hqpL₂).trans hvT)⟩
      obtain ⟨z₁, hz₁, hr₁⟩ := Red.corec_resumed hd hTL hIL (hres hTL hIL hadmL v.recursion)
        (h' := 0) rfl hiL hpos' hq₁ (ps₀ := ps₁) (List.length_map ..).symm hg₁ ts ts' hts
        (a := as'.withVarying (b₁.snocVarying t₁')) (Ss := Ss)
      obtain ⟨z₂, hz₂, hr₂⟩ := Red.corec_resumed hd hTL hIL₂ (hres hTL hIL₂ hadmL₂ v.recursion)
        (h' := 0) rfl hiL hpos₂' hq₂ (ps₀ := ps₁) (List.length_map ..).symm hg₂ us us₂ hus₂.symm
        (a := as₂'.withVarying (b₂.snocVarying t₂')) (Ss := Ss)
      have hν := Term.blockNest_bind_corec declL.names B'
      have hprop : ∀ E A A' n, X₁ E A A' → ¬ A.IsTypeOfSort sig .prop n := by
        rintro E A A' n ⟨-, -, b, t, hA⟩ hs
        obtain ⟨l, c, rfl, hl, -⟩ := hA.inst_inv_left
        exact Term.IsTypeOfSort.inst_not_prop hd hTL.1
          (hTL.2.2 ▸ TypeDeclaration.codata_name_mem_names hTL.2.1) (hIL.levelEquiv hl) hκ₁ hs
      have hz₂ := (congrArg (fun μ : Nest Name => Term.Resumed (sig.interpret ι) declL.names
        v.recursion (qs ++ [v.quality]) (ls₂ ++ ms₂.map (·.level)) (v.grades ps ms₂) hIL₂.sort _ Ss
        gs₂ (μ.map .corec) _ _ z₂) (hnl₂.trans hnl₁.symm)).mp hz₂
      have hP := (SamePositions.placed_corec hd hX₁ hν (hK₁ _ _ (.refl _) (.refl _)) hz₁).2
      have hR₁ := (hK₁ _ _ (.refl _) (.refl _)).res_corec hd hpre' hU hX₁ hprop hν hP hz₁
      have hR₂ := (hK₂ _ _ (.refl _) (.refl _)).res_corec hd hpre' hU hX₂ hprop hν hP hz₂
      refine hK₃ _ _ (hY ▸ hF) (hR₁.congr hd ha₁ (.refl _) (fun _ => ?_) fun w => ?_)
        (hR₂.congr hd ha₂ (.refl _) (fun _ => ?_) fun w => ?_)
      · erw [InstanceArgs.varying_withVarying]; exact .rfl
      · rw [Term.observation_subst_args]
        exact (Computesι.red_iff hd hr₁).symm
      · erw [InstanceArgs.varying_withVarying]; exact .rfl
      · refine ((hO.resolve_left (by rw [hs]; exact nofun) (hpos'.substLevels L')
          (by rw [Destructors.Pos.sort_substLevels]; exact hq₁) us'.toSubst w).trans ?_).symm
        rw [Term.observation_subst_args, ← hus, ← hus₂]
        exact Computesι.red_iff hd hr₂
  obtain ⟨-, vA, R, hcA, hR⟩ := id hA'
  have hIA : Computesι sig ι (instL bs₁ t₁) (instL bs₁ t₁) := (Whnf.inst ..).computes
  cases Computesι.det hd hIA hcA
  have hcor₁ : ∀ b t, (cor₁ b t).CanonicalObservations sig (Lifting.name D S) (obs₁ b t) :=
    fun _ _ => ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩
  have hcor₂ : ∀ b t, (cor₂ b t).CanonicalObservations sig (Lifting.name D S) (obs₂ b t) :=
    fun _ _ => ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩
  refine HasEq.validEqTerm_whnf hd hIA hR (.corec ..) (.corec ..) ?_
  obtain ⟨E, hEd, hEA, hcases⟩ := HasEq.instCodata_inv hd hTL hIL hR
  have hEp := hEd.isPer
  have hEl : ∀ b t A, (E (Lifting.name D S) A A → E (Lifting.name D S) (instL b t) A) →
      E (Lifting.name D S) A A → E (Lifting.name D S) (instL b t) (instL b t) := fun b t A hA hAA =>
    (hEp _).left (hA hAA)
  have hlev : ∀ b t A', Term.LevelEquiv (instL b t) A' →
      E (Lifting.name D S) A' A' → E (Lifting.name D S) (instL b t) A' := fun b t A' hA' h' =>
    (hEp _).symm (hEd.levelEquiv _ _ _ _ h' hA'.symm)
  have hY {α : Type} {X P : Family (Term 0 []) α} (hX : X.Respects E) (hP : P.Respects E) :
      Family.Respects E (fun N b a => X N b a ∨ P N b a) :=
    fun N b b' hb a => or_congr (hX N b b' hb a) (hP N b b' hb a)
  have hdis : ∀ N b b', E N b b' → ∀ A, ((E N b b → E N A b) ↔ (E N b' b' → E N A b')) :=
    fun N b b' hb A => ⟨fun h' _ => (hEp N).trans (h' ((hEp N).left hb)) hb,
      fun h' _ => (hEp N).trans (h' ((hEp N).right hb)) ((hEp N).symm hb)⟩
  rcases hcases with ⟨htype, S', hS', -, hb, hm, rfl⟩ | ⟨hprop, S', hS', -, hb, hm, hRb⟩
  · let P : BlockFamily := fun N b a => N = TL.name ∧ ∃ b₁ t₁ b₂ t₂, C b₁ t₁ b₂ t₂ ∧
      Term.LevelEquiv (cor₁ b₁ t₁) a.1 ∧ Term.LevelEquiv (cor₂ b₂ t₂) a.2 ∧
        (E N b b → E N (instL b₁ t₁) b)
    have hP : P.Respects E := fun N b b' hb a => and_congr_right fun _ =>
      exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
        and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => hdis N b b' hb _
    have hvq : v.quality = .type := (hsq _ has₁.length_eq).symm.trans htype
    refine Family.gfp_coind hEp hm hP
      (fun N b hbb ⟨a₁, a₂⟩ ⟨hN, b₁', t₁', b₂', t₂', hc, ha₁, ha₂, hor⟩ => ?_)
      hEA ⟨hTL.2.2.symm, bs₁, t₁, bs₂, t₂, hC₀, .refl _, .refl _, fun _ => hEA⟩
    subst hN
    have hbI := hTL.2.2 ▸ hEl _ _ _ hor hbb
    have hcP := hC b₁' t₁' b₂' t₂' hc (s' := .type) (lf := P.leaf sig ι) ?_ hvq
      (hS' _ hP TL hTLmem _ hIL _ hbI) (.inr fun _ _ _ _ => .rfl)
    · cases ha₁ with
      | corec _ _ _ _ hl₁ hac₁ _ _ _ =>
      cases ha₂ with
      | corec _ _ _ _ hl₂ hac₂ _ _ _ =>
      refine ⟨TL, hTLmem, rfl, _, _, ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩,
        ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩,
        (hb _ (hY Family.gfp_respects hP) TL hTLmem _ b (hor hbb) _ _).1
          (DesRel.rel_levelEquiv hd (levelRel_levelInvariant_lt hd _)
            (hS' _ hP TL hTLmem _ hIL _ hbI) _ _ _
            (hS' _ (hY Family.gfp_respects hP) TL hTLmem _ hIL _ hbI)
            (fun _ => Nest.map_rel₃ (fun N A t u t' u' h ht hu A' hA' => ?_) _) hcP
            (fun d xs => ?_) (fun d xs => ?_))⟩
      · obtain ⟨v₁, w₁, hc₁, hc₂, hN, b₁, t₁, b₂, t₂, hc, h₁, h₂, h₃⟩ := h A' hA'
        obtain ⟨v₂, hc₁', hv₂⟩ := Computes.levelEquiv hd.interpret hc₁ ht
        obtain ⟨w₂, hc₂', hw₂⟩ := Computes.levelEquiv hd.interpret hc₂ hu
        exact ⟨v₂, w₂, hc₁', hc₂', .inr ⟨hN, b₁, t₁, b₂, t₂, hc, h₁.trans hv₂, h₂.trans hw₂, h₃⟩⟩
      · exact .obs _ _ _ d hl₁ (hac₁.rename _) (Term.LevelEquiv.rename _ (.corec _ _ _ _ hl₁ hac₁
          ‹_› ‹_› ‹_›)) (Terms.LevelEquiv.refl _)
      · exact .obs _ _ _ d hl₂ (hac₂.rename _) (Term.LevelEquiv.rename _ (.corec _ _ _ _ hl₂ hac₂
          ‹_› ‹_› ‹_›)) (Terms.LevelEquiv.refl _)
    intro b₁'' t₁'' b₂'' t₂'' t u hc' hcomp A₀ hA₀ A' hA'
    obtain ⟨v₁, w₁, hc₁, hc₂, h₁, h₂⟩ := hcomp rfl
    exact ⟨_, _, hc₁, hc₂, rfl, b₁'', t₁'', b₂'', t₂'', hc', h₁, h₂, hlev _ _ _ (hA₀.trans hA')⟩
  · let P : BlockTruths := fun N b _ => N = TL.name ∧ ∃ b₁ t₁ b₂ t₂, C b₁ t₁ b₂ t₂ ∧
      (E N b b → E N (instL b₁ t₁) b)
    have hP : P.Respects E := fun N b b' hb a => and_congr_right fun _ =>
      exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
        and_congr_right fun _ => hdis N b b' hb _
    refine (hRb _ _).2 (Family.gfp_coind hEp hm hP
      (fun N b hbb a ⟨hN, b₁', t₁', b₂', t₂', hc, hor⟩ => ?_)
      hEA ⟨hTL.2.2.symm, bs₁, t₁, bs₂, t₂, hC₀, fun _ => hEA⟩)
    subst hN
    refine ⟨TL, hTLmem, rfl, obs₁ b₁' t₁',
      (hb _ (hY Family.gfp_respects hP) TL hTLmem _ b (hor hbb) _ _).1
        (hC b₁' t₁' b₂' t₂' hc ?_ ((hsq _ has₁.length_eq).symm.trans hprop)
          (hS' _ (hY Family.gfp_respects hP) TL hTLmem _ hIL _
            (hTL.2.2 ▸ hEl _ _ _ hor hbb))
          (.inl rfl))⟩
    intro b₁'' t₁'' b₂'' t₂'' t u hc' _ A₀ hA₀ A' hA'
    exact .inr ⟨rfl, b₁'', t₁'', b₂'', t₂'', hc', hlev _ _ _ (hA₀.trans hA')⟩

end Sic.Core
