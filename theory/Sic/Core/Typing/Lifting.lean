module

public import Sic.Core.Lifting.Existence
public import Sic.Core.Lifting.Extension
public import Sic.Core.Lifting.Positivity
public import Sic.Core.Typing.Lifting.Context
import Sic.Core.Lifting.Levels
import Sic.Core.Lifting.MotivePositions
import Sic.Core.Lifting.Strengthening
import Sic.Core.Positivity.Substitution
import Sic.Core.Typing.Freshness
import Sic.Core.Typing.Identity
import Sic.Core.Typing.Lifting.Destructors
import Sic.Core.Typing.Lifting.Existence
import Sic.Core.Typing.Lifting.Parameters
import Sic.Core.Typing.Lifting.Recursive
import Sic.Core.Typing.Presuppositions
import Sic.Core.Typing.Signature

/-!
# Typing of the Liftings

This module proves the typing of the liftings of annex 13 of RFC 36, which annex 15 states: the
lifting of a codata type without recursive destructor to another type of its block, and whose nested
destructors hold it below plain codata types only, of a well-formed signature is a well-formed type
declaration in this signature, when each parameter at which the type is lifted is a type.

The parameters of the lifting form a context, since the lifting of the parameters of the type in
them is typed, and its destructors, those of the type lifted at the parameter `y`, are destructors
of its sort, in the context of this typed lifting.
The lifting is strictly positive in the motives of the parameters in which the type is, at the marks
of its block, and its destructors, which are among those of the type, have distinct names.

A codata type of a well-formed signature has a lifting at the parameters in which it is strictly
positive, at every depth, when the signature declares the liftings of the types that its destructors
go through: its formation gives what this existence asks of its levels and of its instances, by the
conditions that `Sic.Core.Lifting.Conditions` defines.
The lifting satisfies these conditions too, so that it may be lifted in turn.
Nothing makes a signature declare the liftings of its types, but a well-formed signature has a
well-formed extension, by liftings alone, that declares the lifting of any codata type that may head
a nested field.
With its uniqueness, in `Sic.Core.Lifting.Functionality`, and its typing, this lifting is a
well-formed declaration that the type determines.

A well-formed signature holds the liftings that it declares: the rule of the liftings is the only
one that introduces the name of a lifting, and it asks for the destructors of the type lifted, in
the signature before the lifting, of which the signature has the entries.
It thus declares its liftings in order, each after the destructors that it lifts.

ADE have no declared types, and no liftings.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

theorem WfSig.lifting_inv {E : TypeDeclaration} {F : Name} {S : List Nat} :
    {sig : Signature} → WfSig sig → .typeDeclaration E ∈ sig → Lifting.name F S ∈ E.names →
      ∃ (decl : TypeDeclaration) (F' : Name) (S' : List Nat) (ns : List Name)
        (body : decl.LiftingBody S' ns),
        E = decl.lifting F' S' ns body ∧ .typeDeclaration decl ∈ sig ∧ decl.Lifts sig F' S' body
  | [], _, he, _ => nomatch he
  | _ :: sig, h, he, hn => by
    rcases List.mem_cons.1 he with he | he
    · subst he
      cases h with
      | typeDeclaration _ _ hL => exact absurd hn (hL F S)
      | lifting _ hd _ hl =>
        exact ⟨_, _, _, _, _, rfl, List.mem_cons_of_mem _ hd,
          hl.extend (List.subset_cons_self _ _)⟩
    · obtain ⟨decl, F', S', ns, body, rfl, hd, hl⟩ :=
        WfSig.lifting_inv (Presuppositions.tail presuppositions h) he hn
      exact ⟨decl, F', S', ns, body, rfl, List.mem_cons_of_mem _ hd,
        hl.extend (List.subset_cons_self _ _)⟩

/-- A well-formed signature holds the liftings that it declares.
RFC: `\mathsf{sig}_{\uparrow}` -/
theorem WfSig.lifts {sig : Signature} (h : WfSig sig) {decl : TypeDeclaration}
    (hd : .typeDeclaration decl ∈ sig) {D : Name} (hD : D ∈ decl.names) {S : List Nat}
    {ns : List Name}
    {body : decl.LiftingBody S ns}
    (hL : .typeDeclaration (decl.lifting D S ns body) ∈ sig) : decl.Lifts sig D S body := by
  obtain ⟨decl', F', S', ns', body', he, hd', hl'⟩ :=
    h.lifting_inv hL (F := D) (S := S) List.mem_cons_self
  have hname : [Lifting.name D S] = [Lifting.name F' S'] :=
    congrArg TypeDeclaration.names he
  obtain ⟨rfl, rfl⟩ := Lifting.name_inj (List.cons.inj hname).1
  obtain ⟨T, hT, hn, hb⟩ := hl'
  cases Entry.typeDeclaration.inj (h.distinct.entry_unique hd hd' (n := D) hD
    (hn ▸ TypeDeclaration.codata_name_mem_names hT))
  obtain rfl := TypeDeclaration.lifting_destructors he
  obtain rfl := TypeDeclaration.lifting_body he
  exact ⟨T, hT, hn, hb⟩

/-- An entry of a well-formed signature that introduces the name of a lifting declares this
lifting. -/
theorem WfSig.hasLifting_of_mem_names {e : Entry} {F : Name} {S : List Nat} :
    {sig : Signature} → WfSig sig → e ∈ sig → Lifting.name F S ∈ e.names → sig.HasLifting F S
  | [], _, he, _ => nomatch he
  | _ :: sig, h, he, hn => by
    rcases List.mem_cons.1 he with he | he
    · subst he
      cases h with
      | constantDefinition _ _ hL | constantDeclaration _ _ hL =>
        exact absurd (List.mem_singleton.1 hn) (hL F S)
      | typeDeclaration _ _ hL => exact absurd hn (hL F S)
      | lifting _ hd _ hl =>
        obtain ⟨rfl, rfl⟩ := Lifting.name_inj (List.mem_singleton.1 hn)
        exact ⟨_, _, _, List.mem_cons_of_mem _ hd, hl.extend (List.subset_cons_self _ _), .head _⟩
    · obtain ⟨decl, ns, body, hd, hl, hL⟩ :=
        WfSig.hasLifting_of_mem_names (Presuppositions.tail presuppositions h) he hn
      exact ⟨decl, ns, body, List.mem_cons_of_mem _ hd, hl.extend (List.subset_cons_self _ _),
        List.mem_cons_of_mem _ hL⟩

/-- A well-formed signature declares liftings of its types only, which have factors. -/
theorem WfSig.hasFactors {sig : Signature} (h : WfSig sig) : sig.HasFactors :=
  fun hd hD hL I => (h.lifts hd hD hL).exists_factor hD I

theorem WfSig.lifting_inv_before {E : TypeDeclaration} {F : Name} {S : List Nat}
    {sig₁ : Signature} :
    (pre : Signature) → WfSig (pre ++ .typeDeclaration E :: sig₁) → Lifting.name F S ∈ E.names →
      ∃ (decl : TypeDeclaration) (F' : Name) (S' : List Nat) (ns : List Name)
        (body : decl.LiftingBody S' ns),
        E = decl.lifting F' S' ns body ∧ .typeDeclaration decl ∈ sig₁ ∧
          decl.Lifts sig₁ F' S' body
  | [], h, hn => by
    cases h with
    | typeDeclaration _ _ hL => exact absurd hn (hL F S)
    | lifting _ hd _ hl => exact ⟨_, _, _, _, _, rfl, hd, hl⟩
  | _ :: pre, h, hn =>
    WfSig.lifting_inv_before pre (Presuppositions.tail presuppositions h) hn

/-- A well-formed signature declares each of its liftings after the type and the destructors that it
lifts, and the results of its destructors do not hold the lifting, since they are typed in the
signature of their declaration.
RFC: `\mathsf{order}_\Sigma` -/
theorem WfSig.liftsInOrder {sig : Signature} (h : WfSig sig) : sig.LiftsInOrder := by
  intro pre sig₁ decl D S ns body he hd hD
  subst he
  obtain ⟨decl', F', S', ns', body', he', hd', hl'⟩ :=
    WfSig.lifting_inv_before pre h (F := D) (S := S) List.mem_cons_self
  have hname : [Lifting.name D S] = [Lifting.name F' S'] :=
    congrArg TypeDeclaration.names he'
  obtain ⟨rfl, rfl⟩ := Lifting.name_inj (List.cons.inj hname).1
  obtain ⟨T, hT, hn, hb⟩ := hl'
  cases Entry.typeDeclaration.inj (h.distinct.entry_unique hd
    (List.mem_append_right pre (List.mem_cons_of_mem _ hd')) (n := D) hD
    (hn ▸ TypeDeclaration.codata_name_mem_names hT))
  obtain rfl := TypeDeclaration.lifting_destructors he'
  obtain rfl := TypeDeclaration.lifting_body he'
  refine ⟨hd', ⟨T, hT, hn, hb⟩, fun T' hT' _ I hI => ?_⟩
  have hL := (WfSig.typeDeclaration_inv (h.of_suffix (List.suffix_append pre _))).1
  obtain ⟨sig', hs, hdecl⟩ :=
    (h.of_suffix ((List.suffix_cons _ sig₁).trans (List.suffix_append pre _))).wfTypeDeclaration hd'
  cases hdecl with
  | data hb' => simp [TypeDeclaration.codataTypes, hb'] at hT'
  | codata _ _ _ hds =>
    exact (hds I hI T' hT').plain_of_fresh
      (fun e he => hL.fresh e (hs.subset (List.mem_cons_of_mem _ he)) _ List.mem_cons_self)
      (hL.fresh _ (hs.subset List.mem_cons_self) _ List.mem_cons_self)
      (InstanceArgs.identity_nest_plain _ _)

/-- The marks of the block of a lifting give each lifting of the signature the motives of the
parameters in which the marks of the block of the type lifted give the type that it lifts. -/
theorem WfSig.lifting_marks {sig : Signature} (h : WfSig sig) {decl : TypeDeclaration}
    (hd : .typeDeclaration decl ∈ sig) (decl' : TypeDeclaration) :
    Lifting.Marks sig (sig.MapsIn decl) (sig.MapsIn decl') := by
  intro declE E S ns body hdE hE hL i hi hm
  obtain ⟨T, hT, hn, -⟩ := h.lifts hdE hE hL
  have hTE : sig.HasCodataType E declE T := ⟨hdE, hT, hn⟩
  have hp : T.positive i := by
    rcases hm with (⟨T', hT', hn', -⟩ | ⟨T', hT', hn', hp⟩) | hm
    · exact (h.distinct.not_hasDataType_hasCodataType ⟨hd, hT', hn'⟩ hTE).elim
    · obtain ⟨rfl, hTT⟩ := h.distinct.hasCodataType_unique ⟨hd, hT', hn'⟩ hTE
      cases hTT
      exact hp
    · exact hm.codataMapAt h.distinct hTE T hT
  refine .inr (.inl ⟨_, _, Signature.hasCodataType_lifting hL, fun T' hT' => ?_⟩)
  cases List.mem_singleton.1 hT'
  exact TypeDeclaration.liftingType_positive_iff.2 ⟨i, hi, rfl, T, hT, hn, hp⟩

/-- The well-formedness of the lifting of a codata type.
RFC: `\mathsf{lift}_\vdash` -/
theorem WfTypeDeclaration.lifting {sig : Signature} (hsig : WfSig sig) {decl : TypeDeclaration}
    (hd : .typeDeclaration decl ∈ sig) {F : Name} {S : List Nat} {ns : List Name}
    {body : decl.LiftingBody S ns}
    (hl : decl.Lifts sig F S body)
    (hF : decl.LiftableCodata sig F)
    (hS : ∀ ι, decl.constraint ι → (decl.params ι).LiftsTypes sig S)
    (fresh : ∀ e ∈ sig, ∀ D ∈ (decl.lifting F S ns body).names, D ∉ e.names) :
    WfTypeDeclaration sig (decl.lifting F S ns body) := by
  have hFN : ∀ ι, decl.constraint ι → ∀ T ∈ decl.codataTypes, T.name = F →
      (T.body ι).Plain [Lifting.name F S] := fun ι hι T hT hn => by
    obtain ⟨sig', hs, hdecl'⟩ := hsig.wfTypeDeclaration hd
    cases hdecl' with
    | data hb' => simp [TypeDeclaration.codataTypes, hb'] at hT
    | codata _ _ _ hds =>
      exact (hds ι hι T hT).plain_of_fresh
        (fun e he => fresh e (hs.subset (List.mem_cons_of_mem _ he)) _ List.mem_cons_self)
        (fresh _ hd _ List.mem_cons_self) (InstanceArgs.identity_nest_plain _ _)
  obtain ⟨T, hT, hn, hb⟩ := hl
  have hT' : sig.HasCodataType F decl T := ⟨hd, hT, hn⟩
  obtain ⟨_, hs, hdecl⟩ := hsig.wfTypeDeclaration hd
  have hdecl' : (∃ ι, decl.constraint ι) ∧ T.destructors.Nodup ∧
      (∀ ι, decl.constraint ι → (T.body ι).BlockPositive (sig.MapsIn decl) decl.names) ∧
      (∀ ι, decl.constraint ι → ∀ {e : Scope.Entry} (x : Var decl.scope e), T.positive x.level →
        (T.body ι).Positive (sig.MapsIn decl) x) ∧
      (∀ T ∈ decl.codataTypes, ∀ i < decl.scope.length, T.positive i →
        i + decl.varying < decl.scope.length) ∧ decl.UniformDestructors := by
    have hs := Signature.subset_of_cons_suffix hs
    cases hdecl with
    | data hb' => simp [TypeDeclaration.codataTypes, hb'] at hT
    | codata _ hadm _ hds hp hc fresh hu _ hsame =>
      exact ⟨hadm, hc T hT, fun ι hι => ((hds ι hι T hT).blockPositive fresh).mono fun _ _ =>
        Signature.MapsIn.mono hs, fun ι hι _ x hx => (hp ι hι T hT x hx).mono fun _ _ =>
        Signature.MapsIn.mono hs, hu, hsame⟩
  obtain ⟨⟨ι, hι⟩, hc, hblock, hpos, hu, hsame⟩ := hdecl'
  have hlen := Scope.length_extend decl.uniformScope decl.varying
  have hlenL := (Scope.length_extend (decl.uniformScope.lifted S) (decl.varying + 1)).trans
    (congrArg (· + (decl.varying + 1)) (Scope.length_lifted S decl.uniformScope))
  -- The type lifted is strictly positive in uniform parameters only.
  have huniform : ∀ i j, Lifting.motivePosition S i = j →
      j < ((decl.uniformScope.lifted S).extend (decl.varying + 1)).length → T.positive i →
        i < decl.uniformScope.length := fun i j hj hjl hp => by
    refine Decidable.byContradiction fun hi => ?_
    have := Lifting.motivesBefore_mono S (Nat.not_lt.1 hi)
    have hj : i + Lifting.motivesBefore S i + 1 = j := hj
    have := hu T hT i (show i < (decl.uniformScope.extend decl.varying).length by omega) hp
    have : i + decl.varying < (decl.uniformScope.extend decl.varying).length := this
    omega
  have hTT : ∀ T' ∈ decl.codataTypes, T'.name = F → T' = T := fun T' h h' =>
    eq_of_heq (hsig.distinct.hasCodataType_unique ⟨hd, h, h'⟩ hT').2
  refine .codata rfl ?_
    (fun I hI => (TypeDeclaration.lifting_typed hsig hT' S body I hI.1 (hS _ hI.1)).ren.wfCtx)
    (fun I hI T' hT'' => ?_) (fun I hI T' hT'' _ y hy => ?_)
    (fun T' hT'' => ?_) fresh (fun T' hT'' j _ hj => ?_)
    (TypeDeclaration.Lifts.levelsBelow hsig.distinct ⟨T, hT, hn, hb⟩ hu fun T' hT'' hn' J => ?_)
    (hsame.lifting hsig.distinct ⟨T, hT, hn, hb⟩)
  · have hqp : Instance.AsMany decl.sorts decl.grades (List.ofFn ι.sorts) (List.ofFn ι.grades) :=
      ⟨List.length_ofFn, List.length_ofFn⟩
    have hqp' : Instance.AsMany (decl.sorts + 1) (decl.liftingGrades S)
        (List.ofFn ι.sorts ++ [Quality.type])
        (List.ofFn ι.grades ++ List.replicate (2 + 2 * S.length) Grade.unrestrictedUnrestricted) :=
      ⟨by simp, by simp⟩
    refine ⟨hqp'.inst, ?_, .inr (Instance.AsMany.sorts_last_inst hqp')⟩
    rw [hqp.lifted_inst hqp', Instance.AsMany.inst_ofFn]
    exact hι
  · obtain ⟨hI, hq⟩ := hI
    cases List.mem_singleton.1 hT''
    have hJ : decl.AsMany (List.ofFn I.lifted.sorts)
        (List.ofFn (Level.lifted (k := decl.levels) S.length)) (List.ofFn I.lifted.grades) :=
      ⟨⟨List.length_ofFn, List.length_ofFn⟩, List.length_ofFn⟩
    have hI' : decl.constraint hJ.inst := by
      rw [TypeDeclaration.AsMany.inst, Instance.AsMany.inst_ofFn]
      exact hI
    have hA := decl.liftedInstance_wfType hsig hT' S.length hI
    have hα : TypedRen sig
        ((((decl.params I.lifted).substLevels (Level.lifted S.length)).split
          decl.varying).1.snocVarying
          (((decl.params I.lifted).substLevels (Level.lifted S.length)).split decl.varying).2
          (decl.liftedInstance F S.length I.lifted (.identity decl.scope)))
        (Ren.weakenTop decl.varying) hJ.params := by
      simp only [TypeDeclaration.AsMany.params, TypeDeclaration.AsMany.inst,
        TypeDeclaration.AsMany.levelSubst, List.getFin_ofFn, Instance.AsMany.inst_ofFn]
      exact TypedRen.weakenTop_split decl.varying hA
    have hds : Destructors.Lifts sig I.liftingVariables (decl.liftingSort S I) decl.names
        (decl.liftedObservation F S.length I.lifted) (decl.liftingScope F S I)
        ((InstanceArgs.identity decl.scope).rename (Ren.weakenTop decl.varying)).toSubst
        ((T.body hJ.inst).substLevels hJ.levelSubst) (body I) := by
      simp only [TypeDeclaration.AsMany.inst,
        TypeDeclaration.AsMany.levelSubst, List.getFin_ofFn, Instance.AsMany.inst_ofFn]
      exact hb I
    have hκ : hJ.sort.level ≤ (decl.liftingSort S I).level := by
      simp only [TypeDeclaration.AsMany.sort, TypeDeclaration.sortAt, TypeDeclaration.AsMany.inst,
        TypeDeclaration.AsMany.levelSubst, List.getFin_ofFn, Instance.AsMany.inst_ofFn]
      exact Level.le_joins _ _ (Level.preorder.refl _)
    have hρ := TypeDeclaration.lifting_typed hsig hT' S body I hI (hS _ hI)
    have hU : ∀ {a} (x : Var decl.uniformScope a),
        ((InstanceArgs.identity _).uniform (decl.varying + 1)).toSubst
            ((decl.liftingUniform S I).ren x) =
          ((((InstanceArgs.identity decl.scope).rename (Ren.weakenTop decl.varying)).uniform
            decl.varying).toSubst x).rename (Ren.liftN _ (decl.liftingScope F S I).ren) :=
        fun x => by
      rw [InstanceArgs.uniform_toSubst, InstanceArgs.uniform_toSubst,
        InstanceArgs.identity_rename_toSubst, Ren.weakenTop_weakenN, Var.eta_rename,
        ← InstanceArgs.rename_id_of (α := fun x => x) (fun _ => rfl) (InstanceArgs.identity _),
        InstanceArgs.identity_rename_toSubst]
      show _ = Var.eta (k := decl.levels + S.length)
        (((decl.liftingUniform S I).liftN (decl.varying + 1)).ren _)
      rw [Lifting.liftN_ren]
      exact congrArg (Var.eta (k := decl.levels + S.length)) (Ren.liftN_weakenN _ _ x).symm
    exact Destructors.Lifts.wfDestructors (hI := hJ) hT' hI' hρ.ren.wfCtx hα (fun _ => rfl)
      (HasType.var_top hα.wfCtx)
      (Signature.subset_of_cons_suffix hs) hdecl (fun e he => fresh e he _ List.mem_cons_self)
      (hsig.lifting_marks hd _) hq hκ rfl _ _ _ _ _ _ _ _ (fun x => x) _ hds hρ
      (TypedRen.weakenN (Θ := .nil) hρ.ren.wfCtx)
      (fun E => by
        rw [show Lifting.BlockMotive.rename (fun x => x) = id from
          funext Lifting.BlockMotive.rename_id, Option.map_id]
        rfl)
      (InstanceArgs.rename_id_of (fun _ => rfl) _).symm hU
      (InstanceArgs.identity_rename_neutral _) (hF T hT hn _).holdsOnly
      (hblock _ hI') (hFN _ hI' T hT hn)
      (fun h => ⟨h, rfl, fun _ => rfl⟩)
  · cases List.mem_singleton.1 hT''
    obtain ⟨i, hi, hy, T', hT'', hn', hp⟩ := TypeDeclaration.liftingType_positive_iff.1 hy
    cases hTT T' hT'' hn'
    obtain ⟨e, x, rfl⟩ := Var.exists_level decl.uniformScope i (huniform i _ hy y.level_lt hp)
    exact TypeDeclaration.Lifts.positive (hsig.lifting_marks hd _) ⟨T, hT, hn, hb⟩ I hi
      (fun T' h h' => hTT T' h h' ▸ hblock _ hI.1)
      (fun T' h h' => hTT T' h h' ▸ hpos _ hI.1 _ ((Var.level_weakenN _ x).symm ▸ hp))
      (.inl (.inr ⟨_, List.mem_cons_self, rfl,
        TypeDeclaration.liftingType_positive_iff.2 ⟨_, hi, rfl, T, hT, hn, hp⟩⟩)) hy.symm
  · cases List.mem_singleton.1 hT''
    exact (Destructors.Lifts.sublist
      (hb ⟨fun _ => .type, fun _ => .unrestrictedUnrestricted⟩)).nodup hc
  · cases List.mem_singleton.1 hT''
    obtain ⟨i, hi, hj', T', hT'', hn', hp⟩ := TypeDeclaration.liftingType_positive_iff.1 hj
    cases hTT T' hT'' hn'
    have := Lifting.motivePosition_lt hi (huniform i j hj' ‹_› hp)
    show j + (decl.varying + 1) < ((decl.uniformScope.lifted S).extend (decl.varying + 1)).length
    omega
  · rw [(hsame T' hT'' J ι).2]
    exact (hFN ι hι T' hT'' hn').outline

/-! ## Existence of the Lifting of a Codata Type -/

/-- A codata type of a well-formed signature that has a lifting at each of the parameters at the
positions `S`, as the types of the nested fields read it, has one at all of them, when the signature
declares the liftings of the declared types that its destructors go through. -/
theorem TypeDeclaration.exists_lifts {sig : Signature} (hsig : WfSig sig) {decl : TypeDeclaration}
    {F : Name} {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (hT : sig.HasCodataType F decl T) {S : List Nat} (hF : decl.LiftableCodata sig F)
    (hS : ∀ i ∈ S, sig.RecursiveAt F i) (hd : decl.LiftingsDeclared sig F S) :
    ∃ (ns : List Name) (body : decl.LiftingBody S ns), decl.Lifts sig F S body := by
  have hF' : F ∈ decl.names := hT.hasDeclaredType.mem_names
  have hO : (∀ I, (T.body I).LevelsBelow sig decl.names (decl.liftedAt S) (decl.sort I).level) ∧
      (∀ I J, (T.body I).outline = (T.body J).outline) ∧
      ∃ I₀, ∀ o ∈ (T.body I₀).outline, o.isPlain decl.names (decl.liftedAt S) = false →
      Outline.Liftable sig decl.names F decl.scope (decl.liftedAt S) o := by
    obtain ⟨sig₀, hs, hdecl⟩ := hsig.wfTypeDeclaration hT.1
    have hT' := hT.2.1
    cases hdecl with
    | data hb' => simp [TypeDeclaration.codataTypes, hb'] at hT'
    | codata _ hadm _ hds _ _ fresh _ hl huniform =>
      obtain ⟨I, hI⟩ := hadm
      have hin := (hds I hI T hT').inBlock fresh
      refine ⟨fun J => Destructors.LevelsBelow.transfer (Signature.subset_of_cons_suffix hs)
        hsig.distinct (fun l hl => ?_) (T.body J) (T.body I) hin (huniform T hT' J I).2
        (hl T hT' J), fun I J => (huniform T hT' I J).2, I,
        Destructors.outline_liftable hsig (Signature.subset_of_cons_suffix hs) (T.body I)
        (decl.liftedAt_nesting S) hin
        (Signature.RecursiveAt.positive_liftedAt hsig.distinct hT hS hI)
        (hF T hT' hT.2.2 I).blockPositive
        (hF T hT' hT.2.2 I).holdsOnly (hd T hT' hT.2.2 I hI)⟩
      · obtain ⟨h₁, h₂⟩ := TypeDeclaration.liftedAt_iff.1 hl
        obtain ⟨d, T₁, hT₁, hp, -⟩ := hS l h₁
        obtain ⟨rfl, hTT⟩ := hsig.distinct.hasCodataType_unique hT hT₁
        cases hTT
        rw [Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨hp, ?_⟩
        rw [show decl.scope = _ from rfl, Scope.length_extend]
        exact Nat.lt_add_right _ h₂
  obtain ⟨hl, hu, I₀, hO⟩ := hO
  obtain ⟨body, hbody⟩ := Instance.finiteChoice (decl.sorts + 1) (decl.liftingGrades S)
    (β := Destructors (decl.levels + S.length)
      ((decl.uniformScope.lifted S).extend (decl.varying + 1))
      (Outline.lifted decl.names (decl.liftedAt S) T.destructors (T.body I₀).outline))
    (fun I ds' => Destructors.Lifts sig I.liftingVariables (decl.liftingSort S I) decl.names
        (decl.liftedObservation F S.length I.lifted) (decl.liftingScope F S I)
        ((InstanceArgs.identity decl.scope).rename (Ren.weakenTop decl.varying)).toSubst
        ((T.body I.lifted).substLevels (Level.lifted S.length)) ds') fun I => by
    have he : ((T.body I.lifted).substLevels (Level.lifted S.length)).outline =
        (T.body I₀).outline :=
      (Destructors.outline_substLevels _ _).trans (hu _ _)
    rw [← he] at hO ⊢
    exact Destructors.exists_lifts hF' hsig.hasFactors rfl
      (decl.liftedObservation_eq F S.length I.lifted) _ hO
      (((hl I.lifted).substLevels _).mono
        (Level.le_joins _ _ fun _ => Nat.le_refl _))
      (decl.liftingScope_reads F S I)
  exact ⟨_, body, T, hT.2.1, hT.2.2, hbody⟩

/-! ## Extension of a Signature by Liftings

The proof follows the order of the signature: the declared types that the destructors of a type go
through are declared before it, so that the extensions that declare their liftings come first.
Then the lifting of the type exists, unless the signature already declares it, and its declaration
is well formed, since the type of each parameter lifted is a sort. -/

/-- Every well-formed signature that has the entries of `sig` has a well-formed extension by
liftings alone that declares the lifting of a type that `sig₀`, the first entries of `sig`, declare,
at positions at each of which the type may head a nested field. -/
theorem WfSig.exists_liftingExtension_of_suffix {sig : Signature} (h : WfSig sig) :
    {sig₀ : Signature} → sig₀ <:+ sig → {F : Name} → {E : TypeDeclaration} → {S : List Nat} →
      sig₀.HasDeclaredType F E → S ≠ [] → (∀ i ∈ S, sig.RecursiveAt F i) →
        ∀ sig₁, WfSig sig₁ → sig ⊆ sig₁ →
          ∃ sig₂, WfSig sig₂ ∧ sig₁.LiftingExtension sig₂ ∧ sig₂.HasLifting F S
  | [], _, _, _, _, hE, _, _, _, _, _ => nomatch hE.1
  | e :: sig₀, hs, F, E, S, hE, hne, hS, sig₁, h₁, hs₁ => by
    have H := fun {D E S} => WfSig.exists_liftingExtension_of_suffix h
      ((List.suffix_cons e sig₀).trans hs) (F := D) (E := E) (S := S)
    rcases List.mem_cons.1 hE.1 with he | he
    · subst he
      obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ hne
      obtain ⟨decl, T, hT, -, hF, -, -⟩ := hS i hi
      cases h.distinct.entry_unique hT.1 (hs.subset (.head _)) hT.hasDeclaredType.mem_names
        hE.mem_names
      have hT' := hT.2.1
      cases (h.of_suffix hs).typeDeclaration_inv.1 with
      | data hb => simp [TypeDeclaration.codataTypes, hb] at hT'
      | codata _ hadm _ hds _ _ fresh _ _ huniform =>
      obtain ⟨I, hI⟩ := hadm
      obtain ⟨sig₂, h₂, hs₂, hd⟩ := Destructors.extendsTo_declared h.distinct H (T.body I)
        (E.liftedAt_nesting S) ((hds I hI T hT').inBlock fresh)
        (Signature.RecursiveAt.positive_liftedAt h.distinct hT hS hI)
        (hF T hT' hT.2.2 I).blockPositive sig₁ h₁ hs₁
      by_cases hex : ∃ e ∈ sig₂, Lifting.name F S ∈ e.names
      · obtain ⟨e, he, hn⟩ := hex
        exact ⟨sig₂, h₂, hs₂, h₂.hasLifting_of_mem_names he hn⟩
      have hsub : sig ⊆ sig₂ := fun _ he => hs₂.subset (hs₁ he)
      have hdecl := hsub hT.1
      have hF₂ := hF.mono hsub
      obtain ⟨ns, body, hl⟩ := TypeDeclaration.exists_lifts h₂ ⟨hdecl, hT.2⟩ hF₂
        (fun i hi => (hS i hi).mono hsub) fun T' hT₁ hn J _ => by
          cases eq_of_heq (h.distinct.hasCodataType_unique ⟨hT.1, hT₁, hn⟩ hT).2
          rw [(huniform T hT' J I).2]
          exact hd
      refine ⟨_, .lifting (WfTypeDeclaration.lifting h₂ hdecl hl hF₂ (fun J hJ =>
          (h₂.wfCtx_params hdecl hJ).liftsTypes fun i hi => (hS i hi).sortAt h.distinct hT J hJ)
          fun e he D hD hD' => hex ⟨e, he, by cases List.mem_singleton.1 hD; exact hD'⟩)
          hdecl hF₂ hl,
        hs₂.trans ⟨[_], rfl, fun e he => ⟨E, F, S, ns, body, List.mem_singleton.1 he⟩⟩,
        E, ns, body, .tail _ hdecl, hl.extend (List.subset_cons_self _ _), .head _⟩
    · exact H ⟨he, hE.2⟩ hne hS sig₁ h₁ hs₁

/-- A well-formed signature has a well-formed extension, by liftings alone, that declares the
lifting of its type `F` at the positions `S`, which are not empty and at each of which `F` may head
a nested field.
It is an extension since nothing makes a signature declare a lifting: a signature that declares `F`
alone is well formed, and its types may nest fields below `F`, while the recursive result of such a
field is an instance of the lifting of `F`, which only the signature gives. -/
theorem WfSig.exists_liftingExtension {sig : Signature} (h : WfSig sig) {F : Name} {S : List Nat}
    (hne : S ≠ []) (hS : ∀ i ∈ S, sig.RecursiveAt F i) :
    ∃ sig', WfSig sig' ∧ sig.LiftingExtension sig' ∧ sig'.HasLifting F S := by
  obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨_, _, hT, -⟩ := hS i hi
  exact h.exists_liftingExtension_of_suffix (List.suffix_refl _) hT.hasDeclaredType hne hS sig h
    fun _ he => he

end Sic.Core
