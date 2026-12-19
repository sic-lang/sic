module

public import Sic.Core.Lifting.Extension
public import Sic.Core.Typing.Lifting.Context
import Sic.Core.Lifting.Functionality
import Sic.Core.Lifting.Shape
import Sic.Core.Lifting.Substitution
import Sic.Core.Typing.Freshness
import Sic.Core.Typing.Lifting.Destructors
import Sic.Core.Typing.Lifting.Parameters
import Sic.Core.Typing.Presuppositions
import Sic.Core.Typing.Signature

/-!
# Typing of the Liftings

This module proves the typing of the liftings of annex 13 of RFC 36, which annex 15 states: the
lifting of a codata type without recursive destructor of a well-formed signature is a well-formed
type declaration in this signature, when each parameter at which the type is lifted is a type.

The parameters of the lifting form a context, since the lifting of the parameters of the type in
them is typed, and its destructors, those of the type lifted at the parameter `y`, are destructors
of its sort, in the context of this typed lifting.
The lifting declares no parameter in which it is strictly positive, and its destructors, which are
among those of the type, have distinct names.

A well-formed signature holds the liftings that it declares: the rule of the liftings is the only
one that introduces the name of a lifting, and it asks for the destructors of the type lifted, in
the signature before the lifting, of which the signature has the entries.
It thus declares its liftings in order, each after the destructors that it lifts.

ADE have no declared types, and no liftings.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

/-- The well-formedness of the lifting of a codata type.
RFC: `\mathsf{lift}_\vdash` -/
theorem WfTypeDeclaration.lifting {sig : Signature} (hsig : WfSig sig) {decl : TypeDeclaration}
    (hd : .typeDeclaration decl ∈ sig) {F : Name} {S : List Nat} {ns : List Name}
    {body : decl.LiftingBody S ns}
    (hl : decl.Lifts sig F S body)
    (hF : ∀ ι, ∀ T ∈ decl.codataTypes, T.name = F → (T.body ι).Plain decl.names)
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
        (hF ι T hT hn)
  obtain ⟨T, hT, hn, hb⟩ := hl
  have hT' : sig.HasCodataType F decl T := ⟨hd, hT, hn⟩
  obtain ⟨_, _, hdecl⟩ := hsig.wfTypeDeclaration hd
  have hdecl' : (∃ ι, decl.constraint ι) ∧ T.destructors.Nodup := by
    cases hdecl with
    | data hb' => simp [TypeDeclaration.codataTypes, hb'] at hT
    | codata _ hadm _ _ _ hc _ => exact ⟨hadm, hc T hT⟩
  obtain ⟨⟨ι, hι⟩, hc⟩ := hdecl'
  refine .codata rfl ?_
    (fun I hI => (TypeDeclaration.lifting_typed hsig hT' S body I hI (hS _ hI)).ren.wfCtx)
    (fun I hI T' hT'' => ?_) (fun _ _ _ hT'' _ _ hx => ?_) (fun T' hT'' => ?_) fresh
    (fun _ hT'' _ _ hp => by
      cases List.mem_singleton.1 hT''
      exact nomatch hp)
  · have hqp : Instance.AsMany decl.sorts decl.grades (List.ofFn ι.sorts) (List.ofFn ι.grades) :=
      ⟨List.length_ofFn, List.length_ofFn⟩
    have hqp' : Instance.AsMany (decl.sorts + 1) (decl.liftingGrades S)
        (List.ofFn ι.sorts ++ [Quality.type])
        (List.ofFn ι.grades ++ List.replicate (2 + 2 * S.length) Grade.unrestrictedUnrestricted) :=
      ⟨by simp, by simp⟩
    refine ⟨hqp'.inst, ?_⟩
    show decl.constraint hqp'.inst.lifted
    rw [hqp.lifted_inst hqp', Instance.AsMany.inst_ofFn]
    exact hι
  · cases List.mem_singleton.1 hT''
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
        (decl.liftedObservation F S.length I.lifted) (decl.liftingScope S I)
        ((InstanceArgs.identity decl.scope).rename (Ren.weakenTop decl.varying)).toSubst
        ((T.body hJ.inst).substLevels hJ.levelSubst) (body I) := by
      simp only [TypeDeclaration.AsMany.inst,
        TypeDeclaration.AsMany.levelSubst, List.getFin_ofFn, Instance.AsMany.inst_ofFn]
      exact hb I
    have hκ : hJ.sort.level ≤ (decl.liftingSort S I).level := by
      simp only [TypeDeclaration.AsMany.sort, TypeDeclaration.sortAt, TypeDeclaration.AsMany.inst,
        TypeDeclaration.AsMany.levelSubst, List.getFin_ofFn, Instance.AsMany.inst_ofFn]
      exact Level.le_joins _ _ (Level.preorder.refl _)
    exact Destructors.Lifts.wfDestructors (hI := hJ) hT' hI' hα (HasType.var_top hα.wfCtx) hκ
      _ _ _ _ _ _ _ _ _ (fun _ _ => rfl) hds
      (TypeDeclaration.lifting_typed hsig hT' S body I hI (hS _ hI))
      (fun D => by
        show ((decl.liftingUniform S I).liftN (decl.varying + 1)).block D = none
        rw [Lifting.liftN_block]
        show ((Lifting.base S (decl.liftingMotive S I) decl.uniformScope).block D).map _ = none
        rw [Lifting.base_block]
        rfl)
      (InstanceArgs.identity_rename_neutral _) (hF _ T hT hn) (hFN _ hI' T hT hn)
      (fun h => ⟨h, fun _ => rfl⟩)
  · cases List.mem_singleton.1 hT''
    exact nomatch hx
  · cases List.mem_singleton.1 hT''
    exact (Destructors.Lifts.sublist
      (hb ⟨fun _ => .type, fun _ => .unrestrictedUnrestricted⟩)).nodup hc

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

theorem WfSig.lifting_inv_before {E : TypeDeclaration} {F : Name} {S : List Nat}
    {sig₁ : Signature} :
    (pre : Signature) → WfSig (pre ++ .typeDeclaration E :: sig₁) → Lifting.name F S ∈ E.names →
      ∃ (decl : TypeDeclaration) (F' : Name) (S' : List Nat) (ns : List Name)
        (body : decl.LiftingBody S' ns),
        E = decl.lifting F' S' ns body ∧ .typeDeclaration decl ∈ sig₁ ∧
          decl.PlainCodata F' ∧ decl.Lifts sig₁ F' S' body
  | [], h, hn => by
    cases h with
    | typeDeclaration _ _ hL => exact absurd hn (hL F S)
    | lifting _ hd hF hl => exact ⟨_, _, _, _, _, rfl, hd, hF, hl⟩
  | _ :: pre, h, hn =>
    WfSig.lifting_inv_before pre (Presuppositions.tail presuppositions h) hn

/-- A well-formed signature declares each of its liftings after the type and the destructors that it
lifts, this type has no recursive or nested destructor, and the results of its destructors do not
hold the lifting, since they are typed in the signature of their declaration.
RFC: `\mathsf{order}_\Sigma` -/
theorem WfSig.liftsInOrder {sig : Signature} (h : WfSig sig) : sig.LiftsInOrder := by
  intro pre sig₁ decl D S ns body he hd hD
  subst he
  obtain ⟨decl', F', S', ns', body', he', hd', hF', hl'⟩ :=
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
  refine ⟨hd', ⟨T, hT, hn, hb⟩, hF', fun T' hT' hT'n I hI => ?_⟩
  have hp := hF' T' hT' hT'n I
  have hL := (WfSig.typeDeclaration_inv (h.of_suffix (List.suffix_append pre _))).1
  obtain ⟨sig', hs, hdecl⟩ :=
    (h.of_suffix ((List.suffix_cons _ sig₁).trans (List.suffix_append pre _))).wfTypeDeclaration hd'
  cases hdecl with
  | data hb' => simp [TypeDeclaration.codataTypes, hb'] at hT'
  | codata _ _ _ hds =>
    exact (hds I hI T' hT').plain_of_fresh
      (fun e he => hL.fresh e (hs.subset (List.mem_cons_of_mem _ he)) _ List.mem_cons_self) hp

end Sic.Core
