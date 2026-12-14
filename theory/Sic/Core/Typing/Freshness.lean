module

public import Sic.Core.Typing
import Sic.Core.Substitution.Nesting
import Sic.Core.Syntax.Signature
import Sic.Core.Typing.Induction

/-!
# Freshness of the Typed Terms

This module proves that a term typed in a signature has no position for a mark that marks none of
the names that the signature introduces: the rule `(D)` of annex 15 of RFC 36 types an instance only
of a type that the signature declares, and the nesting of a term reads only the names of the
instances that it is and that their arguments hold.
The proof is by the induction on the derivations, `Derivations.induction`.

It follows that a codata type whose destructors are neither recursive nor nested has no destructor
whose result holds a type that the signature of its declaration does not declare, as its liftings,
since each of its destructors is typed in this signature.

ADE have no declared types, and no nesting.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {sig : Signature} {k : Nat}

theorem HasType.nest_eq_plain {Γ : Scope} {ctx : Context k Γ} {t A : Term k Γ}
    (h : HasType sig ctx t A) {α : Type} (mark : Name → Option α)
    (hm : ∀ e ∈ sig, ∀ D ∈ e.names, mark D = none) {Λ : Nesting α Γ}
    (hΛ : ∀ (e : Scope.Entry) (x : Var Γ e), Λ x = .plain) : t.nest mark @Λ = .plain := by
  suffices H : Derivations.Conclusion
      (hasType := fun sig {k Γ} _ t _ _ => ∀ {α : Type} (mark : Name → Option α),
        (∀ e ∈ sig, ∀ D ∈ e.names, mark D = none) → ∀ {Λ : Nesting α Γ},
          (∀ (e : Scope.Entry) (x : Var Γ e), Λ x = .plain) → t.nest mark @Λ = .plain)
      (hasInstanceArgs := fun sig {k Γ Δ} _ as _ _ => ∀ {α : Type} (mark : Name → Option α),
        (∀ e ∈ sig, ∀ D ∈ e.names, mark D = none) → ∀ {Λ : Nesting α Γ},
          (∀ (e : Scope.Entry) (x : Var Γ e), Λ x = .plain) →
            (as.nest mark @Λ).all Nest.isPlain = true) from
    H.hasType h mark hm hΛ
  apply Derivations.induction
  case hasType_var | hasType_secondOrder =>
    intros
    rename_i hΛ
    exact hΛ _ _
  case hasType_inst =>
    refine fun h _ _ _ _ has_ih => fun {_} mark hm {_} hΛ => ?_
    obtain ⟨hmem, ⟨T, hT, rfl⟩ | ⟨T, hT, rfl⟩⟩ := h
    · rw [Term.nest, hm _ hmem _ (TypeDeclaration.name_mem_names hT)]
      show Nest.ofArgs _ = _
      rw [Nest.ofArgs, has_ih mark hm hΛ]
      rfl
    rw [Term.nest, hm _ hmem _ (TypeDeclaration.codata_name_mem_names hT)]
    show Nest.ofArgs _ = _
    rw [Nest.ofArgs, has_ih mark hm hΛ]
    rfl
  case hasType_conv => exact fun _ _ ht_ih _ => ht_ih
  case hasInstanceArgs_nil => intros; rfl
  case hasInstanceArgs_var =>
    refine fun _ _ has_ih ha_ih => fun {_} mark hm {_} hΛ => ?_
    unfold InstanceArgs.nest
    rw [List.all_cons, Bool.and_eq_true]
    exact ⟨congrArg Nest.isPlain (ha_ih mark hm (Nesting.liftN_plain 0 hΛ)), has_ih mark hm hΛ⟩
  case hasInstanceArgs_secondOrder =>
    refine fun _ _ has_ih ha_ih => fun {_} mark hm {_} hΛ => ?_
    unfold InstanceArgs.nest
    rw [List.all_cons, ha_ih mark hm (Nesting.liftN_plain _ hΛ), has_ih mark hm hΛ]
    rfl
  all_goals intros; first | rfl | trivial

theorem Destructors.Plain.cons {Γ : Scope} {ns : List Name} {names : List Name} {d : Name}
    {ps : List Parameter} {p q ς : Grade} {Θ : Telescope k Γ ps}
    {B : Term k (Γ.extend ps.length)} {κ : Universe k} {ψ : ResultOwnership Grade ps.length}
    {ds : Destructors k (.secondOrder ps ψ :: Γ) ns} (hB : B.blockNest names = .plain)
    (hds : ds.Plain names) : (Destructors.cons (d := d) p q ς Θ B κ ψ ds).Plain names :=
  fun ν hν => by
    rcases List.mem_cons.1 hν with rfl | hν
    · exact hB
    · exact hds ν hν

/-- A name that no entry of a signature introduces is not the name of a type at a position of the
result of a destructor typed in it that is neither recursive nor nested. -/
theorem WfDestructors.plain_of_fresh {decl : TypeDeclaration} {ι : Instance decl.sorts decl.grades}
    {Γ : Scope} {ns : List Name} {ν : Nesting Nat Γ} {as : InstanceArgs decl.levels Γ decl.scope}
    {ctx : Context decl.levels Γ} {ds : Destructors decl.levels Γ ns} {κ : Universe decl.levels}
    (h : WfDestructors sig decl ι @ν as ctx ds κ) {N : Name} (hN : ∀ e ∈ sig, N ∉ e.names)
    (hp : ds.Plain decl.names) : ds.Plain [N] := by
  suffices H : Derivations.Conclusion
      (wfDestructors := fun sig decl _ {_ _} _ _ _ ds _ _ => ∀ {N : Name},
        (∀ e ∈ sig, N ∉ e.names) → ds.Plain decl.names → ds.Plain [N]) from
    H.wfDestructors h hN hp
  have hB : ∀ {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ} {B A : Term k Γ}
      {N : Name}, HasType sig ctx B A → (∀ e ∈ sig, N ∉ e.names) → B.blockNest [N] = .plain :=
    fun hB hN => hB.nest_eq_plain _
      (fun e he D hD => by
        simp only [Nest.marks, List.mem_singleton, ite_eq_right_iff, reduceCtorEq]
        rintro rfl
        exact hN e he hD)
      fun _ _ => rfl
  apply Derivations.induction
  case wfDestructors_nil =>
    exact fun _ _ => fun {_} _ _ ν hν => nomatch (hν : ν ∈ ([] : List (Nest Name)))
  case wfDestructors_cons =>
    exact fun _ _ _ hB' _ _ _ _ _ hds_ih => fun {_} hN hp =>
      Destructors.Plain.cons (hB hB' hN) (hds_ih hN hp.cons_inv.2)
  case wfDestructors_nested =>
    exact fun _ _ _ hB' _ _ _ _ _ hds_ih => fun {_} hN hp =>
      Destructors.Plain.cons (hB hB' hN)
        ((hds_ih hN (hp.cons_inv.2.of_rename _)).rename _)
  case wfDestructors_recursive =>
    refine fun hD _ _ _ _ _ _ _ => fun {_} _ hp => absurd hp.cons_inv.1 ?_
    simp [TypeDeclaration.blockInstance, Term.blockNest, Term.nest, Nest.marks, hD]
  case wfDestructors_nestedBlock =>
    refine fun hn _ _ _ _ _ _ _ _ _ _ _ => fun {_} _ hp => absurd hp.cons_inv.1 ?_
    rw [hn]
    exact nofun
  all_goals intros; trivial

end Sic.Core
