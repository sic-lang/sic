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

private theorem nest_eq_plain_conclusion : Derivations.Conclusion
    (hasType := fun sig {_ Γ} _ t _ _ => ∀ {α : Type} (mark : Name → Option α),
      (∀ e ∈ sig, ∀ D ∈ e.names, mark D = none) → ∀ {Λ : Nesting α Γ},
        (∀ (e : Scope.Entry) (x : Var Γ e), Λ x = .plain) → t.nest mark @Λ = .plain)
    (hasArgs := fun sig {_ Γ _} _ ts _ _ => ∀ {α : Type} (mark : Name → Option α),
      (∀ e ∈ sig, ∀ D ∈ e.names, mark D = none) → ∀ {Λ : Nesting α Γ},
        (∀ (e : Scope.Entry) (x : Var Γ e), Λ x = .plain) →
          (ts.nest mark @Λ).all Nest.isPlain = true)
    (hasInstanceArgs := fun sig {_ Γ _} _ as _ _ => ∀ {α : Type} (mark : Name → Option α),
      (∀ e ∈ sig, ∀ D ∈ e.names, mark D = none) → ∀ {Λ : Nesting α Γ},
        (∀ (e : Scope.Entry) (x : Var Γ e), Λ x = .plain) →
          (as.nest mark @Λ).all Nest.isPlain = true) := by
  apply Derivations.induction
  case hasType_var | hasType_secondOrder =>
    intros
    rename_i hΛ
    exact hΛ _ _
  case hasType_inst =>
    refine fun h _ _ _ has_ih => fun {_} mark hm {_} hΛ => ?_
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
  case hasArgs_nil => intros; rfl
  case hasArgs_cons =>
    refine fun _ _ ht_ih hts_ih => fun {_} mark hm {_} hΛ => ?_
    rw [Args.nest, List.all_cons, ht_ih mark hm hΛ, hts_ih mark hm hΛ]
    rfl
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

theorem HasType.nest_eq_plain {Γ : Scope} {ctx : Context k Γ} {t A : Term k Γ}
    (h : HasType sig ctx t A) {α : Type} (mark : Name → Option α)
    (hm : ∀ e ∈ sig, ∀ D ∈ e.names, mark D = none) {Λ : Nesting α Γ}
    (hΛ : ∀ (e : Scope.Entry) (x : Var Γ e), Λ x = .plain) : t.nest mark @Λ = .plain :=
  nest_eq_plain_conclusion.hasType h mark hm hΛ

theorem HasArgs.nest_eq_plain {Γ : Scope} {ps : List Parameter} {ctx : Context k Γ}
    {ts : Args k Γ ps} {Θ : Telescope k Γ ps} (h : HasArgs sig ctx ts Θ) {α : Type}
    (mark : Name → Option α) (hm : ∀ e ∈ sig, ∀ D ∈ e.names, mark D = none)
    {Λ : Nesting α Γ} (hΛ : ∀ (e : Scope.Entry) (x : Var Γ e), Λ x = .plain) :
    (ts.nest mark @Λ).all Nest.isPlain = true :=
  nest_eq_plain_conclusion.hasArgs h mark hm hΛ

theorem HasInstanceArgs.nest_eq_plain {Γ Δ : Scope} {ctx : Context k Γ}
    {as : InstanceArgs k Γ Δ} {params : Context k Δ} (h : HasInstanceArgs sig ctx as params)
    {α : Type} (mark : Name → Option α) (hm : ∀ e ∈ sig, ∀ D ∈ e.names, mark D = none)
    {Λ : Nesting α Γ} (hΛ : ∀ (e : Scope.Entry) (x : Var Γ e), Λ x = .plain) :
    (as.nest mark @Λ).all Nest.isPlain = true :=
  nest_eq_plain_conclusion.hasInstanceArgs h mark hm hΛ

theorem Destructors.Plain.cons {Γ : Scope} {ns : List Name} {names : List Name} {d : Name}
    {ps : List Parameter} {p q ς : Grade} {Θ : Telescope k Γ ps}
    {B : Term k (Γ.extend ps.length)} {κ : Universe k} {ψ : ResultOwnership Grade ps.length}
    {ds : Destructors k (.secondOrder ps ψ :: Γ) ns} (hB : B.blockNest names = .plain)
    (hds : ds.Plain names) : (Destructors.cons (d := d) p q ς Θ B κ ψ ds).Plain names :=
  fun ν hν => by
    rcases List.mem_cons.1 hν with rfl | hν
    · exact hB
    · exact hds ν hν

/-- The parameters of a declaration, as the arguments of an instance in their own scope, are
variables, and none of them has a position. -/
theorem InstanceArgs.identity_nest_plain {α : Type} (mark : Name → Option α) :
    (Δ : Scope) → ((InstanceArgs.identity (k := k) Δ).nest mark Nesting.plain).all Nest.isPlain
  | [] => rfl
  | e :: Δ => by
    rw [InstanceArgs.identity, InstanceArgs.nest, List.all_cons,
      InstanceArgs.nest_rename mark Ren.weaken (ν := Nesting.plain) (fun _ _ => rfl),
      InstanceArgs.identity_nest_plain mark Δ, Var.eta, Term.nest,
      Nesting.liftN_plain (ν := Nesting.plain) _ (fun _ _ => rfl) _ (Var.weakenN _ .zero)]
    rfl

/-- A name that neither an entry of a signature nor the declaration introduces, and that no
argument of the parameters holds, is not the name of a type at a position of the result of a
destructor typed in it that is plain or recursive to a type `D` of the block. -/
theorem WfDestructors.plain_of_fresh {decl : TypeDeclaration} {ι : Instance decl.sorts decl.grades}
    {Γ : Scope} {ns : List Name} {ν : Nesting Nat Γ} {as : InstanceArgs decl.levels Γ decl.scope}
    {ctx : Context decl.levels Γ} {ds : Destructors decl.levels Γ ns} {κ : Universe decl.levels}
    (h : WfDestructors sig decl ι @ν as ctx ds κ) {N : Name} (hN : ∀ e ∈ sig, N ∉ e.names)
    (hfresh : N ∉ decl.names)
    (has : (as.nest (Nest.marks [N] id) Nesting.plain).all Nest.isPlain = true) {D : Name}
    (hp : ds.Direct decl.names D) : ds.Plain [N] := by
  suffices H : Derivations.Conclusion
      (wfDestructors := fun sig decl _ {_ _} _ as _ ds _ _ => ∀ {N D : Name},
        (∀ e ∈ sig, N ∉ e.names) → N ∉ decl.names →
          (as.nest (Nest.marks [N] id) Nesting.plain).all Nest.isPlain = true →
            ds.Direct decl.names D → ds.Plain [N]) from
    H.wfDestructors h hN hfresh has hp
  have hw : ∀ {k : Nat} {Γ' Γ : Scope} {Δ : Scope} {α : Ren Γ' Γ} {N : Name}
      {as : InstanceArgs k Γ Δ},
      (as.nest (Nest.marks [N] id) Nesting.plain).all Nest.isPlain = true →
        ((as.rename α).nest (Nest.marks [N] id) Nesting.plain).all Nest.isPlain = true :=
    fun has => by
      rw [InstanceArgs.nest_rename _ _ (fun _ _ => rfl)]
      exact has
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
    exact fun _ _ => fun {_ _} _ _ _ _ ν hν => nomatch (hν : ν ∈ ([] : List (Nest Name)))
  case wfDestructors_cons =>
    exact fun _ _ _ hB' _ _ _ _ _ hds_ih => fun {_ _} hN hfresh has hp =>
      Destructors.Plain.cons (hB hB' hN) (hds_ih hN hfresh (hw has) hp.cons_inv.2)
  case wfDestructors_nested =>
    exact fun _ _ _ hB' _ _ _ _ _ hds_ih => fun {_ _} hN hfresh has hp =>
      Destructors.Plain.cons (hB hB' hN)
        ((hds_ih hN hfresh has (hp.cons_inv.2.of_rename _)).rename _)
  case wfDestructors_recursive =>
    refine fun {_ _ _ _ _ as _ _ ps _ _ _ _ _ _ D' _ _ _} hD _ hbs _ _ _ _ hds_ih =>
      fun {N _} hN hfresh has hp =>
      Destructors.Plain.cons ?_ ((hds_ih hN hfresh has (hp.cons_inv.2.of_rename _)).rename _)
    have hD' : ¬ D' = N := fun h => hfresh (h ▸ hD)
    have hbs' := hbs.nest_eq_plain (Nest.marks [N] id)
      (fun e he D hD => by
        simp only [Nest.marks, List.mem_singleton, ite_eq_right_iff, reduceCtorEq]
        rintro rfl
        exact hN e he hD)
      (Λ := Nesting.plain) fun _ _ => rfl
    rw [InstanceArgs.nest_split _ _ _ as, List.all_append, Bool.and_eq_true] at has
    have hu := hw (α := Ren.weakenN ps.length) has.2
    rw [← InstanceArgs.uniform_rename] at hu
    simp only [TypeDeclaration.blockInstance, Term.blockNest, Term.nest, Nest.marks,
      List.mem_singleton, hD', ↓reduceIte, Nest.ofArgs, InstanceArgs.nest_withVarying,
      List.all_append, List.all_reverse, hbs', hu, Bool.and_self]
  case wfDestructors_nestedBlock =>
    refine fun hn _ _ _ _ _ _ _ _ _ _ _ => fun {_ _} _ _ _ hp => absurd hp.cons_inv.1 ?_
    rw [hn]
    exact fun h => h.elim nofun nofun
  all_goals intros; trivial

end Sic.Core
